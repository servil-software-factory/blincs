//! Zero-allocation `#![no_std]` Volatile signer (`CompactSignet`) for canonical `[10, 10, 14]`
//! (`4 KiB` Flash top-tree cache `h = 7..=14`, `5,972`-byte signature, C1/C2/C3 integrity checks).
//!
//! Produces **bit-for-bit identical** verifying keys and signatures to host `Signet`.

use crate::content::{prepare_sign_slice, prepare_sign_stream};
use crate::engine::{Dispatch, HashEngine};
use crate::few_time::fors_sign_compact;
use crate::one_time::{wots_pk_single, wots_sign_capture_single};
use crate::params::{
    BASE_HEADER_LEN, COMPACT_CACHE_MIN_H, COMPACT_CACHE_SUB_LEAVES, FORS_SECTION_LEN, N, SALT_LEN, SEED_LEN, SIGNET_ID_LEN, SecretKey, Shape, TOP_CACHE_LEN,
    TOP_CACHE_SLOTS, VOL_H0, VOL_H1, VOL_H2, VOL_L2_LEAVES, VOLATILE_SIG_LEN, WOTS_LAYER_LEN, compute_vk, ct_eq_16, ct_eq_24, ensure_init, heap_slot,
    parse_selector, t_ht_node, wipe_bytes,
};
use crate::{ImprintError, SignetId, check_signed_slice};
use core::fmt;

/// Streaming height-`H` binary Merkle accumulator (`16 * (H + 1)` B stack, zero heap).
pub(crate) struct MerkleStack<const H: usize> {
    slots: [[u8; N]; H],
    root: [u8; N],
}

impl<const H: usize> MerkleStack<H> {
    #[inline]
    pub(crate) const fn new() -> Self {
        Self { slots: [[0u8; N]; H], root: [0u8; N] }
    }

    #[inline(always)]
    pub(crate) fn push(
        &mut self,
        pub_eng: &HashEngine,
        local_idx: usize,
        mut node: [u8; N],
        parent_ctr: impl Fn(usize, usize) -> u64,
        mut on_node: impl FnMut(usize, usize, &[u8; N]),
    ) {
        let mut idx = local_idx;
        for (h, slot) in self.slots.iter_mut().enumerate() {
            on_node(h, idx, &node);
            if (idx & 1) == 0 {
                *slot = node;
                return;
            }
            let mut pair = [0u8; 32];
            pair[..N].copy_from_slice(slot);
            pair[N..].copy_from_slice(&node);
            let parent_local = idx >> 1;
            let parent_h = h + 1;
            node = pub_eng.compress_at_n(&pair, parent_ctr(parent_h, parent_local));
            idx = parent_local;
            if parent_h == H {
                on_node(parent_h, idx, &node);
                self.root = node;
            }
        }
    }

    #[inline(always)]
    pub(crate) const fn root(&self) -> [u8; N] {
        self.root
    }
}

/// Zero-allocation `#![no_std]` Volatile BLINCS signer for canonical `[10, 10, 14]`
/// (`32 B` master seed + `4 KiB` Flash cache `h = 7..=14`, `0 B` heap, `0 B` lookup tables).
pub struct CompactSignet {
    sk: SecretKey,
    vk: [u8; SIGNET_ID_LEN],
    cache: [[u8; N]; TOP_CACHE_SLOTS],
}

impl fmt::Debug for CompactSignet {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CompactSignet").field("id", &self.id()).finish_non_exhaustive()
    }
}

impl CompactSignet {
    /// Generate a `CompactSignet` deterministically from a 32-byte `master_seed` (`[10, 10, 14]`),
    /// streaming all `16,384` top-layer leaves through a `14`-slot stack accumulator (`0 B` heap).
    pub fn from_seed(master_seed: &[u8; SEED_LEN]) -> Self {
        ensure_init();
        let shape = Shape::VOLATILE_10_10_14;
        let sk = SecretKey::derive(*master_seed, shape);
        let pub_oc = sk.pub_engine(Dispatch::OnCore);
        let mut cache = [[0u8; N]; TOP_CACHE_SLOTS];
        let mut stack = MerkleStack::<VOL_H2>::new();
        for leaf in 0..VOL_L2_LEAVES {
            let wpk = wots_pk_single(&sk, &pub_oc, 2, leaf as u64);
            stack.push(
                &pub_oc,
                leaf,
                wpk,
                |h, u| t_ht_node(2, 0, VOL_H2 as u8, h as u8, u as u64),
                |h, u, node| {
                    if h >= COMPACT_CACHE_MIN_H {
                        cache[heap_slot(VOL_H2, h, u)] = *node;
                    }
                },
            );
        }
        let root = stack.root();
        let vk = compute_vk(sk.public_seed(), &root, shape.to_bytes());
        Self { sk, vk, cache }
    }

    /// Reconstruct a `CompactSignet` instantaneously from `(master_seed, vk, cache_bytes)`,
    /// enforcing Cache Rule **C1** (`H_VK(P, cache[1], shape4) == vk` in constant time).
    pub fn from_seed_and_cache(master_seed: &[u8; SEED_LEN], id: SignetId, cache_bytes: &[u8; TOP_CACHE_LEN]) -> Option<Self> {
        ensure_init();
        let shape = Shape::VOLATILE_10_10_14;
        let sk = SecretKey::derive(*master_seed, shape);
        let mut cache = [[0u8; N]; TOP_CACHE_SLOTS];
        for (slot, chunk) in cache.iter_mut().zip(cache_bytes.chunks_exact(N)) {
            slot.copy_from_slice(chunk);
        }
        let root = cache[1];
        let derived_vk = compute_vk(sk.public_seed(), &root, shape.to_bytes());
        if !ct_eq_24(&derived_vk, id.as_bytes()) {
            return None;
        }
        Some(Self { sk, vk: derived_vk, cache })
    }

    /// Borrow the 32-byte `master_seed`.
    #[inline]
    pub fn seed(&self) -> &[u8; SEED_LEN] {
        self.sk.master_seed()
    }

    /// The 24-byte verifying key (`SignetId`).
    #[inline]
    pub const fn id(&self) -> SignetId {
        SignetId::from_bytes(self.vk)
    }

    /// Export the 4 KiB top-layer cache (`h = 7..=14`, non-secret public Merkle nodes) for Flash storage.
    pub fn cache_bytes(&self) -> [u8; TOP_CACHE_LEN] {
        let mut out = [0u8; TOP_CACHE_LEN];
        for (dst, src) in out.chunks_exact_mut(N).zip(self.cache.iter()) {
            dst.copy_from_slice(src);
        }
        out
    }

    /// Sign `(ctx, message)` into caller-owned `out` (`5,972` B, `0 B` heap), enforcing C1, C2,
    /// C3, and mandatory pre-release `VerifyCore` (plus double execution under `glitch-hardening`).
    ///
    /// Note: `out` is populated in place before final pre-release `VerifyCore` verification (which
    /// verifies signature reconstruction and `H_VK` commitment from `x`). If pre-release
    /// verification or glitch-hardening comparison detects a fault, `out` is wiped to zeros before
    /// panicking so unverified signature bytes are not left in the caller buffer.
    pub fn sign_into(&self, opt_rand: &[u8; SALT_LEN], ctx: &[u8], message: &[u8], out: &mut [u8; VOLATILE_SIG_LEN]) {
        let (r, _d_msg, x) = prepare_sign_slice(&self.sk, &self.vk, opt_rand, ctx, message);
        self.assemble_and_verify(&r, &x, out);
    }

    /// Two-pass streaming sign into caller-owned `out` (`5,972` B, `0 B` heap).
    ///
    /// Same in-place buffer semantics as [`Self::sign_into`]: `out` is wiped before panicking on
    /// any pre-release `VerifyCore` or `glitch-hardening` failure.
    pub fn sign_with_into<E>(
        &self,
        opt_rand: &[u8; SALT_LEN],
        ctx: &[u8],
        feed: impl FnMut(&mut dyn FnMut(&[u8])) -> Result<(), E>,
        out: &mut [u8; VOLATILE_SIG_LEN],
    ) -> Result<(), ImprintError<E>> {
        let (r, _d_msg, x) = prepare_sign_stream(&self.sk, &self.vk, opt_rand, ctx, feed)?;
        self.assemble_and_verify(&r, &x, out);
        Ok(())
    }

    fn assemble_and_verify(&self, r: &[u8; SALT_LEN], x: &[u8; 32], out: &mut [u8; VOLATILE_SIG_LEN]) {
        self.assemble_once(r, x, out);
        #[cfg(feature = "glitch-hardening")]
        {
            let mut second = [0u8; VOLATILE_SIG_LEN];
            self.assemble_once(r, x, &mut second);
            let mut diff = 0u8;
            for i in 0..VOLATILE_SIG_LEN {
                diff |= out[i] ^ second[i];
            }
            if core::hint::black_box(diff) != 0 {
                wipe_bytes(out);
                wipe_bytes(&mut second);
                panic!("BLINCS glitch-hardening double-sign mismatch");
            }
        }
        if !check_signed_slice(&self.sk, &self.vk, x, out) {
            wipe_bytes(out);
            panic!("BLINCS pre-release VerifyCore check failed");
        }
    }

    fn assemble_once(&self, r: &[u8; SALT_LEN], x: &[u8; 32], out: &mut [u8; VOLATILE_SIG_LEN]) {
        let shape = Shape::VOLATILE_10_10_14;
        let pub_oc = self.sk.pub_engine(Dispatch::OnCore);
        // Header (68 B): shape4 || P || R
        out[0..4].copy_from_slice(&shape.to_bytes());
        out[4..36].copy_from_slice(self.sk.public_seed());
        out[36..68].copy_from_slice(r);

        let (fors_idx, j) = parse_selector(x, shape, 0);
        let mut off = BASE_HEADER_LEN;
        let fors_root = fors_sign_compact(&self.sk, &pub_oc, j, &fors_idx, &mut out[off..off + FORS_SECTION_LEN]);
        off += FORS_SECTION_LEN;

        let leaf0 = (j & ((1u64 << VOL_H0) - 1)) as usize;
        let tree0 = j >> VOL_H0;
        let leaf1 = (tree0 & ((1u64 << VOL_H1) - 1)) as usize;
        let tree1 = tree0 >> VOL_H1;
        let leaf2 = tree1 as usize;

        // Layer 0 (h = 10)
        let l0_root = self.sign_subtree_compact::<VOL_H0>(&pub_oc, 0, tree0, leaf0, &fors_root, &mut out[off..off + WOTS_LAYER_LEN + VOL_H0 * N]);
        off += WOTS_LAYER_LEN + VOL_H0 * N;

        // Layer 1 (h = 10)
        let l1_root = self.sign_subtree_compact::<VOL_H1>(&pub_oc, 1, tree1, leaf1, &l0_root, &mut out[off..off + WOTS_LAYER_LEN + VOL_H1 * N]);
        off += WOTS_LAYER_LEN + VOL_H1 * N;

        // Layer 2 (h = 14) using 4 KiB Flash cache (h = 7..=14): rebuild 128-leaf pruned subtree,
        // enforce C1 (root), C2 (pruned subtree root matches cache), and C3 (upper auth path).
        let (wots2, auth2) = out[off..off + WOTS_LAYER_LEN + VOL_H2 * N].split_at_mut(WOTS_LAYER_LEN);
        let sub_idx = leaf2 >> COMPACT_CACHE_MIN_H;
        let local_target = leaf2 & (COMPACT_CACHE_SUB_LEAVES - 1);
        let sub_base = sub_idx << COMPACT_CACHE_MIN_H;
        let mut sub_stack = MerkleStack::<COMPACT_CACHE_MIN_H>::new();
        for local in 0..COMPACT_CACHE_SUB_LEAVES {
            let g_leaf = sub_base + local;
            let wpk = if local == local_target {
                wots_sign_capture_single(&self.sk, &pub_oc, 2, g_leaf as u64, &l1_root, wots2)
            } else {
                wots_pk_single(&self.sk, &pub_oc, 2, g_leaf as u64)
            };
            sub_stack.push(
                &pub_oc,
                local,
                wpk,
                |h, u_loc| t_ht_node(2, 0, VOL_H2 as u8, h as u8, ((sub_idx << (COMPACT_CACHE_MIN_H - h)) + u_loc) as u64),
                |h, u_loc, node| {
                    if h < COMPACT_CACHE_MIN_H && u_loc == ((local_target >> h) ^ 1) {
                        auth2[h * N..(h + 1) * N].copy_from_slice(node);
                    }
                },
            );
        }
        // C2: pruned subtree root at h = 7 must match cached node!
        let cached_sub = self.cache[heap_slot(VOL_H2, COMPACT_CACHE_MIN_H, sub_idx)];
        assert!(ct_eq_16(&sub_stack.root(), &cached_sub), "BLINCS CompactSignet C2 pruned-subtree mismatch");
        // Emit upper auth siblings h = 7..14 from Flash cache & verify C1 + C3!
        let mut idx_up = sub_idx;
        for h in COMPACT_CACHE_MIN_H..VOL_H2 {
            let sib = self.cache[heap_slot(VOL_H2, h, idx_up ^ 1)];
            auth2[h * N..(h + 1) * N].copy_from_slice(&sib);
            idx_up >>= 1;
        }
        assert!(ct_eq_24(&compute_vk(self.sk.public_seed(), &self.cache[1], shape.to_bytes()), &self.vk), "BLINCS CompactSignet C1 root binding mismatch");
    }

    fn sign_subtree_compact<const HL: usize>(
        &self,
        pub_oc: &HashEngine,
        layer: u8,
        tree: u64,
        target: usize,
        digest: &[u8; N],
        layer_out: &mut [u8],
    ) -> [u8; N] {
        let (wots_out, auth_out) = layer_out.split_at_mut(WOTS_LAYER_LEN);
        let pos_base = tree << HL;
        let mut stack = MerkleStack::<HL>::new();
        for leaf in 0..(1usize << HL) {
            let wpk = if leaf == target {
                wots_sign_capture_single(&self.sk, pub_oc, layer, pos_base + leaf as u64, digest, wots_out)
            } else {
                wots_pk_single(&self.sk, pub_oc, layer, pos_base + leaf as u64)
            };
            stack.push(
                pub_oc,
                leaf,
                wpk,
                |h, u| t_ht_node(layer, tree, HL as u8, h as u8, u as u64),
                |h, u, node| {
                    if h < HL && u == ((target >> h) ^ 1) {
                        auth_out[h * N..(h + 1) * N].copy_from_slice(node);
                    }
                },
            );
        }
        stack.root()
    }
}
