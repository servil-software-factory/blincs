//! Zero-allocation `#![no_std]` Volatile signing key (`CompactSigningKey`) for canonical
//! `[10, 10, 14]` (`4 KiB` Flash top-tree cache `h = 7..=14`, `5,972`-byte signature, C1/C2/C3
//! integrity checks).
//!
//! Produces **bit-for-bit identical** verifying keys and signatures to host `SigningKey`.

use crate::content::{prepare_sign_slice, prepare_sign_stream};
use crate::few_time::fors_sign_compact;
use crate::one_time::{wots_pk_single, wots_sign_capture_single};
use crate::params::{
    BASE_HEADER_LEN, COMPACT_CACHE_LEN, COMPACT_CACHE_MIN_H, COMPACT_CACHE_SLOTS, COMPACT_CACHE_SUB_LEAVES, FORS_SECTION_LEN, KEY_LEN, N, SALT_LEN, SEED_LEN,
    SecretKey, Shape, VERIFYING_KEY_LEN, VOL_H0, VOL_H1, VOL_H2, VOL_L2_LEAVES, VOLATILE_SIG_LEN, WOTS_LAYER_LEN, compress_at_16, compute_vk, ct_eq,
    ensure_init, heap_slot, parse_selector, t_ht_node,
};
use crate::{SignError, VerifyingKey, finalize_and_verify_sig};
use blake3_servil_core::throughput::TreeHasher;
use core::fmt;

/// Error returned when reconstructing a [`CompactSigningKey`] from a seed and cached top-layer
/// Merkle nodes whose root commitment `H_VK` does not match the expected [`VerifyingKey`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct InvalidCompactCache;

impl fmt::Display for InvalidCompactCache {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("BLINCS compact cache root does not match expected verifying key")
    }
}

impl core::error::Error for InvalidCompactCache {}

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
        pub_oc: &TreeHasher,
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
            node = compress_at_16(pub_oc, &pair, parent_ctr(parent_h, parent_local));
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

/// Zero-allocation `#![no_std]` Volatile BLINCS signing key for canonical `[10, 10, 14]`
/// (`32 B` master seed + `4 KiB` Flash cache `h = 7..=14`, `0 B` heap, `0 B` lookup tables).
#[derive(Clone)]
pub struct CompactSigningKey {
    sk: SecretKey,
    vk: [u8; VERIFYING_KEY_LEN],
    cache: [[u8; N]; COMPACT_CACHE_SLOTS],
}

impl fmt::Debug for CompactSigningKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CompactSigningKey").field("verifying_key", &self.verifying_key()).field("shape", &self.shape()).finish_non_exhaustive()
    }
}

impl CompactSigningKey {
    /// Generate a `CompactSigningKey` deterministically from a 32-byte `master_seed` (`[10, 10, 14]`),
    /// streaming all `16,384` top-layer leaves through a `14`-slot stack accumulator (`0 B` heap).
    pub fn from_seed(master_seed: &[u8; SEED_LEN]) -> Self {
        ensure_init();
        let shape = Shape::VOLATILE_10_10_14;
        let sk = SecretKey::derive(*master_seed, shape);
        let pub_oc = sk.pub_on_core();
        let mut cache = [[0u8; N]; COMPACT_CACHE_SLOTS];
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

    /// Reconstruct a `CompactSigningKey` instantaneously from `(master_seed, verifying_key, cache_bytes)`,
    /// enforcing Cache Rule **C1** (`H_VK(P, cache[1], shape4) == verifying_key` in constant time).
    pub fn from_seed_and_cache(
        master_seed: &[u8; SEED_LEN],
        verifying_key: VerifyingKey,
        cache_bytes: &[u8; COMPACT_CACHE_LEN],
    ) -> Result<Self, InvalidCompactCache> {
        ensure_init();
        let shape = Shape::VOLATILE_10_10_14;
        let sk = SecretKey::derive(*master_seed, shape);
        let mut cache = [[0u8; N]; COMPACT_CACHE_SLOTS];
        for (slot, chunk) in cache.iter_mut().zip(cache_bytes.chunks_exact(N)) {
            slot.copy_from_slice(chunk);
        }
        let root = cache[1];
        let derived_vk = compute_vk(sk.public_seed(), &root, shape.to_bytes());
        if !ct_eq(&derived_vk, verifying_key.as_bytes()) {
            return Err(InvalidCompactCache);
        }
        Ok(Self { sk, vk: derived_vk, cache })
    }

    /// Borrow the 32-byte `master_seed`.
    #[inline]
    pub fn seed(&self) -> &[u8; SEED_LEN] {
        self.sk.master_seed()
    }

    /// The key's pure-geometry `Shape` (`Shape::VOLATILE_10_10_14`).
    #[inline]
    pub fn shape(&self) -> Shape {
        self.sk.shape()
    }

    /// The 24-byte verifying key.
    #[inline]
    pub const fn verifying_key(&self) -> VerifyingKey {
        VerifyingKey::from_bytes(self.vk)
    }

    /// The 32-byte derived public seed `P`.
    #[inline]
    pub fn public_seed(&self) -> &[u8; KEY_LEN] {
        self.sk.public_seed()
    }

    /// The 16-byte top Merkle root.
    #[inline]
    pub const fn root(&self) -> [u8; N] {
        self.cache[1]
    }

    /// Export the 4 KiB top-layer cache (`h = 7..=14`, non-secret public Merkle nodes) for Flash storage.
    pub fn cache_bytes(&self) -> [u8; COMPACT_CACHE_LEN] {
        let mut out = [0u8; COMPACT_CACHE_LEN];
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
    ) -> Result<(), SignError<E>> {
        let (r, _d_msg, x) = prepare_sign_stream(&self.sk, &self.vk, opt_rand, ctx, feed)?;
        self.assemble_and_verify(&r, &x, out);
        Ok(())
    }

    fn assemble_and_verify(&self, r: &[u8; SALT_LEN], x: &[u8; 32], out: &mut [u8; VOLATILE_SIG_LEN]) {
        self.assemble_once(r, x, out);
        #[cfg(feature = "glitch-hardening")]
        let mut second = {
            let mut buf = [0u8; VOLATILE_SIG_LEN];
            self.assemble_once(r, x, &mut buf);
            buf
        };
        #[cfg(feature = "glitch-hardening")]
        let second_ref: Option<&mut [u8]> = Some(&mut second);
        #[cfg(not(feature = "glitch-hardening"))]
        let second_ref: Option<&mut [u8]> = None;
        finalize_and_verify_sig(&self.sk, &self.vk, x, out, second_ref);
    }

    fn assemble_once(&self, r: &[u8; SALT_LEN], x: &[u8; 32], out: &mut [u8; VOLATILE_SIG_LEN]) {
        let shape = Shape::VOLATILE_10_10_14;
        let pub_oc = self.sk.pub_on_core();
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
        let (wots0, auth0) = out[off..off + WOTS_LAYER_LEN + VOL_H0 * N].split_at_mut(WOTS_LAYER_LEN);
        let l0_root = self.sign_subtree_compact::<VOL_H0>(&pub_oc, 0, tree0, VOL_H0 as u8, 0, leaf0, &fors_root, wots0, auth0);
        off += WOTS_LAYER_LEN + VOL_H0 * N;

        // Layer 1 (h = 10)
        let (wots1, auth1) = out[off..off + WOTS_LAYER_LEN + VOL_H1 * N].split_at_mut(WOTS_LAYER_LEN);
        let l1_root = self.sign_subtree_compact::<VOL_H1>(&pub_oc, 1, tree1, VOL_H1 as u8, 0, leaf1, &l0_root, wots1, auth1);
        off += WOTS_LAYER_LEN + VOL_H1 * N;

        // Layer 2 (h = 14) using 4 KiB Flash cache (h = 7..=14): rebuild 128-leaf pruned subtree,
        // enforce C1 (root binding) and C2 (pruned subtree root matches cache); C3 (full path to
        // root) is enforced by pre-release `VerifyCore`.
        let (wots2, auth2) = out[off..off + WOTS_LAYER_LEN + VOL_H2 * N].split_at_mut(WOTS_LAYER_LEN);
        let sub_idx = leaf2 >> COMPACT_CACHE_MIN_H;
        let local_target = leaf2 & (COMPACT_CACHE_SUB_LEAVES - 1);
        let sub_root = self.sign_subtree_compact::<COMPACT_CACHE_MIN_H>(&pub_oc, 2, 0, VOL_H2 as u8, sub_idx, local_target, &l1_root, wots2, auth2);
        let cached_sub = self.cache[heap_slot(VOL_H2, COMPACT_CACHE_MIN_H, sub_idx)];
        assert!(ct_eq(&sub_root, &cached_sub), "BLINCS CompactSigningKey C2 pruned-subtree mismatch");
        let mut idx_up = sub_idx;
        for h in COMPACT_CACHE_MIN_H..VOL_H2 {
            let sib = self.cache[heap_slot(VOL_H2, h, idx_up ^ 1)];
            auth2[h * N..(h + 1) * N].copy_from_slice(&sib);
            idx_up >>= 1;
        }
        assert!(ct_eq(&compute_vk(self.sk.public_seed(), &self.cache[1], shape.to_bytes()), &self.vk), "BLINCS CompactSigningKey C1 root binding mismatch");
    }

    #[allow(clippy::too_many_arguments)]
    fn sign_subtree_compact<const SUB_H: usize>(
        &self,
        pub_oc: &TreeHasher,
        layer: u8,
        tree: u64,
        full_hl: u8,
        sub_idx: usize,
        local_target: usize,
        digest: &[u8; N],
        wots_out: &mut [u8],
        auth_out: &mut [u8],
    ) -> [u8; N] {
        let pos_base = (tree << full_hl) + ((sub_idx as u64) << SUB_H);
        let mut stack = MerkleStack::<SUB_H>::new();
        for local in 0..(1usize << SUB_H) {
            let wpk = if local == local_target {
                wots_sign_capture_single(&self.sk, pub_oc, layer, pos_base + local as u64, digest, wots_out)
            } else {
                wots_pk_single(&self.sk, pub_oc, layer, pos_base + local as u64)
            };
            stack.push(
                pub_oc,
                local,
                wpk,
                |h, u_loc| t_ht_node(layer, tree, full_hl, h as u8, ((sub_idx << (SUB_H - h)) + u_loc) as u64),
                |h, u_loc, node| {
                    if h < SUB_H && u_loc == ((local_target >> h) ^ 1) {
                        auth_out[h * N..(h + 1) * N].copy_from_slice(node);
                    }
                },
            );
        }
        stack.root()
    }
}
