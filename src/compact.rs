//! Zero-allocation `#![no_std]` Embedded signing key (`CompactSigningKey`) for Official
//! Embedded `[9, 13]` (`2 KiB` persistent Flash frontier cache of `128` `h = 6` subtree roots,
//! `4 KiB` RAM heap `h = 6..=13`, `4,756`-byte signature, C1/C2/C3 integrity checks).
//!
//! Produces **bit-for-bit identical** verifying keys and signatures to host `SigningKey`.

use crate::content::{StreamSignPass1, StreamSignPass2, prepare_sign_slice_with};
use crate::few_time::fors_sign_compact_with;
use crate::one_time::{wots_pk_single_with, wots_sign_capture_with};
use crate::params::{
    BASE_HEADER_LEN, Blake3ServilBackend, COMPACT_CACHE_LEN, COMPACT_CACHE_MIN_H, COMPACT_CACHE_ROOTS, COMPACT_CACHE_SLOTS, COMPACT_CACHE_SUB_LEAVES,
    CORE_SECRET_LEN, EMB_H0, EMB_H1, EMBEDDED_SIG_LEN, ENTROPY_LEN, FORS_SECTION_LEN, InvalidCache, InvalidCoreSecret, KEY_LEN, N, SALT_LEN, SecretKey,
    ServilStreamHasher, Shape, SignBackend, StreamHasher, VERIFYING_KEY_LEN, WOTS_LAYER_LEN, compute_vk_with, fail_stop, heap_slot, pack_pair16,
    parse_selector, t_ht_node, write_node16,
};
use crate::{SignError, VerifyingKey, finalize_and_verify_sig_with};
use core::fmt;

/// Check whether `shape`'s encoded `shape4` equals [`Shape::EMBEDDED`] (`[9, 13]`).
#[inline(always)]
const fn shape_is_embedded(shape: Shape) -> bool {
    let a = shape.to_bytes();
    let b = Shape::EMBEDDED.to_bytes();
    a[0] == b[0] && a[1] == b[1] && a[2] == b[2] && a[3] == b[3]
}

/// Populate the `127` upper internal nodes (`h = 7..=13`, slots `1..128`) of the `4 KiB` RAM
/// heap cache from the `128` `h = 6` frontier roots at `cache[128..256]` (single source of truth
/// shared by fresh keygen and verified cache reload).
#[inline]
fn fill_upper_cache_with<B: SignBackend>(p: &[u8; KEY_LEN], cache: &mut [[u8; N]; COMPACT_CACHE_SLOTS]) {
    let mut h = COMPACT_CACHE_MIN_H + 1;
    while h <= EMB_H1 {
        let count = 1usize << (EMB_H1 - h);
        let mut u = 0usize;
        while u < count {
            let parent_slot = heap_slot(EMB_H1, h, u);
            let left_slot = 2 * parent_slot;
            let right_slot = left_slot + 1;
            let pair = pack_pair16(&cache[left_slot], &cache[right_slot]);
            cache[parent_slot] = B::thash16_in32(p, &pair, t_ht_node(1, 0, EMB_H1 as u8, h as u8, u as u64));
            u += 1;
        }
        h += 1;
    }
}

/// Streaming `6`-slot Merkle push computing one `h = 6` frontier root (`64` leaves, `96 B` stack).
#[inline]
fn merkle_push_subroot<B: SignBackend>(
    p: &[u8; KEY_LEN],
    sub_idx: usize,
    local_leaf: usize,
    node_in: [u8; N],
    slots: &mut [[u8; N]; COMPACT_CACHE_MIN_H],
    sub_root: &mut [u8; N],
) {
    let mut node = node_in;
    let mut idx = local_leaf;
    let mut h = 0usize;
    let mut done = false;
    while h < COMPACT_CACHE_MIN_H && !done {
        if (idx & 1) == 0 {
            slots[h] = node;
            done = true;
        } else {
            let pair = pack_pair16(&slots[h], &node);
            let parent_local = idx >> 1;
            let parent_h = h + 1;
            let parent_global = ((sub_idx as u64) << (COMPACT_CACHE_MIN_H - parent_h)) + (parent_local as u64);
            node = B::thash16_in32(p, &pair, t_ht_node(1, 0, EMB_H1 as u8, parent_h as u8, parent_global));
            idx = parent_local;
            if parent_h == COMPACT_CACHE_MIN_H {
                *sub_root = node;
            }
            h = parent_h;
        }
    }
}

/// Streaming subtree Merkle push capturing authentication siblings into `out[auth_off..]` (closure-free, Aeneas-clean).
#[inline]
#[allow(clippy::too_many_arguments)]
fn merkle_push_auth<B: SignBackend, const SUB_H: usize>(
    p: &[u8; KEY_LEN],
    layer: u8,
    tree: u64,
    full_hl: u8,
    sub_idx: usize,
    local_target: usize,
    local_idx: usize,
    node_in: [u8; N],
    slots: &mut [[u8; N]; SUB_H],
    root: &mut [u8; N],
    out: &mut [u8],
    auth_off: usize,
) {
    let mut node = node_in;
    let mut idx = local_idx;
    let mut h = 0usize;
    let mut done = false;
    while h < SUB_H && !done {
        if idx == ((local_target >> h) ^ 1) {
            write_node16(out, auth_off + h * N, &node);
        }
        if (idx & 1) == 0 {
            slots[h] = node;
            done = true;
        } else {
            let pair = pack_pair16(&slots[h], &node);
            let parent_local = idx >> 1;
            let parent_h = h + 1;
            let global_u = ((sub_idx << (SUB_H - parent_h)) + parent_local) as u64;
            node = B::thash16_in32(p, &pair, t_ht_node(layer, tree, full_hl, parent_h as u8, global_u));
            idx = parent_local;
            if parent_h == SUB_H {
                *root = node;
            }
            h = parent_h;
        }
    }
}

/// Zero-allocation `#![no_std]` Embedded BLINCS signing key for Official Embedded `[9, 13]`
/// (`36 B` indivisible Core Secret + `2 KiB` Flash frontier cache of `128` `h = 6` roots
/// expanded in RAM to `h = 6..=13` = `4 KiB`, `0 B` heap, `0 B` lookup tables, `4,756` B sig).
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
    fn from_derived_with<B: SignBackend>(sk: SecretKey) -> Self {
        let p = sk.public_seed();
        let mut cache = [[0u8; N]; COMPACT_CACHE_SLOTS];
        let mut sub_idx = 0usize;
        while sub_idx < COMPACT_CACHE_ROOTS {
            let mut slots = [[0u8; N]; COMPACT_CACHE_MIN_H];
            let mut sub_root = [0u8; N];
            let base_leaf = sub_idx << COMPACT_CACHE_MIN_H;
            let mut local = 0usize;
            while local < COMPACT_CACHE_SUB_LEAVES {
                let wpk = wots_pk_single_with::<B>(&sk, 1, (base_leaf + local) as u64);
                merkle_push_subroot::<B>(p, sub_idx, local, wpk, &mut slots, &mut sub_root);
                local += 1;
            }
            cache[COMPACT_CACHE_ROOTS + sub_idx] = sub_root;
            sub_idx += 1;
        }
        fill_upper_cache_with::<B>(p, &mut cache);
        let root = cache[1];
        let vk = compute_vk_with::<B>(p, &root, Shape::EMBEDDED.to_bytes());
        Self { sk, vk, cache }
    }

    /// Generate a `CompactSigningKey` deterministically from a 36-byte Core Secret whose `shape4`
    /// prefix is [`Shape::EMBEDDED`] (`[9, 13]`) over parametric backend `B: SignBackend`,
    /// streaming all `128` `h = 6` frontier subtrees through a `6`-slot stack accumulator (`0 B` heap).
    pub(crate) fn from_core_secret_with<B: SignBackend>(core_secret: &[u8; CORE_SECRET_LEN]) -> Result<Self, InvalidCoreSecret> {
        let sk = match SecretKey::derive_with::<B>(*core_secret) {
            Ok(s) => s,
            Err(e) => return Err(e),
        };
        if !shape_is_embedded(sk.shape()) {
            return Err(InvalidCoreSecret::UnsupportedShape(sk.shape()));
        }
        Ok(Self::from_derived_with::<B>(sk))
    }

    /// Generate a `CompactSigningKey` deterministically from a 36-byte Core Secret whose `shape4`
    /// prefix is [`Shape::EMBEDDED`] (`[9, 13]`) (`0 B` heap).
    pub fn from_core_secret(core_secret: &[u8; CORE_SECRET_LEN]) -> Result<Self, InvalidCoreSecret> {
        Self::from_core_secret_with::<Blake3ServilBackend>(core_secret)
    }

    /// Generate an Official Embedded `[9, 13]` `CompactSigningKey` directly from 32 bytes of raw
    /// secret entropy over parametric backend `B: SignBackend`.
    pub(crate) fn from_embedded_entropy_with<B: SignBackend>(entropy: &[u8; ENTROPY_LEN]) -> Self {
        let sk = SecretKey::from_parts_with::<B>(Shape::EMBEDDED, entropy);
        Self::from_derived_with::<B>(sk)
    }

    /// Generate an Official Embedded `[9, 13]` `CompactSigningKey` directly from 32 bytes of raw
    /// secret entropy (packing `Shape::EMBEDDED.to_bytes() || entropy` into its 36-byte Core Secret).
    pub fn from_embedded_entropy(entropy: &[u8; ENTROPY_LEN]) -> Self {
        Self::from_embedded_entropy_with::<Blake3ServilBackend>(entropy)
    }

    /// Reconstruct a `CompactSigningKey` over parametric backend `B: SignBackend` from
    /// `(core_secret, verifying_key, cache_bytes)` (`2 KiB`, the `128` `h = 6` subtree roots),
    /// rebuilding all `127` upper internal nodes (`h = 7..=13`) in RAM and enforcing Cache Rule
    /// **C1** (`H_VK(P, cache[1], shape4) == verifying_key` in constant time).
    pub(crate) fn from_core_secret_and_cache_with<B: SignBackend>(
        core_secret: &[u8; CORE_SECRET_LEN],
        verifying_key: VerifyingKey,
        cache_bytes: &[u8; COMPACT_CACHE_LEN],
    ) -> Result<Self, InvalidCache> {
        let sk = match SecretKey::derive_with::<B>(*core_secret) {
            Ok(s) => s,
            Err(_) => return Err(InvalidCache),
        };
        if !shape_is_embedded(sk.shape()) {
            return Err(InvalidCache);
        }
        let mut cache = [[0u8; N]; COMPACT_CACHE_SLOTS];
        let mut slot = 0usize;
        while slot < COMPACT_CACHE_ROOTS {
            let base = slot * N;
            let dst = COMPACT_CACHE_ROOTS + slot;
            let mut k = 0usize;
            while k < N {
                cache[dst][k] = cache_bytes[base + k];
                k += 1;
            }
            slot += 1;
        }
        let p = sk.public_seed();
        fill_upper_cache_with::<B>(p, &mut cache);
        let root = cache[1];
        let derived_vk = compute_vk_with::<B>(p, &root, Shape::EMBEDDED.to_bytes());
        if !B::ct_eq_24(&derived_vk, verifying_key.as_bytes()) {
            return Err(InvalidCache);
        }
        Ok(Self { sk, vk: derived_vk, cache })
    }

    /// Reconstruct a `CompactSigningKey` instantaneously from `(core_secret, verifying_key, cache_bytes)`
    /// (`2 KiB`, the `128` `h = 6` subtree roots), enforcing Cache Rule **C1**
    /// (`H_VK(P, cache[1], shape4) == verifying_key` in constant time).
    pub fn from_core_secret_and_cache(
        core_secret: &[u8; CORE_SECRET_LEN],
        verifying_key: VerifyingKey,
        cache_bytes: &[u8; COMPACT_CACHE_LEN],
    ) -> Result<Self, InvalidCache> {
        Self::from_core_secret_and_cache_with::<Blake3ServilBackend>(core_secret, verifying_key, cache_bytes)
    }

    /// Borrow the indivisible 36-byte Core Secret (`shape4(4) || entropy(32)`).
    #[inline]
    pub fn core_secret(&self) -> &[u8; CORE_SECRET_LEN] {
        self.sk.core_secret()
    }

    /// The key's fixed profile shape ([`Shape::EMBEDDED`] `[9, 13]`).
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

    /// Export the `2 KiB` persistent top-layer frontier cache (`128` `h = 6` non-secret public
    /// Merkle subtree roots) for Flash storage.
    pub fn cache_bytes(&self) -> [u8; COMPACT_CACHE_LEN] {
        let mut out = [0u8; COMPACT_CACHE_LEN];
        let mut slot = 0usize;
        while slot < COMPACT_CACHE_ROOTS {
            write_node16(&mut out, slot * N, &self.cache[COMPACT_CACHE_ROOTS + slot]);
            slot += 1;
        }
        out
    }

    /// Parametric `#![no_std]` sign into caller-owned `out` (`4,756` B, `0 B` heap) over backend `B`,
    /// enforcing C1, C2, C3, and mandatory pre-release `VerifyCore` (plus double-execution 32 B
    /// digest comparison under `glitch-hardening`).
    pub(crate) fn sign_into_with<B: SignBackend>(&self, trng_entropy: &[u8; SALT_LEN], ctx: &[u8], message: &[u8], out: &mut [u8; EMBEDDED_SIG_LEN]) {
        let (r, _d_msg, x) = prepare_sign_slice_with::<B>(&self.sk, &self.vk, trng_entropy, ctx, message);
        self.assemble_and_verify_with::<B>(&r, &x, out);
    }

    /// Sign `(ctx, message)` into caller-owned `out` (`4,756` B, `0 B` heap) using 32 fresh bytes
    /// of hardware TRNG entropy (`trng_entropy`), enforcing C1, C2, C3, and mandatory pre-release
    /// `VerifyCore` (plus 32 B digest double execution under `glitch-hardening`).
    ///
    /// Production callers MUST populate `trng_entropy` with 32 fresh, unguessable bytes from a
    /// 256-bit-strength hardware TRNG/RBG on every call and abort on any RNG error.
    ///
    /// Crash-only fail-stop: `out` is populated in place before final pre-release verification.
    /// If any integrity check detects hardware corruption or an internal fault, execution aborts
    /// immediately (under `std`) or enters the target `#[panic_handler]` (under `#![no_std]`);
    /// `out` must be treated as unspecified and never inspected or transmitted after abnormal
    /// termination.
    ///
    /// # Panics
    /// Panics if `ctx.len() > MAX_CTX_LEN` (`255`).
    pub fn sign_into(&self, trng_entropy: &[u8; ENTROPY_LEN], ctx: &[u8], message: &[u8], out: &mut [u8; EMBEDDED_SIG_LEN]) {
        self.sign_into_with::<Blake3ServilBackend>(trng_entropy, ctx, message, out);
    }

    /// Start pass 1 of parametric two-pass `#![no_std]` streaming signing over `(B, H)`.
    pub(crate) fn start_stream_sign_with<B: SignBackend, H: StreamHasher>(&self, trng_entropy: &[u8; SALT_LEN], ctx: &[u8]) -> StreamSignPass1<H> {
        StreamSignPass1::new_with::<B>(&self.sk, trng_entropy, ctx)
    }

    /// Consume pass 1 and enter pass 2 of parametric two-pass `#![no_std]` streaming signing over `(B, H)`.
    pub(crate) fn stream_sign_pass2_with<B: SignBackend, H: StreamHasher>(&self, pass1: StreamSignPass1<H>, ctx: &[u8]) -> StreamSignPass2<H> {
        pass1.into_pass2::<B>(&self.sk, &self.vk, ctx)
    }

    /// Consume pass 2 of parametric two-pass `#![no_std]` streaming signing: verifies pass-1/pass-2
    /// byte count and `D_salt` match (returning `false` without signing on any stream mutation),
    /// and otherwise assembles & self-verifies the `4,756`-byte signature into `out`.
    pub(crate) fn finish_stream_sign_into_with<B: SignBackend, H: StreamHasher>(&self, pass2: StreamSignPass2<H>, out: &mut [u8; EMBEDDED_SIG_LEN]) -> bool {
        match pass2.finalize::<B>(&self.sk) {
            Some((r, _d_msg, x)) => {
                self.assemble_and_verify_with::<B>(&r, &x, out);
                true
            }
            None => false,
        }
    }

    /// Two-pass streaming sign into caller-owned `out` (`4,756` B, `0 B` heap) using 32 fresh bytes
    /// of hardware TRNG entropy (`trng_entropy`).
    ///
    /// Same crash-only fail-stop contract as [`Self::sign_into`]: returns `Err(SignError::StreamChanged)`
    /// cleanly without modifying `out` if the message stream mutates between pass 1 and pass 2,
    /// and aborts/traps immediately on any internal signing integrity fault.
    ///
    /// # Panics
    /// Panics if `ctx.len() > MAX_CTX_LEN` (`255`).
    pub fn sign_with_into<E>(
        &self,
        trng_entropy: &[u8; ENTROPY_LEN],
        ctx: &[u8],
        mut feed: impl FnMut(&mut dyn FnMut(&[u8])) -> Result<(), E>,
        out: &mut [u8; EMBEDDED_SIG_LEN],
    ) -> Result<(), SignError<E>> {
        let mut pass1 = self.start_stream_sign_with::<Blake3ServilBackend, ServilStreamHasher>(trng_entropy, ctx);
        feed(&mut |chunk| pass1.update(chunk)).map_err(SignError::Producer)?;
        let mut pass2 = self.stream_sign_pass2_with::<Blake3ServilBackend, ServilStreamHasher>(pass1, ctx);
        feed(&mut |chunk| pass2.update(chunk)).map_err(SignError::Producer)?;
        if self.finish_stream_sign_into_with::<Blake3ServilBackend, ServilStreamHasher>(pass2, out) { Ok(()) } else { Err(SignError::StreamChanged) }
    }

    fn assemble_and_verify_with<B: SignBackend>(&self, r: &[u8; SALT_LEN], x: &[u8; 32], out: &mut [u8; EMBEDDED_SIG_LEN]) {
        self.assemble_once_with::<B>(r, x, out);
        #[cfg(feature = "glitch-hardening")]
        let d1 = B::hash_d_msg_framed(self.sk.public_seed(), &[], &out[..]);
        #[cfg(feature = "glitch-hardening")]
        out.fill(0);
        #[cfg(feature = "glitch-hardening")]
        self.assemble_once_with::<B>(r, x, out);
        #[cfg(feature = "glitch-hardening")]
        let d2 = B::hash_d_msg_framed(self.sk.public_seed(), &[], &out[..]);
        #[cfg(feature = "glitch-hardening")]
        let glitch_pair: Option<(&[u8; 32], &[u8; 32])> = Some((&d1, &d2));
        #[cfg(not(feature = "glitch-hardening"))]
        let glitch_pair: Option<(&[u8; 32], &[u8; 32])> = None;
        finalize_and_verify_sig_with::<B>(&self.vk, &self.cache[1], x, &out[..], glitch_pair);
    }

    pub(crate) fn assemble_once_with<B: SignBackend>(&self, r: &[u8; SALT_LEN], x: &[u8; 32], out: &mut [u8; EMBEDDED_SIG_LEN]) {
        let shape = Shape::EMBEDDED;
        let p = self.sk.public_seed();
        // Header (68 B): shape4 || P || R
        let s4 = shape.to_bytes();
        out[0] = s4[0];
        out[1] = s4[1];
        out[2] = s4[2];
        out[3] = s4[3];
        let mut i = 0usize;
        while i < KEY_LEN {
            out[4 + i] = p[i];
            out[36 + i] = r[i];
            i += 1;
        }

        let (fors_idx, j) = parse_selector(x, shape);
        let mut off = BASE_HEADER_LEN;
        let fors_root = fors_sign_compact_with::<B>(&self.sk, j, &fors_idx, out, off);
        off += FORS_SECTION_LEN;

        let leaf0 = (j & ((1u64 << EMB_H0) - 1)) as usize;
        let tree0 = j >> EMB_H0;
        let leaf1 = tree0 as usize;

        // Layer 0 (h = 9, 512 leaves)
        let l0_root = self.sign_subtree_compact_with::<B, EMB_H0>(0, tree0, EMB_H0 as u8, 0, leaf0, &fors_root, out, off);
        off += WOTS_LAYER_LEN + EMB_H0 * N;

        // Layer 1 (h = 13) using 2 KiB Flash / 4 KiB RAM cache (h = 6..=13): rebuild 64-leaf
        // pruned subtree and enforce C2 (pruned subtree root matches cache); C1 (cache[1] root
        // binding) and C3 (full path to root) are enforced by pre-release `VerifyCore`.
        let sub_idx = leaf1 >> COMPACT_CACHE_MIN_H;
        let local_target = leaf1 & (COMPACT_CACHE_SUB_LEAVES - 1);
        let sub_root = self.sign_subtree_compact_with::<B, COMPACT_CACHE_MIN_H>(1, 0, EMB_H1 as u8, sub_idx, local_target, &l0_root, out, off);
        let cached_sub = self.cache[heap_slot(EMB_H1, COMPACT_CACHE_MIN_H, sub_idx)];
        if !B::ct_eq_16(&sub_root, &cached_sub) {
            fail_stop!("BLINCS CompactSigningKey C2 pruned-subtree mismatch");
        }
        let auth1_off = off + WOTS_LAYER_LEN;
        let mut idx_up = sub_idx;
        let mut h = COMPACT_CACHE_MIN_H;
        while h < EMB_H1 {
            let sib = self.cache[heap_slot(EMB_H1, h, idx_up ^ 1)];
            write_node16(out, auth1_off + h * N, &sib);
            idx_up >>= 1;
            h += 1;
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn sign_subtree_compact_with<B: SignBackend, const SUB_H: usize>(
        &self,
        layer: u8,
        tree: u64,
        full_hl: u8,
        sub_idx: usize,
        local_target: usize,
        digest: &[u8; N],
        out: &mut [u8],
        layer_off: usize,
    ) -> [u8; N] {
        let p = self.sk.public_seed();
        let auth_off = layer_off + WOTS_LAYER_LEN;
        let pos_base = (tree << full_hl) + ((sub_idx as u64) << SUB_H);
        let mut slots = [[0u8; N]; SUB_H];
        let mut root = [0u8; N];
        let n_leaves = 1usize << SUB_H;
        let mut local = 0usize;
        while local < n_leaves {
            let wpk = if local == local_target {
                wots_sign_capture_with::<B>(&self.sk, layer, pos_base + local as u64, digest, out, layer_off)
            } else {
                wots_pk_single_with::<B>(&self.sk, layer, pos_base + local as u64)
            };
            merkle_push_auth::<B, SUB_H>(p, layer, tree, full_hl, sub_idx, local_target, local, wpk, &mut slots, &mut root, out, auth_off);
            local += 1;
        }
        root
    }
}
