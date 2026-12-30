//! BLINCS protocol parameters, indivisible 36-byte Core Secret, and two-step isolated `master`
//! KDF (`0xE:5 -> 0xE:4/1/0`) across Default `[10, 22]`, Embedded `[9, 13]`, and Expert shapes.

use blake3_servil_core::Mode;
use blake3_servil_core::throughput::Compressor;
use core::fmt;

#[cfg(all(feature = "std", feature = "glitch-hardening"))]
pub(crate) use blincs_verify::__internal::MAX_SIG_LEN;
#[cfg(feature = "glitch-hardening")]
pub(crate) use blincs_verify::__internal::ct_eq_slice;
pub(crate) use blincs_verify::__internal::{
    BASE_HEADER_LEN, FORS_A, FORS_K, FORS_SECTION_LEN, InvalidShape, KEY_LEN, N, Shape, T_H_SALT_IN, T_H_SALT_OUT, T_MASTER, T_PK_SEED, T_SK_PRF, T_SK_TREE,
    WOTS_LAYER_LEN, WOTS_LEN, WOTS_STEPS, compress_at_16, compute_vk, ct_eq, derive_k_msg, derive_x, fold11, framed_hasher, hash_framed_slice,
    parse_and_validate_header, parse_selector, quadfold64, t_fors_leaf, t_fors_node, t_fors_prf, t_ht_node, t_wots_chain, t_wots_prf, verify_core_from_x,
    wots_mt_unrank,
};
#[cfg(feature = "std")]
pub(crate) use blincs_verify::__internal::{FORS_T, MAX_LAYER_HEIGHT, t_wots_fold};
pub(crate) use blincs_verify::{EMBEDDED_SIG_LEN, MAX_CTX_LEN, SALT_LEN, VERIFYING_KEY_LEN};

/// Byte length of raw 256-bit secret entropy inside a 36-byte Core Secret (`32` bytes).
pub const ENTROPY_LEN: usize = 32;
/// Byte length of an indivisible BLINCS Core Secret (`shape4(4) || entropy(32)` = `36` bytes).
pub const CORE_SECRET_LEN: usize = 4 + ENTROPY_LEN;

/// Pack `(shape, entropy)` into an indivisible 36-byte Core Secret (`shape4(4) || entropy(32)`).
#[inline]
pub const fn pack_core_secret(shape: Shape, entropy: &[u8; ENTROPY_LEN]) -> [u8; CORE_SECRET_LEN] {
    let s4 = shape.to_bytes();
    let mut out = [0u8; CORE_SECRET_LEN];
    out[0] = s4[0];
    out[1] = s4[1];
    out[2] = s4[2];
    out[3] = s4[3];
    let mut i = 0;
    while i < ENTROPY_LEN {
        out[4 + i] = entropy[i];
        i += 1;
    }
    out
}

/// Error returned when decoding an indivisible 36-byte Core Secret (`shape4(4) || entropy(32)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InvalidCoreSecret {
    /// The 4-byte `shape4` prefix in `core_secret[0..4]` is not a valid Option 3 geometry.
    InvalidShape(InvalidShape),
    /// The `shape4` prefix is valid, but not supported by this fixed-profile key type
    /// (for example, [`crate::CompactSigningKey`] requires [`Shape::EMBEDDED`] `[9, 13]`).
    UnsupportedShape(Shape),
}

impl fmt::Display for InvalidCoreSecret {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidShape(e) => write!(f, "invalid BLINCS core secret shape4: {e}"),
            Self::UnsupportedShape(s) => write!(f, "unsupported BLINCS profile shape4 {:02x?} for this key type", s.to_bytes()),
        }
    }
}

impl core::error::Error for InvalidCoreSecret {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::InvalidShape(e) => Some(e),
            Self::UnsupportedShape(_) => None,
        }
    }
}

/// Error returned when reconstructing a signing key from `(core_secret, verifying_key, cache_bytes)`
/// whose `shape4`, cache length, or reconstructed root commitment `H_VK` does not match.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct InvalidCache;

impl fmt::Display for InvalidCache {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("BLINCS top-tree cache failed shape, length, or root commitment check")
    }
}

impl core::error::Error for InvalidCache {}

/// Crash-only fail-stop termination for detected runtime faults (corrupted cache, failed
/// pre-release `VerifyCore`, or `glitch-hardening` mismatch).
///
/// Performs zero I/O, spawns no threads, and touches no timers: under `std`, terminates
/// immediately via `std::process::abort()` so corrupted state can never be unwound or
/// continued via `catch_unwind`; under `#![no_std]`, panics so bare-metal `panic = "abort"`
/// builds trap immediately.
#[cold]
#[inline(never)]
pub(crate) fn fail_stop() -> ! {
    #[cfg(feature = "std")]
    {
        std::process::abort()
    }
    #[cfg(not(feature = "std"))]
    {
        panic!("BLINCS fatal integrity fault")
    }
}

/// Official Embedded `[9, 13]` layer heights derived from [`Shape::EMBEDDED`].
pub(crate) const EMB_H0: usize = Shape::EMBEDDED.height(0) as usize;
pub(crate) const EMB_H1: usize = Shape::EMBEDDED.height(1) as usize;

/// Embedded `CompactSigningKey` L1 upper binary-heap cache (`pCut = 6`, `h = 6..=13`,
/// 1-based slots `1..256` = `4 KiB` RAM; `128` frontier roots at `h = 6` = `2 KiB` Flash).
pub(crate) const COMPACT_CACHE_MIN_H: usize = 6;
pub(crate) const COMPACT_CACHE_SUB_LEAVES: usize = 1 << COMPACT_CACHE_MIN_H;
pub(crate) const COMPACT_CACHE_ROOTS: usize = 1 << (EMB_H1 - COMPACT_CACHE_MIN_H);
pub(crate) const COMPACT_CACHE_SLOTS: usize = COMPACT_CACHE_ROOTS * 2;
/// Byte length of [`crate::CompactSigningKey`]'s persistent Flash frontier cache
/// (`128` `h = 6` subtree roots = `2,048` B).
pub const COMPACT_CACHE_LEN: usize = COMPACT_CACHE_ROOTS * N;

/// Host `SigningKey` top-tree cache budget: up to `2^14 = 16,384` frontier roots (`256 KiB`
/// serialized, `32,768` 1-based heap slots = `512 KiB` RAM), giving `pCut = 8` for
/// Default `[10, 22]` and `pCut = 0` for Embedded `[9, 13]`.
#[cfg(feature = "std")]
pub(crate) const MAX_HOST_CACHE_LEVELS: usize = 14;

/// Host `TopCache` pruning height `pCut = h_top.saturating_sub(14)` for top layer height `h_top`.
#[cfg(feature = "std")]
#[inline(always)]
pub(crate) const fn host_top_cache_p_cut(h_top: usize) -> usize {
    h_top.saturating_sub(MAX_HOST_CACHE_LEVELS)
}

/// Expected byte length of [`crate::SigningKey::cache_bytes`] for `shape`
/// (`262,144` B = `256 KiB` for Default `[10, 22]`, `131,072` B = `128 KiB` for Embedded `[9, 13]`).
#[cfg(feature = "std")]
#[inline(always)]
pub const fn host_cache_len(shape: Shape) -> usize {
    let h_top = shape.height(shape.layers() - 1) as usize;
    let cache_h = h_top - host_top_cache_p_cut(h_top);
    N << cache_h
}

/// Map a layer node `(h, u)` (`h in 0..=hl`, `u < 2^(hl - h)`) to its canonical 1-based binary-heap
/// slot `2^(hl - h) + u` (`1` = root at `h = hl, u = 0`).
#[inline(always)]
pub(crate) const fn heap_slot(hl: usize, h: usize, u: usize) -> usize {
    (1usize << (hl - h)) + u
}

/// Working keys derived deterministically from an indivisible 36-byte Core Secret
/// (`shape4(4) || entropy(32)`) via the two-step isolated `master` KDF (`0xE:5 -> 0xE:4/1/0`).
#[derive(Clone)]
pub(crate) struct SecretKey {
    core_secret: [u8; CORE_SECRET_LEN],
    shape: Shape,
    p: [u8; KEY_LEN],
    sk_tree: [u8; KEY_LEN],
    sk_prf: [u8; KEY_LEN],
}

impl SecretKey {
    /// Validate `shape4 = core_secret[0..4]` and derive `(P, sk_tree, sk_prf)` via the two-step
    /// isolated `master` KDF (`master = thash32(entropy, shape4, 0xE:5)` -> empty-input
    /// Counter-PRG expansions `P (0xE:4)`, `sk_tree (0xE:1)`, `sk_prf (0xE:0)`).
    pub(crate) fn derive(core_secret: [u8; CORE_SECRET_LEN]) -> Result<Self, InvalidCoreSecret> {
        let shape4 = [core_secret[0], core_secret[1], core_secret[2], core_secret[3]];
        let shape = Shape::from_bytes(shape4).map_err(InvalidCoreSecret::InvalidShape)?;
        let mut entropy = [0u8; ENTROPY_LEN];
        entropy.copy_from_slice(&core_secret[4..CORE_SECRET_LEN]);

        // Step 1: intermediate `master` (never leaves `derive`; 14 BLAKE3 rounds from entropy to P).
        let ent_th = Compressor::new(Mode::Keyed(&entropy)).on_this_core();
        let master = *ent_th.compress_at(&shape4, T_MASTER).as_bytes();

        // Step 2: pure empty-input Counter-PRG expansions from `master`.
        let master_th = Compressor::new(Mode::Keyed(&master)).on_this_core();
        let p = *master_th.compress_at(&[], T_PK_SEED).as_bytes();
        let sk_tree = *master_th.compress_at(&[], T_SK_TREE).as_bytes();
        let sk_prf = *master_th.compress_at(&[], T_SK_PRF).as_bytes();
        Ok(Self { core_secret, shape, p, sk_tree, sk_prf })
    }

    #[inline(always)]
    pub(crate) fn core_secret(&self) -> &[u8; CORE_SECRET_LEN] {
        &self.core_secret
    }

    #[inline(always)]
    pub(crate) const fn shape(&self) -> Shape {
        self.shape
    }

    #[inline(always)]
    pub(crate) fn public_seed(&self) -> &[u8; KEY_LEN] {
        &self.p
    }

    #[cfg(feature = "std")]
    #[inline]
    pub(crate) fn pub_bulk(&self) -> Compressor {
        Compressor::new(Mode::Keyed(&self.p))
    }

    #[inline]
    pub(crate) fn pub_on_core(&self) -> Compressor {
        Compressor::new(Mode::Keyed(&self.p)).on_this_core()
    }

    #[inline]
    pub(crate) fn prf_on_core(&self) -> Compressor {
        Compressor::new(Mode::Keyed(&self.sk_prf)).on_this_core()
    }

    #[inline]
    fn sk_tree_hasher(&self, bulk: bool) -> Compressor {
        let th = Compressor::new(Mode::Keyed(&self.sk_tree));
        if bulk { th } else { th.on_this_core() }
    }

    /// Generate `out.len()` consecutive 16-byte FORS leaf secrets (`out.len()` even)
    /// starting at `(j, tree, 2 * start_pair)` via Round-0-hoisted 32 B folded Dual PRF.
    #[inline]
    pub(crate) fn fors_prf_range(&self, bulk: bool, j: u64, tree: u8, start_pair: u16, out: &mut [[u8; N]]) {
        assert_eq!(out.len() % 2, 0);
        let (pairs, rem) = out.as_flattened_mut().as_chunks_mut::<32>();
        debug_assert!(rem.is_empty());
        self.sk_tree_hasher(bulk).compress_counter_range(&[], t_fors_prf(j, tree, start_pair), pairs);
    }

    /// Generate `out.len()` consecutive 16-byte WOTS chain starts (`out.len()` even)
    /// starting at `(layer, pos_start, start_pair)` via SME2-contiguous Round-0-hoisted Dual PRF.
    #[inline]
    pub(crate) fn wots_prf_range(&self, bulk: bool, layer: u8, pos_start: u64, start_pair: u8, out: &mut [[u8; N]]) {
        assert_eq!(out.len() % 2, 0);
        let (pairs, rem) = out.as_flattened_mut().as_chunks_mut::<32>();
        debug_assert!(rem.is_empty());
        self.sk_tree_hasher(bulk).compress_counter_range(&[], t_wots_prf(layer, pos_start, start_pair), pairs);
    }
}
