//! BLINCS Option 3 + Design X signer parameters, indivisible `36`-byte Core Secret, unified
//! cache sizing (`256 KiB` Default `[10, 22]` / `2 KiB` Embedded `[9, 13]` shared between host
//! and MCU), explicit `SigningWorkspace`, and structural `SecretKey` isolation.

#[cfg(feature = "std")]
use blake3_servil_core::Mode;
#[cfg(feature = "std")]
use blake3_servil_core::throughput::Compressor;

#[cfg(feature = "std")]
pub(crate) use crate::backend::VerifyBackend;
pub(crate) use crate::backend::{Blake3ServilBackend, ServilStreamHasher, SignBackend, StreamHasher};
pub(crate) use blincs_verify::__internal::{
    BASE_HEADER_LEN, FORS_A, FORS_K, FORS_SECTION_LEN, FORS_T, KEY_LEN, N, SALT_LEN, T_H_SALT_IN, T_H_SALT_OUT, T_MASTER, T_PK_SEED, T_SK_PRF, T_SK_TREE,
    WOTS_LAYER_LEN, WOTS_LEN, WOTS_STEPS, compute_vk_with, derive_k_msg_with, derive_x_with, fold11_with, hash_d_msg_framed_with, parse_and_validate_header,
    parse_selector, quadfold64_with, t_fors_leaf, t_fors_node, t_fors_prf, t_ht_node, t_wots_chain, t_wots_prf, wots_mt_unrank,
};
#[cfg(feature = "std")]
pub(crate) use blincs_verify::__internal::{MAX_LAYER_HEIGHT, t_wots_fold};
pub(crate) use blincs_verify::{EMBEDDED_SIG_LEN, InvalidShape, MAX_CTX_LEN, Shape, VERIFYING_KEY_LEN};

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
    let mut i = 0usize;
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

impl core::fmt::Display for InvalidCoreSecret {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match *self {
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

impl core::fmt::Display for InvalidCache {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("BLINCS top-tree cache failed shape, length, or root commitment check")
    }
}

impl core::error::Error for InvalidCache {}

/// Crash-only fail-stop on detected signing integrity faults (hardware corruption or code bug).
/// Aborts unconditionally under `std` with zero I/O (never catchable by `catch_unwind`) and
/// panics into the target `#[panic_handler]` on `#![no_std]` builds.
macro_rules! fail_stop {
    ($msg:literal) => {{
        #[cfg(feature = "std")]
        ::std::process::abort();
        #[cfg(not(feature = "std"))]
        panic!($msg);
    }};
}
pub(crate) use fail_stop;

/// Constant-time byte-slice equality check (returns `false` immediately on length mismatch).
#[inline]
pub(crate) fn ct_eq_bytes(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut diff = 0u8;
    let mut i = 0usize;
    while i < a.len() {
        diff |= a[i] ^ b[i];
        i += 1;
    }
    let diff = core::hint::black_box(diff);
    diff == 0
}

/// Copy 16 bytes into `out[off..off + 16]` without nested mutable slice borrows (Aeneas-clean).
#[inline(always)]
pub(crate) fn write_node16(out: &mut [u8], off: usize, node: &[u8; N]) {
    let mut i = 0usize;
    while i < N {
        out[off + i] = node[i];
        i += 1;
    }
}

/// Pack two 16-byte nodes into a 32-byte parent-hash input block.
#[inline(always)]
pub(crate) fn pack_pair16(a: &[u8; N], b: &[u8; N]) -> [u8; 32] {
    [
        a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9], a[10], a[11], a[12], a[13], a[14], a[15], b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7],
        b[8], b[9], b[10], b[11], b[12], b[13], b[14], b[15],
    ]
}

/// Official Embedded `[9, 13]` layer heights derived from [`Shape::EMBEDDED`].
pub(crate) const EMB_H0: usize = Shape::EMBEDDED.height(0) as usize;
pub(crate) const EMB_H1: usize = Shape::EMBEDDED.height(1) as usize;

/// Unified top-layer frontier cache policy shared between host `SigningKey` and MCU
/// `CompactSigningKey`:
/// - Target minimum subtree cut height `MIN_CACHE_CUT_H = 6` (each assembly pass rebuilds
///   `2^p_cut` top-layer leaves: `64` for Embedded `[9, 13]`, `256` for Default `[10, 22]`),
/// - Maximum cached upper heap depth `MAX_CACHE_LEVELS = 14` (`<= 16,384` roots = `256 KiB`
///   serialized frontier / `512 KiB` RAM).
///
/// This produces the exact same persistent cache format on both host and MCU:
/// - Default `[10, 22]` (`h_top = 22`): `cache_h = 14`, `p_cut = 8` (`256 KiB` frontier / `512 KiB` RAM)
/// - Embedded `[9, 13]` (`h_top = 13`): `cache_h = 7`, `p_cut = 6` (`2 KiB` frontier / `4 KiB` RAM)
pub(crate) const MIN_CACHE_CUT_H: usize = 6;
pub(crate) const MAX_CACHE_LEVELS: usize = 14;
pub(crate) const COMPACT_CACHE_MIN_H: usize = MIN_CACHE_CUT_H;
pub(crate) const COMPACT_CACHE_SUB_LEAVES: usize = 1 << COMPACT_CACHE_MIN_H;
pub(crate) const COMPACT_CACHE_ROOTS: usize = 1 << (EMB_H1 - COMPACT_CACHE_MIN_H);
pub(crate) const COMPACT_CACHE_SLOTS: usize = COMPACT_CACHE_ROOTS * 2;

/// Byte length of [`crate::CompactSigningKey`]'s persistent Flash frontier cache
/// (`128` `h = 6` subtree roots = `2,048` B; identical to `cache_len(Shape::EMBEDDED)`).
pub const COMPACT_CACHE_LEN: usize = COMPACT_CACHE_ROOTS * N;

/// Unified top-layer pruning height `p_cut = h_top - min(14, h_top.saturating_sub(6))`.
/// Always satisfies `1 <= p_cut <= h_top` and `h_top - p_cut <= 14` for every valid shape.
#[inline(always)]
pub(crate) const fn cache_p_cut(h_top: usize) -> usize {
    let cache_h = if h_top > MIN_CACHE_CUT_H {
        let avail = h_top - MIN_CACHE_CUT_H;
        if avail < MAX_CACHE_LEVELS { avail } else { MAX_CACHE_LEVELS }
    } else {
        0
    };
    h_top - cache_h
}

/// Exact byte length of the serialized top-tree frontier cache for `shape` (`262,144` B = `256 KiB`
/// for Official Default `[10, 22]`, `2,048` B = `2 KiB` for Official Embedded `[9, 13]` on both
/// host `SigningKey` and `#![no_std]` `CompactSigningKey`).
#[inline(always)]
pub const fn cache_len(shape: Shape) -> usize {
    let h_top = shape.height(shape.layers() - 1) as usize;
    let cache_h = h_top - cache_p_cut(h_top);
    N << cache_h
}

const _: () = {
    assert!(cache_len(Shape::DEFAULT) == 262_144);
    assert!(cache_len(Shape::EMBEDDED) == COMPACT_CACHE_LEN && COMPACT_CACHE_LEN == 2_048);
};

/// Map a layer node `(h, u)` (`h in 0..=hl`, `u < 2^(hl - h)`) to its canonical 1-based binary-heap
/// slot `2^(hl - h) + u` (`1` = root at `h = hl, u = 0`).
#[inline(always)]
pub(crate) const fn heap_slot(hl: usize, h: usize, u: usize) -> usize {
    (1usize << (hl - h)) + u
}

/// Reusable caller-owned scratch workspace (`544 KiB`, 2 heap allocations, zero `thread_local!`)
/// shared across FORS and WOTS/hypertree phases of host [`crate::SigningKey`] signing.
///
/// **Confidentiality:** after signing, the workspace retains intermediate one-time secret chain
/// seeds from the active subtree tile. Treat `SigningWorkspace` with the same confidentiality
/// isolation as [`crate::SigningKey`] and never share or expose it across separate tenants.
#[cfg(feature = "std")]
pub struct SigningWorkspace {
    /// Two `256 KiB` (`16,384` x `16 B`) ping-pong node buffers packed into one `512 KiB` slab.
    pub(crate) nodes: Box<[[u8; N]]>,
    /// `4,096` counter slots (`32 KiB`) for tiled `QuadFold64` and fused FORS waves.
    pub(crate) ctrs: Box<[u64]>,
}

#[cfg(feature = "std")]
impl SigningWorkspace {
    pub(crate) const HALF_NODES: usize = 256 * WOTS_LEN; // 16,384 nodes = 256 KiB

    /// Allocate a reusable `544 KiB` signing workspace (eliminates per-sign scratch allocations;
    /// host `SigningKey::sign` allocates only the returned `Signature`).
    pub fn new() -> Self {
        Self { nodes: vec![[0u8; N]; Self::HALF_NODES * 2].into_boxed_slice(), ctrs: vec![0u64; 256 * 16].into_boxed_slice() }
    }

    #[inline]
    pub(crate) fn split_halves(&mut self) -> (&mut [[u8; N]], &mut [[u8; N]], &mut [u64]) {
        let (a, b) = self.nodes.split_at_mut(Self::HALF_NODES);
        (a, b, &mut self.ctrs)
    }
}

#[cfg(feature = "std")]
impl Default for SigningWorkspace {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(feature = "std")]
impl core::fmt::Debug for SigningWorkspace {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("SigningWorkspace { .. }")
    }
}

/// Shape-bound working keys derived deterministically from an indivisible 36-byte Core Secret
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
    /// Infallible derivation from an already-validated `shape` and 32-byte `entropy` via the
    /// two-step isolated `master` KDF (`0xE:5 -> 0xE:4/1/0`) over `B: SignBackend`.
    pub(crate) fn from_parts_with<B: SignBackend>(shape: Shape, entropy: &[u8; ENTROPY_LEN]) -> Self {
        let core_secret = pack_core_secret(shape, entropy);
        let shape4 = shape.to_bytes();
        // Step 1: intermediate `master` (never leaves `from_parts_with`; 14 BLAKE3 rounds from entropy to P).
        let master = B::thash32_in4(entropy, &shape4, T_MASTER);
        // Step 2: pure empty-input Counter-PRG expansions from `master`.
        let p = B::thash32_in0(&master, T_PK_SEED);
        let sk_tree = B::thash32_in0(&master, T_SK_TREE);
        let sk_prf = B::thash32_in0(&master, T_SK_PRF);
        Self { core_secret, shape, p, sk_tree, sk_prf }
    }

    /// Validate `shape4 = core_secret[0..4]` and derive `(P, sk_tree, sk_prf)` via the two-step
    /// isolated `master` KDF over `B: SignBackend`.
    pub(crate) fn derive_with<B: SignBackend>(core_secret: [u8; CORE_SECRET_LEN]) -> Result<Self, InvalidCoreSecret> {
        let shape4 = [core_secret[0], core_secret[1], core_secret[2], core_secret[3]];
        let shape = match Shape::from_bytes(shape4) {
            Ok(s) => s,
            Err(e) => return Err(InvalidCoreSecret::InvalidShape(e)),
        };
        let mut entropy = [0u8; ENTROPY_LEN];
        let mut i = 0usize;
        while i < ENTROPY_LEN {
            entropy[i] = core_secret[4 + i];
            i += 1;
        }
        Ok(Self::from_parts_with::<B>(shape, &entropy))
    }

    #[inline(always)]
    pub(crate) fn core_secret(&self) -> &[u8; CORE_SECRET_LEN] {
        &self.core_secret
    }

    #[inline(always)]
    pub(crate) fn shape(&self) -> Shape {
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

    #[cfg(feature = "std")]
    #[inline]
    pub(crate) fn pub_on_core(&self) -> Compressor {
        Compressor::new(Mode::Keyed(&self.p)).on_this_core()
    }

    #[cfg(feature = "std")]
    #[inline]
    fn sk_tree_hasher(&self, bulk: bool) -> Compressor {
        let th = Compressor::new(Mode::Keyed(&self.sk_tree));
        if bulk { th } else { th.on_this_core() }
    }

    /// Derive `K_in = thash(sk_prf, fresh_entropy, 0x3:0, 32)` over parametric backend `B: SignBackend`.
    #[inline]
    pub(crate) fn derive_k_in_with<B: SignBackend>(&self, fresh_entropy: &[u8; SALT_LEN]) -> [u8; KEY_LEN] {
        B::thash32_in32(&self.sk_prf, fresh_entropy, T_H_SALT_IN)
    }

    /// Finalize `R = thash(sk_prf, D_salt || fresh_entropy, 0x2:0, 32)` over parametric backend `B: SignBackend`.
    #[inline]
    pub(crate) fn finalize_salt_with<B: SignBackend>(&self, d_salt: &[u8; 32], fresh_entropy: &[u8; SALT_LEN]) -> [u8; SALT_LEN] {
        let mut blk64 = [0u8; 64];
        let mut i = 0usize;
        while i < 32 {
            blk64[i] = d_salt[i];
            blk64[32 + i] = fresh_entropy[i];
            i += 1;
        }
        B::thash32_in64(&self.sk_prf, &blk64, T_H_SALT_OUT)
    }

    /// Derive `R` via 3-call `Hedged-1-NMAC` (`HPRF`) over `(ctx, message)` using `fresh_entropy`
    /// over parametric backend `B: SignBackend`.
    pub(crate) fn derive_salt_slice_with<B: SignBackend>(&self, fresh_entropy: &[u8; SALT_LEN], ctx: &[u8], message: &[u8]) -> [u8; SALT_LEN] {
        assert!(ctx.len() <= MAX_CTX_LEN, "BLINCS context exceeds 255 bytes");
        let k_in = self.derive_k_in_with::<B>(fresh_entropy);
        let d_salt = B::hash_d_salt_framed(&k_in, ctx, message);
        self.finalize_salt_with::<B>(&d_salt, fresh_entropy)
    }

    /// Generate 4 consecutive 16-byte FORS leaf secrets via 2 Dual-PRF calls over backend `B`.
    #[inline]
    pub(crate) fn fors_prf_4_with<B: SignBackend>(&self, j: u64, tree: u8, start_pair: u16) -> [[u8; N]; 4] {
        B::fors_prf_4(&self.sk_tree, t_fors_prf(j, tree, start_pair))
    }

    /// Generate all 64 16-byte WOTS chain starts via 32 Dual-PRF calls over backend `B`.
    #[inline]
    pub(crate) fn wots_prf_64_with<B: SignBackend>(&self, layer: u8, pos: u64) -> [[u8; N]; WOTS_LEN] {
        B::wots_prf_64(&self.sk_tree, t_wots_prf(layer, pos, 0))
    }

    /// Generate `out.len()` consecutive 16-byte FORS leaf secrets (`out.len()` even)
    /// starting at `(j, tree, 2 * start_pair)` via Round-0-hoisted 32 B folded Dual PRF.
    #[cfg(feature = "std")]
    #[inline]
    pub(crate) fn fors_prf_range(&self, bulk: bool, j: u64, tree: u8, start_pair: u16, out: &mut [[u8; N]]) {
        assert_eq!(out.len() % 2, 0);
        let (pairs, rem) = out.as_flattened_mut().as_chunks_mut::<32>();
        debug_assert!(rem.is_empty());
        self.sk_tree_hasher(bulk).compress_counter_range(&[], t_fors_prf(j, tree, start_pair), pairs);
    }

    /// Generate `out.len()` consecutive 16-byte WOTS chain starts (`out.len()` even)
    /// starting at `(layer, pos_start, start_pair)` via SME2-contiguous Round-0-hoisted Dual PRF.
    #[cfg(feature = "std")]
    #[inline]
    pub(crate) fn wots_prf_range(&self, bulk: bool, layer: u8, pos_start: u64, start_pair: u8, out: &mut [[u8; N]]) {
        assert_eq!(out.len() % 2, 0);
        let (pairs, rem) = out.as_flattened_mut().as_chunks_mut::<32>();
        debug_assert!(rem.is_empty());
        self.sk_tree_hasher(bulk).compress_counter_range(&[], t_wots_prf(layer, pos_start, start_pair), pairs);
    }
}
