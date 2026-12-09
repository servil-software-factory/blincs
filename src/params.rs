use blake3_servil_core::throughput::TreeHasher;
use blake3_servil_core::{Hash, Mode, OutputReader, convenience, initialize};

/// Byte length of a `Signet` / [`crate::CompactSignet`] persisted master seed (`32` bytes).
pub const SEED_LEN: usize = 32;
/// Byte length of a [`crate::SignetId`] wire encoding (`32` bytes: `vk = K_V`).
pub(crate) const SIGNET_ID_LEN: usize = blincs_verify::SIGNET_ID_LEN;
/// Byte length of a `BLINCS-128` (`PID = 0x63`) [`crate::Imprint`] (`6,520` bytes).
pub const IMPRINT_LEN: usize = blincs_verify::IMPRINT_LEN;

// Single source of truth for all shared `BLINCS-128` (`PID = 0x63`) wire constants,
// domain separators, and counter constructors lives in `blincs_verify::__internal`.
#[cfg(all(test, feature = "std"))]
pub(crate) use blincs_verify::__internal::t_h_commit;
#[cfg(feature = "std")]
pub(crate) use blincs_verify::__internal::{CKPT_COUNT, GRIND_F_MASK};
pub(crate) use blincs_verify::__internal::{
    CTR_W_LIMIT, FORS_A, FORS_K, FORS_T, H_L0, H_L1, H_L2, HT_LAYERS, HYPER_BITS, HYPER_MASK, N, PID_SHIFTED, PK_SEED_LEN, SALT_LEN, TOP_LOW_H, WAVE_LANES,
    WIRE_CKPTS_OFF, WIRE_CTR_F_OFF, WIRE_CTR_W_OFF, WIRE_FORS_LEAVES_OFF, WIRE_MERKLE_OFF, WIRE_PK_SEED_OFF, WIRE_SALT_OFF, WIRE_WOTS_OFF, WOTS_LEN,
    WOTS_SIGMA, WOTS_STEPS, compress_at_n, expand_pub_key, fold_h_commit, ht_coords, t_fors_leaf, t_fors_node, t_h_subset, t_h_wots, t_ht_node, t_k_1, t_k_v,
    t_wots_chain, t_wots_otk,
};

pub(crate) const TOP_HIGH_H: usize = H_L2 - TOP_LOW_H;
pub(crate) const L2_LEAVES: usize = 1 << H_L2;

// Host L2 internal Merkle cache (`h = 1..=16`, binary-heap slots `1..65_536`, 1.0 MiB;
// fits inside Zen 5 L2 and halves per-key RAM while computing only 1 sibling L2 leaf on Sign).
#[cfg(feature = "std")]
pub(crate) const HOST_TOP_SLOTS: usize = L2_LEAVES;

// Embedded `CompactSignet` L2 upper Merkle cache (`h = 7..=16`, binary-heap slots `1..1_024`, 16 KiB).
pub(crate) const COMPACT_CACHE_MIN_H: usize = 7;
pub(crate) const COMPACT_CACHE_SUB_LEAVES: usize = 1 << COMPACT_CACHE_MIN_H;
pub(crate) const COMPACT_CACHE_SLOTS: usize = 1 << (H_L2 - COMPACT_CACHE_MIN_H + 1);
/// Byte length of [`crate::CompactSignet`]'s serialized top-layer Merkle cache (`16,384` bytes).
pub const TOP_CACHE_LEN: usize = COMPACT_CACHE_SLOTS * N;

/// Map layer-2 node `(h, u)` (`h in 0..=H_L2`, `u in 0..2^(H_L2 - h)`) to its canonical
/// 1-indexed binary-heap slot (`1` = root at `h = H_L2, u = 0`).
#[inline]
pub(crate) const fn top_heap_slot(h: usize, u: usize) -> usize {
    (1usize << (H_L2 - h)) + u
}

pub(crate) const WOTS_W: usize = 4;
pub(crate) const WOTS_QUADS: usize = WOTS_LEN / 4;
pub(crate) const FORS_TOTAL_LEAVES: usize = FORS_K * FORS_T;
pub(crate) const FORS_TOTAL_QUADS: usize = FORS_TOTAL_LEAVES / 4;

pub(crate) const WOTS_LAYER_LEN: usize = WOTS_LEN * N;
pub(crate) const WAVE_OFFS: [usize; FORS_A] = [
    WIRE_MERKLE_OFF,
    WIRE_MERKLE_OFF + 20 * N,
    WIRE_MERKLE_OFF + 40 * N,
    WIRE_MERKLE_OFF + 60 * N,
    WIRE_MERKLE_OFF + 80 * N,
    WIRE_MERKLE_OFF + 100 * N,
    WIRE_MERKLE_OFF + 120 * N,
    WIRE_MERKLE_OFF + 140 * N,
    WIRE_MERKLE_OFF + 159 * N,
    WIRE_MERKLE_OFF + 175 * N,
];
pub(crate) const TOTAL_SIBLINGS: usize = FORS_K * FORS_A + HYPER_BITS;
pub(crate) const MERKLE_SECTION_LEN: usize = TOTAL_SIBLINGS * N;

// Signer-only secret PRF domains (`0x4`, `0x8`, `0xD`); public domains live in `blincs-verify`.
pub(crate) const DOM_FORS_PRF: u64 = 0x4;
pub(crate) const DOM_WOTS_PRF: u64 = 0x8;
pub(crate) const DOM_KDF_SALT: u64 = 0xD;
pub(crate) const MAX_STD_XOF_COUNTER: u64 = 1u64 << 58;

#[inline]
pub(crate) const fn t_fors_prf(j: u32, quad: u16) -> u64 {
    (DOM_FORS_PRF << 54) | PID_SHIFTED | ((j as u64) << 12) | (quad as u64)
}

#[inline]
pub(crate) const fn t_wots_prf(layer: u8, gi: u32, quad: u8) -> u64 {
    (DOM_WOTS_PRF << 54) | PID_SHIFTED | ((layer as u64) << 35) | ((gi as u64) << 4) | (quad as u64)
}

#[inline]
pub(crate) const fn t_kdf_salt() -> u64 {
    (DOM_KDF_SALT << 54) | PID_SHIFTED
}

const _: () = {
    assert!(HYPER_BITS == 31);
    assert!(H_L0 == 7 && H_L1 == 8 && H_L2 == 16 && TOP_LOW_H == 8 && TOP_HIGH_H == 8);
    assert!(COMPACT_CACHE_SLOTS == 1_024 && TOP_CACHE_LEN == 16_384);
    assert!(top_heap_slot(H_L2, 0) == 1);
    assert!(WOTS_W == (WOTS_STEPS as usize) + 1 && WOTS_LEN == 64 && WOTS_QUADS == 16 && WOTS_SIGMA == 72);
    assert!(FORS_K == 16 && FORS_A == 10 && FORS_T == 1_024 && FORS_TOTAL_LEAVES == 16_384 && FORS_TOTAL_QUADS == 4_096);
    assert!(TOTAL_SIBLINGS == 191 && MERKLE_SECTION_LEN == 3_056);
    assert!(WIRE_SALT_OFF == 0 && WIRE_PK_SEED_OFF == 32 && WIRE_CTR_F_OFF == 56 && WIRE_CTR_W_OFF == 60);
    assert!(WIRE_CKPTS_OFF == 72 && WIRE_FORS_LEAVES_OFF == 136 && WIRE_WOTS_OFF == 392 && WIRE_MERKLE_OFF == 3_464 && IMPRINT_LEN == 6_520);
    // Verify maximum counter in every domain stays strictly below 2^58 (standard BLAKE3 XOF range).
    assert!(t_kdf_salt() < MAX_STD_XOF_COUNTER);
    assert!(t_fors_prf(HYPER_MASK, 4_095) < MAX_STD_XOF_COUNTER);
    assert!(t_h_wots(2, HYPER_MASK, CTR_W_LIMIT - 1) < MAX_STD_XOF_COUNTER);
    assert!(t_ht_node(2, (1u32 << 24) - 1, 16, 32_767) < MAX_STD_XOF_COUNTER);
    // Verify wave lane counts sum to TOTAL_SIBLINGS exactly.
    let mut sum = 0usize;
    let mut i = 0usize;
    while i < FORS_A {
        sum += WAVE_LANES[i];
        i += 1;
    }
    assert!(sum == TOTAL_SIBLINGS);
};

// Key-derivation contexts (`BLINCS-128`, `PID = 0x63`).
pub(crate) const CTX_SECRET_SEED: &str = "BLINCS-BLAKE3-q1e9-128-w4c72-f16a10-t4-7-8-16 secret seed";
pub(crate) const CTX_PUBLIC_SEED: &str = "BLINCS-BLAKE3-q1e9-128-w4c72-f16a10-t4-7-8-16 public seed";
#[cfg(feature = "std")]
pub(crate) const CTX_GENERATE_SIGNET: &str = "BLINCS-BLAKE3-q1e9-128-w4c72-f16a10-t4-7-8-16 generate signet";
#[cfg(feature = "std")]
pub(crate) const CTX_MIX: &str = "BLINCS 2026-12-08 randomness: mix";
#[cfg(feature = "std")]
pub(crate) const CTX_NEXT_SEED: &str = "BLINCS 2026-12-08 randomness: next seed";
#[cfg(feature = "std")]
pub(crate) const CTX_RUN_KEY: &str = "BLINCS 2026-12-08 randomness: key of this run";
#[cfg(feature = "std")]
pub(crate) const CTX_KEYGEN_KEY: &str = "BLINCS 2026-12-08 randomness: keygen key";

#[inline]
pub(crate) fn ensure_init() {
    initialize();
}

#[inline]
pub(crate) fn derive_key(context: &str, material: &[u8]) -> [u8; 32] {
    *convenience::hash_with(Mode::DeriveKey(context), material).as_bytes()
}

#[cfg(feature = "std")]
#[inline]
pub(crate) fn first_n(full: &[u8; 32]) -> [u8; N] {
    let mut out = [0u8; N];
    out.copy_from_slice(&full[..N]);
    out
}

#[inline]
pub(crate) fn first_pk_seed(full: &[u8; 32]) -> [u8; PK_SEED_LEN] {
    let mut out = [0u8; PK_SEED_LEN];
    out.copy_from_slice(&full[..PK_SEED_LEN]);
    out
}

/// Shared crash-only signing epilogue: runs `sign_pass` (twice with constant-time digest compare
/// under `glitch-hardening`), then runs pre-release `verify` before returning the signature.
pub(crate) fn finalize_imprint(
    out: &mut [u8; IMPRINT_LEN],
    mut sign_pass: impl FnMut(&mut [u8; IMPRINT_LEN]),
    verify: impl FnOnce(&[u8; IMPRINT_LEN]) -> bool,
) {
    sign_pass(out);
    #[cfg(feature = "glitch-hardening")]
    {
        let h1 = *convenience::hash(out).as_bytes();
        sign_pass(out);
        let h2 = *convenience::hash(out).as_bytes();
        assert!(Hash::from_bytes(core::hint::black_box(h1)) == core::hint::black_box(h2), "BLINCS glitch-hardening: two signing passes disagreed");
    }
    assert!(verify(out), "BLINCS pre-release self-verify failed");
}

/// Signer-side public key parameters (`pk_seed`, `pub_key`, and `vk = K_V`).
#[derive(Clone, Copy)]
pub(crate) struct PublicKey {
    pk_seed: [u8; PK_SEED_LEN],
    pub_key: [u8; 32],
    vk: [u8; SIGNET_ID_LEN],
}

impl PublicKey {
    pub(crate) fn from_root(pk_seed: [u8; PK_SEED_LEN], root: [u8; N]) -> Self {
        ensure_init();
        let pub_key = expand_pub_key(&pk_seed);
        let vk = *TreeHasher::new(Mode::Keyed(&pub_key)).on_this_core().compress_at(&root, t_k_v()).as_bytes();
        Self { pk_seed, pub_key, vk }
    }

    pub(crate) fn from_pk_seed_and_vk(pk_seed: [u8; PK_SEED_LEN], vk: [u8; SIGNET_ID_LEN]) -> Self {
        ensure_init();
        let pub_key = expand_pub_key(&pk_seed);
        Self { pk_seed, pub_key, vk }
    }

    #[inline]
    pub(crate) fn pk_seed(&self) -> &[u8; PK_SEED_LEN] {
        &self.pk_seed
    }

    #[inline]
    pub(crate) fn vk_bytes(&self) -> [u8; SIGNET_ID_LEN] {
        self.vk
    }

    #[cfg(all(test, feature = "std"))]
    #[inline]
    pub(crate) fn pub_key(&self) -> [u8; 32] {
        self.pub_key
    }

    #[cfg(feature = "std")]
    #[inline]
    pub(crate) fn pub_bulk(&self) -> TreeHasher {
        TreeHasher::new(Mode::Keyed(&self.pub_key))
    }

    #[inline]
    pub(crate) fn pub_on_core(&self) -> TreeHasher {
        TreeHasher::new(Mode::Keyed(&self.pub_key)).on_this_core()
    }

    #[cfg(feature = "std")]
    #[inline]
    pub(crate) fn kv_bulk(&self) -> TreeHasher {
        TreeHasher::new(Mode::Keyed(&self.vk))
    }

    #[inline]
    pub(crate) fn kv_on_core(&self) -> TreeHasher {
        TreeHasher::new(Mode::Keyed(&self.vk)).on_this_core()
    }

    #[inline]
    pub(crate) fn derive_k1(&self, r: &[u8; SALT_LEN]) -> [u8; 32] {
        *self.kv_on_core().compress_at(r, t_k_1()).as_bytes()
    }
}

/// Secret signing key `S` (32 B) plus prepared empty-input keyed XOF reader, encapsulating
/// every secret-domain BLAKE3 call (`0x4`, `0x8`, `0xD`).
#[derive(Clone)]
pub(crate) struct SecretKey {
    key: [u8; 32],
    xof: OutputReader,
}

#[inline(never)]
fn init_secret_xof(key: &[u8; 32]) -> OutputReader {
    convenience::Hasher::new(Mode::Keyed(key), Some(0)).finalize_xof()
}

impl SecretKey {
    pub(crate) fn from_seed(seed: &[u8; SEED_LEN]) -> Self {
        ensure_init();
        let key = derive_key(CTX_SECRET_SEED, seed);
        let xof = init_secret_xof(&key);
        Self { key, xof }
    }

    /// Derive the 32-byte hedged salt key `K_salt` (`0xD KDF_SALT`: `vk(32) || opt_rand(32)`).
    #[inline]
    pub(crate) fn derive_k_salt(&self, vk: &[u8; SIGNET_ID_LEN], opt_rand: &[u8; 32]) -> [u8; 32] {
        let mut blk = [0u8; 64];
        blk[..32].copy_from_slice(vk);
        blk[32..64].copy_from_slice(opt_rand);
        *TreeHasher::new(Mode::Keyed(&self.key)).on_this_core().compress_at(&blk, t_kdf_salt()).as_bytes()
    }

    /// Generate `out_leaves.len()` (multiple of 4) consecutive `FORS_PRF` secrets using standard
    /// 64-byte BLAKE3 keyed XOF blocks (`4 x 16 B` secrets per compression).
    #[inline]
    pub(crate) fn fors_prf_range(&self, j: u32, start_quad: u16, out_leaves: &mut [[u8; N]]) {
        assert!(out_leaves.len().is_multiple_of(4));
        assert!(usize::from(start_quad) + (out_leaves.len() / 4) <= FORS_TOTAL_QUADS);
        let mut reader = self.xof.clone();
        reader.set_position(t_fors_prf(j, start_quad) << 6);
        reader.fill(out_leaves.as_flattened_mut());
    }

    /// Generate `out_leaves.len()` (multiple of 4) consecutive `WOTS_PRF` secrets using standard
    /// 64-byte BLAKE3 keyed XOF blocks (`4 x 16 B` secrets per compression; each WOTS key occupies
    /// 16 consecutive quads).
    #[inline]
    pub(crate) fn wots_prf_range(&self, layer: u8, gi_start: u32, start_quad: u8, out_leaves: &mut [[u8; N]]) {
        assert!(out_leaves.len().is_multiple_of(4));
        let mut reader = self.xof.clone();
        reader.set_position(t_wots_prf(layer, gi_start, start_quad) << 6);
        reader.fill(out_leaves.as_flattened_mut());
    }
}

/// Hypertree coordinates derived from the 31-bit address `j`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct HtCoords {
    pub(crate) j: u32,
    pub(crate) gi: [u32; HT_LAYERS],
    pub(crate) tree: [u32; HT_LAYERS],
    pub(crate) leaf: [u16; HT_LAYERS],
}

impl HtCoords {
    #[inline]
    pub(crate) fn from_j(j: u32) -> Self {
        let j = j & HYPER_MASK;
        let (gi, tree, leaf) = ht_coords(j);
        Self { j, gi, tree, leaf }
    }
}

/// Constant-time equality over two 32-byte digests via `blake3-servil-core`'s branchless `Hash::eq`.
#[inline]
pub(crate) fn ct_eq_32(a: &[u8; 32], b: &[u8; 32]) -> bool {
    Hash::from_bytes(*a) == *b
}
