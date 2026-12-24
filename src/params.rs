//! Option 3 + SME2-Contiguous Design X protocol parameters & shape-bound `SecretKey`
//! (strictly Volatile side: `has_e_hi = false`; unified verifier in `blincs-verify` handles all shapes).

use crate::engine::{Dispatch, HashEngine};
use blake3_servil_core::Mode;
use blake3_servil_core::convenience::Hasher;
use blake3_servil_core::throughput::TreeHasher;

#[cfg(feature = "std")]
pub(crate) use blincs_verify::__internal::t_wots_fold;
pub(crate) use blincs_verify::__internal::{
    T_H_SALT_IN, T_H_SALT_OUT, T_PK_SEED, T_SK_PRF, T_SK_TREE, compute_vk, ct_eq_16, ct_eq_24, ct_eq_32, derive_k_msg, derive_x, ensure_init, fold11,
    hash_d_msg_slice, parse_and_validate_header, parse_selector, quadfold64, t_fors_leaf, t_fors_node, t_fors_prf, t_ht_node, t_wots_chain, t_wots_prf,
    verify_core_from_x, wots_mt_unrank,
};
pub(crate) use blincs_verify::{
    BASE_HEADER_LEN, FORS_A, FORS_K, FORS_SECTION_LEN, FORS_T, KEY_LEN, MAX_CTX_LEN, N, SALT_LEN, SIGNET_ID_LEN, Shape, VOLATILE_SIG_LEN, WOTS_LAYER_LEN,
    WOTS_LEN, WOTS_STEPS,
};

/// Byte length of a BLINCS Option 3 master secret seed (`32` bytes).
pub const SEED_LEN: usize = 32;

/// Canonical Volatile `[10, 10, 14]` layer heights (`h_0 = 10, h_1 = 10, h_2 = 14`, `H = 34`).
pub(crate) const VOL_H0: usize = 10;
pub(crate) const VOL_H1: usize = 10;
pub(crate) const VOL_H2: usize = 14;
pub(crate) const VOL_L2_LEAVES: usize = 1 << VOL_H2;

/// Embedded `CompactSignet` L2 upper binary-heap cache (`h = 7..=14`, 1-based slots `1..256`, `4 KiB`).
pub(crate) const COMPACT_CACHE_MIN_H: usize = 7;
pub(crate) const COMPACT_CACHE_SUB_LEAVES: usize = 1 << COMPACT_CACHE_MIN_H;
/// Number of 16-byte slots in [`crate::CompactSignet`]'s indexed top-layer (`h = 7..=14`) Merkle cache.
pub const TOP_CACHE_SLOTS: usize = 1 << (VOL_H2 - COMPACT_CACHE_MIN_H + 1);
/// Byte length of [`crate::CompactSignet`]'s indexed top-layer Merkle cache (`4,096` B).
pub const TOP_CACHE_LEN: usize = TOP_CACHE_SLOTS * N;

/// Map a layer node `(h, u)` (`h in 0..=hl`, `u < 2^(hl - h)`) to its canonical 1-based binary-heap
/// slot `2^(hl - h) + u` (`1` = root at `h = hl, u = 0`).
#[inline(always)]
pub(crate) const fn heap_slot(hl: usize, h: usize, u: usize) -> usize {
    (1usize << (hl - h)) + u
}

/// Shape-bound working keys derived deterministically from `(master_seed, shape4)` via `0xE:4/1/0`.
#[derive(Clone)]
pub(crate) struct SecretKey {
    master_seed: [u8; SEED_LEN],
    shape: Shape,
    p: [u8; KEY_LEN],
    sk_tree: [u8; KEY_LEN],
    sk_prf: [u8; KEY_LEN],
}

impl SecretKey {
    /// Derive `(P, sk_tree, sk_prf)` from `(master_seed, shape)` using Design X `0xE:4/1/0`.
    /// Rejects non-Volatile shapes (`has_e_hi = true`) — strictly Volatile side only.
    pub(crate) fn derive(master_seed: [u8; SEED_LEN], shape: Shape) -> Self {
        assert!(!shape.has_e_hi(), "Volatile signer requires has_e_hi == false");
        ensure_init();
        let ms_th = TreeHasher::new(Mode::Keyed(&master_seed)).on_this_core();
        let s4 = shape.to_bytes();
        let p = *ms_th.compress_at(&s4, T_PK_SEED).as_bytes();
        let mut p_s4 = [0u8; 36];
        p_s4[0..32].copy_from_slice(&p);
        p_s4[32..36].copy_from_slice(&s4);
        let sk_tree = *ms_th.compress_at(&p_s4, T_SK_TREE).as_bytes();
        let sk_prf = *ms_th.compress_at(&p_s4, T_SK_PRF).as_bytes();
        Self { master_seed, shape, p, sk_tree, sk_prf }
    }

    #[inline(always)]
    pub(crate) fn master_seed(&self) -> &[u8; SEED_LEN] {
        &self.master_seed
    }

    #[inline(always)]
    pub(crate) fn shape(&self) -> Shape {
        self.shape
    }

    #[inline(always)]
    pub(crate) fn public_seed(&self) -> &[u8; KEY_LEN] {
        &self.p
    }

    #[inline]
    pub(crate) fn pub_engine(&self, dispatch: Dispatch) -> HashEngine {
        HashEngine::new(self.p, dispatch)
    }

    /// Derive `R` via 3-call `Hedged-1-NMAC` (`HPRF`) over `(ctx, message)` using `opt_rand`.
    /// `K_in = thash(sk_prf, opt_rand, 0x3:0, 32)`
    /// `D_salt = B3Keyed(K_in, zeros(8) || ctxFrame(ctx, message))`
    /// `R = thash(sk_prf, D_salt || opt_rand, 0x2:0, 32)`
    pub(crate) fn derive_salt_slice(&self, opt_rand: &[u8; SALT_LEN], ctx: &[u8], message: &[u8]) -> [u8; SALT_LEN] {
        assert!(ctx.len() <= MAX_CTX_LEN, "BLINCS context exceeds 255 bytes");
        let prf_th = TreeHasher::new(Mode::Keyed(&self.sk_prf)).on_this_core();
        let k_in = *prf_th.compress_at(opt_rand, T_H_SALT_IN).as_bytes();
        let framed_len = 10 + ctx.len() + message.len();
        let d_salt = if framed_len <= 64 {
            let mut blk = [0u8; 64];
            blk[8] = 0x00;
            blk[9] = ctx.len() as u8;
            blk[10..10 + ctx.len()].copy_from_slice(ctx);
            blk[10 + ctx.len()..framed_len].copy_from_slice(message);
            *TreeHasher::new(Mode::Keyed(&k_in)).on_this_core().compress_at(&blk[..framed_len], 0).as_bytes()
        } else {
            let mut h = Hasher::new(Mode::Keyed(&k_in), Some(framed_len as u64));
            h.update(&[0u8; 8]);
            h.update(&[0x00, ctx.len() as u8]);
            h.update(ctx);
            h.update(message);
            *h.finalize().as_bytes()
        };
        self.finalize_salt_from_d_salt(&prf_th, &d_salt, opt_rand)
    }

    /// Derive `K_in = thash(sk_prf, opt_rand, 0x3:0, 32)` for streaming 2-pass `HPRF`.
    #[inline]
    pub(crate) fn derive_k_in(&self, opt_rand: &[u8; SALT_LEN]) -> [u8; KEY_LEN] {
        let prf_th = TreeHasher::new(Mode::Keyed(&self.sk_prf)).on_this_core();
        *prf_th.compress_at(opt_rand, T_H_SALT_IN).as_bytes()
    }

    /// Finalize `R = thash(sk_prf, D_salt || opt_rand, 0x2:0, 32)`.
    #[inline]
    pub(crate) fn finalize_salt_from_d_salt(&self, prf_th: &TreeHasher, d_salt: &[u8; 32], opt_rand: &[u8; SALT_LEN]) -> [u8; SALT_LEN] {
        let mut blk64 = [0u8; 64];
        blk64[0..32].copy_from_slice(d_salt);
        blk64[32..64].copy_from_slice(opt_rand);
        *prf_th.compress_at(&blk64, T_H_SALT_OUT).as_bytes()
    }

    /// Finalize `R` from `(d_salt, opt_rand)` creating an on-core `sk_prf` hasher.
    #[inline]
    pub(crate) fn finalize_salt(&self, d_salt: &[u8; 32], opt_rand: &[u8; SALT_LEN]) -> [u8; SALT_LEN] {
        let prf_th = TreeHasher::new(Mode::Keyed(&self.sk_prf)).on_this_core();
        self.finalize_salt_from_d_salt(&prf_th, d_salt, opt_rand)
    }

    /// Generate `out.len()` consecutive 16-byte FORS leaf secrets (`out.len()` even)
    /// starting at `(j, tree, 2 * start_pair)` via Round-0-hoisted 32 B folded Dual PRF.
    #[inline]
    pub(crate) fn fors_prf_range(&self, dispatch: Dispatch, j: u64, tree: u8, start_pair: u16, out: &mut [[u8; N]]) {
        assert_eq!(out.len() % 2, 0);
        let (pairs, rem) = out.as_flattened_mut().as_chunks_mut::<32>();
        debug_assert!(rem.is_empty());
        let eng = HashEngine::new(self.sk_tree, dispatch);
        eng.compress_counter_range_empty_32(t_fors_prf(j, tree, start_pair), pairs);
    }

    /// Generate `out.len()` consecutive 16-byte WOTS chain starts (`out.len()` even)
    /// starting at `(layer, pos_start, start_pair)` via SME2-contiguous Round-0-hoisted Dual PRF.
    #[inline]
    pub(crate) fn wots_prf_range(&self, dispatch: Dispatch, layer: u8, pos_start: u64, start_pair: u8, out: &mut [[u8; N]]) {
        assert_eq!(out.len() % 2, 0);
        let (pairs, rem) = out.as_flattened_mut().as_chunks_mut::<32>();
        debug_assert!(rem.is_empty());
        let eng = HashEngine::new(self.sk_tree, dispatch);
        eng.compress_counter_range_empty_32(t_wots_prf(layer, pos_start, start_pair), pairs);
    }
}
