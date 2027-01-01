//! `#![no_std]` signer backend contract extending [`blincs_verify::__internal::VerifyBackend`]
//! and its concrete `blake3-servil-core` (`0.21.0`) implementation on [`Blake3ServilBackend`].

use blake3_servil_core::Mode;
use blake3_servil_core::throughput::Compressor;
pub(crate) use blincs_verify::__internal::{Blake3ServilBackend, ServilStreamHasher, StreamHasher, VerifyBackend, hash_framed};

/// Minimal parametric cryptographic backend contract extending [`VerifyBackend`] for `#![no_std]`
/// BLINCS signing (`CompactSigningKey`: two-step `master` KDF, `Hedged-1-NMAC` `HPRF`, `FORS`,
/// `WOTS-MT`, and C1/C2 integrity checks).
pub(crate) trait SignBackend: VerifyBackend {
    fn thash32_in0(key: &[u8; 32], counter: u64) -> [u8; 32];
    fn thash32_in4(key: &[u8; 32], input: &[u8; 4], counter: u64) -> [u8; 32];
    fn thash32_in32(key: &[u8; 32], input: &[u8; 32], counter: u64) -> [u8; 32];
    fn hash_d_salt_framed(k_in: &[u8; 32], ctx: &[u8], msg: &[u8]) -> [u8; 32];
    fn ct_eq_16(a: &[u8; 16], b: &[u8; 16]) -> bool;

    fn fors_prf_4(sk_tree: &[u8; 32], base_ctr: u64) -> [[u8; 16]; 4];
    fn fors_leaves_4(p: &[u8; 32], raw4: &[[u8; 16]; 4], base_ctr: u64) -> [[u8; 16]; 4];
    fn wots_prf_64(sk_tree: &[u8; 32], base_ctr: u64) -> [[u8; 16]; 64];
    fn wots_chains_64_step1(p: &[u8; 32], cur: &[[u8; 16]; 64], base_ctr: u64) -> [[u8; 16]; 64];
    fn wots_chains_64_step4(p: &[u8; 32], raw: &[[u8; 16]; 64], base_ctr: u64) -> [[u8; 16]; 64];
}

impl SignBackend for Blake3ServilBackend {
    #[inline(always)]
    fn thash32_in0(key: &[u8; 32], counter: u64) -> [u8; 32] {
        *Compressor::new(Mode::Keyed(key)).on_this_core().compress_at(&[], counter).as_bytes()
    }

    #[inline(always)]
    fn thash32_in4(key: &[u8; 32], input: &[u8; 4], counter: u64) -> [u8; 32] {
        *Compressor::new(Mode::Keyed(key)).on_this_core().compress_at(input, counter).as_bytes()
    }

    #[inline(always)]
    fn thash32_in32(key: &[u8; 32], input: &[u8; 32], counter: u64) -> [u8; 32] {
        *Compressor::new(Mode::Keyed(key)).on_this_core().compress_at(input, counter).as_bytes()
    }

    #[inline]
    fn hash_d_salt_framed(k_in: &[u8; 32], ctx: &[u8], msg: &[u8]) -> [u8; 32] {
        let prefix = [0u8, 0, 0, 0, 0, 0, 0, 0, 0x00, ctx.len() as u8];
        hash_framed(k_in, &prefix, ctx, msg)
    }

    #[inline(always)]
    fn ct_eq_16(a: &[u8; 16], b: &[u8; 16]) -> bool {
        let mut diff = 0u8;
        let mut i = 0usize;
        while i < 16 {
            diff |= a[i] ^ b[i];
            i += 1;
        }
        core::hint::black_box(diff) == 0
    }

    #[inline(always)]
    fn fors_prf_4(sk_tree: &[u8; 32], base_ctr: u64) -> [[u8; 16]; 4] {
        let mut out = [[0u8; 16]; 4];
        let (pairs, _) = out.as_flattened_mut().as_chunks_mut::<32>();
        Compressor::new(Mode::Keyed(sk_tree)).on_this_core().compress_counter_range(&[], base_ctr, &mut pairs[..2]);
        out
    }

    #[inline(always)]
    fn fors_leaves_4(p: &[u8; 32], raw4: &[[u8; 16]; 4], base_ctr: u64) -> [[u8; 16]; 4] {
        let mut out = [[0u8; 16]; 4];
        Compressor::new(Mode::Keyed(p)).on_this_core().compress_chains_16_strided_trunc16(raw4, base_ctr, 1, 1, &mut out);
        out
    }

    #[inline(always)]
    fn wots_prf_64(sk_tree: &[u8; 32], base_ctr: u64) -> [[u8; 16]; 64] {
        let mut out = [[0u8; 16]; 64];
        let (pairs, _) = out.as_flattened_mut().as_chunks_mut::<32>();
        Compressor::new(Mode::Keyed(sk_tree)).on_this_core().compress_counter_range(&[], base_ctr, &mut pairs[..32]);
        out
    }

    #[inline(always)]
    fn wots_chains_64_step1(p: &[u8; 32], cur: &[[u8; 16]; 64], base_ctr: u64) -> [[u8; 16]; 64] {
        let mut out = [[0u8; 16]; 64];
        Compressor::new(Mode::Keyed(p)).on_this_core().compress_chains_16_strided_trunc16(cur, base_ctr, 4, 1, &mut out);
        out
    }

    #[inline(always)]
    fn wots_chains_64_step4(p: &[u8; 32], raw: &[[u8; 16]; 64], base_ctr: u64) -> [[u8; 16]; 64] {
        let mut out = [[0u8; 16]; 64];
        Compressor::new(Mode::Keyed(p)).on_this_core().compress_chains_16_strided_trunc16(raw, base_ctr, 4, 4, &mut out);
        out
    }
}
