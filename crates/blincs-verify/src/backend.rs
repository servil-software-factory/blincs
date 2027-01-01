//! Safe `#![no_std]` leaf BLAKE3 backend for `blincs-verify` (`#![forbid(unsafe_code)]`).
//!
//! [`Blake3ServilBackend`] and [`ServilStreamHasher`] delegate 100% of BLAKE3 primitives directly
//! to `blake3-servil-core` (`0.21.0`, zero custom C/ASM, zero portable Rust fallback).
//!
//! Callers MUST invoke [`initialize`] once per process before verifying or signing; uninitialized
//! calls fail-stop loudly via `blake3-servil-core`.

use blake3_servil_core::Mode;
use blake3_servil_core::convenience::Hasher;
use blake3_servil_core::throughput::{Compressor, TreeHasher};

const VK_DOMAIN: [u8; 12] = *b"BLINCS-VK-v1";

/// Initialize `blake3-servil-core` CPU feature dispatch once per process.
///
/// Must be called before any verification or signing operation (explicit caller precondition per
/// Servil Software Factory Manual Ch. 2; idempotent if called more than once).
#[inline]
pub fn initialize() {
    blake3_servil_core::initialize();
}

/// Minimal parametric cryptographic backend contract for `blincs-verify`.
///
/// Every method corresponds to an exact 7-round stock BLAKE3 compression (or fixed-arity batch of
/// independent compressions). Lean 4.36.0 proves `VerifyingKey::verify`, `Verifier`, and
/// `verify_batch` correct for ANY `B` satisfying this contract and discharges it for live-extracted
/// [`Blake3ServilBackend`] against `Blake3CoreVerifySound` for pinned `blake3-servil-core 0.21.0`.
pub trait VerifyBackend {
    fn thash16_in16(key: &[u8; 32], input: &[u8; 16], counter: u64) -> [u8; 16];
    fn thash16_in32(key: &[u8; 32], input: &[u8; 32], counter: u64) -> [u8; 16];
    fn thash16_in48(key: &[u8; 32], input: &[u8; 48], counter: u64) -> [u8; 16];
    fn thash16_in64(key: &[u8; 32], input: &[u8; 64], counter: u64) -> [u8; 16];
    fn thash32_in60(key: &[u8; 32], input: &[u8; 60], counter: u64) -> [u8; 32];
    fn thash32_in64(key: &[u8; 32], input: &[u8; 64], counter: u64) -> [u8; 32];
    fn vk_commit_24(p: &[u8; 32], root: &[u8; 16], shape4: [u8; 4]) -> [u8; 24];
    fn ct_eq_24(a: &[u8; 24], b: &[u8; 24]) -> bool;

    fn thash16_in16_x11(key: &[u8; 32], inputs: &[[u8; 16]; 11], ctrs: &[u64; 11]) -> [[u8; 16]; 11];
    fn thash16_in32_x11(key: &[u8; 32], inputs: &[[u8; 32]; 11], ctrs: &[u64; 11]) -> [[u8; 16]; 11];
    fn thash16_in16_x22(key: &[u8; 32], inputs: &[[u8; 16]; 22], ctrs: &[u64; 22]) -> [[u8; 16]; 22];
    fn thash16_in16_x23(key: &[u8; 32], inputs: &[[u8; 16]; 23], ctrs: &[u64; 23]) -> [[u8; 16]; 23];
    fn thash16_quad64_x16(key: &[u8; 32], ends: &[[u8; 16]; 64], ctrs: &[u64; 16]) -> [[u8; 16]; 16];
    fn thash16_quad16_x4(key: &[u8; 32], mid16: &[[u8; 16]; 16], ctrs: &[u64; 4]) -> [[u8; 16]; 4];

    fn hash_d_msg_framed(k_msg: &[u8; 32], ctx: &[u8], msg: &[u8]) -> [u8; 32];
}

/// Parametric incremental keyed BLAKE3 streaming hasher contract for `Verifier` and streaming signing.
pub trait StreamHasher {
    fn new_keyed(key: &[u8; 32]) -> Self;
    fn update(&mut self, input: &[u8]);
    fn finalize(&self) -> [u8; 32];
}

#[inline(always)]
fn thash16(key: &[u8; 32], input: &[u8], counter: u64) -> [u8; 16] {
    let full = *Compressor::new(Mode::Keyed(key)).on_this_core().compress_at(input, counter).as_bytes();
    let mut out = [0u8; 16];
    out.copy_from_slice(&full[..16]);
    out
}

/// Shared 3-tier framed keyed-BLAKE3 hash (`prefix || ctx || msg`) used by both `hash_d_msg_framed`
/// (`prefix = [0x00, |ctx|]`) and signer `hash_d_salt_framed` (`prefix = [0; 8] || [0x00, |ctx|]`).
#[inline]
pub fn hash_framed(key: &[u8; 32], prefix: &[u8], ctx: &[u8], msg: &[u8]) -> [u8; 32] {
    assert!(ctx.len() <= 255, "BLINCS context exceeds 255 bytes");
    let p_len = prefix.len();
    let prefix_len = p_len + ctx.len();
    let tot = prefix_len + msg.len();
    if tot <= 64 {
        let mut blk = [0u8; 64];
        blk[..p_len].copy_from_slice(prefix);
        blk[p_len..prefix_len].copy_from_slice(ctx);
        blk[prefix_len..tot].copy_from_slice(msg);
        return *Compressor::new(Mode::Keyed(key)).on_this_core().compress_at(&blk[..tot], 0).as_bytes();
    }
    if tot <= 1024 {
        let mut buf = [0u8; 1024];
        buf[..p_len].copy_from_slice(prefix);
        buf[p_len..prefix_len].copy_from_slice(ctx);
        buf[prefix_len..tot].copy_from_slice(msg);
        return *TreeHasher::new(Mode::Keyed(key)).on_this_core().hash(&buf[..tot]).as_bytes();
    }
    let mut h = Hasher::new(Mode::Keyed(key), Some(tot as u64));
    h.update(prefix);
    h.update(ctx);
    h.update(msg);
    *h.finalize().as_bytes()
}

/// `blake3-servil-core`-backed [`VerifyBackend`] (zero custom kernels, `#![forbid(unsafe_code)]`).
pub struct Blake3ServilBackend;

impl VerifyBackend for Blake3ServilBackend {
    #[inline(always)]
    fn thash16_in16(key: &[u8; 32], input: &[u8; 16], counter: u64) -> [u8; 16] {
        thash16(key, input, counter)
    }

    #[inline(always)]
    fn thash16_in32(key: &[u8; 32], input: &[u8; 32], counter: u64) -> [u8; 16] {
        thash16(key, input, counter)
    }

    #[inline(always)]
    fn thash16_in48(key: &[u8; 32], input: &[u8; 48], counter: u64) -> [u8; 16] {
        thash16(key, input, counter)
    }

    #[inline(always)]
    fn thash16_in64(key: &[u8; 32], input: &[u8; 64], counter: u64) -> [u8; 16] {
        thash16(key, input, counter)
    }

    #[inline(always)]
    fn thash32_in60(key: &[u8; 32], input: &[u8; 60], counter: u64) -> [u8; 32] {
        *Compressor::new(Mode::Keyed(key)).on_this_core().compress_at(input, counter).as_bytes()
    }

    #[inline(always)]
    fn thash32_in64(key: &[u8; 32], input: &[u8; 64], counter: u64) -> [u8; 32] {
        *Compressor::new(Mode::Keyed(key)).on_this_core().compress_at(input, counter).as_bytes()
    }

    #[inline(always)]
    fn vk_commit_24(p: &[u8; 32], root: &[u8; 16], shape4: [u8; 4]) -> [u8; 24] {
        let mut blk = [0u8; 64];
        blk[0..12].copy_from_slice(&VK_DOMAIN);
        blk[12..44].copy_from_slice(p);
        blk[44..60].copy_from_slice(root);
        blk[60..64].copy_from_slice(&shape4);
        let full = *Compressor::new(Mode::Plain).on_this_core().compress_at(&blk, 0).as_bytes();
        let mut out = [0u8; 24];
        out.copy_from_slice(&full[..24]);
        out
    }

    #[inline(always)]
    fn ct_eq_24(a: &[u8; 24], b: &[u8; 24]) -> bool {
        let mut diff = 0u8;
        let mut i = 0usize;
        while i < 24 {
            diff |= a[i] ^ b[i];
            i += 1;
        }
        core::hint::black_box(diff) == 0
    }

    #[inline(always)]
    fn thash16_in16_x11(key: &[u8; 32], inputs: &[[u8; 16]; 11], ctrs: &[u64; 11]) -> [[u8; 16]; 11] {
        let mut out = [[0u8; 16]; 11];
        Compressor::new(Mode::Keyed(key)).on_this_core().compress_many_at_trunc16(inputs, ctrs, &mut out);
        out
    }

    #[inline(always)]
    fn thash16_in32_x11(key: &[u8; 32], inputs: &[[u8; 32]; 11], ctrs: &[u64; 11]) -> [[u8; 16]; 11] {
        let mut out = [[0u8; 16]; 11];
        Compressor::new(Mode::Keyed(key)).on_this_core().compress_many_at_trunc16(inputs, ctrs, &mut out);
        out
    }

    #[inline(always)]
    fn thash16_in16_x22(key: &[u8; 32], inputs: &[[u8; 16]; 22], ctrs: &[u64; 22]) -> [[u8; 16]; 22] {
        let mut out = [[0u8; 16]; 22];
        Compressor::new(Mode::Keyed(key)).on_this_core().compress_many_at_trunc16(inputs, ctrs, &mut out);
        out
    }

    #[inline(always)]
    fn thash16_in16_x23(key: &[u8; 32], inputs: &[[u8; 16]; 23], ctrs: &[u64; 23]) -> [[u8; 16]; 23] {
        let mut out = [[0u8; 16]; 23];
        Compressor::new(Mode::Keyed(key)).on_this_core().compress_many_at_trunc16(inputs, ctrs, &mut out);
        out
    }

    #[inline(always)]
    fn thash16_quad64_x16(key: &[u8; 32], ends: &[[u8; 16]; 64], ctrs: &[u64; 16]) -> [[u8; 16]; 16] {
        let (quads, _) = ends.as_flattened().as_chunks::<64>();
        let mut out = [[0u8; 16]; 16];
        Compressor::new(Mode::Keyed(key)).on_this_core().compress_many_at_trunc16(&quads[..16], ctrs, &mut out);
        out
    }

    #[inline(always)]
    fn thash16_quad16_x4(key: &[u8; 32], mid16: &[[u8; 16]; 16], ctrs: &[u64; 4]) -> [[u8; 16]; 4] {
        let (quads, _) = mid16.as_flattened().as_chunks::<64>();
        let mut out = [[0u8; 16]; 4];
        Compressor::new(Mode::Keyed(key)).on_this_core().compress_many_at_trunc16(&quads[..4], ctrs, &mut out);
        out
    }

    #[inline]
    fn hash_d_msg_framed(k_msg: &[u8; 32], ctx: &[u8], msg: &[u8]) -> [u8; 32] {
        let prefix = [0x00u8, ctx.len() as u8];
        hash_framed(k_msg, &prefix, ctx, msg)
    }
}

/// Zero-overhead `blake3-servil-core` streaming keyed BLAKE3 hasher.
#[repr(transparent)]
pub struct ServilStreamHasher(Hasher);

impl StreamHasher for ServilStreamHasher {
    #[inline(always)]
    fn new_keyed(key: &[u8; 32]) -> Self {
        Self(Hasher::new(Mode::Keyed(key), None))
    }

    #[inline(always)]
    fn update(&mut self, input: &[u8]) {
        self.0.update(input);
    }

    #[inline(always)]
    fn finalize(&self) -> [u8; 32] {
        *self.0.finalize().as_bytes()
    }
}
