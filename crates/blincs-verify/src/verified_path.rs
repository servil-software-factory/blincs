//! End-to-end formally verified BLINCS `VerifyingKey::verify()`, streaming `Verifier`, and
//! flat `verify_batch()` implementation (`#![forbid(unsafe_code)]`, `#![no_std]`, zero-alloc),
//! parameterized over [`crate::backend::VerifyBackend`] and [`crate::backend::StreamHasher`].
//!
//! Live Charon + Aeneas extracts this module + `shape.rs` + `coding.rs` + `backend.rs` directly
//! on the default `#![no_std]` build (zero portable Rust fallback), delegating unconditionally
//! to pinned `blake3-servil-core` (`0.21.0`).

use crate::backend::{StreamHasher, VerifyBackend};
use crate::coding::{parse_selector, wots_mt_buckets};
use crate::shape::{
    BASE_HEADER_LEN, FORS_A, FORS_K, FORS_SECTION_LEN, KEY_LEN, MAX_CTX_LEN, N, SALT_LEN, Shape, T_H_MSG_X, T_K_MSG, VERIFYING_KEY_LEN, WOTS_LAYER_LEN,
    WOTS_LEN, t_fors_fold, t_fors_leaf, t_fors_node, t_ht_node, t_wots_chain, t_wots_fold,
};
use crate::{VerifyError, VerifyingKey};

/// Parsed and staged-validated Option 3 signature header (checked BEFORE hashing `M`).
#[derive(Clone, Copy, Debug)]
pub struct ParsedHeader {
    pub shape: Shape,
    pub p: [u8; KEY_LEN],
    pub r: [u8; SALT_LEN],
}

/// Staged upfront header check per BLINCS Option 3 spec:
/// 1. `sig.len() >= 68`
/// 2. valid `shape4` (`ver = 1`, reserved bit 26 == 0, `d in 1..=4`, `h_l in 1..=40`, `8 <= H <= 46`)
/// 3. exact `sig.len() == shape.sig_len()`
#[inline]
pub fn parse_and_validate_header(sig: &[u8]) -> Option<ParsedHeader> {
    if sig.len() < BASE_HEADER_LEN {
        return None;
    }
    let s4 = [sig[0], sig[1], sig[2], sig[3]];
    let shape = match Shape::from_bytes(s4) {
        Ok(s) => s,
        Err(_) => return None,
    };
    if sig.len() != shape.sig_len() {
        return None;
    }
    let mut p = [0u8; KEY_LEN];
    let mut r = [0u8; SALT_LEN];
    let mut i = 0usize;
    while i < KEY_LEN {
        p[i] = sig[4 + i];
        r[i] = sig[36 + i];
        i += 1;
    }
    Some(ParsedHeader { shape, p, r })
}

#[inline(always)]
fn read_node16(slice: &[u8], off: usize) -> [u8; N] {
    let s = &slice[off..off + N];
    [s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7], s[8], s[9], s[10], s[11], s[12], s[13], s[14], s[15]]
}

#[inline(always)]
fn pack_pair16(a: &[u8; N], b: &[u8; N]) -> [u8; 32] {
    [
        a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9], a[10], a[11], a[12], a[13], a[14], a[15], b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7],
        b[8], b[9], b[10], b[11], b[12], b[13], b[14], b[15],
    ]
}

#[inline(always)]
fn pack_pair32(a: &[u8; 32], b: &[u8; 32]) -> [u8; 64] {
    let mut out = [0u8; 64];
    let mut i = 0usize;
    while i < 32 {
        out[i] = a[i];
        out[32 + i] = b[i];
        i += 1;
    }
    out
}

#[inline(always)]
fn pack_triple16(a: &[u8; N], b: &[u8; N], c: &[u8; N]) -> [u8; 48] {
    let mut out = [0u8; 48];
    let mut i = 0usize;
    while i < N {
        out[i] = a[i];
        out[16 + i] = b[i];
        out[32 + i] = c[i];
        i += 1;
    }
    out
}

#[inline(always)]
fn pack_quad16(a: &[u8; N], b: &[u8; N], c: &[u8; N], d: &[u8; N]) -> [u8; 64] {
    let mut out = [0u8; 64];
    let mut i = 0usize;
    while i < N {
        out[i] = a[i];
        out[16 + i] = b[i];
        out[32 + i] = c[i];
        out[48 + i] = d[i];
        i += 1;
    }
    out
}

/// Compute `K_MSG = thash(P, R[0..32] || VK[0..24] || shape4, T_K_MSG, 32)` (60 B).
#[inline]
pub fn derive_k_msg_with<B: VerifyBackend>(p: &[u8; KEY_LEN], vk: &[u8; VERIFYING_KEY_LEN], r: &[u8; SALT_LEN], sh: Shape) -> [u8; KEY_LEN] {
    let mut msg60 = [0u8; 60];
    let mut i = 0usize;
    while i < SALT_LEN {
        msg60[i] = r[i];
        i += 1;
    }
    let mut j = 0usize;
    while j < VERIFYING_KEY_LEN {
        msg60[32 + j] = vk[j];
        j += 1;
    }
    let s4 = sh.to_bytes();
    msg60[56] = s4[0];
    msg60[57] = s4[1];
    msg60[58] = s4[2];
    msg60[59] = s4[3];
    B::thash32_in60(p, &msg60, T_K_MSG)
}

/// Compute `X = thash(P, D_MSG[32] || R[32], T_H_MSG_X, 32)` (64 B).
#[inline]
pub fn derive_x_with<B: VerifyBackend>(p: &[u8; KEY_LEN], d_msg: &[u8; 32], r: &[u8; SALT_LEN]) -> [u8; 32] {
    let blk64 = pack_pair32(d_msg, r);
    B::thash32_in64(p, &blk64, T_H_MSG_X)
}

/// Compute 24-byte `H_VK = BLAKE3("BLINCS-VK-v1" || P || root || shape4)[0..24]`.
#[inline]
pub fn compute_vk_with<B: VerifyBackend>(p: &[u8; KEY_LEN], root: &[u8; N], shape4: [u8; 4]) -> [u8; VERIFYING_KEY_LEN] {
    B::vk_commit_24(p, root, shape4)
}

/// Compute `D_MSG = B3Keyed(k_msg, 0x00 || u8(|ctx|) || ctx || msg)` for any `ctx.len() <= 255`
/// and any message length via backend `B`.
#[inline]
pub fn hash_d_msg_framed_with<B: VerifyBackend>(k_msg: &[u8; KEY_LEN], ctx: &[u8], msg: &[u8]) -> [u8; 32] {
    B::hash_d_msg_framed(k_msg, ctx, msg)
}

/// 4-call `Fold11` (`4+4+3 -> 3 -> 1`): folds 11 FORS tree roots into `val_0`.
#[inline]
pub fn fold11_with<B: VerifyBackend>(p: &[u8; KEY_LEN], j: u64, roots: &[[u8; N]; FORS_K]) -> [u8; N] {
    let b0 = pack_quad16(&roots[0], &roots[1], &roots[2], &roots[3]);
    let b1 = pack_quad16(&roots[4], &roots[5], &roots[6], &roots[7]);
    let g0 = B::thash16_in64(p, &b0, t_fors_fold(j, 0));
    let g1 = B::thash16_in64(p, &b1, t_fors_fold(j, 1));
    let b2 = pack_triple16(&roots[8], &roots[9], &roots[10]);
    let g2 = B::thash16_in48(p, &b2, t_fors_fold(j, 2));
    let top = pack_triple16(&g0, &g1, &g2);
    B::thash16_in48(p, &top, t_fors_fold(j, 3))
}

/// 11-way level-major FORS `F2(11 x 2^12)` verification + `Fold11`.
#[inline]
pub fn verify_fors_with<B: VerifyBackend>(p: &[u8; KEY_LEN], j: u64, xs: &[u16; FORS_K], sig: &[u8], start_off: usize) -> [u8; N] {
    let fors_sig = &sig[start_off..start_off + FORS_SECTION_LEN];
    let mut leaves_in = [[0u8; N]; FORS_K];
    let mut leaf_ctrs = [0u64; FORS_K];
    let mut i = 0usize;
    while i < FORS_K {
        leaves_in[i] = read_node16(fors_sig, i * N);
        leaf_ctrs[i] = t_fors_leaf(j, i as u8, xs[i]);
        i += 1;
    }
    let mut y = B::thash16_in16_x11(p, &leaves_in, &leaf_ctrs);

    let mut idx = *xs;
    let mut pairs = [[0u8; 32]; FORS_K];
    let mut node_ctrs = [0u64; FORS_K];
    let mut off = FORS_K * N;
    let mut h = 1usize;
    while h <= FORS_A {
        let mut t = 0usize;
        while t < FORS_K {
            let sib = read_node16(fors_sig, off);
            off += N;
            let (left, right) = if (idx[t] & 1) == 0 { (&y[t], &sib) } else { (&sib, &y[t]) };
            pairs[t] = pack_pair16(left, right);
            idx[t] >>= 1;
            node_ctrs[t] = t_fors_node(j, t as u8, h as u8, idx[t]);
            t += 1;
        }
        y = B::thash16_in32_x11(p, &pairs, &node_ctrs);
        h += 1;
    }
    fold11_with::<B>(p, j, &y)
}

/// 21-call zero-copy `QuadFold64` (`64 -> 16 -> 4 -> 1`: single 16-lane batch, then 4, then 1).
#[inline]
pub fn quadfold64_with<B: VerifyBackend>(p: &[u8; KEY_LEN], layer: u8, pos: u64, ends: &[[u8; N]; WOTS_LEN]) -> [u8; N] {
    let mut ctr16 = [0u64; 16];
    let mut q = 0usize;
    while q < 16 {
        ctr16[q] = t_wots_fold(layer, pos, q as u8);
        q += 1;
    }
    let mid16 = B::thash16_quad64_x16(p, ends, &ctr16);

    let ctr4 = [t_wots_fold(layer, pos, 16), t_wots_fold(layer, pos, 17), t_wots_fold(layer, pos, 18), t_wots_fold(layer, pos, 19)];
    let mid4 = B::thash16_quad16_x4(p, &mid16, &ctr4);
    let root_blk = pack_quad16(&mid4[0], &mid4[1], &mid4[2], &mid4[3]);
    B::thash16_in64(p, &root_blk, t_wots_fold(layer, pos, 20))
}

#[inline]
fn wots_wave12<B: VerifyBackend>(
    p: &[u8; KEY_LEN],
    layer: u8,
    pos: u64,
    b4: &[u8; 6],
    b3: &[u8; 9],
    b2: &[u8; 12],
    b1: &[u8; 14],
    ends: &mut [[u8; N]; WOTS_LEN],
) -> [[u8; N]; 22] {
    // Wave 1 (22): b4@0 (0..6), b3@1 (6..15), b2[0..7]@2 (15..22)
    let mut w_in = [[0u8; N]; 22];
    let mut w_ctr = [0u64; 22];
    let mut i = 0usize;
    while i < 6 {
        w_in[i] = ends[b4[i] as usize];
        w_ctr[i] = t_wots_chain(layer, pos, b4[i], 0);
        i += 1;
    }
    let mut j = 0usize;
    while j < 9 {
        w_in[6 + j] = ends[b3[j] as usize];
        w_ctr[6 + j] = t_wots_chain(layer, pos, b3[j], 1);
        j += 1;
    }
    let mut k = 0usize;
    while k < 7 {
        w_in[15 + k] = ends[b2[k] as usize];
        w_ctr[15 + k] = t_wots_chain(layer, pos, b2[k], 2);
        k += 1;
    }
    let mut w_b = B::thash16_in16_x22(p, &w_in, &w_ctr);

    // Wave 2 (22): b4@1 (0..6), b3@2 (6..15), b2[7..12]@2 (15..20), b1[0..2]@3 (20..22)
    let mut i2 = 0usize;
    while i2 < 6 {
        w_ctr[i2] = t_wots_chain(layer, pos, b4[i2], 1);
        i2 += 1;
    }
    let mut j2 = 0usize;
    while j2 < 9 {
        w_ctr[6 + j2] = t_wots_chain(layer, pos, b3[j2], 2);
        j2 += 1;
    }
    let mut k2 = 0usize;
    while k2 < 7 {
        ends[b2[k2] as usize] = w_b[15 + k2];
        k2 += 1;
    }
    let mut m2 = 0usize;
    while m2 < 5 {
        w_b[15 + m2] = ends[b2[7 + m2] as usize];
        w_ctr[15 + m2] = t_wots_chain(layer, pos, b2[7 + m2], 2);
        m2 += 1;
    }
    let mut n2 = 0usize;
    while n2 < 2 {
        w_b[20 + n2] = ends[b1[n2] as usize];
        w_ctr[20 + n2] = t_wots_chain(layer, pos, b1[n2], 3);
        n2 += 1;
    }
    let w_a = B::thash16_in16_x22(p, &w_b, &w_ctr);
    ends[b1[0] as usize] = w_a[20];
    ends[b1[1] as usize] = w_a[21];
    let mut m2s = 0usize;
    while m2s < 5 {
        ends[b2[7 + m2s] as usize] = w_a[15 + m2s];
        m2s += 1;
    }
    w_a
}

#[inline]
fn wots_wave3<B: VerifyBackend>(
    p: &[u8; KEY_LEN],
    layer: u8,
    pos: u64,
    b4: &[u8; 6],
    b3: &[u8; 9],
    b2: &[u8; 12],
    ends: &mut [[u8; N]; WOTS_LEN],
    w_a: &mut [[u8; N]; 22],
) -> [[u8; N]; 22] {
    // Wave 3 (22): b4@2 (0..6), b3@3 (6..15), b2[0..7]@3 (15..22)
    let mut w_ctr = [0u64; 22];
    let mut i3 = 0usize;
    while i3 < 6 {
        w_ctr[i3] = t_wots_chain(layer, pos, b4[i3], 2);
        i3 += 1;
    }
    let mut j3 = 0usize;
    while j3 < 9 {
        w_ctr[6 + j3] = t_wots_chain(layer, pos, b3[j3], 3);
        j3 += 1;
    }
    let mut k3 = 0usize;
    while k3 < 7 {
        w_a[15 + k3] = ends[b2[k3] as usize];
        w_ctr[15 + k3] = t_wots_chain(layer, pos, b2[k3], 3);
        k3 += 1;
    }
    let w_c = B::thash16_in16_x22(p, w_a, &w_ctr);
    let mut j3s = 0usize;
    while j3s < 9 {
        ends[b3[j3s] as usize] = w_c[6 + j3s];
        j3s += 1;
    }
    let mut k3s = 0usize;
    while k3s < 7 {
        ends[b2[k3s] as usize] = w_c[15 + k3s];
        k3s += 1;
    }
    w_c
}

#[inline]
fn scatter_wave4(ends: &mut [[u8; N]; WOTS_LEN], b4: &[u8; 6], b2: &[u8; 12], b1: &[u8; 14], w_d: &[[u8; N]; 23]) {
    let mut i4s = 0usize;
    while i4s < 6 {
        ends[b4[i4s] as usize] = w_d[i4s];
        i4s += 1;
    }
    let mut m4s = 0usize;
    while m4s < 5 {
        ends[b2[7 + m4s] as usize] = w_d[6 + m4s];
        m4s += 1;
    }
    let mut n4s = 0usize;
    while n4s < 12 {
        ends[b1[2 + n4s] as usize] = w_d[11 + n4s];
        n4s += 1;
    }
}

#[inline]
fn wots_wave4<B: VerifyBackend>(
    p: &[u8; KEY_LEN],
    layer: u8,
    pos: u64,
    b4: &[u8; 6],
    b2: &[u8; 12],
    b1: &[u8; 14],
    ends: &mut [[u8; N]; WOTS_LEN],
    w_c: &[[u8; N]; 22],
) {
    // Wave 4 (23): b4@3 (0..6), b2[7..12]@3 (6..11), b1[2..14]@3 (11..23)
    let mut w_in = [[0u8; N]; 23];
    let mut w_ctr = [0u64; 23];
    let mut i4 = 0usize;
    while i4 < 6 {
        w_in[i4] = w_c[i4];
        w_ctr[i4] = t_wots_chain(layer, pos, b4[i4], 3);
        i4 += 1;
    }
    let mut m4 = 0usize;
    while m4 < 5 {
        w_in[6 + m4] = ends[b2[7 + m4] as usize];
        w_ctr[6 + m4] = t_wots_chain(layer, pos, b2[7 + m4], 3);
        m4 += 1;
    }
    let mut n4 = 0usize;
    while n4 < 12 {
        w_in[11 + n4] = ends[b1[2 + n4] as usize];
        w_ctr[11 + n4] = t_wots_chain(layer, pos, b1[2 + n4], 3);
        n4 += 1;
    }
    let w_d = B::thash16_in16_x23(p, &w_in, &w_ctr);
    scatter_wave4(ends, b4, b2, b1, &w_d);
}

/// 4-wave LPT lockstep `22 + 22 + 22 + 23 = 89` SIMD `WOTS_VerifyPK` + `QuadFold64`.
#[inline]
pub fn wots_verify_pk_with<B: VerifyBackend>(p: &[u8; KEY_LEN], digest: &[u8; N], sig: &[u8], sig_off: usize, layer: u8, pos: u64) -> [u8; N] {
    let wots_sig = &sig[sig_off..sig_off + WOTS_LAYER_LEN];
    let mut ends = [[0u8; N]; WOTS_LEN];
    let mut c = 0usize;
    while c < WOTS_LEN {
        ends[c] = read_node16(wots_sig, c * N);
        c += 1;
    }
    let (b4, b3, b2, b1) = wots_mt_buckets(digest);
    let mut w_a = wots_wave12::<B>(p, layer, pos, &b4, &b3, &b2, &b1, &mut ends);
    let w_c = wots_wave3::<B>(p, layer, pos, &b4, &b3, &b2, &mut ends, &mut w_a);
    wots_wave4::<B>(p, layer, pos, &b4, &b2, &b1, &mut ends, &w_c);
    quadfold64_with::<B>(p, layer, pos, &ends)
}

/// Walk a Design X binary-heap `HT_NODE` authentication path up `hl` levels.
#[inline]
pub fn walk_ht_path_with<B: VerifyBackend>(
    p: &[u8; KEY_LEN],
    leaf: &[u8; N],
    sig: &[u8],
    auth_off: usize,
    layer: u8,
    tree: u64,
    hl: u8,
    leaf_index: u64,
) -> [u8; N] {
    let auth = &sig[auth_off..auth_off + (hl as usize) * N];
    let mut cur = *leaf;
    let mut u = leaf_index;
    let mut h = 1u8;
    while h <= hl {
        let sib = read_node16(auth, ((h - 1) as usize) * N);
        let (left, right) = if (u & 1) == 0 { (&cur, &sib) } else { (&sib, &cur) };
        let pair = pack_pair16(left, right);
        u >>= 1;
        cur = B::thash16_in32(p, &pair, t_ht_node(layer, tree, hl, h, u));
        h += 1;
    }
    cur
}

/// Reconstruct the candidate top-layer Merkle root from `(hdr, x, sig)`.
#[inline(never)]
pub fn reconstruct_root_from_x_with<B: VerifyBackend>(hdr: &ParsedHeader, x: &[u8; 32], sig: &[u8]) -> [u8; N] {
    let (xs, j) = parse_selector(x, hdr.shape);
    let mut off = BASE_HEADER_LEN;
    let mut cur = verify_fors_with::<B>(&hdr.p, j, &xs, sig, off);
    off += FORS_SECTION_LEN;

    let mut rem = j;
    let layers = hdr.shape.layers();
    let mut l = 0usize;
    while l < layers {
        let hl = hdr.shape.height(l);
        let leaf_mask = (1u64 << hl) - 1;
        let leaf = rem & leaf_mask;
        let tree = rem >> hl;
        let pos = (tree << hl) | leaf;
        rem = tree;

        cur = wots_verify_pk_with::<B>(&hdr.p, &cur, sig, off, l as u8, pos);
        off += WOTS_LAYER_LEN;
        cur = walk_ht_path_with::<B>(&hdr.p, &cur, sig, off, l as u8, tree, hl, leaf);
        off += (hl as usize) * N;
        l += 1;
    }
    cur
}

/// Verify a single parsed signature against `(vk, ctx, msg)` using parametric backend `B`.
#[inline]
pub fn verify_parsed_with<B: VerifyBackend>(vk: &[u8; VERIFYING_KEY_LEN], hdr: &ParsedHeader, ctx: &[u8], msg: &[u8], sig: &[u8]) -> bool {
    let k_msg = derive_k_msg_with::<B>(&hdr.p, vk, &hdr.r, hdr.shape);
    let d_msg = hash_d_msg_framed_with::<B>(&k_msg, ctx, msg);
    verify_parsed_from_d_msg_with::<B>(vk, hdr, &d_msg, sig)
}

/// Top-level end-to-end formally verified `VerifyingKey::verify()` entry point,
/// parameterized over `B: VerifyBackend`.
#[inline]
pub fn verify_with_backend<B: VerifyBackend>(vk: &[u8; VERIFYING_KEY_LEN], ctx: &[u8], message: &[u8], signature: &[u8]) -> Result<(), VerifyError> {
    if ctx.len() > MAX_CTX_LEN {
        return Err(VerifyError::ContextTooLong);
    }
    let hdr = match parse_and_validate_header(signature) {
        Some(h) => h,
        None => return Err(VerifyError::InvalidHeader),
    };
    if verify_parsed_with::<B>(vk, &hdr, ctx, message, signature) { Ok(()) } else { Err(VerifyError::InvalidSignature) }
}

/// Verify a parsed signature from a finalized `d_msg = BLAKE3(k_msg, ctxFrame(ctx, msg))`.
pub fn verify_parsed_from_d_msg_with<B: VerifyBackend>(vk: &[u8; VERIFYING_KEY_LEN], hdr: &ParsedHeader, d_msg: &[u8; 32], sig: &[u8]) -> bool {
    let x = derive_x_with::<B>(&hdr.p, d_msg, &hdr.r);
    let root = reconstruct_root_from_x_with::<B>(hdr, &x, sig);
    let candidate_vk = compute_vk_with::<B>(&hdr.p, &root, hdr.shape.to_bytes());
    B::ct_eq_24(&candidate_vk, vk)
}

/// Lifetime-free streaming verifier state parameterized over `H: StreamHasher`.
///
/// Extracted directly by Charon + Aeneas with 0 axioms and proved equivalent to
/// `BlincsSpec.verifySpec` across arbitrary chunk splits in Lean 4.36.0.
pub struct VerifierState<H: StreamHasher> {
    vk: [u8; VERIFYING_KEY_LEN],
    hdr: ParsedHeader,
    hasher: H,
}

impl<H: StreamHasher> VerifierState<H> {
    /// Validate `ctx.len() <= 255` and the full signature header upfront, derive `k_msg`,
    /// and absorb the framed context prefix `0x00 || u8(|ctx|) || ctx`.
    #[inline(always)]
    pub fn new_with<B: VerifyBackend>(vk: &[u8; VERIFYING_KEY_LEN], ctx: &[u8], signature: &[u8]) -> Result<Self, VerifyError> {
        if ctx.len() > MAX_CTX_LEN {
            return Err(VerifyError::ContextTooLong);
        }
        let hdr = match parse_and_validate_header(signature) {
            Some(h) => h,
            None => return Err(VerifyError::InvalidHeader),
        };
        let k_msg = derive_k_msg_with::<B>(&hdr.p, vk, &hdr.r, hdr.shape);
        let mut state = Self { vk: *vk, hdr, hasher: H::new_keyed(&k_msg) };
        let prefix = [0x00u8, ctx.len() as u8];
        state.hasher.update(&prefix);
        state.hasher.update(ctx);
        Ok(state)
    }

    /// Feed the next arbitrary slice of message bytes into `H_MSG`.
    #[inline(always)]
    pub fn update(&mut self, chunk: &[u8]) {
        self.hasher.update(chunk);
    }

    /// Finalize `H_MSG` and run constant-time `VerifyCore` (`H_VK` check).
    #[inline(always)]
    pub fn verify_with<B: VerifyBackend>(&self, signature: &[u8]) -> Result<(), VerifyError> {
        let d_msg = self.hasher.finalize();
        if verify_parsed_from_d_msg_with::<B>(&self.vk, &self.hdr, &d_msg, signature) { Ok(()) } else { Err(VerifyError::InvalidSignature) }
    }
}

/// Byte span `(offset, len)` locating one serialized BLINCS signature inside a flat `sig_blob`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SigSpan {
    /// Byte offset inside `sig_blob`.
    pub offset: usize,
    /// Byte length of the signature inside `sig_blob`.
    pub len: usize,
}

impl SigSpan {
    /// Construct a byte span `(offset, len)` inside a flat `sig_blob`.
    #[inline(always)]
    pub const fn new(offset: usize, len: usize) -> Self {
        Self { offset, len }
    }
}

#[inline(always)]
fn verify_one_span<B: VerifyBackend>(vk: &[u8; VERIFYING_KEY_LEN], span: &SigSpan, sig_blob: &[u8], ctx: &[u8], message: &[u8]) -> bool {
    if span.offset > sig_blob.len() || span.len > sig_blob.len() - span.offset {
        return false;
    }
    let sig = &sig_blob[span.offset..span.offset + span.len];
    match verify_with_backend::<B>(vk, ctx, message, sig) {
        Ok(()) => true,
        Err(_) => false,
    }
}

/// Verify a flat batch of BLINCS signatures over `(ctx, message)` using parametric backend `B`,
/// writing per-signature validity into `out_valid[i]` and returning the number of valid
/// signatures (zero allocation, panic-free, `#![no_std]`).
///
/// Fails closed (zeroing every slot of `out_valid` and returning `0`) if `ctx.len() > MAX_CTX_LEN`
/// or if `keys.len()`, `spans.len()`, and `out_valid.len()` do not all match.
pub fn verify_batch_with<B: VerifyBackend>(
    keys: &[VerifyingKey],
    spans: &[SigSpan],
    sig_blob: &[u8],
    ctx: &[u8],
    message: &[u8],
    out_valid: &mut [bool],
) -> usize {
    let mut z = 0usize;
    while z < out_valid.len() {
        out_valid[z] = false;
        z += 1;
    }
    if ctx.len() > MAX_CTX_LEN || keys.len() != spans.len() || keys.len() != out_valid.len() {
        return 0;
    }
    let mut valid_count = 0usize;
    let mut i = 0usize;
    while i < keys.len() {
        let ok = verify_one_span::<B>(keys[i].as_bytes(), &spans[i], sig_blob, ctx, message);
        out_valid[i] = ok;
        if ok {
            valid_count += 1;
        }
        i += 1;
    }
    valid_count
}
