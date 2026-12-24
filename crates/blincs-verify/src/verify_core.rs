//! Zero-allocation `#![no_std]` Option 3 + SME2-Contiguous Design X verification core.
//!
//! Uses 11-way level-major SIMD FORS, 4-call `Fold11`, 4-wave LPT lockstep SIMD `WOTS-MT`
//! (`32+32+16+9` on x86-64 / `22+22+22+23` on AArch64), batched `QuadFold64`, binary-heap
//! `HT_NODE`, and constant-time 24-byte `H_VK` commitment comparison.

use crate::coding::{parse_selector, wots_mt_buckets};
use crate::shape::{
    BASE_HEADER_LEN, FORS_A, FORS_K, KEY_LEN, N, SALT_LEN, Shape, T_H_MSG_X, T_K_MSG, VERIFYING_KEY_LEN, VK_DOMAIN_PREFIX, WOTS_LAYER_LEN, WOTS_LEN, t_fors,
    t_fors_fold, t_fors_leaf, t_ht_node, t_wots_chain, t_wots_fold,
};
use blake3_servil_core::throughput::TreeHasher;
use blake3_servil_core::{Mode, convenience, initialize};

/// Constant-time fixed-length byte-array equality check.
#[inline]
pub fn ct_eq<const LEN: usize>(a: &[u8; LEN], b: &[u8; LEN]) -> bool {
    let mut diff = 0u8;
    let mut i = 0usize;
    while i < LEN {
        diff |= a[i] ^ b[i];
        i += 1;
    }
    core::hint::black_box(diff) == 0
}

/// Constant-time slice equality check (returns `false` immediately on length mismatch).
#[inline]
pub fn ct_eq_slice(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut diff = 0u8;
    for (&x, &y) in a.iter().zip(b.iter()) {
        diff |= x ^ y;
    }
    core::hint::black_box(diff) == 0
}

/// Ensure `blake3-servil-core` runtime ISA detection is initialized.
#[inline]
pub fn ensure_init() {
    initialize();
}

/// Build the 64-byte preimage `"BLINCS-VK-v1" || P[32] || root[16] || shape4[4]` for `H_VK`.
#[inline]
pub fn build_vk_block(p: &[u8; KEY_LEN], root: &[u8; N], shape4: [u8; 4]) -> [u8; 64] {
    let mut blk = [0u8; 64];
    blk[0..12].copy_from_slice(VK_DOMAIN_PREFIX);
    blk[12..44].copy_from_slice(p);
    blk[44..60].copy_from_slice(root);
    blk[60..64].copy_from_slice(&shape4);
    blk
}

/// Compute the 24-byte unkeyed verifying-key commitment
/// `VK = BLAKE3("BLINCS-VK-v1" || P[32] || root[16] || shape4[4])[0..24]`.
#[inline]
pub fn compute_vk(p: &[u8; KEY_LEN], root: &[u8; N], shape4: [u8; 4]) -> [u8; VERIFYING_KEY_LEN] {
    ensure_init();
    let blk = build_vk_block(p, root, shape4);
    let digest = convenience::hash(&blk);
    let mut vk = [0u8; VERIFYING_KEY_LEN];
    vk.copy_from_slice(&digest.as_bytes()[..VERIFYING_KEY_LEN]);
    vk
}

/// Single-block `thash_block(K, input, counter, 16)` helper.
#[inline(always)]
pub fn compress_at_16(th: &TreeHasher, input: &[u8], counter: u64) -> [u8; N] {
    let full = *th.compress_at(input, counter).as_bytes();
    let mut out = [0u8; N];
    out.copy_from_slice(&full[..N]);
    out
}

/// Parsed and staged-validated Option 3 signature header (checked BEFORE hashing `M`).
#[derive(Clone, Copy, Debug)]
pub struct ParsedHeader {
    pub shape: Shape,
    pub e_hi: u32,
    pub p: [u8; KEY_LEN],
    pub r: [u8; SALT_LEN],
}

/// Staged upfront header check per BLINCS Option 3 spec:
/// 1. `sig.len() >= 68`
/// 2. valid `shape4` (`ver = 1`, `d in 1..=4`, `h_l in 1..=40`, `8 <= H <= 46`, canonical `has_e_hi`)
/// 3. exact `sig.len() == shape.sig_len()` (which enforces `sig.len() >= 72` when `has_e_hi`)
/// 4. when `has_e_hi`, canonical `e_hi < 2^(H - h_0 - 13)` (else `e_hi = 0`)
#[inline]
pub fn parse_and_validate_header(sig: &[u8]) -> Option<ParsedHeader> {
    if sig.len() < BASE_HEADER_LEN {
        return None;
    }
    let s4 = [sig[0], sig[1], sig[2], sig[3]];
    let shape = Shape::from_bytes(s4).ok()?;
    if sig.len() != shape.sig_len() {
        return None;
    }
    let hdr_len = shape.header_len();
    let e_hi = if shape.has_e_hi() {
        let e = u32::from_le_bytes([sig[4], sig[5], sig[6], sig[7]]);
        if e >= shape.e_hi_limit() {
            return None;
        }
        e
    } else {
        0
    };
    let mut p = [0u8; KEY_LEN];
    let mut r = [0u8; SALT_LEN];
    p.copy_from_slice(&sig[hdr_len - 64..hdr_len - 32]);
    r.copy_from_slice(&sig[hdr_len - 32..hdr_len]);
    Some(ParsedHeader { shape, e_hi, p, r })
}

/// Compute `K_MSG = thash(P, R[0..28] || VK[0..24] || shape4 || u32le(e_hi), t_kdf(0xC, 0), 32)` (60 B).
#[inline]
pub fn derive_k_msg(pub_th: &TreeHasher, vk: &[u8; VERIFYING_KEY_LEN], r: &[u8; SALT_LEN], shape: Shape, e_hi: u32) -> [u8; KEY_LEN] {
    let mut msg60 = [0u8; 60];
    msg60[0..28].copy_from_slice(&r[0..28]);
    msg60[28..52].copy_from_slice(vk);
    msg60[52..56].copy_from_slice(&shape.to_bytes());
    msg60[56..60].copy_from_slice(&e_hi.to_le_bytes());
    *pub_th.compress_at(&msg60, T_K_MSG).as_bytes()
}

/// Compute `X = thash(P, D_MSG[32] || R[32], t_kdf(0x1, 0), 32)` (64 B).
#[inline]
pub fn derive_x(pub_th: &TreeHasher, d_msg: &[u8; 32], r: &[u8; SALT_LEN]) -> [u8; 32] {
    let mut blk64 = [0u8; 64];
    blk64[0..32].copy_from_slice(d_msg);
    blk64[32..64].copy_from_slice(r);
    *pub_th.compress_at(&blk64, T_H_MSG_X).as_bytes()
}

/// Create a streaming keyed-BLAKE3 hasher pre-loaded with
/// `[0u8; ZERO_PREFIX] || 0x00 || u8(|ctx|) || ctx` (`ZERO_PREFIX = 0` for `D_MSG`, `8` for `D_SALT`).
#[inline]
pub fn framed_hasher<const ZERO_PREFIX: usize>(key: &[u8; KEY_LEN], ctx: &[u8], msg_len: Option<u64>) -> convenience::Hasher {
    let total_len = msg_len.and_then(|l| l.checked_add((ZERO_PREFIX + 2 + ctx.len()) as u64));
    let mut h = convenience::Hasher::new(Mode::Keyed(key), total_len);
    if ZERO_PREFIX > 0 {
        h.update(&[0u8; ZERO_PREFIX]);
    }
    h.update(&[0x00, ctx.len() as u8]);
    h.update(ctx);
    h
}

/// Compute `B3Keyed(key, [0u8; ZERO_PREFIX] || ctxFrame(ctx, msg))` with a zero-overhead
/// single-block fast path when `ZERO_PREFIX + 2 + ctx.len() + msg.len() <= 64`.
#[inline]
pub fn hash_framed_slice<const ZERO_PREFIX: usize>(key: &[u8; KEY_LEN], ctx: &[u8], msg: &[u8]) -> [u8; 32] {
    let prefix_len = ZERO_PREFIX + 2;
    let framed_len = prefix_len + ctx.len() + msg.len();
    if framed_len <= 64 {
        let mut blk = [0u8; 64];
        blk[ZERO_PREFIX] = 0x00;
        blk[ZERO_PREFIX + 1] = ctx.len() as u8;
        blk[prefix_len..prefix_len + ctx.len()].copy_from_slice(ctx);
        blk[prefix_len + ctx.len()..framed_len].copy_from_slice(msg);
        *TreeHasher::new(Mode::Keyed(key)).on_this_core().compress_at(&blk[..framed_len], 0).as_bytes()
    } else {
        let mut h = framed_hasher::<ZERO_PREFIX>(key, ctx, Some(msg.len() as u64));
        h.update(msg);
        *h.finalize().as_bytes()
    }
}

/// Walk a Design X binary-heap `HT_NODE` authentication path from `leaf` at `leaf_index`
/// up `hl` levels for `(layer, tree)`, reading `hl` contiguous 16-byte siblings from `auth_bytes`.
#[inline]
pub fn walk_ht_path(pub_th: &TreeHasher, leaf: &[u8; N], auth_bytes: &[u8], layer: u8, tree: u64, hl: u8, leaf_index: u64) -> [u8; N] {
    debug_assert_eq!(auth_bytes.len(), usize::from(hl) * N);
    let mut cur = *leaf;
    let mut u = leaf_index;
    let mut pair = [0u8; 32];
    for h in 1..=hl {
        let sib_off = usize::from(h - 1) * N;
        let sib = &auth_bytes[sib_off..sib_off + N];
        if (u & 1) == 0 {
            pair[0..N].copy_from_slice(&cur);
            pair[N..32].copy_from_slice(sib);
        } else {
            pair[0..N].copy_from_slice(sib);
            pair[N..32].copy_from_slice(&cur);
        }
        u >>= 1;
        cur = compress_at_16(pub_th, &pair, t_ht_node(layer, tree, hl, h, u));
    }
    cur
}

/// 4-call `Fold11` (`4+4+3 -> 3 -> 1`): folds 11 FORS tree roots into `val_0`.
#[inline]
pub fn fold11(pub_th: &TreeHasher, j: u64, roots: &[[u8; N]; FORS_K]) -> [u8; N] {
    let mut g01_in = [[0u8; 64]; 2];
    for k in 0..4 {
        g01_in[0][k * 16..(k + 1) * 16].copy_from_slice(&roots[k]);
        g01_in[1][k * 16..(k + 1) * 16].copy_from_slice(&roots[4 + k]);
    }
    let g0 = compress_at_16(pub_th, &g01_in[0], t_fors_fold(j, 0));
    let g1 = compress_at_16(pub_th, &g01_in[1], t_fors_fold(j, 1));
    let mut g2_in = [0u8; 48];
    g2_in[0..16].copy_from_slice(&roots[8]);
    g2_in[16..32].copy_from_slice(&roots[9]);
    g2_in[32..48].copy_from_slice(&roots[10]);
    let g2 = compress_at_16(pub_th, &g2_in, t_fors_fold(j, 2));
    let mut top_in = [0u8; 48];
    top_in[0..16].copy_from_slice(&g0);
    top_in[16..32].copy_from_slice(&g1);
    top_in[32..48].copy_from_slice(&g2);
    compress_at_16(pub_th, &top_in, t_fors_fold(j, 3))
}

/// 21-call batched `QuadFold64` (`64 -> 16 -> 4 -> 1`) at hypertree address `(layer, pos)`.
#[inline]
pub fn quadfold64(pub_th: &TreeHasher, layer: u8, pos: u64, endpoints: &[[u8; N]; WOTS_LEN]) -> [u8; N] {
    let (blk0, rem0) = endpoints.as_flattened().as_chunks::<64>();
    debug_assert!(rem0.is_empty() && blk0.len() == 16);
    let mut ctr0 = [0u64; 16];
    let base = t_wots_fold(layer, pos, 0);
    for (i, c) in ctr0.iter_mut().enumerate() {
        *c = base | (i as u64);
    }
    let mut mid16 = [[0u8; N]; 16];
    pub_th.compress_many_at_trunc16(blk0, &ctr0, &mut mid16);

    let (blk1, rem1) = mid16.as_flattened().as_chunks::<64>();
    debug_assert!(rem1.is_empty() && blk1.len() == 4);
    let ctr1 = [base | 16, base | 17, base | 18, base | 19];
    let mut mid4 = [[0u8; N]; 4];
    pub_th.compress_many_at_trunc16(blk1, &ctr1, &mut mid4);

    compress_at_16(pub_th, mid4.as_flattened(), base | 20)
}

/// Reusable stack scratch (`2,304 B` / `~2.25 KiB`) for zero-alloc SIMD `verify_core`.
struct VerifyScratch {
    w_a: [[u8; N]; 32],
    w_b: [[u8; N]; 32],
    w_ctr: [u64; 32],
    ends: [[u8; N]; WOTS_LEN],
}

impl VerifyScratch {
    #[inline]
    fn new() -> Self {
        Self { w_a: [[0u8; N]; 32], w_b: [[0u8; N]; 32], w_ctr: [0u64; 32], ends: [[0u8; N]; WOTS_LEN] }
    }
}

#[inline]
fn read_node(slice: &[u8]) -> [u8; N] {
    let mut out = [0u8; N];
    out.copy_from_slice(&slice[..N]);
    out
}

/// 4-wave lockstep SIMD `WOTS_VerifyPK` (`89` active steps in 4 SIMD waves + batched `QuadFold64`).
#[inline]
fn wots_verify_pk(sc: &mut VerifyScratch, pub_th: &TreeHasher, digest: &[u8; N], sig_layer: &[u8], layer: u8, pos: u64) -> [u8; N] {
    debug_assert_eq!(sig_layer.len(), WOTS_LAYER_LEN);
    for c in 0..WOTS_LEN {
        sc.ends[c] = read_node(&sig_layer[c * N..(c + 1) * N]);
    }
    let (b4, b3, b2, b1) = wots_mt_buckets(digest);
    let ch_base = t_wots_chain(layer, pos, 0, 0);
    let ctr = |c: u8, step: u8| ch_base | ((c as u64) << 2) | (step as u64);

    #[cfg(target_arch = "aarch64")]
    {
        // 22 + 22 + 22 + 23 = 89 exact steps -> exact 2x NEON p11 groups on waves 1..3!
        for i in 0..6 {
            sc.w_a[i] = sc.ends[b4[i] as usize];
            sc.w_ctr[i] = ctr(b4[i], 0);
        }
        for i in 0..9 {
            sc.w_a[6 + i] = sc.ends[b3[i] as usize];
            sc.w_ctr[6 + i] = ctr(b3[i], 1);
        }
        for i in 0..7 {
            sc.w_a[15 + i] = sc.ends[b2[i] as usize];
            sc.w_ctr[15 + i] = ctr(b2[i], 2);
        }
        pub_th.compress_many_at_trunc16(&sc.w_a[..22], &sc.w_ctr[..22], &mut sc.w_b[..22]);
        // Wave 2 (22): b4@1 (0..6), b3@2 (6..15), b2[7..12]@2 (15..20), b1[0..2]@3 (20..22)
        for i in 0..6 {
            sc.w_ctr[i] = ctr(b4[i], 1);
        }
        for i in 0..9 {
            sc.w_ctr[6 + i] = ctr(b3[i], 2);
        }
        for i in 0..7 {
            sc.ends[b2[i] as usize] = sc.w_b[15 + i];
        }
        for i in 0..5 {
            sc.w_b[15 + i] = sc.ends[b2[7 + i] as usize];
            sc.w_ctr[15 + i] = ctr(b2[7 + i], 2);
        }
        for i in 0..2 {
            sc.w_b[20 + i] = sc.ends[b1[i] as usize];
            sc.w_ctr[20 + i] = ctr(b1[i], 3);
        }
        pub_th.compress_many_at_trunc16(&sc.w_b[..22], &sc.w_ctr[..22], &mut sc.w_a[..22]);
        for i in 0..2 {
            sc.ends[b1[i] as usize] = sc.w_a[20 + i];
        }
        for i in 0..5 {
            sc.ends[b2[7 + i] as usize] = sc.w_a[15 + i];
        }
        // Wave 3 (22): b4@2 (0..6), b3@3 (6..15), b2[0..7]@3 (15..22)
        for i in 0..6 {
            sc.w_ctr[i] = ctr(b4[i], 2);
        }
        for i in 0..9 {
            sc.w_ctr[6 + i] = ctr(b3[i], 3);
        }
        for i in 0..7 {
            sc.w_a[15 + i] = sc.ends[b2[i] as usize];
            sc.w_ctr[15 + i] = ctr(b2[i], 3);
        }
        pub_th.compress_many_at_trunc16(&sc.w_a[..22], &sc.w_ctr[..22], &mut sc.w_b[..22]);
        for i in 0..9 {
            sc.ends[b3[i] as usize] = sc.w_b[6 + i];
        }
        for i in 0..7 {
            sc.ends[b2[i] as usize] = sc.w_b[15 + i];
        }
        // Wave 4 (23): b4@3 (0..6), b2[7..12]@3 (6..11), b1[2..14]@3 (11..23)
        for i in 0..6 {
            sc.w_ctr[i] = ctr(b4[i], 3);
        }
        for i in 0..5 {
            sc.w_b[6 + i] = sc.ends[b2[7 + i] as usize];
            sc.w_ctr[6 + i] = ctr(b2[7 + i], 3);
        }
        for i in 0..12 {
            sc.w_b[11 + i] = sc.ends[b1[2 + i] as usize];
            sc.w_ctr[11 + i] = ctr(b1[2 + i], 3);
        }
        pub_th.compress_many_at_trunc16(&sc.w_b[..23], &sc.w_ctr[..23], &mut sc.w_a[..23]);
        for i in 0..6 {
            sc.ends[b4[i] as usize] = sc.w_a[i];
        }
        for i in 0..5 {
            sc.ends[b2[7 + i] as usize] = sc.w_a[6 + i];
        }
        for i in 0..12 {
            sc.ends[b1[2 + i] as usize] = sc.w_a[11 + i];
        }
    }

    #[cfg(not(target_arch = "aarch64"))]
    {
        // 32 + 32 + 16 + 9 = 89 exact steps -> exact x32/x16 AVX-512 & p8/p9 AVX2 waves!
        for i in 0..6 {
            sc.w_a[i] = sc.ends[b4[i] as usize];
            sc.w_ctr[i] = ctr(b4[i], 0);
        }
        for i in 0..9 {
            sc.w_a[6 + i] = sc.ends[b3[i] as usize];
            sc.w_ctr[6 + i] = ctr(b3[i], 1);
        }
        for i in 0..12 {
            sc.w_a[15 + i] = sc.ends[b2[i] as usize];
            sc.w_ctr[15 + i] = ctr(b2[i], 2);
        }
        for i in 0..5 {
            sc.w_a[27 + i] = sc.ends[b1[i] as usize];
            sc.w_ctr[27 + i] = ctr(b1[i], 3);
        }
        pub_th.compress_many_at_trunc16(&sc.w_a[..32], &sc.w_ctr[..32], &mut sc.w_b[..32]);
        for i in 0..5 {
            sc.ends[b1[i] as usize] = sc.w_b[27 + i];
        }

        // Wave 2 (32): b4@1 (0..6), b3@2 (6..15), b2@3 (15..27), b1[5..10]@3 (27..32)
        for i in 0..6 {
            sc.w_ctr[i] = ctr(b4[i], 1);
        }
        for i in 0..9 {
            sc.w_ctr[6 + i] = ctr(b3[i], 2);
        }
        for i in 0..12 {
            sc.w_ctr[15 + i] = ctr(b2[i], 3);
        }
        for i in 0..5 {
            sc.w_b[27 + i] = sc.ends[b1[5 + i] as usize];
            sc.w_ctr[27 + i] = ctr(b1[5 + i], 3);
        }
        pub_th.compress_many_at_trunc16(&sc.w_b[..32], &sc.w_ctr[..32], &mut sc.w_a[..32]);
        for i in 0..12 {
            sc.ends[b2[i] as usize] = sc.w_a[15 + i];
        }
        for i in 0..5 {
            sc.ends[b1[5 + i] as usize] = sc.w_a[27 + i];
        }

        // Wave 3 (16): b4@2 (0..6), b3@3 (6..15), b1[10]@3 (15)
        for i in 0..6 {
            sc.w_ctr[i] = ctr(b4[i], 2);
        }
        for i in 0..9 {
            sc.w_ctr[6 + i] = ctr(b3[i], 3);
        }
        sc.w_a[15] = sc.ends[b1[10] as usize];
        sc.w_ctr[15] = ctr(b1[10], 3);
        pub_th.compress_many_at_trunc16(&sc.w_a[..16], &sc.w_ctr[..16], &mut sc.w_b[..16]);
        for i in 0..9 {
            sc.ends[b3[i] as usize] = sc.w_b[6 + i];
        }
        sc.ends[b1[10] as usize] = sc.w_b[15];

        // Wave 4 (9): b4@3 (0..6), b1[11..14]@3 (6..9)
        for i in 0..6 {
            sc.w_ctr[i] = ctr(b4[i], 3);
        }
        for i in 0..3 {
            sc.w_b[6 + i] = sc.ends[b1[11 + i] as usize];
            sc.w_ctr[6 + i] = ctr(b1[11 + i], 3);
        }
        pub_th.compress_many_at_trunc16(&sc.w_b[..9], &sc.w_ctr[..9], &mut sc.w_a[..9]);
        for i in 0..6 {
            sc.ends[b4[i] as usize] = sc.w_a[i];
        }
        for i in 0..3 {
            sc.ends[b1[11 + i] as usize] = sc.w_a[6 + i];
        }
    }

    quadfold64(pub_th, layer, pos, &sc.ends)
}

/// Core Option 3 + Design X verification: reconstructs the candidate top-layer Merkle root
/// from `(hdr, x, sig)` using level-major 11-way SIMD FORS + 4-wave LPT SIMD WOTS-MT + binary-heap HT.
///
/// Caller must already have validated `hdr` via [`parse_and_validate_header`] and initialized
/// `blake3-servil-core`.
pub fn reconstruct_root_from_x(pub_th: &TreeHasher, hdr: &ParsedHeader, x: &[u8; 32], sig: &[u8]) -> [u8; N] {
    let (xs, j) = parse_selector(x, hdr.shape, hdr.e_hi);
    let mut off = hdr.shape.header_len();

    // 1. Unified binary FORS F2(11 x 2^12), level-major wire order (11 leaves + 12 levels x 11).
    let mut leaves_in = [[0u8; N]; FORS_K];
    let mut leaf_ctrs = [0u64; FORS_K];
    for i in 0..FORS_K {
        leaves_in[i] = read_node(&sig[off + i * N..off + (i + 1) * N]);
        leaf_ctrs[i] = t_fors_leaf(j, i as u8, xs[i]);
    }
    off += FORS_K * N;

    let mut y = [[0u8; N]; FORS_K];
    pub_th.compress_many_at_trunc16(&leaves_in, &leaf_ctrs, &mut y);

    let mut idx = xs;
    let mut pairs = [[0u8; 32]; FORS_K];
    let mut node_ctrs = [0u64; FORS_K];
    let mut next_y = [[0u8; N]; FORS_K];
    let fors_node_base = t_fors(3, j, 0, 0);
    for h in 1..=FORS_A {
        let heap_level = 1u16 << (FORS_A - h);
        for i in 0..FORS_K {
            let sib = &sig[off..off + N];
            off += N;
            if (idx[i] & 1) == 0 {
                pairs[i][0..N].copy_from_slice(&y[i]);
                pairs[i][N..32].copy_from_slice(sib);
            } else {
                pairs[i][0..N].copy_from_slice(sib);
                pairs[i][N..32].copy_from_slice(&y[i]);
            }
            idx[i] >>= 1;
            node_ctrs[i] = fors_node_base | ((i as u64) << 12) | u64::from(heap_level | idx[i]);
        }
        pub_th.compress_many_at_trunc16(&pairs, &node_ctrs, &mut next_y);
        y = next_y;
    }

    let mut cur = fold11(pub_th, j, &y);

    // 2. Self-describing hypertree (d in 1..=4, h_l in 1..=40, H in 8..=46).
    let mut sc = VerifyScratch::new();
    let mut rem = j;
    for l in 0..hdr.shape.layers() {
        let hl = hdr.shape.height(l);
        let leaf_mask = (1u64 << hl) - 1;
        let leaf = rem & leaf_mask;
        let tree = rem >> hl;
        let pos = (tree << hl) | leaf;
        rem = tree;

        let wots_sig = &sig[off..off + WOTS_LAYER_LEN];
        off += WOTS_LAYER_LEN;
        cur = wots_verify_pk(&mut sc, pub_th, &cur, wots_sig, l as u8, pos);

        let auth_len = usize::from(hl) * N;
        cur = walk_ht_path(pub_th, &cur, &sig[off..off + auth_len], l as u8, tree, hl, leaf);
        off += auth_len;
    }
    debug_assert_eq!(off, sig.len());
    cur
}

/// Reconstruct the candidate top-layer Merkle root from a parsed header and `(vk, ctx, msg, sig)`.
#[inline]
pub fn reconstruct_root_parsed(vk: &[u8; VERIFYING_KEY_LEN], hdr: &ParsedHeader, ctx: &[u8], msg: &[u8], sig: &[u8]) -> [u8; N] {
    let pub_th = TreeHasher::new(Mode::Keyed(&hdr.p)).on_this_core();
    let k_msg = derive_k_msg(&pub_th, vk, &hdr.r, hdr.shape, hdr.e_hi);
    let d_msg = hash_framed_slice::<0>(&k_msg, ctx, msg);
    let x = derive_x(&pub_th, &d_msg, &hdr.r);
    reconstruct_root_from_x(&pub_th, hdr, &x, sig)
}

/// Full `VerifyCore(VK, hdr, X, sig) -> bool`: reconstructs the candidate top-layer Merkle root
/// from pre-derived selector digest `x` and checks the 24-byte `H_VK` commitment in constant time.
///
/// Callers are responsible for deriving `x` from `(P, VK, R, shape4, e_hi, ctxFrame(ctx, M))`;
/// this function checks signature reconstruction and verifying-key commitment from `x` rather than
/// re-hashing the raw message.
#[inline]
pub fn verify_core_from_x(pub_th: &TreeHasher, vk: &[u8; VERIFYING_KEY_LEN], hdr: &ParsedHeader, x: &[u8; 32], sig: &[u8]) -> bool {
    let root = reconstruct_root_from_x(pub_th, hdr, x, sig);
    let candidate_vk = compute_vk(&hdr.p, &root, hdr.shape.to_bytes());
    ct_eq(&candidate_vk, vk)
}

/// Verify a single parsed signature against `(vk, ctx, msg)` on the stack (`0 B` heap).
#[inline]
pub fn verify_parsed(vk: &[u8; VERIFYING_KEY_LEN], hdr: &ParsedHeader, ctx: &[u8], msg: &[u8], sig: &[u8]) -> bool {
    let pub_th = TreeHasher::new(Mode::Keyed(&hdr.p)).on_this_core();
    let k_msg = derive_k_msg(&pub_th, vk, &hdr.r, hdr.shape, hdr.e_hi);
    let d_msg = hash_framed_slice::<0>(&k_msg, ctx, msg);
    let x = derive_x(&pub_th, &d_msg, &hdr.r);
    verify_core_from_x(&pub_th, vk, hdr, &x, sig)
}
