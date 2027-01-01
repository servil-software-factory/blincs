//! Division-free constant-time WOTS-MT CNS unranking (`w=5, L=64, S=89`) and byte-aligned
//! Option 3 selector parsing.

use crate::shape::{FORS_K, N, Shape, WOTS_LEN};

/// Parse 32-byte digest `X` into 11 byte-aligned 12-bit FORS indices `x[0..11]` and the
/// hypertree slot `J in 0..2^H`.
#[inline]
pub fn parse_selector(x: &[u8; 32], sh: Shape) -> ([u16; FORS_K], u64) {
    let mut fors = [0u16; FORS_K];
    let mut i = 0usize;
    while i < FORS_K {
        let raw = u16::from_le_bytes([x[2 * i], x[2 * i + 1]]);
        fors[i] = raw & 0x0FFF;
        i += 1;
    }
    let h = sh.total_height();
    let raw_j = u64::from_le_bytes([x[24], x[25], x[26], x[27], x[28], x[29], x[30], x[31]]);
    let j = raw_j & ((1u64 << h) - 1);
    (fors, j)
}

#[inline(always)]
const fn comb_u64(n: u32, k: u32) -> u64 {
    if k > n {
        return 0;
    }
    let m = if k > n - k { n - k } else { k };
    let mut res = 1u64;
    let mut i = 1u32;
    while i <= m {
        res = (res * ((n - m + i) as u64)) / (i as u64);
        i += 1;
    }
    res
}

const INIT_C0: u64 = comb_u64(63, 23);
const INIT_C1: u64 = comb_u64(40, 14);
const INIT_C2: u32 = comb_u64(26, 12) as u32;
const INIT_C3: u32 = comb_u64(14, 9) as u32;

/// Exact trailing-zero count for any `1 <= x <= 63` (zero lookup tables).
#[inline(always)]
fn ctz_6bit(mut x: u32) -> u32 {
    let mut n = 0u32;
    if (x & 0x07) == 0 {
        n += 3;
        x >>= 3;
    }
    if (x & 0x03) == 0 {
        n += 2;
        x >>= 2;
    }
    if (x & 0x01) == 0 {
        n += 1;
    }
    n
}

/// Exact multiplicative inverse modulo `2^64` for any odd `d` (4 Hensel/Newton steps, 0 B ROM).
#[inline(always)]
fn inv64_odd(d: u64) -> u64 {
    let mut inv = 3u64.wrapping_mul(d) ^ 2;
    inv = inv.wrapping_mul(2u64.wrapping_sub(d.wrapping_mul(inv)));
    inv = inv.wrapping_mul(2u64.wrapping_sub(d.wrapping_mul(inv)));
    inv = inv.wrapping_mul(2u64.wrapping_sub(d.wrapping_mul(inv)));
    inv = inv.wrapping_mul(2u64.wrapping_sub(d.wrapping_mul(inv)));
    inv
}

/// Exact multiplicative inverse modulo `2^32` for any odd `d` (3 Hensel/Newton steps, 0 B ROM).
#[inline(always)]
fn inv32_odd(d: u32) -> u32 {
    let mut inv = 3u32.wrapping_mul(d) ^ 2;
    inv = inv.wrapping_mul(2u32.wrapping_sub(d.wrapping_mul(inv)));
    inv = inv.wrapping_mul(2u32.wrapping_sub(d.wrapping_mul(inv)));
    inv = inv.wrapping_mul(2u32.wrapping_sub(d.wrapping_mul(inv)));
    inv
}

#[inline(always)]
fn cns_step_u64(x: u32, tz: u32, inv: u64, c: u64, m: u32, r: u64, pm: u64) -> (u64, u32, u64, u64) {
    let pick = (m > 0) && (r >= c);
    let fac = if pick { m } else { x.wrapping_sub(m) };
    let next_pm = pm | ((if pick { 1u64 } else { 0u64 }) << x);
    let next_r = if pick { r - c } else { r };
    let next_m = if pick { m - 1 } else { m };
    let next_c = if next_m > 0 { (c.wrapping_mul(fac as u64) >> tz).wrapping_mul(inv) } else { 0 };
    (next_c, next_m, next_r, next_pm)
}

#[inline(always)]
fn cns_step_u32(x: u32, tz: u32, inv: u32, c: u32, m: u32, r: u32, pm: u64) -> (u32, u32, u32, u64) {
    let pick = (m > 0) && (r >= c);
    let fac = if pick { m } else { x.wrapping_sub(m) };
    let next_pm = pm | ((if pick { 1u64 } else { 0u64 }) << x);
    let next_r = if pick { r - c } else { r };
    let next_m = if pick { m - 1 } else { m };
    let next_c = if next_m > 0 { (c.wrapping_mul(fac) >> tz).wrapping_mul(inv) } else { 0 };
    (next_c, next_m, next_r, next_pm)
}

/// Division-free constant-time CNS unranking into the four nested subset masks `(pm0, pm1, pm2, pm3)`
/// of multiplicities `(23, 14, 12, 9)` (leaving `6` chains for digit `4`).
#[inline(always)]
pub(crate) fn wots_mt_unrank_masks(digest: &[u8; N]) -> (u64, u64, u64, u64) {
    let lo = u64::from_le_bytes([digest[0], digest[1], digest[2], digest[3], digest[4], digest[5], digest[6], digest[7]]);
    let hi = u64::from_le_bytes([digest[8], digest[9], digest[10], digest[11], digest[12], digest[13], digest[14], digest[15]]);

    let mut r0 = lo & ((1u64 << 57) - 1);
    let mut r1 = ((lo >> 57) | (hi << 7)) & ((1u64 << 35) - 1);
    let mut r2 = ((hi >> 28) & ((1u64 << 24) - 1)) as u32;
    let mut r3 = ((hi >> 52) & ((1u64 << 12) - 1)) as u32;

    let (mut c0, mut m0, mut pm0) = (INIT_C0, 23u32, 0u64);
    let (mut c1, mut m1, mut pm1) = (INIT_C1, 14u32, 0u64);
    let (mut c2, mut m2, mut pm2) = (INIT_C2, 12u32, 0u64);
    let (mut c3, mut m3, mut pm3) = (INIT_C3, 9u32, 0u64);

    let mut x = 63u32;
    while x >= 41 {
        let tz = ctz_6bit(x);
        let inv = inv64_odd((x >> tz) as u64);
        let s0 = cns_step_u64(x, tz, inv, c0, m0, r0, pm0);
        c0 = s0.0;
        m0 = s0.1;
        r0 = s0.2;
        pm0 = s0.3;
        x -= 1;
    }
    while x >= 27 {
        let tz = ctz_6bit(x);
        let inv = inv64_odd((x >> tz) as u64);
        let s0 = cns_step_u64(x, tz, inv, c0, m0, r0, pm0);
        c0 = s0.0;
        m0 = s0.1;
        r0 = s0.2;
        pm0 = s0.3;
        let s1 = cns_step_u64(x, tz, inv, c1, m1, r1, pm1);
        c1 = s1.0;
        m1 = s1.1;
        r1 = s1.2;
        pm1 = s1.3;
        x -= 1;
    }
    let mut c0s = c0 as u32;
    let mut r0s = r0 as u32;
    let mut c1s = c1 as u32;
    let mut r1s = r1 as u32;
    while x >= 15 {
        let tz = ctz_6bit(x);
        let inv = inv32_odd(x >> tz);
        let s0 = cns_step_u32(x, tz, inv, c0s, m0, r0s, pm0);
        c0s = s0.0;
        m0 = s0.1;
        r0s = s0.2;
        pm0 = s0.3;
        let s1 = cns_step_u32(x, tz, inv, c1s, m1, r1s, pm1);
        c1s = s1.0;
        m1 = s1.1;
        r1s = s1.2;
        pm1 = s1.3;
        let s2 = cns_step_u32(x, tz, inv, c2, m2, r2, pm2);
        c2 = s2.0;
        m2 = s2.1;
        r2 = s2.2;
        pm2 = s2.3;
        x -= 1;
    }
    while x >= 1 {
        let tz = ctz_6bit(x);
        let inv = inv32_odd(x >> tz);
        let s0 = cns_step_u32(x, tz, inv, c0s, m0, r0s, pm0);
        c0s = s0.0;
        m0 = s0.1;
        r0s = s0.2;
        pm0 = s0.3;
        let s1 = cns_step_u32(x, tz, inv, c1s, m1, r1s, pm1);
        c1s = s1.0;
        m1 = s1.1;
        r1s = s1.2;
        pm1 = s1.3;
        let s2 = cns_step_u32(x, tz, inv, c2, m2, r2, pm2);
        c2 = s2.0;
        m2 = s2.1;
        r2 = s2.2;
        pm2 = s2.3;
        let s3 = cns_step_u32(x, tz, inv, c3, m3, r3, pm3);
        c3 = s3.0;
        m3 = s3.1;
        r3 = s3.2;
        pm3 = s3.3;
        x -= 1;
    }
    if m0 > 0 {
        pm0 |= 1;
    }
    if m1 > 0 {
        pm1 |= 1;
    }
    if m2 > 0 {
        pm2 |= 1;
    }
    if m3 > 0 {
        pm3 |= 1;
    }
    (pm0, pm1, pm2, pm3)
}

/// Decode a 16-byte digest into the exact constant-sum WOTS-MT digit vector `v[0..64]`
/// with multiplicities `(23, 14, 12, 9, 6)` and exact sum `89` (derived directly from
/// `wots_mt_buckets` for a single source of truth between signer and verifier).
#[inline]
pub fn wots_mt_unrank(digest: &[u8; N]) -> [u8; WOTS_LEN] {
    let (b4, b3, b2, b1) = wots_mt_buckets(digest);
    let mut digits = [0u8; WOTS_LEN];
    let mut i = 0usize;
    while i < 14 {
        digits[b1[i] as usize] = 1;
        i += 1;
    }
    let mut j = 0usize;
    while j < 12 {
        digits[b2[j] as usize] = 2;
        j += 1;
    }
    let mut k = 0usize;
    while k < 9 {
        digits[b3[k] as usize] = 3;
        k += 1;
    }
    let mut m = 0usize;
    while m < 6 {
        digits[b4[m] as usize] = 4;
        m += 1;
    }
    digits
}

/// Decode a 16-byte digest directly into the four non-zero WOTS-MT bucket chain-index lists
/// for lockstep SIMD verification (`v == 4`: 6 chains, `v == 3`: 9, `v == 2`: 12, `v == 1`: 14).
#[inline]
pub fn wots_mt_buckets(digest: &[u8; N]) -> ([u8; 6], [u8; 9], [u8; 12], [u8; 14]) {
    let (pm0, pm1, pm2, pm3) = wots_mt_unrank_masks(digest);
    let mut a1 = [0u8; 42];
    let mut a2 = [0u8; 28];
    let mut a3 = [0u8; 16];
    let mut b1 = [0u8; 15];
    let mut b2 = [0u8; 13];
    let mut b3 = [0u8; 10];
    let mut b4 = [0u8; 7];

    let mut n1 = 0usize;
    let mut i = 0usize;
    while i < 64 {
        let keep = if ((pm0 >> i) & 1) == 0 { 1usize } else { 0usize };
        a1[n1] = i as u8;
        n1 += keep;
        i += 1;
    }
    let mut p1 = 0usize;
    let mut n2 = 0usize;
    let mut j = 0usize;
    while j < 41 {
        let ch = a1[j];
        let bit = if ((pm1 >> j) & 1) != 0 { 1usize } else { 0usize };
        b1[p1] = ch;
        p1 += bit;
        a2[n2] = ch;
        n2 += 1 - bit;
        j += 1;
    }
    let mut p2 = 0usize;
    let mut n3 = 0usize;
    let mut k = 0usize;
    while k < 27 {
        let ch = a2[k];
        let bit = if ((pm2 >> k) & 1) != 0 { 1usize } else { 0usize };
        b2[p2] = ch;
        p2 += bit;
        a3[n3] = ch;
        n3 += 1 - bit;
        k += 1;
    }
    let mut p3 = 0usize;
    let mut p4 = 0usize;
    let mut m = 0usize;
    while m < 15 {
        let ch = a3[m];
        let bit = if ((pm3 >> m) & 1) != 0 { 1usize } else { 0usize };
        b3[p3] = ch;
        p3 += bit;
        b4[p4] = ch;
        p4 += 1 - bit;
        m += 1;
    }
    let out4 = [b4[0], b4[1], b4[2], b4[3], b4[4], b4[5]];
    let out3 = [b3[0], b3[1], b3[2], b3[3], b3[4], b3[5], b3[6], b3[7], b3[8]];
    let out2 = [b2[0], b2[1], b2[2], b2[3], b2[4], b2[5], b2[6], b2[7], b2[8], b2[9], b2[10], b2[11]];
    let out1 = [b1[0], b1[1], b1[2], b1[3], b1[4], b1[5], b1[6], b1[7], b1[8], b1[9], b1[10], b1[11], b1[12], b1[13]];
    (out4, out3, out2, out1)
}
