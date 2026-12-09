//! Zero-table `WOTS+C` (`w = 4, L = 64, σ = 72`) and `H_SUBSET` (`gf = 8`) codecs
//! for `BLINCS-128` (`PID = 0x63`).
//!
//! Both grinding functions mandate selecting the **normative smallest valid counter >= 0**
//! (even when scanning in wide SIMD batches) to preserve upper-layer WOTS safety and
//! deterministic reproducibility across implementations.

#[cfg(feature = "std")]
use crate::params::GRIND_F_MASK;
use crate::params::{CTR_W_LIMIT, FORS_K, N, WOTS_LEN, WOTS_SIGMA, t_h_subset, t_h_wots};
use blake3_servil_core::throughput::TreeHasher;

pub(crate) use blincs_verify::__internal::{parse_subset, unpack_wots_digits, wots_digit_sum};

/// Decoded `H_SUBSET` challenge: 31-bit hypertree/FORS index `j` and `k = 16` 10-bit FORS leaf indices.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct SubsetChallenge {
    pub(crate) j: u32,
    pub(crate) fors_idx: [u16; FORS_K],
}

/// Find the **normative smallest** `ctr_f >= 0` satisfying `H_SUBSET`'s 8-bit grinding predicate.
pub(crate) fn find_subset_counter(kv_th: &TreeHasher, mu: &[u8; 32]) -> (u32, SubsetChallenge) {
    #[cfg(feature = "std")]
    {
        // Zero-store early-exit wide SIMD search: `x0[4] == 0` is exact on `(w0 & 0) == 0 && (w1 & 0xFF) == 0`.
        const CHUNK: u64 = 1 << 16;
        let mut base: u64 = 0;
        while base <= u64::from(u32::MAX) {
            let rem = (u64::from(u32::MAX) - base) + 1;
            let take = u32::try_from(rem.min(CHUNK)).expect("take <= 2^16");
            let base_u32 = u32::try_from(base).expect("base <= u32::MAX");
            if let Some(off) = kv_th.find_counter_range_at(mu, t_h_subset(base_u32), take, 0, u32::from(GRIND_F_MASK)) {
                let ctr_f = base_u32 + off;
                let digest = *kv_th.compress_at(mu, t_h_subset(ctr_f)).as_bytes();
                let (j, fors_idx) = parse_subset(&digest).expect("find_counter_range_at matched GRIND_F_MASK");
                return (ctr_f, SubsetChallenge { j, fors_idx });
            }
            base += u64::from(take);
        }
        unreachable!("H_SUBSET grinding exhausted all 2^32 counters")
    }

    #[cfg(not(feature = "std"))]
    {
        const BATCH: usize = 16;
        let mut out = [[0u8; 32]; BATCH];
        let mut base: u64 = 0;
        while base <= u64::from(u32::MAX) {
            let rem = (u64::from(u32::MAX) - base) + 1;
            let take = usize::try_from(rem.min(BATCH as u64)).expect("take <= BATCH");
            let base_u32 = u32::try_from(base).expect("base <= u32::MAX");
            kv_th.compress_counter_range(mu, t_h_subset(base_u32), &mut out[..take]);
            for (i, digest) in out[..take].iter().enumerate() {
                if let Some((j, fors_idx)) = parse_subset(digest) {
                    let ctr_f = base_u32 + u32::try_from(i).expect("i < BATCH");
                    return (ctr_f, SubsetChallenge { j, fors_idx });
                }
            }
            base += take as u64;
        }
        unreachable!("H_SUBSET grinding exhausted all 2^32 counters")
    }
}

/// Find the **normative smallest** `ctr_w < 2^21` whose `H_WOTS` digest sums to `WOTS_SIGMA = 72`.
pub(crate) fn find_wots_counter(pub_th: &TreeHasher, layer: u8, gi: u32, val: &[u8; N]) -> (u32, [u8; WOTS_LEN]) {
    // 128 = 4x32 AVX-512 = 8x16 SME2 = 16x8 AVX2 (2 KiB L1D-hot, halving overshoot over E[ctr_w] = 829.24).
    #[cfg(feature = "std")]
    const BATCH_U32: u32 = 128;
    #[cfg(not(feature = "std"))]
    const BATCH_U32: u32 = 16;
    const BATCH: usize = BATCH_U32 as usize;

    let mut out = [[0u8; N]; BATCH];
    let mut base: u32 = 0;
    while base < CTR_W_LIMIT {
        let take = usize::try_from((CTR_W_LIMIT - base).min(BATCH_U32)).expect("take <= BATCH");
        pub_th.compress_counter_range_trunc16(val, t_h_wots(layer, gi, base), &mut out[..take]);
        for (i, digest) in out[..take].iter().enumerate() {
            if wots_digit_sum(digest) == WOTS_SIGMA {
                let ctr_w = base + u32::try_from(i).expect("i < BATCH");
                return (ctr_w, unpack_wots_digits(digest));
            }
        }
        base += u32::try_from(take).expect("take <= BATCH");
    }
    unreachable!("WOTS+C grinding exhausted all 2^21 canonical counters")
}
