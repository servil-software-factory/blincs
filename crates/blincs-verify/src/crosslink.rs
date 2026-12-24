//! Crosslink Weighted PoS Multisig Verification API (exact `u128` quorum math,
//! dual-direction short-circuiting, upfront header & duplicate pre-screening,
//! 64-byte cache-line aligned validator keys, and batched `H_VK` checks).

use crate::SignetId;
use crate::shape::{MAX_CTX_LEN, SIGNET_ID_LEN};
use crate::verify_core::{
    ParsedHeader, build_vk_block, ct_eq_24, derive_k_msg, derive_x, ensure_init, hash_d_msg_slice, parse_and_validate_header, reconstruct_root_from_x,
};
use blake3_servil_core::Mode;
use blake3_servil_core::throughput::{self, TreeHasher};

/// Weighted PoS quorum rule evaluated in exact overflow-free `u128` arithmetic.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum QuorumRule {
    /// Strictly greater than two-thirds (`3 * valid_weight > 2 * total_weight`).
    /// Short-circuit rejects as soon as `3 * (valid_weight + remaining_weight) <= 2 * total_weight`.
    StrictTwoThirds,
    /// At least two-thirds (`3 * valid_weight >= 2 * total_weight`).
    /// Short-circuit rejects as soon as `3 * (valid_weight + remaining_weight) < 2 * total_weight`.
    AtLeastTwoThirds,
}

impl QuorumRule {
    /// Returns `true` iff `valid_weight` satisfies this quorum rule against `total_weight`,
    /// computed in exact overflow-free arithmetic across all `0..=u128::MAX`.
    /// Always returns `false` when `total_weight == 0` (fail closed).
    #[inline]
    pub const fn meets(self, valid_weight: u128, total_weight: u128) -> bool {
        if total_weight == 0 {
            return false;
        }
        let q = total_weight / 3;
        let r = total_weight % 3;
        let required = match self {
            Self::StrictTwoThirds => 2 * q + (2 * r) / 3 + 1,
            Self::AtLeastTwoThirds => 2 * q + (2 * r + 2) / 3,
        };
        valid_weight >= required
    }

    /// Returns `true` iff `max_possible_weight = valid_weight + remaining_weight` can still reach quorum.
    #[inline]
    pub const fn can_reach(self, max_possible_weight: u128, total_weight: u128) -> bool {
        self.meets(max_possible_weight, total_weight)
    }
}

/// 64-byte cache-line aligned validator verifying key and stake weight (`BatchVerifyingKey`).
#[repr(C, align(64))]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ValidatorKey {
    /// 24-byte BLINCS verifying key (`SignetId`).
    pub id: SignetId,
    /// Validator stake weight (summed in exact `u128`).
    pub weight: u64,
}

impl ValidatorKey {
    /// Construct a cache-line aligned `ValidatorKey`.
    #[inline]
    pub const fn new(id: SignetId, weight: u64) -> Self {
        Self { id, weight }
    }
}

/// One validator's submitted signature referencing an entry in the validator set.
#[derive(Clone, Copy, Debug)]
pub struct ValidatorSig<'a> {
    /// Index into the `validators: &[ValidatorKey]` slice.
    pub validator_index: usize,
    /// Raw BLINCS wire signature bytes.
    pub sig: &'a [u8],
}

/// Detailed result of weighted PoS quorum verification.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct QuorumOutcome {
    /// Whether the quorum rule was satisfied (`true`) or failed (`false`).
    pub accepted: bool,
    /// Exact total stake weight of verified valid signatures.
    pub valid_weight: u128,
    /// Exact total stake weight of the entire validator set.
    pub total_weight: u128,
    /// Count of signatures cryptographically verified as valid before decision.
    pub verified_valid: usize,
    /// Count of signatures cryptographically verified as invalid before decision.
    pub verified_invalid: usize,
    /// Count of submissions rejected upfront (out-of-range index, duplicate validator, or malformed header).
    pub rejected_prescreen: usize,
    /// Count of valid-header submissions skipped due to dual-direction short-circuiting.
    pub skipped_short_circuit: usize,
}

#[derive(Clone, Copy)]
struct Candidate<'a> {
    #[cfg_attr(not(feature = "std"), allow(dead_code))]
    weight: u64,
    vk: [u8; SIGNET_ID_LEN],
    hdr: ParsedHeader,
    sig: &'a [u8],
}

/// Evaluate one micro-batch of up to `16` candidates using batched `H_VK` (`throughput::hash_many`).
fn eval_micro_batch(batch: &[Candidate<'_>], ctx: &[u8], msg: &[u8], results: &mut [bool]) {
    debug_assert!(batch.len() <= 16 && results.len() == batch.len());
    let mut vk_blocks = [[0u8; 64]; 16];
    let mut vk_digests = [[0u8; 32]; 16];
    for (i, cand) in batch.iter().enumerate() {
        let pub_th = TreeHasher::new(Mode::Keyed(&cand.hdr.p)).on_this_core();
        let k_msg = derive_k_msg(&pub_th, &cand.vk, &cand.hdr.r, cand.hdr.shape, cand.hdr.e_hi);
        let d_msg = hash_d_msg_slice(&k_msg, ctx, msg);
        let x = derive_x(&pub_th, &d_msg, &cand.hdr.r);
        let root = reconstruct_root_from_x(&pub_th, &cand.hdr, &x, cand.sig);
        vk_blocks[i] = build_vk_block(&cand.hdr.p, &root, cand.hdr.shape.to_bytes());
    }
    let n = batch.len();
    throughput::hash_many(Mode::Plain, &vk_blocks[..n], &mut vk_digests[..n]);
    for i in 0..n {
        let mut got = [0u8; SIGNET_ID_LEN];
        got.copy_from_slice(&vk_digests[i][..SIGNET_ID_LEN]);
        results[i] = ct_eq_24(&got, &batch[i].vk);
    }
}

/// Choose the largest safe micro-batch size (`1..=16`) such that even if every signature in the
/// batch turns out valid (or invalid), we avoid unnecessary work past an earlier threshold crossing.
#[cfg(feature = "std")]
#[inline]
fn adaptive_batch_size(candidates: &[Candidate<'_>], valid_weight: u128, remaining_weight: u128, total_weight: u128, rule: QuorumRule) -> usize {
    let cap = candidates.len().min(16);
    if cap <= 1 {
        return cap;
    }
    let mut acc_ok = valid_weight;
    let mut acc_rem = remaining_weight;
    for (i, c) in candidates[..cap].iter().enumerate() {
        let w = u128::from(c.weight);
        acc_ok += w;
        acc_rem -= w;
        // Stop the batch right at the earliest index that could trigger short-circuit accept or reject!
        if rule.meets(acc_ok, total_weight) || !rule.can_reach(valid_weight + acc_rem, total_weight) {
            return i + 1;
        }
    }
    cap
}

/// Verify a Crosslink weighted PoS quorum with descending-weight scheduling, O(1) upfront
/// pre-screening of duplicate/out-of-range validators and malformed headers, exact `u128`
/// arithmetic, adaptive micro-batching, and dual-direction short-circuiting.
///
/// **Caller deduplication contract:** `submissions` must be deduplicated per `validator_index`
/// by the caller (e.g., consensus layer). If duplicate `validator_index` entries are present,
/// only the first encounter is considered (regardless of header syntax) and any subsequent
/// duplicate for that validator is ignored.
///
/// Requires `std` for sorting/dedup scratch; see [`verify_quorum_no_alloc`] for `#![no_std]`.
#[cfg(feature = "std")]
pub fn verify_quorum(validators: &[ValidatorKey], submissions: &[ValidatorSig<'_>], ctx: &[u8], msg: &[u8], rule: QuorumRule) -> QuorumOutcome {
    ensure_init();
    let total_weight: u128 = validators.iter().map(|v| u128::from(v.weight)).sum();
    if total_weight == 0 || ctx.len() > MAX_CTX_LEN {
        return QuorumOutcome {
            accepted: false,
            valid_weight: 0,
            total_weight,
            verified_valid: 0,
            verified_invalid: 0,
            rejected_prescreen: submissions.len(),
            skipped_short_circuit: 0,
        };
    }

    // 1. O(1) per-submission upfront pre-screen BEFORE hashing a single byte.
    //    Caller contract: `submissions` must be deduplicated per `validator_index` by the caller
    //    (e.g., consensus layer); if duplicates appear, `seen[idx]` is marked uniformly on the
    //    first encounter regardless of header syntax so later duplicates are always dropped.
    let mut seen = std::vec![false; validators.len()];
    let mut candidates = std::vec::Vec::with_capacity(submissions.len());
    let mut rejected_prescreen = 0usize;
    let mut remaining_weight = 0u128;

    for sub in submissions {
        if sub.validator_index >= validators.len() {
            rejected_prescreen += 1;
            continue;
        }
        if seen[sub.validator_index] {
            rejected_prescreen += 1;
            continue;
        }
        seen[sub.validator_index] = true;
        let v = &validators[sub.validator_index];
        if v.weight == 0 {
            rejected_prescreen += 1;
            continue;
        }
        let Some(hdr) = parse_and_validate_header(sub.sig) else {
            rejected_prescreen += 1;
            continue;
        };
        remaining_weight += u128::from(v.weight);
        candidates.push(Candidate { weight: v.weight, vk: *v.id.as_bytes(), hdr, sig: sub.sig });
    }

    // 2. Immediate short-circuit reject BEFORE any cryptographic work if remaining weight is insufficient!
    if !rule.can_reach(remaining_weight, total_weight) {
        return QuorumOutcome {
            accepted: false,
            valid_weight: 0,
            total_weight,
            verified_valid: 0,
            verified_invalid: 0,
            rejected_prescreen,
            skipped_short_circuit: candidates.len(),
        };
    }

    // 3. Descending-weight schedule: verify highest-stake validators first to minimize work.
    candidates.sort_unstable_by(|a, b| b.weight.cmp(&a.weight));

    let mut valid_weight = 0u128;
    let mut verified_valid = 0usize;
    let mut verified_invalid = 0usize;
    let mut pos = 0usize;
    let mut flags = [false; 16];

    while pos < candidates.len() {
        let take = adaptive_batch_size(&candidates[pos..], valid_weight, remaining_weight, total_weight, rule);
        eval_micro_batch(&candidates[pos..pos + take], ctx, msg, &mut flags[..take]);
        for i in 0..take {
            let w = u128::from(candidates[pos + i].weight);
            remaining_weight -= w;
            if flags[i] {
                valid_weight += w;
                verified_valid += 1;
            } else {
                verified_invalid += 1;
            }
        }
        pos += take;
        if rule.meets(valid_weight, total_weight) {
            return QuorumOutcome {
                accepted: true,
                valid_weight,
                total_weight,
                verified_valid,
                verified_invalid,
                rejected_prescreen,
                skipped_short_circuit: candidates.len() - pos,
            };
        }
        if !rule.can_reach(valid_weight + remaining_weight, total_weight) {
            return QuorumOutcome {
                accepted: false,
                valid_weight,
                total_weight,
                verified_valid,
                verified_invalid,
                rejected_prescreen,
                skipped_short_circuit: candidates.len() - pos,
            };
        }
    }

    QuorumOutcome {
        accepted: rule.meets(valid_weight, total_weight),
        valid_weight,
        total_weight,
        verified_valid,
        verified_invalid,
        rejected_prescreen,
        skipped_short_circuit: 0,
    }
}

/// Zero-allocation `#![no_std]` weighted PoS quorum verification.
///
/// Caller provides a mutable `seen: &mut [bool]` scratch slice of length `validators.len()`
/// (cleared internally before use). Submissions must be caller-deduplicated per `validator_index`:
/// only the first encounter of each `validator_index` is considered (regardless of header syntax)
/// and any subsequent duplicate for the same validator is ignored. Submissions are verified in
/// caller order (pass descending weight order for optimal short-circuiting) with dual-direction
/// short-circuit accept/reject.
pub fn verify_quorum_no_alloc(
    validators: &[ValidatorKey],
    submissions: &[ValidatorSig<'_>],
    ctx: &[u8],
    msg: &[u8],
    rule: QuorumRule,
    seen: &mut [bool],
) -> QuorumOutcome {
    assert_eq!(seen.len(), validators.len(), "seen scratch must match validators.len()");
    ensure_init();
    seen.fill(false);
    let total_weight: u128 = validators.iter().map(|v| u128::from(v.weight)).sum();
    if total_weight == 0 || ctx.len() > MAX_CTX_LEN {
        return QuorumOutcome {
            accepted: false,
            valid_weight: 0,
            total_weight,
            verified_valid: 0,
            verified_invalid: 0,
            rejected_prescreen: submissions.len(),
            skipped_short_circuit: 0,
        };
    }

    // Pass 1: count valid-header unique weight upfront (zero hashing), marking `seen` uniformly on first encounter.
    let mut remaining_weight = 0u128;
    let mut valid_candidates = 0usize;
    let mut rejected_prescreen = 0usize;
    for sub in submissions {
        if sub.validator_index >= validators.len() || seen[sub.validator_index] {
            rejected_prescreen += 1;
            continue;
        }
        seen[sub.validator_index] = true;
        if validators[sub.validator_index].weight == 0 || parse_and_validate_header(sub.sig).is_none() {
            rejected_prescreen += 1;
            continue;
        }
        remaining_weight += u128::from(validators[sub.validator_index].weight);
        valid_candidates += 1;
    }

    if !rule.can_reach(remaining_weight, total_weight) {
        return QuorumOutcome {
            accepted: false,
            valid_weight: 0,
            total_weight,
            verified_valid: 0,
            verified_invalid: 0,
            rejected_prescreen,
            skipped_short_circuit: valid_candidates,
        };
    }

    // Pass 2: verify unique valid-header submissions with dual-direction short-circuiting.
    seen.fill(false);
    let mut valid_weight = 0u128;
    let mut verified_valid = 0usize;
    let mut verified_invalid = 0usize;
    let mut processed = 0usize;
    for sub in submissions {
        if sub.validator_index >= validators.len() || seen[sub.validator_index] {
            continue;
        }
        seen[sub.validator_index] = true;
        let v = &validators[sub.validator_index];
        if v.weight == 0 {
            continue;
        }
        let Some(hdr) = parse_and_validate_header(sub.sig) else {
            continue;
        };
        processed += 1;
        let w = u128::from(v.weight);
        remaining_weight -= w;
        let cand = [Candidate { weight: v.weight, vk: *v.id.as_bytes(), hdr, sig: sub.sig }];
        let mut ok = [false; 1];
        eval_micro_batch(&cand, ctx, msg, &mut ok);
        if ok[0] {
            valid_weight += w;
            verified_valid += 1;
        } else {
            verified_invalid += 1;
        }
        if rule.meets(valid_weight, total_weight) {
            return QuorumOutcome {
                accepted: true,
                valid_weight,
                total_weight,
                verified_valid,
                verified_invalid,
                rejected_prescreen,
                skipped_short_circuit: valid_candidates - processed,
            };
        }
        if !rule.can_reach(valid_weight + remaining_weight, total_weight) {
            return QuorumOutcome {
                accepted: false,
                valid_weight,
                total_weight,
                verified_valid,
                verified_invalid,
                rejected_prescreen,
                skipped_short_circuit: valid_candidates - processed,
            };
        }
    }

    QuorumOutcome {
        accepted: rule.meets(valid_weight, total_weight),
        valid_weight,
        total_weight,
        verified_valid,
        verified_invalid,
        rejected_prescreen,
        skipped_short_circuit: 0,
    }
}

/// Batch-verify a slice of `(SignetId, signature_bytes)` pairs against one `(ctx, msg)`,
/// returning `true` iff every signature in the batch is valid (short-circuiting on the first
/// invalid header or invalid cryptographic batch).
pub fn verify_batch(items: &[(SignetId, &[u8])], ctx: &[u8], msg: &[u8]) -> bool {
    ensure_init();
    if ctx.len() > MAX_CTX_LEN {
        return false;
    }
    let mut idx = 0usize;
    let mut flags = [false; 16];
    while idx < items.len() {
        let take = (items.len() - idx).min(16);
        let mut cands_arr = [Candidate {
            weight: 1,
            vk: [0u8; SIGNET_ID_LEN],
            hdr: ParsedHeader { shape: crate::Shape::VOLATILE_10_10_14, e_hi: 0, p: [0u8; 32], r: [0u8; 32] },
            sig: &[],
        }; 16];
        for i in 0..take {
            let (id, sig) = items[idx + i];
            let Some(hdr) = parse_and_validate_header(sig) else {
                return false;
            };
            cands_arr[i] = Candidate { weight: 1, vk: *id.as_bytes(), hdr, sig };
        }
        eval_micro_batch(&cands_arr[..take], ctx, msg, &mut flags[..take]);
        for &ok in &flags[..take] {
            if !ok {
                return false;
            }
        }
        idx += take;
    }
    true
}
