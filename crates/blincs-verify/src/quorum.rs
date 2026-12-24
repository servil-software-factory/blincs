//! Generic weighted-threshold quorum and batch verification for BLINCS signatures.
//!
//! Designed for any multi-party approval workflow (threshold multisigs, release sign-offs,
//! governance votes, or BFT quorums):
//! - exact overflow-free `u128` threshold arithmetic across all `0..=u128::MAX`
//! - upfront `O(1)` header, bounds, and duplicate pre-screening before hashing any message bytes
//! - descending-weight scheduling with adaptive micro-batching (`H_VK` via `throughput::hash_many`)
//! - dual-direction short-circuiting (stops as soon as quorum is guaranteed met or impossible)
//! - `#![no_std]` zero-allocation entry point ([`verify_quorum_no_alloc`]) and all-valid batch helper
//!   ([`verify_batch`])

use crate::VerifyingKey;
use crate::shape::{MAX_CTX_LEN, VERIFYING_KEY_LEN};
use crate::verify_core::{ParsedHeader, build_vk_block, ct_eq, ensure_init, parse_and_validate_header, reconstruct_root_parsed, verify_parsed};
use blake3_servil_core::{Mode, throughput};

/// Weighted approval threshold evaluated in exact overflow-free `u128` arithmetic.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Threshold {
    /// Strictly greater than two-thirds of total weight (`3 * valid_weight > 2 * total_weight`).
    StrictTwoThirds,
    /// At least two-thirds of total weight (`3 * valid_weight >= 2 * total_weight`).
    AtLeastTwoThirds,
    /// Strictly greater than half of total weight (`2 * valid_weight > total_weight`).
    StrictMajority,
    /// At least an explicit non-zero weight target (`valid_weight >= required`).
    /// Fails closed if `required == 0` or `required > total_weight`.
    AtLeast(u128),
}

impl Threshold {
    /// Return the exact minimum `valid_weight` required to satisfy this threshold against
    /// `total_weight`, or `None` if no valid weight can satisfy it (fail-closed when
    /// `total_weight == 0`, or when `AtLeast(req)` has `req == 0` or `req > total_weight`).
    #[inline]
    pub const fn required_weight(self, total_weight: u128) -> Option<u128> {
        if total_weight == 0 {
            return None;
        }
        match self {
            Self::StrictTwoThirds => {
                let q = total_weight / 3;
                let r = total_weight % 3;
                Some(2 * q + (2 * r) / 3 + 1)
            }
            Self::AtLeastTwoThirds => {
                let q = total_weight / 3;
                let r = total_weight % 3;
                Some(2 * q + (2 * r + 2) / 3)
            }
            Self::StrictMajority => Some(total_weight / 2 + 1),
            Self::AtLeast(req) => {
                if req == 0 || req > total_weight {
                    None
                } else {
                    Some(req)
                }
            }
        }
    }

    /// Returns `true` iff `valid_weight` satisfies this threshold against `total_weight`,
    /// computed in exact overflow-free arithmetic across all `0..=u128::MAX`.
    #[inline]
    pub const fn meets(self, valid_weight: u128, total_weight: u128) -> bool {
        match self.required_weight(total_weight) {
            Some(required) => valid_weight >= required,
            None => false,
        }
    }

    /// Returns `true` iff `max_possible_weight = valid_weight + remaining_weight` can still reach
    /// this threshold.
    #[inline]
    pub const fn can_reach(self, max_possible_weight: u128, total_weight: u128) -> bool {
        self.meets(max_possible_weight, total_weight)
    }
}

/// 64-byte cache-line aligned verifying key and weight for a member of a weighted signer set.
#[repr(C, align(64))]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WeightedKey {
    /// 24-byte BLINCS verifying key.
    pub key: VerifyingKey,
    /// Non-negative weight assigned to this key (summed in exact `u128`).
    pub weight: u64,
}

impl WeightedKey {
    /// Construct a cache-line aligned `WeightedKey`.
    #[inline]
    pub const fn new(key: VerifyingKey, weight: u64) -> Self {
        Self { key, weight }
    }
}

/// A submitted signature referencing a member of the `&[WeightedKey]` set by index.
#[derive(Clone, Copy, Debug)]
pub struct IndexedSignature<'a> {
    /// Zero-based index into the `keys: &[WeightedKey]` slice.
    pub signer_index: usize,
    /// Raw BLINCS wire signature bytes.
    pub signature: &'a [u8],
}

impl<'a> IndexedSignature<'a> {
    /// Construct an `IndexedSignature` pairing `signer_index` with raw wire `signature` bytes.
    #[inline]
    pub const fn new(signer_index: usize, signature: &'a [u8]) -> Self {
        Self { signer_index, signature }
    }
}

/// Detailed result of weighted quorum verification.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct QuorumOutcome {
    /// Whether the threshold was satisfied (`true`) or failed (`false`).
    pub accepted: bool,
    /// Exact total weight of verified valid signatures.
    pub valid_weight: u128,
    /// Exact total weight of the entire key set.
    pub total_weight: u128,
    /// Count of signatures cryptographically verified as valid before decision.
    pub verified_valid: usize,
    /// Count of signatures cryptographically verified as invalid before decision.
    pub verified_invalid: usize,
    /// Count of submissions rejected upfront (out-of-range index, duplicate signer, zero weight, or malformed header).
    pub rejected_prescreen: usize,
    /// Count of valid-header submissions skipped due to dual-direction short-circuiting.
    pub skipped_short_circuit: usize,
}

#[derive(Clone, Copy)]
struct QuorumTally {
    total_weight: u128,
    valid_weight: u128,
    remaining_weight: u128,
    verified_valid: usize,
    verified_invalid: usize,
    rejected_prescreen: usize,
}

impl QuorumTally {
    #[inline]
    const fn new(total_weight: u128) -> Self {
        Self { total_weight, valid_weight: 0, remaining_weight: 0, verified_valid: 0, verified_invalid: 0, rejected_prescreen: 0 }
    }

    #[inline]
    fn record(&mut self, weight: u64, ok: bool) {
        let w = u128::from(weight);
        self.remaining_weight -= w;
        if ok {
            self.valid_weight += w;
            self.verified_valid += 1;
        } else {
            self.verified_invalid += 1;
        }
    }

    #[inline]
    const fn finish(self, accepted: bool, skipped_short_circuit: usize) -> QuorumOutcome {
        QuorumOutcome {
            accepted,
            valid_weight: self.valid_weight,
            total_weight: self.total_weight,
            verified_valid: self.verified_valid,
            verified_invalid: self.verified_invalid,
            rejected_prescreen: self.rejected_prescreen,
            skipped_short_circuit,
        }
    }
}

/// Single-owner upfront submission pre-screen shared by both `std` and `no_alloc` quorum paths.
///
/// Marks `seen[item.signer_index]` uniformly on the first in-range encounter regardless of header
/// syntax so later duplicates for the same signer are always dropped consistently.
#[inline]
fn prescreen_one(keys: &[WeightedKey], seen: &mut [bool], item: &IndexedSignature<'_>) -> Option<(u64, [u8; VERIFYING_KEY_LEN], ParsedHeader)> {
    if item.signer_index >= keys.len() {
        return None;
    }
    if seen[item.signer_index] {
        return None;
    }
    seen[item.signer_index] = true;
    let entry = &keys[item.signer_index];
    if entry.weight == 0 {
        return None;
    }
    let hdr = parse_and_validate_header(item.signature)?;
    Some((entry.weight, *entry.key.as_bytes(), hdr))
}

#[cfg(feature = "std")]
#[derive(Clone, Copy)]
struct Candidate<'a> {
    weight: u64,
    vk: [u8; VERIFYING_KEY_LEN],
    hdr: ParsedHeader,
    sig: &'a [u8],
}

/// Evaluate one micro-batch of up to `16` candidates using batched `H_VK` (`throughput::hash_many`).
#[cfg(feature = "std")]
fn eval_micro_batch(batch: &[Candidate<'_>], ctx: &[u8], msg: &[u8], results: &mut [bool]) {
    debug_assert!(batch.len() <= 16 && results.len() == batch.len());
    let mut vk_blocks = [[0u8; 64]; 16];
    let mut vk_digests = [[0u8; 32]; 16];
    for (i, cand) in batch.iter().enumerate() {
        let root = reconstruct_root_parsed(&cand.vk, &cand.hdr, ctx, msg, cand.sig);
        vk_blocks[i] = build_vk_block(&cand.hdr.p, &root, cand.hdr.shape.to_bytes());
    }
    let n = batch.len();
    throughput::hash_many(Mode::Plain, &vk_blocks[..n], &mut vk_digests[..n]);
    for i in 0..n {
        let mut got = [0u8; VERIFYING_KEY_LEN];
        got.copy_from_slice(&vk_digests[i][..VERIFYING_KEY_LEN]);
        results[i] = ct_eq(&got, &batch[i].vk);
    }
}

/// Choose the largest safe micro-batch size (`1..=16`) such that we avoid unnecessary work past
/// the earliest threshold crossing (accept or reject).
#[cfg(feature = "std")]
#[inline]
fn adaptive_batch_size(candidates: &[Candidate<'_>], tally: &QuorumTally, threshold: Threshold) -> usize {
    let cap = candidates.len().min(16);
    if cap <= 1 {
        return cap;
    }
    let mut acc_ok = tally.valid_weight;
    let mut acc_rem = tally.remaining_weight;
    for (i, c) in candidates[..cap].iter().enumerate() {
        let w = u128::from(c.weight);
        acc_ok += w;
        acc_rem -= w;
        if threshold.meets(acc_ok, tally.total_weight) || !threshold.can_reach(tally.valid_weight + acc_rem, tally.total_weight) {
            return i + 1;
        }
    }
    cap
}

/// Verify a weighted signature quorum over `(ctx, msg)` with descending-weight scheduling, `O(1)`
/// upfront pre-screening of duplicate/out-of-range signers and malformed headers, exact `u128`
/// threshold arithmetic, adaptive micro-batching, and dual-direction short-circuiting.
///
/// **Caller deduplication contract:** `signatures` should be deduplicated per `signer_index` by
/// the caller. If duplicate `signer_index` entries appear, only the first encounter is considered
/// (regardless of header syntax) and any subsequent duplicate for that signer is dropped.
///
/// Requires `std` for sorting/dedup scratch; see [`verify_quorum_no_alloc`] for `#![no_std]`.
#[cfg(feature = "std")]
pub fn verify_quorum(keys: &[WeightedKey], signatures: &[IndexedSignature<'_>], ctx: &[u8], msg: &[u8], threshold: Threshold) -> QuorumOutcome {
    ensure_init();
    let total_weight: u128 = keys.iter().map(|k| u128::from(k.weight)).sum();
    let mut tally = QuorumTally::new(total_weight);
    if threshold.required_weight(total_weight).is_none() || ctx.len() > MAX_CTX_LEN {
        tally.rejected_prescreen = signatures.len();
        return tally.finish(false, 0);
    }

    let mut seen = std::vec![false; keys.len()];
    let mut candidates = std::vec::Vec::with_capacity(signatures.len().min(keys.len()));
    for item in signatures {
        let Some((weight, vk, hdr)) = prescreen_one(keys, &mut seen, item) else {
            tally.rejected_prescreen += 1;
            continue;
        };
        tally.remaining_weight += u128::from(weight);
        candidates.push(Candidate { weight, vk, hdr, sig: item.signature });
    }

    if !threshold.can_reach(tally.remaining_weight, total_weight) {
        return tally.finish(false, candidates.len());
    }

    candidates.sort_unstable_by(|a, b| b.weight.cmp(&a.weight));

    let mut pos = 0usize;
    let mut flags = [false; 16];
    while pos < candidates.len() {
        let take = adaptive_batch_size(&candidates[pos..], &tally, threshold);
        eval_micro_batch(&candidates[pos..pos + take], ctx, msg, &mut flags[..take]);
        for i in 0..take {
            tally.record(candidates[pos + i].weight, flags[i]);
        }
        pos += take;
        if threshold.meets(tally.valid_weight, total_weight) {
            return tally.finish(true, candidates.len() - pos);
        }
        if !threshold.can_reach(tally.valid_weight + tally.remaining_weight, total_weight) {
            return tally.finish(false, candidates.len() - pos);
        }
    }

    tally.finish(threshold.meets(tally.valid_weight, total_weight), 0)
}

/// Zero-allocation `#![no_std]` weighted signature quorum verification.
///
/// Caller provides a mutable `seen: &mut [bool]` scratch slice of length `keys.len()` (cleared
/// internally before use). Duplicate `signer_index` entries follow the same uniform first-encounter
/// rule as [`verify_quorum`]. Submissions are verified in caller order (pass descending weight
/// order for optimal short-circuiting) with dual-direction short-circuit accept/reject.
pub fn verify_quorum_no_alloc(
    keys: &[WeightedKey],
    signatures: &[IndexedSignature<'_>],
    ctx: &[u8],
    msg: &[u8],
    threshold: Threshold,
    seen: &mut [bool],
) -> QuorumOutcome {
    assert_eq!(seen.len(), keys.len(), "seen scratch must match keys.len()");
    ensure_init();
    seen.fill(false);
    let total_weight: u128 = keys.iter().map(|k| u128::from(k.weight)).sum();
    let mut tally = QuorumTally::new(total_weight);
    if threshold.required_weight(total_weight).is_none() || ctx.len() > MAX_CTX_LEN {
        tally.rejected_prescreen = signatures.len();
        return tally.finish(false, 0);
    }

    // Pass 1: count valid-header unique weight upfront (zero hashing), marking `seen` uniformly.
    let mut valid_candidates = 0usize;
    for item in signatures {
        let Some((weight, _, _)) = prescreen_one(keys, seen, item) else {
            tally.rejected_prescreen += 1;
            continue;
        };
        tally.remaining_weight += u128::from(weight);
        valid_candidates += 1;
    }

    if !threshold.can_reach(tally.remaining_weight, total_weight) {
        return tally.finish(false, valid_candidates);
    }

    // Pass 2: verify unique valid-header submissions directly on the stack with dual-direction
    // short-circuiting (avoids allocating 16-slot batch arrays on `#![no_std]` stacks).
    seen.fill(false);
    let mut processed = 0usize;
    for item in signatures {
        let Some((weight, vk, hdr)) = prescreen_one(keys, seen, item) else {
            continue;
        };
        processed += 1;
        let ok = verify_parsed(&vk, &hdr, ctx, msg, item.signature);
        tally.record(weight, ok);
        if threshold.meets(tally.valid_weight, total_weight) {
            return tally.finish(true, valid_candidates - processed);
        }
        if !threshold.can_reach(tally.valid_weight + tally.remaining_weight, total_weight) {
            return tally.finish(false, valid_candidates - processed);
        }
    }

    tally.finish(threshold.meets(tally.valid_weight, total_weight), 0)
}

/// Batch-verify a slice of `(VerifyingKey, signature_bytes)` pairs against one `(ctx, msg)`,
/// returning `true` iff every signature in the batch is valid (short-circuiting on the first
/// invalid header or invalid cryptographic batch).
pub fn verify_batch(items: &[(VerifyingKey, &[u8])], ctx: &[u8], msg: &[u8]) -> bool {
    ensure_init();
    if ctx.len() > MAX_CTX_LEN {
        return false;
    }
    let mut vk_blocks = [[0u8; 64]; 16];
    let mut vk_digests = [[0u8; 32]; 16];
    for chunk in items.chunks(16) {
        if chunk.iter().any(|&(_, sig)| parse_and_validate_header(sig).is_none()) {
            return false;
        }
        let n = chunk.len();
        for (i, &(vk, sig)) in chunk.iter().enumerate() {
            let Some(hdr) = parse_and_validate_header(sig) else {
                return false;
            };
            let root = reconstruct_root_parsed(vk.as_bytes(), &hdr, ctx, msg, sig);
            vk_blocks[i] = build_vk_block(&hdr.p, &root, hdr.shape.to_bytes());
        }
        throughput::hash_many(Mode::Plain, &vk_blocks[..n], &mut vk_digests[..n]);
        for (i, &(vk, _)) in chunk.iter().enumerate() {
            let mut got = [0u8; VERIFYING_KEY_LEN];
            got.copy_from_slice(&vk_digests[i][..VERIFYING_KEY_LEN]);
            if !ct_eq(&got, vk.as_bytes()) {
                return false;
            }
        }
    }
    true
}
