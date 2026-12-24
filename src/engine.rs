//! Internal BLINCS hashing engine wrapping `blake3-servil-core` counter-tweak primitives.

#[cfg(feature = "std")]
use crate::params::t_ht_node;
use crate::params::{N, WOTS_STEPS};
use blake3_servil_core::Mode;
use blake3_servil_core::throughput::TreeHasher;

/// Execution dispatch policy for single-threaded `blake3-servil-core` batch operations.
#[derive(Clone, Copy)]
pub(crate) enum Dispatch {
    /// Wide bulk signing/keygen waves on the calling thread (AVX-512 / SME2 when available).
    #[cfg(feature = "std")]
    Bulk,
    /// Small on-core verification and active-chain waves (`TreeHasher::on_this_core`).
    OnCore,
}

/// Prepared keyed hashing engine for Design X single-block counter-tweak domains.
pub(crate) struct HashEngine {
    hasher: TreeHasher,
}

impl HashEngine {
    #[inline]
    pub(crate) fn new(key: [u8; 32], dispatch: Dispatch) -> Self {
        let bulk = TreeHasher::new(Mode::Keyed(&key));
        let hasher = match dispatch {
            #[cfg(feature = "std")]
            Dispatch::Bulk => bulk,
            Dispatch::OnCore => bulk.on_this_core(),
        };
        Self { hasher }
    }

    #[inline]
    pub(crate) fn hasher(&self) -> &TreeHasher {
        &self.hasher
    }

    /// Compress one single-block (`<= 64 B`) input at exact counter `t` (`flags = 0x1B`).
    #[inline]
    pub(crate) fn compress_at(&self, input: &[u8], counter: u64) -> [u8; 32] {
        *self.hasher.compress_at(input, counter).as_bytes()
    }

    /// Compress one single-block (`<= 64 B`) input at exact counter `t`, truncated to 16 bytes.
    #[inline]
    pub(crate) fn compress_at_n(&self, input: &[u8], counter: u64) -> [u8; N] {
        let full = self.compress_at(input, counter);
        let mut out = [0u8; N];
        out.copy_from_slice(&full[..N]);
        out
    }

    /// Compress an empty single-block input (`0 B`) at consecutive 64-bit counters into 32 B digests.
    #[inline]
    pub(crate) fn compress_counter_range_empty_32(&self, start_counter: u64, out: &mut [[u8; 32]]) {
        self.hasher.compress_counter_range(&[], start_counter, out);
    }

    /// Compress `inputs.len()` fixed-width (`16`, `32`, or `64` B) inputs with per-lane counters.
    #[cfg(feature = "std")]
    #[inline]
    pub(crate) fn compress_many<const B: usize>(&self, inputs: &[[u8; B]], counters: &[u64], out: &mut [[u8; N]]) {
        assert_eq!(inputs.len(), out.len());
        assert_eq!(counters.len(), out.len());
        self.hasher.compress_many_at_trunc16(inputs, counters, out);
    }

    /// Compress `inputs.len()` 32-byte inputs at consecutive 64-bit counters into 16-byte digests.
    #[cfg(feature = "std")]
    #[inline]
    pub(crate) fn compress_many_32_seq(&self, inputs: &[[u8; 32]], start_counter: u64, out: &mut [[u8; N]]) {
        assert_eq!(inputs.len(), out.len());
        self.hasher.compress_many_32_sequential_trunc16(inputs, start_counter, out);
    }

    /// Advance `init.len()` 16-byte chains by `steps` iterations with per-lane `lane_stride`.
    #[inline]
    pub(crate) fn compress_chains_16_strided(&self, init: &[[u8; 16]], start_counter: u64, lane_stride: u32, steps: u32, out: &mut [[u8; N]]) {
        assert_eq!(init.len(), out.len());
        assert!(steps <= u32::from(WOTS_STEPS));
        assert!((start_counter & 3) + u64::from(steps) <= u64::from(WOTS_STEPS));
        self.hasher.compress_chains_16_strided_trunc16(init, start_counter, lane_stride, steps, out);
    }

    /// Walk a Design X binary-heap `HT_NODE` authentication path from `leaf` at `leaf_index`
    /// up `hl = auth_path.len()` levels for `(layer, tree)`.
    #[cfg(feature = "std")]
    #[inline]
    pub(crate) fn walk_ht_path(&self, leaf: &[u8; N], auth_path: &[[u8; N]], layer: u8, tree: u64, leaf_index: u64) -> [u8; N] {
        let hl = auth_path.len() as u8;
        let mut cur = *leaf;
        let mut u = leaf_index;
        let mut pair = [0u8; 32];
        for (idx, sib) in auth_path.iter().enumerate() {
            let h = (idx + 1) as u8;
            if (u & 1) == 0 {
                pair[0..N].copy_from_slice(&cur);
                pair[N..32].copy_from_slice(sib);
            } else {
                pair[0..N].copy_from_slice(sib);
                pair[N..32].copy_from_slice(&cur);
            }
            u >>= 1;
            cur = self.compress_at_n(&pair, t_ht_node(layer, tree, hl, h, u));
        }
        cur
    }
}
