# BLINCS-128 (`SLINCS-128[BLAKE3]`, `rev 2026-12-10-r2`) Design Rationale

This document explains the architectural choices behind **`BLINCS-128`** (`SLINCS-128[BLAKE3]`, `rev 2026-12-10-r2`, crates `blincs` and `blincs-verify`). For the normative byte-level specification, see [`SPEC.md`](SPEC.md).

---

## 1. Security Target and Standard BLAKE3 Primitives

BLINCS-128 (`rev 2026-12-10-r2`) targets $\ge 128$-bit QROM EU-CMA/SUF-CMA security at **$q_s = 2^{30}$ signatures across $U = 2^{50}$ concurrent users** while keeping every tree, chain, and PRF call inside a **single 64-byte standard BLAKE3 compression** with zero signature-time grinding (`p99 = mean` work):

- **48-byte verifying key (`32 B pk_seed || 16 B root`) and 64-byte signing seed (`32 B sk_seed || 32 B pk_seed`):** a full 256-bit `pk_seed` used directly as the BLAKE3 keyed-hash key gives $> 128$-bit multi-user collision resistance even at $U = 2^{50}$ without carrying `pk_seed` inside each signature or hashing an extra start-of-verify key derivation block.
- **Standard BLAKE3 counter-tweak (`t < 2^{58}`) with 32-byte folded Dual PRF (`0x4`/`0x8`):** encoding the 4-bit domain (`0x1..=0xF`) and all tree/leaf/chain coordinates directly into the 64-bit BLAKE3 block counter `t` (with `bits [63:58] = 0`) eliminates in-block ADRS headers completely. Secret PRF domains `0x4 FORS_PRF` and `0x8 WOTS_PRF` emit only the 32-byte folded root digest (`2 × 16 B` paired secrets per compression, never reading upper XOF bytes `32..63`), keeping every output strictly inside standard BLAKE3's folded output boundary.
- **Zero-grinding, zero-table `WOTS-MT` (`w = 5, L = 64, S = 89`):** constant-sum base-5 digits (`0..=4`, max `4` steps per chain, exact sum `89`, `2^{128}` bijection via 64-bit binomial combinadic unranking) eliminate all signature-time grinding loops and rejection sampling. Both signing and verification are 100% deterministic in compression count (`560` compressions on Verify, `240,832` on cached Sign, `5,079,039` on KeyGen), with zero ROM lookup tables (`0 B` static tables) using 4-way lockstep branchless combinadic unranking.
- **Pure FORS (`16 × 2^{11}`) + `[8, 8, 14]` 3-layer hypertree (`H = 30`) + 4-ary 64-byte folding (`WOTS_QUAD`, `FORS_ROOT`):** pure binary FORS avoids variable-count Octopus branches and keeps circuit and software execution strictly static; `WOTS_QUAD` folds `64 -> 16 -> 4 -> 1` in `21` compressions and `FORS_ROOT` folds `16 -> 4 -> 1` in `5` compressions.
- **Compact `6,656`-byte wire layout:** `32 B` `R` + `16 × 16 B` FORS leaves + `16 × 11 × 16 B` FORS auth paths + `3 × 64 × 16 B` WOTS-MT signatures + `30 × 16 B` hypertree auth paths (`32 + 256 + 2,816 + 3,072 + 480 = 6,656 B`).

---

## 2. Single-Threaded SIMD Architecture and Crash-Only Engineering

- **Strictly single-threaded (`blake3-servil-core`):** zero background worker threads and zero global thread pools; all hashing runs on the calling thread through general-purpose Z3-proved counter-tweak primitives (`compress_counter_range(&[], ...)` for 0-byte `range0` Dual PRF batches, `compress_many_at`, `compress_many_32_sequential_trunc16`, and `compress_chains_16_strided`).
- **Silicon-tuned tiling & `512 KiB` `h = 0..=14` host cache:** `Signet` caches all `16,384` layer-2 leaves and internal nodes (`h = 0..=14`, `512 KiB`, verified against Cache Rule `C3`), eliminating L2 leaf recomputation on Sign. Dynamic `L0 (256)` and `L1 (256)` trees fuse their top Merkle levels (`16 -> 8 -> 4 -> 2`) to eliminate 1-lane tail calls, and FORS signing tiles cleanly in L2 cache.
- **Branchless zero-copy verification & `#![no_std]` embedded support:** `SignetId::verify` / `verify_with` and `blincs-verify` run strictly on `Dispatch::OnCore` in fixed stack buffers (`0 B` heap, `0 B` lookup tables), using 4-way lockstep branchless `wots_mt_unrank_buckets` (direct bucket placement without an intermediate digit array), branchless `pack_merkle_pair` / `order_pair`, and pre-padded `8/16/32`-lane verify waves. `#![no_std]` `CompactSignet` uses a `4 KiB` external Flash cache (`h = 7..=14`, `256` slots) and streams FORS in small batches aligned with Cortex-M33/M55.
- **Pure crash-only lifecycle:** `#![deny(unsafe_code)]` in `blincs` (only the audited OS CSPRNG syscall wrapper in `src/randomness.rs`), `#![forbid(unsafe_code)]` in `blincs-verify`, zero `Drop` implementations, zero `debug_assert!`s, and mandatory pre-release self-verification before returning any `Imprint`.
