# Benchmarks: `BLINCS-128` (`SLINCS-128[BLAKE3]`, `rev 2026-12-10-r2`)

`blincs` runs strictly single-threaded on the calling thread via **`blake3-servil-core`** (general-purpose Z3-proved counter-tweak single-block primitives across AVX-512, AVX2, Apple SME2, AArch64 NEON, and Arm Helium MVE; zero worker threads, zero background runtime).

To avoid bitrot from copying numbers into hand-maintained prose, this file points directly to the authoritative, automatically generated and reproducible sources for every benchmark and footprint figure:

## 1. Exact BLAKE3 Compression Counts (Zero Grinding Variance)

- **Verifier count (exact, zero variance):** **`560`** compressions on 0–64 B messages (`1` `H_MSG` + `16` `FORS_LEAF` + `176` `FORS_NODE` + `5` `FORS_ROOT` + `267` `WOTS_CHAIN` + `63` `WOTS_QUAD` + `30` `HT_NODE` + `2` extra/domain steps — see [`SPEC.md`](SPEC.md) for exact formula).
- **Signer count (exact, zero variance, `512 KiB` L2 cache):** **`240,832`** compressions (`p99 = mean`, zero grinding).
- **KeyGen count (exact):** **`5,079,039`** compressions.

## 2. Multi-Host Real-Silicon Timings (Single Core)

All multi-host measurements across dedicated native timing silicon (`Ryzen 7 9700X`, `EPYC 9255`, `Apple M6`, `Apple M4`, `Xeon Gold 6330`, `EPYC 7443`) are generated directly from pinned raw TSVs (`--when-quiet --layout-pad 0,512,1024,1536`, with full source commit and `git archive | b3sum` provenance):

- **Live interactive multi-host trade-off map:** **[https://servil-software-factory.github.io/bench-sigs/](https://servil-software-factory.github.io/bench-sigs/)**
- **Generated printable PDF report (with full provenance appendix):** **[https://servil-software-factory.github.io/bench-sigs/bench-sigs-report.pdf](https://servil-software-factory.github.io/bench-sigs/bench-sigs-report.pdf)**
- **Raw measurement TSVs, `SHA256SUMS`, `BLAKE3SUMS`, and reproduction harness:** [`servil-software-factory/bench-sigs`](https://github.com/servil-software-factory/bench-sigs)
- **BLINCS specification & results site:** **[https://blincs.shieldedlabs.net/](https://blincs.shieldedlabs.net/)**
- **Local microbenchmark crate:** run `cargo run --release --manifest-path bench/Cargo.toml` on a quiet dedicated machine.

## 3. Bare-Metal Arm Cortex-M33 & Cortex-M55 Helium MVE (`#![no_std]`)

Cross-compile and verify both `#![no_std]` bare-metal targets locally with:

```sh
cargo clippy --target thumbv8m.main-none-eabihf --no-default-features --lib -- -D warnings
cargo clippy -p blincs-verify --target thumbv8m.main-none-eabihf --lib -- -D warnings
RUSTFLAGS="-C target-cpu=cortex-m55" cargo clippy --target thumbv8m.main-none-eabihf --no-default-features --lib -- -D warnings
RUSTFLAGS="-C target-cpu=cortex-m55" cargo clippy -p blincs-verify --target thumbv8m.main-none-eabihf --lib -- -D warnings
```
