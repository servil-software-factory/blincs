# Contributing to `blincs` (`BLINCS`, Option 3 + Design X)

**`blincs`** implements **BLINCS** (Option 3 + Design X, Official Default `[10, 22]` + Official Embedded `[9, 13]` + Expert Mode, indivisible `36`-byte Core Secret, two-step isolated `master` KDF) stateless post-quantum digital signatures on standard BLAKE3, accompanied by standalone `#![no_std]` verifier crate `crates/blincs-verify` and independent pure-Python reference `reference/blincs.py`, following the Servil Software Factory Manual ([Chapter 1: How we build software](https://github.com/servil-software-factory/.github/blob/main/manual/01-philosophy.md), [Chapter 2: Contracts, modes, and shifting obligation to callers](https://github.com/servil-software-factory/.github/blob/main/manual/02-contracts-and-caller-obligations.md), [Chapter 3: Crash-only fault handling](https://github.com/servil-software-factory/.github/blob/main/manual/03-crash-only.md), and [Chapter 4: Causal testing](https://github.com/servil-software-factory/.github/blob/main/manual/04-causal-testing.md)).

## Repository layout

```text
SPEC.md                 Checked-in normative BLINCS Option 3 + Design X protocol specification
QUALITY.md              Verification layers, Causal Testing, and reproduction commands
SECURITY.md             Threat model, operational boundaries, and caller obligations
src/
  lib.rs                Public API (SigningKey, Signature, MalformedSignature, SignError, re-exports)
  backend.rs            #![no_std] SignBackend trait & concrete blake3-servil-core implementation
  params.rs             Option 3 + Design X parameters, 36 B Core Secret, two-step master KDF, SigningWorkspace
  content.rs            Context-framed keyed-BLAKE3 (HPRF / H_MSG) for slices & affine 2-pass streams
  few_time.rs           Unified binary FORS F2(11 x 2^12) signer (host wide-SIMD + compact streaming)
  one_time.rs           WOTS-MT (w=5, L=64, S=89) & hypertree signer, unified TopCache (256 KiB / 2 KiB)
  compact.rs            Zero-allocation #![no_std] Embedded [9, 13] CompactSigningKey (2 KiB Flash / 4 KiB RAM)
  randomness.rs         Atomic 32-byte state file (create, initialize), OS CSPRNG FFI, fork-safe ratchet
crates/
  blincs-verify/        Standalone #![no_std], #![forbid(unsafe_code)], zero-alloc, zero-table verifier + verify_batch
tests/
  integration.rs        End-to-end host, compact, cache interchangeability, streaming, randomness, and batch tests
  kats_and_batch.rs     All 6 Option 3 + Design X KATs, header negatives, and verify_batch verdict checks
  no_std_compact.rs     #![no_std] zero-alloc CompactSigningKey + VerifyingKey roundtrip test
reference/
  blake3.py             From-spec pure-Python BLAKE3 (35 official test vectors)
  blincs.py             Independent Python oracle for all 6 Option 3 + Design X KATs + negative tamper controls
test_vectors/           Checked-in canonical Option 3 + Design X KAT vectors (SHA-256 + BLAKE3 recorded)
tools/
  cargo_lock_hashsets.py BLAKE3 + SHA-256 hashset verification over Cargo.lock
  controls.py           Handcrafted planted-fault positive controls (executed inside a disposable copy)
  dependency_policy.py  Zero-stranger / cargo-deny / cargo-vet policy check + planted controls
  land.py               Exact-commit landing gate
verify/                 Charon + Aeneas + Lean 4.36.0 end-to-end formal verification suite
bench/                  Standalone benchmark crate using bench-hashes' `clocks`
```

## Engineering practices

- **Simplicity & immediate deletion:** prefer one clear mechanism with the fewest runtime cases and fewest new concepts. Finish changes in one landing and delete superseded code immediately.
- **Explicit caller-controlled resources:** callers invoke `initialize()` once at startup, own `SigningWorkspace` explicitly (zero `thread_local!`), and pass `workers: NonZeroUsize` explicitly (zero silent thread spawning).
- **Minimal audited `unsafe` / zero third-party deps:** root `blincs` enforces `#![deny(unsafe_code)]` (allowing only the audited OS CSPRNG FFI wrapper in `src/randomness.rs`), while `crates/blincs-verify` enforces `#![forbid(unsafe_code)]`, with `[workspace.lints]` denying `unused_must_use`, `unreachable_patterns`, `unsafe_op_in_unsafe_fn`, and `clippy::correctness`.
- **Causal Testing (SSF Manual Ch. 4):** deterministic `RED -> GREEN` split checks via [`cargo-causal`](https://github.com/servil-software-factory/cargo-causal) plus single-round cross-family AI semantic fault planting (Rule 2) and handcrafted planted-fault controls (`tools/controls.py`). Declare a `Causal-Mode:` commit trailer (or PR-body line) when a commit is not a standard bug fix (`fix`, `api`, `perf`, `refactor`).
- **Two hashes:** whenever recording or checking a file digest, record both SHA-256 and BLAKE3.
- **Measurement:** time changes with `bench/` or [`bench-sigs`](https://servil-software-factory.github.io/bench-sigs/) (`clocks`: wall time, core cycles, clock speed, and background load together) on quiet dedicated hardware.

## Gates before landing a commit

The landing gate also checks the separate `bench/` workspace with `cargo check --locked --manifest-path bench/Cargo.toml` (no measurements). When updating the core dependency, refresh both lockfiles. Install [`cargo-nextest`](https://nexte.st), then run:

```sh
python3 tools/land.py
cargo causal --base origin/main --locked
```
