# BLINCS (`blincs` & `blincs-verify`)

This repository implements **BLINCS** (**Option 3 + Design X**, `SLINCS[BLAKE3]`) stateless post-quantum digital signatures in Rust over unmodified keyed BLAKE3 (`24`-byte pure-binary verifying keys, indivisible `36`-byte Core Secrets `shape4 || entropy`, two-step isolated `master` KDF `0xE:5 -> 0xE:4/1/0`):

- **Official Default (`[10, 22]`, `H = 32`):** `4,916`-byte signatures, `403` short-message Verify compressions, `284.9 M` 128-bit signing cap, `256 KiB` frontier / `512 KiB` RAM top-tree cache (`pCut = 8`).
- **Official Embedded (`[9, 13]`, `H = 22`):** `4,756`-byte signatures, `393` short-message Verify compressions, `278k` 128-bit signing cap, `2 KiB` frontier / `4 KiB` RAM top-tree cache (`pCut = 6`, byte-identical and interchangeable between host `SigningKey` and `#![no_std]` zero-alloc `CompactSigningKey`).
- **Expert Mode:** any valid Option 3 geometry (`1 <= d <= 4`, `8 <= H <= 46`, `Shape::new`) via `SigningKey::generate` / `SigningKey::from_core_secret`, with top-tree cache bounded to `<= 256 KiB` frontier / `<= 512 KiB` RAM.

See [`SPEC.md`](SPEC.md) for the checked-in normative protocol specification, [`reference/blincs.py`](reference/blincs.py) for the executable Python oracle, and [`test_vectors/`](test_vectors/README.md) for canonical vectors.

## Contract

Full operator obligations and timing guarantees live in [`SECURITY.md`](SECURITY.md); formal proof scope lives in [`verify/README.md`](verify/README.md); wire format lives in [`SPEC.md`](SPEC.md):

- **Explicit initialization:** Call `blincs::initialize()` (or `blincs_verify::initialize()`) once at process startup before calling signing, keygen, verification, or `Randomness` APIs.
- **Explicit caller-controlled resources:** Host signing takes an explicit caller-owned `SigningWorkspace` (`544 KiB`, zero hidden `thread_local!`). Host keygen takes an explicit `workers: NonZeroUsize` thread budget (zero hidden thread spawning).
- **Wire format & verification:** `VerifyingKey::verify`, `Verifier`, and `verify_batch` fail closed across all valid shapes (`8 <= H <= 46`) with zero heap allocations, zero lookup tables, and `#![forbid(unsafe_code)]`.
- **Signing & fail-stop safety:** Every signing entry point runs mandatory pre-release `VerifyCore` (plus 32-byte digest double-execution comparison under `feature = "glitch-hardening"`) before returning a signature. On any integrity fault, OS CSPRNG error, or post-`fork()` `Randomness` reuse, the process terminates immediately with zero fail-stop I/O (crash-only: `std::process::abort()` under `std`, trapping panic under `#![no_std]`). Streaming `sign_with` reads input twice and returns `Err(SignError::StreamChanged)` if bytes or length change between passes.
- **Caller obligations:** Authenticate `VerifyingKey` out-of-band, stay within your profile's 128-bit per-key signing budget (`284.9 M` Default / `278k` Embedded) across all replicas, provision `blincs.salt` privately (or supply 32 fresh TRNG bytes to `CompactSigningKey`), and build production signers with `panic = "abort"`.
- **What stays internal:** Pre-1.0 Rust APIs may evolve between minor releases; `blincs_verify::__internal`, internal cache heap internals, and diagnostic error prose are not stable contracts.

## Rust API Terminology

| Rust type / fn | Protocol object | Size / Role |
|---|---|---|
| `initialize()` | Process-wide SIMD backend init | Must be called once before crypto APIs |
| `SigningKey` | Host wide-SIMD signing key (`DEFAULT`, `EMBEDDED`, or Expert) | 36 B Core Secret + unified frontier cache (`256 KiB` Default / `2 KiB` Embedded) |
| `SigningWorkspace` | Caller-owned host signing scratch | `544 KiB` reusable across calls (zero `thread_local!`) |
| `CompactSigningKey` | `#![no_std]` zero-alloc Embedded `[9, 13]` signing key | 36 B Core Secret + `2 KiB` Flash frontier (`4 KiB` RAM) |
| `VerifyingKey` | Hashed verifying key (`H_VK`) | 24 bytes (pure binary `[u8; 24]`) |
| `Signature` | Owned BLINCS wire signature | `4,916` B (Default), `4,756` B (Embedded) |
| `Verifier` | Streaming single-pass verifier | Zero-alloc stack state (`std::io::Write` under `std`) |
| `verify_batch` | Zero-alloc flat batch verifier | Writes per-sig `out_valid: &mut [bool]`, returns valid count |

## Quick Start

A signing host keeps **two separate private files**:
1. **Your 36-byte Core Secret** (from `sk.core_secret()`, packing `shape4(4) || entropy(32)`) — keep secret and back up with your key material.
2. **A per-host randomness state file** (`blincs.salt`, 32 bytes, `0600` on Unix) — provision once during host setup via `Randomness::create(path)`, then rotate on every process startup via `Randomness::initialize(path)`.

```rust
use core::num::NonZeroUsize;
use blincs::{
    CORE_SECRET_LEN, Randomness, Shape, Signature, SigningKey, SigningWorkspace,
    VERIFYING_KEY_LEN, VerifyingKey, initialize,
};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    initialize();

    // Provision `/var/lib/myapp/blincs.salt` once during host setup with `Randomness::create`,
    // then open & rotate it on every process startup:
    let rng = Randomness::initialize("/var/lib/myapp/blincs.salt")?;
    let workers = std::thread::available_parallelism().unwrap_or(NonZeroUsize::MIN);

    // First-time Default [10, 22] key generation: persist `core_secret` privately, distribute `pinned_vk`.
    let sk = SigningKey::generate(&rng, Shape::DEFAULT, workers);
    let core_secret: [u8; CORE_SECRET_LEN] = *sk.core_secret();
    let pinned_vk: [u8; VERIFYING_KEY_LEN] = *sk.verifying_key().as_bytes();
    let cache = sk.cache_bytes();

    // On restart, reload instantaneously from `(core_secret, vk, cache)` (or rebuild via `from_core_secret`):
    let expected = VerifyingKey::from_bytes(pinned_vk);
    let sk = SigningKey::from_core_secret_and_cache(&core_secret, expected, &cache)?;

    // Sign an in-memory message with caller-owned scratch workspace and explicit context framing:
    let mut ws = SigningWorkspace::new();
    let ctx = b"myapp-v1";
    let message = b"hello, world";
    let sig: Signature = sk.sign(&rng, &mut ws, ctx, message);

    // Verify against the pinned VerifyingKey:
    expected.verify(ctx, message, sig.as_bytes())?;
    Ok(())
}
```

## Runtime Profile & Platforms

- **Memory:** Host `SigningKey` keeps a unified top-layer Merkle cache (`256 KiB` frontier / `512 KiB` RAM for Default `[10, 22]`; `2 KiB` frontier / `4 KiB` RAM for Embedded `[9, 13]`) plus caller-owned `SigningWorkspace` (`544 KiB`). `crates/blincs-verify` is stack-only (`0 B` heap, `0 B` lookup tables). `#![no_std]` `CompactSigningKey` uses `0 B` heap, `2 KiB` Flash frontier, and `4 KiB` RAM.
- **Platforms:** Host (`std`): Linux (`x86_64`, `aarch64`, `riscv64`), macOS (`aarch64`), Windows (`x86_64`). `#![no_std]`: bare-metal `x86_64`, `aarch64`, `riscv64`, and Arm Cortex-M33/M55 (`thumbv8m.main-none-eabi{,hf}`).

## Documentation

- [`SPEC.md`](SPEC.md) — checked-in normative BLINCS Option 3 + Design X protocol specification
- [Live Benchmarks (`bench-sigs`)](https://servil-software-factory.github.io/bench-sigs/) — multi-host timings and Cortex-M footprint
- [`SECURITY.md`](SECURITY.md) — Rust operator obligations and timing contracts
- [`QUALITY.md`](QUALITY.md) — verification layers and planted-fault controls
- [`verify/README.md`](verify/README.md) — end-to-end Charon + Aeneas + Lean 4.36.0 formal verification (`./verify/verify_flagship.sh`)
