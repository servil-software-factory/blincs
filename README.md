# BLINCS (`blincs` & `blincs-verify`)

This repository implements **BLINCS** in Rust. **SLINCS** is a framework for stateless post-quantum signatures, and **BLINCS** instantiates it with keyed BLAKE3 (48-byte verifying keys, 6,656-byte signatures, and 10^9 signatures per key). For the design rationale, normative specification, formal proofs, and benchmarks, see the [BLINCS portal](https://servil-software-factory.github.io/blincs-paper/).

## Rust API Terminology

| Rust type | Protocol object | Size |
|---|---|---|
| `Signet` | Signing key (derived from `sk_seed \|\| P`) | 64-byte seed |
| `SignetId` | Verifying key (`VK = P \|\| root`) | 48 bytes |
| `Imprint` | Signature | 6,656 bytes |

## Quick Start

A signing host keeps **two separate private files**:
1. **Your signing key seed** (64 bytes, from `publisher.seed()`) — keep secret and back up with your other key material.
2. **A per-host randomness state file** (`blincs.salt`, 32 bytes, `0600` on Unix) — provision once with `Randomness::create`, then rotate on every process startup with `Randomness::initialize`.

```rust
use std::io::ErrorKind;
use blincs::{IMPRINT_LEN, Imprint, Randomness, SEED_LEN, SIGNET_ID_LEN, Signet, SignetId};

fn open_randomness(path: &str) -> std::io::Result<Randomness> {
    match Randomness::create(path) {
        Ok(()) => {}
        Err(e) if e.kind() == ErrorKind::AlreadyExists => {}
        Err(e) => return Err(e),
    }
    Randomness::initialize(path)
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let rng = open_randomness("/var/lib/myapp/blincs.salt")?;

    // First-time key generation: persist `saved_seed` privately, distribute `pinned_id`.
    let publisher = Signet::generate(&rng)?;
    let saved_seed: [u8; SEED_LEN] = *publisher.seed();
    let pinned_id: [u8; SIGNET_ID_LEN] = *publisher.id().as_bytes();

    // On restart, reload the same signing key from its 64-byte seed:
    let publisher = Signet::from_seed(&saved_seed);

    // Sign an in-memory message (produces a 6,656-byte Imprint):
    let message = b"hello, world";
    let wire = publisher.imprint(&rng, message).as_bytes().to_vec();
    assert_eq!(wire.len(), IMPRINT_LEN);

    // Verify against an expected SignetId obtained from a pinned or authenticated channel:
    let expected = SignetId::from_bytes(&pinned_id);
    let imprint = Imprint::try_from(wire.as_slice())?;
    expected.verify(message, &imprint)?;
    Ok(())
}
```

If a packet carries its own verifying key, **do not trust that key just because its signature verifies**. Use the independently authenticated `expected` key as above. If the packet must name it too, parse the supplied key with `SignetId::try_from` and require `presented == expected`. The [checked examples for both crates](tools/verify/clients.rs) compare all 48 bytes, including the 16-byte root, before verifying. They cannot authenticate the source of `expected` for you.

If you restore a `CompactSignet`, **authenticate the stored seed and identifier together**. `try_from_seed_and_id` checks the public seed prefix, not whether the 16-byte root is genuine. The [compact signer proofs](tools/verify/README.md#restoring-a-compact-signer) check exactly which fields are restored, which nine cache positions can affect a signing attempt and which checks a normal `imprint_into` return must pass. They do not assume that passing the constructor authenticates the key.

## Runtime Profile & Platforms

- **Memory:** Host `Signet` keeps a `512 KiB` rebuildable layer-2 Merkle cache (`TopCache`, `h = 0..=14`) plus reusable thread-local scratch. `SignetId::verify` and `crates/blincs-verify` are stack-only (`0 B` heap, `0 B` lookup tables). `#![no_std]` `CompactSignet` uses `0 B` heap and a `4 KiB` external Flash cache.
- **Streaming & `#![no_std]`:** `Signet::imprint_with` checks the byte count and the keyed salt digest on its second pass. A mismatch gives `ImprintError::StreamChanged`. Feed the same bytes both times; the chunk boundaries may differ. `SignetId::verify_with` reads the message once. The separate `blincs-verify` crate can read a signature in one forward pass without storing the entire signature.
- **Platforms:** Host (`std`): Linux (`x86_64`, `aarch64`, `riscv64`), macOS (`aarch64`), Windows (`x86_64`). `#![no_std]`: bare-metal `x86_64`, `aarch64`, `riscv64`, and Arm Cortex-M33/M55 (`thumbv8m.main-none-eabi{,hf}`).
- **Signing budget & fault hardening:** Rotate each key within **10^9 (one billion) signatures** across all replicas, and see [`SECURITY.md`](SECURITY.md) for randomness, `glitch-hardening`, and crash-only rules.

## Check the source before building

Run `python3 tools/verify/run.py --controls` on your checkout. The [Lean 4 proofs](tools/verify/README.md) cover the host slice API and both in-memory verification clients in **Cargo dev and release**, targeting `aarch64-apple-darwin`. Given the supplied seed and hedge and the stated lower-service contracts, the signer returns the exact specified 6,656 bytes. Both clients give the specified decision on **any** candidate, including invalid signatures. This includes release arithmetic and reuse of the host signing workspace.

For a restored `CompactSignet` without default features, the [recipient proof](tools/verify/README.md#can-an-independent-receiver-verify-a-compact-signature) starts with a weaker promise: **if signing returns normally**, the entire signature verifies for this identifier and these message bytes. The receiving device can have its own conforming hash services and needs neither the signing seed nor the Flash cache. This does not promise that signing will succeed or that every output byte matches the host signer.

Even without assuming correct hashes, wrong wire lengths cannot pass, and `Signet::imprint` cannot return bytes unless its self-check accepted those bytes. With `glitch-hardening`, a mismatch anywhere in the two results prevents release. The proof checks the feature's gate with the default workers.

For [streamed messages](tools/verify/README.md#streamed-messages), the host `imprint_with` proof checks what happens even when a source changes. Under the incremental hash and worker contracts, **the bytes signed are those of the second pass**. Different bytes could pass the check only with equal lengths and a keyed BLAKE3 collision. This is not a guarantee that a file stayed unchanged. An overflow past `u64::MAX` sticks even if the producer ignores it. The host `verify_with` proof distinguishes an overlong message, a producer error and an invalid signature.

For in-memory messages of **0–64 bytes**, the proofs also check how both signing passes and the standalone verifier hash the original message. In the model, with a supplied seed and hedge and the other services working, even failure of all long-message hash workers leaves the signature and verification decisions unchanged. This does not remove the need for startup, secure randomness or general hashing elsewhere in the product.

The security result is a conditional bound on fresh-message forgeries in a capped multi-user experiment, not an estimate of real-world attack cost. The proofs do not certify the compiled binary, native kernels, OS entropy or physical fault resistance. For a streamed signature, **enforce the frame boundary yourself**: successful `verify_streaming` does not mean EOF.

## Documentation

- [BLINCS Portal & Papers](https://servil-software-factory.github.io/blincs-paper/) — design rationale, normative specification, formal proofs, and comparison
- [Live Benchmarks (`bench-sigs`)](https://servil-software-factory.github.io/bench-sigs/) — multi-host timings and Cortex-M footprint
- [`SECURITY.md`](SECURITY.md) — Rust operator obligations and timing contracts
- [`QUALITY.md`](QUALITY.md) — verification layers and planted-fault controls
- [`tools/verify/README.md`](tools/verify/README.md) — one-command Lean 4 end-to-end Rust → BLINCS → SLINCS-128 → `MU-EUF-CMA` proof suite (`python3 tools/verify/run.py --controls`)
