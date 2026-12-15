# What the BLINCS Lean proofs cover

These proofs start at **Rust source**, not a separate pseudocode signer. They
cover the host `Signet` and the in-memory verification paths in both `blincs`
and `blincs-verify`. The target for extraction is **`aarch64-apple-darwin`**,
independent of the machine running the checker. A successful run is not a
certificate for a compiled binary or every build configuration.

```sh
python3 tools/verify/run.py --controls    # fresh proofs, kernel replay, then 17 planted Rust faults
python3 tools/verify/test_verify.py       # fast completeness, pin and failure-path tests
```

Run from a checkout with Python 3.11+, rustup, Git, curl, GNU `timeout` (or
`gtimeout`), tar and zstd. The runner supports Linux x86-64 / AArch64 and
macOS arm64 hosts. It downloads pinned tools, verifies the archive SHA-256s,
checks the rustc commit and caches the installation under
`~/.cache/blincs-lean-verify`. `--bootstrap-only` provisions just the tools.
Use `--jobs 3` to limit concurrent extractions/controls and `--out-dir PATH`
to retain the results in a **new** directory outside the repository. Otherwise
its temporary output is removed. Omit `--controls` for just the positive proof.

## Guarantees that do not assume a correct signature or digest

The first three slices and the three message gates below are separately
extracted in **dev and release**. Local source digests and raw Lean modules
(including external templates) must match between profiles, except for one
addition in `QuickVerify`. We compile and prove **both** bodies there.

- **`Intake` — framing.** The two downstream slice clients use the crates'
  actual `TryFrom` conversions. Neither can return `true` unless the key is
  exactly 48 bytes and the signature exactly 6,656 bytes. This holds even for
  arbitrary verifier replies. Bad keys return `false`; for a well-sized key,
  initialization can fail before a bad signature length produces `false`.
  This is not an EOF check for streams. A caller of `verify_streaming` must
  enforce the framing of any trailing bytes itself.
- **`Barrier` — release of bytes by `Signet::imprint`.** A failed hedge draw
  propagates. A successful return is equivalent to a successful draw and
  derivation for this key and message, a `sign_once` reply of exactly those
  bytes, and a `true` response from `verify_core` on those bytes, the derived
  digest and this key's public seed and root. This proves the check is
  enforced, not that an arbitrary checker tells the truth. The digest is
  reused, not independently recomputed. See [Guards.lean](proof/Guards.lean).
- **`Harden` — `--features glitch-hardening`.** The comparison loop terminates
  and returns zero iff *all* 6,656 bytes agree, for any two arrays. The
  continuation after the two calls panics on any mismatch; matching bytes
  still face the same self-check. `split_sign` checks that this continuation
  is the one in the extracted signer. `black_box` has identity value semantics.
  This is not a timing or physical fault-resistance result. See
  [HardenProof.lean](proof/HardenProof.lean).

## What changes if long-message hashing is unavailable?

Consider a caller with a supplied seed and hedge using the host `std` slice
API. For a **0–64 byte message**, the values returned by `from_seed`, ordinary
and hardened `imprint`, and the two in-memory verifier clients do not depend
on how the long-message workers reply. This includes arbitrary candidate
bytes, bad framing and a failed hedge draw. The result is about replies in
the functional model, not timing, stateful side effects or code size.

- **`Blockgate`** proves the 0.20 `TreeHasher::hash` split, including the full
  64-byte block, and the pinned `compress_at` path to the packed worker.
  [BlockRoute.lean](proof/BlockRoute.lean) assumes platform detection returns
  a platform. The keyed constructor uses the separately proved **dev** model.
- **`ShortHost`** proves that the salt pass and message-digest pass each use
  the original slice and their respective derived keys. Initialization is
  still required. [SliceCalls.lean](proof/SliceCalls.lean) needs no successful
  worker reply.
- **`QuickVerify`** proves the standalone `SignetId::verify` dispatch. It
  hashes this slice with counter zero, without the cold `hash_with` branch.
  [QuickRoute.lean](proof/QuickRoute.lean) proves that checked and wrapping
  salt-end calculations both yield 32 and the two bodies agree at **all**
  lengths, including failures, with the same callee replies.

[ShortMode.lean](proof/ShortMode.lean) replaces the cold, chunk, two-child,
parent and serial services together. As a boundary check, the modeled host
raw digest fails for **every** longer message when all five fail.
[GateLink.lean](proof/GateLink.lean) installs the dev workers behind the new
gates. [ShortComplete.lean](proof/ShortComplete.lean) proves, with the
remaining services interpreted mathematically and the long ones failing:

- `same_block`: both ways of hashing a raw short slice equal one BLAKE3
  compression with the actual byte length, counter zero and flags 27.
- `candidate`: the composed standalone gate returns exactly the specified
  success or invalid-imprint error for every typed candidate.
- `roundtrip`: the two signing gates return the same **specified bytes**, and
  both clients and the composed standalone gate accept them.

This neither adds a short-only protocol nor removes the general hash from
the product. In particular the OS randomness path is **not** replaced by a
single compression: the key-generation ratchet uses 72 bytes. Startup,
allocation, the supplied seed/hedge and the lower services still matter. No
claim about the compact signer, `no_std` host or streaming paths.

## Connecting successful operations to the specification

The **full chain is dev-profile**. [SafeRelease.lean](proof/SafeRelease.lean)
also installs the full dev workers in the two-pass gate: for deterministic
replies its result equals the ordinary signer's, including failures. Given
successful seed/hedge replies and the lower service contract, both gates yield
the specified signature and both clients accept it. This does not extend
release extraction to the workers.

1. [Completion.lean](proof/Completion.lean) proves `Source.Hardware.end_to_end`
   in a concrete mathematical interpretation of the remaining services.
   It connects `generate`, `from_seed`, `seed`, `id`, `imprint`, `verify_bytes`
   and both clients to executable `Blincs.keygen`, `sign` and `verify`.
   `agreement` proves the two verification decisions on **arbitrary** slices,
   including rejections, under `Source.Hardware.Lower`.
2. The proof covers the WOTS-MT and FORS logic, the hypertree, top cache,
   scratch reuse and the `blake3-servil-core` 0.20.0 wrapper paths. In
   particular [Venue.lean](proof/Venue.lean) checks keyed dispatch at the
   64/1,024/2,048-byte boundaries. [WordWrite.lean](proof/WordWrite.lean) and
   [LowerModel.lean](proof/LowerModel.lean) check the ordered pair of unrooted
   chaining values, parent arguments and eight-word little-endian writeback.
   The native NEON workers, packed kernels and other lower services remain
   contracts; the witness that satisfies them is **not** their implementation.
   [Initialize.lean](proof/Initialize.lean) checks the PID-tagged startup
   monitor, including one retry for a different owner, not concurrent progress.
3. [Running.lean](proof/Running.lean) and `Source.Hardware.{same_event,mu_euf,
   deployment}` relate the fresh-message forgery event to `Blincs.Game.euf_bound`
   and `Review.Transfer.implementation_bound`, down to
   `SlincsV2Prob.Capped.slincs128_packed_capped_mu_suf_cma`. The exposed claim
   is **MU-EUF-CMA**, not strong unforgeability of the Rust API. The deployment
   experiment assumes 64-bit sizes, at most 10¹⁵ keys and 10⁹ signatures per
   key. It gives a symbolic inequality, not numerical bounds on the primitive
   security terms. Enforce the signing budget across all replicas.

The model assumes the extraction and external adapters, successful allocation
and scoped borrows, and the specified randomness replies and platform
observations. No proof here of OS entropy, constant time, `CompactSignet`,
streaming correctness, the Rust/LLVM toolchain or the native instructions.
See [SECURITY.md](../../SECURITY.md) for operational requirements.

## What CI checks

- [extract_lib.py](extract_lib.py) runs pinned Charon 0.1.341 and Aeneas
  `nightly-2026.12.12-b89ab1e` on 25 dev slices plus the 6 release repeats.
  It checks the target, runtime checks, Cargo archives and source files, and
  compares generated files after explicit binder, name-disambiguation and
  whitespace edits. It also compares `--consts=values` with `--consts=bytes`
  for `BINOM`, `C15_9`, `BYTE_POS`, and checks the AArch64 `ct::eq_32`
  template against [DigestBlock.lean](proof/DigestBlock.lean).
- [check.py](check.py) rebuilds 286 modules with Lean 4.36.0 and warnings as
  errors. It audits the export of 42 theorem roots for standard axioms only
  (`propext`, `Classical.choice`, `Quot.sound`), checks 36 required paths from
  `deployment` and 78 additional safety paths, and replays the certificate
  with `leanchecker` and `leanchecker-paranoid`. Retained evidence is in
  `check/summary.json` and `check/kernel/proof.ndjson`.
- [controls.py](controls.py) changes a domain, selector mask, selector byte,
  two Merkle writes, verifier decision, cache sibling, final message tweak,
  length check, release assertion, comparison accumulator, parent order and
  owner tag in disposable copies. The new controls hash the salt instead
  of the message, misroute exactly 64 bytes, drop core pinning, and set the
  message counter to one. The last applies to **both** profiles so they still
  agree but fail the dispatch theorem; other dual-profile faults use release.
  Each must change the extracted function, build the prerequisites, then
  fail with a proof diagnostic in the intended module. Timeouts, extraction
  failures, crashes, lints alone and mixed unrelated errors do not count.
  See `controls/controls_summary.json`.
