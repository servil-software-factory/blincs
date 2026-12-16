# What the BLINCS Lean proofs cover

These proofs start at **Rust source**, not a separate pseudocode signer. They
cover the host `Signet` and the in-memory verification paths in `blincs`
and `blincs-verify` in **both Cargo dev and release**. Given a successful
seed draw and hedge and the stated lower-service contracts, key generation
and signing return the specified bytes, not just some signature that passes.
The two verifier clients agree with the specification on **every** byte
candidate. For a [restored compact signer](#restoring-a-compact-signer),
we prove that **if it returns a signature, it verifies**, not that signing
will succeed. The target for extraction is **`aarch64-apple-darwin`**, independent
of the machine running the checker. A successful run is not a certificate
for a compiled binary or every build configuration.

```sh
python3 tools/verify/run.py --controls    # fresh proofs, kernel replays, then 84 planted Rust faults
python3 tools/verify/test_verify.py       # fast completeness, pin and failure-path tests
```

Run from a checkout with Python 3.11+, rustup, Git, curl, GNU `timeout` (or
`gtimeout`), tar and zstd. The runner supports Linux x86-64 / AArch64 and
macOS arm64 hosts. It downloads pinned tools, verifies the archive SHA-256s,
checks the rustc commit and caches the installation under
`~/.cache/blincs-lean-verify`. `--bootstrap-only` provisions just the tools.
Use `--jobs 3` to limit concurrent extractions, Lean builds and controls.
Independent modules build together. The clean build and the fault controls
use the same import graph, and a failed prerequisite stops the gate.
Use `--out-dir PATH` to retain the results in a **new** directory outside
the repository. Otherwise its temporary output is removed. Add `--compact` to `--out-dir PATH --controls`
to keep the export and all rejection logs without the successful mutation
workspaces. Omit `--controls` for just the positive proof.

## Which key is trusted?

Use a `SignetId` from an authenticated channel. When a packet also carries
its own key, check it against that separate anchor. [clients.rs](clients.rs)
contains the ordinary and pinned examples for both crates. They are **private
verification clients**, not a change to the shipped APIs. Plain `verify` does
not check a pin for you.

- [ProfilePinParts](proof/ProfilePinParts.lean) proves the actual `PartialEq`
  implementations test all 48 bytes: the first 32 bytes (`P`) **and** the
  last 16 (`root`). The value proof uses the extracted BLAKE3 comparison,
  including the AArch64 integer reduction. No collision assumption.
- [ProfilePinGate](proof/ProfilePinGate.lean) checks both release clients
  with arbitrary verifier replies. A returned `true` requires the exact
  anchor, a 6,656-byte signature and a `true` from the ordinary client.
  Conversely, an exact key match preserves that client's result. A key of
  the wrong size is refused before initialization. At the right size a
  startup failure may precede refusal even for a different key.
- [ProfilePinned](proof/ProfilePinned.lean) connects the two profiles and
  both release anchor constructors to the existing verifier proofs. Under
  `Hardware.Lower`, the verdict is exactly key equality **and** the specified
  `Blincs.verify` for the **anchor**. `exchange` generates a handle, signs
  once and varies only the anchor: both clients return true precisely for
  the generated `SignetId`. Supplying the anchor itself from an untrusted
  packet defeats this policy. Nothing here authenticates a key store,
  handles rotation, or proves constant-time execution.

The temporary client must resolve the same registry packages as `Cargo.lock`.
In each profile the extractor matches `Hash::eq` and both `verify` calls
at the client boundary to their separately translated bodies by Rust name,
file and declaration line. Startup remains a service.

The runner also builds these clients natively in release mode. The [host
check](pin_checks.rs) tests the three published vectors, 384 single-bit
anchor changes per vector with the valid presentation unchanged, bad lengths
and changed messages and signatures. The input is the pinned public vector
file (`test_vectors/blincs_v2_kat.json`, SHA-256
`f2a8d7e4235166fdfaa677e485e45e3ab5ed11b23de1ea829a4465437a5d6cb3`,
BLAKE3 `8a2b93ad1a2194066dc03da1949619ab2fea13c69cee84fdd7f932e3596b2aae`).
These tests run on the **host**, not necessarily the proof target, with
published test material only. No entropy is needed for the tests.

## Restoring a compact signer

**Authenticate the stored seed and identifier together.** `try_from_seed_and_id`
checks the 32-byte public seed, **not** the 16-byte root. It does not rebuild
the top tree. A successful load alone cannot tell you whether a given root
belongs to a seed.

- [RestoreKey](proof/RestoreKey.lean) proves the exact success condition.
  Startup and key expansion must return, and `seed[32..64]` must equal
  `id[0..32]`. With the services working, a prefix mismatch gives
  `SeedIdMismatch` or a panic from the infallible constructor. The derived
  key uses `seed[0..32]` as key, the public half as input and `t_sk_prf`.
- [RestoreId](proof/RestoreId.lean) checks the two profiles, `seed()` and
  `id()` byte for byte. `any_root` fixes **all 64 seed bytes** and varies
  the root arbitrarily. [RestoreHost](proof/RestoreHost.lean) instead starts
  with a pair produced by the host signer: `transfer` restores its four
  key fields under the host proof's lower contracts, without copying its
  512 KiB cache.

### What does a compact signature return tell me?

`Restore` extracts `CompactSignet::imprint_into` **without default features**.
[FlashEnd](proof/FlashEnd.lean) checks the following even for arbitrary
signing and verification replies. A normal return requires the supplied
hedge and message to have yielded a salt and challenge. The signer must
have passed all three cache guards and submitted **the very 6,656 bytes
returned** under the stored public seed, root and that challenge to the
self-check, which must have replied true. The digest isn't recomputed.

1. **C1.** Slot 1 matched the stored root. A mismatch at that read stops
   `sign_once` without needing any correct worker. See [RestoreGate](proof/RestoreGate.lean).
2. **C2.** For the challenge's top-layer leaf `u`, the height-7 worker
   got base `128 * (u / 128)` and local index `u % 128`. Its root matched
   slot `128 + u / 128` (integer division). Its seven lower siblings occupy
   bytes `6432..6544`. See [FlashIndex](proof/FlashIndex.lean) and
   [FlashChecks](proof/FlashChecks.lean).
3. **C3.** The seven upper siblings from Flash are both the bytes at
   `6544..6656` and the ones used to reach the stored root starting at
   the C2 value. [FlashStep](proof/FlashStep.lean) checks the child order,
   slot, parent address and destination at each step. [FlashPath](proof/FlashPath.lean)
   proves both the necessary replies and sufficiency for that loop.

[FlashSlots](proof/FlashSlots.lean) identifies **nine distinct positions**
from 1 through 255. For a fixed challenge, changing any other cache replies
leaves `sign_once` unchanged, even on a failed attempt. This does **not**
validate the unused entries. [FlashStable](proof/FlashStable.lean) compares
two successful `imprint_into` calls, fixing signer, hedge, message, initial
output and all services except the cache reader. Different output bytes
would give two distinct ordered 32-byte pairs with the same first **16**
output bytes at the same parent address and public seed. `linked` specializes
this implication to `Blincs.Spec.xof` under `Hardware.Lower` at the release
hash interface. No collision probability is claimed. This comparison is
counterfactual; do not reuse production hedges.

**Limits of the cache result.** The [reader](proof/RestoreGate.lean) is a
pure function in the model. In the results above, the [workers](proof/Restore/FunsExternal.lean)
for derivation, compact FORS, the subtrees and `verify_core` are parameters.
A positive reply alone does not imply a valid signature on the message.
The next result connects those checks to actual receiver behavior. The selectors,
address and digest comparison are linked to separate extractions by Rust
name, file and declaration line. This is not a proof of compact key
generation, streaming, glitch hardening, a Cortex-M build, physical memory,
interior mutation or the output buffer after a panic. The operational
contract still requires a fresh hedge per signature and abort on panic.

The [private cross-check](compact_checks.rs) runs with `blincs` default
features disabled. On the same public vectors it tests all 256 public-seed
bit changes and 128 root bit changes, then uses only the **unaltered** key
for the three signatures. It checks the nine reads against each vector's
`ht_idx`, all signature bytes with two cache views (change every unused
entry), and acceptance by both verifiers. For each public vector, both
receivers reject all 256 single-bit changes of the salt and a message with
an extra zero byte. These are finite tests, not a claim that a particular
size of edit can never preserve a verification result.

## Can an independent receiver verify a compact signature?

Yes, for the in-memory no-default-features path under the stated lower
contracts. [RelayPair](proof/RelayPair.lean) composes the extracted
`SignetId::from_bytes`, `CompactSignet::try_from_seed_and_id` and
`CompactSignet::imprint_into`. `rejected` separates the typed prefix
mismatch from a panic. `sent` starts with a **normal success** of this
composition, with a supplied 64-byte seed, 48-byte identifier, hedge,
message, Flash reader and initial output. It concludes:

- The salt at `0..32` equals the first 32 bytes of the specification's
  signature for this seed, hedge and message.
- The **entire 6,656 bytes** verify under this identifier for this message.
  Each receiver can use a different implementation of the lower services
  satisfying `Hardware.Lower` (keyed hashes, compression and native worker
  contracts). It needs only the public identifier, message and signature.
  [RelayEnd](proof/RelayEnd.lean) covers the no-default `verify_bytes` path
  from public bytes, the ordinary host and standalone verification clients,
  and both pinned clients. These last two accept **exactly** when the whole
  independent anchor equals the identifier.
- [RelayClients](proof/RelayClients.lean) proves `Portable` is equivalent
  to the specified verdict, using a concrete [receiver model](proof/LowerModel.lean)
  for the converse. In the other direction, `hostPacket` starts with **any**
  seed, hedge and message under the lower contracts. It obtains a host
  signature, proves it portable and shows that a second conforming device
  can restore the same key fields without the host cache.

Why isn't the self-check alone enough? It uses an already computed challenge.
A receiver must **recover the salt from the transmitted bytes** and obtain
that challenge again. [SaltTrace](proof/SaltTrace.lean) follows the initial
write and subsequent slice writebacks. [MeshPass](proof/MeshPass.lean)
proves that the five loops in `fors_sign_compact` preserve the prefix on
success, including the [mutable 11-slot stack](proof/MeshStack.lean).
[RelayRun](proof/RelayRun.lean) installs those actual bodies, the digest
calculation and the actual verifier. With the same deterministic replies,
re-verification already follows. [RelayHeader](proof/RelayHeader.lean)
and `exchange` use the lower laws to establish the specified salt and
verification independently of the signer. `devValid` covers normal
checked-arithmetic signing and a release receiver under `Matches`.

**Still outside:** the three streamed subtree computations, six lower
compact FORS operations and the Flash reader can return arbitrary replies
of their modeled types. This is not a proof of signing availability, exact
canonical generation of the remaining 6,624 bytes, key authenticity,
resistance to physical faults, timing, or an extension of the security
experiment. A device without `std` in the proof still targets Arm64 Darwin,
not the Cortex-M low-stack implementation.

### How the compact slices are linked

- `Relay` captures `content::derive_r_x_from_slice` and public
  `SignetId::verify_bytes` without default features. This build has **only**
  `OnCore` and uses `convenience::hash_with(Mode::Keyed(...))` on the
  message. It does not take the host `TreeHasher::hash` route. See
  [RelayCheck](proof/RelayCheck.lean) and [RelayShared](proof/RelayShared.lean).
  Seven identical structures share the host value types only after checking
  exact declarations and reversing the edits. Dispatch stays separate.
  Check callee identity at each linked cut and repeat `Blincs`, `Rapid` and
  `Bin` with features off in each profile. Share them only if the source
  fingerprints and all generated Lean files match the ordinary captures.
- `Mesh` captures `few_time::fors_sign_compact`. To join the two breaks
  in the last loop, [mesh_lower.py](mesh_lower.py) moves one `StorageDead`
  for the iterator borrow from immediately after the loop to immediately
  before **each** break. It checks the `next` argument, local uses and
  exits, then reconstructs the original structured file from the saved
  adaptation, including labels. [Exits](proof/Exits/Model.lean) checks
  the order of the original instructions and the two continuations in
  [both plans](proof/Exits/Plans.lean), generated from those two files in
  each profile. A work atom retains its operands and unwind data. This
  checks control flow, not a semantics of Charon or its borrow checker.
  Only the four mutable-iterator references reuse the existing `Cache`
  adapter. Templates and wrapping operations are pinned separately.

## Guarantees that do not assume a correct signature or digest

The following checks need no assumption that signing or verification is
correct. In particular [ProfileChecks.lean](proof/ProfileChecks.lean) states
framing and the self-check directly on the release clients and signer with
no premise about the hash or signing workers.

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

## Streamed messages

`Signet::imprint_with` takes a producer, not a file handle. The producer may
return different bytes on its two calls. We represent each observation by a
finite list of actual `Sink::update` arguments (empty writes included) and a
producer result. We do **not** assume equal contents or chunk boundaries.

- [StreamSink](proof/StreamSink.lean) and [StreamHistory](proof/StreamHistory.lean)
  check the extracted count conversion, checked addition, single-hasher path
  and paired 16 KiB update loop. The limit is **2^64−1 bytes**. An update that
  would exceed it is rejected as a whole: neither hasher takes any part of
  it, the previous count is unchanged and subsequent updates are ignored.
- [StreamPass](proof/StreamPass.lean) follows the returned mutable loans
  through finalization. The first digest is of the first bytes. On pass two
  both hashers receive exactly the second bytes. Overflow wins even if the
  producer also returns an error. Without overflow, a producer error returns
  the original error value. [StreamErrors](proof/StreamErrors.lean) checks
  both failure paths and `StreamChanged` on a length or salt mismatch.
- [StreamAccept](proof/StreamAccept.lean) gives an **iff** for returning a
  particular signature, with arbitrary draw, digest and signer replies.
  Both producers must succeed, both lengths must fit and be equal, and
  the full salt digest under the original derived key must match. The
  signer gets that salt and the challenge from the second message digest.
- [StreamEnd](proof/StreamEnd.lean) connects these calls to the release
  workers below. `exchange` starts at seed construction and signs and verifies
  one message split three potentially different ways. `secondBytes` shows
  that **even if different messages pass**, the signature is the specified
  6,656 bytes for the second message and the signature self-check accepted
  those bytes. `changedBytes` exhibits an equal-length collision in C2SP
  keyed BLAKE3 under the salt key. This does not prove collisions impossible,
  file stability, or which external file supplied the bytes.
- `everyReply` covers `SignetId::verify_with` for any typed key and imprint,
  including a bad imprint. It gives the specification's verdict on a complete
  feed and distinguishes `StreamTooLong`, `Producer(e)` and `InvalidImprint`.
  This is the host's **message** stream, not `blincs-verify`'s separate
  `verify_streaming` which consumes a **signature**. Where a mathematical
  slice represents an arbitrary legal byte count we assume 64-bit sizes.

**Boundary.** [StreamFeed](proof/StreamFeed.lean) specifies the producer
observations, including the final loan projections. `arbitrary` gives a
joint witness for any two traces in the reply model. It is not a proof of
callback implementations, interior mutability, the `Write` trait, I/O or
borrow safety. [The value model](proof/Streams/FunsExternal.lean) represents
keyed incremental hashers by their key and absorbed bytes, not a claim that
runtime hashers buffer the input. It assumes a valid update appends once.
`Keyed` separately specifies the incremental finalization service; it is
**not** a proof of `blake3-servil-core`'s incremental implementation.
[StreamBridge](proof/StreamBridge.lean) installs the existing release key,
signing and verification workers; `profiles` proves the dev and release
stream callers agree under the same replies, including failures. These
results concern the default host feature set. They do not change the slice
security experiment or extend it to adaptive streams.

The pinned prelude's generic `Fn` and `FnMut` types omit the updated mutable
argument and nested loan writeback. The generated calls require both fields.
[The binder](extract_lib.py) specializes only the producer descriptors and
shared-reference adapters, preserving the calls. It annotates the inferred
pair of returned hashers so Lean can split the pattern, checks a byte-for-byte
inverse and pins both external templates. The release `verify_with` addition
at the end of the salt slice is the only differing operation.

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

[ProfileOffline.lean](proof/ProfileOffline.lean) checks the release workers
themselves. It compares two release executions directly, without assuming a
successful dev call. `signing` includes the returned scratch state, ordinary
and hardened results and arbitrary hedge replies. `verification` covers
both byte clients. `candidate` and `roundtrip` instantiate **all five**
general routes with failure, the rest with their mathematical values.
The key, signature and verdict results still hold, with the actual updated
workspaces passed from key generation into signing.

This neither adds a short-only protocol nor removes the general hash from
the product. In particular the OS randomness path is **not** replaced by a
single compression: the key-generation ratchet uses 72 bytes. Startup,
allocation, the supplied seed/hedge and the lower services still matter. No
claim that the compact signer, `no_std` host or streaming paths have this locality property.

## Connecting successful operations to the specification

[ProfileEnd.lean](proof/ProfileEnd.lean), `Source.Profile.End.exchange`, is
the release statement. It starts with the modeled allocator, any 64-byte seed,
32-byte hedge and message. Under `Hardware.Lower` it checks the generated
handle, saved seed, identifier, **all 6,656 signature bytes**, live workspaces
and successful verification. `generate_error` checks propagation of an error
from the key draw. [ProfileIntake.lean](proof/ProfileIntake.lean) proves both
clients return `Blincs.verify` on **arbitrary** slices, including rejections.

The two-pass feature gate with deterministic replies agrees with ordinary
signing, including failures ([SafeRelease.lean](proof/SafeRelease.lean),
[ProfileSigning.lean](proof/ProfileSigning.lean)). Only the gate itself is
extracted with `glitch-hardening`. It is connected to the **default-feature**
workers for the corresponding profile, not a second independent implementation.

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
3. [ProfileTrial.lean](proof/ProfileTrial.lean) proves that key publication,
   every adaptive signing reply, the entire log and the final response match
   the byte experiment. One pair of reusable workspaces is threaded across
   calls, including changes of user. [Running.lean](proof/Running.lean) (dev)
   and [ProfileGame.lean](proof/ProfileGame.lean) (release) relate the
   fresh-message forgery event for either verifier to `Blincs.Game.euf_bound`
   and `Review.Transfer.implementation_bound`, down to
   `SlincsV2Prob.Capped.slincs128_packed_capped_mu_suf_cma`. The exposed claim
   is **MU-EUF-CMA**, not strong unforgeability of the Rust API. The deployment
   experiment assumes 64-bit sizes, at most 10¹⁵ keys and 10⁹ signatures per
   key. It gives a symbolic inequality, not numerical bounds on the primitive
   security terms. Enforce the signing budget across all replicas.

The model assumes the extraction and external adapters, successful allocation
and scoped borrows, and the specified randomness replies and platform
observations. The deployment experiment does not include the compact
signer. No proof here of OS entropy, constant time, external I/O, the
Rust/LLVM toolchain or the native instructions.
See [SECURITY.md](../../SECURITY.md) for operational requirements.

## How the release proof works

A proof for Rust with overflow checks enabled is not by itself a proof of
`cargo build --release`. [Preserve.lean](proof/Preserve.lean) uses the relation
`Keeps d r`: **if** the checked execution returns `ok v`, the wrapping one
returns the same `ok v`. This covers returned Rust errors and negative verdicts.
It says nothing about a checked overflow, panic or divergence. For the covered
host operations the dev total-correctness proofs supply the normal return.
For compact signing the release guard theorems concern successful calls
directly. [RestoreWrap](proof/RestoreWrap.lean) gives the transfer from dev,
including both release shifts that compute the block index, without assuming
all compact signing calls succeed. The loop rule uses the Aeneas least fixed
point, not a test bound or a fuel parameter.

- Seven pairs have byte-identical raw function files. Five share the same
  bindings too. `Issue` and `Intake` need release callees, so we compile
  them separately. `QuickVerify` has its own two bodies for a checked vs
  wrapping addition.
- [release_profile.py](release_profile.py) pins **21** other changed raw
  release files by SHA-256 and BLAKE3. They contain 570 `Std` wrapping sites
  (one also present after a checked multiply on dev). These counts exclude
  explicit `core.num` intrinsics common to the profiles. There is no textual
  substitution of checked operators for wrapping ones. The Lean prelude
  requires `U32` shift counts, even for mixed-width Rust shifts. We insert
  only the explicit count conversion at 227 shifts, check a byte-for-byte
  inverse, and prove in `Keeps.{unsigned_count,signed_count}` that it preserves
  the effective count modulo every Rust unsigned word width.
- All 23 fresh `Rel` modules come from real release translations. The only
  other changes after the ordinary binder are scoping, qualification and
  importing the [release adapters](proof/Rebind). Inspect the files under
  `check/release/` and `check/generated/Rel/`. The host and standalone
  WOTS-MT loops remain distinct. [ProfileLoans.lean](proof/ProfileLoans.lean)
  and [ProfileCarry.lean](proof/ProfileCarry.lean) prove that removing just
  the returned scratch fields recovers the public release calls; the
  simulation includes those fields **before** removal.

## What CI checks

- [extract_lib.py](extract_lib.py) runs pinned Charon 0.1.341 and Aeneas
  `nightly-2026.12.12-b89ab1e` on 29 dev slices plus 29 release repeats,
  and six additional feature comparisons.
  It checks the target, runtime checks, Cargo archives and source files.
  Both profiles must have identical local inputs, types and external
  templates. The development modules must match the checked-in ones after
  explicit binder, name-disambiguation and whitespace edits. The extractor
  checks `--consts=values` against `--consts=bytes` for `BINOM`, `C15_9`,
  `BYTE_POS` across both profiles and checks the AArch64 `ct::eq_32` template
  against [DigestBlock.lean](proof/DigestBlock.lean). The known generator
  notices concern unused `Step` methods and the `Iterator::zip` specialization
  modeled in [Office/FunsExternal.lean](proof/Office/FunsExternal.lean).
- [check.py](check.py) rebuilds 407 modules with Lean 4.36.0, treating Lean
  warnings as errors. It audits 192 theorem roots in one export for standard
  axioms only (`propext`, `Classical.choice`, `Quot.sound`), checks 36 required paths
  from the dev deployment, 69 release paths from `Source.Profile.Game.deployment`
  and 420 additional safety paths. The simulation proofs must refer to dev code;
  the release executions must not call those functions. A separate traversal
  from twenty definitions checks 217 execution paths without following theorems
  and rejects references to the 828 dev definitions of the separately bound
  slices. The five compact sender, service and receiver checks also exclude
  dependencies on the specification and witness model. Unknown expression
  forms stop the traversal. Both `leanchecker` and `leanchecker-paranoid`
  replay the same export.
  Retained evidence is in `check/summary.json` and `check/kernel/proof.ndjson`.
- [controls.py](controls.py) changes only disposable copies. The first 17
  controls exercise the original specifications and gates (10 dev, 6 release,
  one in both). In the last of those, the two standalone message counters
  still agree, but both are wrong. The 67 release-only controls hold dev
  fixed and cover every `Rel` module. Seven change the compact salt, FORS
  write offsets, message, derivation, verifier domain or decision.
  Thirteen exercise compact key fields,
  prefix and root handling, cache positions, parent address, child order,
  sibling bytes, C1–C3 and the self-check challenge. Ten exercise key pinning (eight change
  the library comparisons and two change the private callers' refusal of
  mismatched keys). Fourteen change the stream calls,
  including sticky overflow, which bytes reach each hasher, the two lengths,
  digest and key order, comparison, error tags, signing arguments and verifier
  verdict. Other examples include overlapping
  selector bytes, the wrong mask window, misrouted chain counters, an
  undersized scratch vector, a repeated seed byte, swapped salt and challenge,
  skipped capture, accepting a key prefix, and a third chunk on a two-chunk
  path. These faults must preserve the types and templates, change the
  translated functions and show the disputed terms in a single proof error.
  All controls must build the prerequisites and fail in the intended proof.
  Pin or extraction failures, timeouts, crashes, lints alone and mixed
  unrelated errors do not count. See `controls/controls_summary.json` and
  `controls/<fault>.log`.
