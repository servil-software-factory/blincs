# BLINCS · executable Lean reference

This is a scalar implementation of **BLINCS**, with a command-line tool and a proof about the functions that tool calls. It generates keys, signs messages and verifies signatures. It uses no Rust library, external hash backend or table of known answers. It is a separate implementation, not a proof about an existing Rust or C executable.

**What is proved:** for every legal input and every possible draw of the required length, the key and signature are exactly the bytes specified by the published BLINCS model instantiated with keyed BLAKE3. Verification agrees with that model on *all* input bytes, including incorrect signatures and malformed lengths. The signing theorem includes the full cache construction and pre-release self-check. There is no remaining hash, signer, verifier, cache or algorithm-termination hypothesis in these functional results.

**Where the proof ends:** this is source-level functional correctness. The compiler, runtime, OS and host I/O interpreter, file system, randomness quality, hardware and available resources are trusted. Neither side-channel resistance nor memory erasure is proved. Use this build for conformance and research with disposable keys. In particular, it is not a hardened secret-key implementation. A correct implementation of a specified primitive is distinct from a proof of the primitive's security.

## Check and build

Run from the root of the source bundle (the directory containing `lean/` and `blincs_v2_kat.json`). Use an installed Lean **4.36.0** release at `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, Python 3.10+ and a POSIX machine with the native linker prerequisites for `leanc`. The checker uses `lean --print-prefix` in the pinned project, or pass `--lean-bin /path/to/toolchain/bin`. It requires the release’s `leanexport`, `leanchecker`, `leanchecker-paranoid`, `lean4lean`, `nanoda_bin`, `con-leche` and `con-ron`. No Lake packages or Python dependencies are needed. The tested host is Apple Silicon macOS.

```sh
umask 077
python3 -I -B lean/Blincs/check.py ./checked
./checked/blincs --help
```

Use a **new** output directory under a trusted parent. The checker creates private scratch under `~/tmp`, not in your source tree. To include a fresh signing test in the other direction (a full top tree rebuilt by `blincs_ref.py`), run this instead. The optional PyPy interpreter makes the separate Python key generation much faster; omit `--python pypy3` to use the current Python.

```sh
python3 -I -B lean/Blincs/check.py ./checked --full-reference --python pypy3
```

The checker copies only the 48 listed source, fixture and documentation files into an empty build, checks `SHA256SUMS` and the pinned reference set, and compiles 35 modules with warnings as errors and a 45-second limit per module. It checks all 268 axiom reports by name. The four outer theorems exported from `Audit.lean` must pull in all 43 checkpoints, the concrete code and the reference definitions. Only `propext`, `Classical.choice`, and `Quot.sound` are permitted. Six replay commands must accept that same export, including `con-leche` and `con-ron` in `--verified` mode. These are additional checks of one Lean proof, not six independent formalizations. The two `con-*` tools report their handling of `Lean.Syntax` on replay.

`leanc -O3` links only the runtime part of the checked build. A **different** test binary runs 35 official keyed BLAKE3 vectors (first 32 output bytes), 12 structured domains and both message calls, five chunk-boundary cases, the WOTS-MT encoder, three complete signatures using both the cached and one-shot paths, 87 negative checks and 14 abort cases. CLI tests then check fresh signing against the Python verifier, verify the public fixtures, and exercise malformed inputs, mismatched keys, exit codes, file permissions and no-overwrite behavior. Only then does the build deliver `blincs` alongside `proof.ndjson`, `nanoda.json`, `axioms.txt`, `replay.txt`, `tests.txt` and `receipt.json`. The receipt records hashes for review, not a proof of the machine code. Authenticate the source bundle or manifest separately; hashes stored with the sources do not authenticate themselves.

## Use a disposable key

```sh
umask 077
mkdir -m 700 example
printf 'test message\n' > example/message
./checked/blincs keygen example/key
./checked/blincs public example/key/seed example/recovered
cmp example/key/pk example/recovered
./checked/blincs sign example/key/seed example/key/pk example/message example/signature
./checked/blincs verify example/key/pk example/message example/signature
```

Verify prints `valid` (exit 0) or `invalid` (exit 1). API aborts, usage and ordinary I/O errors use exit 2. Check exit status, not just whether an output file exists. An interrupted or failed write can leave partial files; discard them. Existing outputs are refused. Use private, trusted directories and ordinary files, with no concurrent writers, aliases or path changes. Input files are loaded into memory. The verification key must be authenticated separately. Sign and verify exactly the same bytes; put any application context in the message.

The 64-byte seed is `sk_seed || P`; keep the whole file private. The 48-byte verifying key is `P || root`. The CLI asks libuv's OS-backed random byte API for 64 bytes at key generation and 32 fresh bytes per signing request; errors abort. It has no deterministic signing switch. Sign recomputes the top tree, compares both parts of the expected verifying key and verifies the encoded 6,656-byte signature before returning it. The operator, not the stateless tool, must keep each key within **10⁹ signatures across all copies and retries**.

## Review the argument

- [API.lean](API.lean): `Blincs.run`, `keygen`, `publicKey`, `sign`, `verify` take binary inputs. `Signer` caches the top tree with an invariant in its type. Explicit coins are inputs for testing and for the result of a fresh external draw. The CLI uses the same functions as the proofs.
- [Spec.lean](Spec.lean): `Spec.P` plugs the pinned `Blake3.keyed_hash` into the published byte experiment. `Spec.xof` uses a mathematical slice starting at byte `64*t`. The executable computes exactly one addressed compression, not an enormous prefix. [CompressProof.lean](CompressProof.lean), [PackProof.lean](PackProof.lean) and [HashProof.lean](HashProof.lean) establish the word, padding, chunk, tree and seek identities. The reference's `get!` denotes padding in Lean logic; the executable uses explicit bounds tests.
- [SignProof.lean](SignProof.lean), [VerifyProof.lean](VerifyProof.lean), [Correctness.lean](Correctness.lean): complete signature fields, total `verify_exact`, exact behavior of `sign`/`keygen` including errors, and `run_exact` for every request and entropy outcome. [Game.lean](Game.lean): `end_to_end` proves success and fixed lengths. `Game.refines` discharges the generic interface obligation of [Transfer.lean](Spec/Transfer.lean); `Game.wins` relates the entire adaptive game; `Game.euf_bound` bounds a forgery on a previously unsigned message for the chosen user. The bound is conditional on the specified sampling model and retains all nine primitive-game advantages; it does not assign a concrete security level to BLAKE3.
- [CommandProof.lean](CommandProof.lean): `plan_exact` covers all argument lists and every response to file and randomness requests. `main_exact` identifies Lean `main` with the specified script **under the same host interpreter** in [Main.lean](Main.lean). It does not prove OS behavior, freshness of the OS random draws or compiler correctness.

## Source pins and licenses

The [BLINCS paper repository](https://github.com/servil-software-factory/blincs-paper/tree/6cbeca0de4ca5e95948909a58f0d8a9e6bcad427) supplies the unmodified reference, fixtures and thirteen Lean files (the same Lean sources as the paper’s [formal pin](https://github.com/servil-software-factory/blincs-paper/tree/7532a57fda904a043bc89aeafcef0cafe9965acd/lean)). See the four licenses at the repository root. The generic transfer lemma is included from the earlier local refinement work. [Blake3.lean](Spec/Blake3.lean) and [the BLAKE3 vectors](Spec/blake3_vectors.json) are verbatim from [d4f75f10](https://github.com/servil-software-factory/BLAKE3/tree/d4f75f101f1f1b5d2a53ca59c329a7de7263f21b), also byte-identical at [70f96906](https://github.com/servil-software-factory/BLAKE3/tree/70f96906d4778d6c67488e522b791b908ed3146e). See [the BLAKE3-Servil MIT notice](Spec/BLAKE3-LICENSE-MIT) and [CC0](Spec/BLAKE3-LICENSE-CC0) for the BLAKE3 team's original material.
