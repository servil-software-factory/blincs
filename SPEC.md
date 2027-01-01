# BLINCS Specification (Option 3 + Design X, `SLINCS[BLAKE3]`)

This document is the checked-in normative protocol specification implemented by `blincs` and `blincs-verify`, alongside the executable Python reference [`reference/blincs.py`](reference/blincs.py) and canonical vectors in [`test_vectors/blincs_opt3_designx_kat.json`](test_vectors/README.md).

## 1. Primitive & Notation

BLINCS instantiates SLINCS exclusively over the **unmodified BLAKE3 compression function** (`N = 16` B security node size, `KEY_LEN = 32` B key size, `SALT_LEN = 32` B salt size):

- `thash(K, M, t, len)` denotes a single-block keyed BLAKE3 compression (`|M| <= 64` bytes) with 32-byte key `K`, 64-bit block counter `t` (the **Design X tweak**), `CHUNK_START | CHUNK_END | ROOT | KEYED_HASH`, truncated to the first `len` bytes (`16` or `32`). For all `H <= 40` geometries (including Official Default `[10, 22]` and Official Embedded `[9, 13]`), `t < 2^58`, so every `thash` equals output block `t` of standard keyed-BLAKE3 XOF; Expert Mode `41 <= H <= 46` uses counter bits `[63:58]` via direct compression-function access.
- `BLAKE3_keyed(K, X)` denotes standard streaming keyed BLAKE3 over arbitrary-length byte string `X`, outputting `32` bytes.
- `BLAKE3_hash(X)` denotes standard unkeyed BLAKE3 over byte string `X`.
- All multi-byte integers are little-endian unless explicitly noted (`shape4` bitfields are defined over its `u32` little-endian integer).

## 2. Geometry & `shape4` Wire Encoding

A BLINCS key geometry (`Shape`) specifies `d` hypertree layers (`1 <= d <= 4`) with per-layer heights `h_0, ..., h_{d-1}` satisfying:

- Each active layer `0 <= l < d`: `1 <= h_l <= 40` (and inactive layers `l >= d` encode `0`).
- Total hypertree height `H = h_0 + ... + h_{d-1}` satisfies `8 <= H <= 46`.

`shape4` packs the geometry into 4 little-endian bytes (`u32`):

| Bits | Field | Rule |
|---|---|---|
| `31..27` | `ver` | Must be `1` (5 bits) |
| `26` | reserved | Must be `0` |
| `25..20` | `h_3` | `1..=40` if `d >= 4`, else `0` (6 bits) |
| `19..14` | `h_2` | `1..=40` if `d >= 3`, else `0` (6 bits) |
| `13..8` | `h_1` | `1..=40` if `d >= 2`, else `0` (6 bits) |
| `7..2` | `h_0` | `1..=40` (6 bits) |
| `1..0` | `d - 1` | `0..=3` (`d in 1..=4`, 2 bits) |

### Official Profiles (+ Expert Mode)

| Profile | Heights `[h_0, h_1]` | `shape4` (LE hex) | `H` | Sig Length | 128-bit Cap | Top Cache Frontier (`pCut`) |
|---|---|---|---|---|---|---|
| **Official Default** (`Shape::DEFAULT`) | `[10, 22]` | `29 16 00 08` | `32` | `4,916` B | `284.9 M` sigs | `256 KiB` (`16,384` roots, `pCut = 8`) |
| **Official Embedded** (`Shape::EMBEDDED`) | `[9, 13]` | `25 0d 00 08` | `22` | `4,756` B | `278k` sigs | `2 KiB` (`128` roots, `pCut = 6`) |
| **Expert Mode** (`Shape::new`) | `1 <= d <= 4` | per table | `8..=46` | `2356 + 1024*d + 16*H` B | profile-dependent | `16 << min(14, h_top.saturating_sub(6))` B |

## 3. Core Secret, Two-Step `master` KDF & Verifying Key

A BLINCS **Core Secret** is an indivisible **36-byte** value `core_secret = shape4(4) || entropy(32)`. Key derivation validates `shape4` and executes a two-step isolated `master` KDF:

```text
master  = thash(entropy, shape4, T_MASTER,  32)    // Step 1 (binds shape4; 14 BLAKE3 rounds from entropy to P)
P       = thash(master,  "",     T_PK_SEED, 32)    // Step 2: public seed
sk_tree = thash(master,  "",     T_SK_TREE, 32)    // Step 2: leaf PRF key
sk_prf  = thash(master,  "",     T_SK_PRF,  32)    // Step 2: hedged-salt key
```

The **Verifying Key** (`VerifyingKey`) is a **24-byte** pure-binary commitment:

```text
VK = BLAKE3_hash("BLINCS-VK-v1" || P(32) || root(16) || shape4(4))[0..24]
```

where `root` is the 16-byte Merkle root of top layer `d - 1`.

## 4. Design X Domain-Separated 64-Bit Counter Tweaks

Define `M40 = (1 << 40) - 1` and `hi6(x) = (x >> 40) << 58` (carrying high bits `[45:40]` for `41 <= H <= 46` while keeping all `H <= 40` tweaks strictly `< 2^58`). Every structured tweak is `>= 2^54`, disjoint from raw streaming keyed-BLAKE3 chunk counters (`< 2^54`):

| Domain | Formula (`u64`) |
|---|---|
| `t_wots_chain(layer, pos, c, s)` | `hi6(pos) \| (1 << 54) \| (layer << 49) \| ((pos & M40) << 8) \| (c << 2) \| s` (`tag = 0`, `c in 0..64`, `s in 0..4`) |
| `t_wots_prf(layer, pos, pair)` | `hi6(pos) \| (1 << 54) \| (1 << 51) \| (layer << 49) \| ((pos & M40) << 5) \| pair` (`tag = 1`, `pair in 0..32`) |
| `t_wots_fold(layer, pos, st)` | `hi6(pos) \| (1 << 54) \| (2 << 51) \| (layer << 49) \| ((pos & M40) << 9) \| st` (`tag = 2`, `st in 0..21`) |
| `t_fors_fold(j, st)` | `hi6(j) \| (1 << 54) \| (3 << 51) \| ((j & M40) << 4) \| st` (`tag = 3`, `st in 0..4`) |
| `t_ht_node(layer, tree, hl, h, u)` | `q = (tree << hl) \| ((1 << (hl - h)) + u); hi6(q) \| (1 << 54) \| (4 << 51) \| (layer << 40) \| (q & M40)` (`tag = 4`, `h in 1..=hl`) |
| `t_kdf(dom, sub)` | `(1 << 54) \| (5 << 51) \| (dom << 47) \| sub` (`tag = 5`): `T_H_MSG_X = (0x1, 0)`, `T_H_SALT_OUT = (0x2, 0)`, `T_H_SALT_IN = (0x3, 0)`, `T_K_MSG = (0xC, 0)`, `T_SK_PRF = (0xE, 0)`, `T_SK_TREE = (0xE, 1)`, `T_PK_SEED = (0xE, 4)`, `T_MASTER = (0xE, 5)` |
| `t_fors(role, j, tree, low12)` | `hi6(j) \| (role << 56) \| ((j & M40) << 16) \| (tree << 12) \| low12`: `T_FORS_PRF` (`role = 1`, `pair`), `T_FORS_LEAF` (`role = 2`, `leaf`), `T_FORS_NODE` (`role = 3`, `(1 << (12 - h)) + u`) |

## 5. Message Framing, Hedged Salt (`HPRF`), and Randomized Digest (`H_MSG`)

Context length must satisfy `|ctx| <= 255` (`MAX_CTX_LEN = 255`). Define `ctxFrame(ctx, M) = 0x00 || u8(|ctx|) || ctx || M`.

1. **Hedged-1-NMAC Salt (`R`, signer only):** Given 32 fresh bytes `fresh_entropy` from a 256-bit-strength RNG:
   ```text
   K_in   = thash(sk_prf, fresh_entropy, T_H_SALT_IN, 32)
   D_salt = BLAKE3_keyed(K_in, [0u8; 8] || ctxFrame(ctx, M))
   R      = thash(sk_prf, D_salt || fresh_entropy, T_H_SALT_OUT, 32)
   ```
   (Two-pass streaming signers recompute `D_salt` on pass 2 alongside `D_msg` and reject if either byte count or `D_salt` differs.)
2. **Randomized Message Digest (`X`, signer & verifier):**
   ```text
   K_msg = thash(P, R(32) || VK(24) || shape4(4), T_K_MSG, 32)
   D_msg = BLAKE3_keyed(K_msg, ctxFrame(ctx, M))
   X     = thash(P, D_msg(32) || R(32), T_H_MSG_X, 32)
   ```
3. **Selector Extraction from `X`:**
   - For `i = 0..10`: `x_i = u16_le(X[2*i .. 2*i + 2]) & 0x0FFF` (11 byte-aligned 12-bit FORS leaf indices in `0..4096`; bytes `X[22..24]` are unused).
   - `J = u64_le(X[24..32]) & ((1 << H) - 1)` (hypertree leaf index in `0..2^H`).

## 6. Few-Time Signature: Binary `FORS` `F2(11 x 2^12)` + `Fold11`

- `k = 11` binary Merkle trees, height `a = 12` (`4,096` leaves per tree).
- Leaf `idx` of tree `i` at hypertree leaf `J`:
  - Secret `s_{J, i, idx}` is the `(idx & 1)`-th 16-byte half of `thash(sk_tree, "", T_FORS_PRF(J, i, idx >> 1), 32)`.
  - Leaf hash `L_{J, i, idx} = thash(P, s_{J, i, idx}, T_FORS_LEAF(J, i, idx), 16)`.
  - Internal node at height `h in 1..=12`, index `u`: `thash(P, left || right, T_FORS_NODE(J, i, h, u), 16)`.
- **Wire order (global level-major, `2,288` B):** `11` leaf secrets (`s_{J, 0, x_0} .. s_{J, 10, x_10}`), followed by `h = 1..=12`, each emitting the `11` authentication siblings across trees `0..10`.
- **`Fold11` (`4` calls):**
  - `m0 = thash(P, r_0 || r_1 || r_2 || r_3, T_FORS_FOLD(J, 0), 16)`
  - `m1 = thash(P, r_4 || r_5 || r_6 || r_7, T_FORS_FOLD(J, 1), 16)`
  - `m2 = thash(P, r_8 || r_9 || r_10, T_FORS_FOLD(J, 2), 16)` (`48`-byte input)
  - `val_0 = thash(P, m0 || m1 || m2, T_FORS_FOLD(J, 3), 16)` (`48`-byte input)

## 7. One-Time Signature: `WOTS-MT` (`w = 5, L = 64, S = 89`) + `QuadFold64`

- **Constant-Sum Combinadic Unranking (`wots_mt_unrank(d)`):** maps 16-byte digest `d` to a length-64 vector `v in {0, 1, 2, 3, 4}^64` with fixed multiplicities `(23, 14, 12, 9, 6)` for digits `(0, 1, 2, 3, 4)` (so `sum(v) = 89` verifier steps and `sum(4 - v) = 167` signer steps):
  - Parse `(lo, hi) = (u64_le(d[0..8]), u64_le(d[8..16]))` and split all 128 bits into 4 consecutive little-endian sub-ranks (`57 + 35 + 24 + 12 = 128` bits):
    `r_0 = lo & ((1 << 57) - 1)`, `r_1 = ((lo >> 57) | (hi << 7)) & ((1 << 35) - 1)`, `r_2 = (hi >> 28) & ((1 << 24) - 1)`, `r_3 = (hi >> 52) & ((1 << 12) - 1)`.
  - Starting from `avail = [0, 1, ..., 63]` and `v = [4; 64]`, for `(b, k, r)` in `[(0, 23, r_0), (1, 14, r_1), (2, 12, r_2), (3, 9, r_3)]`: greedily unrank `r` in coleicographic combinadic order (starting from `bound = |avail|`, for `j = k - 1` down to `0`, pick the largest `x < bound` with `C(x, j + 1) <= r`, subtract `C(x, j + 1)` from `r`, set `p[j] = x` and `bound = x`), assign `v[avail[idx]] = b` for each `idx in p`, and remove those indices from `avail` (preserving ascending order). The remaining `6` positions keep `v == 4`.
- **Chains:** for chain `c in 0..64` at `(layer, pos)`:
  - Start `x_{c, 0}` is the `(c & 1)`-th 16-byte half of `thash(sk_tree, "", T_WOTS_PRF(layer, pos, c >> 1), 32)`.
  - Step `s in 0..4`: `x_{c, s + 1} = thash(P, x_{c, s}, T_WOTS_CHAIN(layer, pos, c, s), 16)`.
  - Signature element `c` is `x_{c, 4 - v[c]}` (`1,024` B total); verifier advances `v[c]` remaining steps to recover `x_{c, 4}`.
- **`QuadFold64` (`21` calls):** 4-ary tree over `x_{0..63, 4}`:
  - `q_i = thash(P, x_{4i} || x_{4i+1} || x_{4i+2} || x_{4i+3}, T_WOTS_FOLD(layer, pos, i), 16)` for `i in 0..16`
  - `u_j = thash(P, q_{4j} || ... || q_{4j+3}, T_WOTS_FOLD(layer, pos, 16 + j), 16)` for `j in 0..4`
  - `pk = thash(P, u_0 || u_1 || u_2 || u_3, T_WOTS_FOLD(layer, pos, 20), 16)`

## 8. Hypertree & Wire Signature Layout

A wire signature has exact byte length `68 + 2,288 + 1,024 * d + 16 * H`:

```text
[0..4]     shape4 (4 B)
[4..36]    P      (32 B)
[36..68]   R      (32 B)
[68..2356] FORS   (2,288 B, global level-major)
for l = 0 .. d - 1:
  WOTS_sig_l (1,024 B)
  auth_l     (16 * h_l B, bottom-up from h = 1 to h = h_l)
```

Initialize `rem = J`. For each layer `l = 0..d-1`: let `leaf_l = rem & ((1 << h_l) - 1)`, `tree_l = rem >> h_l`, `pos_l = (tree_l << h_l) + leaf_l`, `rem = tree_l`. The layer-`l` WOTS signs `val_l` (starting with `val_0 = Fold11(FORS)`); walking `auth_l` up `h_l` binary Merkle steps with `T_HT_NODE(l, tree_l, h_l, h, u)` yields `val_{l + 1}` (with `rem == 0` after the top layer). Verification accepts if and only if `ct_eq_24(H_VK(P, val_d, shape4), VK)`.

## 9. Signer Integrity & Cache Rules

1. **Unified Top-Tree Frontier Cache:** For top-layer height `h_top`, `cache_h = min(14, h_top.saturating_sub(6))` and `pCut = h_top - cache_h`. The serialized non-secret cache consists of the `2^cache_h` 16-byte subtree roots at height `pCut` (`256 KiB` for Default `[10, 22]`, `2 KiB` for Embedded `[9, 13]`), interchangeable between host and MCU signers.
2. **Cache Rules C1/C2/C3 & Pre-Release Gate:**
   - **C1:** Reconstruct upper heap `h = pCut+1..=h_top` and verify `H_VK(P, cache[1], shape4) == VK` at cache load and at signature release.
   - **C2:** Recompute the active `pCut`-height subtree and verify its root equals the cached frontier slot in constant time.
   - **C3:** Run `VerifyCore` from `(P, X, sig)` before returning any signature; under `glitch-hardening`, execute tree assembly twice and compare 32-byte BLAKE3 digests of the two signature buffers in constant time before `VerifyCore`.
   - On any fault, terminate fail-stop immediately (`std::process::abort()` under `std`; target `#[panic_handler]` under `#![no_std]`).
3. **Randomness & Fork Safety:** Host signers mix fresh OS CSPRNG bytes with a ratcheting key seeded from a private 32-byte state file, aborting fail-closed on OS RNG error and performing a best-effort post-`fork()` PID guard (`getpid() != init_pid`, which detects ordinary `fork()` reuse though not identical PIDs across new PID namespaces or recycled PIDs after ancestor exit). Bare-metal signers require 32 fresh bytes from a 256-bit-strength hardware TRNG per signature. (Our host implementation additionally mixes startup monotonic-clock bytes and per-message `D_msg` into the ratchet as a local defense-in-depth hedge; external implementors are not required to do so.)
