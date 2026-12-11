# BLINCS-128 Specification (`SLINCS-128[BLAKE3]`, rev `2026-12-10-r2`)

This file summarizes the normative wire format, domain table, and local host randomness contexts implemented by `blincs` and `blincs-verify`, tracking the standalone normative specification `BLINCS_SPEC.pdf` (SHA-256 `f668ac2b20b2ebdeb8a4c1c73b867362af349847f5804a58825476e71f7e92ed`, `servil-software-factory/blincs-paper@e32ad0f`, mirrored at `jasonhadler25/blincs-drafts@548528a`).

## 1. Parameters and Byte Conventions

- **Suite identifier:** `SLINCS-128[BLAKE3]` (no `PID` concept)
- **Keypair seed (`SEED_LEN`):** `64` bytes indivisible (`sk_seed(32) || P(32)`)
- **Verifying key (`SIGNET_ID_LEN`):** `48` bytes (`P(32) || root(16)`)
- **Signature (`IMPRINT_LEN`):** `6,656` bytes fixed, single-pass forward-streaming
- **Hypertree:** `3` binary Merkle layers `[8, 8, 14]`, total `H = 30` (`2^30` FORS slots)
- **FORS:** `k = 16` binary Merkle trees of height `a = 11` (`2,048` leaves/tree, `32,768` leaves total), 32 B folded Dual PRF (`0x4`), hardcoded 4-ary `QuadFold16` (`0x7`)
- **`WOTS-MT`:** `w = 5` (`4` chain steps), `L = 64` (`32` 32 B folded Dual PRF pairs `0x8`), fixed multiplicities `(23, 14, 12, 9, 6)`, exact verifier sum `S = 89`, LE bit slices `(57, 35, 24, 12)`, table-free `u64` Combinatorial Number System unranking (`0 B` ROM, zero grinding), hardcoded 4-ary `QuadFold64` (`0xA`)
- **Exact compression counts (`|M| <= 64 B`):** `KeyGen = 5,079,039`, `Sign (512 KiB cache) = 240,832` (`240,831` with cached `sk_prf`), `Verify = 560` (`VerifyCore` pre-release self-check = `+557`)

## 2. Key-Derivation Contexts

Local host `Randomness` ratchet contexts (not part of the wire protocol):

| Constant | Context String |
|---|---|
| `MIX` | `"BLINCS 2026-12-08 randomness: mix"` |
| `NEXT_SEED` | `"BLINCS 2026-12-08 randomness: next seed"` |
| `RUN_KEY` | `"BLINCS 2026-12-08 randomness: key of this run"` |
| `KEYGEN_KEY` | `"BLINCS 2026-12-08 randomness: keygen key"` |

## 3. Keyed BLAKE3 Counter-Tweak Domains (`0x1..=0xC`, All $2^{54} \le t < 2^{58}$)

Every structured call executes a single unmodified keyed BLAKE3 XOF compression (`flags = 0x1B = 27`, byte seek `64 * t`). Raw message hashing (`H_SALT`, `H_MSG`) uses standard `BLAKE3_keyed(K, M)` (chunk counters `c < 2^54`).

| Key | Domain | Counter `t` Layout (bits `[53:0]`; bits `[57:54] = dom`) | Input `B` | Out |
|---|---|---|---|---|
| `P` | `0x1 K_MSG` | `0` | `R` (32 B) | 32 B |
| `P` | `0x2 H_MSG_FIN` | `0` | `D_msg` (32 B) | 32 B |
| `S` | `0x3 KDF_SALT` | `0` (`sk_prf` key) | `opt_rand` (32 B) | 32 B |
| `S` | `0x4 FORS_PRF` | `(J << 14) \| (i << 10) \| pair` | `""` (0 B) | 32 B |
| `P` | `0x5 FORS_LEAF` | `(J << 15) \| (i << 11) \| g` | `s` (16 B) | 16 B |
| `P` | `0x6 FORS_NODE` | `(J << 19) \| (i << 15) \| (h << 11) \| u` | `L \|\| R` (32 B) | 16 B |
| `P` | `0x7 FORS_QUAD` | `(J << 4) \| (lvl << 2) \| q` | `4 x 16 B` (64 B) | 16 B |
| `S` | `0x8 WOTS_PRF` | `(l << 41) \| (tree << 19) \| (leaf << 5) \| pair` | `""` (0 B) | 32 B |
| `P` | `0x9 WOTS_CHAIN` | `(l << 44) \| (tree << 22) \| (leaf << 8) \| (c << 2) \| step` | `x` (16 B) | 16 B |
| `P` | `0xA WOTS_QUAD` | `(l << 42) \| (tree << 20) \| (leaf << 6) \| (lvl << 4) \| q` | `4 x 16 B` (64 B) | 16 B |
| `P` | `0xB HT_NODE` | `(l << 40) \| (tree << 18) \| (h << 14) \| u` | `L \|\| R` (32 B) | 16 B |
| `S` | `0xC SK_PRF` | `0` (`sk_seed` key) | `P` (32 B) | 32 B |

## 4. Wire Layout (`6,656` Bytes)

| Byte Slice | Length | Contents |
|---|---:|---|
| `[0 : 32)` | 32 B | Per-signature hedged salt `R` |
| `[32 : 3104)` | 3,072 B | FORS: 16 contiguous 192 B records (`s_i(16) \|\| auth_{i,1..11}(176)`) |
| `[3104 : 4128)` | 1,024 B | L0 `WOTS-MT` signature (`64 x 16 B`) |
| `[4128 : 4256)` | 128 B | L0 Merkle auth path (`8 x 16 B`) |
| `[4256 : 5280)` | 1,024 B | L1 `WOTS-MT` signature (`64 x 16 B`) |
| `[5280 : 5408)` | 128 B | L1 Merkle auth path (`8 x 16 B`) |
| `[5408 : 6432)` | 1,024 B | L2 `WOTS-MT` signature (`64 x 16 B`) |
| `[6432 : 6656)` | 224 B | L2 Merkle auth path (`14 x 16 B`) |

## 5. Conformance Test Vectors

Canonical file: `test_vectors/blincs_v2_kat.json`
- **SHA-256:** `f2a8d7e4235166fdfaa677e485e45e3ab5ed11b23de1ea829a4465437a5d6cb3`
- **BLAKE3:** `8a2b93ad1a2194066dc03da1949619ab2fea13c69cee84fdd7f932e3596b2aae`
