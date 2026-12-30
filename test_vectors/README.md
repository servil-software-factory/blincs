> **Specification status:** [`BLINCS_SPEC.pdf` on `blincs-paper` `main`](https://github.com/servil-software-factory/blincs-paper/blob/main/BLINCS_SPEC.pdf) is **deprecated** (older `48 B` VK / `6,656 B` signature revision). The **current BLINCS definition** covered by these vectors (**Option 3 + Design X**) is in [**`servil-software-factory/blincs-paper#162`**](https://github.com/servil-software-factory/blincs-paper/issues/162) (starting at the [Option 3 decision update](https://github.com/servil-software-factory/blincs-paper/issues/162#issuecomment-8016152182) and [Design X lock](https://github.com/servil-software-factory/blincs-paper/issues/162#issuecomment-8018365011)).

# Canonical BLINCS Option 3 + Design X Test Vectors

Canonical byte-for-byte test vectors for **BLINCS** (**Option 3 + Design X**: indivisible `36 B` Core Secret `shape4(4) || entropy(32)`, two-step isolated `master` KDF `0xE:5 -> 0xE:4/1/0`, `24 B` pure-binary hashed verifying key `H_VK = BLAKE3("BLINCS-VK-v1" || P || root || shape4)[0..24]`, self-describing `shape4` header across `8 <= H <= 46`, unified binary `FORS` `F2(11 x 2^12)` + 4-call `Fold11`, zero-table `WOTS-MT` `w = 5, L = 64, S = 89` + `QuadFold64`, and official `d = 2` profiles Default `[10, 22]` (`4,916 B`) and Embedded `[9, 13]` (`4,756 B`)).

All 6 vectors in `blincs_opt3_designx_kat.json` are checked across:
1. Host `blincs::SigningKey` (all 6 profiles: Default, Embedded, and Expert `H = 8..=46`)
2. `#![no_std]` `blincs::CompactSigningKey` (Official Embedded `[9, 13]`, bit-for-bit identical to host `SigningKey`)
3. `#![no_std]` `blincs_verify::VerifyingKey::verify` (all 6 shapes, `8 <= H <= 46`)
4. `#![no_std]` `blincs_verify::VerifyingKey::verifier` (streaming `Verifier`, all 6 shapes)
5. Independent pure-Python standard-BLAKE3 oracle [`reference/blincs.py`](../reference/blincs.py) (2-step KDF verification on all 6 vectors, full clean-room signing cross-check on `[4, 4]` and `[4, 4, 4]`, verification + 18 negative tamper controls on all 6 vectors)

## `blincs_opt3_designx_kat.json`

- **SHA-256:** `d63d9f6d844649ee26cbd959f101d2364ddde08fde5620329b477edd3ced5c10`
- **BLAKE3:**  `25cc5770ef708f0628b75b3ac99b9a9f8a6c4a3cfabbd0f02c99c6393092bc7a`
- **Vectors (6):** `[4, 4]` (`H = 8`, `4,532 B`), `[4, 4, 4]` (`H = 12`, `5,620 B`, 1,024-byte multi-chunk message), Official Embedded `[9, 13]` (`H = 22`, `4,756 B`), Official Default `[10, 22]` (`H = 32`, `4,916 B`), Expert `[10, 10, 10, 10]` (`H = 40`, `7,092 B`), and Expert `[12, 11, 11, 12]` (`H = 46`, `7,188 B`, `J >= 2^40` exercising `t[63:58]` `hi6` overflow bits), all with fixed `68 B` headers and `60 B` `K_MSG` derivation (`R[0..32] || VK[0..24] || shape4`), plus negative tamper and reserved-bit controls in `reference/blincs.py` and `tests/kats_and_quorum.rs`.
