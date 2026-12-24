#!/usr/bin/env python3
"""Planted-fault positive controls for BLINCS Option 3 + Design X + Crosslink."""

import os
import shutil
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

CONTROLS = [
    (
        "VerifyCore enforces constant-time 24-byte H_VK commitment match",
        "crates/blincs-verify/src/verify_core.rs",
        "    ct_eq_24(&candidate_vk, vk)",
        "    let _ = (&candidate_vk, vk);\n    true",
        ["--test", "opt3_kats_and_crosslink"],
    ),
    (
        "Header validation rejects non-canonical e_hi >= 2^(H - h_0 - 13)",
        "crates/blincs-verify/src/verify_core.rs",
        "        if e >= shape.e_hi_limit() {\n            return None;\n        }",
        "        let _ = (e, shape.e_hi_limit());",
        ["--test", "opt3_kats_and_crosslink"],
    ),
    (
        "Crosslink StrictTwoThirds enforces strict > (not >=) at exact 2/3 boundary",
        "crates/blincs-verify/src/crosslink.rs",
        "            Self::StrictTwoThirds => 2 * q + (2 * r) / 3 + 1,",
        "            Self::StrictTwoThirds => 2 * q + (2 * r + 2) / 3,",
        ["--test", "opt3_kats_and_crosslink"],
    ),
    (
        "Crosslink verify_quorum rejects duplicate validator submissions upfront",
        "crates/blincs-verify/src/crosslink.rs",
        "        if seen[sub.validator_index] {\n            rejected_prescreen += 1;\n            continue;\n        }",
        "        if false && seen[sub.validator_index] {\n            rejected_prescreen += 1;\n            continue;\n        }",
        ["--test", "opt3_kats_and_crosslink"],
    ),
    (
        "Streaming signing rejects message mutation between pass 1 and pass 2",
        "src/content.rs",
        "    if len1 != len2 || !ct_eq_32(&d_salt1, &d_salt2) {\n        return Err(ImprintError::StreamChanged);\n    }",
        "    let _ = (len1, len2, d_salt1, d_salt2);",
        ["--test", "integration"],
    ),
]


def main():
    with tempfile.TemporaryDirectory(prefix="blincs-controls-") as td:
        work = os.path.join(td, "repo")
        shutil.copytree(ROOT, work, ignore=shutil.ignore_patterns(".git", "target"))
        env = os.environ.copy()
        env["CARGO_TARGET_DIR"] = os.path.join(ROOT, "target")

        # 1. Verify unmodified baseline compiles and passes before planting faults.
        base = subprocess.run(
            ["cargo", "test", "--release", "--test", "opt3_kats_and_crosslink", "--test", "integration"],
            cwd=work,
            env=env,
            capture_output=True,
            text=True,
        )
        if base.returncode != 0:
            sys.exit(f"CONTROL BASELINE FAIL:\n{base.stdout}\n{base.stderr}")

        # 2. Plant each fault, verify it compiles (--no-run), then verify tests catch it.
        for name, rel, old, new, extra in CONTROLS:
            fpath = os.path.join(work, rel)
            orig = open(fpath, encoding="utf-8").read()
            if old not in orig:
                sys.exit(f"CONTROL SETUP FAIL ({name}): snippet not found in {rel}")
            try:
                open(fpath, "w", encoding="utf-8").write(orig.replace(old, new, 1))
                comp = subprocess.run(
                    ["cargo", "test", "--release", "--no-run"] + extra,
                    cwd=work,
                    env=env,
                    capture_output=True,
                    text=True,
                )
                if comp.returncode != 0:
                    sys.exit(
                        f"CONTROL COMPILE FAIL ({name}): mutant did not compile:\n{comp.stdout}\n{comp.stderr}"
                    )
                res = subprocess.run(
                    ["cargo", "test", "--release"] + extra,
                    cwd=work,
                    env=env,
                    capture_output=True,
                    text=True,
                )
                if res.returncode == 0:
                    sys.exit(f"CONTROL MISSED ({name}): tests passed with fault planted!")
            finally:
                open(fpath, "w", encoding="utf-8").write(orig)
            print(f"  [CAUGHT] {name}")

    print(f"controls: all {len(CONTROLS)}/{len(CONTROLS)} planted faults compiled and were caught!")


if __name__ == "__main__":
    main()
