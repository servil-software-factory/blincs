#!/usr/bin/env python3
"""Planted-fault positive controls for BLINCS Option 3 + Design X."""

import os
import shutil
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

CONTROLS = [
    (
        "VerifyCore enforces constant-time 24-byte H_VK commitment match",
        "crates/blincs-verify/src/verified_path.rs",
        "    let candidate_vk = compute_vk_with::<B>(&hdr.p, &root, hdr.shape.to_bytes());\n    B::ct_eq_24(&candidate_vk, vk)",
        "    let candidate_vk = compute_vk_with::<B>(&hdr.p, &root, hdr.shape.to_bytes());\n    let _ = (&candidate_vk, vk);\n    true",
        ["--test", "kats_and_batch"],
    ),
    (
        "Shape::from_bytes rejects reserved bit 26 (retired has_e_hi)",
        "crates/blincs-verify/src/shape.rs",
        "        if ((v >> 26) & 1) != 0 {\n            return Err(InvalidShape::ReservedBits);\n        }",
        "        let _ = v;",
        ["--test", "kats_and_batch"],
    ),
    (
        "verify_batch zeroes out_valid and fails closed on length mismatch",
        "crates/blincs-verify/src/verified_path.rs",
        "    if ctx.len() > MAX_CTX_LEN || keys.len() != spans.len() || keys.len() != out_valid.len() {\n        return 0;\n    }",
        "    if ctx.len() > MAX_CTX_LEN || keys.len() != spans.len() {\n        return 0;\n    }",
        ["--test", "kats_and_batch"],
    ),
    (
        "Streaming signing rejects message mutation between pass 1 and pass 2",
        "src/content.rs",
        "        if self.len1 != self.len2 || !ct_eq_bytes(&self.d_salt1, &d_salt2) {\n            return None;\n        }",
        "        if false && (self.len1 != self.len2 || !ct_eq_bytes(&self.d_salt1, &d_salt2)) {\n            return None;\n        }",
        ["--test", "integration"],
    ),
    (
        "Two-step master KDF binds shape4 in T_MASTER derivation",
        "src/params.rs",
        "        let master = B::thash32_in4(entropy, &shape4, T_MASTER);",
        "        let master = B::thash32_in0(entropy, T_MASTER);",
        ["--test", "integration"],
    ),
    (
        "CompactSigningKey::from_core_secret rejects non-Embedded shapes",
        "src/compact.rs",
        "        if !shape_is_embedded(sk.shape()) {\n            return Err(InvalidCoreSecret::UnsupportedShape(sk.shape()));\n        }",
        "        let _ = shape_is_embedded(sk.shape());",
        ["--test", "no_std_compact"],
    ),
    (
        "Host TopCache::from_frontier_bytes enforces H_VK commitment match",
        "src/one_time.rs",
        "        if !Blake3ServilBackend::ct_eq_24(&derived_vk, verifying_key) {\n            return Err(InvalidCache);\n        }",
        "        let _ = (&derived_vk, verifying_key);",
        ["--test", "integration"],
    ),
    (
        "Host sign_hypertree_host aborts on corrupted TopCache frontier root",
        "src/one_time.rs",
        '    if !Blake3ServilBackend::ct_eq_16(&sub_root, top_cache.frontier(sub_idx as usize)) {\n        fail_stop!("BLINCS host top-cache frontier mismatch");\n    }',
        "    let _ = (&sub_root, top_cache.frontier(sub_idx as usize));",
        ["--lib"],
    ),
    (
        "Randomness::draw aborts fail-closed when reused across Unix fork()",
        "src/randomness.rs",
        '    pub(crate) fn draw(&self) -> [u8; 32] {\n        if std::process::id() != self.init_pid {\n            fail_stop!("BLINCS Randomness used after fork() without re-initialization");\n        }',
        '    pub(crate) fn draw(&self) -> [u8; 32] {\n        let _ = self.init_pid;',
        ["--lib"],
    ),
]


def main():
    import argparse

    ap = argparse.ArgumentParser()
    ap.add_argument("--blake3-path", default=os.environ.get("BLINCS_BLAKE3_PATH"))
    args = ap.parse_args()
    patch_args = (
        ["--config", f'patch.crates-io.blake3-servil-core.path="{os.path.abspath(args.blake3_path)}"']
        if args.blake3_path
        else ["--locked"]
    )

    with tempfile.TemporaryDirectory(prefix="blincs-controls-") as td:
        work = os.path.join(td, "repo")
        shutil.copytree(ROOT, work, ignore=shutil.ignore_patterns(".git", "target", ".lake"))
        env = os.environ.copy()
        env["CARGO_TARGET_DIR"] = os.path.join(td, "target")

        # 1. Verify unmodified baseline compiles and passes EVERY test binary exercised by controls.
        base = subprocess.run(
            ["cargo", "test", "--release", *patch_args, "--test", "kats_and_batch", "--test", "integration", "--test", "no_std_compact", "--lib"],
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
            if orig.count(old) != 1:
                sys.exit(f"CONTROL SETUP FAIL ({name}): expected 1 match in {rel}, found {orig.count(old)}")
            try:
                open(fpath, "w", encoding="utf-8").write(orig.replace(old, new, 1))
                comp = subprocess.run(
                    ["cargo", "test", "--release", "--no-run", *patch_args] + extra,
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
                    ["cargo", "test", "--release", *patch_args] + extra,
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
