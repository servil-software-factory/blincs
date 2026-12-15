"""Planted semantic Rust fault controls for BLINCS Lean 4 verification (Rule #6).

Each control mutates a Rust source in `blincs`, `crates/blincs-verify` or
its pinned `blake3-servil-core` inside a disposable copy, re-extracts the
slice, applies the audited binding transform, and requires Lean to reject the
proof cleanly in the exact intended proof module (no compiler/extractor/timeout
failures).

Run from the repository root after a clean build (or via `run.py --controls`):
    python3 tools/verify/controls.py <LEAN_BUILD_DIR> [OUTPUT_DIR]
"""
from __future__ import annotations

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import json
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
VER = ROOT / 'tools' / 'verify'
sys.path.insert(0, str(VER))
import check
import extract_lib
from run import fresh_dir, outside_repo

CORE_SLICES = extract_lib.CORE_SLICES

# (name, rel_rust_path, old_text, new_text, slice_name, expected_failing_module)
CONTROLS: tuple[tuple[str, str, str, str, str, str], ...] = (
    (
        'params_wots_chain_dom_collision',
        'src/params.rs',
        'pub(crate) const DOM_WOTS_CHAIN: u64 = 0x9;',
        'pub(crate) const DOM_WOTS_CHAIN: u64 = 0xA;',
        'Blincs',
        'Addresses',
    ),
    (
        'coding_selector_lost_j_bit',
        'src/coding.rs',
        '    let j = u32::from_le_bytes([x[22], x[23], x[24], x[25]]) & HYPER_MASK;',
        '    let j = u32::from_le_bytes([x[22], x[23], x[24], x[25]]) & (HYPER_MASK >> 1);',
        'Blincs',
        'Select',
    ),
    (
        'one_time_merkle_pair_swap',
        'src/one_time.rs',
        '    let off_sib = N - off_cur;',
        '    let off_sib = off_cur;',
        'Blincs',
        'MerklePair',
    ),
    (
        'standalone_order_pair_swap',
        'crates/blincs-verify/src/lib.rs',
        '    let off_sib = N - off_cur;',
        '    let off_sib = off_cur;',
        'BlincsVerify',
        'MerklePair',
    ),
    (
        'standalone_verify_invert_accept',
        'crates/blincs-verify/src/lib.rs',
        '        if verify_slice_from_x(&pub_th, &root, &x, sig) { Ok(()) } else { Err(InvalidImprint) }',
        '        if !verify_slice_from_x(&pub_th, &root, &x, sig) { Ok(()) } else { Err(InvalidImprint) }',
        'BlincsVerify',
        'Verifier',
    ),
    (
        'standalone_selector_wrong_byte',
        'crates/blincs-verify/src/lib.rs',
        '    let j = u32::from_le_bytes([x[22], x[23], x[24], x[25]]) & HYPER_MASK;',
        '    let j = u32::from_le_bytes([x[21], x[23], x[24], x[25]]) & HYPER_MASK;',
        'Selector',
        'Select',
    ),
    (
        'cache_auth_wrong_sibling',
        'src/one_time.rs',
        '            *slot = self.node(h, idx ^ 1);',
        '            *slot = self.node(h, idx);',
        'Cache',
        'Cached',
    ),
    (
        'host_verify_bad_h_msg_fin',
        'src/lib.rs',
        '        let d_msg = hash_message_slice(&k_msg, message);\n        let x = pub_eng.compress_at(&d_msg, t_h_msg_fin());',
        '        let d_msg = hash_message_slice(&k_msg, message);\n        let x = pub_eng.compress_at(&d_msg, t_k_msg());',
        'Host',
        'HostCheck',
    ),
    (
        'decoder_accept_prefix',
        'src/lib.rs',
        '        let arr: &[u8; IMPRINT_LEN] = slice.try_into()?;',
        '        let arr: &[u8; IMPRINT_LEN] = slice[..6656].try_into()?;',
        'Intake',
        'Guards',
    ),
    (
        'release_ignore_self_check',
        'src/lib.rs',
        '        assert!(verify_core(&pub_eng, self.pk.root(), x, &out), "BLINCS pre-release self-verify failed");',
        '        let _ = verify_core(&pub_eng, self.pk.root(), x, &out);',
        'Barrier',
        'Guards',
    ),
    (
        'harden_cancel_differences',
        'src/lib.rs',
        '                diff |= out[i] ^ second[i];',
        '                diff ^= out[i] ^ second[i];',
        'Harden',
        'HardenProof',
    ),
    (
        'core_reversed_parent',
        'src/throughput.rs',
        '    let pair = [*left, *right];',
        '    let pair = [*right, *left];',
        'Office',
        'WordWrite',
    ),
    (
        'core_wrong_owner_tag',
        'src/self_test.rs',
        '    let running_tag: InitVal = (1u64 << 32) | u64::from(unsafe { getpid() }.cast_unsigned());',
        '    let running_tag: InitVal = (1u64 << 31) | u64::from(unsafe { getpid() }.cast_unsigned());',
        'Startup',
        'Initialize',
    ),
    (
        'second_pass_hashes_salt',
        'src/content.rs',
        '    let d_msg = hash_message_slice(&k_msg, message);',
        '    let d_msg = hash_message_slice(&k_msg, &r);',
        'ShortHost',
        'SliceCalls',
    ),
    (
        'full_block_sent_to_tree',
        'src/throughput.rs',
        '            if input.len() <= crate::BLOCK_LEN {',
        '            if input.len() < crate::BLOCK_LEN {',
        'Blockgate',
        'BlockRoute',
    ),
    (
        'lose_core_pinning',
        'src/throughput.rs',
        '        self.on_this_core = true;',
        '        self.on_this_core = false;',
        'Blockgate',
        'BlockRoute',
    ),
    (
        'standalone_nonzero_message_counter',
        'crates/blincs-verify/src/lib.rs',
        '.on_this_core().compress_at(message, 0)',
        '.on_this_core().compress_at(message, 1)',
        'QuickVerify',
        'QuickRoute',
    ),
)

# Same positive diagnostic policy as BLAKE3 tools/verify/api/control_result.py.
# A linter message can accompany a failed proof but is never enough by itself.
_LOCATION = re.compile(r'^(.+\.lean):\d+:\d+: error(?:\([^)]*\))?: (.*)$')
_UNLOCATED = re.compile(r'(?:^|:)\s*error(?:\([^)]*\))?:', re.I)
_SECONDARY = {'This simp argument is unused:', 'unused termination hints, function is not recursive'}
_PROOF_ERRORS = ('unsolved goals', 'Tactic `', 'Type mismatch', 'Application type mismatch',
                 'Not a definitional equality: the left-hand side', 'omega could not', '`simp` made no progress')
_INVALID = ('timeout', 'timed out', 'maximum number of steps', 'maximum number of heartbeats',
            'maximum recursion depth', 'deep recursion', 'excessive memory consumption',
            'out of memory', 'stack overflow', 'unknown identifier', 'unknown constant',
            'unknown module', 'object file', 'failed to import', 'failed to synthesize',
            'internal error', 'segmentation fault', 'panicked', 'interrupted')


def proof_error(rc: int, output: str, module: str) -> str | None:
    if rc != 1:
        return None
    found = None
    for line in output.splitlines():
        loc = _LOCATION.match(line)
        message = loc[2] if loc else line
        if any(word in message.lower() for word in _INVALID):
            return None
        if not loc:
            if _UNLOCATED.search(line):
                return None
            continue
        if not ('/' + loc[1]).endswith('/' + module + '.lean'):
            return None
        if message in _SECONDARY:
            continue
        if not message.startswith(_PROOF_ERRORS):
            return None
        found = found or line
    return found


def copy_workspace(dst: Path) -> None:
    dst.mkdir(parents=True)
    for name in ('Cargo.toml', 'Cargo.lock', 'src', 'crates'):
        src = ROOT / name
        if src.is_dir():
            shutil.copytree(src, dst / name)
        elif src.is_file():
            shutil.copy2(src, dst / name)


def cone_to_target(slice_name: str, target_mod: str) -> list[tuple[str, str, str]]:
    """Minimal ordered list of Lean modules from `slice_name` to `target_mod`."""
    all_tasks = check.tasks()
    by_mod = {m: (b, d, m) for b, d, m in all_tasks}
    assert target_mod in by_mod, f'unknown target module {target_mod}'

    # Transitive imports of each module
    imp_cache: dict[str, set[str]] = {}
    for _, d, m in all_tasks:
        src = VER / d / (m + '.lean')
        imps = {n.replace('.', '/') for n in check.IMPORT_RE.findall(src.read_text())}
        imp_cache[m] = imps & by_mod.keys()

    # Ancestors of target_mod
    anc: set[str] = set()
    stack = [target_mod]
    while stack:
        cur = stack.pop()
        if cur in anc:
            continue
        anc.add(cur)
        stack.extend(imp_cache[cur])

    # Descendants of slice_name/{Types,Funs} inside anc
    dirty: set[str] = {f'{slice_name}/Types', f'{slice_name}/Funs'}
    changed = True
    while changed:
        changed = False
        for m in anc:
            if m not in dirty and (imp_cache[m] & dirty):
                dirty.add(m)
                changed = True

    assert target_mod in dirty, f'{target_mod} does not depend on {slice_name}'
    if slice_name == 'QuickVerify':
        assert {'QuickVerify/Funs', 'QuickVerify/Release'} <= dirty & anc
    return [t for t in all_tasks if t[2] in dirty]


def seed_siblings(cone: list[tuple[str, str, str]], lean_build: Path, overlay_obj: Path) -> None:
    """A directory on LEAN_PATH shadows the whole module prefix. Copy only
    clean siblings; e.g. Selector/Types does not dirty BlincsVerify/Types."""
    dirty = {mod for _, _, mod in cone}
    for sub in {m.split('/')[0] for m in dirty if '/' in m}:
        (overlay_obj / sub).mkdir(parents=True, exist_ok=True)
        for bucket in ('core', 'lean', 'mine'):
            for f in (lean_build / bucket / sub).glob('*.olean*'):
                if sub + '/' + f.name.split('.olean')[0] not in dirty:
                    shutil.copy2(f, overlay_obj / sub / f.name)


def run_control(
    ctrl: tuple[str, str, str, str, str, str],
    lean_build: Path,
    work_root: Path,
    env: dict,
    aeb: Path,
    leanbin: Path,
) -> dict:
    name, rel, old, new, sl, expected_mod = ctrl
    t0 = time.monotonic()
    cdir = outside_repo(work_root / name)
    cdir.mkdir(parents=True)
    csrc = cdir / 'ws'
    if sl in extract_lib.LOWER_PLANS:
        _, core_src, _ = extract_lib.check_dependencies(ROOT, Path(env['CARGO_HOME']))
    if sl in CORE_SLICES:
        # Never write into a Cargo registry. The extractor stages this
        # modified copy with the same manifest-only pruning as the baseline.
        shutil.copytree(core_src, csrc)
    else:
        copy_workspace(csrc)
    fpath = csrc / rel
    text = fpath.read_text()
    assert text.count(old) == 1, f'{name}: expected 1 match in {rel}, got {text.count(old)}'
    fpath.write_text(text.replace(old, new, 1))

    # 1. Re-extract ONLY the mutated slice with Charon + Aeneas
    sdir = cdir / 'slice'
    release = sl in extract_lib.DUAL
    profile = 'release' if release else 'dev'
    sources = {fn: sdir / fn for fn in ('Types.lean', 'Funs.lean')}
    if sl == 'QuickVerify':
        # Plant the same fault in BOTH profiles. Equality of the two
        # replies must survive; the dispatch specification must not.
        profile = 'dev+release'
        dev = extract_lib.extract_direct_slice(sl, csrc, sdir, env)
        rel = extract_lib.extract_direct_slice(sl, csrc, cdir / 'release', env, release=True)
        sources['Release.lean'] = cdir / 'release/Funs.lean'
        bodies = (sources['Funs.lean'].read_bytes(), sources['Release.lean'].read_bytes())
        extract_lib.check_dual(sl, dev, rel, bodies=bodies)
    elif sl in extract_lib.PLAN:
        extract_lib.extract_direct_slice(sl, csrc, sdir, env, release=release)
    elif sl in CORE_SLICES:
        extract_lib.extract_lower_slice(sl, ROOT, None, csrc, sdir, env, release=release)
    else:
        client = extract_lib.stage_consumer(csrc, cdir, env)
        extract_lib.extract_lower_slice(sl, csrc, client, core_src, sdir, env, release=release)

    # 2. Apply exact audited binding transform & verify the mutation reached Lean
    overlay_src = cdir / 'overlay_src'
    overlay_obj = cdir / 'overlay_obj'
    (overlay_src / sl).mkdir(parents=True)
    overlay_obj.mkdir(parents=True)

    def body(src: bytes) -> bytes:
        # A line-number change in a doc comment is not a mutation.
        return re.sub(rb'/-.*?-/', b'', src, flags=re.S)

    for fn, src in sources.items():
        bound = extract_lib.bind_slice_bytes(sl, fn, src.read_bytes())
        orig = (extract_lib.proof_dir(sl) / fn).read_bytes()
        if fn in ('Funs.lean', 'Release.lean'):
            assert body(bound) != body(orig), f'{name}: mutation did not change {sl} functions'
        (overlay_src / sl / fn).write_bytes(bound)

    # 3. Recompile ONLY the minimal dependency cone from `sl` -> `expected_mod`
    cone = cone_to_target(sl, expected_mod)
    dirty = {sl + '/' + Path(fn).stem for fn in sources}
    assert dirty <= {mod for _, _, mod in cone} and cone[-1][2] == expected_mod
    seed_siblings(cone, lean_build, overlay_obj)
    libs = [overlay_obj, lean_build / 'core', lean_build / 'lean', lean_build / 'mine', aeb / '.lake/build/lib/lean']
    for pkg in sorted((aeb / '.lake/packages').iterdir()):
        if (pkg / '.lake/build/lib/lean').is_dir():
            libs.append(pkg / '.lake/build/lib/lean')
    l_env = dict(env, LEAN_PATH=os.pathsep.join(map(str, libs)))
    l_env.pop('LEAN_SRC_PATH', None)
    l_env.pop('LEAN_SYSROOT', None)
    lean_exe = str(leanbin / 'lean')

    for _, subdir, mod in cone:
        if mod in dirty:
            root_dir = overlay_src
        else:
            root_dir = VER / subdir
        obj = overlay_obj / (mod + '.olean')
        obj.parent.mkdir(parents=True, exist_ok=True)
        log = cdir / (mod.replace('/', '.') + '.log')
        p = sp.run(
            [
                'timeout', '-k', '2s', '240s', lean_exe, '-s', '256000',
                '-Dweak.linter.concreteInstances=false', '-DwarningAsError=true',
                '-o', str(obj), mod + '.lean',
            ],
            cwd=root_dir, env=l_env, stdout=sp.PIPE, stderr=sp.STDOUT, text=True, timeout=250,
        )
        log.write_text(p.stdout)
        if mod != expected_mod:
            assert p.returncode == 0 and obj.is_file(), f'{name}: prerequisite {mod} failed (rc={p.returncode}):\n{p.stdout[-1200:]}'
        else:
            evidence = proof_error(p.returncode, p.stdout, mod)
            if not evidence or obj.exists():
                raise AssertionError(f'{name}: expected proof error in {mod}, rc={p.returncode}; see {log}\n{p.stdout[:1200]}')
            elapsed = round(time.monotonic() - t0, 2)
            print(f'[blincs-control] PASS {name} ({sl}/{profile}) -> {evidence} ({elapsed}s)', flush=True)
            return {'name': name, 'slice': sl, 'profile': profile, 'rejected_in': mod,
                    'diagnostic': evidence, 'cone_len': len(cone), 'seconds': elapsed}

    raise AssertionError(f'{name}: unreachable')


def baseline(lean_build: Path) -> str:
    assert lean_build.name == 'lean_build' and (lean_build / 'mine/FinalAudit.olean').is_file()
    info = json.loads((lean_build.parent / 'summary.json').read_text())
    assert info['target'] == extract_lib.TARGET and info['build']['modules'] == check.MODULES
    assert set(info['kernel']['checkers']) == {'leanchecker', 'leanchecker-paranoid'}
    assert set(info['extract']['slices']) == set(extract_lib.ALL)
    assert info['input_sha256'] == check.input_sha256(), 'baseline out of date; rerun check.py'
    return info['input_sha256']


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('lean_build', type=Path)
    parser.add_argument('out_dir', type=Path, nargs='?')
    parser.add_argument('--jobs', type=int, default=min(4, max(1, (os.cpu_count() or 2) // 2)))
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error('--jobs must be positive')
    lean_build = args.lean_build.resolve()
    work_root = fresh_dir(args.out_dir, 'blincs-controls-')
    print(f'[blincs-controls] artifacts: {work_root}', flush=True)
    inputs = baseline(lean_build)
    aeb = Path(os.environ['AEB']).resolve()
    leanbin = Path(os.environ['LEANBIN']).resolve()
    env = dict(os.environ)
    check.pinned(env, aeb, leanbin)

    t0 = time.monotonic()
    results = []
    queue = iter(CONTROLS)
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        pending = set()
        while len(results) < len(CONTROLS):
            while len(pending) < args.jobs and (c := next(queue, None)) is not None:
                pending.add(pool.submit(run_control, c, lean_build, work_root, env, aeb, leanbin))
            done, pending = wait(pending, return_when=FIRST_COMPLETED)
            results.extend(f.result() for f in done)
    results.sort(key=lambda r: [c[0] for c in CONTROLS].index(r['name']))
    assert [r['name'] for r in results] == [c[0] for c in CONTROLS]
    assert inputs == check.input_sha256(), 'baseline inputs changed during controls'
    summary = {'total': len(results), 'seconds': round(time.monotonic() - t0, 2),
               'input_sha256': inputs, 'controls': results}
    (work_root / 'controls_summary.json').write_text(json.dumps(summary, indent=2) + '\n')
    print(f'[blincs-controls] PASS: {len(results)}/{len(CONTROLS)} planted faults rejected cleanly in {summary["seconds"]}s')


if __name__ == '__main__':
    main()
