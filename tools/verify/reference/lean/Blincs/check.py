#!/usr/bin/env python3
"""Check BLINCS from source, replay the proof export, then build and test the native CLI."""
import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

PROJECT = Path(__file__).resolve().parents[2]
VERSION = '4.36.0'
LEAN = '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'
AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
BASE = '''S1_Formal SlincsV2EndToEnd SlincsV2Fors SlincsV2Reduction SlincsV2Prob
SlincsV2MuNa SlincsV2Log SlincsV2Registration SlincsV2Views SlincsV2Sampling
SlincsV2Targets SlincsV2Capped SlincsV2Wire'''.split()
MODULES = BASE + ['Blincs/' + s for s in '''Spec/Blake3 Spec/Transfer
Compress Hash Digits Tree Core API Command Main CompressProof PackProof HashProof
Spec NodeProof VerifyProof SignProof Correctness Game CommandProof Audit Tests'''.split()]
# No mathematical XOF prefixes, giant sample spaces, proof files, or tests in the CLI.
COMMON = BASE[:2] + ['Blincs/' + s for s in 'Compress Hash Digits Tree Core API'.split()]
CLI = COMMON + ['Blincs/Command', 'Blincs/Main']
TESTS = COMMON + ['Blincs/Tests']
ROOTS = ['Blincs.main_exact', 'Blincs.end_to_end', 'Blincs.Game.wins', 'Blincs.Game.euf_bound']
WANTED = {
    'main', 'Blincs.Tool.plan', 'Blincs.Tool.perform', 'Blincs.run', 'Blincs.sign',
    'Blincs.verify', 'Blincs.keygen', 'Blincs.publicKey', 'Blincs.Signer.issue',
    'Blincs.B3.compress', 'Blincs.B3.keyed', 'Blincs.Core.sign', 'Blincs.Core.recover',
    'Blincs.Spec.P', 'Blincs.Spec.hash', 'Blincs.Spec.xof', 'Blake3.keyed_hash',
    'Blincs.Game.api', 'Blincs.Game.forges', 'Review.Transfer.implementation_bound',
    'SlincsV2EndToEnd.signLazyG0', 'SlincsV2EndToEnd.verifyBytes',
    'SlincsV2Prob.Capped.slincs128_packed_capped_mu_suf_cma',
}
KAT = 'blincs_v2_kat.json'
B3_KAT = 'lean/Blincs/Spec/blake3_vectors.json'
INTEGRATION = 'lean/Blincs/integration.py'
MANIFEST = 'lean/Blincs/SHA256SUMS'
PINNED = [f'lean/{m}.lean' for m in BASE] + [
    'lean/lean-toolchain', 'blincs_ref.py', KAT, B3_KAT,
    'lean/Blincs/Spec/Transfer.lean', 'lean/Blincs/Spec/Blake3.lean']
# SHA-256 of the sorted manifest rows of the reference inputs, including paths.
PIN = '6ba2f8e8b37b124aff9f25f37c0a15f8d3d70bc3318624233c8a09f009d5903c'
INPUTS = set(PINNED + [f'lean/{m}.lean' for m in MODULES] + [
    'LICENSE-MIT', 'LICENSE-APACHE', 'LICENSE-TGPPL', 'LICENSE-BOSL.txt',
    'lean/Blincs/Spec/BLAKE3-LICENSE-MIT', 'lean/Blincs/Spec/BLAKE3-LICENSE-CC0',
    'lean/Blincs/check.py', INTEGRATION, 'lean/Blincs/README.md'])
TOOLS = ['lean', 'leanexport', 'leanchecker', 'leanchecker-paranoid', 'lean4lean',
         'nanoda_bin', 'con-leche', 'con-ron', 'leanc']


def require(value, message):
    if not value:
        raise RuntimeError(message)


def sha(path):
    h = hashlib.sha256()
    with path.open('rb') as f:
        for chunk in iter(lambda: f.read(1 << 20), b''):
            h.update(chunk)
    return h.hexdigest()


def manifest(directory, names):
    return ''.join(f'{sha(directory / f)}  {f}\n' for f in sorted(names)).encode()


def snapshot(dest):
    # Only these regular files are copied. In particular no project oleans, C or
    # shared libraries can come along for the ride, even in an old build tree.
    for name in sorted(INPUTS | {MANIFEST}):
        src = PROJECT / name
        require(src.is_file() and not src.is_symlink(), f'expected regular file: {name}')
        dst = dest / name
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(src, dst)
    require(sha(dest / MANIFEST) == hashlib.sha256(manifest(dest, INPUTS)).hexdigest(),
            'source manifest mismatch')
    require(hashlib.sha256(manifest(dest, PINNED)).hexdigest() == PIN,
            'the pinned reference sources have changed')
    print(f'PASS exact source snapshot: {len(INPUTS)} files, {len(PINNED)} reference pins', flush=True)


def run(cmd, cwd, *, timeout=45, out=None):
    r = subprocess.run([str(c) for c in cmd], cwd=cwd, stdin=subprocess.DEVNULL,
                       stdout=out if out else subprocess.PIPE, stderr=subprocess.PIPE,
                       timeout=timeout, check=False)
    text = ((r.stdout or b'') + r.stderr).decode('utf-8')
    require(r.returncode == 0, f'{cmd[0]} exited {r.returncode}:\n{text[-3000:]}')
    return text.strip()


def toolchain(src, supplied):
    if supplied is not None:
        folder = supplied.resolve(strict=True)
    else:
        folder = Path(run(['lean', '--print-prefix'], src)) / 'bin'
    require(folder.is_absolute(), 'missing Lean installation')
    for exe in TOOLS:
        require((folder / exe).is_file(), f'{folder / exe} not installed')
    desc = run([folder / 'lean', '--version'], src)
    require(desc.startswith(f'Lean (version {VERSION},') and
            run([folder / 'lean', '--githash'], src) == LEAN, f'unexpected Lean: {desc}')
    print(desc, flush=True)
    return folder, desc


def inspect_source(file):
    source = file.read_text(encoding='utf-8')
    # Additional source lint for this manifest. The kernel and export checks,
    # not this lexical check, determine the proof dependencies.
    clean = re.sub(r'(?s)/-.*?-/', ' ', source)
    clean = re.sub(r'--[^\n]*', '', clean)
    forbidden = re.search(r'\b(?:sorry|admit|sorryAx|native_decide|trustCompiler|axiom|'
                          r'unsafe|partial|implemented_by|extern|opaque|run_tac|run_meta)\b', clean)
    require(not forbidden, f'{file.name}: forbidden token {forbidden}')
    names = re.findall(r'^#print axioms (\S+)$', clean, re.M)
    require(len(names) == len(set(names)), f'duplicate audit request in {file.name}')
    return names


def check_axioms(name, text, expected):
    seen = []
    for line in text.splitlines():
        m = re.fullmatch(r"'(.+)' (?:does not depend on any axioms|depends on axioms: \[([^]]+)\])", line)
        require(m, f'{name}: unexpected compiler output: {line[:240]}')
        seen.append(m[1])
        if m[2]:
            require(set(m[2].split(', ')) <= AXIOMS, f'{name}: {line}')
    require(seen == expected, f'{name}: axiom reports do not match the requested names')


def elaborate(src, obj, tools, results):
    records = []
    audit = []
    for name in MODULES:
        file = src / f'{name}.lean'
        expected = inspect_source(file)
        target = obj / f'{name}.olean'
        target.parent.mkdir(parents=True, exist_ok=True)
        args = [tools / 'lean', '-DwarningAsError=true', '-s', '64000', '-o', target]
        if name in CLI or name in TESTS:
            args.extend(['-c', obj / f'{name}.c'])
        started = time.monotonic()
        text = run([*args, f'{name}.lean'], src, timeout=45)
        check_axioms(name, text, expected)
        records += text.splitlines()
        if name == 'Blincs/Audit':
            audit = expected
        print(f'  {name:<28} {time.monotonic()-started:5.2f}s', flush=True)
    require(len(audit) == 43 and set(ROOTS) <= set(audit), 'missing API checkpoints')
    require(len(records) == 221 + 4 + len(audit), 'unexpected total number of reports')
    (results / 'axioms.txt').write_text('\n'.join(records)+'\n', encoding='utf-8')
    print(f'PASS {len(MODULES)} modules and {len(records)} axiom reports', flush=True)
    return set(audit)


def inspect_export(export, audit):
    """Resolve names in the export rather than grepping for strings.

    Export just four roots. The remaining checkpoints must actually be pulled
    in by the exporter, not handed to it as extra, unrelated roots.
    """
    names = {0: ()}
    kinds = Counter()
    declarations = {}

    def decl(kind, item):
        path = names[item['name']]
        require(path and path not in declarations, f'bad or duplicate declaration: {path}')
        require(not item.get('isUnsafe', False) and item.get('safety', 'safe') == 'safe',
                f'unsafe declaration: {path}')
        if kind == 'opaque':
            require(path[0] not in {'Blincs', 'Blake3', 'Review'} and
                    not ('Blincs' in path or str(path[0]).startswith('Slincs')),
                    f'unexpected project opaque: {path}')
        declarations[path] = kind

    with export.open('rb') as f:
        meta = json.loads(next(f))['meta']
        require(meta['lean'] == {'version': VERSION, 'githash': LEAN} and
                meta['format']['version'] == '3.1.0', 'wrong kernel/export format')
        for line in f:
            row = json.loads(line)
            if 'in' in row:
                i = row['in']
                require(i not in names, 'duplicate name index')
                part = row.get('str') or row['num']
                names[i] = names[part['pre']] + (part.get('str', part.get('i')),)
            elif 'ie' in row or 'il' in row:
                continue  # The kernel replays all expressions and universes.
            else:
                (kind,) = row
                item = row[kind]
                kinds[kind] += 1
                if kind == 'inductive':
                    for key in ('types', 'ctors', 'recs'):
                        for value in item[key]:
                            decl(key, value)
                else:
                    require(kind in {'axiom', 'def', 'opaque', 'thm', 'quot'}, kind)
                    decl(kind, item)
    requested = {tuple(n.split('.')) for n in audit}
    require(all(declarations.get(n) == 'thm' for n in requested), 'missing checkpoint theorem')
    for n in WANTED:
        require(tuple(n.split('.')) in declarations, f'{n} not in proof closure')
    axs = {n for n, kind in declarations.items() if kind == 'axiom'}
    require(axs == {tuple(a.split('.')) for a in AXIOMS}, f'unexpected axiom declarations: {axs}')
    require(kinds['quot'] == 4, 'expected four quotient declarations')
    print(f'PASS proof closure: {len(audit)} checkpoints from {len(ROOTS)} roots, '
          f'{len(declarations)} declarations including inductive members, {len(axs)} axioms', flush=True)
    return len(declarations), kinds


def replay(src, tools, audit, results):
    export = results / 'proof.ndjson'
    with export.open('xb') as out:
        diagnostic = run([tools / 'leanexport', 'Blincs.Audit', '--', *ROOTS], src, out=out)
    require(not diagnostic, diagnostic)
    proof_sha = sha(export)
    decls, kinds = inspect_export(export, audit)
    groups = sum(kinds.values())
    cfg = {'export_file_path': export.name, 'use_stdin': False, 'num_threads': 1,
           'permitted_axioms': sorted(AXIOMS), 'unpermitted_axiom_hard_error': True,
           'nat_extension': True, 'string_extension': True, 'print_success_message': True,
           'pp_to_stdout': True, 'pp_declars': []}
    (results / 'nanoda.json').write_text(json.dumps(cfg, indent=2)+'\n', encoding='utf-8')
    # These programs group inductive and quotient declarations differently.
    # The con-* checkers also report their in-process Lean.Syntax prelude.
    commands = [
        ('leanchecker', ['--from-export', export.name], 'Lean default kernel accepts the solution'),
        ('leanchecker-paranoid', ['--from-export', export.name], 'Lean default kernel accepts the solution'),
        ('lean4lean', ['--import', export.name], f'checked {groups-3} declarations'),
        ('nanoda_bin', ['nanoda.json'], f'Checked {decls} declarations with no errors'),
        *((c, ['--verified', '--jobs=4', export.name], f'{c}: accepted {groups-4} declarations (--verified)')
          for c in ['con-leche', 'con-ron']),
    ]
    log = []
    for exe, args, success in commands:
        message = run([tools / exe, *args], results, timeout=120)
        require(success in message.splitlines(), f'{exe} did not confirm acceptance: {message[-500:]}')
        log.append('$ ' + ' '.join([exe, *args]) + '\n' + message + '\n')
        print(f'PASS {exe}: {success}', flush=True)
    require(sha(export) == proof_sha, 'proof export changed during replay')
    (results / 'replay.txt').write_text('\n'.join(log), encoding='utf-8')
    return {'roots': ROOTS, 'checkpoints': sorted(audit), 'allowed_axioms': sorted(AXIOMS),
            'records': dict(kinds), 'declarations': decls, 'replays': [cmd[0] for cmd in commands]}


def native(src, obj, tools, results, reference, full):
    exe = results / 'blincs'
    vectors = obj / 'check-vectors'
    for modules, target in [(CLI, exe), (TESTS, vectors)]:
        inputs = [obj / f'{name}.c' for name in modules]
        message = run([tools / 'leanc', '-O3', *inputs, '-o', target], obj, timeout=180)
        require(not message, f'unexpected linker output: {message[-500:]}')
    output = run([vectors, src / B3_KAT, src / KAT], obj, timeout=180)
    require(len(output.splitlines()) == 5 and all(l.startswith('PASS ') for l in output.splitlines()),
            f'missing native conformance results: {output}')
    print(output, flush=True)
    cmd = [reference, '-I', '-B', '-S', src / INTEGRATION, exe]
    if full:
        print('Rebuilding the entire top tree in the independent Python reference …', flush=True)
        cmd.append('--full-reference')
    tests = run(cmd, obj, timeout=1800 if full else 180)
    require(tests.endswith('CLI invocations') and
            (not full or 'PASS independent Python full KeyGen' in tests), 'missing CLI test results')
    print(tests, flush=True)
    (results / 'tests.txt').write_text(output+'\n'+tests+'\n', encoding='utf-8')


def build(work, args):
    src, obj, results = (work / name for name in ('source', 'obj', 'results'))
    obj.mkdir(); results.mkdir()
    snapshot(src)
    os.environ.update(TMPDIR=str(work), LEAN_PATH=str(obj), LEAN_NUM_THREADS='4',
                      LEAN_ABORT_ON_PANIC='1')
    tools, desc = toolchain(src / 'lean', args.lean_bin)
    fingerprints = {tool: sha(tools / tool) for tool in TOOLS}
    audit = elaborate(src / 'lean', obj, tools, results)
    report = replay(src / 'lean', tools, audit, results)
    native(src, obj, tools, results, args.python, args.full_reference)
    require(fingerprints == {tool: sha(tools / tool) for tool in TOOLS}, 'tool changed')
    require((src / MANIFEST).read_bytes() == manifest(src, INPUTS), 'source snapshot changed')
    report.update(lean=desc, tool_sha256=fingerprints, sources_sha256=sha(src / MANIFEST),
                  modules=MODULES, reference_sign=args.full_reference,
                  c_sources={m: sha(obj / f'{m}.c') for m in CLI},
                  artifacts={p.name: sha(p) for p in results.iterdir()})
    (results / 'receipt.json').write_text(json.dumps(report, indent=2, sort_keys=True)+'\n', encoding='utf-8')
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path, help='new output directory in a trusted parent')
    parser.add_argument('--lean-bin', type=Path, help='path to the pinned toolchain’s bin directory')
    parser.add_argument('--full-reference', action='store_true',
                        help='also rebuild a fresh top tree and sign in the separate Python implementation')
    parser.add_argument('--python', default=sys.executable,
                        help='Python for integration tests, e.g. pypy3 for faster --full-reference')
    args = parser.parse_args()
    if not __debug__ or sys.version_info < (3, 10) or os.name != 'posix':
        parser.error('use Python >= 3.10 without -O, on a POSIX system')
    os.umask(0o077)
    output = args.output.absolute()
    require(not os.path.lexists(output) and output.parent.is_dir(), 'supply a new output directory')
    scratch = Path.home() / 'tmp'
    scratch.mkdir(mode=0o700, exist_ok=True)
    t = time.monotonic()
    with tempfile.TemporaryDirectory(prefix='blincs-', dir=scratch) as folder:
        results = build(Path(folder), args)
        # Publish nothing before verification and tests. Never reuse an output directory.
        output.mkdir(mode=0o700)
        for artifact in sorted(results.iterdir(), key=lambda f: f.name == 'blincs'):
            target = output / artifact.name
            with artifact.open('rb') as src, target.open('xb') as dst:
                shutil.copyfileobj(src, dst)
            require(sha(target) == sha(artifact), 'artifact copy mismatch')
        (output / 'blincs').chmod(0o700)
    print(f'PASS {time.monotonic()-t:.1f}s; verified source, native tests complete: {output / "blincs"}')


if __name__ == '__main__':
    try:
        main()
    except (OSError, RuntimeError, ValueError, subprocess.TimeoutExpired) as e:
        sys.exit(f'FAIL: {e}')
