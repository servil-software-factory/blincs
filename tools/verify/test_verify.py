"""Completeness & pinning unit tests for BLINCS's Lean 4 verification suite."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import tomllib
import unittest
from unittest.mock import patch

VER = Path(__file__).resolve().parent
ROOT = VER.parents[1]
sys.path.insert(0, str(VER))
import check
import controls
import extract_lib
import run


class TestBlincsVerify(unittest.TestCase):
    def test_runner_matches_checker_pins(self):
        self.assertEqual(run.RUST_COMMIT, check.RUST)
        self.assertEqual(run.LEAN_COMMIT, check.LEAN)
        self.assertEqual(run.AENEAS_TAG, check.AENEAS)

        self.assertEqual(run.RUST_TARGETS, (extract_lib.TARGET,))
        lock = tomllib.loads((ROOT / 'Cargo.lock').read_text())
        core, = [p for p in lock['package'] if p['name'] == 'blake3-servil-core']
        self.assertEqual(core['checksum'], extract_lib.CORE_SHA256)
        self.assertEqual(core['name'] + '-' + core['version'], extract_lib.CORE)
        for archives in run.ARCHIVES.values():
            self.assertEqual(set(archives), {'lean', 'aeneas'})
            for link, sha in archives.values():
                self.assertTrue(link.startswith('https://'))
                self.assertRegex(sha, r'^[0-9a-f]{64}$')

    def test_module_dag_and_static_hygiene(self):
        job_list = check.tasks()
        self.assertEqual(len(job_list), 266)
        check.static_hygiene(job_list)
        built = {VER / d / (m + '.lean') for _, d, m in job_list}
        for d in ('proof', 'base', 'compat'):
            self.assertFalse(set((VER / d).rglob('*.lean')) - built)
        slices = {p.parent.name for p in built if p.name == 'Funs.lean'}
        self.assertEqual(slices, set(extract_lib.ALL))
        self.assertEqual(len(slices), 22)
        self.assertEqual(set(extract_lib.DUAL), {'Intake', 'Barrier', 'Harden'})
        self.assertEqual(set(extract_lib.BIND_PLAN) | extract_lib.BASIC, slices)
        self.assertEqual(len(check.REQUIRED_CHAIN), 36)
        self.assertEqual(len(check.ROOTS), 27)
        self.assertEqual(sum(map(len, check.SAFETY_CHAINS.values())), 25)
        for root in check.ROOTS:
            self.assertIn('#print axioms ' + root, (VER / 'proof/FinalAudit.lean').read_text().splitlines())

    def test_wired_into_ci_and_docs(self):
        ci = (ROOT / '.github/workflows/ci.yml').read_text().split('  verify_lean:', 1)[1]
        for command in ('python3 tools/verify/test_verify.py', 'python3 tools/verify/run.py --jobs 3 --controls'):
            self.assertIn(command, [line.strip() for line in ci.splitlines()])
        readme = (VER / 'README.md').read_text()
        n = len(controls.CONTROLS)
        self.assertIn(f'{n} controls', ci)
        self.assertIn(f'{n} planted Rust faults', readme)
        self.assertIn(f'{check.MODULES} modules', readme)
        self.assertIn(f'{len(check.ROOTS)} theorem roots', readme)
        self.assertIn(f'{len(check.REQUIRED_CHAIN)} required paths', readme)
        self.assertIn(f'{len(extract_lib.ALL)} dev slices', readme)
        self.assertIn(f'{len(extract_lib.DUAL)} release repeats', readme)

    def test_profiles_check_target_and_flags(self):
        target = {'key': extract_lib.TARGET,
                  'value': {'arch': 'AArch64', 'target_pointer_size': 8, 'is_little_endian': True}}
        for release in (True, False):
            flags = dict(ub_checks=not release, overflow_checks=not release, contract_checks=False)
            d = {'target_information': [target], 'runtime_checks': flags}
            extract_lib.check_profile(d, release)
            for flag in flags:
                with self.assertRaises(AssertionError):
                    extract_lib.check_profile(d | {'runtime_checks': flags | {flag: not flags[flag]}}, release)
            for k, v in [('arch', 'X86_64'), ('target_pointer_size', 4), ('is_little_endian', False)]:
                bad = target | {'value': target['value'] | {k: v}}
                with self.assertRaises(AssertionError):
                    extract_lib.check_profile(d | {'target_information': [bad]}, release)
            with self.assertRaises(AssertionError):
                extract_lib.check_profile(d | {'target_information': [target | {'key': 'other'}]}, release)

    def test_dual_profile_drift_rejected_before_binding(self):
        files = {'Funs.lean': 'a', 'Types.lean': 'b', 'FunsExternal_Template.lean': 'c'}
        dev = {'files': files, 'inputs': {'src/lib.rs': 'd'}, 'llbc': 'dev'}
        rel = dev | {'llbc': 'release'}
        extract_lib.check_dual('Harden', dev, rel)
        for key in ('files', 'inputs'):
            for k in dev[key]:
                with self.assertRaises(AssertionError):
                    extract_lib.check_dual('Harden', dev, rel | {key: dev[key] | {k: 'changed'}})
        with self.assertRaises(AssertionError):
            extract_lib.check_dual('Harden', dev | {'files': {}}, rel | {'files': {}})

    def test_controls_match_unique_source_lines_and_cones(self):
        names = set()
        slices = set()
        for name, rel, old, new, sl, mod in controls.CONTROLS:
            self.assertNotIn(name, names)
            names.add(name)
            self.assertIn(sl, extract_lib.ALL)
            self.assertNotEqual(old, new)
            if sl in controls.CORE_SLICES:
                # Bootstrap tests run before Cargo is provisioned. The control
                # itself requires one match in authenticated registry bytes.
                self.assertEqual(rel, {'Office': 'src/throughput.rs', 'Startup': 'src/self_test.rs'}[sl])
            else:
                src = (ROOT / rel).read_text()
                self.assertEqual(src.count(old), 1, f'{name} in {rel}')
            cone = controls.cone_to_target(sl, mod)
            self.assertEqual(cone[-1][2], mod)
            slices.add(sl)
        self.assertEqual(len(names), 13)
        self.assertTrue(controls.CORE_SLICES | set(extract_lib.DUAL) <= slices)

    def test_overlay_clean_siblings_use_full_module_names(self):
        cone = controls.cone_to_target('Selector', 'Select')
        with tempfile.TemporaryDirectory() as temp:
            work = Path(temp)
            overlay = work / 'overlay'
            for prefix in ('Selector', 'BlincsVerify'):
                folder = work / 'lean' / prefix
                folder.mkdir(parents=True)
                for name in ('Types.olean', 'Types.olean.private', 'Funs.olean'):
                    (folder / name).touch()
            controls.seed_siblings(cone, work, overlay)
            copied = {p.relative_to(overlay).as_posix() for p in overlay.rglob('*.olean*')}
            self.assertEqual(copied, {'BlincsVerify/Types.olean', 'BlincsVerify/Types.olean.private'})

    def test_proof_rejection_not_failed_run(self):
        err = 'Guards.lean:43:8: error: unsolved goals'
        lint = 'Guards.lean:21:4: error: This simp argument is unused:'
        self.assertEqual(controls.proof_error(1, lint + '\n' + err, 'Guards'), err)
        self.assertTrue(controls.proof_error(1, '/home/timeout-tests/' + err, 'Guards'))
        for rc in (0, 2, 124, 137, -9):
            self.assertIsNone(controls.proof_error(rc, err, 'Guards'))
        for text in (lint, 'error: unsolved goals', 'Not' + err, 'A.lean:3:4: error: unsolved goals\n' + err,
                     'Guards.lean:31:4: error: unexpected token', 'Select.lean:30:89: error: (deterministic) timeout'):
            self.assertIsNone(controls.proof_error(1, text, 'Guards'))
        for why in ('(kernel) deterministic timeout', 'maximum recursion depth', 'out of memory',
                    'stack overflow', 'unknown identifier', 'unknown constant', 'maximum number of heartbeats',
                    'object file does not exist', 'failed to synthesize', 'interrupted'):
            for message in (why + '\n' + err, err + '\nGuard: ' + why):
                self.assertIsNone(controls.proof_error(1, message, 'Guards'))

    def test_no_optimized_python_or_skip_extract(self):
        for script in ('run.py', 'check.py', 'controls.py'):
            p = subprocess.run([sys.executable, '-I', '-O', '-B', VER / script, '--help'],
                               capture_output=True, text=True, timeout=10)
            self.assertNotEqual(p.returncode, 0)
            self.assertIn('assertions', p.stderr)
        p = subprocess.run([sys.executable, '-I', '-B', VER / 'check.py', '--skip-extract'],
                           capture_output=True, text=True, timeout=10)
        self.assertIn('unrecognized arguments', p.stderr)

    def test_output_must_be_fresh_and_outside_repo(self):
        for script, args in [('run.py', ['--out-dir']), ('check.py', []), ('controls.py', ['old-build'])]:
            p = subprocess.run([sys.executable, '-I', '-B', VER / script, *args, ROOT],
                               capture_output=True, text=True, timeout=10)
            self.assertIn('outside the repository', p.stderr)
        with tempfile.TemporaryDirectory() as temp:
            link = Path(temp) / 'link'
            link.symlink_to(VER, target_is_directory=True)
            with self.assertRaises(ValueError):
                run.outside_repo(link / 'bad')
            p = run.fresh_dir(Path(temp) / 'test', 'ignored')
            (p / 'keep').write_text('retained')
            with self.assertRaises(FileExistsError):
                run.fresh_dir(p, 'ignored')
            self.assertEqual((p / 'keep').read_text(), 'retained')

    def test_controls_need_current_replayed_baseline(self):
        with tempfile.TemporaryDirectory() as temp:
            build = Path(temp) / 'lean_build'
            (build / 'mine').mkdir(parents=True)
            (build / 'mine/FinalAudit.olean').touch()
            info = {'target': extract_lib.TARGET, 'build': {'modules': check.MODULES},
                    'kernel': {'checkers': ['leanchecker', 'leanchecker-paranoid']},
                    'extract': {'slices': extract_lib.ALL}, 'input_sha256': 'stale'}
            (build.parent / 'summary.json').write_text(json.dumps(info))
            with self.assertRaisesRegex(AssertionError, 'out of date'):
                controls.baseline(build)

    def test_controls_runner_invocation(self):
        with tempfile.TemporaryDirectory() as temp, patch.dict(os.environ, {
            'AEB': '/tools/backends/lean', 'LEANBIN': '/bin', 'CARGO_HOME': '/cargo',
        }), patch.object(run.subprocess, 'run') as spawn, patch('builtins.print'):
            root = Path(temp) / 'test'
            run.main(['--use-env-tools', '--jobs', '1', '--out-dir', str(root), '--controls'])
            check_call, controls_call = spawn.call_args_list
            for call, name in [(check_call, 'check.py'), (controls_call, 'controls.py')]:
                command = call.args[0]
                self.assertIn(str(VER / name), command)
                self.assertEqual(command[command.index('--jobs') + 1], '1')
                self.assertTrue(call.kwargs['check'])
            self.assertIn(str(root.resolve() / 'check/lean_build'), controls_call.args[0])

    def test_proof_env_strips_ambient_overrides(self):
        dirty = {
            'PATH': '/usr/bin',
            'RUSTFLAGS': '-C opt-level=0',
            'LEAN_PATH': '/bad',
            'LEAN_SYSROOT': '/bad',
            'CARGO_ENCODED_RUSTFLAGS': '-g',
            'RUSTC_WRAPPER': '/other',
            'CARGO_PROFILE_DEV_OPT_LEVEL': '2',
            'CARGO_TARGET_AARCH64_APPLE_DARWIN_RUSTFLAGS': '-g',
            'HOME': '/tmp/home',
        }
        cleaned = run.proof_env(dirty, Path('/aeneas'), Path('/lean/bin'), Path('/cargo'))
        for bad in set(dirty) - {'PATH', 'HOME'}:
            self.assertNotIn(bad, cleaned)
        self.assertEqual(cleaned['RUSTUP_TOOLCHAIN'], run.RUST_TOOLCHAIN)
        self.assertEqual(cleaned['CARGO_NET_OFFLINE'], 'true')


if __name__ == '__main__':
    unittest.main()
