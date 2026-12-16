"""Completeness & pinning unit tests for BLINCS's Lean 4 verification suite."""
from collections import Counter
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
import mesh_lower
import release_profile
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

    def test_recipient_uses_the_actual_no_default_bodies(self):
        self.assertTrue({'Mesh', 'Relay'} <= set(extract_lib.ALL))
        self.assertEqual(set(extract_lib.BARE), {'Restore', 'Mesh', 'Relay'})
        self.assertEqual(set(extract_lib.SHARED), {'Blincs', 'Rapid', 'Bin'})
        self.assertEqual(extract_lib.PLAN['Mesh'][3], 'few_time::fors_sign_compact')
        self.assertEqual(set(extract_lib.PLAN['Relay'][3].split()), {
            'content::derive_r_x_from_slice', 'SignetId::verify_bytes'})
        self.assertEqual(set(extract_lib.PLAN['Relay'][4].split()), {
            'one_time::verify_wots_layer_with', 'coding::parse_selector'})
        self.assertTrue({'Mesh', 'Relay'} <= set(extract_lib.TEMPLATES))
        self.assertEqual(release_profile.WRAPPING['Mesh'][2:], (14, 2))
        self.assertEqual(release_profile.WRAPPING['Relay'][2:], (29, 21))
        self.assertIn('Rebind.Relay', release_profile.imports('Relay'))

    def test_recipient_exchange_reaches_all_the_receivers_and_the_five_loops(self):
        bare = 'Source.Compact.Bare.'
        self.assertIn(bare + 'exchange', check.ROOTS)
        self.assertIn(bare + 'devValid', check.ROOTS)
        for n in ('checked', 'wrapping'):
            stem = 'Source.Compact.Exits.'
            self.assertIn(stem + n, check.ROOTS)
            self.assertTrue({stem + n + 'In', stem + n + 'Out', stem + 'Program.unroll',
                             stem + 'Code.expand'} <= set(check.SAFETY_CHAINS[stem + n]))
        self.assertTrue({'Source.Compact.carried', 'Source.Compact.Mesh.kept', 'Blincs.verify',
                         bare + 'checked', bare + 'deliver'} <= set(check.SAFETY_CHAINS[bare + 'exchange']))
        targets = set(check.EXECUTIONS[bare + 'Portable'])
        self.assertTrue({'rust_relay.release.SignetId.verify_bytes', 'rust_host.release.SignetId.verify',
                         'blincs_verify.release.SignetId.verify', 'rust_intake.release.pinned_host',
                         'rust_intake.release.pinned_standalone'} <= targets)
        for name in ('0', '0_loop0', '0_loop0_loop0', '0_loop0_loop1', '0_loop0_loop1_loop0'):
            start = 'rust_mesh.release.few_time.fors_sign_compact_loop' + name
            self.assertTrue({start, start + '.body'} <= set(check.EXECUTIONS[bare + 'workers']))
        self.assertIn('rust_office.release.convenience.hash_with', check.EXECUTIONS[bare + 'service'])

    def test_compact_restore_uses_no_default_features_and_checks_cache_internally(self):
        self.assertIn('Restore', extract_lib.PLAN)
        self.assertIn('Restore', release_profile.CALLBACKS)
        self.assertIn('Restore', extract_lib.TEMPLATES)
        package, stem, namespace, roots, cuts = extract_lib.PLAN['Restore']
        self.assertEqual((package, stem, namespace), ('root', 'restore', 'rust_restore'))
        self.assertEqual(set(roots.split()), {'compact::CompactSignet::' + n for n in (
            'try_from_seed_and_id', 'from_seed_and_id', 'id', 'seed', 'imprint_into')})
        self.assertFalse(any(name in cuts for name in ('sign_once', 'ct_eq', 'pack_merkle_pair', 'top_heap_slot')))
        self.assertEqual(release_profile.WRAPPING['Restore'][2:], (29, 5))
        self.assertIn('Rebind.Restore', release_profile.imports('Restore'))

    def test_compact_release_paths_reach_checks_and_the_upper_loop(self):
        auth = 'Source.Compact.'
        entry = 'rust_restore.release.compact.CompactSignet.'
        self.assertIn('rust_restore.compact.CompactSignet.sign_once', check.dev_bodies())
        for call in ('from_seed_and_id', 'id', 'imprint_into'):
            self.assertIn(entry + call, set(check.EXECUTIONS))
        self.assertIn(entry + 'try_from_seed_and_id', check.EXECUTIONS[entry + 'from_seed_and_id'])
        self.assertIn('Source.Digest.eq32', check.EXECUTIONS[entry + 'from_seed_and_id'])
        self.assertIn('rust_restore.release.params.PublicKey.pk_bytes', check.EXECUTIONS[entry + 'id'])
        run = check.EXECUTIONS[entry + 'imprint_into']
        for target in ('sign_from_r_x', 'sign_once', 'sign_once_loop', 'sign_once_loop.body'):
            self.assertIn(entry + target, run)
        for target in ('blincs.release.coding.parse_selector', 'rust_host.release.params.HtCoords.from_j',
                       'rust_host.release.params.t_ht_node', 'rust_restore.release.params.top_heap_slot',
                       'rust_restore.release.one_time.pack_merkle_pair', 'rust_restore.release.params.ct_eq_16'):
            self.assertIn(target, run)
        for root in ('loaded', 'any_root', 'transfer', 'preserve', 'checks', 'slot_set', 'locality',
                     'stable', 'receipt', 'restored', 'linked'):
            self.assertIn(auth + root, check.ROOTS)
        self.assertIn(auth + 'from_host', check.SAFETY_CHAINS[auth + 'transfer'])
        self.assertIn(auth + 'path', check.SAFETY_CHAINS[auth + 'checks'])
        self.assertIn(auth + 'roundtrip', check.SAFETY_CHAINS[auth + 'restored'])
        self.assertIn(auth + 'receipt', check.SAFETY_CHAINS[auth + 'restored'])
        self.assertIn(auth + 'locality', check.SAFETY_CHAINS[auth + 'stable'])
        self.assertTrue({'Blincs.Spec.xof', 'SlincsV2Prob.Sample.halves', 'Blake3.keyed_hash'}
                        <= set(check.SAFETY_CHAINS[auth + 'linked']))

    def test_compact_sender_includes_load_and_receiver_reopens_the_key(self):
        b = 'Source.Compact.Bare.'
        for root in ('receive', 'send'):
            self.assertIn('rust_restore.release.SignetId.from_bytes', check.EXECUTIONS[b + root])
        self.assertIn('rust_relay.release.SignetId.verify_bytes', check.EXECUTIONS[b + 'receive'])
        self.assertTrue({b + 'workers', b + 'service', 'rust_restore.release.compact.CompactSignet.imprint_into',
                         'rust_restore.release.compact.CompactSignet.try_from_seed_and_id'} <= set(check.EXECUTIONS[b + 'send']))
        self.assertIn(b + 'send', check.SAFETY_CHAINS[b + 'rejected'])
        self.assertIn(b + 'exchange', check.SAFETY_CHAINS[b + 'sent'])
        self.assertIn('Source.Hardware.Values.lower', check.SAFETY_CHAINS[b + 'portable_iff'])
        self.assertIn('Source.Profile.End.exchange', check.SAFETY_CHAINS[b + 'hostPacket'])
        self.assertIn(b + 'sameLoad', check.SAFETY_CHAINS[b + 'hostPacket'])

    def test_reject_cfg_drift_in_shared_bodies_and_dependencies(self):
        files = {'Types.lean': 't', 'Funs.lean': 'f', 'FunsExternal_Template.lean': 's'}
        base = {'inputs': {'src/lib.rs': 'a', 'src/one_time.rs': 'b'}, 'files': files}
        extract_lib.same_layer(base, base | {'llbc': 'other capture'})
        for key in ('files', 'inputs'):
            for path in base[key]:
                with self.assertRaises(AssertionError):
                    extract_lib.same_layer(base, base | {key: base[key] | {path: 'changed'}})
            empty = base | {key: {}}
            with self.assertRaises(AssertionError):
                extract_lib.same_layer(empty, empty)

    def test_module_dag_and_static_hygiene(self):
        job_list = check.tasks()
        self.assertEqual(len(job_list), 407)
        check.static_hygiene(job_list)
        generated = {m for _, d, m in job_list if d == check.GENERATED}
        self.assertEqual(generated, {'Rel/' + sl for sl in release_profile.MODULES})
        self.assertEqual(len(generated), 23)
        self.assertEqual(len(release_profile.CALLBACKS), 13)
        self.assertEqual({p.stem for p in (VER / 'proof/Rebind').glob('*.lean')}, release_profile.CALLBACKS)
        self.assertEqual(set(release_profile.MODULES), set(release_profile.WRAPPING) | {'Intake', 'Issue'})
        self.assertEqual({m for _, _, m in job_list if m.startswith('Rel/')}, generated)
        order = [m for _, _, m in job_list]
        for m in generated:
            for name in check.imports(check.GENERATED, m):
                if name != 'Aeneas':
                    self.assertLess(order.index(name.replace('.', '/')), order.index(m))
        built = {VER / d / (m + '.lean') for _, d, m in job_list if d != check.GENERATED}
        for d in ('proof', 'base', 'compat'):
            self.assertFalse(set((VER / d).rglob('*.lean')) - built)
        slices = {p.parent.name for p in built if p.name == 'Funs.lean'}
        self.assertEqual(slices, set(extract_lib.ALL))
        self.assertEqual(len(slices), 29)
        self.assertEqual(extract_lib.DUAL, extract_lib.ALL)
        self.assertEqual(set(extract_lib.GATES), {'Intake', 'Barrier', 'Harden', 'ShortHost', 'QuickVerify',
                                                   'Blockgate', 'Streams', 'Restore'})
        self.assertEqual(slices - set(release_profile.MODULES), {'QuickVerify', 'Barrier', 'Harden', 'ShortHost', 'Blockgate', 'Compare'})
        self.assertEqual({p.parent.name for p in built if p.name == 'Release.lean'}, {'QuickVerify'})
        self.assertEqual(set(extract_lib.BIND_PLAN) | extract_lib.BASIC, slices)
        self.assertEqual(len(check.REQUIRED_CHAIN), 36)
        self.assertEqual(len(check.RELEASE_CHAIN), 69)
        self.assertEqual(len(check.ROOTS), 192)
        self.assertEqual(sum(map(len, check.SAFETY_CHAINS.values())), 420)
        self.assertEqual(sum(map(len, check.EXECUTIONS.values())), 217)
        dev = check.dev_bodies()
        self.assertEqual(len(dev), 828)
        self.assertIn('rust_mesh.few_time.fors_sign_compact', dev)
        self.assertIn('rust_relay.SignetId.verify_bytes', dev)
        self.assertIn('rust_intake.pinned_host', dev)
        self.assertIn('rust_intake.pinned_standalone', dev)
        for call in ('desktop', 'standalone'):
            path = check.EXECUTIONS['Source.Profile.Pin.' + call]
            self.assertIn('rust_compare.blake3_servil_core.Hash.Insts.CoreCmpPartialEqArrayU832.eq', path)
            self.assertIn('Source.Digest.eq32', path)
            self.assertIn('rust_intake.release.pinned_' + ('host' if call == 'desktop' else call), path)
            self.assertTrue(any(name.endswith('.ct_eq_48') for name in path))
            self.assertTrue(any(name.endswith('.ct_eq_16') for name in path))
        self.assertIn('Source.Profile.Checks.lengths', check.SAFETY_CHAINS['Source.Profile.Pin.bound'])
        self.assertIn('Blincs.verify', check.SAFETY_CHAINS['Source.Profile.Pin.decision'])
        self.assertIn('Source.Profile.End.exchange', check.SAFETY_CHAINS['Source.Profile.Pin.exchange'])
        self.assertIn('rust_streams.Signet.imprint_with', dev)
        self.assertIn('rust_streams.SignetId.verify_with', dev)
        self.assertIn('rust_streams.release.content.Sink.push_loop.body', check.EXECUTIONS['Source.Stream.model'])
        self.assertIn('rust_host.release.Signet.sign_from_r_x', check.EXECUTIONS['Source.Stream.issue'])
        self.assertIn('rust_host.release.one_time.verify_core', check.EXECUTIONS['Source.Stream.inspect'])
        self.assertIn('Source.Digest.compared', check.SAFETY_CHAINS['Source.Stream.accepted'])
        self.assertIn('Blake3.keyed_hash', check.SAFETY_CHAINS['Source.Stream.changedBytes'])
        self.assertIn('Blincs.verify', check.SAFETY_CHAINS['Source.Stream.everyReply'])
        self.assertIn('Blincs.sign', check.SAFETY_CHAINS['Source.Stream.exchange'])
        self.assertIn('rust_farms.one_time.sign_hypertree_host', dev)
        self.assertIn('blincs_verify.SignetId.verify', dev)
        self.assertIn('rust_host.Signet.sign_once', dev)
        for root, calls in check.EXECUTIONS.items():
            self.assertNotIn(root, calls)
            self.assertEqual(len(calls), len(set(calls)))
            self.assertFalse(set(calls) & dev)
            self.assertTrue(any('.release.' in c for c in calls))
        self.assertTrue({'Source.Profile.Game.fresh', 'Source.Profile.Office.linked',
                         'Source.Profile.Startup.boot'} <= check.EXECUTIONS.keys())
        self.assertIn('rust_farms.release.one_time.sign_hypertree_host', check.RELEASE_CHAIN)
        self.assertIn('Blincs.Game.euf_bound', check.RELEASE_CHAIN)
        self.assertIn('Source.Profile.Keeps.iterate', check.RELEASE_CHAIN)
        self.assertIn('rust_quick.release.SignetId.verify', check.SAFETY_CHAINS['Source.SingleBlock.roundtrip'])
        self.assertIn('Source.SliceCalls.derive', check.SAFETY_CHAINS['Source.SingleBlock.roundtrip'])
        for root in check.ROOTS:
            self.assertIn('#print axioms ' + root, (VER / 'proof/FinalAudit.lean').read_text().splitlines())

    def test_compilation_respects_imports_and_stops_at_a_failure(self):
        tasks = check.tasks()
        deps = check.prerequisites(tasks)
        self.assertEqual(deps['ProfilePinParts'], {'Rel/Intake', 'MerklePair'})
        self.assertEqual(deps['ProfilePinned'], {'ProfilePinGate', 'ProfileEnd'})
        self.assertIn('Rebind/Intake', deps['Rel/Intake'])
        self.assertIn('Compare/Funs', deps['Intake/FunsExternal'])
        self.assertIn('ProfilePinned', deps['FinalAudit'])
        # Check the release and dev DAG, including the generated imports,
        # without a Lean installation. A failed build cannot unlock a caller.
        for workers in (1, 3):
            completed = set()
            def build(task):
                mod = task[2]
                self.assertTrue(deps[mod] <= completed, mod)
                completed.add(mod)
                return mod
            result = list(check.run_lean_jobs(tasks, workers, build))
            self.assertEqual(len(result), len(tasks))
            self.assertEqual(set(result), set(deps))
            completed.clear()
            def fail(task):
                if task[2] == 'Rel/Intake':
                    raise RuntimeError('bad release')
                return build(task)
            with self.assertRaisesRegex(RuntimeError, 'bad release'):
                list(check.run_lean_jobs(tasks, workers, fail))
            self.assertFalse(completed & {'ProfilePinParts', 'ProfilePinGate', 'ProfilePinned', 'FinalAudit'})
        for bad in (tasks + tasks[:1], [t for t in tasks if t[2] != 'Rel/Intake'], tasks[::-1]):
            with self.assertRaises(AssertionError):
                check.prerequisites(bad)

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
        self.assertIn(f'{sum(map(len, check.SAFETY_CHAINS.values()))} additional safety paths', readme)
        self.assertIn(f'{len(extract_lib.ALL)} dev slices', readme)
        self.assertIn(f'{len(extract_lib.DUAL)} release repeats', readme)
        self.assertIn(f'{len(check.RELEASE_CHAIN)} release paths', readme)
        self.assertIn(f'{sum(map(len, check.EXECUTIONS.values()))} execution paths', readme)
        self.assertIn(f'{len(controls.RELEASE_CONTROLS)} release-only', readme)
        self.assertIn(f'{len(check.dev_bodies())} dev', readme)
        self.assertIn(f'{check.MODULES} Lean modules', ci)
        self.assertIn(f'{n} planted Rust faults', (ROOT / 'QUALITY.md').read_text())

    def test_execution_edges_are_not_proof_edges(self):
        # Synthetic name/expression graph for the path auditor only. A proof
        # of simulation must use dev; an executable root must not call it.
        roots = ['Source.Hardware.deployment', 'Source.Profile.Game.deployment']
        entry = 'Source.Compact.Bare.send'
        oracles = ['Blincs.verify', 'Blake3.keyed_hash', 'Source.Hardware.Values.model']
        names = [*sorted(check.ALLOWED), *roots, 'release', 'dev', 'simulation', entry, *oracles]
        ids = {n: i for i, n in enumerate(names, 1)}
        rows = [{'meta': {'lean': {'version': '4.36.0', 'githash': check.LEAN}, 'format': {'version': '3.1.0'}}}]
        rows.extend({'in': i, 'str': {'pre': 0, 'str': n}} for n, i in ids.items())
        rows.append({'ie': 0, 'sort': {}})
        for i, n in enumerate(('release', 'dev', 'simulation'), 1):
            rows.append({'ie': i, 'const': {'name': ids[n]}})
        rows.extend([{'ie': 4, 'app': {'fn': 1, 'arg': 2}}, {'ie': 5, 'app': {'fn': 1, 'arg': 3}}])
        for n in check.ALLOWED:
            rows.append({'axiom': {'name': ids[n], 'type': 0}})
        for n in (*roots, 'simulation'):
            rows.append({'thm': {'name': ids[n], 'type': 0, 'value': 4}})
        for n in ('release', 'dev', *oracles):
            rows.append({'def': {'name': ids[n], 'type': 0, 'value': 0}})
        with tempfile.TemporaryDirectory() as temp, patch.multiple(
            check, ROOTS=roots, REQUIRED_CHAIN=('dev',), RELEASE_CHAIN=('release', 'dev'), SAFETY_CHAINS={},
            EXECUTIONS={entry: ('release',)}, dev_bodies=lambda: {'dev'},
        ):
            path = Path(temp) / 'graph.ndjson'
            def visit(value):
                decl = {'def': {'name': ids[entry], 'type': 0, 'value': value}}
                path.write_text(''.join(json.dumps(row) + '\n' for row in (*rows, decl)))
                return check.inspect_export(path)
            self.assertEqual(visit(5)['release_code_paths'], {entry: 1})
            with self.assertRaisesRegex(AssertionError, 'unexpected dev functions'):
                visit(4)
            with self.assertRaisesRegex(AssertionError, 'missing dependency'):
                visit(3)  # release reachable only through a theorem
            # Keep the required release path, but smuggle in a result
            # from a proof-side model in a different subexpression.
            for oracle in oracles:
                rows.extend([{'ie': 6, 'const': {'name': ids[oracle]}}, {'ie': 7, 'app': {'fn': 1, 'arg': 6}}])
                with self.assertRaisesRegex(AssertionError, 'reference model'):
                    visit(7)
                del rows[-2:]
            # The negative reachability claim needs every expression form.
            # A future export format must not turn an unknown edge into a leaf.
            for malformed in ({'new': {'arg': 2}}, {'sort': {}, 'const': {'name': ids['dev']}}):
                rows.extend([{'ie': 6, **malformed}, {'ie': 7, 'app': {'fn': 1, 'arg': 6}}])
                with self.assertRaisesRegex(AssertionError, 'expression'):
                    visit(7)
                del rows[-2:]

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
        for sl in set(extract_lib.DUAL) - release_profile.WRAPPING.keys() - {'QuickVerify'}:
            extract_lib.check_dual(sl, dev, rel)
            for key in ('files', 'inputs'):
                for k in dev[key]:
                    with self.assertRaises(AssertionError):
                        extract_lib.check_dual(sl, dev, rel | {key: dev[key] | {k: 'changed'}})
        with self.assertRaises(AssertionError):
            extract_lib.check_dual('Harden', dev | {'files': {}}, rel | {'files': {}})

    def test_wrapping_inventory_and_pin(self):
        pins = release_profile.WRAPPING
        self.assertEqual(len(pins), 21)
        self.assertEqual(sum(ops for _, _, ops, _ in pins.values()), 570)
        self.assertEqual(sum(shifts for _, _, _, shifts in pins.values()), 227)
        for sha, b3, ops, shifts in pins.values():
            self.assertRegex(sha, '^[0-9a-f]{64}$')
            self.assertRegex(b3, '^[0-9a-f]{64}$')
            self.assertNotEqual(sha, b3)
            self.assertTrue(0 <= shifts <= ops)
        d = b'checked'
        r = b'lift (Std.U32.wrapping_shl mask n)'
        dev = {'inputs': {'src/lib.rs': 'rust'}, 'files': {
            'Types.lean': 'a', 'Funs.lean': extract_lib.sha(d), 'FunsExternal_Template.lean': 'b'}}
        def candidate(raw):
            return dev | {'files': dev['files'] | {'Funs.lean': extract_lib.sha(raw)}}
        sha, b3 = extract_lib.sha(r), release_profile.blake3.hash(r).hex()
        with patch.dict(pins, {'Selector': (sha, b3, 1, 1)}):
            extract_lib.check_dual('Selector', dev, candidate(r), bodies=(d, r))
            for raw in (r.replace(b'n)', b'm)'), r.replace(b'shl', b'shr'), d):
                with self.assertRaisesRegex(AssertionError, 'unreviewed'):
                    extract_lib.check_dual('Selector', dev, candidate(raw), bodies=(d, raw))
            for field in dev['files']:
                bad = candidate(r)
                bad['files'][field] = 'other'
                with self.assertRaises(AssertionError):
                    extract_lib.check_dual('Selector', dev, bad, bodies=(d, r))
            with self.assertRaises(AssertionError):
                extract_lib.check_dual('Selector', dev, candidate(r))
            with self.assertRaises(AssertionError):
                release_profile.audit('Selector', r, r)
            for pin in ((sha, b3, 0, 1), (sha, b3, 1, 0), (sha, b3, 2, 1), (sha, 'other', 1, 1), ('other', b3, 1, 1)):
                pins['Selector'] = pin
                with self.assertRaises(AssertionError):
                    release_profile.audit('Selector', d, r)
            with self.assertRaisesRegex(AssertionError, 'unexpected wrapping'):
                release_profile.inventory(b'Std.U64.wrapping_new')

    def test_stream_bindings_preserve_feed_sites_and_real_release_arithmetic(self):
        folder = extract_lib.proof_dir('Streams')
        bound = (folder / 'Funs.lean').read_bytes()
        typed = 'let (primary1, recheck1) := show State × State from'.encode()
        raw = bound.replace(typed, b'let (primary1, recheck1) :=')
        raw = raw.replace(b'FeedMut', b'core.ops.function.FnMut').replace(b'FeedFn', b'core.ops.function.Fn')
        raw = raw.replace(b'variable [svc : Calls]\n', b'').replace(b'response', b'randomness')
        self.assertEqual(extract_lib.bind_slice_bytes('Streams', 'Funs.lean', raw), bound)
        edited = extract_lib.bind_feeders(raw)
        self.assertEqual(edited.count(b'FeedMut'), 3)
        self.assertEqual(edited.count(b'FeedFn'), 7)
        self.assertEqual(edited.count(b'core.ops.function.FnOnce'), raw.count(b'core.ops.function.FnOnce'))
        self.assertEqual(edited.count(typed), 1)
        for wrong in (edited, raw.replace(b'.call produce sink', b'.call produce other'),
                      raw.replace(b'_, sink1, call_mut_back', b'_, sink1, _'),
                      raw.replace(b'res, sink1, call_back', b'res, _, call_back'),
                      raw.replace(b'core.ops.function.FnMut', b'core.ops.function.Fn', 1),
                      raw.replace(b'let (primary1, recheck1)', b'let (recheck1, primary1)'),
                      raw + b'core.ops.function.Fn T', raw + b'FeedMut'):
            with self.assertRaises(AssertionError):
                extract_lib.bind_feeders(wrong)
        # Test the delta checker, not a replacement used to build the proof.
        rel = raw.replace(b'params.WIRE_SALT_OFF + params.SALT_LEN',
                          b'lift (Std.Usize.wrapping_add params.WIRE_SALT_OFF params.SALT_LEN)')
        release_profile.audit('Streams', raw, rel)
        for old in (b'.call produce sink', b'params.SALT_LEN', b'len1 != recheck.total_bytes'):
            self.assertIn(old, raw)
            with self.assertRaises(AssertionError):
                release_profile.audit('Streams', raw.replace(old, b'bad'), rel)

    def test_recipient_binders_preserve_storage_and_distinct_dispatch(self):
        host = (extract_lib.proof_dir('Host') / 'Types.lean').read_bytes()
        relay = (extract_lib.proof_dir('Relay') / 'Types.lean').read_bytes()
        self.assertNotIn(b'| Bulk', relay)
        raw = relay
        for field in ('coding.Selector', 'params.SecretKey', 'engine.HashEngine', 'params.PublicKey',
                      'SignetId', 'params.HtCoords', 'one_time.WotsVerifyScratch'):
            name = field.encode()
            block, = [s for s in host.split(b'\n\n') if b'\nstructure ' + name + b' where\n' in s]
            alias = block.split(b'\nstructure ')[0] + b'\nabbrev ' + name + b' := rust_host.' + name
            self.assertEqual(raw.count(alias), 1)
            raw = raw.replace(alias, block)
        self.assertEqual(extract_lib.bind_relay_types(raw, host), relay)
        for bad in (relay, raw.replace(b'bytes :', b'other :', 1), raw.replace(b'| OnCore', b'| Bulk'),
                    raw + b'\n\nstructure Added where\n  extra : Unit'):
            self.assertNotEqual(raw, bad)
            with self.assertRaises(AssertionError):
                extract_lib.bind_relay_types(bad, host)
        body = (extract_lib.proof_dir('Mesh') / 'Funs.lean').read_bytes()
        table = body.replace(b'rust_cache.', b'')
        self.assertEqual(extract_lib.bind_mesh_iterator(table), body)
        self.assertEqual(body.count(b'rust_cache.'), 4)
        for bad in (body, table.replace(b'IteratorEnumerate.next', b'IteratorEnumerate.other'),
                    table.replace(b'core.slice.iter.IterMut.', b'core.slice.iter.Iter.')):
            with self.assertRaises(AssertionError):
                extract_lib.bind_mesh_iterator(bad)

    def test_fors_loan_end_restoration_needs_both_exits(self):
        # Isolate the move and inverse once the extractor has established
        # a unique loop, slot and two breaks. Try two agreeing wrong ends,
        # not just one missing instruction or the wrong label.
        def trial(damage):
            dead = {'id': 44, 'kind': {'StorageDead': 127}, 'span': 17}
            parent = ['loop', dead.copy(), *['cleanup'] * 10]
            left, right = [['step', 'break'], ['store', 'break']]
            inner = [dead | {'id': 12}, 'next', 'again']
            loc = (parent, 0, inner, (left, right), {})
            with patch.object(mesh_lower, 'focus', return_value=loc), \
                 patch.object(mesh_lower, 'loan', return_value=(127, 90, 44)):
                mesh_lower.move(None)
                self.assertEqual([a[-2] for a in (left, right)], [dead | {'id': 91}, dead | {'id': 92}])
                damage(left, right)
                mesh_lower.restore(None, 127, 90, 44)
            self.assertEqual((parent[1], left, right), (dead, ['step', 'break'], ['store', 'break']))
        trial(lambda *_: None)
        for pos, key, value in [(0, 'id', 92), (1, 'span', 18), (0, 'kind', {'StorageDead': 126}),
                                (1, 'kind', {'StorageLive': 127})]:
            with self.assertRaises(AssertionError):
                trial(lambda *arms: arms[pos][-2].update({key: value}))
        for change in ({'span': 0}, {'kind': {'StorageDead': 126}}):
            with self.assertRaises(AssertionError):
                trial(lambda *arms: [arm[-2].update(change) for arm in arms])
        with self.assertRaises(AssertionError):
            json.loads('{"id": 4, "id": 5}', object_pairs_hook=mesh_lower.unique)

    def test_external_template_changes_are_not_silent(self):
        self.assertEqual(set(extract_lib.TEMPLATES), {'Streams', 'Intake', 'Restore', 'Mesh', 'Relay'})
        for sl, entries in extract_lib.TEMPLATES.items():
            with self.subTest(sl=sl), tempfile.TemporaryDirectory() as temp:
                root = Path(temp)
                pins = {}
                for name in entries:
                    (root / name).write_bytes(name.encode())
                    pins[name] = (extract_lib.sha(name.encode()), release_profile.blake3.hash(name.encode()).hex())
                expected = {'FunsExternal_Template.lean'}
                if sl != 'Intake':
                    expected.add('TypesExternal_Template.lean')
                self.assertEqual(set(pins), expected)
                with patch.dict(extract_lib.TEMPLATES, {sl: pins}):
                    extract_lib.signatures(sl, root)
                    for name in pins:
                        (root / name).write_bytes(b'changed')
                        with self.assertRaises(AssertionError):
                            extract_lib.signatures(sl, root)
                        (root / name).write_bytes(name.encode())
                    (root / 'Other_Template.lean').touch()
                    with self.assertRaises(AssertionError):
                        extract_lib.signatures(sl, root)

    def test_pinned_callers_and_kat_identity(self):
        src = (VER / 'clients.rs').read_text()
        roots, cuts, includes = extract_lib.LOWER_PLANS['Intake']
        self.assertFalse(cuts)
        for name in ('pinned_host', 'pinned_standalone'):
            self.assertIn(name, roots)
            self.assertEqual(src.count('pub fn ' + name + '('), 1)
        for namespace in ('blincs::params', 'blincs_verify'):
            self.assertTrue({namespace + '::' + n for n in ('N', 'ct_eq_16', 'ct_eq_48')} <= set(includes))
        data = (ROOT / 'test_vectors/blincs_v2_kat.json').read_bytes()
        self.assertEqual((extract_lib.sha(data), release_profile.blake3.hash(data).hex()), extract_lib.KAT)
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            (root / 'test_vectors').mkdir()
            (root / 'test_vectors/blincs_v2_kat.json').write_bytes(data + b' ')
            with self.assertRaisesRegex(AssertionError, 'review public vectors'):
                extract_lib.client_examples(root, root, {})

    def test_intake_links_require_same_source_and_a_body(self):
        call = {'is_opaque': True, 'lean_file': 'FunsExternal_Template.lean', 'rust_name': 'key::verify',
                'source': {'file': '/desktop/src/lib.rs', 'begin_line': 37, 'end_line': 37}}
        body = {'is_opaque': False, 'lean_file': 'Funs.lean', 'rust_name': 'key::verify',
                'source': {'file': 'src/lib.rs', 'begin_line': 37, 'end_line': 46}}
        extract_lib.match_client_call(call, body, '/desktop/src/lib.rs')
        other = call | {'source': call['source'] | {'file': '/cargo/lib.rs'}}
        extract_lib.match_client_call(other, body | {'source': other['source']}, '/cargo/lib.rs')
        extract_lib.match_client_call(other, body, '/cargo/lib.rs', local='src/lib.rs')
        with self.assertRaises(AssertionError):
            extract_lib.match_client_call(other, body, '/cargo/lib.rs', local='src/other.rs')
        for wrong in (body | {'is_opaque': True}, body | {'lean_file': 'Other.lean'},
                      body | {'rust_name': 'other::verify'}, body | {'source': body['source'] | {'begin_line': 38}},
                      body | {'source': body['source'] | {'file': 'src/old.rs'}}):
            with self.assertRaises(AssertionError):
                extract_lib.match_client_call(call, wrong, '/desktop/src/lib.rs')
        for wrong in (other, call | {'is_opaque': False}, call | {'lean_file': 'Funs.lean'}):
            with self.assertRaises(AssertionError):
                extract_lib.match_client_call(wrong, body, '/desktop/src/lib.rs')

    def test_staged_consumer_uses_the_workspace_registry_packages(self):
        lock = (ROOT / 'Cargo.lock').read_text()
        # A temporary client drops dev dependencies and adds a local package.
        # Registry identity must not change in the process.
        consumer = lock.split('[metadata]')[0].replace(' "blincs-verify",\n', '') + '''
[[package]]
name = "consumer"
version = "0.0.0"
dependencies = ["blake3-servil-core", "blincs", "blincs-verify"]
'''
        with tempfile.TemporaryDirectory() as temp:
            app = Path(temp)
            (app / 'Cargo.lock').write_text(consumer)
            extract_lib.check_consumer_lock(ROOT, app)
            for wrong in (consumer.replace(extract_lib.CORE_SHA256, '1' * 64),
                          consumer.replace('0.20.0+', '0.20.1+', 1),
                          consumer.replace('registry+', 'git+', 1),
                          consumer + consumer.split('version = 4')[1]):
                (app / 'Cargo.lock').write_text(wrong)
                with self.assertRaises(AssertionError):
                    extract_lib.check_consumer_lock(ROOT, app)

    def test_host_and_compact_features_are_distinct(self):
        # The verifier tests run before Cargo or the proof toolchain is provisioned.
        with tempfile.TemporaryDirectory() as temp, patch.object(extract_lib.sp, 'run'), \
             patch.object(extract_lib, 'check_consumer_lock'):
            app = extract_lib.stage_consumer(ROOT, Path(temp), {})
            manifest = tomllib.loads((app / 'Cargo.toml').read_text())
        self.assertFalse(manifest['dependencies']['blincs'].get('default-features', True))
        self.assertEqual(manifest['features']['default'], ['blincs/default'])
        meta = {'packages': [{'name': 'blincs', 'id': 'a'}, {'name': 'consumer', 'id': 'b'}],
                'resolve': {'nodes': [{'id': 'a', 'features': []}, {'id': 'b', 'features': []}]}}
        extract_lib.check_features(meta, compact=True)
        for both in (['std'], ['glitch-hardening'], ['default', 'std']):
            meta['resolve']['nodes'][0]['features'] = both
            with self.assertRaises(AssertionError):
                extract_lib.check_features(meta, compact=True)
        extract_lib.check_features(meta, compact=False)
        meta['resolve']['nodes'][0]['features'] = []
        with self.assertRaises(AssertionError):
            extract_lib.check_features(meta, compact=False)

    def test_only_shift_counts_get_converted(self):
        raw = (b'lift (Std.U64.wrapping_shl 1#u64 54#i32)\n'
               b'lift (Std.Usize.wrapping_shr x i)\n'
               b'lift (Std.U32.wrapping_shr x 8#usize)\n'
               b'lift (Std.Usize.wrapping_add t 1#usize)')
        adjusted = release_profile.counts(raw)
        self.assertEqual(adjusted, b'lift (Std.U64.wrapping_shl 1#u64 (IScalar.hcast .U32 54#i32))\n'
                         b'lift (Std.Usize.wrapping_shr x (UScalar.cast .U32 i))\n'
                         b'lift (Std.U32.wrapping_shr x (UScalar.cast .U32 8#usize))\n'
                         b'lift (Std.Usize.wrapping_add t 1#usize)')
        for bad in (adjusted, raw.replace(b'8#usize', b'(inc i)'), raw.replace(b' x i)', b' (f x) i)')):
            with self.assertRaisesRegex(AssertionError, 'shift arguments'):
                release_profile.counts(bad)

    def test_scope_release_and_import_correct_callee(self):
        raw = (b'module\npublic import Aeneas\npublic import Active.Types\npublic import Active.FunsExternal\n'
               b'@[expose] public section\nnamespace rust_active\ndef a := b\nend rust_active\n')
        scoped = release_profile.bind('Active', raw)
        self.assertEqual(scoped, raw.replace(b'rust_active', b'rust_active.release').replace(
            b'@[expose]', b'public import Rebind.Active\n@[expose]'))
        for bad in (scoped, raw.replace(b'Active.Types', b'Active.Funs'), raw + raw):
            with self.assertRaises((AssertionError, ValueError)):
                release_profile.bind('Active', bad)

    def test_clean_generated_receipt_and_release_overlay(self):
        raw = (b'module\npublic import Aeneas\npublic import Selector.Types\npublic import Selector.FunsExternal\n'
               b'@[expose] public section\nnamespace selector\n/- line 1 -/\n'
               b'def a := lift (Std.U32.wrapping_shr x n)\nend selector\n')
        bound = release_profile.bind('Selector', raw)
        with tempfile.TemporaryDirectory() as temp, patch.dict(release_profile.WRAPPING, {
            'Selector': (extract_lib.sha(raw), release_profile.blake3.hash(raw).hex(), 1, 1),
        }):
            work = Path(temp)
            build = work / 'lean_build'
            release = work / 'release/Selector'
            def write(folder, body):
                folder.mkdir(parents=True)
                (folder / 'Funs.lean').write_bytes(body)
                (folder / 'Types.lean').write_bytes(b'types')
                (folder / 'FunsExternal_Template.lean').write_bytes(b'external')
                return {'files': {p.name: check.digest(p) for p in folder.iterdir()}, 'inputs': {'s': 'h'}}
            dev = write(work / 'slices/Selector', b'checked')
            other = write(release, raw)
            gen = work / check.GENERATED
            other['bound_sha256'] = release_profile.write(gen, 'Selector', bound)
            other.update(wrapping_sites=1, wrapping_shifts=1, bound_blake3=release_profile.blake3.hash(bound).hex(),
                         functions_blake3=release_profile.blake3.hash(raw).hex())
            pair = dev | {'release': other}
            controls.verify_generated(work, 'Selector', pair)
            # A matching local summary does not replace the independent
            # template pins checked at extraction time.
            wrong = {'FunsExternal_Template.lean': ('stale', 'stale')}
            with patch.dict(extract_lib.TEMPLATES, {'Selector': wrong}):
                with self.assertRaisesRegex(AssertionError, 'review Selector/'):
                    controls.verify_generated(work, 'Selector', pair)
            for key in ('functions_blake3', 'bound_blake3', 'bound_sha256', 'wrapping_shifts', 'wrapping_sites'):
                with self.assertRaises(AssertionError):
                    controls.verify_generated(work, 'Selector', dev | {'release': other | {key: 'stale'}})
            with self.assertRaises(FileExistsError):
                release_profile.write(gen, 'Selector', bound)
            changed, overlay = work / 'mutated', work / 'overlay'
            write(changed, raw.replace(b'line 1', b'line 2'))
            with self.assertRaisesRegex(AssertionError, 'unchanged raw'):
                controls.bind_release_control('Selector', build, changed, overlay)
            (changed / 'Funs.lean').write_bytes(raw.replace(b'shr', b'add'))
            with self.assertRaisesRegex(AssertionError, 'arithmetic inventory'):
                controls.bind_release_control('Selector', build, changed, overlay)
            (changed / 'Funs.lean').write_bytes(raw.replace(b'shr', b'shl'))
            for name in ('Types.lean', 'FunsExternal_Template.lean'):
                (changed / name).write_bytes(b'wrong')
                with self.assertRaisesRegex(AssertionError, 'signature or template'):
                    controls.bind_release_control('Selector', build, changed, overlay)
                (changed / name).write_bytes((release / name).read_bytes())
            controls.bind_release_control('Selector', build, changed, overlay)
            self.assertEqual((overlay / 'Rel/Selector.lean').read_bytes(), bound.replace(b'shr', b'shl'))
            (gen / 'Rel/Selector.lean').write_bytes(b'stale')
            with self.assertRaises(AssertionError):
                controls.verify_generated(work, 'Selector', pair)

    def test_both_standalone_bodies_survive_binding(self):
        folder = extract_lib.proof_dir('QuickVerify')
        d = (folder / 'Funs.lean').read_bytes()
        r = (folder / 'Release.lean').read_bytes()
        binder = b'variable [ops : Calls]\n'
        raw_d = d.replace(binder, b'')
        raw_r = r.replace(binder, b'').replace(b'rust_quick.release', b'rust_quick')
        self.assertEqual(extract_lib.bind_slice_bytes('QuickVerify', 'Funs.lean', raw_d), d)
        self.assertEqual(extract_lib.bind_slice_bytes('QuickVerify', 'Release.lean', raw_r), r)
        self.assertNotIn(b'wrapping_add', d)
        self.assertEqual(r.count(b'Std.Usize.wrapping_add'), 1)

        def meta(body):
            return {'inputs': {'src/lib.rs': 'x'}, 'files': {'Types.lean': 'a', 'Funs.lean': extract_lib.sha(body)}}

        dev = meta(raw_d)
        release = meta(raw_r)
        extract_lib.check_dual('QuickVerify', dev, release, bodies=(raw_d, raw_r))
        for bad in (raw_d, raw_r + b' ', raw_r.replace(b'WIRE_SALT_OFF SALT_LEN', b'SALT_LEN SALT_LEN')):
            with self.assertRaises(AssertionError):
                extract_lib.check_dual('QuickVerify', dev, meta(bad), bodies=(raw_d, bad))
        for bad in (dev, meta(raw_r + b' '), release | {'inputs': {}},
                    release | {'files': release['files'] | {'Types.lean': 'b'}}):
            with self.assertRaises(AssertionError):
                extract_lib.check_dual('QuickVerify', dev, bad, bodies=(raw_d, raw_r))
        with self.assertRaises(AssertionError):
            extract_lib.check_dual('QuickVerify', dev, release)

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
                paths = {'Office': 'src/throughput.rs', 'Blockgate': 'src/throughput.rs', 'Startup': 'src/self_test.rs'}
                self.assertEqual(rel, paths[sl])
            else:
                src = (ROOT / rel).read_text()
                self.assertEqual(src.count(old), 1, f'{name} in {rel}')
            cone = controls.cone_to_target(sl, mod)
            self.assertEqual(cone[-1][2], mod)
            if sl == 'QuickVerify':
                self.assertTrue({'QuickVerify/Release', 'QuickVerify/Funs'} <= {m for _, _, m in cone})
            slices.add(sl)
        self.assertEqual(len(names), 84)
        self.assertEqual(slices, set(extract_lib.ALL) - {'Compare'})
        self.assertEqual({c[4] for c in controls.RELEASE_CONTROLS}, set(release_profile.MODULES))
        self.assertEqual(len(controls.RELEASE_CONTROLS), 67)
        self.assertEqual(Counter(c[4] for c in controls.RECIPIENT_CONTROLS),
                         {'Mesh': 2, 'Relay': 4, 'Restore': 1})
        self.assertEqual(Counter(c[5] for c in controls.RESTORE_CONTROLS),
                         {'RestoreKey': 3, 'RestoreGate': 2, 'RestoreWrap': 8})
        self.assertEqual({c[4] for c in controls.RESTORE_CONTROLS}, {'Restore'})
        self.assertEqual(len(controls.PIN_CONTROLS), 10)
        self.assertEqual(Counter(c[1] for c in controls.PIN_CONTROLS),
                         {'src/params.rs': 3, 'src/lib.rs': 1, 'crates/blincs-verify/src/lib.rs': 4,
                          'tools/verify/clients.rs': 2})
        self.assertEqual(len(controls.STREAM_CONTROLS), 14)
        self.assertEqual(Counter(controls.control_profile(sl, mod) for *_, sl, mod in controls.BASE_CONTROLS),
                         {'dev': 10, 'release': 6, 'dev+release': 1})

    def test_profile_controls_rebuild_release_not_dev(self):
        for *_, sl, mod in controls.RELEASE_CONTROLS:
            self.assertEqual(controls.control_profile(sl, mod), 'release')
            path = controls.cone_to_target(sl, mod)
            self.assertEqual(path[0], ('mine', check.GENERATED, 'Rel/' + sl))
            prefix = {'Streams': 'Stream', 'Restore': 'Restore', 'Mesh': 'Mesh', 'Relay': 'Relay'}.get(sl, 'Profile')
            self.assertTrue(mod.startswith(prefix))
            self.assertTrue(all(m.startswith((prefix, 'Rel/', 'Rebind/')) for _, _, m in path))
        with self.assertRaises(AssertionError):
            controls.cone_to_target('Farms', 'ProfileSelector')
        self.assertIn('Rebind/Digits', [m for _, _, m in controls.cone_to_target('Proofmasks', 'ProfileDigits')])
        self.assertEqual(controls.control_profile('Selector', 'Select'), 'dev')
        self.assertEqual(controls.control_profile('Intake', 'Guards'), 'release')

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
        for text in (lint, 'Guards.lean:43:8: error: `simp` made no progress',
                     'error: unsolved goals', 'Not' + err, 'A.lean:3:4: error: unsolved goals\n' + err,
                     'Guards.lean:31:4: error: unexpected token', 'Select.lean:30:89: error: (deterministic) timeout'):
            self.assertIsNone(controls.proof_error(1, text, 'Guards'))
        for why in ('(kernel) deterministic timeout', 'maximum recursion depth', 'out of memory',
                    'stack overflow', 'unknown identifier', 'unknown constant', 'maximum number of heartbeats',
                    'object file does not exist', 'failed to synthesize', 'interrupted'):
            for message in (why + '\n' + err, err + '\nGuard: ' + why):
                self.assertIsNone(controls.proof_error(1, message, 'Guards'))

    def test_mixed_or_unlocated_diagnostics_are_not_evidence(self):
        err = 'QuickRoute.lean:71:3: error: unsolved goals'
        for other in ('error: interrupted', 'lean: error: command failed', 'error(kernel): bad input',
                      'Other.lean:1:1: error: unsolved goals', 'QuickRoute.lean:2:7: error: unexpected token',
                      'QuickRoute.lean:2:8: error(lean.unknown): some new diagnostic',
                      'QuickRoute.lean:5:1: error: Tactic `simp` failed: maximum number of steps exceeded',
                      'QuickRoute.lean:3:1: error: Tactic `apply` failed: deep recursion'):
            for pair in ((err, other), (other, err)):
                self.assertIsNone(controls.proof_error(1, '\n'.join(pair), 'QuickRoute'))

    def test_all_transfer_controls_need_disputed_operands(self):
        self.assertEqual(set(controls.GOALS), {c[0] for c in controls.RELEASE_CONTROLS})
        err = 'ProfileForest.lean:57:6: error: Type mismatch'
        target = 'Keeps (lift (i ^^^ 1#usize)) (lift (i ^^^ 2#usize))'
        log = err + '\nhas type\n  Keeps a a\nbut is expected to have type\n  ' + target
        controls.require_goal('forest_wrong_sibling', err, log)
        with self.assertRaises(AssertionError):
            controls.require_goal('forest_wrong_sibling', err, log.replace('2#usize', '1#usize'))
        with self.assertRaises(AssertionError):
            controls.require_goal('forest_wrong_sibling', err, log + '\n' + err)
        goal = 'ProfileDigits.lean:22:4: error: unsolved goals'
        yes = '27#i32 = 28#i32'
        controls.require_goal('wrong_rank_window', goal, goal + '\n⊢ ' + yes)
        for no in (yes + '\n⊢ True', '⊢ True\n\ncase next\n⊢ ' + yes, '⊢ 28#i32 = 28#i32'):
            with self.assertRaises(AssertionError):
                controls.require_goal('wrong_rank_window', goal, goal + '\n' + no)

    def test_restore_controls_require_sides_and_distinct_operands(self):
        for name, _, _, _, _, module in controls.RESTORE_CONTROLS:
            with self.subTest(name=name):
                hdr = f'{module}.lean:1:1: error: '
                parts = controls.GOALS[name]
                if module == 'RestoreWrap':
                    line = hdr + 'Type mismatch'
                    goal, = parts
                    args = ['v✝', 'v✝⁹', 'v✝⁴', 'v✝³¹', 'v✝¹']
                    for i, var in enumerate(args):
                        goal = goal.replace(f'v#{i}', var)
                    self.assertIn('v✝', goal)
                    prefix = line + '\n  e\nhas type\n  Keeps a a\nbut is expected to have type\n  '
                    ok = prefix + goal
                    wrong = [prefix + 'other ' + goal, prefix + goal + ' extra',
                             prefix + 'True\n\nHint: ' + goal, line + '\n' + goal + '\nbut is expected to have type\n  True']
                    if args[1] in goal:
                        wrong.append(prefix + goal.replace(args[1], args[0]))
                else:
                    line = hdr + 'unsolved goals'
                    lhs, rhs = parts
                    ctx = ('hit : d.call read 1#usize = ok other\nbad : other ≠ s.pk.root\n'
                           if name == 'flash_c1' else '')
                    prefix = line + '\n' + ctx + '⊢ '
                    ok = f'{prefix}(do {lhs}) = {rhs}'
                    wrong = [f'{prefix}(do {rhs}) = {lhs}', f'{prefix}(do other) = {rhs}',
                             f'{prefix}(do {lhs}) = other{rhs}', ok + '\n⊢ True',
                             ok.replace('⊢ ', '⊢ True\nHint: ')]
                    if ctx:
                        wrong.extend([ok.replace(ctx, ''), ok.replace('1#usize', '0#usize')])
                controls.require_goal(name, line, ok)
                for bad in wrong + [ok + '\n' + ok, hdr + '`simp` made no progress']:
                    with self.assertRaises(AssertionError, msg=bad):
                        controls.require_goal(name, line, bad)

    def test_recipient_type_controls_distinguish_both_operands(self):
        line = 'MeshInvariant.lean:1:2: error: Application type mismatch: The argument'
        offset = 'b.wrapping_add ((Usize.wrapping_add 1#usize h).wrapping_mul params.N)'
        for name, first, second in (
            ('mesh_first', '32 ≤ ↑b', '32 ≤ ↑(b &&& 31#usize)'),
            ('mesh_stack', f'32 ≤ ↑({offset})', f'32 ≤ ↑({offset} &&& 255#usize)'),
            ('bare_hedge', 'release.params.PublicKey.derive_k_msg pk o = ok k',
             'release.params.PublicKey.derive_k_msg pk w✝¹ = ok k'),
        ):
            prefix = line + '\n  proof\nhas type\n  '
            tail = '\nin the application\n  f proof'
            good = prefix + first + '\nbut is expected to have type\n  ' + second + tail
            controls.require_goal(name, line, good)
            for wrong in (good.replace(first, 'True'), good.replace(second, first),
                          good.replace(second, second + ' ∧ False'), good.replace(tail, ''),
                          good.replace('proof', '⊢ True'), good.replace('has type', 'proof')):
                with self.assertRaises(AssertionError):
                    controls.require_goal(name, line, wrong)
        line = 'RestoreWrap.lean:1:2: error: Type mismatch'
        text = line + '\n  p\nhas type\n  Keeps a a\nbut is expected to have type\n  Keeps (lift r.to_slice) (lift x.to_slice)'
        controls.require_goal('bare_salt', line, text)
        for wrong in (text.replace('x.to_slice', 'r.to_slice'), text.replace('  p\n', '  p\n⊢ True\n')):
            with self.assertRaises(AssertionError):
                controls.require_goal('bare_salt', line, wrong)

    def test_recipient_result_requires_the_wrong_counter_at_the_actual_call(self):
        line = 'RelayCheck.lean:1:2: error: unsolved goals'
        compare = 'release.one_time.verify_core { hasher := pk.p } pk.root x y'
        passed = 'pass : ' + compare + ' = ok true\n'
        call = 'release.engine.HashEngine.compress_at { hasher := pk.p } d.to_slice '
        ctx = passed + 'km : release.params.t_k_msg = ok w✝²\nfin : release.params.t_h_msg_fin = ok w✝\n'
        ctx += 'finalized : ' + call + 'w✝ = ok x\n'
        ok = 'ok (core.result.Result.Ok ())'
        err = 'ok (core.result.Result.Err ())'
        body = '(do let x ← ' + call + 'w✝² let b ← ' + compare + ' if b = true then ' + ok + ' else ' + err + ') = ' + ok
        output = line + '\n' + ctx + '⊢ ' + body
        controls.require_goal('bare_domain', line, output)
        for wrong in (output.replace('w✝²', 'w✝'), output.replace(body, body.replace('w✝²', 'w✝')),
                      output.replace('finalized :', 'other :'), output.replace('t_k_msg', 't_h_msg_fin'),
                      output.replace(passed, ''), output.replace('⊢', '⊢ False\nHint:')):
            with self.assertRaises(AssertionError):
                controls.require_goal('bare_domain', line, wrong)
        for name, context, before, after in [
            ('bare_decision', passed, err, ok),
            ('bare_message', '', '(do blincs_verify.Engine.init let s ← lift (Array.to_slice p) blincs_verify.Engine.hash p s)',
             'do blincs_verify.Engine.init blincs_verify.Engine.hash p m'),
        ]:
            goal = line + '\n' + context + '⊢ ' + before + ' = ' + after
            controls.require_goal(name, line, goal)
            for wrong in (goal.replace(before, after), goal + '\n⊢ True', goal.replace('⊢', '⊢ True\nHint:')):
                with self.assertRaises(AssertionError):
                    controls.require_goal(name, line, wrong)

    def test_stream_and_pin_controls_require_the_intended_disagreement(self):
        for name, _, _, _, sl, target in controls.STREAM_CONTROLS + controls.PIN_CONTROLS:
            self.assertIn(sl, ('Streams', 'Intake'))
            self.assertEqual(controls.control_profile(sl, target), 'release')
            self.assertTrue(target.startswith('Stream' if sl == 'Streams' else 'ProfilePin'))
            snippets = controls.GOALS[name]
            self.assertTrue(snippets)
            err = target + '.lean:1:2: error: unsolved goals'
            message = ' … '.join(snippets)
            ctx = 'hit : ¬↑k = ↑a\n' if name.endswith('_ignores_pin') else ''
            controls.require_goal(name, err, f'{err}\n{ctx}⊢ {message}')
            for bad in (f'{message}\n⊢ True', f'⊢ True\n\nHint: {message}', f'⊢ {message}\n{err}\n⊢ unrelated',
                        f'⊢ True\n⊢ {message}'):
                with self.assertRaises(AssertionError):
                    controls.require_goal(name, err, f'{err}\n{ctx}{bad}')
            if ctx:
                for other in ('', 'hit : ↑k = ↑a\n', 'hit : ¬↑k = ↑b\n'):
                    with self.assertRaises(AssertionError):
                        controls.require_goal(name, err, f'{err}\n{other}⊢ {message}')
            if sl == 'Intake':
                for missing in snippets:
                    with self.assertRaises(AssertionError):
                        controls.require_goal(name, err, f'{err}\n{ctx}⊢ {message.replace(missing, "")}')
        line = 'StreamHistory.lean:27:11: error: Application type mismatch: The argument'
        goal = 'x { «end» := 0#usize }\n  release.content.Sink.push s s_1 = ok (t, f)'
        marker = 'but is expected to have type'
        controls.require_goal('drop_update', line, f'{line}\nrfl\n{marker}\n{goal}')
        with self.assertRaises(AssertionError):
            controls.require_goal('drop_update', line, f'{line}\n{goal}\n{marker}\n  True')

    def test_partial_or_unexpected_translation_notices(self):
        with tempfile.TemporaryDirectory() as temp:
            log = Path(temp) / 'build.log'
            notice = "[Warn ] When retrieving the builtin information for trait decl 'core::iter::traits::iterator::Iterator', could not find the information for item 'zip'."
            log.write_text(notice)
            extract_lib.check_log('Office', log)
            with self.assertRaises(AssertionError):
                extract_lib.check_log('Host', log)
            for bad in ('partial file', 'warning: unused variable', '[Error ] cannot translate', '[Warn ] unexpected'):
                log.write_text(notice + '\n' + bad)
                with self.assertRaises(AssertionError):
                    extract_lib.check_log('Office', log)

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

    def test_compact_keeps_explicit_output_only(self):
        with tempfile.TemporaryDirectory() as temp, patch.dict(os.environ, {
            'AEB': '/tools/backends/lean', 'LEANBIN': '/bin', 'CARGO_HOME': '/cargo',
        }), patch.object(run.subprocess, 'run') as spawn, patch('builtins.print'):
            root = Path(temp) / 'test'
            run.main(['--use-env-tools', '--out-dir', str(root), '--controls', '--compact'])
            check_call, controls_call = spawn.call_args_list
            self.assertNotIn('--compact', check_call.args[0])
            self.assertIn('--compact', controls_call.args[0])
            self.assertTrue(root.is_dir())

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
