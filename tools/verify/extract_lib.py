"""Portable Charon/Aeneas extraction, binding verification, constant-table
materialization, and external-link inventory for BLINCS (SLINCS-128[BLAKE3]).
"""
from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor, as_completed
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
import tarfile
import tempfile
import time
import tomllib

import mesh_lower
import release_profile

ROOT = Path(__file__).resolve().parents[2]
VER = ROOT / 'tools' / 'verify'

TARGET = 'aarch64-apple-darwin'
CORE = 'blake3-servil-core-0.20.0+5d7c17810c5c5d1cd4ccf6d8df2e6f29d504d822'
CORE_SHA256 = '7c228752fe5d5886ec5c7ac3b915c969931eb6e5cb340631e3348f8f281726dc'

# The checks below are part of the certificate boundary, not debug hints.
if not __debug__:
    raise SystemExit('BLINCS verification requires Python assertions; do not use -O')

BASIC = {'Blincs', 'BlincsVerify', 'Masks', 'Selector', 'Active'}
SMALL = {'Blincs', 'BlincsVerify', 'Selector', 'Host', 'Wave'}

_ADDR = ' '.join(
    'params::t_' + s
    for s in 'k_msg h_msg_fin kdf_salt fors_prf fors_leaf fors_node fors_quad wots_prf wots_chain wots_quad ht_node sk_prf'.split()
)

# These small slices treat the callee results as arbitrary. Keep the
# pre-output checks themselves transparent, including the hardened loop.
_GATE_CUTS = 'randomness::_ content::derive_r_x_from_slice one_time::verify_core _::sign_once'
GATES = ('Intake', 'Barrier', 'Harden', 'ShortHost', 'Blockgate', 'QuickVerify', 'Streams', 'Restore')
# Bare sender and receiver. Re-extract the shared selector, WOTS and
# unranking code both ways before sharing their compiled definitions.
BARE = ('Restore', 'Mesh', 'Relay')
SHARED = ('Blincs', 'Rapid', 'Bin')
PLAN = {
    'Mesh': (
        'root', 'mesh', 'rust_mesh', 'few_time::fors_sign_compact',
        'params::_::fors_prf_range engine::_::compress_chains_16_strided engine::_::compress_at_n '
        'params::t_fors_leaf params::t_fors_node few_time::fold_fors_quad',
    ),
    'Relay': (
        'root', 'relay', 'rust_relay', 'content::derive_r_x_from_slice SignetId::verify_bytes',
        'coding::parse_selector one_time::verify_wots_layer_with',
    ),
    'Restore': (
        'root', 'restore', 'rust_restore',
        'compact::CompactSignet::try_from_seed_and_id compact::CompactSignet::from_seed_and_id '
        'compact::CompactSignet::id compact::CompactSignet::seed compact::CompactSignet::imprint_into',
        'one_time::verify_core content::derive_r_x_from_slice coding::parse_selector '
        'compact::stream_subtree_compact few_time::fors_sign_compact params::_::from_j params::t_ht_node',
    ),
    'Streams': (
        'root', 'streams', 'rust_streams', 'Signet::imprint_with content::Sink::update SignetId::verify_with',
        'randomness::_ _::sign_from_r_x params::_::derive_k_salt params::_::derive_k_msg params::_::finalize_h_msg '
        '_::split one_time::verify_core params::t_k_msg params::t_h_msg_fin',
    ),
    'ShortHost': ('root', 'short_host', 'rust_short_host', 'content::derive_r_x_from_slice',
                  'params::_::derive_k_salt params::_::derive_k_msg params::_::finalize_h_msg'),
    'QuickVerify': ('verify', 'quick_verify', 'rust_quick', 'SignetId::verify',
                    '_::split t_k_msg t_h_msg_fin verify_slice_from_x'),
    'Barrier': ('root', 'barrier', 'rust_barrier', 'Signet::imprint', _GATE_CUTS),
    'Harden': ('root', 'harden', 'rust_harden', 'Signet::imprint', _GATE_CUTS),
    'Blincs': ('root', 'blincs', '', _ADDR + ' coding::parse_selector params::HtCoords::from_j one_time::pack_merkle_pair', ''),
    'BlincsVerify': ('verify', 'blincs_verify', '', 'SignetId::verify SignetId::from_bytes order_pair t_wots_chain t_wots_quad', 'verify_wots_slice_with parse_selector'),
    'Selector': ('verify', 'selector', 'selector', 'parse_selector', ''),
    'Masks': ('verify', 'masks', 'blincs_masks', 'wots_mt_unrank_masks', ''),
    'Active': ('verify', 'active', 'rust_active', 'wots_mt_unrank_active', 'wots_mt_unrank_masks'),
    'Wave': ('verify', 'wave', 'rust_wave', 'verify_wots_slice_with', 'wots_mt_unrank_active'),
    'Host': (
        'root', 'host', 'rust_host',
        'Signet::from_seed Signet::id Signet::imprint SignetId::from_bytes SignetId::verify SignetId::verify_bytes Imprint::from_bytes Signet::seed',
        'one_time::build_top_cache one_time::sign_hypertree_host one_time::verify_wots_layer_with coding::parse_selector few_time::fors_sign_host randomness::_',
    ),
    'Cache': ('root', 'cache', 'rust_cache', 'one_time::TopCache::auth_verified', 'params::ct_eq_16 params::t_ht_node'),
    'Issue': ('root', 'issue', 'rust_issue', 'Signet::generate', 'randomness::_ _::from_seed'),
    'Storage': ('root', 'storage', 'rust_storage', 'one_time::WotsTileScratch::new few_time::ForsTreeScratch::new_boxed', ''),
    'Farms': (
        'root', 'farms', 'rust_farms',
        'one_time::sign_hypertree_host one_time::build_top_cache few_time::fors_sign_host',
        'one_time::_::with one_time::_::auth_verified one_time::gen_wots_leaves_tile few_time::_::with coding::wots_mt_unrank',
    ),
    'Proofmasks': ('root', 'proofmasks', 'rust_proofmasks', 'coding::wots_mt_unrank_masks', ''),
    'Digits': ('root', 'digits', 'rust_digits', 'coding::wots_mt_unrank', 'coding::wots_mt_unrank_masks'),
    'Lanes': (
        'root', 'lanes', 'rust_lanes', 'one_time::gen_wots_leaves_tile',
        'coding::wots_mt_unrank engine::_::compress_many engine::_::compress_chains_16_strided params::_::wots_prf_range params::t_wots_chain params::t_wots_quad',
    ),
    'Rapid': (
        'root', 'rapid', 'rust_rapid', 'one_time::verify_wots_layer_with',
        'coding::wots_mt_unrank_active engine::_::compress_many engine::_::compress_at_n params::t_wots_chain params::t_wots_quad',
    ),
    'Bin': ('root', 'bin', 'rust_bin', 'coding::wots_mt_unrank_active', 'coding::BINOM coding::C15_9 coding::BYTE_POS'),
}

NATIVE = '''new on_this_core hash compress_at compress_many_at_trunc16 compress_many_32_sequential_trunc16
 compress_counter_range compress_chains_16_trunc16 compress_chains_16_strided_trunc16
 compress_merkle_path_trunc16 compress_merkle_paths_trunc16'''.split()
PACKED = '''compress_one_at compress_many_at_on compress_many_32_seq_on compress_counter_range_on compress_chains_16_on
 compress_chains_16_strided_on compress_merkle_path_on compress_merkle_paths_on'''.split()
FOCUS = [n + '::' + s for n in ('blincs', 'blincs_verify') for s in ['SignetId', '_::try_from', '_::as_bytes', '_::from_bytes']] + [
    'blincs::Imprint', 'blincs::params::ensure_init',
    'blincs::_::eq', 'blincs_verify::_::eq', 'blincs::params::ct_eq_16', 'blincs::params::ct_eq_48',
    'blincs_verify::ct_eq_16', 'blincs_verify::ct_eq_48', 'blincs::params::ct_eq_32',
    'blake3_servil_core::Hash', 'blake3_servil_core::_::from_bytes', 'blincs::params::N', 'blincs_verify::N',
]
CORE_SLICES = {'Office', 'Startup', 'Blockgate'}
LOWER_PLANS = {
    'Blockgate': (
        ['throughput::TreeHasher::hash', 'throughput::TreeHasher::on_this_core',
         'Hash::as_bytes', 'initialize', 'throughput::TreeHasher::compress_at'],
        ['throughput::_::hash_long', 'hash_one_block_root', 'platform::_::detect',
         'self_test::ensure', 'ffi_packed::compress_one_at'], [],
    ),
    'Intake': ('host standalone host_bytes standalone_bytes pinned_host pinned_standalone'.split(), [], FOCUS),
    'Compare': (['same'], [], ['blake3_servil_core::_::eq', 'blake3_servil_core::Hash']),
    'Startup': (['platform::Platform::detect', 'self_test::ensure'], ['self_test::run_checks', 'self_test::_::drop'], []),
    'Office': (
        ['Hash::from_bytes', 'Hash::as_bytes', 'convenience::hash_with', 'initialize'] + ['throughput::TreeHasher::' + s for s in NATIVE],
        ['platform::_::detect', 'throughput::context_key', 'hash_serial_cold', 'hash_one_block_root', 'hash_serial_on']
        + ['ffi_packed::' + s for s in PACKED]
        # Keep TreeHasher::hash_long, parent assembly of the two CVs, and
        # hasher::le_bytes in the Rust proof; cut only the new NEON workers.
        + ['self_test::ensure', 'neon_hybrid::hash_chunk_slice_unrolled',
           'neon_hybrid::hash_two_chunks_unrolled', 'neon_hybrid::compress_in_place_unrolled'],
        [],
    ),
}
ALL = tuple(PLAN) + tuple(LOWER_PLANS)
DUAL = ALL

BIND_PLAN = {
    'Mesh': ('rust_mesh', '[io : Operations]'),
    'Relay': ('rust_relay', '[lib : blincs_verify.Engine]'),
    'Restore': ('rust_restore', '[lib : blincs_verify.Engine] [ops : Workers]'),
    'Streams': ('rust_streams', '[svc : Calls]'),
    'Blockgate': ('rust_blockgate', '[gate : Routes]'),
    'ShortHost': ('rust_short_host', '[ops : Calls]'),
    'QuickVerify': ('rust_quick', '[ops : Calls]'),
    'Barrier': ('rust_barrier', '[gate : ReleaseOps]'),
    'Harden': ('rust_harden', '[gate : ReleaseOps]'),
    'Host': ('rust_host', '[lib : blincs_verify.Engine] [ops : Workers]'),
    'Issue': ('rust_issue', '[lib : blincs_verify.Engine] [ops : rust_host.Workers]'),
    'Intake': ('rust_intake', '[api : Board]'),
    'Compare': ('rust_compare', ''),
    'Startup': ('rust_startup', '[env : Signals]'),
    'Office': ('rust_office', '[io : Gears]'),
    'Cache': ('rust_cache', '[lib : blincs_verify.Engine]'),
    'Proofmasks': ('rust_proofmasks', ''),
    'Digits': ('rust_digits', ''),
    'Lanes': ('rust_lanes', '[lib : blincs_verify.Engine] [acc : VectorOps]'),
    'Rapid': ('rust_rapid', '[lib : blincs_verify.Engine] [lut : TableOps]'),
    'Bin': ('rust_bin', '[tables : Data]'),
    'Storage': ('rust_storage', ''),
    'Farms': ('rust_farms', '[lib : blincs_verify.Engine] [acc : VectorOps] [alg : TileOps] [pool : Pool]'),
    'Wave': ('rust_wave', '[library : blincs_verify.Engine]'),
}

INTAKE_TEMPLATE = ('54965faba550924d617f095d4014809d169028a67a83c83e90575d43479f745e',
                   '5ba7ef47862c42e925519bdb2fe8f1244de28e800d5a7b7f15c4623e55bbbc7e')
KAT = ('f2a8d7e4235166fdfaa677e485e45e3ab5ed11b23de1ea829a4465437a5d6cb3',
       '8a2b93ad1a2194066dc03da1949619ab2fea13c69cee84fdd7f932e3596b2aae')


def sha(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def digest(p: Path) -> str:
    return sha(p.read_bytes())


def proof_dir(sl: str) -> Path:
    return (VER / 'base' / 'proof' / sl) if sl in BASIC else (VER / 'proof' / sl)


def find_registry_index(cargo_home: Path) -> tuple[str, Path, Path]:
    reg = cargo_home / 'registry'
    candidates = sorted((reg / 'src').glob('index.crates.io-*'))
    for src_idx in candidates:
        if (src_idx / CORE).is_dir():
            idx_name = src_idx.name
            return idx_name, reg / 'cache' / idx_name, src_idx
    raise RuntimeError(f'{CORE} not found in {reg / "src"} (run cargo fetch --locked first)')


def check_dependencies(src_root: Path, cargo_home: Path) -> tuple[str, Path, dict]:
    idx_name, cache_idx, src_idx = find_registry_index(cargo_home)
    pkgs = tomllib.loads((src_root / 'Cargo.lock').read_text())['package']
    by_name = {p['name']: p for p in pkgs}
    assert 'blake3-servil-core-' + by_name['blake3-servil-core']['version'] == CORE
    assert by_name['blake3-servil-core']['checksum'] == CORE_SHA256
    receipts = {}
    for name in ('blake3-servil-core', 'blake3-servil-version'):
        pkg = by_name[name]
        stem = pkg['name'] + '-' + pkg['version']
        archive = cache_idx / (stem + '.crate')
        unpacked = src_idx / stem
        assert digest(archive) == pkg['checksum'], archive
        files = {}
        with tarfile.open(archive, 'r:gz') as tf:
            for m in tf:
                assert m.isfile() and m.name.startswith(stem + '/')
                rel = Path(m.name).relative_to(stem)
                assert (unpacked / rel).read_bytes() == tf.extractfile(m).read(), rel
                files[str(rel)] = digest(unpacked / rel)
        receipts[stem] = {'archive': digest(archive), 'files': files}
    return idx_name, src_idx / CORE, receipts


def check_consumer_lock(src_root: Path, consumer: Path) -> None:
    # Path packages differ (consumer added, dev dependencies omitted).
    # Even an offline cache can contain several registry versions.
    def external(folder):
        packages = tomllib.loads((folder / 'Cargo.lock').read_text())['package']
        return [p for p in packages if 'source' in p]

    expected = external(src_root)
    assert [p['name'] for p in expected] == ['blake3-servil-core', 'blake3-servil-version']
    assert external(consumer) == expected, 'private client does not use the locked dependencies'


def stage_consumer(src_root: Path, work_dir: Path, env: dict) -> Path:
    cdir = work_dir / 'consumer'
    (cdir / 'src').mkdir(parents=True)
    (cdir / 'Cargo.toml').write_text(
        '[package]\nname = "consumer"\nversion = "0.0.0"\nedition = "2024"\npublish = false\n\n'
        '[features]\ndefault = ["blincs/default"]\n\n'
        '[dependencies]\n'
        f'blincs = {{ path = "{src_root}", default-features = false }}\n'
        f'blincs-verify = {{ path = "{src_root / "crates" / "blincs-verify"}" }}\n'
        'blake3-servil-core = { version = "=0.20.0", default-features = false }\n'
    )
    shutil.copyfile(VER / 'clients.rs', cdir / 'src' / 'lib.rs')
    sp.run(['cargo', 'generate-lockfile', '--offline'], check=True, cwd=cdir, env=env, timeout=20, stdout=sp.DEVNULL, stderr=sp.PIPE)
    check_consumer_lock(src_root, cdir)
    return cdir


def check_features(meta: dict, *, compact: bool) -> None:
    package, = (p for p in meta['packages'] if p['name'] == 'blincs')
    lib, = (n for n in meta['resolve']['nodes'] if n['id'] == package['id'])
    assert sorted(lib['features']) == ([] if compact else ['default', 'std']), lib['features']


def client_examples(src_root: Path, consumer: Path, env: dict) -> dict:
    """Exercise both pins with ordinary host features. Check restoration
    and the nine cache positions with default features *disabled*. Only
    public test vectors; neither binary is a cross-target test.
    """
    raw = (src_root / 'test_vectors/blincs_v2_kat.json').read_bytes()
    assert (sha(raw), release_profile.blake3.hash(raw).hex()) == KAT, 'review public vectors'
    doc = json.loads(raw)
    assert [(row['id'], row['msg_len']) for row in doc['vectors']] == [(0, 0), (1, 28), (2, 1025)]
    folder = consumer / 'src/bin'
    folder.mkdir()
    (folder / 'key').write_bytes(bytes.fromhex(doc['pk']))
    (folder / 'seed').write_bytes(bytes.fromhex(doc['keypair_seed']))
    for i, row in enumerate(doc['vectors']):
        msg = bytes.fromhex(row['msg_hex'])
        sig = bytes.fromhex(row['sig_hex'])
        assert len(msg) == row['msg_len'] and len(sig) == 6656
        (folder / f'msg{i}').write_bytes(msg)
        (folder / f'sig{i}').write_bytes(sig)
        (folder / f'o{i}').write_bytes(bytes.fromhex(row['opt_rand']))
        (folder / f'j{i}').write_bytes(row['ht_idx'].to_bytes(4, 'little'))
    checks = {
        'pin_checks': '3 vectors, 384 single-bit pin changes each, both clients',
        'compact_checks': ('3 vectors, 384 single-bit identifier changes, 9 cache reads, 2 cache views, '
                           '256 salt bits and an extended message per vector, both receivers'),
    }
    with tempfile.TemporaryDirectory(dir=consumer) as target:
        native = dict(env, CARGO_TARGET_DIR=target, CARGO_INCREMENTAL='0')
        vv = sp.check_output(['rustc', '-vV'], cwd=consumer, env=native, text=True, timeout=20)
        host, = re.findall(r'^host: (\S+)$', vv, re.M)
        for name, expected in checks.items():
            shutil.copyfile(VER / (name + '.rs'), folder / (name + '.rs'))
            bare = name == 'compact_checks'
            opts = ['--locked', '--offline', *(['--no-default-features'] if bare else [])]
            meta = sp.check_output(['cargo', 'metadata', '--format-version=1', '--filter-platform', host, *opts],
                                   env=native, cwd=consumer, timeout=30)
            check_features(json.loads(meta), compact=bare)
            cmd = ['cargo', 'run', *opts, '--release', '--target', host, '--bin', name]
            proc = sp.run(['timeout', '-k', '3s', '300s', *cmd], env=dict(native, CARGO_PROFILE_RELEASE_PANIC='abort'),
                          cwd=consumer, capture_output=True, text=True, timeout=310)
            (consumer / (name + '.log')).write_text(proc.stderr + proc.stdout)
            assert proc.returncode == 0 and proc.stdout.strip() == expected, (name, proc.returncode, proc.stderr[-1024:])
            print(f'[blincs-extract] PASS {name} on {host}: {expected}', flush=True)
    return {
        'pin_checks': {'host': host, 'vectors': 3, 'anchor_bits': 384, 'clients': 2, 'kat': list(KAT)},
        'compact_checks': {'host': host, 'vectors': 3, 'prefix_bits': 256, 'root_bits': 128,
                           'slots': 9, 'views': 2, 'features': [], 'kat': list(KAT),
                           'salt_bits': 256, 'extended': 3, 'receivers': 2},
    }


# Pin the complete external interface of the mutable producer slice, not
# just its call sites. The identical templates in both profiles describe
# the generic callback fields *before* binding their mutable arguments.
STREAM_TEMPLATES = {
    'TypesExternal_Template.lean': ('c5decfeacc1eddad23cc406e080b87ab494d55a7f4b39e2dca692e95355f86eb',
                                    '3006d2da5e59b4f41bfb6ce01b8bc4704fcfe79b78d7dffb9026e17eaecf7a4e'),
    'FunsExternal_Template.lean': ('b3cff3e93264d6a7ca76d3501068855d161e123495a4275e2bde16221412c84b',
                                   'c3a26c90fc4d28d76c8738eb320951c2871cff89ea09c9a153f37a90a02c334a'),
}


RESTORE_TEMPLATES = {
    'TypesExternal_Template.lean': ('7b3097ed58b2ba45504aab0c4382ce05e202908ea37b70ef2f791769c3858327',
                                    '8dcd0db0cff91fb6f72e54e43716d7bf29972550abf0d4c66c20bc04b9e25f19'),
    'FunsExternal_Template.lean': ('b8cb1952ebb3cc90e6e1eb9b265492f02bc96cde28d4cc4bcb7ed419a4797125',
                                   '3f3eda1e327e904b9423da4c9718c387bfa91431ee428b4957b0f97ad71ff28a'),
}
MESH_TEMPLATES = {
    'TypesExternal_Template.lean': ('d674ed1ecbb0b82ee72255121177e08a4ec8035b5cd2cb410a8f561cdf33e24c',
                                    '58a1ceee3bc4371ff98fee372c31782f3ac2d36cd462f72fb383dfd7e4f8f3b4'),
    'FunsExternal_Template.lean': ('e28b944052d70f81eed610e4c4ace900f6f0f9ea425a9dbe5a8f3b9cfc3a6b72',
                                   '1a904b7a9f1a3a1ef026e11e8031e2c6742a3940337f1f5415dc5541dde90699'),
}
RELAY_TEMPLATES = {
    'TypesExternal_Template.lean': ('b0701be2979e92959c83c3bbfe27f58cfc8c6cbd6305de5f965efd97b8709aab',
                                    '407f6d4c774cc87efd06243f4d16cccd3dd6028e1b6502fff3ef6ea254c24883'),
    'FunsExternal_Template.lean': ('b57fdde0e3a279bad6e9e9e81a448a622970cd51abe3f2b6644e603bf71da8c6',
                                   '70f78f1b88f617eab3712936c027d77479f3b72201a8f17a1bc24ad5670b0dc3'),
}
TEMPLATES = {'Streams': STREAM_TEMPLATES, 'Intake': {'FunsExternal_Template.lean': INTAKE_TEMPLATE},
             'Restore': RESTORE_TEMPLATES, 'Mesh': MESH_TEMPLATES, 'Relay': RELAY_TEMPLATES}


def signatures(sl: str, folder: Path) -> None:
    pins = TEMPLATES[sl]
    assert {f.name for f in folder.glob('*_Template.lean')} == pins.keys()
    for name, expected in pins.items():
        raw = (folder / name).read_bytes()
        assert (sha(raw), release_profile.blake3.hash(raw).hex()) == expected, f'review {sl}/{name}'


def match_client_call(call: dict, body: dict, source: str, *, local: str | None = None) -> None:
    # A dependency reports only the signature span. Compare the declaration
    # start, not the end of the local implementation.
    assert call['is_opaque'] and call['lean_file'] == 'FunsExternal_Template.lean'
    assert not body['is_opaque'] and body['lean_file'] == 'Funs.lean'
    assert call['rust_name'] == body['rust_name']
    assert call['source']['file'] == source
    assert body['source']['file'] == (local if local is not None else source.removeprefix('/desktop/'))
    assert call['source']['begin_line'] == body['source']['begin_line']


def check_client_links(slices: Path, index: str) -> None:
    """Check intake and restoration cuts against the linked Rust bodies."""
    def find(sl, name):
        items = json.loads((slices / sl / 'translation.json').read_bytes())['functions']
        entry, = (f for f in items if f['lean_name'] == name)
        return entry

    eq = 'blake3_servil_core.Hash.Insts.CoreCmpPartialEqArrayU832.eq'
    for name, sl, linked, path in (
        (eq, 'Compare', 'rust_compare.' + eq, f'/cargo/registry/src/{index}/{CORE}/src/lib.rs'),
        ('blincs.SignetId.verify', 'Host', 'rust_host.SignetId.verify', '/desktop/src/lib.rs'),
        ('blincs_verify.SignetId.verify', 'BlincsVerify', 'blincs_verify.SignetId.verify',
         '/desktop/crates/blincs-verify/src/lib.rs'),
    ):
        match_client_call(find('Intake', name), find(sl, linked), path)
    for name, sl, linked, path in (
        (eq, 'Compare', 'rust_compare.' + eq, f'/cargo/registry/src/{index}/{CORE}/src/lib.rs'),
        ('coding.parse_selector', 'Blincs', 'blincs.coding.parse_selector', 'src/coding.rs'),
        ('params.HtCoords.from_j', 'Host', 'rust_host.params.HtCoords.from_j', 'src/params.rs'),
        ('params.t_ht_node', 'Host', 'rust_host.params.t_ht_node', 'src/params.rs'),
    ):
        match_client_call(find('Restore', name), find(sl, linked), path)
    for caller, name, sl, linked, path in (
        ('Restore', 'few_time.fors_sign_compact', 'Mesh', 'rust_mesh.few_time.fors_sign_compact', 'src/few_time.rs'),
        ('Restore', 'content.derive_r_x_from_slice', 'Relay', 'rust_relay.content.derive_r_x_from_slice', 'src/content.rs'),
        ('Restore', 'one_time.verify_core', 'Relay', 'rust_relay.one_time.verify_core', 'src/one_time.rs'),
        ('Relay', 'coding.parse_selector', 'Blincs', 'blincs.coding.parse_selector', 'src/coding.rs'),
        ('Relay', 'one_time.verify_wots_layer_with', 'Rapid', 'rust_rapid.one_time.verify_wots_layer_with', 'src/one_time.rs'),
        ('Rapid', 'coding.wots_mt_unrank_active', 'Bin', 'rust_bin.coding.wots_mt_unrank_active', 'src/coding.rs'),
    ):
        match_client_call(find(caller, name), find(sl, linked), path)
    match_client_call(find('Relay', 'blake3_servil_core.convenience.hash_with'),
                      find('Office', 'rust_office.convenience.hash_with'),
                      f'/cargo/registry/src/{index}/{CORE}/src/convenience.rs', local='src/convenience.rs')


def bind_feeders(source: bytes) -> bytes:
    """Bind only the Fn/FnMut descriptors, including their shared adapters.

    Aeneas emits a returned Sink and a loan writeback in both calls. The
    built-in trait types lack those fields. FnOnce (including map_err and
    checked_add) is unchanged. No expression or callback argument is edited.
    """
    original = source
    for pattern, method in (('res, _, sink1, call_mut_back', 'call_mut'), ('res, sink1, call_back', 'call')):
        header = f'let ({pattern}) ←'.encode()
        use = f'.{method} produce sink'.encode()
        assert source.count(header) == source.count(use) == 1
        assert source.partition(header)[2].splitlines()[1].endswith(use)
    for name, new, count in ((b'FnMut', b'FeedMut', 3), (b'Fn', b'FeedFn', 7)):
        old = b'core.ops.function.' + name
        assert new not in original
        source, n = re.subn(rb'\b' + re.escape(old) + rb'\b', new, source)
        assert n == count, (name, n)
    # The two reconstructed references share one match expression. Lean's
    # do elaborator needs its product type before it can split this pattern.
    pair = b'let (primary1, recheck1) :='
    typed = pair + ' show State × State from'.encode()
    assert source.count(pair) == 1 and typed not in source
    source = source.replace(pair, typed)
    recovered = source.replace(b'FeedMut', b'core.ops.function.FnMut').replace(b'FeedFn', b'core.ops.function.Fn')
    assert recovered.replace(typed, pair) == original
    return source


def bind_relay_types(source: bytes, host: bytes) -> bytes:
    """Share only identical value structures, including field order,
    types and locations. Keep Dispatch (OnCore only) and Mode separate.
    """
    assert source.count(b'| OnCore : engine.Dispatch') == 1 and b'| Bulk' not in source
    assert host.count(b'| Bulk : engine.Dispatch') == host.count(b'| OnCore : engine.Dispatch') == 1
    expected = 'coding.Selector params.SecretKey engine.HashEngine params.PublicKey SignetId params.HtCoords one_time.WotsVerifyScratch'
    pairs = []
    result = source
    for block in source.split(b'\n\n'):
        match = re.search(rb'^structure ([\w.]+) where$', block, re.M)
        if match is None:
            continue
        key = match.group(1)
        assert host.split(b'\n\n').count(block) == source.split(b'\n\n').count(block) == 1, key
        comment, _ = block.split(b'\nstructure ')
        assert comment.startswith(b'/-- [blincs::')
        alias = comment + b'\nabbrev ' + key + b' := rust_host.' + key
        assert alias not in result
        result = result.replace(block, alias)
        pairs.append((block, alias, key))
    assert [k.decode() for _, _, k in pairs] == expected.split() and result.count(b'rust_host.') == len(pairs)
    restored = result
    for block, alias, _ in reversed(pairs):
        restored = restored.replace(alias, block)
    assert restored == source
    return result


def bind_mesh_iterator(source: bytes) -> bytes:
    """Reuse Cache's IterMut adapter with an explicit loan writeback.
    Leave the shared iterators and all five loop bodies in the extraction.
    """
    assert b'rust_cache.' not in source
    trait = rb'(core\.iter\.traits\.iterator\.Iterator )(?=\(core\.slice\.iter\.IterMut T\) T)'
    result, n = re.subn(trait, rb'rust_cache.\1', source)
    assert n == 1
    for method, count in [(b'core.iter.traits.iterator.Iterator.enumerate.trait_default', 2),
                          (b'core.iter.adapters.enumerate.IteratorEnumerate.next', 1)]:
        pattern = re.escape(method) + rb'(?=\s+\(core\.slice\.iter\.IterMut\.)'
        result, n = re.subn(pattern, b'rust_cache.' + method, result)
        assert n == count, method
    assert result.replace(b'rust_cache.', b'') == source
    return result


def bind_slice_bytes(sl: str, filename: str, source: bytes) -> bytes:
    """Apply the audited binder/disambiguation transform from raw Aeneas output to proof/<sl>/<file>."""
    assert not re.search(rb'\b(?:admit|sorry|sorryAx|axiom|unsafe|native_decide|extern)\b', source)
    if sl == 'Blockgate' and filename == 'Types.lean':
        # Order the auto-named platform discriminants after Office and Startup.
        anchor = b'public import Aeneas\n'
        assert source.count(anchor) == 1 and b'Startup.Types' not in source
        return source.replace(anchor, anchor + b'public import Startup.Types\n')
    if sl == 'QuickVerify' and filename == 'Release.lean':
        # Compile BOTH bodies, without rewriting the release wrapping add.
        bound = bind_slice_bytes(sl, 'Funs.lean', source)
        ns = b'rust_quick'
        assert bound.count(ns) == 2 and b'rust_quick.release' not in bound
        assert b'namespace rust_quick\n' in bound and b'end rust_quick\n' in bound
        return bound.replace(ns, ns + b'.release')
    if sl in BASIC:
        if sl == 'BlincsVerify' and filename == 'Funs.lean':
            tag = b'\nnamespace blincs_verify\n'
            assert source.count(tag) == 1
            # One generator line break includes a trailing space; keep the
            # exact, reversible edit here rather than ignoring whitespace.
            before = b'WIRE_L2_AUTH_OFF, \n        H_L2)'
            after = b'WIRE_L2_AUTH_OFF,\n        H_L2)'
            assert source.count(before) == 1 and after not in source
            source = source.replace(before, after)
            return source.replace(tag, tag + b'variable [library : Engine]\n', 1)
        return source
    ns, bind = BIND_PLAN[sl]
    tag = f'\nnamespace {ns}\n'.encode()
    assert source.count(tag) == 1, (sl, filename)
    if filename == 'Funs.lean' and bind:
        source = source.replace(tag, tag + f'variable {bind}\n'.encode(), 1)
    if sl == 'Streams' and filename == 'Funs.lean':
        source = bind_feeders(source)
    if sl == 'Relay' and filename == 'Types.lean':
        source = bind_relay_types(source, (proof_dir('Host') / 'Types.lean').read_bytes())
    if sl == 'Mesh' and filename == 'Funs.lean':
        source = bind_mesh_iterator(source)
    if sl in ('Host', 'Issue', 'Barrier', 'Harden', 'Streams') and filename == 'Funs.lean':
        draw = b'randomness.Randomness.' + (b'draw_for_keygen_64' if sl == 'Issue' else b'draw')
        before = [b'(randomness : randomness.Randomness)', draw + b' randomness\n']
        after = [b'(response : randomness.Randomness)', draw + b' response\n']
        assert b'response' not in source and source.count(b'randomness') == 4
        orig = source
        for a, b in zip(before, after):
            assert source.count(a) == 1
            source = source.replace(a, b)
        assert source.replace(b'response', b'randomness') == orig
    if sl == 'Digits' and filename == 'Funs.lean':
        orig = source
        qual = b'Aeneas.Std.'
        assert qual not in source
        for method, recv in [(b'enumerate', b'IteratorSliceIter'), (b'take', b'IteratorEnumerate')]:
            k = b'core.iter.traits.iterator.Iterator.' + method + b'.trait_default\n      (core.iter.traits.iterator.' + recv
            assert source.count(k) == 1
            source = source.replace(k, qual + k)
        assert source.replace(qual, b'') == orig
    if sl == 'Startup' and filename == 'Funs.lean':
        k = b'platform.Platform.record platform'
        assert source.count(k) == 1 and b'rust_startup.' not in source
        source = source.replace(k, b'rust_startup.' + k)
    if sl == 'Office' and filename == 'Funs.lean':
        orig = source
        qual = b'rust_office.'
        assert qual not in source
        for head, key, num in [
            (b'  let domain ', b'domain.Domain.impl.', 2),
            (b'  (platform : platform.Platform) (sme2_sized', b'platform.', 7),
        ]:
            assert source.count(head) == 1
            a = source.index(head)
            b = source.index(b'\n\n', a)
            block = source[a:b]
            assert block.count(key) == num, (key, block.count(key))
            source = source[:a] + block.replace(key, qual + key) + source[b:]
        assert source.replace(qual, b'') == orig
    return source


def check_profile(d: dict, release: bool) -> None:
    (t,) = d['target_information']
    assert t['key'] == TARGET and t['value']['arch'] == 'AArch64' and t['value']['target_pointer_size'] == 8 and t['value']['is_little_endian']
    assert d['runtime_checks'] == {'ub_checks': not release, 'overflow_checks': not release, 'contract_checks': False}


def check_log(sl: str, log: Path) -> None:
    """Only known manifest and adapter notices, never a partial translation."""
    text = re.sub(r'\033\[[0-9;]*m', '', log.read_text())
    assert '[Error' not in text and 'partial file' not in text, log
    for line in text.splitlines():
        if line.lower().startswith('warning:'):
            assert sl in CORE_SLICES and (
                ('`blake3-servil-version` includes semver metadata' in line and 'Cargo.toml:' in line)
                or line == 'warning: `blake3-servil-core` (manifest) generated 1 warning'
            ), line
        if '[Warn' in line:
            # Neither Step method occurs in the compiled translation.
            # Office/FunsExternal.lean supplies the specialized zip model.
            assert 'When retrieving the builtin information for trait decl' in line and (
                ('range::Step' in line and ('forward_overflowing' in line or 'backward_overflowing' in line))
                or (sl == 'Office' and 'iterator::Iterator' in line and "item 'zip'" in line)
            ), line


def extract_direct_slice(sl: str, src_root: Path, out_dir: Path, env: dict, *, release: bool = False,
                         shared: bool = False) -> dict:
    package, stem, ns, starts, cuts = PLAN[sl]
    assert not shared or sl in SHARED
    out_dir.mkdir(parents=True)
    c_env = dict(env, CARGO_BUILD_JOBS='2')
    cwd = src_root if package == 'root' else src_root / 'crates' / 'blincs-verify'
    llbc_path = out_dir / (stem + '.llbc')
    c_cmd = ['charon', 'cargo', '--sysroot', 'default', '--preset=aeneas', '--dest-file', str(llbc_path)]
    translated = llbc_path
    if sl == 'Mesh':
        c_cmd.append('--no-dedup-serialized-ast')
        translated = out_dir / 'adapted' / llbc_path.name
        translated.parent.mkdir()
    for n in starts.split():
        c_cmd += ['--start-from', 'crate::' + n]
    for n in cuts.split():
        c_cmd += ['--opaque', 'crate::' + n]
    if sl == 'Harden':
        c_cmd += ['--opaque', 'core::panicking::assert_failed']
    c_cmd += ['--', '--locked', '--lib', '--target', TARGET]
    if sl in BARE or shared:
        c_cmd.append('--no-default-features')
    if sl == 'Harden':
        c_cmd += ['--features', 'glitch-hardening']
    if release:
        c_cmd.append('--release')
    a_cmd = [
        'aeneas', *(['-namespace', ns] if ns else []), '-backend', 'lean', '-dest', str(out_dir),
        '-split-files', '-no-progress-bar', '-emit-json',
        '-max-heartbeats', '8000000' if sl in SMALL else ('12000000' if sl in BASIC else '16000000'),
        '-max-recdepth', '16000' if sl in SMALL else '20000', '-filter-trait-methods', str(translated),
    ]
    if sl == 'Mesh':
        a_cmd[1:1] = ['-sequential', '-strict-joins', '-abort-on-error']
    log = out_dir / 'build.log'
    flow = {}
    t0 = time.monotonic()
    with log.open('w') as fp, tempfile.TemporaryDirectory(dir=out_dir, prefix='cargo-') as target:
        c_env['CARGO_TARGET_DIR'] = target
        for cmd in (c_cmd, a_cmd):
            if cmd is a_cmd and sl == 'Mesh':
                flow = mesh_lower.adapt(llbc_path, translated)
            fp.write(' '.join(cmd) + '\n')
            fp.flush()
            sp.run(['timeout', '-k', '3s', '1200s', *cmd], check=True, timeout=1210, cwd=cwd, env=c_env, stdout=fp, stderr=sp.STDOUT)
    data = json.loads(llbc_path.read_bytes())
    d = data['translated']
    crate = 'blincs' if package == 'root' else 'blincs_verify'
    assert data['charon_version'] == '0.1.341' and data['has_errors'] is False and d['crate_name'] == crate and d['preset'] == 'Aeneas'
    check_profile(d, release)
    inputs = {}
    for f in d['files']:
        if not f:
            continue
        name = f['name'].get('Local', '')
        if f['crate_name'] == crate:
            src = src_root / name
            assert src.resolve().is_relative_to(src_root.resolve()) and src.read_bytes() == f['contents'].encode(), (name, llbc_path)
            inputs[name] = digest(src)
    assert str((cwd / 'src/lib.rs').relative_to(src_root)) in inputs
    check_log(sl, log)
    if sl in BARE:
        types = (out_dir / 'Types.lean').read_bytes()
        assert types.count(b'| OnCore : engine.Dispatch') == 1 and b'| Bulk' not in types
        assert {'src/lib.rs', 'src/params.rs', 'src/engine.rs'} <= inputs.keys()
        required = {'Restore': {'src/compact.rs'}, 'Mesh': {'src/few_time.rs'},
                    'Relay': {'src/content.rs', 'src/one_time.rs'}}
        assert required[sl] <= inputs.keys()
    if sl == 'Mesh':
        assert flow == mesh_lower.validate(llbc_path, translated)
    files = {p.name: digest(p) for p in sorted(out_dir.glob('*.lean'))}
    for n in ('Types.lean', 'Funs.lean'):
        assert n in files and not re.search(
            rb'\b(?:sorry|axiom|admit|unsafe|opaque|extern|forward_overflowing|backward_overflowing)\b',
            (out_dir / n).read_bytes(),
        ), sl
    return {'files': files, 'inputs': inputs, 'llbc': digest(llbc_path), 'seconds': round(time.monotonic() - t0, 2),
            **({'flow': flow} if sl == 'Mesh' else {})}


def extract_lower_slice(sl: str, src_root: Path, consumer_dir: Path | None, core_src: Path,
                        out_dir: Path, env: dict, *, release: bool = False) -> dict:
    out_dir.mkdir(parents=True)
    library_only = sl in CORE_SLICES
    stem = sl.lower()
    llbc_path = out_dir / (stem + '.llbc')
    c_env = dict(env, CARGO_BUILD_JOBS='2')
    if library_only:
        pkg = out_dir / 'crate'
        shutil.copytree(core_src, pkg)
        s = (core_src / 'Cargo.toml').read_text()
        s = s[: s.index('[dev-dependencies.blake3]')] + s[s.index('[lints.clippy]'):]
        (pkg / 'Cargo.toml').write_text(s)
        sp.run(['cargo', 'generate-lockfile', '--offline'], check=True, cwd=pkg, env=c_env, timeout=20, stdout=sp.DEVNULL, stderr=sp.PIPE)
    else:
        assert consumer_dir is not None
        pkg = consumer_dir
        cargo_home = Path(env['CARGO_HOME']).resolve()
        c_env['CARGO_ENCODED_RUSTFLAGS'] = (
            f'--remap-path-prefix={src_root.resolve()}=/desktop'
            f'\x1f--remap-path-prefix={cargo_home}=/cargo'
        )
    start, cuts, include = LOWER_PLANS[sl]
    c_cmd = ['charon', 'cargo', '--sysroot', 'default', '--preset=aeneas', '--dest-file', str(llbc_path)]
    for n in start:
        c_cmd += ['--start-from', 'crate::' + n]
    for n in cuts:
        c_cmd += ['--opaque', 'crate::' + n]
    for n in include:
        c_cmd += ['--include', n]
    c_cmd += ['--', '--locked', '--lib', '--target', TARGET]
    if release:
        c_cmd.append('--release')
    a_cmd = [
        'aeneas', '-namespace', 'rust_' + stem, '-backend', 'lean', '-dest', str(out_dir),
        '-split-files', '-no-progress-bar', '-emit-json',
        '-max-heartbeats', '16000000', '-max-recdepth', '20000', '-filter-trait-methods', str(llbc_path),
    ]
    log = out_dir / 'build.log'
    t0 = time.monotonic()
    with log.open('w') as fp, tempfile.TemporaryDirectory(dir=out_dir, prefix='cargo-') as target:
        c_env['CARGO_TARGET_DIR'] = target
        for cmd in (c_cmd, a_cmd):
            fp.write(' '.join(cmd) + '\n')
            fp.flush()
            sp.run(['timeout', '-k', '3s', '1200s', *cmd], check=True, timeout=1210, cwd=pkg, env=c_env, stdout=fp, stderr=sp.STDOUT)
    obj = json.loads(llbc_path.read_bytes())
    d = obj['translated']
    crate = 'blake3_servil_core' if library_only else 'consumer'
    assert obj['charon_version'] == '0.1.341' and obj['has_errors'] is False and d['preset'] == 'Aeneas' and d['crate_name'] == crate
    check_profile(d, release)
    inputs = {}
    for f in d['files']:
        if f and f['crate_name'] == crate:
            name = f['name']['Local']
            src = pkg / name
            assert src.resolve().is_relative_to(pkg.resolve()) and src.read_bytes() == f['contents'].encode(), name
            inputs[name] = digest(src)
    assert 'src/lib.rs' in inputs
    check_log(sl, log)
    files = {p.name: digest(p) for p in sorted(out_dir.glob('*.lean'))}
    for n in ('Types.lean', 'Funs.lean'):
        assert n in files and not re.search(
            rb'\b(?:sorry|axiom|admit|unsafe|opaque|extern|forward_overflowing|backward_overflowing)\b',
            (out_dir / n).read_bytes(),
        ), sl
    return {'files': files, 'inputs': inputs, 'llbc': digest(llbc_path), 'seconds': round(time.monotonic() - t0, 2)}


def verify_const_tables(src_root: Path, work_dir: Path, env: dict) -> dict:
    plan = {'BINOM': ([64, 24], 64), 'BYTE_POS': ([256, 8], 8), 'C15_9': ([4096], 16)}

    def scalar(bits):
        return {'Untagged': {'Scalar': {'Integer': {'Unsigned': bits}}}}

    def integer(bits, n):
        return {'Untagged': {'kind': {'Integer': {'Unsigned': [bits, str(n)]}}, 'ty': scalar(bits)}}

    def arr(dims, bits):
        x = scalar('U' + str(bits))
        for n in reversed(dims):
            x = {'Untagged': {'Array': [x, integer('Usize', n), None]}}
        return x

    def typed(obj, dims, bits):
        node = obj['Untagged']
        assert node['ty'] == arr(dims, bits)
        k = node['kind']
        if not dims:
            n = int(k['Integer']['Unsigned'][1])
            assert obj == integer('U' + str(bits), n)
            return n.to_bytes(bits // 8, 'little')
        if 'Repeat' in k:
            r = k['Repeat']
            assert r['count'] == integer('Usize', dims[0]) and r['value_is_sized'] is None
            return typed(r['value'], dims[1:], bits) * dims[0]
        vals = k['Array']
        assert len(vals) == dims[0]
        return b''.join(typed(x, dims[1:], bits) for x in vals)

    def run_mode(mode: str, raw: bool, release: bool) -> dict[str, bytes]:
        folder = (work_dir / 'release' if release else work_dir) / ('consts_' + mode)
        folder.mkdir(parents=True)
        flags = [
            'charon', 'cargo', '--sysroot', 'default', '--preset=aeneas',
            '--no-dedup-serialized-ast', '--consts=' + mode, '--dest-file', str(folder / 'constants.llbc'),
        ]
        for name in plan:
            flags += ['--start-from', 'crate::coding::' + name]
        flags += ['--', '--locked', '--lib', '--target', TARGET]
        if release:
            flags.append('--release')
        with tempfile.TemporaryDirectory(dir=folder, prefix='cargo-') as target:
            sp.run(flags, cwd=src_root, check=True, env=dict(env, CARGO_TARGET_DIR=target, CARGO_BUILD_JOBS='2'),
                   timeout=180, stdout=sp.DEVNULL, stderr=sp.PIPE)
        root = json.loads((folder / 'constants.llbc').read_text())
        assert root['charon_version'] == '0.1.341' and root['has_errors'] is False
        d = root['translated']
        check_profile(d, release=release)
        vals = {}
        for g in d['global_decls']:
            if not g or g['global_kind'] != 'NamedConst':
                continue
            name_node = g['item_meta']['name']
            parts = []
            while name_node:
                node = name_node['Untagged']
                s, u = node['elem']['Ident']
                assert u == 0
                parts.insert(0, s)
                name_node = node['parent']
            n = parts[-1]
            assert parts == ['blincs', 'coding', n] and n in plan and n not in vals
            info = g['item_meta']['span']['Untagged']['data']
            f = d['files'][info['file_id']]
            assert f['name'] == {'Local': 'src/coding.rs'}
            assert f['contents'].encode() == (src_root / 'src' / 'coding.rs').read_bytes()
            dims, bits = plan[n]
            if raw:
                cells = g['value']['Untagged']['kind']['RawMemory']
                assert all(list(o) == ['Value'] for o in cells)
                vals[n] = bytes(o['Value'] for o in cells)
            else:
                vals[n] = typed(g['value'], dims, bits)
        assert set(vals) == set(plan)
        return vals

    v_vals = run_mode('values', False, False)
    assert v_vals == run_mode('bytes', True, False)
    assert v_vals == run_mode('values', False, True)
    assert v_vals == run_mode('bytes', True, True)
    for i in range(4):
        s = '-- Charon --consts=values AND --consts=bytes. Little-endian integer pages.\nnamespace Source.Const\n'
        s += f'def rows{i} : Nat := 0x{v_vals["BINOM"][3072*i:3072*(i+1)][::-1].hex()}\n'
        s += f'def tail{i} : Nat := 0x{v_vals["C15_9"][2048*i:2048*(i+1)][::-1].hex()}\n'
        s += 'end Source.Const\n'
        assert (VER / 'proof' / f'Page{i}.lean').read_text() == s, f'Page{i}.lean mismatch'
    br = (
        '-- Charon --consts=values AND --consts=bytes. Little-endian integer pages.\nnamespace Source.Const\n'
        f'def positions : Nat := 0x{v_vals["BYTE_POS"][::-1].hex()}\n'
        'end Source.Const\n'
    )
    assert (VER / 'proof' / 'ByteRows.lean').read_text() == br, 'ByteRows.lean mismatch'
    return {k: sha(v) for k, v in v_vals.items()}


def verify_digest_eq(core_src: Path) -> dict:
    text = (core_src / 'src' / 'ct.rs').read_text()
    eq = text[text.index('pub(crate) fn eq_32('):]
    eq = eq[: eq.index('\n}') + 2]
    aarch = '    #[cfg(all(target_arch = "aarch64", not(miri)))]\n    {\n        let out: u64;\n'
    body = eq.split(aarch)
    assert len(body) == 2
    code = '\n'.join(l.strip() for l in body[1].splitlines() if not l.strip().startswith('//'))
    suffix = (
        'a = in(reg) a.as_ptr(),\nb = in(reg) b.as_ptr(),\na0 = out(reg) _,\na1 = out(reg) _,\n'
        'b0 = out(reg) _,\nb1 = out(reg) _,\nt = out(reg) _,\nout = lateout(reg) out,\n'
        'options(pure, readonly, nostack),\n);\n}\nout != 0\n}\n}'
    )
    assert code.startswith('unsafe {\ncore::arch::asm!(\n') and code.endswith(suffix)
    ins = code[: -len(suffix)].splitlines()[2:]
    assert len(ins) == 13
    regs = {'a0', 'a1', 'b0', 'b1', 't'}
    live = set()
    rows = []
    for i, row in enumerate(ins):
        assert row.startswith('"') and row.endswith('",')
        s = row[1:-2]
        rows.append('  -- ' + s)
        if i == 11:
            assert s == 'cmp {a0}, #0' and 'a0' in live
            rows.append('  let eq := decide (a0 = 0#64)')
            continue
        if i == 12:
            assert s == 'cset {out}, eq'
            rows.append('  let out : BitVec 64 := if eq then 1#64 else 0#64')
            continue
        m = re.fullmatch(r'ldp \{(\w+)\}, \{(\w+)\}, \[\{([ab])\}(, #16)?\]', s)
        if m:
            x, y, p, add = m.groups()
            assert x != y and {x, y} <= regs
            base = 16 if add else 0
            live |= {x, y}
            rows += [f'  let {r} := load {p} {n} (by decide)' for r, n in ((x, base), (y, base + 8))]
            continue
        op, d, x, y = re.fullmatch(r'(eor|orr) \{(\w+)\}, \{(\w+)\}, \{(\w+)\}', s).groups()
        assert d in regs and {x, y} <= live
        live.add(d)
        rows.append(f'  let {d} := {x}{" ^^^ " if op == "eor" else " ||| "}{y}')
    lean = (
        '-- Extracted by private/digest_eq.py from the AArch64 asm! template in src/ct.rs.\n'
        'module\npublic import Aeneas\n@[expose] public section\nopen Aeneas Aeneas.Std\nnamespace Source.Digest\n\n'
        'abbrev Operand := Std.Array U8 32#usize\n\n'
        'def load (p : Operand) (i : Nat) (h : i+8 ≤ 32) : BitVec 64 :=\n'
        '  (core.num.U64.from_le_bytes (.from ((p.val.drop i).take 8) (by\n'
        '    simp only [List.length_take,List.length_drop,p.property,UScalar.ofNatCore_val_eq];omega))).bv\n\n'
        'def eq32 (a b : Operand) : Bool :=\n'
        + '\n'.join(rows) + '\n  decide (out ≠ 0#64)\nend Source.Digest\n'
    )
    assert (VER / 'proof' / 'DigestBlock.lean').read_bytes() == lean.encode(), 'DigestBlock.lean mismatch'
    return {'arm64_template': sha(code.encode()), 'lean': sha(lean.encode()), 'instructions': len(ins)}


def check_dual(sl: str, dev: dict, release: dict, *, bodies: tuple[bytes, bytes] | None = None) -> None:
    assert set(dev['files']) >= {'Types.lean', 'Funs.lean'} and dev['inputs'], sl
    assert dev['inputs'] == release['inputs'], f'{sl}: dev/release inputs differ'
    expected = dev['files'].copy()
    if sl in release_profile.WRAPPING:
        assert bodies is not None
        d, r = bodies
        assert sha(d) == expected['Funs.lean']
        release_profile.audit(sl, d, r)
        expected['Funs.lean'] = sha(r)
    elif sl == 'QuickVerify':
        # Audit the only different line. This comparison is NOT a proof
        # input: each file is compiled verbatim after binding its namespace.
        assert bodies is not None
        d, r = bodies
        checked = 'let i ← WIRE_SALT_OFF + SALT_LEN'.encode()
        wrapped = 'let i ← lift (Std.Usize.wrapping_add WIRE_SALT_OFF SALT_LEN)'.encode()
        assert d.count(checked) == r.count(wrapped) == 1
        assert sha(d) == expected['Funs.lean'] and d.replace(checked, wrapped) == r
        expected['Funs.lean'] = sha(r)
    assert expected == release['files'], f'{sl}: unaudited dev/release difference'


def same_layer(normal: dict, bare: dict) -> None:
    """Only profile-for-profile byte-identical translations may share
    a binding. Matching source alone is insufficient in the presence of cfg.
    """
    assert normal['inputs'] and normal['inputs'] == bare['inputs']
    assert {'Funs.lean', 'Types.lean'} <= normal['files'].keys()
    assert normal['files'] == bare['files'], 'review the no-default translation separately'


def check_recipient(work: Path, slices: dict) -> None:
    """Read back the independent no-default builds and reconstruct the
    two ownership plans from the actual inputs supplied to Aeneas.
    """
    plans = []
    for tier in ('slices', 'release'):
        release = tier == 'release'
        for sl in BARE + SHARED:
            folder = work / tier / sl
            row = slices[sl]['release'] if release else slices[sl]
            if sl in SHARED:
                same_layer(row, row['bare'])
                row = row['bare']
                folder = folder / 'bare'
                assert all((folder / n).read_bytes() == (folder.parent / n).read_bytes() for n in row['files'])
            log = folder / 'build.log'
            flags = log.read_text().splitlines()[0].split()
            assert flags.count('--no-default-features') == 1 and flags.count('--release') == int(release)
            assert '--all-features' not in flags and '--features' not in flags
            check_log(sl, log)
            assert {p.name: digest(p) for p in folder.glob('*.lean')} == row['files']
            llbc = folder / (PLAN[sl][1] + '.llbc')
            assert digest(llbc) == row['llbc']
            data = json.loads(llbc.read_bytes())
            assert data['charon_version'] == '0.1.341' and not data['has_errors']
            check_profile(data['translated'], release)
            if sl == 'Mesh':
                lowered = folder / 'adapted' / llbc.name
                plan = mesh_lower.validate(llbc, lowered)
                assert plan == row['flow'] and plan['original'] == row['llbc']
                plans.append(plan)
    expected = mesh_lower.proof(*plans).encode()
    assert (VER / 'proof/Exits/Plans.lean').read_bytes() == expected, 'compact loop plan mismatch'


def extract_all(src_root: Path, work_dir: Path, env: dict, jobs: int = 4) -> tuple[dict, dict[str, Path]]:
    cargo_home = Path(env['CARGO_HOME']).resolve()
    index, core_src, deps = check_dependencies(src_root, cargo_home)
    consumer_dir = stage_consumer(src_root, work_dir, env)
    slice_dirs: dict[str, Path] = {}
    slice_meta: dict[str, dict] = {}

    def one(sl: str):
        d = work_dir / 'slices' / sl
        if sl in PLAN:
            meta = extract_direct_slice(sl, src_root, d, env)
        else:
            meta = extract_lower_slice(sl, src_root, consumer_dir, core_src, d, env)
        for fn in ('Types.lean', 'Funs.lean'):
            bound = bind_slice_bytes(sl, fn, (d / fn).read_bytes())
            expected = (proof_dir(sl) / fn).read_bytes()
            assert bound == expected, f'extracted {sl}/{fn} diverged from checked-in proof/{sl}/{fn}'
        # All signatures (including external templates) must match. Compile
        # the real release Funs separately for every changed function body
        # and the two byte-identical clients with new callee bindings.
        rel = work_dir / 'release' / sl
        if sl in PLAN:
            other = extract_direct_slice(sl, src_root, rel, env, release=True)
        else:
            other = extract_lower_slice(sl, src_root, consumer_dir, core_src, rel, env, release=True)
        raw = (rel / 'Funs.lean').read_bytes()
        check_dual(sl, meta, other, bodies=((d / 'Funs.lean').read_bytes(), raw))
        if sl in TEMPLATES:
            signatures(sl, d)
            signatures(sl, rel)
        other['wrapping_sites'], other['wrapping_shifts'] = release_profile.inventory(raw)
        other['functions_blake3'] = release_profile.blake3.hash(raw).hex()
        if sl == 'QuickVerify':
            assert bind_slice_bytes(sl, 'Release.lean', raw) == (proof_dir(sl) / 'Release.lean').read_bytes()
        elif sl in release_profile.MODULES:
            bound = release_profile.bind(sl, bind_slice_bytes(sl, 'Funs.lean', raw))
            other['bound_sha256'] = release_profile.write(work_dir / 'generated', sl, bound)
            other['bound_blake3'] = release_profile.blake3.hash(bound).hex()
        if sl in SHARED:
            for folder, row, release in ((d, meta, False), (rel, other, True)):
                row['bare'] = extract_direct_slice(sl, src_root, folder / 'bare', env, release=release, shared=True)
                same_layer(row, row['bare'])
        meta['release'] = other
        return sl, d, meta

    heavy = tuple(sl for sl in ('Mesh', 'Rapid', 'Masks', 'Lanes', 'Wave', 'Proofmasks', 'Office') if sl in ALL)
    schedule = list(heavy) + [sl for sl in ALL if sl not in heavy]
    assert len(schedule) == len(ALL) and set(schedule) == set(ALL)
    with ThreadPoolExecutor(max_workers=max(1, jobs)) as pool:
        futs = {pool.submit(one, sl): sl for sl in schedule}
        for fut in as_completed(futs):
            sl, d, meta = fut.result()
            slice_dirs[sl] = d
            slice_meta[sl] = meta
            replay = 'separate' if sl in release_profile.MODULES or sl == 'QuickVerify' else 'identical'
            extra = f', {replay} release {meta["release"]["seconds"]}s'
            print(f'[blincs-extract] PASS {sl} (dev {meta["seconds"]}s{extra})', flush=True)
    assert set(slice_meta) == set(ALL)
    assert {sl for sl, meta in slice_meta.items() if 'release' in meta} == set(DUAL)

    for profile in ('slices', 'release'):
        check_client_links(work_dir / profile, index)
    check_recipient(work_dir, slice_meta)
    tables = verify_const_tables(src_root, work_dir, env)
    eq_info = verify_digest_eq(core_src)
    clients = VER / 'clients.rs'
    assert (consumer_dir / 'src/lib.rs').read_bytes() == clients.read_bytes()
    for sl in ('Intake', 'Compare'):
        assert slice_meta[sl]['inputs'] == {'src/lib.rs': digest(clients)}
    examples = client_examples(src_root, consumer_dir, env)
    return {'slices': slice_meta, 'tables': tables, 'digest_eq': eq_info, 'deps': list(deps), **examples}, slice_dirs
