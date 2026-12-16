"""End-to-end Rust -> BLINCS spec -> SLINCS-128 -> SlincsV2Capped MU-EUF-CMA
Lean 4 verification driver for servil-software-factory/blincs.

Run from the repository root:
    python3 tools/verify/check.py [OUTPUT_DIR]
"""
from __future__ import annotations

import argparse
from array import array
from collections import Counter, deque
from concurrent.futures import ThreadPoolExecutor
from graphlib import TopologicalSorter
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess as sp
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
VER = ROOT / 'tools' / 'verify'
sys.path.insert(0, str(VER))
import extract_lib
import release_profile
from run import fresh_dir

MODULES = 407
RUST = '739adecd444342128b4ef32cbbd8352856cb1651'
CHARON = '0.1.341'
AENEAS = 'nightly-2026.12.12-b89ab1e'
LEAN = '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}

CORE_MODS = (
    'S1_Formal SlincsV2Fors SlincsV2Reduction SlincsV2EndToEnd SlincsV2Prob '
    'SlincsV2MuNa SlincsV2Log SlincsV2Registration SlincsV2Views SlincsV2Sampling '
    'SlincsV2Targets SlincsV2Capped SlincsV2Wire'
).split()

BASE_MODS = (
    'Adapters Blincs/Types Blincs/FunsExternal Blincs/Funs Selector/Types Selector/FunsExternal Selector/Funs '
    'BlincsVerify/TypesExternal BlincsVerify/Types BlincsVerify/FunsExternal BlincsVerify/Funs '
    'Masks/Types Masks/FunsExternal Masks/Funs Active/Types Active/FunsExternal Active/Funs '
    'Words Addresses Octets Select Coordinates Slices MerklePair Layout For Contract Fused Group Layers Verifier '
    'Refold Seeds Step ActiveProof Satisfiable Security Audit'
).split()

REF_MODS = (
    'Spec/Blake3 Compress Hash Digits Tree Core API CompressProof PackProof HashProof Spec '
    'NodeProof VerifyProof SignProof Correctness Game'
).split()

ROOTS = (
    'Source.Hardware.end_to_end Source.Hardware.mu_euf Source.Hardware.agreement '
    'Source.Hardware.deployment Source.Hardware.same_event Source.Hardware.compare Source.Hardware.model_eq '
    'Source.Optimized.Loans.transcript Source.Optimized.Loans.starts Source.Optimized.generate_error '
    'Source.Startup.ready_bound Source.Startup.value Source.Startup.foreign_owner '
    'Source.Guards.wrong_length Source.Guards.accepted_lengths Source.Guards.draw_failure '
    'Source.Guards.checked_release Source.Guards.imprint_checked Source.Guards.host_gate '
    'Source.Hardening.compare Source.Hardening.split_sign Source.Hardening.gate_reply '
    'Source.Hardening.disagree Source.Hardening.public_result Source.Hardening.imprint_checked '
    'Source.Hardware.both_gates Source.Hardware.gated_roundtrip '
    'Source.BlockRoute.hash Source.BlockRoute.compress Source.SliceCalls.derive '
    'Source.QuickRoute.profiles Source.QuickRoute.dispatch Source.QuickRoute.short '
    'Source.SingleBlock.unavailable Source.SingleBlock.boot Source.SingleBlock.signing '
    'Source.SingleBlock.hardened_signing Source.SingleBlock.verification Source.SingleBlock.offline_verify '
    'Source.SingleBlock.same_block Source.SingleBlock.candidate Source.SingleBlock.roundtrip'
).split()

ROOTS.extend('Source.Profile.' + name for name in '''
    Keeps.unsigned_count Keeps.signed_count Keeps.iterate Root.pair_host Root.pair_standalone
    Standalone.decision Host.decision Intake.agreement Signing.hardened Memory.start
    Top.build Forest.sign Trees.sign Work.project_make Work.project_forest Work.project_trees
    Carry.erase_boot Carry.erase_generate Carry.erase_step Carry.erase_imprint Office.same
    Startup.observed End.generate_error End.exchange Trial.transcript Game.same_event Game.mu_euf Game.deployment
    Checks.framing Checks.lengths Checks.checked Offline.signing Offline.verification Offline.unavailable
    Offline.candidate Offline.roundtrip
    Pin.host_parts Pin.standalone_parts Pin.identity Pin.host_eq Pin.standalone_eq
    Pin.host_gate Pin.standalone_gate Pin.accepted Pin.bound Pin.comparisons
    Pin.profiles Pin.agreement Pin.decision Pin.exchange
'''.split())

ROOTS.extend('Source.Stream.' + name for name in '''
    total push refused fits ignored overflow arbitrary pass recheck derivation signing
    accepted replay collision drawFailure firstError secondError changed verify profiles
    stable sameVerdict possibleDigest exchange decision everyReply secondBytes changedBytes
'''.split())

ROOTS.extend('Source.Compact.' + name for name in '''
    compare install loaded mismatch profiles roundtrip any_root from_host transfer
    wrong_root submitted checked imprint preserve step path of_path split_leaf checks
    slot_set locality Path.compare stable receipt restored linked
    Exits.checked Exits.wrapping keepsSalt writeSalt sites carried
    Mesh.invariant Mesh.record Mesh.sibling Mesh.raw Mesh.live Mesh.stack Mesh.leaves Mesh.quads
    Mesh.records Mesh.kept Mesh.same Bare.select Bare.fields Bare.cold Bare.challenge Bare.checked
    Bare.trees Bare.derive Bare.judge Bare.preserveInputs Bare.preserveCheck Bare.issued Bare.recheck
    Bare.replay Bare.loadedKey Bare.values Bare.bound Bare.message Bare.decision Bare.decision_dev
    Bare.opened Bare.receives Bare.deliver Bare.exchange Bare.devValid Bare.portable_iff
    Bare.sameLoad Bare.hostPacket Bare.rejected Bare.sent
'''.split())

REQUIRED_CHAIN = (
    'rust_host.Signet.from_seed rust_host.Signet.imprint rust_host.Signet.id rust_host.SignetId.verify '
    'rust_host.SignetId.verify_bytes blincs_verify.SignetId.verify rust_farms.one_time.build_top_cache '
    'rust_farms.one_time.sign_hypertree_host rust_farms.few_time.fors_sign_host '
    'rust_lanes.one_time.gen_wots_leaves_tile rust_rapid.one_time.verify_wots_layer_with '
    'rust_wave.verify_wots_slice_with rust_bin.coding.wots_mt_unrank_active '
    'rust_intake.host rust_intake.standalone rust_issue.Signet.generate '
    'rust_office.throughput.TreeHasher.new rust_office.throughput.TreeHasher.hash '
    'rust_office.throughput.TreeHasher.hash_long rust_office.throughput.aarch64_parent_compress '
    'rust_office.hasher.le_bytes Source.Hardware.Encoding.le_bytes Source.Hardware.Encoding.parent '
    'Source.Hardware.Values.message rust_office.convenience.hash_with Source.Const.exactTables '
    'Source.Hardware.forwarding Source.Hardware.Values.lower Source.Digest.replacement '
    'Blincs.keygen Blincs.sign Blincs.verify Blincs.Game.refines Blincs.Game.euf_bound '
    'Review.Transfer.implementation_bound SlincsV2Prob.Capped.slincs128_packed_capped_mu_suf_cma'
).split()

# Follow the actual release deployment, including the way returned workspace
# fields, caller-visible results and the source level reduction are related.
RELEASE_CHAIN = tuple('''
    Source.Profile.Game.mu_euf Source.Profile.Game.same_event Source.Profile.Trial.transcript
    Source.Profile.End.boot Source.Profile.End.imprint Source.Profile.Carry.erase_boot
    Source.Profile.Carry.erase_generate Source.Profile.Carry.erase_step Source.Profile.Carry.erase_imprint
    Source.Profile.Work.project_make Source.Profile.Work.project_forest Source.Profile.Work.project_trees
    Source.Profile.Memory.start Source.Profile.Signing.hardened Source.Profile.Keeps.iterate
    Source.Profile.Keeps.signed_count Source.Profile.Keeps.unsigned_count
    rust_storage.release.one_time.WotsTileScratch.new rust_storage.release.few_time.ForsTreeScratch.new_boxed
    rust_issue.release.Signet.generate rust_host.release.Signet.from_seed
    rust_host.release.Signet.id rust_host.release.Signet.imprint rust_host.release.Signet.sign_once
    rust_host.release.one_time.verify_core rust_host.release.SignetId.verify_bytes
    rust_intake.release.host rust_intake.release.standalone blincs_verify.release.SignetId.verify
    blincs_verify.release.verify_slice_from_x selector.release.parse_selector
    rust_wave.release.verify_wots_slice_with rust_active.release.wots_mt_unrank_active
    blincs_masks.release.wots_mt_unrank_masks rust_bin.release.coding.wots_mt_unrank_active
    rust_rapid.release.one_time.verify_wots_layer_with blincs.release.coding.parse_selector
    rust_farms.release.one_time.build_top_cache rust_farms.release.one_time.sign_hypertree_host
    rust_farms.release.few_time.fors_sign_host rust_farms.release.one_time.build_dyn_layer_256
    rust_farms.release.one_time.wots_sign_host_layer rust_cache.release.one_time.TopCache.auth_verified
    rust_lanes.release.one_time.gen_wots_leaves_tile rust_digits.release.coding.wots_mt_unrank
    rust_proofmasks.release.coding.wots_mt_unrank_masks rust_office.release.throughput.TreeHasher.new
    rust_office.release.throughput.TreeHasher.hash rust_office.release.throughput.TreeHasher.hash_long
    rust_office.release.throughput.aarch64_parent_compress rust_office.release.hasher.le_bytes
    rust_office.release.convenience.hash_with rust_startup.release.self_test.ensure
    rust_startup.release.platform.Platform.detect rust_startup.release.platform.Platform.record
    Source.Profile.Startup.ensure Source.Profile.Office.same Source.Profile.Office.long
    Source.Const.active Source.Const.direct Source.Const.pascal Source.Digest.replacement
    Blincs.keygen Blincs.sign Blincs.verify Blincs.Game.refines Blincs.Game.euf_bound
    Review.Transfer.implementation_bound SlincsV2Prob.Capped.slincs128_packed_capped_mu_suf_cma
'''.split())

# These are definition paths, not paths through the simulation theorems.
# The proofs are *supposed* to depend on dev. The release execution itself
# must not accidentally resolve a cut to a dev function of the same name.
MESH = 'rust_mesh.release.few_time.fors_sign_compact'
NESTED_LOOPS = tuple(MESH + loop + suffix for loop in (
    '_loop0', '_loop0_loop0', '_loop0_loop0_loop0', '_loop0_loop0_loop1', '_loop0_loop0_loop1_loop0',
) for suffix in ('', '.body'))
EXECUTIONS = {
    'Source.Compact.Bare.send': tuple('''
        Source.Compact.Bare.workers Source.Compact.Bare.service rust_restore.release.SignetId.from_bytes
        rust_restore.release.compact.CompactSignet.try_from_seed_and_id
        rust_restore.release.compact.CompactSignet.imprint_into rust_restore.release.compact.CompactSignet.sign_once
        rust_mesh.release.few_time.fors_sign_compact rust_relay.release.content.derive_r_x_from_slice
        rust_relay.release.one_time.verify_core rust_office.release.convenience.hash_with
    '''.split()),
    'Source.Compact.Bare.workers': (MESH, *NESTED_LOOPS, 'rust_relay.release.content.derive_r_x_from_slice',
        'rust_relay.release.content.hash_message_slice', 'rust_relay.release.one_time.verify_core',
        'rust_relay.release.one_time.verify_core_loop0.body', 'rust_relay.release.one_time.verify_core_loop1.body',
        'blincs.release.coding.parse_selector', 'rust_mesh.few_time.fold_fors_quad',
        'rust_mesh.params.SecretKey.fors_prf_range', 'rust_mesh.engine.HashEngine.compress_chains_16_strided'),
    'Source.Compact.Bare.service': ('Source.Profile.Office.linked', 'Source.Profile.Rapid.install',
        'rust_office.release.convenience.hash_with', 'rust_rapid.release.one_time.verify_wots_layer_with',
        'rust_bin.release.coding.wots_mt_unrank_active'),
    'Source.Compact.Bare.receive': tuple('''
        rust_restore.release.SignetId.from_bytes rust_relay.release.SignetId.verify_bytes
        rust_relay.release.SignetId.split rust_relay.release.content.hash_message_slice
        rust_relay.blake3_servil_core.convenience.hash_with rust_office.release.convenience.hash_with
        rust_relay.release.one_time.verify_core rust_relay.release.one_time.verify_core_loop0.body
        rust_relay.release.one_time.verify_core_loop1.body rust_relay.release.params.ct_eq_16
        rust_rapid.release.one_time.verify_wots_layer_with rust_bin.release.coding.wots_mt_unrank_active
    '''.split()),
    'Source.Compact.Bare.Portable': tuple('''
        Source.Compact.Bare.receive rust_relay.release.SignetId.verify_bytes
        rust_intake.release.host rust_intake.release.standalone
        rust_intake.release.pinned_host rust_intake.release.pinned_standalone
        rust_host.release.SignetId.verify rust_host.release.SignetId.verify_bytes blincs_verify.release.SignetId.verify
        Source.Profile.Pin.desktop Source.Profile.Pin.standalone
    '''.split()),
    'rust_restore.release.compact.CompactSignet.from_seed_and_id': tuple('''
        rust_restore.release.compact.CompactSignet.try_from_seed_and_id
        rust_restore.release.params.ensure_init rust_restore.release.params.SecretKey.from_keypair_seed
        rust_restore.release.params.t_sk_prf rust_restore.release.engine.HashEngine.compress_at
        rust_restore.release.SignetId.as_bytes rust_restore.release.params.PublicKey.new
        rust_restore.release.params.ct_eq_32
        rust_compare.blake3_servil_core.Hash.Insts.CoreCmpPartialEqArrayU832.eq Source.Digest.eq32
    '''.split()),
    'rust_restore.release.compact.CompactSignet.id': (
        'rust_restore.release.params.PublicKey.pk_bytes', 'rust_restore.release.SignetId.from_bytes',
    ),
    'rust_restore.release.compact.CompactSignet.imprint_into': tuple('''
        rust_restore.content.derive_r_x_from_slice rust_restore.release.compact.CompactSignet.sign_from_r_x
        rust_restore.release.compact.CompactSignet.sign_once rust_restore.release.params.ct_eq_16
        rust_restore.release.params.PublicKey.impl.root rust_restore.release.coding.parse_selector
        blincs.release.coding.parse_selector rust_restore.release.params.HtCoords.from_j
        rust_host.release.params.HtCoords.from_j rust_restore.few_time.fors_sign_compact
        rust_restore.compact.stream_subtree_compact rust_restore.release.params.COMPACT_CACHE_SUB_LEAVES
        rust_restore.release.params.WIRE_L2_AUTH_OFF rust_restore.release.params.top_heap_slot
        rust_restore.release.compact.CompactSignet.sign_once_loop
        rust_restore.release.compact.CompactSignet.sign_once_loop.body
        rust_restore.release.one_time.pack_merkle_pair rust_host.release.params.t_ht_node
        rust_restore.release.engine.HashEngine.compress_at_n rust_restore.one_time.verify_core
    '''.split()),
    'Source.Profile.Pin.desktop': tuple('''
        rust_intake.release.blincs.SignetId.from_bytes rust_intake.release.pinned_host
        rust_intake.release.blincs.SignetId.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from
        rust_intake.release.blincs.SignetId.Insts.CoreCmpPartialEqSignetId.eq
        rust_intake.release.blincs.params.ct_eq_48 rust_intake.release.blincs.params.ct_eq_32
        rust_intake.release.blincs.params.ct_eq_16 rust_intake.release.blake3_servil_core.Hash.from_bytes
        rust_compare.blake3_servil_core.Hash.Insts.CoreCmpPartialEqArrayU832.eq Source.Digest.eq32
        rust_intake.release.blincs.Imprint.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from
        rust_intake.release.blincs.SignetId.verify rust_host.release.SignetId.verify_bytes
        rust_host.release.one_time.verify_core
    '''.split()),
    'Source.Profile.Pin.standalone': tuple('''
        rust_intake.release.blincs_verify.SignetId.from_bytes rust_intake.release.pinned_standalone
        rust_intake.release.blincs_verify.SignetId.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from
        rust_intake.release.blincs_verify.SignetId.Insts.CoreCmpPartialEqSignetId.eq
        rust_intake.release.blincs_verify.ct_eq_48 rust_intake.release.blincs_verify.ct_eq_16
        rust_intake.release.blake3_servil_core.Hash.from_bytes
        rust_compare.blake3_servil_core.Hash.Insts.CoreCmpPartialEqArrayU832.eq Source.Digest.eq32
        rust_intake.release.blincs_verify.SignetId.verify blincs_verify.release.SignetId.verify
        blincs_verify.release.verify_slice_from_x
    '''.split()),
    'Source.Stream.issue': tuple('''
        rust_streams.release.Signet.imprint_with rust_streams.release.content.derive_r_x_from_stream
        rust_streams.release.content.hash_message_with rust_streams.release.content.hash_message_with_recheck
        rust_streams.release.content.Sink.new rust_streams.release.params.ct_eq_32
        Source.Stream.services Source.Stream.link Source.Profile.Carry.workers
        rust_host.release.params.SecretKey.derive_k_salt rust_host.release.params.PublicKey.derive_k_msg
        rust_host.release.params.PublicKey.finalize_h_msg rust_host.release.Signet.sign_from_r_x
        rust_host.release.Signet.sign_once rust_host.release.one_time.verify_core
    '''.split()),
    'Source.Stream.inspect': tuple('''
        rust_streams.release.SignetId.verify_with rust_streams.release.content.hash_message_with
        rust_streams.release.engine.HashEngine.compress_at Source.Stream.services Source.Stream.link
        rust_host.release.SignetId.split rust_host.release.params.t_k_msg rust_host.release.params.t_h_msg_fin
        rust_host.release.one_time.verify_core
    '''.split()),
    'Source.Stream.model': tuple('''
        Source.Stream.Trace.run Source.Stream.updates rust_streams.release.content.Sink.update
        rust_streams.release.content.Sink.push rust_streams.release.content.Sink.push_loop
        rust_streams.release.content.Sink.push_loop.body rust_streams.blake3_servil_core.incremental.Hasher.update
    '''.split()),
    'Source.Profile.Game.fresh': tuple('''
        Source.Profile.Memory.prepare Source.Profile.Trial.populate Source.Profile.Trial.play
        Source.Profile.Trial.published Source.Profile.Trial.issued Source.Profile.Carry.generate
        Source.Profile.Carry.imprint Source.Profile.Work.make Source.Profile.Work.forest Source.Profile.Work.trees
        rust_storage.release.one_time.WotsTileScratch.new rust_storage.release.few_time.ForsTreeScratch.new_boxed
        rust_issue.release.params.ensure_init rust_host.release.params.SecretKey.from_keypair_seed
        rust_host.release.Signet.id rust_intake.release.blincs.SignetId.as_bytes rust_intake.release.blincs.Imprint.as_bytes
        rust_host.release.content.derive_r_x_from_slice rust_host.release.one_time.verify_core
        rust_intake.release.host rust_intake.release.standalone rust_host.release.SignetId.verify_bytes
        blincs_verify.release.SignetId.verify blincs_verify.release.verify_slice_from_x
        selector.release.parse_selector blincs.release.coding.parse_selector
        rust_wave.release.verify_wots_slice_with rust_active.release.wots_mt_unrank_active
        blincs_masks.release.wots_mt_unrank_masks rust_rapid.release.one_time.verify_wots_layer_with
        rust_bin.release.coding.wots_mt_unrank_active rust_cache.release.one_time.TopCache.auth_verified
        rust_farms.release.one_time.build_top_cache_loop rust_farms.release.one_time.build_dyn_layer_256
        rust_farms.release.one_time.wots_sign_host_layer rust_farms.release.few_time.fold_fors_quad
        rust_lanes.release.one_time.gen_wots_leaves_tile rust_digits.release.coding.wots_mt_unrank
        rust_proofmasks.release.coding.wots_mt_unrank_masks
    '''.split()),
    'Source.Profile.Carry.workers': ('rust_farms.release.one_time.build_top_cache',
        'rust_farms.release.few_time.fors_sign_host', 'rust_farms.release.one_time.sign_hypertree_host',
        'rust_lanes.release.one_time.gen_wots_leaves_tile'),
    'Source.Profile.Signing.gate': ('rust_host.release.content.derive_r_x_from_slice',
        'rust_host.release.params.SecretKey.derive_k_salt', 'rust_host.release.content.hash_message_slice',
        'rust_host.release.params.PublicKey.derive_k_msg', 'rust_host.release.params.PublicKey.finalize_h_msg',
        'rust_host.release.Signet.sign_once', 'rust_host.release.one_time.verify_core'),
    'Source.Profile.Intake.install': ('Source.Profile.Rapid.install', 'Source.Profile.Standalone.install',
        'rust_rapid.release.one_time.verify_wots_layer_with', 'rust_wave.release.verify_wots_slice_with',
        'rust_bin.release.coding.wots_mt_unrank_active', 'rust_active.release.wots_mt_unrank_active',
        'blincs_masks.release.wots_mt_unrank_masks'),
    'Source.Profile.Offline.scope': ('Source.Profile.Office.linked', 'Source.SingleBlock.onCore',
        'rust_office.release.throughput.TreeHasher.hash', 'rust_office.release.throughput.TreeHasher.hash_long'),
    'Source.Profile.Office.linked': ('rust_office.release.initialize', 'rust_office.release.throughput.TreeHasher.new',
        'rust_office.release.throughput.TreeHasher.hash_long', 'rust_office.release.throughput.TreeHasher.compress_at',
        'rust_office.release.throughput.aarch64_parent_compress', 'rust_office.release.Hash.as_bytes'),
    'Source.Profile.Startup.boot': ('rust_startup.release.self_test.ensure',
        'rust_startup.release.platform.Platform.detect', 'rust_startup.release.platform.Platform.record'),
}


def dev_bodies() -> set[str]:
    """Exclude development function bodies, not the shared types and adapters."""
    names = set()
    for sl in release_profile.MODULES:
        text = (extract_lib.proof_dir(sl) / 'Funs.lean').read_text()
        (ns,) = re.findall(r'^namespace (\w+)$', text, re.M)
        code = re.sub(r'/-.*?-/', '', text, flags=re.S)
        local = re.findall(r'\b(?:impl_def|def)\s+([\w.«»]+)', code)
        assert local, sl
        names.update(ns + '.' + n.replace('«', '').replace('»', '') for n in local)
    return names


# Safety claims are separate from the capped experiment. Require paths
# from their own exported roots, not just membership in the same export.
SAFETY_CHAINS = {
    **{'Source.Compact.Exits.' + key: tuple('Source.Compact.Exits.' + name for name in (
        key + 'In', key + 'Out', 'Preserved', 'Program.unroll', 'Code.expand', 'Tree.paths'))
        for key in ('checked', 'wrapping')},
    'Source.Compact.Mesh.kept': (MESH, *NESTED_LOOPS, 'Source.Compact.Mesh.invariant',
        'Source.Compact.Mesh.records', 'Source.Compact.Mesh.quads', 'Source.Compact.Mesh.leaves',
        'Source.Compact.Mesh.raw', 'Source.Compact.Mesh.stack', 'Source.Compact.Mesh.live',
        'Source.Compact.Mesh.record', 'Source.Compact.Mesh.sibling', 'Source.Compact.keepsSalt'),
    'Source.Compact.Bare.exchange': tuple('''
        Source.Compact.Bare.service Source.Compact.Bare.localOnly Source.Compact.Bare.workers
        Source.Compact.Bare.bound Source.Compact.Bare.loadedKey Source.Compact.Bare.values
        Source.Compact.Bare.recheck Source.Compact.Bare.issued Source.Compact.Bare.checked
        Source.Compact.Bare.challenge Source.Compact.Bare.decision Source.Compact.Bare.deliver
        Source.Compact.Bare.Portable Source.Compact.loaded Source.Compact.carried Source.Compact.writeSalt
        Source.Compact.keepsSalt Source.Compact.imprint Source.Compact.checks Source.Compact.Mesh.kept
        Source.Profile.Office.law Source.Profile.Rapid.wots Source.Profile.Host.decision
        Source.Profile.Pin.decision Source.Profile.Intake.agreement Blincs.verify Review.Transfer.sig
    '''.split()),
    'Source.Compact.Bare.devValid': tuple('''
        Source.Compact.Bare.dev Source.Compact.Bare.replay Source.Compact.Bare.preserveInputs
        Source.Compact.Bare.preserveCheck Source.Compact.Bare.decision_dev Source.Compact.Mesh.same
        Source.Compact.preserve rust_mesh.few_time.fors_sign_compact rust_relay.content.derive_r_x_from_slice
        rust_relay.one_time.verify_core rust_restore.compact.CompactSignet.imprint_into
    '''.split()),
    'Source.Compact.Bare.message': ('rust_relay.release.content.hash_message_slice',
        'rust_office.release.convenience.hash_with', 'Source.Compact.Bare.cold'),
    'Source.Compact.Bare.portable_iff': ('Source.Compact.Bare.receives', 'Source.Compact.Bare.opened',
        'Source.Hardware.Values.lower', 'Source.Compact.Bare.deliver', 'Blincs.verify'),
    'Source.Compact.Bare.hostPacket': ('Source.Profile.End.exchange', 'Source.Compact.from_host',
        'Source.Compact.Bare.sameLoad', 'Source.Compact.Bare.deliver', 'Source.Compact.roundtrip',
        'rust_host.release.Signet.imprint', 'rust_restore.release.compact.CompactSignet.try_from_seed_and_id'),
    'Source.Compact.Bare.rejected': ('Source.Compact.loaded', 'Source.Compact.mismatch',
        'Source.Compact.Bare.send', 'Source.Compact.Bare.opened'),
    'Source.Compact.Bare.sent': ('Source.Compact.Bare.exchange', 'Source.Compact.Bare.send',
        'Source.Compact.Mesh.kept', 'Source.Compact.Bare.Portable', 'Blincs.verify'),
    'Source.Compact.loaded': tuple('''
        Source.Compact.install Source.Compact.expand Source.Compact.compare Source.Digest.compared
        Source.Compact.privatePart Source.Compact.publicPart Source.Compact.handle
        rust_restore.release.compact.CompactSignet.try_from_seed_and_id
    '''.split()),
    'Source.Compact.mismatch': ('Source.Compact.install', 'rust_restore.release.compact.CompactSignet.from_seed_and_id'),
    'Source.Compact.any_root': ('Source.Compact.loaded', 'Source.Compact.roundtrip', 'Source.Compact.encode',
        'rust_restore.release.compact.CompactSignet.id'),
    'Source.Compact.transfer': tuple('''
        Source.Compact.from_host Source.Compact.withoutCache Source.Compact.roundtrip
        Source.Profile.End.boot Source.Profile.End.identifier Source.Profile.Office.linked
        rust_host.release.Signet.from_seed rust_host.release.Signet.id
        rust_restore.release.compact.CompactSignet.try_from_seed_and_id
    '''.split()),
    'Source.Compact.checks': tuple('''
        Source.Compact.Auth Source.Compact.path Source.Compact.Path.length Source.Compact.step
        Source.Compact.heap_slot Source.Compact.window Source.Compact.compress Source.Compact.low_window
        Source.Compact.split_leaf Source.Compact.selector Source.Compact.coordinates Source.Compact.target
        Source.Compact.compare16 Source.Compact.bucket Source.Compact.children SlincsV2S1.tHtNode
        rust_restore.release.compact.CompactSignet.sign_once
        rust_restore.release.compact.CompactSignet.sign_once_loop.body
    '''.split()),
    'Source.Compact.of_path': ('Source.Compact.step', 'rust_restore.release.compact.CompactSignet.sign_once_loop'),
    'Source.Compact.restored': tuple('''
        Source.Compact.roundtrip Source.Compact.profiles Source.Compact.preserve Source.Compact.receipt
        Source.Compact.imprint Source.Compact.checked Source.Compact.submitted Source.Compact.checks
        rust_restore.compact.CompactSignet.imprint_into rust_restore.release.compact.CompactSignet.imprint_into
    '''.split()),
    'Source.Compact.slot_set': ('Source.Compact.slots', 'Source.Compact.siblings', 'Source.Compact.leaf_lt'),
    'Source.Compact.locality': ('Source.Compact.slots', 'Source.Compact.step', 'Source.Compact.split_leaf',
        'rust_restore.release.compact.CompactSignet.sign_once'),
    'Source.Compact.stable': tuple('''
        Source.Compact.agreement Source.Compact.Path.compare Source.Compact.Collision
        Source.Compact.imprint Source.Compact.checks Source.Compact.locality
    '''.split()),
    'Source.Compact.linked': tuple('''
        Source.Compact.stable Source.Compact.SameParent Source.trunc Source.Profile.Office.law
        Source.Profile.Office.linked rust_office.release.throughput.TreeHasher.compress_at
        Blincs.Spec.xof Blake3.keyed_hash SlincsV2Prob.Sample.halves
    '''.split()),
    'Source.Profile.Pin.bound': tuple('''
        Source.Profile.Pin.accepted Source.Profile.Pin.host_gate Source.Profile.Pin.standalone_gate
        Source.Profile.Checks.lengths Source.Profile.Pin.host_eq Source.Profile.Pin.standalone_eq
        Source.Profile.Pin.identity Source.Profile.Pin.host_parts Source.Profile.Pin.standalone_parts
        Source.Digest.compared Source.Digest.exact_block
        rust_intake.release.blincs.params.ct_eq_48 rust_intake.release.blincs_verify.ct_eq_48
        rust_intake.release.pinned_host rust_intake.release.pinned_standalone
    '''.split()),
    'Source.Profile.Pin.decision': tuple('''
        Source.Profile.Pin.profiles Source.Profile.Pin.agreement Source.Profile.Pin.desktop
        Source.Profile.Pin.standalone Source.Profile.Intake.agreement Source.Profile.Office.linked
        rust_intake.pinned_host rust_intake.pinned_standalone rust_intake.release.pinned_host
        rust_intake.release.pinned_standalone Source.Profile.Pin.expected Blincs.verify
    '''.split()),
    'Source.Profile.Pin.exchange': tuple('''
        Source.Profile.Pin.decision Source.Profile.End.exchange Source.Profile.Carry.generate
        rust_host.release.Signet.from_seed rust_host.release.Signet.id rust_host.release.Signet.imprint
        Blincs.keygen Blincs.sign Blincs.verify
    '''.split()),
    'Source.Stream.profiles': (
        'rust_streams.Signet.imprint_with', 'rust_streams.release.Signet.imprint_with',
        'rust_streams.SignetId.verify_with', 'rust_streams.release.SignetId.verify_with',
        'rust_streams.content.Sink.update', 'rust_streams.release.content.Sink.update', 'Source.Stream.wrapped',
    ),
    'Source.Stream.overflow': (
        'Source.Stream.ignored', 'Source.Stream.refused', 'Source.Stream.push', 'Source.Stream.total',
        'rust_streams.release.content.Sink.update', 'rust_streams.release.content.Sink.push_loop.body',
    ),
    'Source.Stream.accepted': (
        'Source.Stream.signing', 'Source.Stream.derivation', 'Source.Stream.pass', 'Source.Stream.recheck',
        'Source.Stream.written', 'Source.Stream.fits', 'Source.Stream.tooLong', 'Source.Stream.overflow',
        'rust_streams.release.content.derive_r_x_from_stream', 'rust_streams.release.params.ct_eq_32',
        'Source.Digest.compared', 'rust_streams.release.content.hash_message_with_recheck',
    ),
    'Source.Stream.changedBytes': (
        'Source.Stream.accepted', 'Source.Stream.issue', 'Source.Stream.Keyed', 'Blincs.Spec.hash',
        'rust_host.release.params.SecretKey.derive_k_salt', 'Blake3.keyed_hash',
    ),
    'Source.Stream.secondBytes': (
        'Source.Stream.replay', 'Source.Stream.arbitrary', 'Source.Stream.stable', 'Source.Stream.accepted',
        'Source.Profile.End.imprint', 'Source.Profile.Checks.checked', 'rust_host.release.Signet.sign_once',
        'rust_host.release.one_time.verify_core', 'Blincs.Spec.sig',
    ),
    'Source.Stream.everyReply': (
        'Source.Stream.decision', 'Source.Stream.sameVerdict', 'Source.Stream.verify', 'Source.Stream.pass',
        'Source.Profile.Host.decision', 'rust_streams.release.SignetId.verify_with',
        'rust_host.release.SignetId.verify_bytes', 'Blincs.verify',
    ),
    'Source.Stream.exchange': (
        'Source.Stream.issue', 'Source.Stream.inspect', 'Source.Stream.stable', 'Source.Stream.sameVerdict',
        'Source.Profile.End.exchange', 'Source.Profile.Office.linked', 'Source.Profile.Carry.generate',
        'rust_streams.release.Signet.imprint_with', 'rust_streams.release.SignetId.verify_with',
        'rust_host.release.Signet.from_seed', 'rust_host.release.Signet.sign_from_r_x',
        'rust_host.release.one_time.verify_core', 'Blincs.sign',
    ),
    'Source.Profile.Checks.lengths': (
        'Source.Profile.Checks.framing', 'rust_intake.release.host', 'rust_intake.release.standalone',
        'rust_intake.release.blincs.SignetId.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from',
        'rust_intake.release.blincs_verify.SignetId.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from',
        'rust_intake.release.blincs.Imprint.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from',
    ),
    'Source.Profile.Checks.checked': (
        'Source.Profile.Signing.ordinary', 'Source.Guards.imprint_checked', 'rust_host.release.Signet.imprint',
        'rust_host.release.Signet.sign_from_r_x', 'rust_host.release.Signet.sign_once',
        'rust_host.release.content.derive_r_x_from_slice', 'rust_host.release.one_time.verify_core',
    ),
    'Source.Profile.Offline.signing': (
        'Source.Profile.Office.same', 'Source.SingleBlock.message', 'Source.Profile.Carry.erase_imprint',
        'Source.Profile.Signing.hardened', 'rust_host.release.Signet.imprint', 'rust_harden.Signet.imprint',
        'Source.Profile.Work.forest', 'Source.Profile.Work.trees', 'rust_host.release.content.hash_message_slice',
    ),
    'Source.Profile.Offline.candidate': (
        'Source.Profile.Offline.verification', 'Source.Profile.Intake.agreement', 'Source.SingleBlock.failures',
        'rust_intake.release.host', 'rust_intake.release.standalone', 'rust_host.release.SignetId.verify_bytes',
        'blincs_verify.release.SignetId.verify', 'Blincs.verify',
    ),
    'Source.Profile.Offline.roundtrip': (
        'Source.Profile.End.exchange', 'Source.Profile.Offline.signing', 'Source.Profile.Offline.verification',
        'Source.SingleBlock.failures', 'Source.Profile.Office.linked', 'Source.Profile.Carry.generate',
        'Source.Profile.Carry.imprint', 'rust_host.release.Signet.imprint', 'rust_harden.Signet.imprint',
        'rust_intake.release.host', 'rust_intake.release.standalone', 'Blincs.keygen', 'Blincs.sign',
    ),
    'Source.Profile.Intake.agreement': (
        'rust_intake.release.host', 'rust_intake.release.standalone', 'Source.Profile.Host.result',
        'Source.Profile.Standalone.result', 'Source.Profile.Rapid.wots', 'Source.Profile.Standalone.wots',
        'rust_bin.release.coding.wots_mt_unrank_active', 'rust_active.release.wots_mt_unrank_active',
        'rust_host.release.SignetId.verify_bytes', 'blincs_verify.release.SignetId.verify', 'Blincs.verify',
    ),
    'Source.Profile.End.exchange': (
        'Source.Profile.End.boot', 'Source.Profile.End.imprint', 'Source.Profile.Intake.agreement',
        'Source.Profile.Carry.issue', 'Source.Profile.Carry.load', 'Source.Profile.Signing.core',
        'Source.Profile.Work.make_step', 'Source.Profile.Work.forest_step', 'Source.Profile.Work.trees_step',
        'rust_host.release.Signet.from_seed', 'rust_host.release.Signet.imprint', 'rust_harden.Signet.imprint',
        'rust_issue.release.Signet.generate', 'rust_host.release.SignetId.verify_bytes',
        'rust_intake.release.host', 'rust_intake.release.standalone', 'Blincs.keygen', 'Blincs.sign',
    ),
    'Source.Profile.Startup.observed': ('rust_startup.release.self_test.ensure',
        'rust_startup.release.platform.with_platform', 'Source.Startup.observed'),
    'Source.Guards.accepted_lengths': ('Source.Guards.wrong_length', 'rust_intake.host', 'rust_intake.standalone'),
    'Source.Guards.imprint_checked': ('rust_barrier.Signet.imprint', 'Source.Guards.checked_release',
                                     'rust_barrier.Signet.sign_once', 'rust_barrier.one_time.verify_core'),
    'Source.Hardening.disagree': ('Source.Hardening.gate_reply', 'Source.Hardening.compare',
                                  'rust_harden.Signet.sign_from_r_x_loop.body', 'rust_harden.params.IMPRINT_LEN'),
    'Source.Hardware.gated_roundtrip': (
        'Source.Hardware.both_gates', 'Source.Hardware.exchange', 'Source.Guards.host_gate',
        'Source.Hardening.public_result', 'Source.Hardening.split_sign', 'Source.Hardening.gate_reply',
        'rust_harden.Signet.imprint', 'rust_host.Signet.imprint', 'rust_harden.one_time.verify_core',
        'rust_intake.host', 'rust_intake.standalone', 'Blincs.sign',
    ),
    'Source.Startup.foreign_owner': ('rust_startup.self_test.ensure_slow_loop.body', 'Source.Startup.running'),
    'Source.SliceCalls.derive': (
        'rust_short_host.content.derive_r_x_from_slice', 'rust_short_host.content.hash_message_slice',
        'rust_blockgate.throughput.TreeHasher.hash', 'Source.BlockRoute.hash', 'Source.Hardware.constructor',
    ),
    'Source.QuickRoute.short': (
        'rust_quick.release.SignetId.verify', 'rust_quick.SignetId.verify',
        'Source.QuickRoute.profiles', 'Source.QuickRoute.checked', 'Source.QuickRoute.wrapped',
        'Source.QuickRoute.dispatch', 'Source.BlockRoute.compress', 'rust_blockgate.throughput.TreeHasher.compress_at',
    ),
    'Source.SingleBlock.hardened_signing': (
        'Source.SingleBlock.signing', 'Source.SingleBlock.message', 'Source.Locality.imprint',
        'Source.Hardware.both_gates', 'rust_host.Signet.imprint', 'rust_harden.Signet.imprint',
    ),
    'Source.SingleBlock.offline_verify': (
        'Source.SingleBlock.verification', 'Source.Locality.clients', 'Source.Locality.standalone',
        'Source.Locality.verify_bytes', 'rust_intake.host', 'rust_intake.standalone', 'Blincs.verify',
    ),
    'Source.SingleBlock.same_block': (
        'Source.SingleBlock.raw_message', 'Source.SingleBlock.raw_compatible', 'Blincs.B3.short_eq',
        'Blincs.B3.compress', 'Source.SliceCalls.digest', 'Source.QuickRoute.one',
    ),
    'Source.SingleBlock.candidate': (
        'Source.SingleBlock.release_verify', 'Source.GateLink.same_verifier', 'Source.QuickRoute.short',
        'blincs_verify.SignetId.verify', 'blincs_verify.verify_slice_from_x', 'Blincs.verify',
    ),
    'Source.SingleBlock.roundtrip': (
        'Source.SingleBlock.failures', 'Source.SingleBlock.offline_roundtrip', 'Source.SingleBlock.boot',
        'Source.SingleBlock.candidate', 'Source.SingleBlock.offline_verify', 'Source.SingleBlock.release_sign',
        'Source.GateLink.same_pair', 'Source.SliceCalls.derive', 'Source.Hardware.exchange',
        'rust_host.Signet.from_seed', 'rust_barrier.Signet.imprint', 'rust_harden.Signet.imprint',
        'rust_quick.release.SignetId.verify', 'Blincs.keygen', 'Blincs.sign',
    ),
}

REPORT_RE = re.compile(r"^'([^'\n]+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$", re.M)
IMPORT_RE = re.compile(r'^(?:public )?import ([A-Za-z0-9_.]+)\s*$', re.M)
BAD_RE = re.compile(
    r'\b(?:sorry|sorryAx|admit|native_decide|axiom|Lean\.ofReduceBool|Lean\.ofReduceNat|addDecl|run_cmd|elab)\b'
    r'|debug\.skipKernelTC|^\s*#exit\b|@\[(?:implemented_by|extern)\b|^\s*(?:unsafe|opaque|initialize)\b',
    re.M,
)


def digest(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def pinned(env: dict, aeb: Path, leanbin: Path) -> None:
    def check_out(cmd):
        return sp.check_output(cmd, env=env, stderr=sp.STDOUT, text=True, timeout=20)

    assert f'commit-hash: {RUST}' in check_out(['rustc', '-vV'])
    assert CHARON in check_out(['charon', 'version'])
    assert AENEAS in check_out(['aeneas', '-version'])
    assert LEAN in check_out([str(leanbin / 'lean'), '--version'])
    for tool in ('leanexport', 'leanchecker', 'leanchecker-paranoid'):
        assert (leanbin / tool).is_file(), f'missing {tool} in {leanbin}'
    assert (aeb / '.lake' / 'build' / 'lib' / 'lean' / 'Aeneas.olean').is_file()


GENERATED = 'generated'
RELEASE_MODS = {'Rel/' + sl for sl in release_profile.MODULES}


def imports(subdir: str, mod: str):
    if subdir == GENERATED:
        assert mod in RELEASE_MODS
        return release_profile.imports(mod.split('/')[1])
    return IMPORT_RE.findall((VER / subdir / (mod + '.lean')).read_text())


def proof_topo_order() -> list[str]:
    root = VER / 'proof'
    mods = {p.relative_to(root).with_suffix('').as_posix() for p in root.rglob('*.lean')}
    assert not mods & RELEASE_MODS
    mods.update(RELEASE_MODS)
    emitted: set[str] = set()
    order: list[str] = []

    def emit(m: str, stack: list[str]) -> None:
        if m in emitted:
            return
        assert m not in stack, (m, stack)
        for n in imports(GENERATED if m in RELEASE_MODS else 'proof', m):
            s = n.replace('.', '/')
            if s in mods:
                emit(s, stack + [m])
            else:
                assert n in ('Aeneas', 'Transfer', 'Blincs.Game') or s in BASE_MODS, (m, n)
        emitted.add(m)
        order.append(m)

    emit('FinalAudit', [])
    assert set(mods) == emitted, ('orphan proof module(s)', set(mods) - emitted)
    return order


def tasks() -> list[tuple[str, str, str]]:
    out: list[tuple[str, str, str]] = []
    for m in CORE_MODS:
        out.append(('core', 'base/src/base/lean', m))
    out.append(('core', 'base/src/devon/lean', 'BlincsVerifyImpl'))
    for m in ('Transfer', 'CnsBridge', 'WotsBridge'):
        out.append(('core', 'base/src/prior', m))
    early = ['DigestBlock', 'Compare/Types', 'Compare/FunsExternal', 'Compare/Funs']
    for m in early:
        out.append(('mine', 'proof', m))
    for m in BASE_MODS:
        if m == 'MerklePair':
            out.append(('mine', 'proof', 'CompareLaw'))
        out.append(('lean', 'base/proof', m))
    out.append(('lean', 'compat', 'Blincs/Spec/Transfer'))
    for m in REF_MODS:
        out.append(('lean', 'reference/lean', 'Blincs/' + m))
    for m in proof_topo_order():
        if m not in early + ['CompareLaw']:
            out.append(('mine', GENERATED if m in RELEASE_MODS else 'proof', m))
    return out


def prerequisites(job_list) -> dict[str, set[str]]:
    """The same local import edges drive the clean build and each mutation.
    Aeneas is the pinned prelude. Every other import must already be a task.
    """
    graph = {}
    for _, folder, mod in job_list:
        parents = {n.replace('.', '/') for n in imports(folder, mod) if n != 'Aeneas'}
        assert mod not in graph and parents <= graph.keys(), (mod, parents - graph.keys())
        graph[mod] = parents
    return graph


def run_lean_jobs(job_list, jobs, build):
    tasks_by_name = {task[2]: task for task in job_list}
    order = TopologicalSorter(prerequisites(job_list))
    order.prepare()
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while order.is_active():
            ready = order.get_ready()
            yield from pool.map(build, (tasks_by_name[m] for m in ready))
            # Only completed, checked modules can unlock further work.
            order.done(*ready)


def input_sha256() -> str:
    """Bind retained baselines to the Rust, extractor and Lean inputs they checked."""
    paths = [ROOT / 'Cargo.toml', ROOT / 'Cargo.lock', ROOT / 'crates/blincs-verify/Cargo.toml',
             VER / 'extract_lib.py', VER / 'check.py', VER / 'release_profile.py', VER / 'mesh_lower.py', VER / 'run.py',
             ROOT / 'reference/blake3.py', ROOT / 'test_vectors/blincs_v2_kat.json',
             VER / 'clients.rs', VER / 'pin_checks.rs', VER / 'compact_checks.rs']
    # Generated modules are a deterministic function of the translations
    # and audited generator, not proof files supplied by the checkout.
    paths += [VER / d / (m + '.lean') for _, d, m in tasks() if d != GENERATED]
    for directory in ('src', 'crates/blincs-verify/src'):
        paths.extend((ROOT / directory).rglob('*.rs'))
    files = {p.relative_to(ROOT).as_posix(): digest(p) for p in paths}
    return hashlib.sha256(json.dumps(files, sort_keys=True).encode()).hexdigest()


def static_hygiene(job_list: list[tuple[str, str, str]], work: Path | None = None) -> None:
    assert {m for _, d, m in job_list if d == GENERATED} == RELEASE_MODS
    assert len(job_list) == len({m for _, _, m in job_list}) == MODULES
    files = [VER / d / (m + '.lean') for _, d, m in job_list if d != GENERATED]
    if work is not None:
        paths = {work / GENERATED / (m + '.lean') for m in RELEASE_MODS}
        assert paths == set((work / GENERATED).rglob('*.lean'))
        for p in paths:
            assert tuple(IMPORT_RE.findall(p.read_text())) == release_profile.imports(p.stem)
        files.extend(paths)
    assert len(ROOTS) == len(set(ROOTS)) and set(SAFETY_CHAINS) <= set(ROOTS)
    assert len(REQUIRED_CHAIN) == len(set(REQUIRED_CHAIN))
    assert len(RELEASE_CHAIN) == len(set(RELEASE_CHAIN))
    assert not set(EXECUTIONS) & set(ROOTS)
    for root, path in (*SAFETY_CHAINS.items(), *EXECUTIONS.items()):
        assert path and root not in path and len(set(path)) == len(path), root
    for m in CORE_MODS:
        assert (VER / 'reference' / 'lean' / (m + '.lean')).read_bytes() == (VER / 'base' / 'src' / 'base' / 'lean' / (m + '.lean')).read_bytes()
    assert (VER / 'reference' / 'lean' / 'Blincs' / 'Spec' / 'Transfer.lean').read_bytes() == (VER / 'base' / 'src' / 'prior' / 'Transfer.lean').read_bytes()
    for line in (VER / 'reference' / 'lean' / 'Blincs' / 'SHA256SUMS').read_text().splitlines():
        h, name = line.split('  ', 1)
        if name.startswith('lean/'):
            assert digest(VER / 'reference' / name) == h, name
    for p in files:
        text = p.read_text()
        while '/-' in text:
            z = re.sub(r'/-((?!/-|-/).)*-/', ' ', text, flags=re.S)
            assert z != text, ('unclosed comment', p)
            text = z
        text = re.sub(r'--[^\n]*', ' ', text)
        m = BAD_RE.search(text)
        if m:
            raise AssertionError(f'disallowed token {m.group(0)!r} in {p}')


def rebuild_lean(work_dir: Path, env: dict, aeb: Path, leanbin: Path, slices: dict, jobs: int) -> tuple[Path, dict]:
    out = work_dir / 'lean_build'
    for d in ('core', 'lean', 'mine', 'logs'):
        (out / d).mkdir(parents=True)
    job_list = tasks()
    static_hygiene(job_list, work_dir)
    lib = [aeb / '.lake/build/lib/lean'] + [
        p / '.lake/build/lib/lean' for p in sorted((aeb / '.lake/packages').iterdir()) if (p / '.lake/build/lib/lean').is_dir()
    ]
    own = [out / 'core', out / 'lean', out / 'mine']
    base_env = dict(env)
    base_env.pop('LEAN_SRC_PATH', None)
    base_env.pop('LEAN_SYSROOT', None)
    base_env['LEAN_PATH'] = os.pathsep.join(map(str, own + lib))
    lean_exe = str(leanbin / 'lean')
    t0 = time.monotonic()

    def build_one(task):
        bucket, subdir, mod = task
        root = (work_dir if subdir == GENERATED else VER) / subdir
        src = root / (mod + '.lean')
        if subdir == GENERATED:
            receipt = slices[src.stem]['release']
            assert digest(src) == receipt['bound_sha256'], mod
            assert release_profile.blake3.hash(src.read_bytes()).hex() == receipt['bound_blake3'], mod
        obj = out / bucket / (mod + '.olean')
        log = out / 'logs' / (mod.replace('/', '.') + '.log')
        obj.parent.mkdir(parents=True, exist_ok=True)
        expect = re.findall(r'^#print axioms\s+(\S+)', src.read_text(), re.M)
        m_env = dict(base_env)
        if bucket == 'core':
            m_env['LEAN_PATH'] = str(out / 'core')
        cmd = [
            'timeout', '-k', '2s', '300s', lean_exe, '-s', '256000',
            '-Dweak.linter.concreteInstances=false', '-DwarningAsError=true',
            '-o', str(obj), mod + '.lean',
        ]
        with log.open('w') as fp:
            res = sp.run(cmd, cwd=root, env=m_env, stdout=fp, stderr=sp.STDOUT, timeout=310)
        output = log.read_text()
        if res.returncode != 0 or not obj.is_file() or re.search(r'(?:error|warning)[:(]|sorryAx', output):
            sys.stderr.write(f'[blincs-lean] FAILED {subdir}/{mod} (rc={res.returncode})\n{output[-1500:]}\n')
            raise SystemExit(1)
        names = []
        for n, raw in REPORT_RE.findall(output):
            extra = {a.strip() for a in raw.split(',') if a.strip()} - ALLOWED
            assert not extra, f'disallowed axiom on {n}: {extra}'
            names.append(n)
        assert names == expect, f'{mod}: axiom report mismatch ({len(names)} vs {len(expect)})'
        return names

    found: set[str] = set()
    total_reports = 0
    for idx, names in enumerate(run_lean_jobs(job_list, jobs, build_one), 1):
        found.update(names)
        total_reports += len(names)
        if idx % 25 == 0 or idx == len(job_list):
            print(f'[blincs-lean] {idx:03d}/{len(job_list)} compiled ({time.monotonic() - t0:.1f}s)', flush=True)
    assert set(ROOTS) <= found, f'unreported roots: {set(ROOTS) - found}'
    return out, {
        'modules': len(job_list),
        'reports': total_reports,
        'distinct': len(found),
        'seconds': round(time.monotonic() - t0, 2),
    }


def inspect_export(ndjson: Path) -> dict:
    names = {0: ''}
    defs: dict[str, str] = {}
    groups: Counter[str] = Counter()
    rec: dict[str, tuple[int, int]] = {}
    first = array('i')
    second = array('i')
    third = array('i')

    def declare(k: str, x: dict) -> None:
        n = names[x['name']]
        assert n and n not in defs, n
        assert not x.get('isUnsafe', False) and x.get('safety', 'safe') == 'safe', n
        if k == 'opaque':
            assert n.startswith(('Aeneas.Std.', 'System.Platform.', 'String.Internal.', 'Lean.')), n
        defs[n] = k
        if k in ('thm', 'def', 'opaque', 'types', 'ctors'):
            rec[n] = (x['type'], x.get('value', -1))

    with ndjson.open('rb') as f:
        meta = json.loads(next(f))['meta']
        assert meta['lean'] == {'version': '4.36.0', 'githash': LEAN}
        assert meta['format']['version'] == '3.1.0'
        for line in f:
            row = json.loads(line)
            if 'ie' in row:
                assert len(first) == row.pop('ie')
                assert len(row) == 1, 'ambiguous export expression'
                (tag, t), = row.items()
                a = b = c = -1
                if tag == 'app':
                    a, b = t['fn'], t['arg']
                elif tag == 'const':
                    a = -(t['name'] + 2)
                elif tag == 'proj':
                    a, b = t['struct'], -(t['typeName'] + 2)
                elif tag in ('lam', 'forallE', 'letE'):
                    a, b, c = t['type'], t['body'], t.get('value', -1)
                else:
                    # An unknown form may hide references to development code.
                    assert tag in ('strVal', 'natVal', 'sort', 'bvar'), f'unknown export expression: {tag}'
                first.append(a)
                second.append(b)
                third.append(c)
            elif 'in' in row:
                t = row.get('str') or row['num']
                names[row['in']] = (names[t['pre']] + '.' + str(t.get('str', t.get('i')))).lstrip('.')
            elif 'il' not in row:
                (k, t), = row.items()
                groups[k] += 1
                if k == 'inductive':
                    for ty in ('types', 'ctors', 'recs'):
                        for v in t[ty]:
                            declare(ty, v)
                else:
                    assert k in ('def', 'thm', 'axiom', 'quot', 'opaque')
                    declare(k, t)

    assert {n for n, k in defs.items() if k == 'axiom'} == ALLOWED
    assert not ({'sorryAx', 'Lean.ofReduceBool', 'Lean.ofReduceNat'} & defs.keys())
    assert all(defs.get(n) == 'thm' for n in ROOTS)
    assert set(REQUIRED_CHAIN) <= defs.keys(), set(REQUIRED_CHAIN) - defs.keys()

    def refs(*exprs: int) -> set[str]:
        seen: set[int] = set()
        out_r: set[str] = set()
        stack = list(exprs)
        while stack:
            i = stack.pop()
            if i in seen:
                continue
            seen.add(i)
            if i < -1:
                out_r.add(names[-i - 2])
            if i < 0:
                continue
            stack.extend((first[i], second[i], third[i]))
        return out_r

    def require_paths(root: str, required, exclude: set[str] | None = None) -> None:
        assert defs[root] == ('def' if exclude is not None else 'thm'), root
        visited = {root}
        q = deque([root])
        while q:
            x = q.popleft()
            if x not in rec or (exclude is not None and defs[x] == 'thm'):
                continue
            for nxt in refs(*rec[x]):
                if nxt not in visited:
                    visited.add(nxt)
                    q.append(nxt)
        missing = set(required) - visited
        assert not missing, f'missing dependency paths from {root}: {missing}'
        if exclude is not None:
            assert not visited & exclude, f'{root}: unexpected dev functions: {visited & exclude}'
            if root.startswith('Source.Compact.Bare.'):
                # The witness and reference verifier belong in proofs,
                # not in the sender or any receiving implementation.
                forbidden = ('Blincs.', 'Blake3.', 'Review.', 'Slincs', 'Source.Wire.',
                             'Source.Hardware.Values.', 'Source.Compact.Exits.')
                models = {n for n in visited if n.startswith(forbidden) and defs.get(n) != 'thm'}
                assert not models, f'{root}: unexpected reference model: {models}'

    require_paths('Source.Hardware.deployment', REQUIRED_CHAIN)
    require_paths('Source.Profile.Game.deployment', RELEASE_CHAIN)
    for root, required in SAFETY_CHAINS.items():
        require_paths(root, required)
    dev = dev_bodies()
    for root, required in EXECUTIONS.items():
        require_paths(root, required, dev)
    return {
        'declarations': len(defs),
        'expressions': len(first),
        'axioms': sorted(ALLOWED),
        'roots': len(ROOTS),
        'chain_verified': len(REQUIRED_CHAIN),
        'release_chain_verified': len(RELEASE_CHAIN),
        'release_code_paths': {root: len(chain) for root, chain in EXECUTIONS.items()},
        'excluded_dev_bodies': len(dev),
        'safety_paths': {root: len(chain) for root, chain in SAFETY_CHAINS.items()},
    }


def export_and_replay(build_dir: Path, work_dir: Path, env: dict, aeb: Path, leanbin: Path) -> dict:
    kdir = work_dir / 'kernel'
    kdir.mkdir(parents=True)
    paths = [build_dir / t for t in ('core', 'lean', 'mine')]
    paths.append(aeb / '.lake/build/lib/lean')
    for p in sorted((aeb / '.lake/packages').iterdir()):
        if (p / '.lake/build/lib/lean').is_dir():
            paths.append(p / '.lake/build/lib/lean')
    l_env = dict(env, LEAN_PATH=os.pathsep.join(map(str, paths)))
    for k in ('LEAN_SYSROOT', 'LEAN_SRC_PATH'):
        l_env.pop(k, None)
    ndjson = kdir / 'proof.ndjson'
    t0 = time.monotonic()
    with ndjson.open('wb') as out_fh:
        p = sp.run(
            ['timeout', '-k', '2s', '480s', str(leanbin / 'leanexport'), 'FinalAudit', '--', *ROOTS],
            cwd=kdir, env=l_env, stdout=out_fh, stderr=sp.PIPE,
        )
    if p.returncode != 0:
        sys.stderr.write(p.stderr.decode(errors='replace'))
        raise SystemExit(p.returncode)
    exp_sha = digest(ndjson)
    info = inspect_export(ndjson)

    replay_env = dict(env)
    for k in ('LEAN_PATH', 'LEAN_SYSROOT', 'LEAN_SRC_PATH'):
        replay_env.pop(k, None)
    checkers = ['leanchecker', 'leanchecker-paranoid']
    replayed = {}
    for chk in checkers:
        tc = time.monotonic()
        msg = sp.check_output(
            ['timeout', '-k', '2s', '480s', str(leanbin / chk), '--from-export', str(ndjson)],
            env=replay_env, stderr=sp.STDOUT, text=True, timeout=490,
        ).strip()
        assert msg == 'Lean default kernel accepts the solution', f'{chk}: {msg}'
        replayed[chk] = round(time.monotonic() - tc, 2)
        print(f'[blincs-kernel] PASS {chk} ({replayed[chk]}s)', flush=True)
    assert digest(ndjson) == exp_sha
    return info | {
        'export_sha256': exp_sha,
        'export_bytes': ndjson.stat().st_size,
        'checkers': replayed,
        'seconds': round(time.monotonic() - t0, 2),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('out_dir', type=Path, nargs='?')
    parser.add_argument('--jobs', type=int, default=min(4, max(1, (os.cpu_count() or 2) // 2)))
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error('--jobs must be positive')
    out_dir = fresh_dir(args.out_dir, 'blincs-check-')
    print(f'[blincs-verify] artifacts: {out_dir}', flush=True)
    aeb = Path(os.environ['AEB']).resolve()
    leanbin = Path(os.environ['LEANBIN']).resolve()
    env = dict(os.environ)
    pinned(env, aeb, leanbin)

    t0 = time.monotonic()
    inputs = input_sha256()
    print(f'[blincs-verify] extracting {len(extract_lib.ALL)} dev + {len(extract_lib.DUAL)} release Rust slices '
          f'+ const tables + ct::eq_32 (jobs={args.jobs})...', flush=True)
    ext_info, _ = extract_lib.extract_all(ROOT, out_dir, env, jobs=args.jobs)
    print(f'[blincs-verify] rebuilding all {MODULES} Lean 4 modules from source...', flush=True)
    build_dir, build_info = rebuild_lean(out_dir, env, aeb, leanbin, ext_info['slices'], args.jobs)
    print('[blincs-verify] exporting proof certificate & replaying with leanchecker...', flush=True)
    kern_info = export_and_replay(build_dir, out_dir, env, aeb, leanbin)
    assert input_sha256() == inputs, 'verification inputs changed during run'
    summary = {
        'target': extract_lib.TARGET,
        'input_sha256': inputs,
        'elapsed_seconds': round(time.monotonic() - t0, 2),
        'extract': ext_info,
        'build': build_info,
        'kernel': kern_info,
    }
    (out_dir / 'summary.json').write_text(json.dumps(summary, indent=2) + '\n')
    print(
        f'[blincs-verify] PASS: {build_info["modules"]} modules, {kern_info["declarations"]} decls, '
        f'{kern_info["chain_verified"]} chain checkpoints replayed in {summary["elapsed_seconds"]}s '
        f'(+{kern_info["release_chain_verified"]} release checkpoints, sha256={kern_info["export_sha256"][:16]}...)',
        flush=True,
    )


if __name__ == '__main__':
    main()
