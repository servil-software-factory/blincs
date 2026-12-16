"""Planted semantic Rust fault controls for BLINCS Lean 4 verification (Rule #6).

Each control mutates Rust in `blincs`, `crates/blincs-verify`, the pinned
`blake3-servil-core` or a private caller in a disposable copy, re-extracts the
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
import release_profile
from run import fresh_dir, outside_repo

CORE_SLICES = extract_lib.CORE_SLICES

# (name, rel_rust_path, old_text, new_text, slice_name, expected_failing_module)
Control = tuple[str, str, str, str, str, str]
BASE_CONTROLS: tuple[Control, ...] = (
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

# Modify *only* Cargo release and keep the checked dev side fixed. These
# controls exercise the transfer proofs, not the positive translation pins.
STANDALONE = 'crates/blincs-verify/src/lib.rs'
STREAM_CONTROLS: tuple[Control, ...] = (
    ('overflow_not_sticky', 'src/content.rs', 'self.overflowed = true;', 'self.overflowed = false;',
     'Streams', 'StreamSink'),
    ('empty_recheck_update', 'src/content.rs', 'recheck.update(chunk);', 'recheck.update(&chunk[..0]);',
     'Streams', 'StreamSink'),
    ('drop_update', 'src/content.rs', 'let _ = self.push(bytes);', 'let _ = self.push(&bytes[..0]);',
     'Streams', 'StreamHistory'),
    ('first_length', 'src/content.rs', 'Ok(Some((*primary.finalize().as_bytes(), total_bytes)))',
     'Ok(Some((*primary.finalize().as_bytes(), total_bytes ^ 1)))', 'Streams', 'StreamPass'),
    ('second_length', 'src/content.rs', 'StreamRecheck { digest, recheck_salt, total_bytes }',
     'StreamRecheck { digest, recheck_salt, total_bytes: total_bytes ^ 1 }', 'Streams', 'StreamPass'),
    ('swap_recheck_outputs', 'src/content.rs', 'StreamRecheck { digest, recheck_salt, total_bytes }',
     'StreamRecheck { digest: recheck_salt, recheck_salt: digest, total_bytes }', 'Streams', 'StreamPass'),
    ('swap_recheck_keys', 'src/content.rs', 'hash_message_with_recheck(&k_msg, &k_salt, &feed)',
     'hash_message_with_recheck(&k_salt, &k_msg, &feed)', 'Streams', 'StreamGate'),
    ('allow_shorter_second', 'src/content.rs', 'len1 != recheck.total_bytes ||', 'len1 < recheck.total_bytes ||',
     'Streams', 'StreamGate'),
    ('invert_salt_check', 'src/content.rs', '!ct_eq_32(&r, &recheck.recheck_salt)',
     'ct_eq_32(&r, &recheck.recheck_salt)', 'Streams', 'StreamGate'),
    ('challenge_repeats_first_byte', 'src/content.rs', 'pk.finalize_h_msg(&recheck.digest)',
     'pk.finalize_h_msg(&[recheck.digest[0]; 32])', 'Streams', 'StreamGate'),
    ('sign_stream_reversed', 'src/lib.rs', 'Ok(self.sign_from_r_x(&r, &x))',
     'Ok(self.sign_from_r_x(&x, &r))', 'Streams', 'StreamGate'),
    ('changed_as_too_long', 'src/content.rs', 'return Err(ImprintError::StreamChanged);',
     'return Err(ImprintError::StreamTooLong);', 'Streams', 'StreamGate'),
    ('invert_stream_verdict', 'src/lib.rs', 'if verify_core(&pub_eng, &root, &x, &imprint.0)',
     'if !verify_core(&pub_eng, &root, &x, &imprint.0)', 'Streams', 'StreamVerify'),
    ('too_long_as_invalid', 'src/lib.rs', 'return Err(VerifyError::StreamTooLong);',
     'return Err(VerifyError::InvalidImprint);', 'Streams', 'StreamVerify'),
)
# For the two private callers, change only what happens when the
# authenticated key and the well-framed presentation do not match.
PIN_CONTROLS: tuple[Control, ...] = (
    ('host_ignore_seed', 'src/params.rs', 'ct_eq_32(&a0, &b0)',
     'ct_eq_32(&a0, &a0)', 'Intake', 'ProfilePinParts'),
    ('host_ignore_root', 'src/params.rs', 'ct_eq_16(&a1, &b1)',
     'ct_eq_16(&a1, &a1)', 'Intake', 'ProfilePinParts'),
    ('host_either_half', 'src/params.rs', 'ct_eq_32(&a0, &b0) & ct_eq_16',
     'ct_eq_32(&a0, &b0) | ct_eq_16', 'Intake', 'ProfilePinParts'),
    ('host_wrong_identity', 'src/lib.rs', 'ct_eq_48(&self.bytes, &other.bytes)',
     '!ct_eq_48(&self.bytes, &other.bytes)', 'Intake', 'ProfilePinParts'),
    ('standalone_ignore_seed', 'crates/blincs-verify/src/lib.rs', 'Hash::from_bytes(a0) == b0',
     'Hash::from_bytes(a0) == a0', 'Intake', 'ProfilePinParts'),
    ('standalone_ignore_root', 'crates/blincs-verify/src/lib.rs', 'ct_eq_16(&a1, &b1)',
     'ct_eq_16(&a1, &a1)', 'Intake', 'ProfilePinParts'),
    ('standalone_either_half', 'crates/blincs-verify/src/lib.rs', '== b0) & ct_eq_16',
     '== b0) | ct_eq_16', 'Intake', 'ProfilePinParts'),
    ('standalone_wrong_identity', 'crates/blincs-verify/src/lib.rs', 'ct_eq_48(&self.bytes, &other.bytes)',
     '!ct_eq_48(&self.bytes, &other.bytes)', 'Intake', 'ProfilePinParts'),
    ('host_ignores_pin', 'tools/verify/clients.rs', 'matches!(id.verify(m, &sig), Ok(()))\n    } else {\n        false',
     'matches!(id.verify(m, &sig), Ok(()))\n    } else {\n        true', 'Intake', 'ProfilePinGate'),
    ('standalone_ignores_pin', 'tools/verify/clients.rs', 'matches!(id.verify(m, sig), Ok(()))\n    } else {\n        false',
     'matches!(id.verify(m, sig), Ok(()))\n    } else {\n        true', 'Intake', 'ProfilePinGate'),
)

# Keep the no-default-features ABI and all external worker signatures
# intact. C2, C3 and the path loop are compared to the dev execution
# before the release-only path and collision proofs are built.
COMPACT = 'src/compact.rs'
RESTORE_CONTROLS: tuple[Control, ...] = (
    ('restore_secret', 'src/params.rs', 'sk_seed.copy_from_slice(&keypair_seed[..KEY_LEN]);',
     'sk_seed.copy_from_slice(&keypair_seed[KEY_LEN..]);', 'Restore', 'RestoreKey'),
    ('restore_prefix', COMPACT, 'ct_eq_32(&p, &id_p)', 'ct_eq_32(&id_p, &id_p)', 'Restore', 'RestoreKey'),
    ('restore_repeat_root', COMPACT, 'PublicKey::new(p, id_root)',
     'PublicKey::new(p, [id_root[0]; N])', 'Restore', 'RestoreKey'),
    ('flash_c1', COMPACT, 'let cached_root = read_cache_node(1);',
     'let cached_root = read_cache_node(0);', 'Restore', 'RestoreGate'),
    ('flash_block', COMPACT, 'sub_base,\n            sub_local,',
     'sub_local,\n            sub_base,', 'Restore', 'RestoreWrap'),
    ('flash_c2_slot', COMPACT, 'top_heap_slot(COMPACT_CACHE_MIN_H, leaf2 >> COMPACT_CACHE_MIN_H)',
     'top_heap_slot(H_L2, leaf2 >> COMPACT_CACHE_MIN_H)', 'Restore', 'RestoreWrap'),
    ('flash_c2', COMPACT, 'ct_eq_16(&sub_root, &cached_h7)',
     'ct_eq_16(&val2, &cached_h7)', 'Restore', 'RestoreWrap'),
    ('flash_sibling', COMPACT, 'top_heap_slot(h, idx ^ 1)', 'top_heap_slot(h, idx ^ 2)', 'Restore', 'RestoreWrap'),
    ('flash_emit', COMPACT, 'copy_from_slice(&sib);', 'copy_from_slice(&cur);', 'Restore', 'RestoreWrap'),
    ('flash_order', COMPACT, 'pack_merkle_pair(&mut pair, &cur, &sib, idx & 1)',
     'pack_merkle_pair(&mut pair, &sib, &cur, idx & 1)', 'Restore', 'RestoreWrap'),
    ('flash_parent', COMPACT, 't_ht_node(2, 0, u8::try_from(h + 1)',
     't_ht_node(1, 0, u8::try_from(h + 1)', 'Restore', 'RestoreWrap'),
    ('flash_c3', COMPACT, 'ct_eq_16(&cur, self.pk.root())',
     '!ct_eq_16(&cur, self.pk.root())', 'Restore', 'RestoreWrap'),
    ('compact_self_check', COMPACT, 'verify_core(&pub_eng, self.pk.root(), x, out)',
     'verify_core(&pub_eng, self.pk.root(), r, out)', 'Restore', 'RestoreGate'),
)

RECIPIENT_CONTROLS: tuple[Control, ...] = (
    ('mesh_first', 'src/few_time.rs', 'out[rec_base..rec_base + N].copy_from_slice(raw_leaf);',
     'out[(rec_base & 31)..(rec_base & 31) + N].copy_from_slice(raw_leaf);', 'Mesh', 'MeshInvariant'),
    ('mesh_stack', 'src/few_time.rs', 'out[off..off + N].copy_from_slice(&node);',
     'out[(off & 255)..(off & 255) + N].copy_from_slice(&node);', 'Mesh', 'MeshStack'),
    ('bare_salt', COMPACT, 'out[WIRE_SALT_OFF..WIRE_SALT_OFF + SALT_LEN].copy_from_slice(r);',
     'let _ = r; out[WIRE_SALT_OFF..WIRE_SALT_OFF + SALT_LEN].copy_from_slice(x);', 'Restore', 'RestoreWrap'),
    ('bare_message', 'src/content.rs', '*convenience::hash_with(Mode::Keyed(key), message)',
     'let _ = message; *convenience::hash_with(Mode::Keyed(key), key)', 'Relay', 'RelayCheck'),
    ('bare_hedge', 'src/content.rs', 'pk.derive_k_msg(&r);\n    let d_msg = hash_message_slice',
     'pk.derive_k_msg(opt_rand);\n    let d_msg = hash_message_slice', 'Relay', 'RelayCheck'),
    ('bare_domain', 'src/lib.rs', 't_h_msg_fin());\n        if verify_core(&pub_eng, &root, &x, sig)',
     't_k_msg());\n        if verify_core(&pub_eng, &root, &x, sig)', 'Relay', 'RelayCheck'),
    ('bare_decision', 'src/lib.rs', 'if verify_core(&pub_eng, &root, &x, sig)',
     'if !verify_core(&pub_eng, &root, &x, sig)', 'Relay', 'RelayCheck'),
)

RELEASE_CONTROLS: tuple[Control, ...] = STREAM_CONTROLS + PIN_CONTROLS + RESTORE_CONTROLS + RECIPIENT_CONTROLS + (
    ('mask_wrong_direction', STANDALONE,
     'c.wrapping_mul(u64::from(fac)) >> tz', 'c.wrapping_mul(u64::from(fac)) << tz',
     'Masks', 'ProfileMasks'),
    ('forest_wrong_sibling', 'src/few_time.rs',
     'let sib0 = target ^ 1;', 'let sib0 = target ^ 2;', 'Farms', 'ProfileForest'),
    ('wrong_rank_window', 'src/coding.rs',
     'let mut r2 = u32::try_from((hi >> 28)', 'let mut r2 = u32::try_from((hi >> 27)',
     'Proofmasks', 'ProfileDigits'),
    ('parent_count', 'src/one_time.rs',
     'let n_parents = 1usize << (H_L2 - h);', 'let n_parents = 1usize >> (H_L2 - h);',
     'Farms', 'ProfileTop'),
    ('wrong_capture_cut', 'src/one_time.rs',
     'let cut = usize::from(WOTS_STEPS - vc);', 'let cut = usize::from(WOTS_STEPS + vc);',
     'Farms', 'ProfileTrees'),
    ('binomial_second_bit', 'src/coding.rs',
     '(u64::from(p1) << (X - 1))', '(u64::from(p1) << (X - 2))', 'Bin', 'ProfileBin'),
    ('selector_overlap', STANDALONE,
     '(w1 << 8)', '(w1 << 7)', 'Selector', 'ProfileSelector'),
    ('standalone_wrong_stride', STANDALONE,
     '1u64 << 14,', '1u64 << 13,', 'BlincsVerify', 'ProfileVerifier'),
    ('keep_used_positions', STANDALONE,
     'let keep = usize::from(((pm0 >> i) & 1) == 0);', 'let keep = usize::from(((pm0 >> i) & 1) == 1);',
     'Active', 'ProfileActive'),
    ('wave_skip_step', STANDALONE,
     'sc.w_ctr[6 + s] = sc.w_ctr[15 + s] + 1;', 'sc.w_ctr[6 + s] = sc.w_ctr[15 + s] + 2;',
     'Wave', 'ProfileWave'),
    ('chain_overlap', 'src/params.rs',
     '((layer as u64) << 44)', '((layer as u64) << 43)', 'Blincs', 'ProfileRoot'),
    ('wrong_tree_shift', 'src/params.rs',
     'let tree1 = tree0 >> H_L1;', 'let tree1 = tree0 << H_L1;', 'Host', 'ProfileHost'),
    ('wrong_salt_domain', 'src/params.rs',
     'DOM_KDF_SALT << 54', 'DOM_KDF_SALT << 53', 'Host', 'ProfileSigning'),
    ('sign_challenge_as_salt', 'src/lib.rs',
     'self.sign_once(r, x, &mut out);', 'self.sign_once(x, r, &mut out);', 'Host', 'ProfileSigning'),
    ('heap_reversed_index', 'src/params.rs',
     '(1usize << (H_L2 - h)) + u', '(1usize << (H_L2 - h)) - u', 'Cache', 'ProfileCache'),
    ('host_chain_gap', 'src/one_time.rs',
     'sc.w_ctr[11 + s] = chain_base | (u64::from(c_u8) << 2) | 3;',
     'sc.w_ctr[11 + s] = chain_base | (u64::from(c_u8) << 3) | 3;', 'Rapid', 'ProfileRapid'),
    ('undersized_scratch', 'src/one_time.rs',
     'ctrs: vec![0u64; HOST_WOTS_TILE * 16]', 'ctrs: vec![0u64; HOST_WOTS_TILE * 15]',
     'Storage', 'ProfileMemory'),
    ('tile_misses_capture', 'src/one_time.rs',
     'if vc == cut_match {', 'if vc != cut_match {', 'Lanes', 'ProfileLanes'),
    ('wrong_digit_mask', 'src/coding.rs',
     'let bit = usize::from(((pm0 >> i) & 1) != 0);', 'let bit = usize::from(((pm0 >> i) & 2) != 0);',
     'Digits', 'ProfileDigits'),
    ('repeat_first_seed_byte', 'src/lib.rs',
     'Ok(Self::from_seed(&seed))', 'Ok(Self::from_seed(&[seed[0]; SEED_LEN]))', 'Issue', 'ProfileCarry'),
    ('accept_key_prefix', 'src/lib.rs',
     'let arr: &[u8; SIGNET_ID_LEN] = slice.try_into()?;', 'let arr: &[u8; SIGNET_ID_LEN] = slice[..48].try_into()?;',
     'Intake', 'ProfileIntake'),
    ('owner_tag_shift', 'src/self_test.rs',
     'let running_tag: InitVal = (1u64 << 32)', 'let running_tag: InitVal = (1u64 << 31)',
     'Startup', 'ProfileStartup'),
    ('third_chunk_on_two_chunk_path', 'src/throughput.rs',
     'if input.len() <= 2 * CHUNK_LEN {\n            let _ = crate::platform::Platform::detect();',
     'if input.len() <= 3 * CHUNK_LEN {\n            let _ = crate::platform::Platform::detect();',
     'Office', 'ProfileOffice'),
)
CONTROLS = BASE_CONTROLS + RELEASE_CONTROLS

# Same positive diagnostic policy as BLAKE3 tools/verify/api/control_result.py.
# A linter message can accompany a failed proof but is never enough by itself.
_LOCATION = re.compile(r'^(.+\.lean):\d+:\d+: error(?:\([^)]*\))?: (.*)$')
_UNLOCATED = re.compile(r'(?:^|:)\s*error(?:\([^)]*\))?:', re.I)
_SECONDARY = {'This simp argument is unused:', 'unused termination hints, function is not recursive',
              '`simp` made no progress'}
_PROOF_ERRORS = ('unsolved goals', 'Tactic `', 'Type mismatch', 'Application type mismatch',
                 'Not a definitional equality: the left-hand side', 'omega could not')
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


# Pin the operands of the disagreement, not file positions or generated
# binder names. A diagnostic about another subgoal is not evidence.
_BOTH = '= ok (decide (vk0 a = vk0 b) && decide (vk1 a = vk1 b))'
PIN_GOALS = {
    'ignore_seed': ('ok (decide True && decide (vk1 a = vk1 b))', _BOTH),
    'ignore_root': ('ok (decide (vk0 a = vk0 b) && decide True)', _BOTH),
    'either_half': ('ok (decide (vk0 a = vk0 b) || decide (vk1 a = vk1 b))', _BOTH),
    'wrong_identity': ('let b ← ok (decide (a.bytes = b.bytes))', 'ok (decide ¬b = true)',
                       '= ok (decide (a.bytes = b.bytes))'),
    'ignores_pin': ('blincs_verify.Engine.init ok true)', '= do blincs_verify.Engine.init ok false'),
}
# Mutated side first, expected side second. The prefix fault compares
# the identifier's public part to itself instead of the seed's public part.
RESTORE_RESULTS = {
    'restore_secret': ('Engine.compress (publicPart x) (Array.to_slice (publicPart x))',
                       'Engine.compress (privatePart x) (Array.to_slice (publicPart x))'),
    'restore_prefix': ('if True then do', 'if publicPart x = vk0 id.bytes then do'),
    'restore_repeat_root': ('root := Array.repeat 16#usize i', 'root := vk1 id.bytes'),
    'flash_c1': ('let cached_root ← d.call read 0#usize', 'fail Error.assertionFailure'),
    'compact_self_check': ('Workers.verify { hasher := s.pk.p } s.pk.root r out1',
                           'Workers.verify { hasher := s.pk.p } s.pk.root x candidate'),
}
# Require the entire disputed dev/release pair. Number the introduced
# variables by first use: equality or exchange of operands still matters.
FLASH_PAIRS = {
    'bare_salt': 'Keeps (lift r.to_slice) (lift x.to_slice)',
    'flash_block': 'Keeps (compact.stream_subtree_compact 7#usize s.sk v#0 2#u8 0#u32 v#1 v#2 v#3.1.1 v#4.1) '
                   '(compact.stream_subtree_compact 7#usize s.sk v#0 2#u8 0#u32 v#2 v#1 v#3.1.1 v#4.1)',
    'flash_c2_slot': 'Keeps (params.top_heap_slot 7#usize (word (↑v#0 / 128))) '
                     '(release.params.top_heap_slot 14#usize (word (↑v#0 / 128)))',
    'flash_c2': 'Keeps (release.params.ct_eq_16 v#0.1.1 v#1) (release.params.ct_eq_16 v#2.1.1 v#1)',
    'flash_sibling': 'Keeps (lift (v#0.2.2.2 ^^^ 1#usize)) (lift (v#0.2.2.2 ^^^ 2#usize))',
    'flash_emit': 'Keeps (lift v#0.to_slice) (lift v#1.2.2.1.to_slice)',
    'flash_order': 'Keeps (one_time.pack_merkle_pair (Array.repeat 32#usize 0#u8) v#0.2.2.1 v#1 v#2) '
                   '(release.one_time.pack_merkle_pair (Array.repeat 32#usize 0#u8) v#1 v#0.2.2.1 v#2)',
    'flash_parent': 'Keeps (params.t_ht_node 2#u8 0#u32 v#0 v#1) (release.params.t_ht_node 1#u8 0#u32 v#0 v#1)',
    'flash_c3': 'Keeps (massert (v#0 = true)) (massert ¬v#0 = true)',
}
# First three: require the type on each side, not just a word anywhere
# in the error. Last three: require the complete single residual goal.
_STACK = 'b.wrapping_add ((Usize.wrapping_add 1#usize h).wrapping_mul params.N)'
RECIPIENT_TYPES = {
    'mesh_first': ('32 ≤ ↑b', '32 ≤ ↑(b &&& 31#usize)'),
    'mesh_stack': (f'32 ≤ ↑({_STACK})', f'32 ≤ ↑({_STACK} &&& 255#usize)'),
    'bare_hedge': ('release.params.PublicKey.derive_k_msg pk o = ok k',
                   'release.params.PublicKey.derive_k_msg pk $salt = ok k'),
}
RECIPIENT_RESULTS = {
    'bare_message': ('(do blincs_verify.Engine.init let s ← lift (Array.to_slice p) blincs_verify.Engine.hash p s) '
                     '= do blincs_verify.Engine.init blincs_verify.Engine.hash p m',),
    'bare_domain': ('(do let x ← release.engine.HashEngine.compress_at { hasher := pk.p } d.to_slice $key '
                    'let b ← release.one_time.verify_core { hasher := pk.p } pk.root x y '
                    'if b = true then ok (core.result.Result.Ok ()) else ok (core.result.Result.Err ())) '
                    '= ok (core.result.Result.Ok ())',),
    'bare_decision': ('ok (core.result.Result.Err ()) = ok (core.result.Result.Ok ())',),
}
GOALS = {
    **RECIPIENT_TYPES, **RECIPIENT_RESULTS,
    **RESTORE_RESULTS, **{name: (pair,) for name, pair in FLASH_PAIRS.items()},
    **{f'{client}_{fault}': parts for client in ('host', 'standalone') for fault, parts in PIN_GOALS.items()},
    'overflow_not_sticky': ('ok (false, s,', 'overflowed := false', 'overflowed := true'),
    'empty_recheck_update': ('(front x 16384) { «end» := 0#usize }', 'seen := xs ++ ↑x'),
    'drop_update': ('x { «end» := 0#usize }', 'release.content.Sink.push s s_1', 'ok (t, f)'),
    'first_length': ('word (data t.pieces).length ^^^ 1#u64', 'some (x, word (data t.pieces).length)'),
    'second_length': ('word (data b.pieces).length ^^^ 1#u64', 'total_bytes := word (data b.pieces).length'),
    'swap_recheck_outputs': ('digest := h1, recheck_salt := h', 'digest := x, recheck_salt := x_1'),
    'swap_recheck_keys': ('second Calls.digest salt k b', 'second Calls.digest k salt b'),
    'allow_shorter_second': ('↑w.total_bytes ≤ ↑n', 'r = w.recheck_salt', 'Calls.final', 'ImprintError.StreamChanged'),
    'invert_salt_check': ('if r = w.recheck_salt then ok (core.result.Result.Err ImprintError.StreamChanged)',
                          'if r = w.recheck_salt then do'),
    'challenge_repeats_first_byte': ('w.digest.index_usize 0#usize', 'Array.repeat 32#usize i', 's.pk.root } w.digest'),
    'sign_stream_reversed': ('Calls.sign (toHost s) x r', 'Calls.sign (toHost s) r x'),
    'changed_as_too_long': ('else ok (core.result.Result.Err ImprintError.StreamTooLong)',
                            'else ok (core.result.Result.Err ImprintError.StreamChanged)'),
    'invert_stream_verdict': ('Calls.check', 'then ok (core.result.Result.Err VerifyError.InvalidImprint)',
                              'then ok (core.result.Result.Ok ())'),
    'too_long_as_invalid': ('VerifyError.InvalidImprint) = ok (core.result.Result.Err VerifyError.StreamTooLong)',),
    'mask_wrong_direction': ('>>> tz)', 'wrapping_shl (UScalar.cast UScalarTy.U32 tz)'),
    'forest_wrong_sibling': ('^^^ 1#usize', '^^^ 2#usize'),
    'wrong_rank_window': ('27#i32 = 28#i32',),
    'parent_count': ('1#usize <<< Usize.wrapping_sub 14#usize', 'Usize.wrapping_shr 1#usize'),
    'wrong_capture_cut': ('4#u8 - ', 'U8.wrapping_add 4#u8'),
    'binomial_second_bit': ('<<< x.wrapping_sub 1#usize', 'wrapping_shl', 'x.wrapping_sub 2#usize'),
    'selector_overlap': ('<<< 8#i32', 'wrapping_shl', 'IScalar.hcast UScalarTy.U32 7#i32'),
    'standalone_wrong_stride': ('1#u64 <<< 14#i32', 'U64.wrapping_shl 1#u64', 'UScalarTy.U32 13#i32'),
    'keep_used_positions': ('FromUsizeBool.from', '= 0#u64', '= 1#u64'),
    'wave_skip_step': ('+ 1#u64', 'wrapping_add 2#u64'),
    'chain_overlap': ('<<< 44#i32', 'U64.wrapping_shl', 'IScalar.hcast UScalarTy.U32 43#i32'),
    'wrong_tree_shift': ('>>> 8#usize', 'U32.wrapping_shl', 'UScalar.cast UScalarTy.U32 8#usize'),
    'wrong_salt_domain': ('3#u64 <<< 54#i32', 'U64.wrapping_shl 3#u64', 'UScalarTy.U32 53#i32'),
    'sign_challenge_as_salt': ('release.Signet.sign_once s x r', 'r x (Array.repeat 6656#usize',
                               'release.one_time.verify_core'),
    'heap_reversed_index': ('+ u)', 'Usize.wrapping_sub', ' u))'),
    'host_chain_gap': ('<<< 2#i32', 'wrapping_shl', 'IScalar.hcast UScalarTy.U32 3#i32'),
    'undersized_scratch': ('wrapping_mul 256#usize 16#usize', 'wrapping_mul 256#usize 15#usize'),
    'tile_misses_capture': ('Slice.copy_from_slice', 'index_mut_back s2))) (ok (ControlFlow.cont'),
    'wrong_digit_mask': ('&&& 1#u64', '&&& 2#u64'),
    'repeat_first_seed_byte': ('Array.index_usize x 0#usize', 'boot e q (Array.repeat 64#usize i)', 'boot e q x'),
    'accept_key_prefix': ('k { «end» := 48#usize }', 'try_from 48#usize s', 'try_from 48#usize k'),
    'owner_tag_shift': ('U64.wrapping_shl 1#u64', 'UScalarTy.U32 31#i32', 'ok 4294967296#u64'),
    'third_chunk_on_two_chunk_path': ('Usize.wrapping_mul 3#usize release.CHUNK_LEN', '2#usize * CHUNK_LEN',
                                      'hash_two_chunks_unrolled'),
}


def require_goal(name: str, line: str, output: str) -> None:
    """One proof error, with the disagreement in the first failed goal
    (or the expected type of that goal), not anywhere in the context.
    """
    errors = [s for s in output.splitlines() if (loc := _LOCATION.match(s)) and loc[2] not in _SECONDARY]
    assert errors == [line], f'{name}: unexpected additional diagnostics: {errors}'
    detail = output.split(line, 1)[1]
    first = re.split(r"(?m)^(?:.+\.lean:\d+:\d+: error|'.+' (?:depends|does not depend))", detail, maxsplit=1)[0]
    mismatch = line.endswith(('Type mismatch', 'Application type mismatch: The argument'))
    marker = 'but is expected to have type' if mismatch else '⊢'
    context, _, goal = first.partition(marker)
    if name in RECIPIENT_TYPES or name in FLASH_PAIRS:
        assert mismatch and '⊢' not in first and first.count(marker) == 1 and context.count('\nhas type\n') == 1
    if name in RECIPIENT_TYPES:
        assert line.endswith('Application type mismatch: The argument')
        actual = context.split('\nhas type\n')[1]
        needed, site, _ = goal.partition('\nin the application\n')
        assert site and '$' not in first
        left, right = ' '.join(actual.split()), ' '.join(needed.split())
        if name == 'bare_hedge':
            right = re.sub(r'w✝[⁰¹²³⁴⁵⁶⁷⁸⁹]*', '$salt', right)
        assert (left, right) == RECIPIENT_TYPES[name], (name, left, right)
        return
    if name in RECIPIENT_RESULTS:
        assert line.endswith('unsolved goals') and first.count(marker) == 1
        expected, = RECIPIENT_RESULTS[name]
        if name in ('bare_domain', 'bare_decision'):
            assert 'pass : release.one_time.verify_core { hasher := pk.p } pk.root x y = ok true' in context.splitlines()
        if name == 'bare_domain':
            # The same key-derivation counter must actually replace the
            # *different* finalization counter in the disputed call.
            def counter(label):
                found = re.findall(r'^' + label + r' = ok (w✝[⁰¹²³⁴⁵⁶⁷⁸⁹]*)$', context, re.M)
                assert len(found) == 1
                return found[0]
            key = counter(r'km : release\.params\.t_k_msg')
            final = counter(r'fin : release\.params\.t_h_msg_fin')
            assert key != final
            step = 'finalized : release.engine.HashEngine.compress_at { hasher := pk.p } d.to_slice '
            assert step + final + ' = ok x' in context.splitlines()
            expected = expected.replace('$key', key)
        assert ' '.join(goal.split()) == expected, (name, goal)
        return
    if name in FLASH_PAIRS:
        assert line.endswith('Type mismatch') and 'v#' not in goal, name
        variables = {}
        text = re.sub(r'v✝[⁰¹²³⁴⁵⁶⁷⁸⁹]*', lambda m: variables.setdefault(m[0], f'v#{len(variables)}'),
                      ' '.join(goal.split()))
        assert text == FLASH_PAIRS[name], (name, text)
        return
    if name in RESTORE_RESULTS:
        assert line.endswith('unsolved goals') and first.count(marker) == 1, name
        if name == 'flash_c1':
            assert {'hit : d.call read 1#usize = ok other', 'bad : other ≠ s.pk.root'} <= set(context.splitlines())
        text = ' '.join(goal.split())
        assert text.startswith('(do ') and text.count(') = ') == 1, name
        for term, side in zip(RESTORE_RESULTS[name], text.split(') = '), strict=True):
            assert re.search(r"(?<![\w'])" + re.escape(term) + r"(?![\w'])", side), (name, term)
        return
    if name.endswith('_ignores_pin'):
        # A different answer on a matching key is not this fault.
        assert 'hit : ¬↑k = ↑a' in context.splitlines(), f'{name}: not the key mismatch branch'
    text = ' '.join(goal.partition('\n\n')[0].partition('⊢')[0].split())
    assert all(part in text for part in GOALS[name]), f'{name}: wrong failed goal: {text[:1200]}'


def copy_workspace(dst: Path) -> None:
    dst.mkdir(parents=True)
    for name in ('Cargo.toml', 'Cargo.lock', 'src', 'crates'):
        src = ROOT / name
        if src.is_dir():
            shutil.copytree(src, dst / name)
        elif src.is_file():
            shutil.copy2(src, dst / name)


def release_body(target: str) -> bool:
    return target.startswith(('Profile', 'Stream', 'Restore', 'Mesh', 'Relay'))


def control_profile(sl: str, target: str) -> str:
    if release_body(target):
        assert sl in release_profile.MODULES, (sl, target)
        return 'release'
    if sl == 'QuickVerify':
        return 'dev+release'
    return 'release' if sl in extract_lib.GATES else 'dev'


def cone_to_target(slice_name: str, target_mod: str) -> list[tuple[str, str, str]]:
    """Minimal ordered list of Lean modules from `slice_name` to `target_mod`."""
    all_tasks = check.tasks()
    imp_cache = check.prerequisites(all_tasks)
    assert target_mod in imp_cache, f'unknown target module {target_mod}'

    # Ancestors of target_mod
    anc: set[str] = set()
    stack = [target_mod]
    while stack:
        cur = stack.pop()
        if cur in anc:
            continue
        anc.add(cur)
        stack.extend(imp_cache[cur])

    # The dev types and functions are the clean reference in a profile
    # control. Force the changed function itself to be a target ancestor.
    if release_body(target_mod):
        dirty = {'Rel/' + slice_name}
    else:
        dirty = {f'{slice_name}/Types', f'{slice_name}/Funs'}
        if slice_name == 'QuickVerify':
            dirty.add('QuickVerify/Release')
    assert dirty <= anc, (target_mod, dirty - anc)
    changed = True
    while changed:
        changed = False
        for m in anc:
            if m not in dirty and (imp_cache[m] & dirty):
                dirty.add(m)
                changed = True

    assert target_mod in dirty, f'{target_mod} does not depend on {slice_name}'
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


def body(src: bytes) -> list[bytes]:
    # Ignore doc locations and formatting, not changes to expressions.
    return re.sub(rb'/-.*?-/', b'', src, flags=re.S).split()


def bind_release_control(sl: str, build: Path, sdir: Path, overlay: Path) -> str:
    """Do not use pin rejection as evidence. Compile the new body against
    exactly the same types, external templates, binders and release callees.
    """
    clean = build.parent / 'release' / sl
    def signatures(folder):
        return {p.name: check.digest(p) for p in folder.glob('*.lean') if p.name != 'Funs.lean'}
    sig = signatures(clean)
    assert 'Types.lean' in sig and signatures(sdir) == sig, f'{sl}: changed signature or template'
    raw = (sdir / 'Funs.lean').read_bytes()
    before = (clean / 'Funs.lean').read_bytes()
    assert body(raw) != body(before), f'{sl}: unchanged raw functions'
    assert release_profile.inventory(raw) == release_profile.inventory(before), f'{sl}: unexpected arithmetic inventory'
    bound = release_profile.bind(sl, extract_lib.bind_slice_bytes(sl, 'Funs.lean', raw))
    original = (build.parent / check.GENERATED / 'Rel' / (sl + '.lean')).read_bytes()
    assert body(bound) != body(original), f'{sl}: unchanged release functions'
    assert not check.BAD_RE.search(bound.decode()), sl
    return release_profile.write(overlay, sl, bound)


def run_control(
    ctrl: Control,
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
    client = None
    if sl in extract_lib.LOWER_PLANS and sl not in CORE_SLICES:
        client = extract_lib.stage_consumer(csrc, cdir, env)
    if rel == 'tools/verify/clients.rs':
        assert sl == 'Intake' and client is not None
        fpath = client / 'src/lib.rs'
    else:
        fpath = csrc / rel
    text = fpath.read_text()
    assert text.count(old) == 1, f'{name}: expected 1 match in {rel}, got {text.count(old)}'
    fpath.write_text(text.replace(old, new, 1))

    # 1. Re-extract ONLY the mutated slice with Charon + Aeneas
    sdir = cdir / 'slice'
    profile = control_profile(sl, expected_mod)
    release = profile == 'release'
    sources = {fn: sdir / fn for fn in ('Types.lean', 'Funs.lean')}
    if sl == 'QuickVerify':
        # Plant the same fault in BOTH profiles. Equality of the two
        # replies must survive; the dispatch specification must not.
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
        assert client is not None
        extract_lib.extract_lower_slice(sl, csrc, client, core_src, sdir, env, release=release)

    # 2. Apply exact audited binding transform & verify the mutation reached Lean
    overlay_src = cdir / 'overlay_src'
    overlay_obj = cdir / 'overlay_obj'
    overlay_obj.mkdir()
    if release_body(expected_mod):
        assert release and ctrl in RELEASE_CONTROLS
        dirty = {'Rel/' + sl: bind_release_control(sl, lean_build, sdir, overlay_src)}
    else:
        (overlay_src / sl).mkdir(parents=True)
        dirty = {}
        for fn, src in sources.items():
            bound = extract_lib.bind_slice_bytes(sl, fn, src.read_bytes())
            orig = (extract_lib.proof_dir(sl) / fn).read_bytes()
            if fn in ('Funs.lean', 'Release.lean'):
                assert body(bound) != body(orig), f'{name}: mutation did not change {sl} functions'
            (overlay_src / sl / fn).write_bytes(bound)
            dirty[sl + '/' + Path(fn).stem] = extract_lib.sha(bound)

    # 3. Recompile ONLY the minimal dependency cone from `sl` -> `expected_mod`
    cone = cone_to_target(sl, expected_mod)
    assert dirty.keys() <= {mod for _, _, mod in cone} and cone[-1][2] == expected_mod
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
            assert check.digest(root_dir / (mod + '.lean')) == dirty[mod]
        else:
            root_dir = (lean_build.parent if subdir == check.GENERATED else VER) / subdir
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
            if ctrl in RELEASE_CONTROLS:
                require_goal(name, evidence, p.stdout)
            with (work_root / (name + '.log')).open('x') as f:
                f.write(p.stdout)
            elapsed = round(time.monotonic() - t0, 2)
            print(f'[blincs-control] PASS {name} ({sl}/{profile}) -> {evidence} ({elapsed}s)', flush=True)
            return {'name': name, 'slice': sl, 'profile': profile, 'rejected_in': mod,
                    'diagnostic': evidence, 'cone_len': len(cone), 'bound_sha256': dirty, 'seconds': elapsed}

    raise AssertionError(f'{name}: unreachable')


def verify_generated(work: Path, sl: str, pair: dict) -> None:
    """Recheck the retained clean comparison inputs, not just their names."""
    dev = work / 'slices' / sl
    release = work / 'release' / sl
    for path, receipt in ((dev, pair), (release, pair['release'])):
        assert {p.name: check.digest(p) for p in path.glob('*.lean')} == receipt['files'], path
        if sl in extract_lib.TEMPLATES:
            extract_lib.signatures(sl, path)
    d = (dev / 'Funs.lean').read_bytes()
    r = (release / 'Funs.lean').read_bytes()
    receipt = pair['release']
    extract_lib.check_dual(sl, pair, receipt, bodies=(d, r))
    assert release_profile.inventory(r) == (receipt['wrapping_sites'], receipt['wrapping_shifts']), sl
    assert release_profile.blake3.hash(r).hex() == receipt['functions_blake3'], sl
    if sl in release_profile.MODULES:
        bound = release_profile.bind(sl, extract_lib.bind_slice_bytes(sl, 'Funs.lean', r))
        assert extract_lib.sha(bound) == receipt['bound_sha256'], sl
        assert release_profile.blake3.hash(bound).hex() == receipt['bound_blake3'], sl
        assert bound == (work / check.GENERATED / 'Rel' / (sl + '.lean')).read_bytes(), sl


def baseline(lean_build: Path) -> str:
    assert lean_build.name == 'lean_build' and (lean_build / 'mine/FinalAudit.olean').is_file()
    info = json.loads((lean_build.parent / 'summary.json').read_text())
    assert info['target'] == extract_lib.TARGET and info['build']['modules'] == check.MODULES
    assert set(info['kernel']['checkers']) == {'leanchecker', 'leanchecker-paranoid'}
    assert set(info['extract']['slices']) == set(extract_lib.ALL)
    assert info['input_sha256'] == check.input_sha256(), 'baseline out of date; rerun check.py'
    assert info['kernel']['export_sha256'] == check.digest(lean_build.parent / 'kernel/proof.ndjson')
    assert info['kernel']['roots'] == len(check.ROOTS)
    assert info['kernel']['release_chain_verified'] == len(check.RELEASE_CHAIN)
    assert info['kernel']['release_code_paths'] == {k: len(v) for k, v in check.EXECUTIONS.items()}
    index, _, _ = extract_lib.find_registry_index(Path(os.environ['CARGO_HOME']))
    for profile in ('slices', 'release'):
        extract_lib.check_client_links(lean_build.parent / profile, index)
    consumer = lean_build.parent / 'consumer'
    extract_lib.check_consumer_lock(ROOT, consumer)
    assert (consumer / 'src/lib.rs').read_bytes() == (VER / 'clients.rs').read_bytes()
    for name in ('pin_checks.rs', 'compact_checks.rs'):
        assert (consumer / 'src/bin' / name).read_bytes() == (VER / name).read_bytes()
    compact = info['extract']['compact_checks']
    assert compact == {'host': info['extract']['pin_checks']['host'], 'vectors': 3,
                       'prefix_bits': 256, 'root_bits': 128, 'slots': 9, 'views': 2,
                       'features': [], 'kat': list(extract_lib.KAT), 'salt_bits': 256, 'extended': 3, 'receivers': 2}
    extract_lib.check_recipient(lean_build.parent, info['extract']['slices'])
    for sl in extract_lib.DUAL:
        verify_generated(lean_build.parent, sl, info['extract']['slices'][sl])
    return info['input_sha256']


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('lean_build', type=Path)
    parser.add_argument('out_dir', type=Path, nargs='?')
    parser.add_argument('--compact', action='store_true', help='keep diagnostics, not successful control workspaces')
    parser.add_argument('--jobs', type=int, default=min(4, max(1, (os.cpu_count() or 2) // 2)))
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error('--jobs must be positive')
    lean_build = args.lean_build.resolve()
    work_root = fresh_dir(args.out_dir, 'blincs-controls-')
    print(f'[blincs-controls] artifacts: {work_root}', flush=True)
    inputs = baseline(lean_build)
    driver = check.digest(Path(__file__))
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
            for task in done:
                result = task.result()
                results.append(result)
                if args.compact:
                    shutil.rmtree(work_root / result['name'])
    results.sort(key=lambda r: [c[0] for c in CONTROLS].index(r['name']))
    assert [r['name'] for r in results] == [c[0] for c in CONTROLS]
    assert inputs == baseline(lean_build), 'baseline inputs changed during controls'
    assert driver == check.digest(Path(__file__)), 'controls changed during run'
    summary = {'total': len(results), 'seconds': round(time.monotonic() - t0, 2),
               'input_sha256': inputs, 'driver_sha256': driver, 'controls': results}
    (work_root / 'controls_summary.json').write_text(json.dumps(summary, indent=2) + '\n')
    print(f'[blincs-controls] PASS: {len(results)}/{len(CONTROLS)} planted faults rejected cleanly in {summary["seconds"]}s')


if __name__ == '__main__':
    main()
