#!/usr/bin/env bash
# Live planted Rust source fault controls for the flagship `blincs_verify` + `CompactSigningKey` +
# host SIMD signer + `backend.rs` (`crates/blincs-verify/src/backend.rs` & `src/backend.rs`) Lean 4 proofs.
#
# For each of 41 realistic cryptographic bugs injected into a disposable copy of
# `crates/blincs-verify` and `src/`, this script runs:
#   1. Live Charon -> Aeneas extraction (`extract.sh verify`, `signer`, or `host`) on the mutated Rust crate
#   2. Lean 4.36.0 compilation of the extracted module + target proof chain
#   3. Asserts the extracted module compiles and the Lean proof REJECTS the mutated Rust code.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_DIR="${REPO_DIR:-$(cd "$SCRIPT_DIR/../.." && pwd)}"
LEAN_BIN="${LEAN_BIN:-$(command -v lean || echo "$HOME/.elan/bin/lean")}"

if [[ -z "${AENEAS_ROOT:-}" ]]; then
  echo "ERROR: AENEAS_ROOT must point to the Aeneas Lean backend directory." >&2
  exit 2
fi
if ! command -v charon >/dev/null 2>&1 || ! command -v aeneas >/dev/null 2>&1; then
  echo "ERROR: charon and aeneas must be on PATH." >&2
  exit 2
fi

AENEAS_LP="${AENEAS_ROOT}/.lake/build/lib/lean:${AENEAS_ROOT}/.lake/packages/batteries/.lake/build/lib/lean:${AENEAS_ROOT}/.lake/packages/Qq/.lake/build/lib/lean:${AENEAS_ROOT}/.lake/packages/aesop/.lake/build/lib/lean:${AENEAS_ROOT}/.lake/packages/proofwidgets/.lake/build/lib/lean:${AENEAS_ROOT}/.lake/packages/importGraph/.lake/build/lib/lean:${AENEAS_ROOT}/.lake/packages/LeanSearchClient/.lake/build/lib/lean:${AENEAS_ROOT}/.lake/packages/plausible/.lake/build/lib/lean:${AENEAS_ROOT}/.lake/packages/mathlib/.lake/build/lib/lean"

SCRATCH_BASE="${TMPDIR:-$HOME/tmp}"
mkdir -p "$SCRATCH_BASE"
WORK="$(mktemp -d "${SCRATCH_BASE}/blincs_flagship_controls_XXXXXX")"
trap 'rm -rf "$WORK"' EXIT

cat > "$WORK/check_thm_line.lean" <<'LEANEOF'
import Lean
open Lean

def posLe (a b : Position) : Bool :=
  a.line < b.line || (a.line == b.line && a.column ≤ b.column)

def posLt (a b : Position) : Bool :=
  a.line < b.line || (a.line == b.line && a.column < b.column)

def parsePos? (s : String) : Option Position :=
  match s.splitOn ":" with
  | [l, c] => match l.toNat?, c.toNat? with
    | some ln, some col => some { line := ln, column := col }
    | _, _ => none
  | _ => none

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let modName := args[0]!.toName
  let env ← importModules #[{ module := modName }] {}
  let some modIdx := env.getModuleIdx? modName
    | throw (IO.userError s!"module {modName} not found")
  let consts := env.header.moduleData[modIdx.toNat]!.constNames
  let mut ranges : Array (Position × Position × Name) := #[]
  for n in consts do
    if let some (.thmInfo _) := env.find? n then
      if let some r := declRangeExt.find? env n then
        ranges := ranges.push (r.range.pos, r.range.endPos, n)
  for tok in args.drop 1 do
    let some p := parsePos? tok
      | throw (IO.userError s!"invalid line:col {tok}")
    match ranges.find? (fun (s, e, _) => posLe s p && posLt p e) with
    | some (_, _, n) => IO.println s!"{tok}=thm:{n}"
    | none => IO.println s!"{tok}=not-thm"
LEANEOF

# Controls: id ~ rel_rust_file ~ old_snippet ~ new_snippet ~ proof_chain_csv ~ desc ~ kind(verify|signer|host)
CONTROLS=(
  "ctrl1_ctx_len_bypass~crates/blincs-verify/src/shape.rs~pub const MAX_CTX_LEN: usize = 255;~pub const MAX_CTX_LEN: usize = 256;~BackendContract,ServilVerifyProof,ShapeAndTweaksProof,CodingProof,EndToEndFlagshipProof~MAX_CTX_LEN 255->256 framing bypass~verify"
  "ctrl2_tweak_domain_sep~crates/blincs-verify/src/shape.rs~pub const T_K_MSG: u64 = t_kdf(0xC, 0);~pub const T_K_MSG: u64 = t_kdf(0xD, 0);~BackendContract,ShapeAndTweaksProof~T_K_MSG domain tag 0xC->0xD~verify"
  "ctrl3_shape_version~crates/blincs-verify/src/shape.rs~if ver != 1 {~if ver > 1 {~BackendContract,ShapeAndTweaksProof~Shape::from_bytes accepts version 0~verify"
  "ctrl4_wots_pascal~crates/blincs-verify/src/coding.rs~const INIT_C0: u64 = comb_u64(63, 23);~const INIT_C0: u64 = comb_u64(63, 22);~BackendContract,ShapeAndTweaksProof,CodingProof~WOTS-MT Pascal INIT_C0 C(63,23)->C(63,22)~verify"
  "ctrl5_wots_wave4_step~crates/blincs-verify/src/verified_path.rs~w_ctr[i4] = t_wots_chain(layer, pos, b4[i4], 3);~w_ctr[i4] = t_wots_chain(layer, pos, b4[i4], 2);~BackendContract,ServilVerifyProof,ShapeAndTweaksProof,CodingProof,EndToEndFlagshipProof~wots_wave4 step counter 3->2~verify"
  "ctrl6_reserved_bit26_bypass~crates/blincs-verify/src/shape.rs~        if ((v >> 26) & 1) != 0 {~        if ((v >> 26) & 0) != 0 {~BackendContract,ShapeAndTweaksProof~Shape::from_bytes accepts reserved bit 26 (retired has_e_hi)~verify"
  "ctrl7_batch_mismatch_zero_bypass~crates/blincs-verify/src/verified_path.rs~        out_valid[z] = false;~        out_valid[z] = true;~BackendContract,ServilVerifyProof,ShapeAndTweaksProof,CodingProof,EndToEndFlagshipProof,BatchVerifyProof~verify_batch_with fails open (sets out_valid[z]=true instead of false)~verify"
  "ctrl8_batch_count_off_by_one~crates/blincs-verify/src/verified_path.rs~            valid_count += 1;~            valid_count += 2;~BackendContract,ServilVerifyProof,ShapeAndTweaksProof,CodingProof,EndToEndFlagshipProof,BatchVerifyProof~verify_batch_with valid_count double-increment (+1->+2)~verify"
  "ctrl9_coding_inv64_seed~crates/blincs-verify/src/coding.rs~    let mut inv = 3u64.wrapping_mul(d) ^ 2;~    let mut inv = 3u64.wrapping_mul(d) ^ 3;~BackendContract,ShapeAndTweaksProof,CodingProof~Coding inv64_odd Newton seed ^2 mutated to ^3~verify"
  "ctrl10_stream_ctx_prefix_tag~crates/blincs-verify/src/verified_path.rs~let prefix = [0x00u8, ctx.len() as u8];~let prefix = [0x01u8, ctx.len() as u8];~BackendContract,ServilVerifyProof,ShapeAndTweaksProof,CodingProof,EndToEndFlagshipProof,StreamingVerifierProof~Streaming VerifierState mutates 0x00 framing domain byte to 0x01~verify"
  "ctrl11_signer_c1_cache_gate_bypass~src/compact.rs~if !B::ct_eq_24(&derived_vk, verifying_key.as_bytes()) {~if !B::ct_eq_24(verifying_key.as_bytes(), verifying_key.as_bytes()) {~SignerBridge,SignerBackendProof,ServilSignerProof,SignerCoreProof,SignerProof~CompactSigningKey C1 cache commitment gate bypassed~signer"
  "ctrl12_signer_cache_rebuild_tweak~src/compact.rs~cache[parent_slot] = B::thash16_in32(p, &pair, t_ht_node(1, 0, EMB_H1 as u8, h as u8, u as u64));~cache[parent_slot] = B::thash16_in32(p, &pair, t_ht_node(1, 0, EMB_H1 as u8, h as u8, (u as u64) ^ 1));~SignerBridge,SignerBackendProof,ServilSignerProof,SignerCoreProof,SignerProof~CompactSigningKey 127-node upper-tree rebuild from 2 KiB Flash frontier corrupts node tweak~signer"
  "ctrl13_signer_wots_cut_off_by_one~src/one_time.rs~write_node16(out, out_off + c0 * N, &cur[c0]);~write_node16(out, out_off + c0 * N, &cur[0]);~SignerBridge,SignerBackendProof,SignerCoreProof~WOTS_SignCapture step-0 capture writes chain 0 instead of c0~signer"
  "ctrl14_signer_fors_sibling_xor_dropped~src/few_time.rs~if u == ((target >> h) ^ 1) {~if u == (target >> h) {~SignerBridge,SignerBackendProof,SignerCoreProof~FORS merkle_push_fors sibling XOR ^1 dropped~signer"
  "ctrl15_signer_kdf_sk_tree_tag~src/params.rs~let sk_tree = B::thash32_in0(&master, T_SK_TREE);~let sk_tree = B::thash32_in0(&master, T_SK_TREE ^ T_SK_TREE ^ T_SK_PRF);~SignerBridge,SignerBackendProof,SignerCoreProof~SecretKey::derive_with collapses T_SK_TREE onto T_SK_PRF~signer"
  "ctrl16_signer_glitch_double_exec_bypass~src/lib.rs~if !ct_eq_bytes(d1, d2) {~if false && !ct_eq_bytes(d1, d2) {~SignerBridge,SignerBackendProof,ServilSignerProof,SignerCoreProof,SignerProof~Shared pre-release gate glitch-hardening double-execution check bypassed~signer"
  "ctrl17_signer_stream_toctou_bypass~src/content.rs~if self.len1 != self.len2 || !ct_eq_bytes(&self.d_salt1, &d_salt2) {~if self.len1 != self.len2 || !ct_eq_bytes(&self.d_salt1, &self.d_salt1) {~SignerBridge,SignerBackendProof,ServilSignerProof,SignerCoreProof,SignerProof,StreamingSignerProof~Streaming signer pass-1/pass-2 TOCTOU D_salt check bypassed~signer"
  "ctrl18_signer_stream_msg_prefix_tag~src/content.rs~let msg_prefix = [0x00u8, ctx.len() as u8];~let msg_prefix = [0x01u8, ctx.len() as u8];~SignerBridge,SignerBackendProof,ServilSignerProof,SignerCoreProof,SignerProof,StreamingSignerProof~Streaming signer D_msg 0x00 framing domain byte mutated to 0x01~signer"
  "ctrl19_cache_budget_bypass~src/params.rs~if avail < MAX_CACHE_LEVELS { avail } else { MAX_CACHE_LEVELS }~if avail < MAX_CACHE_LEVELS { avail } else if h_top == 22 { MAX_CACHE_LEVELS } else { MAX_CACHE_LEVELS + 1 }~SignerBridge,SignerBackendProof,ServilSignerProof,SignerCoreProof,SignerProof,StreamingSignerProof~Unified frontier cache_p_cut bypasses MAX_CACHE_LEVELS (14->15) on non-Default Expert shapes~signer"
  "ctrl20_shared_prerelease_gate_bypass~src/lib.rs~B::ct_eq_16(&root, expected_root) && B::ct_eq_24(&candidate_vk, vk)~B::ct_eq_16(&root, expected_root) || true~SignerBridge,SignerBackendProof,ServilSignerProof,SignerCoreProof,SignerProof~Shared all-shape pre-release VerifyCore gate bypassed~signer"
  "ctrl21_backend_vk_domain~crates/blincs-verify/src/backend.rs~const VK_DOMAIN: [u8; 12] = *b\"BLINCS-VK-v1\";~const VK_DOMAIN: [u8; 12] = *b\"BLINCS-VK-v2\";~BackendContract,ServilVerifyProof~backend.rs VK_DOMAIN tag v1->v2~verify"
  "ctrl22_backend_ct_eq_24_trunc~crates/blincs-verify/src/backend.rs~while i < 24 {~while i < 23 {~BackendContract,ServilVerifyProof~backend.rs ct_eq_24 truncates comparison loop (24->23)~verify"
  "ctrl23_backend_hash_framed_short_ctr~crates/blincs-verify/src/backend.rs~return *Compressor::new(Mode::Keyed(key)).on_this_core().compress_at(&blk[..tot], 0).as_bytes();~return *Compressor::new(Mode::Keyed(key)).on_this_core().compress_at(&blk[..tot], 1).as_bytes();~BackendContract,ServilVerifyProof~backend.rs hash_framed <=64B fast path mutates counter 0->1~verify"
  "ctrl24_backend_hash_framed_mid_prefix~crates/blincs-verify/src/backend.rs~buf[..p_len].copy_from_slice(prefix);~buf[..p_len].fill(0);~BackendContract,ServilVerifyProof~backend.rs hash_framed <=1024B TreeHasher path zeroes prefix~verify"
  "ctrl25_backend_hash_framed_long_prefix~crates/blincs-verify/src/backend.rs~    h.update(prefix);~    h.update(&[]);~BackendContract,ServilVerifyProof~backend.rs hash_framed >1024B streaming path drops prefix~verify"
  "ctrl26_backend_d_msg_domain~crates/blincs-verify/src/backend.rs~        let prefix = [0x00u8, ctx.len() as u8];~        let prefix = [0x01u8, ctx.len() as u8];~BackendContract,ServilVerifyProof~backend.rs hash_d_msg_framed mutates 0x00 domain byte to 0x01~verify"
  "ctrl27_backend_d_salt_domain~src/backend.rs~        let prefix = [0u8, 0, 0, 0, 0, 0, 0, 0, 0x00, ctx.len() as u8];~        let prefix = [0u8, 0, 0, 0, 0, 0, 0, 0, 0x01, ctx.len() as u8];~SignerBridge,SignerBackendProof,ServilSignerProof~src/backend.rs hash_d_salt_framed mutates 0x00 domain byte to 0x01~signer"
  "ctrl28_backend_wots_step4_count~src/backend.rs~Compressor::new(Mode::Keyed(p)).on_this_core().compress_chains_16_strided_trunc16(raw, base_ctr, 4, 4, &mut out);~Compressor::new(Mode::Keyed(p)).on_this_core().compress_chains_16_strided_trunc16(raw, base_ctr, 4, 3, &mut out);~SignerBridge,SignerBackendProof,ServilSignerProof~src/backend.rs wots_chains_64_step4 step count mutated 4->3~signer"
  "ctrl29_backend_fors_prf_ctr~src/backend.rs~Compressor::new(Mode::Keyed(sk_tree)).on_this_core().compress_counter_range(&[], base_ctr, &mut pairs[..2]);~Compressor::new(Mode::Keyed(sk_tree)).on_this_core().compress_counter_range(&[], base_ctr ^ 1, &mut pairs[..2]);~SignerBridge,SignerBackendProof,ServilSignerProof~src/backend.rs fors_prf_4 counter base_ctr mutated to base_ctr ^ 1~signer"
  "ctrl30_backend_stream_hasher_update~crates/blincs-verify/src/backend.rs~        self.0.update(input);~        self.0.update(&[]);~SignerBridge,SignerBackendProof,ServilSignerProof~backend.rs ServilStreamHasher::update drops input slice~signer"
  "ctrl31_kmsg_r_tail_trunc~crates/blincs-verify/src/verified_path.rs~        msg60[i] = r[i];~        msg60[i] = if i < 28 { r[i] } else { 0 };~BackendContract,ServilVerifyProof,ShapeAndTweaksProof,CodingProof,EndToEndFlagshipProof~derive_k_msg_with zeroes R[28..32] tail (32 B -> 28 B truncation)~verify"
  "ctrl32_signer_master_kdf_tag~src/params.rs~let master = B::thash32_in4(entropy, &shape4, T_MASTER);~let master = B::thash32_in4(entropy, &shape4, T_MASTER ^ T_MASTER ^ T_PK_SEED);~SignerBridge,SignerBackendProof,SignerCoreProof~SecretKey::derive_with collapses Step-1 T_MASTER onto T_PK_SEED~signer"
  "ctrl33_signer_embedded_shape_gate~src/compact.rs~    a[0] == b[0] && a[1] == b[1] && a[2] == b[2] && a[3] == b[3]~    a[0] == b[0] && a[1] == b[1] && a[2] == b[2] && a[3] >= b[3]~SignerBridge,SignerBackendProof,ServilSignerProof,SignerCoreProof,SignerProof~CompactSigningKey shape_is_embedded relaxes byte-3 check == to >= (accepts non-Embedded shapes)~signer"
  "ctrl34_host_fors_p1_node_tweak~src/few_time.rs~let base_ctr = t_fors_node(j, i_u8, h_parent as u8, 0);~let base_ctr = t_fors_node(j, i_u8, h_parent as u8, 1);~HostContract,HostForsProof~Host fors_sign_host Phase 1 corrupts FORS node base tweak (0->1)~host"
  "ctrl35_host_wots_capture_step~src/one_time.rs~pub_oc.compress_chains_16_strided_trunc16(cur, t_wots_chain(layer, pos, 0, step), 4, 1, &mut step_tmp);~pub_oc.compress_chains_16_strided_trunc16(cur, t_wots_chain(layer, pos, 0, step ^ 1), 4, 1, &mut step_tmp);~HostContract,HostWotsTileProof~Host wots_advance_and_capture corrupts WOTS chain step tweak (step->step^1)~host"
  "ctrl36_host_wots_tile_fold_stage2~src/one_time.rs~fill_wots_fold_ctrs(ctrs, ctx.layer, pos_start, count, 4, 16);~fill_wots_fold_ctrs(ctrs, ctx.layer, pos_start, count, 4, 17);~HostContract,HostWotsTileProof~Host gen_wots_leaves_tile stage-2 QuadFold64 offset 16->17~host"
  "ctrl37_host_eval_subtree_stack_sib~src/one_time.rs~if capture && idx == ((local_target >> h) ^ 1) {~if capture && idx == (local_target >> h) {~HostContract,HostForsProof,HostWotsTileProof,HostHypertreeProof~Host eval_subtree_host streaming stack drops sibling XOR ^1~host"
  "ctrl38_host_top_cache_vk_gate_bypass~src/one_time.rs~if !Blake3ServilBackend::ct_eq_24(&derived_vk, verifying_key) {~if !Blake3ServilBackend::ct_eq_24(verifying_key, verifying_key) {~HostContract,HostForsProof,HostWotsTileProof,HostHypertreeProof~Host TopCache::from_frontier_bytes bypasses H_VK commitment check~host"
  "ctrl39_host_reduce_top_cache_tweak~src/one_time.rs~th.compress_many_32_sequential_trunc16(pairs, t_ht_node(top_layer, 0, h_top as u8, h as u8, 0), &mut parents[parent_start..parent_start + np]);~th.compress_many_32_sequential_trunc16(pairs, t_ht_node(top_layer, 0, h_top as u8, h as u8, 1), &mut parents[parent_start..parent_start + np]);~HostContract,HostForsProof,HostWotsTileProof,HostHypertreeProof~Host reduce_top_cache_upper corrupts upper-tree node index tweak 0->1~host"
  "ctrl40_host_sign_hypertree_upper_idx~src/one_time.rs~top_cache.write_upper_auth_path(sub_idx as usize, upper_auth);~top_cache.write_upper_auth_path((sub_idx ^ 1) as usize, upper_auth);~HostContract,HostForsProof,HostWotsTileProof,HostHypertreeProof~Host sign_hypertree_host writes sibling subtree upper auth path (sub_idx->sub_idx^1)~host"
  "ctrl41_host_assemble_once_r_copy~src/lib.rs~out[36..68].copy_from_slice(r);~out[36..68].copy_from_slice(self.sk.public_seed());~HostContract,HostForsProof,HostWotsTileProof,HostHypertreeProof,HostSignerProof~Host SigningKey::assemble_once overwrites signature salt R with public seed P~host"
  "ctrl42_host_finalize_root_check_bypass~src/lib.rs~B::ct_eq_16(&root, expected_root) && B::ct_eq_24(&candidate_vk, vk)~B::ct_eq_24(&candidate_vk, vk)~HostContract,HostForsProof,HostWotsTileProof,HostHypertreeProof,HostSignerProof,HostPipelineProof~Host finalize_and_verify_sig_with drops expected_root equality check~host"
  "ctrl43_host_signature_from_bytes_bypass~src/lib.rs~parse_and_validate_header(bytes).ok_or(MalformedSignature)?;~let _ = parse_and_validate_header(bytes);~HostContract,HostForsProof,HostWotsTileProof,HostHypertreeProof,HostSignerProof,HostPipelineProof~Host Signature::from_bytes skips Option 3 header validation~host"
)

run_one_control() {
  local spec="$1"
  IFS='~' read -r cid relfile old_s new_s chain desc kind <<< "$spec"
  local cdir="$WORK/$cid"
  local rdir="$cdir/repo"
  local ldir="$cdir/lean"
  mkdir -p "$rdir/crates" "$ldir/BlincsVerify" "$ldir/BlincsSigner" "$ldir/BlincsHost"

  cp "$REPO_DIR/Cargo.toml" "$rdir/Cargo.toml"
  cp "$REPO_DIR/Cargo.lock" "$rdir/Cargo.lock"
  cp -R "$REPO_DIR/src" "$rdir/src"
  cp -R "$REPO_DIR/crates/blincs-verify" "$rdir/crates/blincs-verify"

  python3 - "$rdir/$relfile" "$old_s" "$new_s" <<'PY'
import sys
path, old, new = sys.argv[1], sys.argv[2], sys.argv[3]
txt = open(path, encoding="utf-8").read()
cnt = txt.count(old)
if cnt != 1:
    print(f"ERROR: expected 1 match for {old!r} in {path}, found {cnt}", file=sys.stderr)
    sys.exit(2)
open(path, "w", encoding="utf-8").write(txt.replace(old, new, 1))
PY

  local extract_mode="verify"
  local base_mods=()
  if [[ "$kind" == "signer" ]]; then
    extract_mode="signer"
    cp "$SCRIPT_DIR"/BlincsVerify/*.olean "$ldir/BlincsVerify/"
    cp "$SCRIPT_DIR"/BlincsFlagshipVerify.olean "$SCRIPT_DIR"/BlincsSpec.olean \
       "$SCRIPT_DIR"/BackendContract.olean "$SCRIPT_DIR"/ServilVerifyProof.olean \
       "$SCRIPT_DIR"/ShapeAndTweaksProof.olean \
       "$SCRIPT_DIR"/CodingProof.olean "$SCRIPT_DIR"/EndToEndFlagshipProof.olean \
       "$SCRIPT_DIR"/BatchVerifyProof.olean \
       "$SCRIPT_DIR"/StreamingVerifierProof.olean "$SCRIPT_DIR"/SignerSpec.olean "$ldir/"
    cp "$SCRIPT_DIR"/BlincsSigner/TypesExternal.lean "$SCRIPT_DIR"/BlincsSigner/FunsExternal.lean "$ldir/BlincsSigner/"
    cp "$SCRIPT_DIR"/BlincsSignerVerify.lean "$ldir/"
    cp "$SCRIPT_DIR"/SignerBridge.lean "$SCRIPT_DIR"/SignerBackendProof.lean \
       "$SCRIPT_DIR"/ServilSignerProof.lean \
       "$SCRIPT_DIR"/SignerCoreProof.lean "$SCRIPT_DIR"/SignerProof.lean \
       "$SCRIPT_DIR"/StreamingSignerProof.lean "$ldir/"
    base_mods=(BlincsSigner/TypesExternal BlincsSigner/Types BlincsSigner/FunsExternal BlincsSigner/Funs BlincsSignerVerify)
  elif [[ "$kind" == "host" ]]; then
    extract_mode="host"
    cp "$SCRIPT_DIR"/BlincsVerify/*.olean "$ldir/BlincsVerify/"
    cp "$SCRIPT_DIR"/BlincsSigner/*.olean "$ldir/BlincsSigner/"
    cp "$SCRIPT_DIR"/BlincsFlagshipVerify.olean "$SCRIPT_DIR"/BlincsSpec.olean \
       "$SCRIPT_DIR"/BackendContract.olean "$SCRIPT_DIR"/ServilVerifyProof.olean \
       "$SCRIPT_DIR"/ShapeAndTweaksProof.olean \
       "$SCRIPT_DIR"/CodingProof.olean "$SCRIPT_DIR"/EndToEndFlagshipProof.olean \
       "$SCRIPT_DIR"/BatchVerifyProof.olean \
       "$SCRIPT_DIR"/StreamingVerifierProof.olean "$SCRIPT_DIR"/SignerSpec.olean \
       "$SCRIPT_DIR"/BlincsSignerVerify.olean "$SCRIPT_DIR"/SignerBridge.olean \
       "$SCRIPT_DIR"/SignerBackendProof.olean "$SCRIPT_DIR"/ServilSignerProof.olean \
       "$SCRIPT_DIR"/SignerCoreProof.olean "$ldir/"
    cp "$SCRIPT_DIR"/BlincsHost/TypesExternal.lean "$SCRIPT_DIR"/BlincsHost/FunsExternal.lean "$ldir/BlincsHost/"
    cp "$SCRIPT_DIR"/BlincsHostVerify.lean "$ldir/"
    cp "$SCRIPT_DIR"/HostContract.lean "$SCRIPT_DIR"/HostForsProof.lean \
       "$SCRIPT_DIR"/HostWotsTileProof.lean "$SCRIPT_DIR"/HostHypertreeProof.lean \
       "$SCRIPT_DIR"/HostSignerProof.lean "$SCRIPT_DIR"/HostPipelineProof.lean "$ldir/"
    base_mods=(BlincsHost/TypesExternal BlincsHost/Types BlincsHost/FunsExternal BlincsHost/Funs BlincsHostVerify)
  else
    cp "$SCRIPT_DIR"/BlincsSpec.olean "$SCRIPT_DIR"/BlincsSpec.lean "$ldir/"
    cp "$SCRIPT_DIR"/BlincsVerify/TypesExternal.lean "$SCRIPT_DIR"/BlincsVerify/FunsExternal.lean "$ldir/BlincsVerify/"
    cp "$SCRIPT_DIR"/BlincsFlagshipVerify.lean "$ldir/"
    cp "$SCRIPT_DIR"/BackendContract.lean "$SCRIPT_DIR"/ServilVerifyProof.lean \
       "$SCRIPT_DIR"/ShapeAndTweaksProof.lean \
       "$SCRIPT_DIR"/CodingProof.lean "$SCRIPT_DIR"/EndToEndFlagshipProof.lean \
       "$SCRIPT_DIR"/BatchVerifyProof.lean \
       "$SCRIPT_DIR"/StreamingVerifierProof.lean "$ldir/"
    base_mods=(BlincsVerify/TypesExternal BlincsVerify/Types BlincsVerify/FunsExternal BlincsVerify/Funs BlincsFlagshipVerify)
  fi

  if ! REPO_DIR="$rdir" OUT_DIR="$ldir" "$SCRIPT_DIR/extract.sh" "$extract_mode" >"$cdir/extract.log" 2>&1; then
    echo "FAIL [$cid] unexpected Charon/Aeneas extraction error ($desc)" >&2
    tail -n 20 "$cdir/extract.log" >&2
    return 1
  fi

  for m in "${base_mods[@]}"; do
    if ! (cd "$ldir" && LEAN_PATH="$AENEAS_LP:$ldir" "$LEAN_BIN" -DwarningAsError=true -R . -o "${m}.olean" "${m}.lean" >"$cdir/lean_${m//\//_}.log" 2>&1); then
      echo "FAIL [$cid] extracted module ${m} itself failed to elaborate ($desc)" >&2
      tail -n 20 "$cdir/lean_${m//\//_}.log" >&2
      return 1
    fi
  done

  IFS=',' read -r -a mods <<< "$chain"
  local target_mod="${mods[${#mods[@]}-1]}"
  local failed_mod=""
  local failed_rc=0
  for m in "${mods[@]}"; do
    local rc=0
    (cd "$ldir" && LEAN_PATH="$AENEAS_LP:$ldir" "$LEAN_BIN" -DwarningAsError=true -R . -o "${m}.olean" "${m}.lean" >"$cdir/lean_${m}.log" 2>&1) || rc=$?
    if [[ "$rc" -ne 0 ]]; then
      failed_mod="$m"
      failed_rc="$rc"
      break
    fi
  done

  if [[ -z "$failed_mod" ]]; then
    echo "FAIL [$cid] Lean ACCEPTED mutated Rust code! ($desc)" >&2
    return 1
  fi
  if [[ "$failed_mod" != "$target_mod" ]]; then
    echo "FAIL [$cid] failed prematurely in ${failed_mod}.lean (rc=${failed_rc}) instead of designated target ${target_mod}.lean ($desc)" >&2
    tail -n 25 "$cdir/lean_${failed_mod}.log" >&2
    return 1
  fi
  if [[ ! -f "$SCRIPT_DIR/${target_mod}.olean" ]]; then
    echo "FAIL [$cid] missing baseline ${target_mod}.olean in $SCRIPT_DIR (run verify_flagship.sh or compile baseline modules first)" >&2
    return 1
  fi
  if [[ "$SCRIPT_DIR/${target_mod}.lean" -nt "$SCRIPT_DIR/${target_mod}.olean" ]]; then
    echo "FAIL [$cid] stale baseline ${target_mod}.olean (older than ${target_mod}.lean)" >&2
    return 1
  fi
  if ! cmp -s "$ldir/${target_mod}.lean" "$SCRIPT_DIR/${target_mod}.lean"; then
    echo "FAIL [$cid] mutated-run ${target_mod}.lean diverged from baseline $SCRIPT_DIR/${target_mod}.lean" >&2
    return 1
  fi
  local diag=""
  if ! diag="$(python3 - "$cid" "$target_mod" "$failed_rc" "$cdir/lean_${failed_mod}.log" "$LEAN_BIN" "$WORK/check_thm_line.lean" "$AENEAS_LP:$SCRIPT_DIR" <<'PY'
import os, re, subprocess, sys
cid, mod, rc, log_path, lean_bin, checker_lean, lean_path = (
    sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4], sys.argv[5], sys.argv[6], sys.argv[7]
)
out = open(log_path, encoding="utf-8", errors="replace").read()
if rc != 1:
    print(f"FAIL [{cid}] expected Lean diagnostic exit rc=1 in {mod}.lean, got rc={rc}\n{out[-1200:]}", file=sys.stderr)
    sys.exit(1)
loc_re = re.compile(r"^(.+\.lean):(\d+):(\d+): error(?:\([^)]*\))?: (.*)$")
unloc_re = re.compile(r"(?:^|:)\s*error(?:\([^)]*\))?:", re.I)
invalid = (
    "timeout", "timed out", "maximum number of steps", "maximum recursion depth",
    "deep recursion", "excessive memory consumption", "out of memory", "stack overflow",
    "unknown identifier", "unknown constant", "unknown module prefix",
    "object file", "failed to read file", "no such file",
)
secondary = (
    "This simp argument is unused:",
    "unused termination hints, function is not recursive",
    "`simp` made no progress",
    "declaration uses `sorry`",
)
proof_prefixes = (
    "unsolved goals", "Tactic `", "'change' tactic failed", "Type mismatch", "Application type mismatch",
    "Not a definitional equality", "omega could not", "scalar_tac",
    "Could not unify the theorem with the target", "Step failed:",
)
all_hits = []
proof_hits = []
for line in out.splitlines():
    m = loc_re.match(line)
    msg = m.group(4) if m else line
    low = msg.lower()
    if any(w in low for w in invalid):
        print(f"FAIL [{cid}] infrastructure/build error in {mod}.lean: {line}", file=sys.stderr)
        sys.exit(1)
    if not m:
        if unloc_re.search(line):
            print(f"FAIL [{cid}] unlocated error in {mod}.lean: {line}", file=sys.stderr)
            sys.exit(1)
        continue
    if not ("/" + m.group(1)).endswith("/" + mod + ".lean"):
        print(f"FAIL [{cid}] error outside designated target {mod}.lean: {line}", file=sys.stderr)
        sys.exit(1)
    pos_key = f"{int(m.group(2))}:{int(m.group(3))}"
    all_hits.append((pos_key, line))
    if any(msg.startswith(s) for s in secondary):
        continue
    if not any(msg.startswith(p) for p in proof_prefixes):
        print(f"FAIL [{cid}] non-proof error in {mod}.lean: {line}", file=sys.stderr)
        sys.exit(1)
    proof_hits.append((pos_key, line))
if not proof_hits:
    print(f"FAIL [{cid}] no positive proof-rejection diagnostic in {mod}.lean:\n{out[-1200:]}", file=sys.stderr)
    sys.exit(1)
unique_pos = sorted({pos for pos, _ in all_hits})
env = dict(os.environ, LEAN_PATH=lean_path)
r = subprocess.run(
    [lean_bin, "--run", checker_lean, mod, *unique_pos],
    env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
)
if r.returncode != 0:
    print(f"FAIL [{cid}] Lean theorem-range metadata check failed for {mod}:\n{r.stdout[-1200:]}", file=sys.stderr)
    sys.exit(1)
thm_by_pos = {}
for row in r.stdout.splitlines():
    if "=thm:" in row:
        pos_key, thm_name = row.split("=thm:", 1)
        thm_by_pos[pos_key] = thm_name
for pos_key, line in all_hits:
    if pos_key not in thm_by_pos:
        print(f"FAIL [{cid}] diagnostic in {mod}.lean:{pos_key} is outside all Lean-kernel theorem/lemma ranges: {line}", file=sys.stderr)
        sys.exit(1)
first_pos, first_line = proof_hits[0]
print(f"[{thm_by_pos[first_pos]}] {first_line}")
PY
  )"; then
    return 1
  fi
  echo "PASS [$cid] live Charon+Aeneas extracted; Lean REJECTED mutated Rust in ${failed_mod}.lean ($desc) — ${diag}"
  return 0
}

MAX_JOBS="${MAX_JOBS:-4}"
N_CTRL="${#CONTROLS[@]}"
if [[ "$N_CTRL" -ne 43 ]]; then
  echo "ERROR: Expected 43 planted Rust fault controls, found ${N_CTRL}!" >&2
  exit 1
fi
echo "=== Running ${N_CTRL}/${N_CTRL} Live Planted Rust Fault Controls (11 Verifier + 12 Compact + 10 backend.rs + 10 Host SIMD/Pipeline, MAX_JOBS=${MAX_JOBS}: Charon -> Aeneas -> Lean 4) ==="
FAIL=0
PIDS=()
NAMES=()
flush_batch() {
  for i in "${!PIDS[@]}"; do
    if ! wait "${PIDS[$i]}"; then
      FAIL=1
    fi
    cat "$WORK/${NAMES[$i]}.result"
  done
  PIDS=()
  NAMES=()
}
for spec in "${CONTROLS[@]}"; do
  cid="${spec%%~*}"
  NAMES+=("$cid")
  run_one_control "$spec" >"$WORK/${cid}.result" 2>&1 &
  PIDS+=($!)
  if [[ "${#PIDS[@]}" -ge "$MAX_JOBS" ]]; then
    flush_batch
  fi
done
if [[ "${#PIDS[@]}" -gt 0 ]]; then
  flush_batch
fi

if [[ "$FAIL" -ne 0 ]]; then
  echo "ERROR: One or more planted Rust fault controls FAILED!" >&2
  exit 1
fi
echo "=== ALL ${N_CTRL}/${N_CTRL} LIVE PLANTED RUST FAULT CONTROLS PASSED (${N_CTRL}/${N_CTRL} REJECTED)!! ==="
