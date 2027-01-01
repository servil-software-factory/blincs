#!/usr/bin/env bash
# Unified live Charon + Aeneas extraction driver for BLINCS:
#   ./extract.sh verify   -> BlincsVerify/{Types,Funs}.lean (`crates/blincs-verify` + `backend.rs`)
#   ./extract.sh signer   -> BlincsSigner/{Types,Funs}.lean (`blincs` `#![no_std]` signer + `backend.rs`)
#   ./extract.sh host     -> BlincsHost/{Types,Funs}.lean (`blincs` `--features std` host wide-SIMD signer)
#
# Extracts directly from the production build (zero `pure-rust` fallback).
# Charon treats `blake3_servil_core` (`0.21.0`, except its transparent `Mode` enum) and
# `core::hint::black_box` as opaque (plus `blincs_verify` in `host` mode, forwarded directly
# to the live-extracted `BlincsVerify.Funs` definitions). Enforces 0 axioms/opaques/sorry
# and 0 external global typeclass instances in extracted & external files.
set -euo pipefail

MODE="${1:-}"
if [[ "$MODE" != "verify" && "$MODE" != "signer" && "$MODE" != "host" ]]; then
  echo "Usage: $0 <verify|signer|host>" >&2
  exit 2
fi

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_DIR="${REPO_DIR:-$(cd "$SCRIPT_DIR/../.." && pwd)}"
OUT_DIR="${OUT_DIR:-$SCRIPT_DIR}"

CHARON="${CHARON:-$(command -v charon || true)}"
AENEAS="${AENEAS:-$(command -v aeneas || true)}"
if [[ -z "$CHARON" || -z "$AENEAS" ]]; then
  echo "ERROR: CHARON and AENEAS must be on PATH or set via env." >&2
  exit 2
fi

SCRATCH_BASE="${TMPDIR:-$HOME/tmp}"
mkdir -p "$SCRATCH_BASE"
WORK="$(mktemp -d "${SCRATCH_BASE}/blincs_${MODE}_extract_XXXXXX")"
trap 'rm -rf "$WORK"' EXIT

if [[ "$MODE" == "verify" ]]; then
  SUBDIR="BlincsVerify"
  NS="blincs_verify"
  HOST="Blake3CoreVerifyHost"
  PKG="blincs-verify"
  CARGO_FEATURES=(--no-default-features)
  CHARON_EXTRA=()
  START_FROM=(
    "blincs_verify::backend::initialize"
    "blincs_verify::VerifyingKey::verify"
    "blincs_verify::VerifyingKey::verifier"
    "blincs_verify::Verifier::update"
    "blincs_verify::Verifier::verify"
    "blincs_verify::verify_batch"
    "blincs_verify::verified_path::verify_with_backend"
    "blincs_verify::verified_path::verify_parsed_from_d_msg_with"
    "blincs_verify::verified_path::verify_batch_with"
    "blincs_verify::verified_path::VerifierState::new_with"
    "blincs_verify::verified_path::VerifierState::update"
    "blincs_verify::verified_path::VerifierState::verify_with"
    "blincs_verify::coding::wots_mt_unrank"
    "blincs_verify::shape::Shape::from_bytes"
    "blincs_verify::shape::t_wots_prf"
    "blincs_verify::shape::t_fors_prf"
    "blincs_verify::shape::t_fors_node"
    "blincs_verify::shape::t_kdf"
  )
elif [[ "$MODE" == "signer" ]]; then
  SUBDIR="BlincsSigner"
  NS="blincs"
  HOST="Blake3CoreSignHost"
  PKG="blincs"
  CARGO_FEATURES=(--no-default-features)
  CHARON_EXTRA=(--include "blincs_verify")
  START_FROM=(
    "blincs::compact::CompactSigningKey::from_core_secret"
    "blincs::compact::CompactSigningKey::from_core_secret_with"
    "blincs::compact::CompactSigningKey::from_embedded_entropy"
    "blincs::compact::CompactSigningKey::from_embedded_entropy_with"
    "blincs::compact::CompactSigningKey::from_core_secret_and_cache"
    "blincs::compact::CompactSigningKey::from_core_secret_and_cache_with"
    "blincs::compact::CompactSigningKey::verifying_key"
    "blincs::compact::CompactSigningKey::cache_bytes"
    "blincs::compact::CompactSigningKey::sign_into"
    "blincs::compact::CompactSigningKey::sign_into_with"
    "blincs::compact::CompactSigningKey::start_stream_sign_with"
    "blincs::compact::CompactSigningKey::stream_sign_pass2_with"
    "blincs::compact::CompactSigningKey::finish_stream_sign_into_with"
    "blincs::compact::CompactSigningKey::assemble_once_with"
    "blincs::params::pack_core_secret"
    "blincs::params::cache_p_cut"
    "blincs::params::cache_len"
    "blincs::params::SecretKey::from_parts_with"
    "blincs::params::SecretKey::derive_with"
    "blincs::params::SecretKey::derive_salt_slice_with"
    "blincs::params::ct_eq_bytes"
    "blincs::finalize_and_verify_sig_with"
    "blincs::content::prepare_sign_slice_with"
    "blincs::content::StreamSignPass1::new_with"
    "blincs::content::StreamSignPass1::update"
    "blincs::content::StreamSignPass1::into_pass2"
    "blincs::content::StreamSignPass2::update"
    "blincs::content::StreamSignPass2::finalize"
    "blincs::few_time::fors_sign_compact_with"
    "blincs::one_time::wots_pk_single_with"
    "blincs::one_time::wots_sign_capture_with"
    "blincs_verify::VerifyingKey::verifier"
    "blincs_verify::Verifier::update"
    "blincs_verify::Verifier::verify"
  )
else
  SUBDIR="BlincsHost"
  NS="blincs"
  HOST="Blake3CoreHost"
  PKG="blincs"
  CARGO_FEATURES=(--features std)
  CHARON_EXTRA=(
    --opaque "blincs_verify"
    --include "blincs_verify::shape::FORS_T"
    --include "blincs_verify::shape::WOTS_STEPS"
    --include "blincs_verify::shape::T_H_SALT_IN"
    --include "blincs_verify::shape::T_H_SALT_OUT"
    --include "blincs_verify::shape::T_MASTER"
    --include "blincs_verify::shape::T_PK_SEED"
    --include "blincs_verify::shape::T_SK_PRF"
    --include "blincs_verify::shape::T_SK_TREE"
    --include "blincs_verify::verified_path::ParsedHeader"
  )
  START_FROM=(
    "blincs::params::SigningWorkspace::new"
    "blincs::content::prepare_sign_slice_with"
    "blincs::few_time::fors_sign_host"
    "blincs::one_time::sign_hypertree_host"
    "blincs::one_time::compute_frontier_slice"
    "blincs::one_time::reduce_top_cache_upper"
    "blincs::one_time::TopCache::from_frontier_bytes"
    "blincs::one_time::TopCache::export_frontier"
    "blincs::one_time::TopCache::root"
    "blincs::host::Signature::from_bytes"
    "blincs::host::SigningKey::from_core_secret_and_cache"
    "blincs::host::SigningKey::cache_bytes"
    "blincs::host::SigningKey::root"
    "blincs::host::SigningKey::assemble_once"
    "blincs::host::SigningKey::assemble_and_verify"
  )
fi

START_ARGS=()
for fn in "${START_FROM[@]}"; do
  START_ARGS+=(--start-from "$fn")
done

echo "=== [1/2] Charon extraction of $PKG ($MODE, ${CARGO_FEATURES[*]}, opaque blake3_servil_core) ==="
(
  cd "$REPO_DIR"
  CARGO_HOME="${HOME}/.cargo" "$CHARON" cargo --preset=aeneas \
    ${CHARON_EXTRA[@]+"${CHARON_EXTRA[@]}"} \
    --opaque "blake3_servil_core" \
    --include "blake3_servil_core::Mode" \
    --opaque "core::hint::black_box" \
    "${START_ARGS[@]}" \
    --dest-file "$WORK/blincs_${MODE}.llbc" \
    -- -p "$PKG" "${CARGO_FEATURES[@]}" --locked --offline
)

echo "=== [2/2] Aeneas Lean translation -> $OUT_DIR/$SUBDIR/{Types,Funs}.lean ==="
mkdir -p "$WORK/out" "$OUT_DIR/$SUBDIR"
"$AENEAS" -backend lean -use-lean-modules false -split-files -dest "$WORK/out" "$WORK/blincs_${MODE}.llbc"

python3 - "$MODE" "$NS" "$HOST" \
  "$WORK/out/Types.lean" "$OUT_DIR/$SUBDIR/Types.lean" \
  "$WORK/out/Funs.lean" "$OUT_DIR/$SUBDIR/Funs.lean" \
  "$SCRIPT_DIR/$SUBDIR/TypesExternal.lean" "$SCRIPT_DIR/$SUBDIR/FunsExternal.lean" \
  "$WORK/out/TypesExternal_Template.lean" "$WORK/out/FunsExternal_Template.lean" <<'PY'
import re, sys

mode, ns, host, src_types, dst_types, src_funs, dst_funs, ext_types, ext_funs, tpl_types, tpl_funs = sys.argv[1:12]

# Mechanical Aeneas external-template allowlist: guarantees NO local `blincs::*`
# (or `blincs_verify::*` in verify/signer modes) function/type can ever silently become opaque.
allowed_prefixes = ("blake3_servil_core.", "core.", "alloc.", "std.")
if mode == "host":
    allowed_prefixes = allowed_prefixes + ("blincs_verify.",)
for tpl_path in (tpl_types, tpl_funs):
    tpl_txt = open(tpl_path, encoding="utf-8").read()
    for m in re.finditer(r"(?m)^axiom\s+(\S+)", tpl_txt):
        sym = m.group(1)
        if not sym.startswith(allowed_prefixes):
            print(f"ERROR: unexpected opaque symbol {sym!r} in {tpl_path} (allowed prefixes: {allowed_prefixes})", file=sys.stderr)
            sys.exit(1)
ttxt = open(src_types, encoding="utf-8").read()
if mode == "signer":
    # Strip duplicate `@[discriminant isize]` on enums shared with `BlincsVerify/Types.lean`
    # to avoid Lean global `instDiscriminant*Isize` instance clashes.
    for rtype in ("blake3_servil_core::Mode", "blincs_verify::VerifyError", "blincs_verify::shape::InvalidShape"):
        disc_needle = f'@[discriminant isize, rust_type "{rtype}"]\n'
        if ttxt.count(disc_needle) != 1:
            print(f"ERROR: expected 1 {disc_needle!r} in {src_types}, found {ttxt.count(disc_needle)}", file=sys.stderr)
            sys.exit(1)
        ttxt = ttxt.replace(disc_needle, f'@[rust_type "{rtype}"]\n', 1)
elif mode == "host":
    disc_needle = '@[discriminant isize, rust_type "blake3_servil_core::Mode"]\n'
    if ttxt.count(disc_needle) != 1:
        print(f"ERROR: expected 1 {disc_needle!r} in {src_types}, found {ttxt.count(disc_needle)}", file=sys.stderr)
        sys.exit(1)
    ttxt = ttxt.replace(disc_needle, '@[rust_type "blake3_servil_core::Mode"]\n', 1)
    ics_needle = "@[discriminant isize]\ninductive params.InvalidCoreSecret"
    if ttxt.count(ics_needle) != 1:
        print(f"ERROR: expected 1 {ics_needle!r} in {src_types}, found {ttxt.count(ics_needle)}", file=sys.stderr)
        sys.exit(1)
    ttxt = ttxt.replace(ics_needle, "inductive params.InvalidCoreSecret", 1)
    ns_needle = "namespace blincs\n"
    if ttxt.count(ns_needle) != 1:
        print(f"ERROR: expected 1 {ns_needle!r} in {src_types}, found {ttxt.count(ns_needle)}", file=sys.stderr)
        sys.exit(1)
    ttxt = ttxt.replace(ns_needle, "namespace BlincsHost\nnamespace blincs\n", 1) + "\nend BlincsHost\n"
open(dst_types, "w", encoding="utf-8").write(ttxt)

txt = open(src_funs, encoding="utf-8").read()
needle = f"namespace {ns}\n"
if txt.count(needle) != 1:
    print(f"ERROR: expected 1 {needle!r} in {src_funs}, found {txt.count(needle)}", file=sys.stderr)
    sys.exit(1)
if mode == "host":
    out = txt.replace(
        needle,
        f"set_option linter.concreteInstances false\nnamespace BlincsHost\n{needle}\nvariable [{host}]\n",
        1,
    ) + "\nend BlincsHost\n"
else:
    out = txt.replace(
        needle,
        f"set_option linter.concreteInstances false\n{needle}\nvariable [{host}]\n",
        1,
    )
open(dst_funs, "w", encoding="utf-8").write(out)

for p in (dst_types, dst_funs, ext_types, ext_funs):
    t = open(p, encoding="utf-8").read()
    axioms = re.findall(r"(?m)^\s*(?:(?:private|protected|noncomputable|unsafe)\s+)*(?:axiom|opaque|partial\s+def)\s+.*$", t)
    sorries = re.findall(r"(?m)(?:^|\s)(?:sorry|admit)\b.*$|@\[(?:implemented_by|extern)\b|\bnative_decide\b", t)
    ext_insts = re.findall(r"(?m)^\s*(?:(?:private|local|scoped|noncomputable)\s+)*instance\b.*$|@\[instance\b|attribute\s+\[instance\]", t) if p in (ext_types, ext_funs) else []
    defs = re.findall(r"(?m)^def\s+", t)
    print(f"Checked {p}: {len(defs)} defs, {len(axioms)} axioms/opaques, {len(sorries)} sorry/admit/unsafe-attr, {len(ext_insts)} ext-instances")
    for a in axioms + sorries + ext_insts:
        print("  FORBIDDEN:", a)
    if axioms or sorries or ext_insts:
        sys.exit(1)
    if p in (dst_types, dst_funs):
        bad_defs = re.findall(r"(?m)^def\s+\n?\s*blake3_servil_core\.", t)
        if bad_defs:
            print(f"ERROR: unexpected blake3_servil_core def in {p}: {bad_defs}", file=sys.stderr)
            sys.exit(1)

funs_txt = open(dst_funs, encoding="utf-8").read()
if mode == "verify":
    must_syms = (
        "backend.Blake3ServilBackend.Insts.Blincs_verifyBackendVerifyBackend.hash_d_msg_framed",
        "backend.Blake3ServilBackend.Insts.Blincs_verifyBackendVerifyBackend.vk_commit_24",
        "backend.ServilStreamHasher.Insts.Blincs_verifyBackendStreamHasher.new_keyed",
    )
elif mode == "signer":
    must_syms = (
        "blincs_verify.backend.Blake3ServilBackend.Insts.BlincsBackendSignBackend.hash_d_salt_framed",
        "blincs_verify.backend.Blake3ServilBackend.Insts.BlincsBackendSignBackend.wots_prf_64",
        "blincs_verify.backend.Blake3ServilBackend.Insts.BlincsBackendSignBackend.wots_chains_64_step4",
        "blincs_verify.backend.ServilStreamHasher.Insts.Blincs_verifyBackendStreamHasher.new_keyed",
        "blincs_verify.backend.ServilStreamHasher.Insts.Blincs_verifyBackendStreamHasher.update",
        "blincs_verify.backend.ServilStreamHasher.Insts.Blincs_verifyBackendStreamHasher.finalize",
    )
else:
    must_syms = (
        "params.SigningWorkspace.new",
        "content.prepare_sign_slice_with",
        "few_time.fors_sign_host",
        "one_time.wots_advance_and_capture",
        "one_time.gen_wots_leaves_tile",
        "one_time.reduce_levels_in_place",
        "one_time.eval_subtree_host",
        "one_time.reduce_top_cache_upper",
        "one_time.TopCache.from_frontier_bytes",
        "one_time.TopCache.export_frontier",
        "one_time.TopCache.root",
        "one_time.TopCache.write_upper_auth_path",
        "one_time.compute_frontier_slice",
        "one_time.sign_hypertree_host",
        "finalize_and_verify_sig_with",
        "host.Signature.from_bytes",
        "host.SigningKey.from_core_secret_and_cache",
        "host.SigningKey.cache_bytes",
        "host.SigningKey.root",
        "host.SigningKey.assemble_once",
        "host.SigningKey.assemble_and_verify",
    )
for must in must_syms:
    if not re.search(rf"(?m)^def\s+{re.escape(must)}\b", funs_txt):
        print(f"ERROR: expected live-extracted def {must} missing in {dst_funs}!", file=sys.stderr)
        sys.exit(1)
print(f"PASS ({mode}): 0 axioms/opaques/sorry, all {len(must_syms)} target defs live-extracted transparently!")
PY
