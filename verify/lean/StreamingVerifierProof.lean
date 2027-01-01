/-
  StreamingVerifierProof.lean — End-to-end Lean 4.36.0 formal verification of BLINCS
  single-pass streaming verification (`VerifyingKey::verifier`, `Verifier::update`,
  `Verifier::verify`, and `VerifierState::{new_with, update, verify_with}`).

  Proves that feeding ANY arbitrary partition `chunks : List (Slice Std.U8)` of a message
  through `VerifyingKey::verifier` -> `Verifier::update*` -> `Verifier::verify` (including
  the live-extracted `crates/blincs-verify/src/backend.rs` adapter) succeeds
  (`Ok ()`) IF AND ONLY IF `BlincsSpec.verifySpec vk ctx (chunks.flatMap sliceToList) sig = true`
  for EVERY `Blake3CoreVerifyHost` satisfying `Blake3CoreVerifySound`.

  Strictly `[propext, Classical.choice, Quot.sound]` — zero custom axioms.
-/
import Aeneas
import BlincsFlagshipVerify
import BlincsSpec
import BackendContract
import ShapeAndTweaksProof
import EndToEndFlagshipProof
import ServilVerifyProof

open Aeneas Aeneas.Std Result
open blincs_verify
open BlincsFlagshipProof
open BlincsShapeProof
open BlincsEndToEndProof
open BlincsServilVerifyProof

set_option linter.concreteInstances false

namespace BlincsStreamingProof

-- ========================================================================== --
-- 1. Parametric `StreamHasherSound` & Non-Vacuity Witness                    --
-- ========================================================================== --

/-- Abstract soundness contract for any `StreamHasher` implementation `H` (parameterized by an
    internal state invariant `inv key absorbed h`). -/
structure StreamHasherSound {S : Type} (H : backend.StreamHasher S) where
  inv : List UInt8 → List UInt8 → S → Prop
  new_keyed_spec : ∀ (key : Array Std.U8 32#usize),
    H.new_keyed key ⦃ h => inv (bytesToList key) [] h ⦄
  update_spec : ∀ (key bs : List UInt8) (h : S) (input : Slice Std.U8),
    inv key bs h → bs.length + input.val.length ≤ 1024 * (2 ^ 54 - 1) →
    H.update h input ⦃ h1 => inv key (bs ++ sliceToList input) h1 ⦄
  finalize_spec : ∀ (key bs : List UInt8) (h : S),
    inv key bs h →
    H.finalize h ⦃ out => bytesToList out = BlincsSpec.blake3Keyed key bs ⦄

private theorem servil_stream_new_keyed_spec [host : Blake3CoreVerifyHost]
    (hCore : Blake3CoreVerifySound) (k : Array Std.U8 32#usize) :
    backend.ServilStreamHasher.Insts.Blincs_verifyBackendStreamHasher.new_keyed k ⦃ h =>
      hCore.HasherSpec h (bytesToList k) [] ⦄ := by
  unfold backend.ServilStreamHasher.Insts.Blincs_verifyBackendStreamHasher.new_keyed
  step with hCore.hasher_new_keyed k none as ⟨h, hh⟩
  exact hh

private theorem servil_stream_update_spec [host : Blake3CoreVerifyHost]
    (hCore : Blake3CoreVerifySound) (key bs : List UInt8)
    (h : backend.ServilStreamHasher) (inp : Slice Std.U8)
    (hinv : hCore.HasherSpec h key bs) (hlen : bs.length + inp.val.length ≤ 1024 * (2 ^ 54 - 1)) :
    backend.ServilStreamHasher.Insts.Blincs_verifyBackendStreamHasher.update h inp ⦃ h1 =>
      hCore.HasherSpec h1 key (bs ++ sliceToList inp) ⦄ := by
  unfold backend.ServilStreamHasher.Insts.Blincs_verifyBackendStreamHasher.update
  step with hCore.hasher_update_keyed key bs h inp hinv (by omega) as ⟨h1, back, hh1⟩
  exact hh1

private theorem servil_stream_finalize_spec [host : Blake3CoreVerifyHost]
    (hCore : Blake3CoreVerifySound) (key bs : List UInt8)
    (h : backend.ServilStreamHasher)
    (hinv : hCore.HasherSpec h key bs) :
    backend.ServilStreamHasher.Insts.Blincs_verifyBackendStreamHasher.finalize h ⦃ out =>
      bytesToList out = BlincsSpec.blake3Keyed key bs ⦄ := by
  unfold backend.ServilStreamHasher.Insts.Blincs_verifyBackendStreamHasher.finalize
  step with hCore.hasher_finalize_keyed key bs h hinv as ⟨dh, hdh⟩
  exact hCore.hash_as_bytes_spec dh _ hdh (blake3Keyed_length _ _)

/-- **Streaming Adapter Seam-Closure Theorem:** For EVERY `Blake3CoreVerifyHost` satisfying
    `Blake3CoreVerifySound`, the LIVE-EXTRACTED `crates/blincs-verify/src/backend.rs`
    `ServilStreamHasher` (`new_keyed`, `update`, `finalize`) satisfies `StreamHasherSound`. -/
def rust_servil_stream_hasher_sound [host : Blake3CoreVerifyHost]
    (hCore : Blake3CoreVerifySound) :
    StreamHasherSound backend.ServilStreamHasher.Insts.Blincs_verifyBackendStreamHasher :=
  { inv := fun key bs h => hCore.HasherSpec h key bs
    new_keyed_spec := servil_stream_new_keyed_spec hCore
    update_spec := servil_stream_update_spec hCore
    finalize_spec := servil_stream_finalize_spec hCore }

/-- Constructive proof that `StreamHasherSound` is consistent and inhabited on
    `backend.ServilStreamHasher` (strictly standard axioms). -/
theorem stream_hasher_sound_inhabited :
    ∃ (H : backend.StreamHasher backend.ServilStreamHasher),
      Nonempty (StreamHasherSound H) := by
  rcases blake3_core_verify_sound_inhabited with ⟨host, ⟨hCore⟩⟩
  exact ⟨@backend.ServilStreamHasher.Insts.Blincs_verifyBackendStreamHasher host,
         ⟨@rust_servil_stream_hasher_sound host hCore⟩⟩

/-- State invariant for a `VerifierState H` that has absorbed `ctxFrame(ctx, absorbed)`. -/
def VerifierStateInv {S : Type} {H : backend.StreamHasher S}
    (hH : StreamHasherSound H) (vk : Array Std.U8 24#usize) (ctx sig : Slice Std.U8)
    (absorbed : List UInt8) (st : verified_path.VerifierState S) : Prop :=
  st.vk = vk ∧
  ParsedHeaderValid st.hdr ∧
  sig.val.length = (shapeToSpec st.hdr.shape).sigLen ∧
  BlincsSpec.parseHeaderSpec (sliceToList sig) = some (parsedHeaderToSpec st.hdr) ∧
  let hs := parsedHeaderToSpec st.hdr
  let msg60 := hs.r.take 32 ++ (bytesToList vk).take 24 ++ hs.shape.raw
  let kMsg := BlincsSpec.thash32 hs.p msg60 60 (UInt64.ofNat (BlincsSpec.tKdf 12 0))
  hH.inv kMsg (BlincsSpec.ctxFrame (sliceToList ctx) absorbed) st.hasher

@[step]
theorem rust_verifier_state_new_with_spec {S T : Type}
    (H : backend.StreamHasher S) (hH : StreamHasherSound H)
    (B : backend.VerifyBackend T) (hB : VerifyBackendSound B)
    (vk : Array Std.U8 24#usize) (ctx sig : Slice Std.U8) :
    verified_path.VerifierState.new_with H B vk ctx sig ⦃ res =>
      match res with
      | .Ok st => ctx.val.length ≤ 255 ∧ VerifierStateInv hH vk ctx sig [] st
      | .Err .ContextTooLong => 255 < ctx.val.length
      | .Err .InvalidHeader => ctx.val.length ≤ 255 ∧ BlincsSpec.parseHeaderSpec (sliceToList sig) = none
      | .Err .InvalidSignature => False ⦄ := by
  unfold verified_path.VerifierState.new_with
  have hmax_ctx : shape.MAX_CTX_LEN.val = 255 := by unfold shape.MAX_CTX_LEN; rfl
  have hctx_len : (Slice.len ctx).val = ctx.val.length := rfl
  by_cases hgt : Slice.len ctx > shape.MAX_CTX_LEN
  · simp only [hgt, ↓reduceIte]; apply wp_ok
    have : shape.MAX_CTX_LEN.val < (Slice.len ctx).val := hgt; omega
  · simp only [hgt, ↓reduceIte]
    have hctx : ctx.val.length ≤ 255 := by have : ¬ (shape.MAX_CTX_LEN.val < (Slice.len ctx).val) := hgt; omega
    step with rust_parse_and_validate_header_spec sig as ⟨ohdr, hohdr⟩
    cases ohdr with
    | none =>
      simp only []; apply wp_ok; exact ⟨hctx, hohdr⟩
    | some hdr =>
      simp only []
      rcases hohdr with ⟨hvalid, hsig_len, hparse_some⟩
      step with rust_derive_k_msg_with_spec B hB hdr.p vk hdr.r hdr.shape as ⟨k_msg, hk_msg⟩
      step with hH.new_keyed_spec k_msg as ⟨h0, hh0⟩
      have hcast8 : lift (UScalar.cast .U8 (Slice.len ctx)) ⦃ c8 => u8ToUInt8 c8 = UInt8.ofNat (sliceToList ctx).length ⦄ := by
        apply wp_ok
        apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        change (BitVec.setWidth 8 (Slice.len ctx).bv).toNat = (sliceToList ctx).length % 2 ^ 8
        rw [BitVec.toNat_setWidth, sliceToList_length]
        have hlen_v : (Slice.len ctx).bv.toNat = ctx.val.length := rfl
        rw [hlen_v]
      step with hcast8 as ⟨c8, hc8⟩
      have hsl2 : lift (Array.to_slice (Array.make 2#usize [0#u8, c8])) ⦃ s2 =>
          s2.val.length = 2 ∧ sliceToList s2 = [0, UInt8.ofNat (sliceToList ctx).length] ⦄ := by
        apply wp_ok
        refine ⟨rfl, ?_⟩
        simp [sliceToList, Array.to_slice, Array.make, hc8]; rfl
      step with hsl2 as ⟨s2, hs2_len, hs2_list⟩
      step with hH.update_spec (bytesToList k_msg) [] h0 s2 hh0 (by simp [hs2_len]) as ⟨h1, hh1⟩
      step with hH.update_spec (bytesToList k_msg) ([] ++ sliceToList s2) h1 ctx hh1 (by simp [hs2_list]; omega) as ⟨h2, hh2⟩
      refine ⟨hctx, rfl, hvalid, hsig_len, hparse_some, ?_⟩
      have hframe : ([] ++ sliceToList s2) ++ sliceToList ctx = BlincsSpec.ctxFrame (sliceToList ctx) [] := by
        unfold BlincsSpec.ctxFrame; rw [hs2_list]; simp
      have hk_eq : bytesToList k_msg =
          BlincsSpec.thash32 (parsedHeaderToSpec hdr).p
            ((parsedHeaderToSpec hdr).r.take 32 ++ (bytesToList vk).take 24 ++ (parsedHeaderToSpec hdr).shape.raw)
            60 (UInt64.ofNat (BlincsSpec.tKdf 12 0)) := by
        rw [hk_msg]; rfl
      rw [hframe, hk_eq] at hh2
      exact hh2

@[step]
theorem rust_verifier_state_update_spec {S : Type}
    (H : backend.StreamHasher S) (hH : StreamHasherSound H)
    (vk : Array Std.U8 24#usize) (ctx sig chunk : Slice Std.U8) (absorbed : List UInt8)
    (st : verified_path.VerifierState S)
    (hinv : VerifierStateInv hH vk ctx sig absorbed st)
    (hlen : 2 + ctx.val.length + absorbed.length + chunk.val.length ≤ 1024 * (2 ^ 54 - 1)) :
    verified_path.VerifierState.update H st chunk ⦃ st1 =>
      VerifierStateInv hH vk ctx sig (absorbed ++ sliceToList chunk) st1 ⦄ := by
  rcases hinv with ⟨hvk, hvalid, hsig_len, hparse_some, hh⟩
  unfold verified_path.VerifierState.update
  have hfl : (BlincsSpec.ctxFrame (sliceToList ctx) absorbed).length + chunk.val.length ≤ 1024 * (2 ^ 54 - 1) := by
    unfold BlincsSpec.ctxFrame; simp only [List.length_append, List.length_cons, List.length_nil, sliceToList_length]; omega
  step with hH.update_spec _ _ st.hasher chunk hh hfl as ⟨h1, hh1⟩
  refine ⟨hvk, hvalid, hsig_len, hparse_some, ?_⟩
  have hcat : BlincsSpec.ctxFrame (sliceToList ctx) absorbed ++ sliceToList chunk =
      BlincsSpec.ctxFrame (sliceToList ctx) (absorbed ++ sliceToList chunk) := by
    unfold BlincsSpec.ctxFrame; simp [List.append_assoc]
  rw [hcat] at hh1
  exact hh1

@[step]
theorem rust_verifier_state_verify_with_spec {S T : Type}
    (H : backend.StreamHasher S) (hH : StreamHasherSound H)
    (B : backend.VerifyBackend T) (hB : VerifyBackendSound B)
    (vk : Array Std.U8 24#usize) (ctx sig : Slice Std.U8) (absorbed : List UInt8)
    (st : verified_path.VerifierState S)
    (hctx : ctx.val.length ≤ 255)
    (hinv : VerifierStateInv hH vk ctx sig absorbed st) :
    verified_path.VerifierState.verify_with H B st sig ⦃ res =>
      res = .Ok () ↔ BlincsSpec.verifySpec (bytesToList vk) (sliceToList ctx) absorbed (sliceToList sig) = true ⦄ := by
  rcases hinv with ⟨hvk, hvalid, hsig_len, hparse_some, hh⟩
  unfold verified_path.VerifierState.verify_with
  step with hH.finalize_spec _ _ st.hasher hh as ⟨d_msg, hd_msg⟩
  step with rust_verify_parsed_from_d_msg_with_spec B hB st.vk st.hdr d_msg sig hvalid hsig_len as ⟨ok, hok⟩
  have hv_eq : BlincsSpec.verifySpec (bytesToList vk) (sliceToList ctx) absorbed (sliceToList sig) = ok := by
    unfold BlincsSpec.verifySpec
    simp only [show ¬ ((sliceToList ctx).length > 255) by rw [sliceToList_length]; omega, ↓reduceIte, hparse_some]
    rw [hok, hvk, hd_msg]
  cases ok with
  | true => simp only [↓reduceIte]; apply wp_ok; rw [hv_eq]; exact Iff.intro (fun _ => rfl) (fun _ => rfl)
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; apply wp_ok; rw [hv_eq]; exact Iff.intro (fun h => by cases h) (fun h => by cases h)

/-- Sequentially feed an arbitrary list of chunks into `VerifierState.update`. -/
def feedVerifierState {S : Type} (H : backend.StreamHasher S)
    (st : verified_path.VerifierState S) : List (Slice Std.U8) → Result (verified_path.VerifierState S)
  | [] => ok st
  | c :: cs => do
    let st1 ← verified_path.VerifierState.update H st c
    feedVerifierState H st1 cs

private theorem feedVerifierState_spec {S : Type}
    (H : backend.StreamHasher S) (hH : StreamHasherSound H)
    (vk : Array Std.U8 24#usize) (ctx sig : Slice Std.U8)
    (chunks : List (Slice Std.U8)) (absorbed : List UInt8)
    (st : verified_path.VerifierState S)
    (hinv : VerifierStateInv hH vk ctx sig absorbed st)
    (hlen : 2 + ctx.val.length + absorbed.length + (chunks.flatMap sliceToList).length ≤ 1024 * (2 ^ 54 - 1)) :
    feedVerifierState H st chunks ⦃ st1 =>
      VerifierStateInv hH vk ctx sig (absorbed ++ chunks.flatMap sliceToList) st1 ⦄ := by
  induction chunks generalizing absorbed st with
  | nil =>
    unfold feedVerifierState; apply wp_ok; simpa only [List.flatMap_nil, List.append_nil] using hinv
  | cons c cs ih =>
    unfold feedVerifierState
    have hflat : ((c :: cs).flatMap sliceToList).length = c.val.length + (cs.flatMap sliceToList).length := by
      simp [sliceToList_length]
    step with rust_verifier_state_update_spec H hH vk ctx sig c absorbed st hinv (by omega) as ⟨st1, hst1⟩
    have hrec := ih (absorbed ++ sliceToList c) st1 hst1 (by rw [List.length_append, sliceToList_length]; omega)
    simpa only [List.flatMap_cons, List.append_assoc] using hrec

/-- Parametric end-to-end streaming verification equivalence across ANY arbitrary chunk partition
    `chunks : List (Slice Std.U8)`, for ANY `B : VerifyBackendSound` and `H : StreamHasherSound`. -/
theorem rust_streaming_verifier_state_iff_spec {S T : Type}
    (H : backend.StreamHasher S) (hH : StreamHasherSound H)
    (B : backend.VerifyBackend T) (hB : VerifyBackendSound B)
    (vk : Array Std.U8 24#usize) (ctx sig : Slice Std.U8)
    (chunks : List (Slice Std.U8))
    (hlen : 2 + ctx.val.length + (chunks.flatMap sliceToList).length ≤ 1024 * (2 ^ 54 - 1)) :
    (do
      let init ← verified_path.VerifierState.new_with H B vk ctx sig
      match init with
      | .Err e => ok (core.result.Result.Err e)
      | .Ok st =>
        let st1 ← feedVerifierState H st chunks
        verified_path.VerifierState.verify_with H B st1 sig) ⦃ res =>
      res = core.result.Result.Ok () ↔
        BlincsSpec.verifySpec (bytesToList vk) (sliceToList ctx) (chunks.flatMap sliceToList) (sliceToList sig) = true ⦄ := by
  step with rust_verifier_state_new_with_spec H hH B hB vk ctx sig as ⟨init, hinit⟩
  cases init with
  | Err e =>
    cases e with
    | ContextTooLong =>
      simp only []; apply wp_ok
      refine Iff.intro (fun h => by cases h) (fun hv => ?_)
      unfold BlincsSpec.verifySpec at hv
      simp only [show (sliceToList ctx).length > 255 by rw [sliceToList_length]; omega, ↓reduceIte] at hv
      cases hv
    | InvalidHeader =>
      rcases hinit with ⟨hctx, hnone⟩
      simp only []; apply wp_ok
      refine Iff.intro (fun h => by cases h) (fun hv => ?_)
      unfold BlincsSpec.verifySpec at hv
      simp only [show ¬ ((sliceToList ctx).length > 255) by rw [sliceToList_length]; omega, ↓reduceIte, hnone] at hv
      cases hv
    | InvalidSignature => exact False.elim hinit
  | Ok st =>
    rcases hinit with ⟨hctx, hinv⟩
    simp only []
    step with feedVerifierState_spec H hH vk ctx sig chunks [] st hinv (by simpa using hlen) as ⟨st1, hst1⟩
    simp only [List.nil_append] at hst1
    exact rust_verifier_state_verify_with_spec H hH B hB vk ctx sig (chunks.flatMap sliceToList) st1 hctx hst1

/-- Sequentially feed an arbitrary list of chunks into public `Verifier::update`. -/
def feedVerifier [host : Blake3CoreVerifyHost] (v : Verifier) : List (Slice Std.U8) → Result Verifier
  | [] => ok v
  | c :: cs => do
    let v1 ← Verifier.update v c
    feedVerifier v1 cs

private theorem feedVerifier_spec [host : Blake3CoreVerifyHost]
    (hH : StreamHasherSound backend.ServilStreamHasher.Insts.Blincs_verifyBackendStreamHasher)
    (vk : VerifyingKey) (ctx sig : Slice Std.U8)
    (chunks : List (Slice Std.U8)) (absorbed : List UInt8) (v : Verifier)
    (hsig : v.signature = sig)
    (hinv : VerifierStateInv hH vk ctx sig absorbed v.state)
    (hlen : 2 + ctx.val.length + absorbed.length + (chunks.flatMap sliceToList).length ≤ 1024 * (2 ^ 54 - 1)) :
    feedVerifier v chunks ⦃ v1 =>
      v1.signature = sig ∧
      VerifierStateInv hH vk ctx sig (absorbed ++ chunks.flatMap sliceToList) v1.state ⦄ := by
  induction chunks generalizing absorbed v with
  | nil =>
    unfold feedVerifier; apply wp_ok
    exact ⟨hsig, by simpa only [List.flatMap_nil, List.append_nil] using hinv⟩
  | cons c cs ih =>
    unfold feedVerifier Verifier.update
    have hflat : ((c :: cs).flatMap sliceToList).length = c.val.length + (cs.flatMap sliceToList).length := by
      simp [sliceToList_length]
    step with rust_verifier_state_update_spec
      backend.ServilStreamHasher.Insts.Blincs_verifyBackendStreamHasher
      hH vk ctx sig c absorbed v.state hinv (by omega) as ⟨st1, hst1⟩
    have hrec := ih (absorbed ++ sliceToList c) { v with state := st1 } hsig hst1
      (by rw [List.length_append, sliceToList_length]; omega)
    simpa only [List.flatMap_cons, List.append_assoc] using hrec

/-- End-to-end streaming verification theorem for the ACTUAL public Rust API
    `VerifyingKey::verifier` -> `Verifier::update` (arbitrary chunk splits) -> `Verifier::verify`
    AND live-extracted `crates/blincs-verify/src/backend.rs`
    (`ServilStreamHasher` + `Blake3ServilBackend`), for EVERY sound `Blake3CoreVerifyHost`. -/
theorem rust_verifying_key_streaming_verifier_iff_spec [host : Blake3CoreVerifyHost]
    (hCore : Blake3CoreVerifySound)
    (vk : VerifyingKey) (ctx sig : Slice Std.U8) (chunks : List (Slice Std.U8))
    (hlen : 2 + ctx.val.length + (chunks.flatMap sliceToList).length ≤ 1024 * (2 ^ 54 - 1)) :
    (do
      let init ← VerifyingKey.verifier vk ctx sig
      match init with
      | .Err e => ok (core.result.Result.Err e)
      | .Ok v =>
        let v1 ← feedVerifier v chunks
        Verifier.verify v1) ⦃ res =>
      res = core.result.Result.Ok () ↔
        BlincsSpec.verifySpec (bytesToList vk) (sliceToList ctx) (chunks.flatMap sliceToList) (sliceToList sig) = true ⦄ := by
  let hH := rust_servil_stream_hasher_sound hCore
  let hB := rust_servil_verify_backend_sound hCore
  have hvk_init : VerifyingKey.verifier vk ctx sig ⦃ res =>
      match res with
      | .Ok v => ctx.val.length ≤ 255 ∧ v.signature = sig ∧ VerifierStateInv hH vk ctx sig [] v.state
      | .Err .ContextTooLong => 255 < ctx.val.length
      | .Err .InvalidHeader => ctx.val.length ≤ 255 ∧ BlincsSpec.parseHeaderSpec (sliceToList sig) = none
      | .Err .InvalidSignature => False ⦄ := by
    unfold VerifyingKey.verifier
    step with rust_verifier_state_new_with_spec
      backend.ServilStreamHasher.Insts.Blincs_verifyBackendStreamHasher
      hH
      backend.Blake3ServilBackend.Insts.Blincs_verifyBackendVerifyBackend
      hB
      vk ctx sig as ⟨init, hinit⟩
    cases init with
    | Err e =>
      cases e with
      | ContextTooLong => simp only []; apply wp_ok; exact hinit
      | InvalidHeader => simp only []; apply wp_ok; exact hinit
      | InvalidSignature => exact False.elim hinit
    | Ok st =>
      rcases hinit with ⟨hctx, hinv⟩
      simp only []; apply wp_ok; exact ⟨hctx, rfl, hinv⟩
  step with hvk_init as ⟨init, hinit⟩
  cases init with
  | Err e =>
    cases e with
    | ContextTooLong =>
      simp only []; apply wp_ok
      refine Iff.intro (fun h => by cases h) (fun hv => ?_)
      unfold BlincsSpec.verifySpec at hv
      simp only [show (sliceToList ctx).length > 255 by rw [sliceToList_length]; omega, ↓reduceIte] at hv
      cases hv
    | InvalidHeader =>
      rcases hinit with ⟨hctx, hnone⟩
      simp only []; apply wp_ok
      refine Iff.intro (fun h => by cases h) (fun hv => ?_)
      unfold BlincsSpec.verifySpec at hv
      simp only [show ¬ ((sliceToList ctx).length > 255) by rw [sliceToList_length]; omega, ↓reduceIte, hnone] at hv
      cases hv
    | InvalidSignature => exact False.elim hinit
  | Ok v =>
    rcases hinit with ⟨hctx, hsig, hinv⟩
    simp only []
    step with feedVerifier_spec hH vk ctx sig chunks [] v hsig hinv (by simpa using hlen) as ⟨v1, hv1_sig, hv1_inv⟩
    simp only [List.nil_append] at hv1_inv
    unfold Verifier.verify
    rw [hv1_sig]
    exact rust_verifier_state_verify_with_spec
      backend.ServilStreamHasher.Insts.Blincs_verifyBackendStreamHasher
      hH
      backend.Blake3ServilBackend.Insts.Blincs_verifyBackendVerifyBackend
      hB
      vk ctx sig (chunks.flatMap sliceToList) v1.state hctx hv1_inv

end BlincsStreamingProof
