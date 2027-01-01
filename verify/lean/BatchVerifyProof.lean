/-
  BatchVerifyProof.lean — End-to-end Lean 4.36.0 formal verification of panic-free,
  zero-allocation BLINCS flat batch signature verification:
    - `verified_path.verify_one_span`
    - `verified_path.verify_batch_with` (upfront fail-closed zeroing of `out_valid`,
      context/length guard, per-signature `BlincsSpec.verifySpec` equivalence, and exact
      valid-signature count)
    - `blincs_verify.verify_batch` (live-extracted `Blake3ServilBackend` instantiation
      under `Blake3CoreVerifySound`)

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

set_option linter.concreteInstances false

namespace BlincsBatchProof

/-- Slice `(blob.drop off).take len` extracted from a flat signature buffer. -/
def flatSigBytes (blob : List UInt8) (off len : Nat) : List UInt8 :=
  (blob.drop off).take len

/-- Exact mathematical count of `true` entries in a boolean list. -/
def countTrue : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + countTrue bs

private theorem countTrue_nil : countTrue [] = 0 := rfl

private theorem countTrue_append_singleton (xs : List Bool) (b : Bool) :
    countTrue (xs ++ [b]) = countTrue xs + (if b then 1 else 0) := by
  induction xs with
  | nil => simp [countTrue]
  | cons x xs ih => simp [countTrue, ih]; omega

private theorem countTrue_le_length (xs : List Bool) : countTrue xs ≤ xs.length := by
  induction xs with
  | nil => simp [countTrue]
  | cons x xs ih =>
    cases x <;> simp [countTrue] <;> omega

private theorem countTrue_eq_zero_of_all_false (xs : List Bool)
    (h : ∀ i (hi : i < xs.length), xs[i]'hi = false) : countTrue xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx : x = false := h 0 (by simp)
    subst hx
    simp only [countTrue, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    exact ih (fun i hi => h (i + 1) (by simp; omega))

private theorem take_set_succ_eq {α : Type _} (xs : List α) (i : Nat) (v : α)
    (hi : i < xs.length) :
    (xs.set i v).take (i + 1) = xs.take i ++ [v] := by
  apply List.ext_getElem
  · simp; omega
  · intro k hk1 hk2
    have hk_le : k ≤ i := by simp at hk1; omega
    rw [List.getElem_take]
    by_cases hki : k = i
    · subst hki
      have hlen_ti : (xs.take k).length = k := by simp; omega
      rw [List.getElem_set_self, List.getElem_append_right (by omega)]
      simp [hlen_ti]
    · have hk_lt : k < (xs.take i).length := by simp; omega
      rw [List.getElem_set_ne (by omega), List.getElem_append_left hk_lt, List.getElem_take]

/-- Pure per-span validity predicate matching `verify_one_span`. -/
def spanValidSpec (vk : List UInt8) (span : verified_path.SigSpan)
    (blob ctx msg : List UInt8) : Bool :=
  decide (span.offset.val ≤ blob.length ∧ span.len.val ≤ blob.length - span.offset.val) &&
    BlincsSpec.verifySpec vk ctx msg (flatSigBytes blob span.offset.val span.len.val)

theorem spanValidSpec_eq_true_iff (vk : List UInt8) (span : verified_path.SigSpan)
    (blob ctx msg : List UInt8) :
    spanValidSpec vk span blob ctx msg = true ↔
      span.offset.val ≤ blob.length ∧
      span.len.val ≤ blob.length - span.offset.val ∧
      BlincsSpec.verifySpec vk ctx msg (flatSigBytes blob span.offset.val span.len.val) = true := by
  unfold spanValidSpec
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  tauto

@[step]
theorem rust_verify_one_span_iff_spec {T : Type _} (B : backend.VerifyBackend T)
    (hB : VerifyBackendSound B) (vk : Array Std.U8 24#usize)
    (span : verified_path.SigSpan) (sig_blob ctx message : Slice Std.U8)
    (htot : 2 + ctx.val.length + message.val.length ≤ Usize.max) :
    verified_path.verify_one_span B vk span sig_blob ctx message ⦃ ok =>
      ok = spanValidSpec (bytesToList vk) span (sliceToList sig_blob) (sliceToList ctx) (sliceToList message) ∧
      (ok = true ↔
        span.offset.val ≤ sig_blob.val.length ∧
        span.len.val ≤ sig_blob.val.length - span.offset.val ∧
        BlincsSpec.verifySpec (bytesToList vk) (sliceToList ctx) (sliceToList message)
          (flatSigBytes (sliceToList sig_blob) span.offset.val span.len.val) = true) ⦄ := by
  have hiff_spec := spanValidSpec_eq_true_iff (bytesToList vk) span
    (sliceToList sig_blob) (sliceToList ctx) (sliceToList message)
  rw [sliceToList_length] at hiff_spec
  unfold verified_path.verify_one_span
  have hblen : (Slice.len sig_blob).val = sig_blob.val.length := rfl
  by_cases h1 : span.offset > Slice.len sig_blob
  · simp only [h1, ↓reduceIte]; apply wp_ok
    have hgt : sig_blob.val.length < span.offset.val := h1
    have hfalse : spanValidSpec (bytesToList vk) span (sliceToList sig_blob) (sliceToList ctx) (sliceToList message) = false := by
      rw [Bool.eq_false_iff]; intro ht; have := hiff_spec.mp ht; omega
    exact ⟨hfalse.symm, Iff.intro (fun h => by cases h) (fun h => by omega)⟩
  · simp only [h1, ↓reduceIte]
    have hoff : span.offset.val ≤ sig_blob.val.length := by
      have : ¬ (sig_blob.val.length < span.offset.val) := h1; omega
    step as ⟨rem, hrem⟩
    by_cases h2 : span.len > rem
    · simp only [h2, ↓reduceIte]; apply wp_ok
      have hgt : rem.val < span.len.val := h2
      have hfalse : spanValidSpec (bytesToList vk) span (sliceToList sig_blob) (sliceToList ctx) (sliceToList message) = false := by
        rw [Bool.eq_false_iff]; intro ht; have := hiff_spec.mp ht; omega
      exact ⟨hfalse.symm, Iff.intro (fun h => by cases h) (fun h => by omega)⟩
    · simp only [h2, ↓reduceIte]
      have hlen_le : span.len.val ≤ sig_blob.val.length - span.offset.val := by
        have : ¬ (rem.val < span.len.val) := h2; omega
      have hmax_b : sig_blob.val.length ≤ Usize.max := sig_blob.property
      step as ⟨end_off, hend⟩
      step as ⟨sig, hsig⟩
      have hsig_eq : sliceToList sig = flatSigBytes (sliceToList sig_blob) span.offset.val span.len.val := by
        unfold flatSigBytes
        have hslen : sig.val.length = span.len.val := by rw [hsig]; simp [List.slice]; omega
        apply List.ext_getElem
        · simp [sliceToList, hslen]; omega
        · intro k hk1 hk2
          simp only [sliceToList, List.getElem_map, List.getElem_take, List.getElem_drop]
          have hk_lt : k < span.len.val := by rw [sliceToList_length] at hk1; omega
          have hopt := congrArg (fun l => l[k]?) hsig
          rw [List.getElem?_eq_getElem (by omega : k < sig.val.length)] at hopt
          simp only [List.slice] at hopt
          rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop,
              List.getElem?_eq_getElem (by omega)] at hopt
          rw [Option.some.inj hopt]
      step with rust_verify_with_backend_iff_spec B hB vk ctx message sig htot as ⟨r, hr⟩
      rw [hsig_eq] at hr
      cases r with
      | Ok u =>
        cases u
        simp only []
        apply wp_ok
        have hv : BlincsSpec.verifySpec (bytesToList vk) (sliceToList ctx) (sliceToList message)
            (flatSigBytes (sliceToList sig_blob) span.offset.val span.len.val) = true := hr.mp rfl
        have htrue : spanValidSpec (bytesToList vk) span (sliceToList sig_blob) (sliceToList ctx) (sliceToList message) = true :=
          hiff_spec.mpr ⟨hoff, hlen_le, hv⟩
        exact ⟨htrue.symm, Iff.intro (fun _ => ⟨hoff, hlen_le, hv⟩) (fun _ => rfl)⟩
      | Err e =>
        simp only []
        apply wp_ok
        have hnv : ¬ BlincsSpec.verifySpec (bytesToList vk) (sliceToList ctx) (sliceToList message)
            (flatSigBytes (sliceToList sig_blob) span.offset.val span.len.val) = true := by
          intro hv; have hok := hr.mpr hv; cases hok
        have hfalse : spanValidSpec (bytesToList vk) span (sliceToList sig_blob) (sliceToList ctx) (sliceToList message) = false := by
          rw [Bool.eq_false_iff]; intro ht; exact hnv (hiff_spec.mp ht).2.2
        exact ⟨hfalse.symm, Iff.intro (fun h => by cases h) (fun ⟨_, _, hv⟩ => absurd hv hnv)⟩

@[step]
theorem rust_verify_batch_zero_spec (out_valid : Slice Bool) :
    verified_path.verify_batch_with_loop0 out_valid 0#usize ⦃ s =>
      s.val.length = out_valid.val.length ∧ ∀ i (hi : i < s.val.length), s.val[i]'hi = false ⦄ := by
  unfold verified_path.verify_batch_with_loop0
  apply loop.spec_decr_nat
    (inv := fun st =>
      ∃ (_hl : st.1.val.length = out_valid.val.length) (_hi : st.2.val ≤ out_valid.val.length),
        ∀ k (hk : k < st.2.val), st.1.val[k]'(by omega) = false)
    (measure := fun st => out_valid.val.length - st.2.val)
  · intro ⟨s, z⟩ ⟨hlen, hz, hzero⟩
    dsimp only at hlen hz hzero
    unfold verified_path.verify_batch_with_loop0.body
    by_cases hlt : z < Slice.len s
    · simp only [hlt, ↓reduceIte]
      have hzv : z.val < s.val.length := hlt
      have hmax : s.val.length ≤ Usize.max := s.property
      step as ⟨s1, hs1⟩
      step as ⟨z1, hz1⟩
      have hs1_len : s1.val.length = out_valid.val.length := by rw [hs1]; simp [hlen]
      refine ⟨⟨hs1_len, by omega, ?_⟩, by omega⟩
      intro k hk
      subst hs1
      by_cases hkeq : k = z.val
      · subst hkeq; simp
      · simp only [Slice.set_val_eq]; rw [List.getElem_set_ne (by omega)]; exact hzero k (by omega)
    · simp only [hlt, ↓reduceIte]; apply wp_ok
      have hz_eq : z.val = out_valid.val.length := by have : ¬ (z.val < s.val.length) := hlt; omega
      exact ⟨hlen, fun k hk => hzero k (by omega)⟩
  · exact ⟨rfl, Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero k)⟩

/-- End-to-end parametric flat batch verification theorem:
    For ANY `VerifyBackend` `B` satisfying `VerifyBackendSound B`, `verified_path.verify_batch_with`
    never panics, preserves `out_valid.len()`, returns `count = countTrue out`, and:
    - When `ctx.len() <= 255` and `keys.len() == spans.len() == out_valid.len()`, sets every
      `out[i]` to `true` iff `spans[i]` is in-bounds of `sig_blob` and `BlincsSpec.verifySpec`
      accepts `(keys[i], ctx, message, sig_blob[span])`;
    - Otherwise fails closed with `count = 0` and every `out[i] = false`. -/
theorem rust_verify_batch_with_spec {T : Type _} (B : backend.VerifyBackend T)
    (hB : VerifyBackendSound B)
    (keys : Slice VerifyingKey) (spans : Slice verified_path.SigSpan)
    (sig_blob ctx message : Slice Std.U8) (out_valid : Slice Bool)
    (htot : ctx.val.length ≤ 255 → 2 + ctx.val.length + message.val.length ≤ Usize.max) :
    verified_path.verify_batch_with B keys spans sig_blob ctx message out_valid ⦃ res =>
      ∃ (_hl : res.2.val.length = out_valid.val.length),
      res.1.val = countTrue res.2.val ∧
      (if hwf : ctx.val.length ≤ 255 ∧ keys.val.length = spans.val.length ∧ keys.val.length = out_valid.val.length then
        ∀ i (hi : i < res.2.val.length),
          (res.2.val[i]'hi = true ↔
            (spans.val[i]'(by omega)).offset.val ≤ sig_blob.val.length ∧
            (spans.val[i]'(by omega)).len.val ≤ sig_blob.val.length - (spans.val[i]'(by omega)).offset.val ∧
            BlincsSpec.verifySpec (bytesToList (keys.val[i]'(by omega))) (sliceToList ctx) (sliceToList message)
              (flatSigBytes (sliceToList sig_blob) (spans.val[i]'(by omega)).offset.val (spans.val[i]'(by omega)).len.val) = true)
       else
        res.1.val = 0 ∧ ∀ i (hi : i < res.2.val.length), res.2.val[i]'hi = false) ⦄ := by
  unfold verified_path.verify_batch_with
  step with rust_verify_batch_zero_spec out_valid as ⟨out0, hout0_len, hout0_false⟩
  have hout0_cnt : countTrue out0.val = 0 := countTrue_eq_zero_of_all_false out0.val hout0_false
  have hmax_ctx : shape.MAX_CTX_LEN.val = 255 := by unfold shape.MAX_CTX_LEN; rfl
  by_cases hctx_gt : Slice.len ctx > shape.MAX_CTX_LEN
  · simp only [hctx_gt, ↓reduceIte]; apply wp_ok
    have hgt : 255 < ctx.val.length := by
      have : shape.MAX_CTX_LEN.val < (Slice.len ctx).val := hctx_gt
      have hlv : (Slice.len ctx).val = ctx.val.length := rfl
      omega
    have hnwf : ¬ (ctx.val.length ≤ 255 ∧ keys.val.length = spans.val.length ∧ keys.val.length = out_valid.val.length) := by omega
    refine ⟨hout0_len, hout0_cnt.symm, ?_⟩
    split
    · next h => exact absurd h hnwf
    · exact ⟨rfl, hout0_false⟩
  · simp only [hctx_gt, ↓reduceIte]
    have hctx : ctx.val.length ≤ 255 := by
      have : ¬ (shape.MAX_CTX_LEN.val < (Slice.len ctx).val) := hctx_gt
      have hlv : (Slice.len ctx).val = ctx.val.length := rfl
      omega
    by_cases hne1 : (Slice.len keys != Slice.len spans) = true
    · simp only [hne1, ↓reduceIte]; apply wp_ok; dsimp only
      have hneq : keys.val.length ≠ spans.val.length := by
        intro heq
        have : Slice.len keys = Slice.len spans := UScalar.eq_of_val_eq heq
        simp [this] at hne1
      have hnwf : ¬ (ctx.val.length ≤ 255 ∧ keys.val.length = spans.val.length ∧ keys.val.length = out_valid.val.length) :=
        fun ⟨_, h1, _⟩ => hneq h1
      refine ⟨hout0_len, hout0_cnt.symm, ?_⟩
      split
      · next h => exact absurd h hnwf
      · exact ⟨rfl, hout0_false⟩
    · simp only [hne1, Bool.false_eq_true, ↓reduceIte]
      have hlen1 : keys.val.length = spans.val.length := by
        have : Slice.len keys = Slice.len spans := by by_contra h; exact hne1 (by simp [h])
        exact congrArg UScalar.val this
      by_cases hne2 : (Slice.len keys != Slice.len out0) = true
      · simp only [hne2, ↓reduceIte]; apply wp_ok; dsimp only
        have hneq : keys.val.length ≠ out_valid.val.length := by
          intro heq
          have : Slice.len keys = Slice.len out0 := UScalar.eq_of_val_eq (heq.trans hout0_len.symm)
          simp [this] at hne2
        have hnwf : ¬ (ctx.val.length ≤ 255 ∧ keys.val.length = spans.val.length ∧ keys.val.length = out_valid.val.length) :=
          fun ⟨_, _, h2⟩ => hneq h2
        refine ⟨hout0_len, hout0_cnt.symm, ?_⟩
        split
        · next h => exact absurd h hnwf
        · exact ⟨rfl, hout0_false⟩
      · simp only [hne2, Bool.false_eq_true, ↓reduceIte]
        have hlen2_0 : keys.val.length = out0.val.length := by
          have : Slice.len keys = Slice.len out0 := by by_contra h; exact hne2 (by simp [h])
          exact congrArg UScalar.val this
        have hlen2 : keys.val.length = out_valid.val.length := hlen2_0.trans hout0_len
        have hwf : ctx.val.length ≤ 255 ∧ keys.val.length = spans.val.length ∧ keys.val.length = out_valid.val.length :=
          ⟨hctx, hlen1, hlen2⟩
        have htot_ok := htot hctx
        unfold verified_path.verify_batch_with_loop1
        apply loop.spec_decr_nat
          (inv := fun st =>
            ∃ (_hl : st.1.val.length = out_valid.val.length)
              (_hi : st.2.2.val ≤ keys.val.length),
              st.2.1.val = countTrue (st.1.val.take st.2.2.val) ∧
              ∀ k (hk : k < st.2.2.val),
                st.1.val[k]'(by omega) =
                  spanValidSpec (bytesToList (keys.val[k]'(by omega))) (spans.val[k]'(by omega))
                    (sliceToList sig_blob) (sliceToList ctx) (sliceToList message))
          (measure := fun st => keys.val.length - st.2.2.val)
        · intro ⟨s, vc, i⟩ ⟨hslen, hi, hvc, hslots⟩
          dsimp only at hslen hi hvc hslots
          unfold verified_path.verify_batch_with_loop1.body
          by_cases hlt : i < Slice.len keys
          · simp only [hlt, ↓reduceIte]
            have hiv : i.val < keys.val.length := hlt
            have hmax_k : keys.val.length ≤ Usize.max := keys.property
            step as ⟨vk, hvk⟩
            have has : VerifyingKey.as_bytes vk ⦃ a => a = vk ⦄ := by
              unfold VerifyingKey.as_bytes; apply wp_ok; rfl
            step with has as ⟨vk1, hvk1⟩
            step as ⟨sp, hsp⟩
            step with rust_verify_one_span_iff_spec B hB vk1 sp sig_blob ctx message htot_ok as ⟨ok1, hok_eq, _⟩
            step as ⟨s1, hs1⟩
            have hvc_le : vc.val ≤ i.val := by
              rw [hvc]
              have hle := countTrue_le_length (s.val.take i.val)
              simp at hle; omega
            have hvc_step : (if ok1 then vc + 1#usize else ok vc) ⦃ vc1 =>
                vc1.val = vc.val + (if ok1 then 1 else 0) ⦄ := by
              cases ok1
              · simp only [Bool.false_eq_true, ↓reduceIte]; apply wp_ok; simp
              · simp only [↓reduceIte]
                step as ⟨vc1, hvc1⟩
                omega
            step with hvc_step as ⟨vc1, hvc1⟩
            step as ⟨i1, hi1⟩
            have hs1_len : s1.val.length = out_valid.val.length := by rw [hs1]; simp [hslen]
            refine ⟨⟨hs1_len, by omega, ?_, ?_⟩, by omega⟩
            · rw [hvc1, hvc, hi1, hs1]
              simp only [Slice.set_val_eq]
              rw [take_set_succ_eq s.val i.val ok1 (by omega), countTrue_append_singleton]
            · intro k hk
              subst hs1
              simp only [Slice.set_val_eq]
              by_cases hki : k = i.val
              · subst hki
                rw [List.getElem_set_self]
                exact hok_eq.trans (by rw [hvk1, hvk, hsp])
              · rw [List.getElem_set_ne (by omega)]
                exact hslots k (by omega)
          · simp only [hlt, ↓reduceIte]; apply wp_ok; dsimp only
            have hi_eq : i.val = keys.val.length := by have : ¬ (i.val < keys.val.length) := hlt; omega
            have htake_all : s.val.take i.val = s.val := by
              apply List.take_of_length_le; omega
            rw [htake_all] at hvc
            refine ⟨hslen, hvc, ?_⟩
            split
            · intro k hk
              rw [hslots k (by omega)]
              have hiff := spanValidSpec_eq_true_iff
                (bytesToList (keys.val[k]'(by omega))) (spans.val[k]'(by omega))
                (sliceToList sig_blob) (sliceToList ctx) (sliceToList message)
              rw [sliceToList_length] at hiff
              exact hiff
            · next hnwf => exact absurd hwf hnwf
        · refine ⟨hout0_len, Nat.zero_le _, by simp [countTrue_nil], ?_⟩
          intro k hk; exact absurd hk (Nat.not_lt_zero k)

/-- Concrete Flagship Batch Entrypoint Theorem:
    Directly on `blincs_verify::verify_batch` and live-extracted `Blake3ServilBackend`
    under `Blake3CoreVerifySound` (`[propext, Classical.choice, Quot.sound]`). -/
theorem rust_verify_batch_spec [host : Blake3CoreVerifyHost]
    (hCore : BlincsServilVerifyProof.Blake3CoreVerifySound)
    (keys : Slice VerifyingKey) (spans : Slice verified_path.SigSpan)
    (sig_blob ctx message : Slice Std.U8) (out_valid : Slice Bool)
    (htot : ctx.val.length ≤ 255 → 2 + ctx.val.length + message.val.length ≤ Usize.max) :
    blincs_verify.verify_batch keys spans sig_blob ctx message out_valid ⦃ res =>
      ∃ (_hl : res.2.val.length = out_valid.val.length),
      res.1.val = countTrue res.2.val ∧
      (if hwf : ctx.val.length ≤ 255 ∧ keys.val.length = spans.val.length ∧ keys.val.length = out_valid.val.length then
        ∀ i (hi : i < res.2.val.length),
          (res.2.val[i]'hi = true ↔
            (spans.val[i]'(by omega)).offset.val ≤ sig_blob.val.length ∧
            (spans.val[i]'(by omega)).len.val ≤ sig_blob.val.length - (spans.val[i]'(by omega)).offset.val ∧
            BlincsSpec.verifySpec (bytesToList (keys.val[i]'(by omega))) (sliceToList ctx) (sliceToList message)
              (flatSigBytes (sliceToList sig_blob) (spans.val[i]'(by omega)).offset.val (spans.val[i]'(by omega)).len.val) = true)
       else
        res.1.val = 0 ∧ ∀ i (hi : i < res.2.val.length), res.2.val[i]'hi = false) ⦄ := by
  unfold blincs_verify.verify_batch
  exact rust_verify_batch_with_spec _
    (BlincsServilVerifyProof.rust_servil_verify_backend_sound hCore)
    keys spans sig_blob ctx message out_valid htot

end BlincsBatchProof
