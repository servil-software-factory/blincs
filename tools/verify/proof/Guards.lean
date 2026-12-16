import Words
import Intake.Funs
import Barrier.Funs

/-! Failure behavior independent of BLAKE3 correctness. Quantify over
    arbitrary workers, not just a signer that always generates valid bytes.
    These are source-level value results, not fault or side-channel models. -/
open Aeneas Aeneas.Std Result
namespace Source.Guards

theorem finishes {α : Type u} {β : Type v} {a : Result α} {f : α → Result β} {y : β} :
    Std.bind a f = ok y ↔ ∃ x, a = ok x ∧ f x = ok y := by
  cases a <;> simp only [bind_ok,bind_vis,bind_div,vis_not_ok,div_not_ok,ok.injEq,
    exists_eq_left',false_and,exists_false]

/-- The two downstream clients reject truncated *and* overlong wire inputs.
    With a malformed key there is no initialization prerequisite. With a
    well-sized key the client's attempt to initialize still has to succeed.
    No assumption on either verification engine or the input bytes. -/
theorem wrong_length (api : rust_intake.Board) (k m s : S U8)
    (bad : k.val.length ≠ 48 ∨ s.val.length ≠ 6656) :
    let answer := if k.val.length = 48 then Std.bind api.main.init (fun _ => ok false) else ok false
    @rust_intake.host api k m s = answer ∧ @rust_intake.standalone api k m s = answer := by
  have len (b : S U8) (n : Usize) : b.len = n ↔ b.val.length = n.val :=
    ⟨fun h => congrArg UScalar.val h, fun h => UScalar.eq_of_val_eq h⟩
  by_cases hk : k.val.length = 48
  · have hs : s.val.length ≠ 6656 := bad.resolve_left (not_not.mpr hk)
    simp only [rust_intake.host,rust_intake.standalone,
      rust_intake.blincs.SignetId.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
      rust_intake.blincs_verify.SignetId.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
      rust_intake.blincs.Imprint.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
      core.array.TryFromSharedArraySlice.try_from,dite_eq_left ((len k 48#usize).mpr hk),
      dite_eq_right (mt (len s 6656#usize).mp hs),bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      rust_intake.blincs.SignetId.from_bytes,rust_intake.blincs_verify.SignetId.from_bytes,
      rust_intake.blincs.params.ensure_init,rust_intake.blake3_servil_core.initialize,Std.bind_assoc,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,bind_tc_ok,
      core.convert.FromSame.from,hk,↓reduceIte,and_self]
  · simp only [rust_intake.host,rust_intake.standalone,
      rust_intake.blincs.SignetId.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
      rust_intake.blincs_verify.SignetId.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
      core.array.TryFromSharedArraySlice.try_from,dite_eq_right (mt (len k 48#usize).mp hk),
      bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,bind_tc_ok,
      core.convert.FromSame.from,hk,↓reduceIte,and_self]

/-- Even a backend that fails to initialize cannot make a wrong length pass. -/
theorem accepted_lengths (api : rust_intake.Board) (k m s : S U8)
    (h : @rust_intake.host api k m s = ok true ∨ @rust_intake.standalone api k m s = ok true) :
    k.val.length = 48 ∧ s.val.length = 6656 := by
  by_contra bad
  have e := wrong_length api k m s (by omega)
  simp only [e.1,e.2,or_self] at h
  split at h <;> simp only [finishes,ok.injEq,Bool.false_eq_true,and_false,exists_false] at h

open rust_barrier
variable [gate : ReleaseOps]

/-- A failed hedge draw propagates, rather than signing with fixed bytes.
    The host random source itself is outside the extraction. -/
theorem draw_failure (s : Signet) (m : S U8) (e : Error) :
    s.imprint (fail e) m = fail e := by
  simp only [Signet.imprint,randomness.Randomness.draw,bind_fail]

/-- A return is possible exactly for the bytes produced by `sign_once`
    that pass `verify_core` at this key's public seed and stored root. -/
theorem checked_release (s : Signet) (r x : Key) (candidate : Signature) :
    s.sign_from_r_x r x = ok candidate ↔
      s.sign_once r x (Std.Array.repeat 6656#usize 0#u8) = ok candidate ∧
      one_time.verify_core ⟨s.pk.p⟩ s.pk.root x candidate = ok true := by
  simp only [Signet.sign_from_r_x,params.PublicKey.engine,engine.HashEngine.new,
    blake3_servil_core.throughput.TreeHasher.new,blake3_servil_core.throughput.TreeHasher.on_this_core,
    blincs_verify.blake3_servil_core.throughput.TreeHasher.on_this_core,
    params.PublicKey.impl.root,bind_ok]
  rw [finishes]
  constructor
  · rintro ⟨out,generated,success⟩
    obtain ⟨b,verified,guard⟩ := finishes.mp success
    cases b with
    | false => simp [massert] at guard
    | true =>
      have eq : out = candidate := by simpa [massert] using guard
      subst out; exact ⟨generated,verified⟩
  · rintro ⟨generated,verified⟩
    refine ⟨candidate,generated,?_⟩
    simp [verified,massert]

/-- Linking the check to the public API includes the actual hedge reply,
    and exactly the salt and digest computed from that reply and message. -/
theorem imprint_checked (s : Signet) (draw : Result Key) (m : S U8) (y : Signature) :
    s.imprint draw m = ok y ↔
      ∃ o r x, draw = ok o ∧ content.derive_r_x_from_slice s.sk s.pk o m = ok (r,x) ∧
        s.sign_once r x (Std.Array.repeat 6656#usize 0#u8) = ok y ∧
        one_time.verify_core ⟨s.pk.p⟩ s.pk.root x y = ok true := by
  simp only [Signet.imprint,randomness.Randomness.draw,Signet.imprint_with_opt_rand,finishes]
  constructor
  · rintro ⟨o,d,⟨r,x⟩,der,ok⟩
    exact ⟨o,r,x,d,der,(checked_release s r x y).mp ok⟩
  · rintro ⟨o,r,x,d,der,h⟩
    exact ⟨o,d,⟨r,x⟩,der,(checked_release s r x y).mpr h⟩

end Source.Guards
#print axioms Source.Guards.wrong_length
#print axioms Source.Guards.accepted_lengths
#print axioms Source.Guards.draw_failure
#print axioms Source.Guards.checked_release
#print axioms Source.Guards.imprint_checked
