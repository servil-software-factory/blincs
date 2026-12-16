import ProfileIntake
import ProfileSigning

/-! The release clients have their own verifier bindings. Check framing
    before assuming anything about those verifiers, and characterize a
    successful signer return even for untrusted worker replies. -/
open Aeneas Aeneas.Std Result
namespace Source.Profile.Checks

open rust_intake in
theorem framing (api : Board) (k m s : S U8) (bad : k.val.length ≠ 48 ∨ s.val.length ≠ 6656) :
    let answer := if k.val.length = 48 then Std.bind api.main.init (fun _ => ok false) else ok false
    @release.host api k m s = answer ∧ @release.standalone api k m s = answer := by
  have len (b : S U8) (n : Usize) : b.len = n ↔ b.val.length = n.val :=
    ⟨fun h => congrArg UScalar.val h, fun h => UScalar.eq_of_val_eq h⟩
  by_cases hk : k.val.length = 48
  · have hs : s.val.length ≠ 6656 := bad.resolve_left (not_not.mpr hk)
    simp only [release.host,release.standalone,
      release.blincs.SignetId.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
      release.blincs_verify.SignetId.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
      release.blincs.Imprint.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
      core.array.TryFromSharedArraySlice.try_from,dite_eq_left ((len k 48#usize).mpr hk),
      dite_eq_right (mt (len s 6656#usize).mp hs),bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      release.blincs.SignetId.from_bytes,release.blincs_verify.SignetId.from_bytes,
      release.blincs.params.ensure_init,blake3_servil_core.initialize,Std.bind_assoc,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,bind_tc_ok,
      core.convert.FromSame.from,hk,↓reduceIte,and_self]
  · simp only [release.host,release.standalone,
      release.blincs.SignetId.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
      release.blincs_verify.SignetId.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
      core.array.TryFromSharedArraySlice.try_from,dite_eq_right (mt (len k 48#usize).mp hk),
      bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,bind_tc_ok,
      core.convert.FromSame.from,hk,↓reduceIte,and_self]

theorem lengths (api : rust_intake.Board) (k m s : S U8)
    (h : @rust_intake.release.host api k m s = ok true ∨ @rust_intake.release.standalone api k m s = ok true) :
    k.val.length = 48 ∧ s.val.length = 6656 := by
  by_contra bad
  have eq := framing api k m s (by omega)
  simp only [eq.1,eq.2,or_self] at h
  have never (a : Result Unit) : Std.bind a (fun _ => ok false) ≠ ok true := by
    intro run
    cases a <;> simp only [bind_ok,bind_vis,bind_div,vis_not_ok,div_not_ok,ok.injEq,Bool.false_eq_true] at run
  split at h
  · exact never _ h
  · exact Bool.false_ne_true (ok_injective h)

open rust_host

theorem checked (b : blincs_verify.Engine) (w : Workers) (s : Signet) (draw : Result Key) (m : S U8) (y : Signature) :
    @release.Signet.imprint b w s draw m = ok y ↔
      ∃ o r x, draw = ok o ∧ @release.content.derive_r_x_from_slice b s.sk s.pk o m = ok (r,x) ∧
        @release.Signet.sign_once w s r x (Std.Array.repeat 6656#usize 0#u8) = ok y ∧
        @release.one_time.verify_core b ⟨s.pk.p⟩ s.pk.root x y = ok true := by
  rw [Signing.ordinary]
  exact @Guards.imprint_checked (Signing.gate b w) (Guards.wrap s) draw m y

end Source.Profile.Checks
#print axioms Source.Profile.Checks.framing
#print axioms Source.Profile.Checks.lengths
#print axioms Source.Profile.Checks.checked
