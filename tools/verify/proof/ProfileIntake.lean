import ProfileHost
import ProfileStandalone
import Rel.Intake
import Clients

/-! Arbitrary downstream byte slices. The Rust TryFrom bodies and both
    verifier callbacks are from the release extraction. -/
open Aeneas Aeneas.Std Result
namespace Source.Profile.Intake
open Optimized

@[instance_reducible] def install (e : Services) : rust_intake.Board :=
  ⟨Rapid.install e.base, Standalone.install e.base⟩

variable {e : Services}

theorem methods (h : Matches e) :
    @rust_intake.release.host (install e) = @rust_intake.host (board e) ∧
    @rust_intake.release.standalone (install e) = @rust_intake.standalone (board e) := by
  have root (k m s) : @rust_intake.release.blincs.SignetId.verify (install e) k m s =
      @rust_intake.blincs.SignetId.verify (board e) k m s := Host.result h ⟨k.bytes⟩ m s
  have small (k m s) : @rust_intake.release.blincs_verify.SignetId.verify (install e) k m s =
      @rust_intake.blincs_verify.SignetId.verify (board e) k m s := Standalone.result h.verifier ⟨k.bytes⟩ m s
  constructor <;> funext k m s
  · simp only [rust_intake.release.host,rust_intake.host,root,
      rust_intake.release.blincs.SignetId.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
      rust_intake.blincs.SignetId.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from]
    rfl'
  · simp only [rust_intake.release.standalone,rust_intake.standalone,small]
    rfl'

/-- Normal return of the specified Boolean on *every* input, including
    incorrect lengths, without any proof-side pre-check of framing. -/
theorem agreement (h : Matches e) (k m s : S U8) :
    let expected := Blincs.verify (Blincs.B3.buffer (k.val.map byte)) (Blincs.B3.buffer (m.val.map byte))
      (Blincs.B3.buffer (s.val.map byte))
    @rust_intake.release.host (install e) k m s = ok expected ∧
      @rust_intake.release.standalone (install e) k m s = ok expected := by
  rw [(methods h).1,(methods h).2]
  exact slices h k m s

end Source.Profile.Intake
#print axioms Source.Profile.Intake.methods
#print axioms Source.Profile.Intake.agreement
