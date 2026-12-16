import ProfilePinParts
import ProfileChecks

/-! Pinning with arbitrary verifier responses. Wrong key framing needs
    no initialization. A well-sized, wrong key can still hit an init error;
    it must not reach signature verification or return true. -/
open Aeneas Aeneas.Std Result
namespace Source.Profile.Pin
open rust_intake Optimized.Wire

def filterKey (start : Result Unit) (anchor : Public) (k : S U8) (next : Result Bool) : Result Bool :=
  if k.val = anchor.val then next
  else if k.val.length = 48 then Std.bind start fun _ => ok false
  else ok false

private theorem same_key (k : S U8) (a : Public) (l : k.val.length = 48) :
    array k 48#usize l = a ↔ k.val = a.val := by
  rw [Std.Array.eq_iff,array,Std.Array.from_val]

private theorem mismatch (k : S U8) (a : Public) (l : k.val.length ≠ 48) : k.val ≠ a.val := by
  intro h; exact l ((congrArg List.length h).trans a.property)

theorem host_gate (api : Board) (a : Public) (k m s : S U8) :
    @release.pinned_host api ⟨a⟩ k m s = filterKey api.main.init a k (@release.host api k m s) := by
  by_cases l : k.val.length = 48
  · by_cases hit : k.val = a.val <;>
      simp only [release.pinned_host,release.host,filterKey,
        release.blincs.SignetId.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
        read_ok k 48#usize l,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
        release.blincs.SignetId.from_bytes,release.blincs.params.ensure_init,
        rust_intake.blake3_servil_core.initialize,Std.bind_assoc,host_eq,decide_eq_true_eq,same_key k a l,
        hit,l,↓reduceIte]
  · simp only [release.pinned_host,filterKey,mismatch k a l,l,↓reduceIte,
      release.blincs.SignetId.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
      read_err k 48#usize l,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,bind_tc_ok,core.convert.FromSame.from]

theorem standalone_gate (api : Board) (a : Public) (k m s : S U8) :
    @release.pinned_standalone api ⟨a⟩ k m s = filterKey api.main.init a k (@release.standalone api k m s) := by
  by_cases l : k.val.length = 48
  · by_cases hit : k.val = a.val <;>
      simp only [release.pinned_standalone,release.standalone,filterKey,
        release.blincs_verify.SignetId.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
        read_ok k 48#usize l,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
        release.blincs_verify.SignetId.from_bytes,rust_intake.blake3_servil_core.initialize,
        Std.bind_assoc,standalone_eq,decide_eq_true_eq,same_key k a l,hit,l,↓reduceIte]
  · simp only [release.pinned_standalone,filterKey,mismatch k a l,l,↓reduceIte,
      release.blincs_verify.SignetId.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
      read_err k 48#usize l,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,bind_tc_ok,core.convert.FromSame.from]

private theorem pass (start : Result Unit) (a : Public) (k : S U8) (next : Result Bool) :
    filterKey start a k next = ok true ↔ k.val = a.val ∧ next = ok true := by
  by_cases hit : k.val = a.val
  · simp [filterKey,hit]
  · by_cases size : k.val.length = 48 <;> cases start <;> simp [filterKey,hit,size]

/-- Neither a permissive verifier nor a broken startup service can let
    another key pass. When the key matches, no verification reply changes. -/
theorem accepted (api : Board) (a : Public) (k m s : S U8) :
    (@release.pinned_host api ⟨a⟩ k m s = ok true ↔ k.val = a.val ∧ @release.host api k m s = ok true) ∧
    (@release.pinned_standalone api ⟨a⟩ k m s = ok true ↔
      k.val = a.val ∧ @release.standalone api k m s = ok true) := by
  rw [host_gate,standalone_gate,pass,pass]; exact ⟨Iff.rfl,Iff.rfl⟩

theorem bound (api : Board) (a : Public) (k m s : S U8)
    (okKey : @release.pinned_host api ⟨a⟩ k m s = ok true ∨
      @release.pinned_standalone api ⟨a⟩ k m s = ok true) :
    k.val = a.val ∧ k.val.length = 48 ∧ s.val.length = 6656 := by
  rw [(accepted api a k m s).1,(accepted api a k m s).2,← and_or_left] at okKey
  exact ⟨okKey.1,Checks.lengths api k m s okKey.2⟩

end Source.Profile.Pin
#print axioms Source.Profile.Pin.host_gate
#print axioms Source.Profile.Pin.standalone_gate
#print axioms Source.Profile.Pin.accepted
#print axioms Source.Profile.Pin.bound
