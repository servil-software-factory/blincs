import StreamPass
import CompareLaw

/-! The two independent conditions for releasing a stream signature.
    Check length in addition to the full 32-byte salt. No assumption
    about collision resistance, the randomness provider or signing here. -/
open Aeneas Aeneas.Std Result rust_streams
namespace Source.Stream
open content

variable {E : Type u} {F : Type v}
abbrev Decision (E : Type u) (A : Type) := Reply A (ImprintError E)

/-- The expected error when a pass fails. A producer error preserves
    the payload, not just its tag. -/
def proceed {A B : Type} (answer : Reply (Option A) E) (next : A → Result (Decision E B)) :
    Result (Decision E B) :=
  match answer with
  | .Err e => ok (.Err (.Producer e))
  | .Ok none => ok (.Err .StreamTooLong)
  | .Ok (some x) => next x

private theorem compare (x y : Key) :
    release.params.ct_eq_32 x y = ok (decide (x = y)) := by
  simp only [release.params.ct_eq_32,blake3_servil_core.Hash.from_bytes,
    blincs_verify.blake3_servil_core.Hash.from_bytes,bind_ok,
    blake3_servil_core.Hash.Insts.CoreCmpPartialEqArrayU832.eq,Source.Digest.compared]

variable [svc : Calls]

/-- The complete acceptance condition on the two observations. The key
    for the second digest comes from the original salt, not the new bytes. -/
def derive (s : Signet) (o : Key) (a b : Trace E) : Result (Decision E (Key × Key)) := do
  let salt ← svc.salt (toHost s).sk o
  let _ ← svc.init
  let one ← first svc.digest salt a
  proceed one fun plan => do
    let k ← svc.message (toHost s).pk plan.1
    let _ ← svc.init
    let two ← second svc.digest k salt b
    proceed two fun check => do
      if plan.2 = check.total_bytes ∧ plan.1 = check.recheck_salt then
        let x ← svc.final (toHost s).pk check.digest
        ok (.Ok (plan.1,x))
      else ok (.Err .StreamChanged)

variable {cb : Producer F E} {feed : F} {a b : Trace E}

theorem derivation (h : Twice cb feed a b) (s : Signet) (o : Key) :
    release.content.derive_r_x_from_stream cb s.sk s.pk o feed = derive s o a b := by
  simp only [derive,toHost,release.content.derive_r_x_from_stream,params.SecretKey.derive_k_salt,
    params.PublicKey.derive_k_msg,params.PublicKey.finalize_h_msg,pass h.once,recheck h,Std.bind_assoc]
  apply congrArg (Std.bind _); funext salt
  apply congrArg (Std.bind _); funext _
  apply congrArg (Std.bind _); funext one
  rcases one with (_|⟨r,n⟩)|e <;>
    simp only [core.result.Result.map_err,release.P.Insts.CoreOpsFunctionFnOnceTupleEImprintError.call_once,
      release.ImprintError.Producer.constructor,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from,
      bind_ok,bind_tc_ok,uncurry_apply_pair,proceed]
  apply congrArg (Std.bind _); funext k
  apply congrArg (Std.bind _); funext _
  apply congrArg (Std.bind _); funext two
  rcases two with (_|w)|e <;> simp only [bind_ok,compare,decide_eq_true_eq]
  by_cases len : n = w.total_bytes <;> simp [len]

/-- The branch calling the signer exists only after *both* checks.
    Includes unsuccessful external draws and arbitrary signer replies. -/
theorem signing (h : Twice cb feed a b) (s : Signet) (draw : Result Key) :
    release.Signet.imprint_with cb s draw feed = (do
      let o ← draw
      let decision ← derive s o a b
      match decision with
      | .Err e => ok (.Err e)
      | .Ok (r,x) => do let y ← svc.sign (toHost s) r x; ok (.Ok y)) := by
  simp only [release.Signet.imprint_with,randomness.Randomness.draw,derivation h s,Signet.sign_from_r_x]
  apply congrArg (Std.bind _); funext o
  apply congrArg (Std.bind _); funext d
  rcases d with ⟨r,x⟩|e <;>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,uncurry_apply_pair,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,bind_tc_ok,core.convert.FromSame.from]

end Source.Stream
#print axioms Source.Stream.derivation
#print axioms Source.Stream.signing
