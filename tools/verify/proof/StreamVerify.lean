import StreamPass
import Verifier

/-! The host `SignetId::verify_with` consumes the *message* through the
    producer and a complete typed signature. This is not the standalone
    verifier's different API for a streamed *signature*. -/
open Aeneas Aeneas.Std Result rust_streams
namespace Source.Stream
open content

variable {E : Type u} {F : Type v}

theorem wrapped : Usize.wrapping_add release.params.WIRE_SALT_OFF release.params.SALT_LEN = 32#usize := by
  unfold release.params.WIRE_SALT_OFF release.params.SALT_LEN
  apply UScalar.eq_of_val_eq
  rw [Usize.wrapping_add_val_eq,UScalar.size,valLit,valLit]
  exact Nat.mod_eq_of_lt (small (by decide))

variable [svc : Calls]

abbrev Verdict (E : Type u) := Reply Unit (VerifyError E)

/-- Only a complete feed can produce a cryptographic verdict. A producer
    error or overflow is not `InvalidImprint`, nor can it return `Ok`. -/
def verdict (id : SignetId) (sig : Signature) (t : Trace E) : Result (Verdict E) := do
  let (p,root) ← svc.split ⟨id.bytes⟩
  let a ← svc.first
  let k ← svc.compress p (salt32 sig).to_slice a
  let _ ← svc.init
  let reply ← first svc.digest k t
  match reply with
  | .Err e => ok (.Err (.Producer e))
  | .Ok none => ok (.Err .StreamTooLong)
  | .Ok (some (d,_)) =>
    let b ← svc.last
    let x ← svc.compress p d.to_slice b
    let valid ← svc.check ⟨p⟩ root x sig
    if valid then ok (.Ok ()) else ok (.Err .InvalidImprint)

theorem verify {cb : Reader F E} {feed : F} {t : Trace E} (h : Once cb feed t)
    (id : SignetId) (sig : Signature) :
    release.SignetId.verify_with cb id sig feed = verdict id sig t := by
  have e : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice U8)) sig ⟨release.params.WIRE_SALT_OFF,32#usize⟩ =
      ok (part sig.to_slice 0 32) := by
    unfold release.params.WIRE_SALT_OFF; rw [sectionA _ _ _ (by simp) (by simp)]; rfl
  have c := cp (Std.Array.repeat 32#usize 0#u8).to_slice (part sig.to_slice 0 32) (by simp)
  simp only [release.SignetId.verify_with,SignetId.split,release.engine.HashEngine.new,
    blake3_servil_core.throughput.TreeHasher.new,blake3_servil_core.throughput.TreeHasher.on_this_core,
    blincs_verify.blake3_servil_core.throughput.TreeHasher.on_this_core,bind_ok,uncurry_apply_pair,
    Std.lift,Std.Array.to_slice_mut,wrapped,e,c,salt,params.t_k_msg,params.t_h_msg_fin,
    release.engine.HashEngine.compress_at,blake3_servil_core.throughput.TreeHasher.compress_at,
    blake3_servil_core.Hash.as_bytes,blincs_verify.blake3_servil_core.Hash.as_bytes,
    Std.bind_pure,pass h,Std.bind_assoc,one_time.verify_core,verdict]
  apply congrArg (Std.bind _); funext p
  obtain ⟨k,r⟩ := p
  simp only [uncurry_apply_pair]
  apply congrArg (Std.bind _); funext a
  apply congrArg (Std.bind _); funext d
  apply congrArg (Std.bind _); funext _
  apply congrArg (Std.bind _); funext reply
  rcases reply with (_|⟨y,n⟩)|err <;>
    simp only [core.result.Result.map_err,release.P.Insts.CoreOpsFunctionFnOnceTupleEVerifyError.call_once,
      release.VerifyError.Producer.constructor,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from,
      bind_ok,bind_tc_ok,uncurry_apply_pair]

end Source.Stream
#print axioms Source.Stream.verify
