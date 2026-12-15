import EndToEnd
import Intake.Funs
import Issue.Funs
open Aeneas Aeneas.Std Result
open SlincsV2EndToEnd SlincsV2Prob Sample Capped
namespace Source.Optimized
open Desktop

variable {e : Services}

theorem issue_roundtrip (s : rust_host.Signet) : rust_issue.unpack (rust_issue.wrap s) = s := rfl

/-- An IO error at the key draw, not absence of a return from `draw_for_keygen_64`.
    The error tag flows through the translated `?` unchanged. -/
theorem generate_error (h : Matches e) (q : Memory) (err : rust_issue.core.io.error.Error) :
    @rust_issue.Signet.generate (host e.base) (signer e q) (ok (.Err err)) = ok (.Err err) := by
  simp only [rust_issue.Signet.generate,rust_issue.params.ensure_init,rust_issue.blake3_servil_core.initialize,
    h.lib.init,rust_issue.randomness.Randomness.draw_for_keygen_64,core.result.Result.Insts.CoreOpsTry.branch,
    bind_ok,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,bind_tc_ok,
    core.convert.FromSame.from]

/-- Successful generation calls the real constructor with the entire 64-byte
    draw. Neither a seed distribution nor an OS entropy guarantee is assumed. -/
theorem generate (h : Matches e) (q : Memory) (x : Block64) :
    ∃ s k p, @rust_issue.Signet.generate (host e.base) (signer e q) (ok (.Ok x)) = ok (.Ok (rust_issue.wrap s)) ∧
      @rust_host.Signet.from_seed (host e.base) (signer e q) x = ok s ∧
      x = material k p ∧ Represents Blincs.Spec.P k p s := by
  obtain ⟨k,p,rfl⟩ := all_material x
  obtain ⟨s,booted,hs⟩ := Desktop.boot (B := host e.base) (w := signer e q) h.lib (h.work q).build k p
  refine ⟨s,k,p,?_,booted,rfl,hs⟩
  simp only [rust_issue.Signet.generate,rust_issue.params.ensure_init,rust_issue.blake3_servil_core.initialize,
    h.lib.init,rust_issue.randomness.Randomness.draw_for_keygen_64,core.result.Result.Insts.CoreOpsTry.branch,
    rust_issue.Signet.from_seed,booted,bind_ok]

theorem verify_bytes (h : Matches e) (id : rust_host.SignetId) (m : S U8) (s : Signature) :
    let a := Blincs.verify (Blincs.B3.buffer (bytes id.bytes).val) (Blincs.B3.buffer (msg m).val)
      (Blincs.B3.buffer (bytes s).val)
    @rust_host.SignetId.verify_bytes (host e.base) id m s = ok (if a then .Ok () else .Err ()) := by
  have eq := (agreement h id.bytes m s).1
  simp only [Desktop.run,rust_host.SignetId.from_bytes,rust_host.params.ensure_init,
    rust_host.blake3_servil_core.initialize,h.lib.init,bind_ok,bind_tc_ok,
    rust_host.Imprint.from_bytes,rust_host.SignetId.verify] at eq
  exact eq

/-- Only the implementation of WOTS differs in the two dispatch records. -/
@[instance_reducible] def board (e : Services) : rust_intake.Board :=
  { main := host e.base, small := Fast.link e.base }

theorem accessors (id : Public) (y : Signature) :
    rust_intake.host_bytes ⟨id⟩ y = ok (id,y) ∧ rust_intake.standalone_bytes ⟨id⟩ = ok id := by
  simp only [rust_intake.host_bytes,rust_intake.blincs.SignetId.as_bytes,rust_intake.blincs.Imprint.as_bytes,
    bind_ok,rust_intake.standalone_bytes,rust_intake.blincs_verify.SignetId.as_bytes,and_self]

namespace Wire

def raw (s : S U8) := s.val.map byte

def array (s : S U8) (n : Usize) (l : s.val.length = n.val) : A U8 n := .from s.val l

theorem read_ok (s : S U8) (n : Usize) (l : s.val.length = n.val) :
    core.array.TryFromSharedArraySlice.try_from n s = ok (.Ok (array s n l)) := by
  have hl : s.len = n := UScalar.eq_of_val_eq l
  rw [core.array.TryFromSharedArraySlice.try_from,dite_eq_left hl]; rfl

theorem read_err (s : S U8) (n : Usize) (l : s.val.length ≠ n.val) :
    core.array.TryFromSharedArraySlice.try_from n s = ok (.Err ()) := by
  have hl : s.len ≠ n := fun h => l (congrArg UScalar.val h)
  rw [core.array.TryFromSharedArraySlice.try_from,dite_eq_right hl]

abbrev vk := @rust_intake.blincs.SignetId.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from
abbrev vk2 := @rust_intake.blincs_verify.SignetId.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from
abbrev sig := rust_intake.blincs.Imprint.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from

theorem keys (h : Matches e) (s : S U8) (l : s.val.length = 48) :
    @vk (board e) s = ok (.Ok ⟨array s 48#usize l⟩) ∧ @vk2 (board e) s = ok (.Ok ⟨array s 48#usize l⟩) := by
  unfold vk vk2
  simp only [rust_intake.blincs.SignetId.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
    rust_intake.blincs_verify.SignetId.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
    read_ok s 48#usize l,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,rust_intake.blincs.SignetId.from_bytes,
    rust_intake.blincs_verify.SignetId.from_bytes,rust_intake.blincs.params.ensure_init,
    rust_intake.blake3_servil_core.initialize,h.lib.init,and_self]

theorem rejects (e : Services) (s : S U8) (l : s.val.length ≠ 48) :
    @vk (board e) s = ok (.Err ()) ∧ @vk2 (board e) s = ok (.Err ()) := by
  unfold vk vk2
  simp only [rust_intake.blincs.SignetId.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
    rust_intake.blincs_verify.SignetId.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
    read_err s 48#usize l,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,bind_tc_ok,
    core.convert.FromSame.from,and_self]

theorem imprint (s : S U8) : sig s = core.array.TryFromSharedArraySlice.try_from 6656#usize s := by
  unfold sig
  rw [rust_intake.blincs.Imprint.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from]
  by_cases l : s.val.length = 6656
  · simp only [read_ok s 6656#usize l,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  · simp only [read_err s 6656#usize l,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,bind_tc_ok,
      core.convert.FromSame.from]
end Wire
end Source.Optimized
#print axioms Source.Optimized.generate
#print axioms Source.Optimized.generate_error
#print axioms Source.Optimized.verify_bytes
#print axioms Source.Optimized.Wire.keys
#print axioms Source.Optimized.Wire.imprint
