import QuickVerify.Funs
import QuickVerify.Release
import BlockRoute
import Verifier

/-! The standalone entry point has its own explicit single-block branch.
    Both extracted profiles are compiled, including the release addition. -/
open Aeneas Aeneas.Std Result rust_quick
namespace Source.QuickRoute

theorem checked : WIRE_SALT_OFF + SALT_LEN = ok 32#usize := by
  unfold WIRE_SALT_OFF SALT_LEN; exact size_add _ _ _ rfl

theorem wrapped : Usize.wrapping_add release.WIRE_SALT_OFF release.SALT_LEN = 32#usize := by
  unfold release.WIRE_SALT_OFF release.SALT_LEN
  apply UScalar.eq_of_val_eq
  rw [Usize.wrapping_add_val_eq,UScalar.size,valLit,valLit]
  exact Nat.mod_eq_of_lt (small (by decide))

/-- Identical decisions, failures and divergence for arbitrary inputs and
    shared worker replies. No premise on the message length. -/
theorem profiles (ops : Calls) (id : SignetId) (m : S U8) (s : Signature) :
    @release.SignetId.verify ops id m s = @SignetId.verify ops id m s := by
  simp only [release.SignetId.verify,SignetId.verify,wrapped,checked,Std.lift]
  rw [release.WIRE_SALT_OFF,WIRE_SALT_OFF]

abbrev Verdict := core.result.Result Unit Unit

def one (ops : Calls) (p : Key) (m : S U8) (t : U64) : Result Key :=
  ops.worker.one 32#usize m t (Hardware.cv p) 16#u8 .NEON

/-- Leave just the keyed message operation variable. The byte layout,
    order of the other replies, and final translation to Ok/Err are fixed. -/
def body (ops : Calls) (id : SignetId) (s : Signature) (digest : Key → Result Key) : Result Verdict := do
  let (p,root) ← ops.split id
  let t ← ops.first
  let k ← one ops p (salt32 s).to_slice t
  let d ← digest k
  let u ← ops.last
  let x ← one ops p d.to_slice u
  let b ← ops.finish (BlockRoute.keyed p true) root x s
  if b then ok (.Ok ()) else ok (.Err ())

theorem dispatch (ops : Calls) (id : SignetId) (m : S U8) (s : Signature) :
    @SignetId.verify ops id m s = body ops id s (fun k =>
      if m.val.length ≤ 64 then one ops k m 0#u64 else ops.cold k m) := by
  have e : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice U8)) s ⟨WIRE_SALT_OFF,32#usize⟩ =
      ok (part s.to_slice 0 32) := by
    unfold WIRE_SALT_OFF; rw [sectionA _ _ _ (by simp) (by simp)]; rfl
  have c := cp (Std.Array.repeat 32#usize 0#u8).to_slice (part s.to_slice 0 32) (by simp)
  have le : m.len ≤ 64#usize ↔ m.val.length ≤ 64 := by rw [UScalar.le_equiv]; rfl
  simp only [SignetId.verify,SignetId.split,body,bind_ok,uncurry_apply_pair,Std.lift,
    Std.Array.to_slice_mut,checked,e,c,salt,t_k_msg,t_h_msg_fin,le,verify_slice_from_x,
    blake3_servil_core.throughput.TreeHasher.new,BlockRoute.prepared,
    blake3_servil_core.throughput.TreeHasher.on_this_core,BlockRoute.pinned,
    blake3_servil_core.throughput.TreeHasher.compress_at,BlockRoute.compress,
    blake3_servil_core.convenience.hash_with,blake3_servil_core.Hash.as_bytes,
    rust_blockgate.Hash.as_bytes,Std.bind_pure,one]

/-- No use of `hash_with` or a tree worker at these lengths, even on
    invalid signatures or failed compression. The raw counter is zero. -/
theorem short (ops : Calls) (id : SignetId) (m : S U8) (s : Signature) (h : m.val.length ≤ 64) :
    @release.SignetId.verify ops id m s = body ops id s (fun k => one ops k m 0#u64) := by
  simp only [profiles,dispatch,h,↓reduceIte]

end Source.QuickRoute
#print axioms Source.QuickRoute.profiles
#print axioms Source.QuickRoute.dispatch
#print axioms Source.QuickRoute.short
