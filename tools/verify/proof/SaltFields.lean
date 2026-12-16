import FlashEnd

/-! The salt written at the beginning of a compact signature survives
    the mutable writebacks of every subtree body. In the extracted
    program only the FORS worker has access to the full signature. -/
open Aeneas Aeneas.Std Result rust_restore
namespace Source.Compact

/-- Even an arbitrary worker slice cannot write to a lower address in
    the Aeneas model. No claim about raw pointers or unwinding. -/
theorem keepsSalt {x : Signature} {a b : Usize} {s : S U8} {f : S U8 → Signature}
    (given : core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeUsizeSlice U8)) x ⟨a,b⟩ = ok (s,f))
    (after : 32 ≤ a.val) (y : S U8) : (f y).val.take 32 = x.val.take 32 := by
  have fit : a.val ≤ b.val ∧ b.val ≤ 6656 := by
    simp only [core.array.Array.index_mut,core.ops.index.IndexMutSlice,core.slice.index.Slice.index_mut,
      core.slice.index.SliceIndexRangeUsizeSlice.index_mut,UScalar.le_equiv,Slice.length] at given
    split at given
    · rename_i h; simpa using h
    · simp at given
  obtain ⟨u,g,index,_,write⟩ := write x a b fit.1 fit.2
  rw [index] at given
  cases ok_injective given
  rw [write,List.setSlice!,List.append_assoc,List.take_append_of_le_length
    (by rw [List.length_take,x.property,valLit]; omega),List.take_take,Nat.min_eq_left after]

/-- The very first write takes the supplied salt, not the challenge. -/
theorem writeSalt (x : Signature) (r : Key) :
    ∃ s f, core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeUsizeSlice U8)) x ⟨0#usize,32#usize⟩ = ok (s,f) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 s r.to_slice = ok r.to_slice ∧
      (f r.to_slice).val.take 32 = r.val := by
  obtain ⟨s,f,view,len,store⟩ := write x 0#usize 32#usize (by decide) (by decide)
  refine ⟨s,f,view,cp _ _ (by simp [len]),?_⟩
  rw [store,valLit,Std.Array.val_to_slice,Desktop.Farm.placed _ _ _ (by simp),
    List.take_zero,List.nil_append,List.take_left' (show r.val.length = 32 from r.property)]

/-- Compare constant definitions before using the verified host offsets. -/
theorem sites :
    release.params.WIRE_L0_WOTS_OFF = ok 3104#usize ∧
    release.params.WIRE_L0_AUTH_OFF = ok 4128#usize ∧
    release.params.WIRE_L1_WOTS_OFF = ok 4256#usize ∧
    release.params.WIRE_L1_AUTH_OFF = ok 5280#usize ∧
    release.params.WIRE_L2_WOTS_OFF = ok 5408#usize ∧
    Usize.wrapping_add release.params.WIRE_SALT_OFF release.params.SALT_LEN = 32#usize := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact Eq.trans (show _ = rust_host.params.WIRE_L0_WOTS_OFF by rfl') Desktop.vc_l0_wots
  · exact Eq.trans (show _ = rust_host.params.WIRE_L0_AUTH_OFF by rfl') Desktop.vc_l0_auth
  · exact Eq.trans (show _ = rust_host.params.WIRE_L1_WOTS_OFF by rfl') Desktop.vc_l1_wots
  · exact Eq.trans (show _ = rust_host.params.WIRE_L1_AUTH_OFF by rfl') Desktop.vc_l1_auth
  · exact Eq.trans (show _ = rust_host.params.WIRE_L2_WOTS_OFF by rfl') Desktop.vc_l2_wots
  · unfold release.params.WIRE_SALT_OFF release.params.SALT_LEN
    exact ok_injective ((Profile.Keeps.add ..).ret (size_add _ _ _ rfl))
end Source.Compact
