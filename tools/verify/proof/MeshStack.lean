import MeshInvariant
open Aeneas Aeneas.Std Result ControlFlow rust_mesh.release
namespace Source.Compact.Mesh

abbrev Staged := MutEnum.E (core.slice.iter.IterMut Leaf)

def Valid (it : Staged) : Prop := it.iter.slice.val.length = 11 ∧ it.iter.i = it.count.val

/-- At the moment a write is considered, the stack iterator is still
    live. Its actual position, not a promise from the caller, bounds h. -/
theorem live {it it' : Staged} {h : Usize} {a : Leaf} {back}
    (good : Valid it)
    (run : rust_cache.core.iter.adapters.enumerate.IteratorEnumerate.next
      (rust_mesh.release.core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIteratorMutAT Leaf)
      it = ok (some (h,a),it',back)) : h.val < 11 ∧ Valid it' := by
  obtain ⟨len,pos⟩ := good
  simp only [rust_cache.core.iter.adapters.enumerate.IteratorEnumerate.next,
    MutEnum.next,core.slice.iter.IteratorIterMut.next] at run
  split at run
  · rename_i u
    have bound : it.count.val < 11 := by simpa [len,pos] using u
    have fit : it.count.val + (1#usize).val < 2^UScalarTy.Usize.numBits := small (by rw [valLit];omega)
    simp only [bind_ok,uncurry_apply_pair,addW _ _ fit,ok.injEq,Prod.mk.injEq,Option.some.injEq] at run
    obtain ⟨⟨rfl,_⟩,rfl,_⟩ := run
    refine ⟨bound,len,?_⟩
    change it.iter.i + 1 = (word (it.count.val + (1#usize).val) : Usize).val
    rw [pos,wval fit,valLit]
  · simp only [bind_ok,uncurry_apply_pair,ok.injEq,Prod.mk.injEq,reduceCtorEq,false_and] at run

set_option maxRecDepth 18000
set_option maxHeartbeats 2400000

variable [io : rust_mesh.Operations]

/-- The sibling store is the only in-place change to the output array
    in the innermost loop. The pending writeback chain targets the stack. -/
theorem stack {it : Staged} {back : Staged → Staged} {j : U32} {x : Signature}
    {e : rust_mesh.engine.HashEngine} {i : U8} {target b : Usize} {root node : Leaf} {idx : Usize}
    {y : Signature} {root' it' back'} (base : Base b) (good : Valid it)
    (run : few_time.fors_sign_compact_loop0_loop0_loop1_loop0 it back j x e i target b root node idx =
      ok (y,root',it',back')) : y.val.take 32 = x.val.take 32 := by
  unfold few_time.fors_sign_compact_loop0_loop0_loop1_loop0 at run
  refine invariant run (fun t => Valid t.1 ∧ t.2.2.1.val.take 32 = x.val.take 32)
    (fun w => w.1.val.take 32 = x.val.take 32) ⟨good,rfl⟩ ?_
  rintro ⟨iter,k,w,r,n,u⟩ ⟨valid,hw⟩ z body
  simp only [few_time.fors_sign_compact_loop0_loop0_loop1_loop0.body,Std.lift,bind_ok,
    Guards.finishes,Prod.exists,uncurry_apply_pair] at body
  obtain ⟨opt,iter',f,advance,step⟩ := body
  rcases opt with _ | ⟨h,a⟩ <;> simp only [uncurry_apply_pair,ok.injEq,Guards.finishes,Prod.exists] at step
  · subst z; exact hw
  obtain ⟨bound,progress⟩ := live valid advance
  obtain ⟨w',_,store,branches⟩ := step
  have salt : w'.val.take 32 = x.val.take 32 := by
    split at store
    · simp only [Guards.finishes,Prod.exists,uncurry_apply_pair,ok.injEq,Prod.mk.injEq] at store
      obtain ⟨_,_,slice,v,_,rfl,_⟩ := store
      exact (keepsSalt slice (sibling base bound) v).trans hw
    · simp only [ok.injEq,Prod.mk.injEq] at store
      exact store.1 ▸ hw
  split at branches
  · cases ok_injective branches; exact salt
  · simp only [Guards.finishes,Prod.exists,uncurry_apply_pair] at branches
    obtain ⟨_,_,_, _,_, _,_,_, _,_, _,_, _,_, _,_, _,_, _,_, _,_,finish⟩ := branches
    split at finish <;> cases ok_injective finish <;> exact ⟨progress,salt⟩
end Source.Compact.Mesh
#print axioms Source.Compact.Mesh.stack
