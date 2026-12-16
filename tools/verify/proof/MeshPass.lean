import MeshStack
open Aeneas Aeneas.Std Result ControlFlow rust_mesh.release
namespace Source.Compact.Mesh

set_option maxRecDepth 18000
set_option maxHeartbeats 2400000

abbrev Stack := A Leaf 11#usize
abbrev Four := A Leaf 4#usize
abbrev Roots := A Leaf 16#usize

variable [io : rust_mesh.Operations]

/-- Opening and returning each whole stack borrow leaves the signature
    unchanged except for the inner walk's explicit output. -/
theorem leaves {it : Shared Leaf} {j : U32} {x y : Signature} {e : rust_mesh.engine.HashEngine}
    {i : U8} {target b off : Usize} {s s' : Stack} {r r' : Leaf} (base : Base b)
    (run : few_time.fors_sign_compact_loop0_loop0_loop1 it j x e i target b s r off = ok (y,s',r')) :
    y.val.take 32 = x.val.take 32 := by
  unfold few_time.fors_sign_compact_loop0_loop0_loop1 at run
  refine invariant run (fun t => t.2.1.val.take 32 = x.val.take 32)
    (fun w => w.1.val.take 32 = x.val.take 32) rfl ?_
  rintro ⟨iter,w,t,root⟩ hw z body
  simp only [few_time.fors_sign_compact_loop0_loop0_loop1.body,Std.Array.to_slice_mut,
    core.slice.Slice.iter_mut,rust_cache.core.iter.traits.iterator.Iterator.enumerate.trait_default,
    Std.lift,bind_ok,Guards.finishes,Prod.exists,uncurry_apply_pair] at body
  obtain ⟨opt,_,_,step⟩ := body
  rcases opt with _ | ⟨k,node⟩ <;> simp only [uncurry_apply_pair,ok.injEq,Guards.finishes,Prod.exists] at step
  · subst z; exact hw
  obtain ⟨_,_,_,_,walk,rfl⟩ := step
  have initial : Valid ⟨⟨t.to_slice,0⟩,0#usize⟩ := by simp [Valid]
  exact (stack base initial walk).trans hw

/-- Both internal passes use arbitrary vector services on local scratch. -/
theorem quads {it : core.ops.range.Range Usize} {sk : rust_mesh.params.SecretKey} {j : U32}
    {x y : Signature} {e : rust_mesh.engine.HashEngine} {i : U8} {target b : Usize}
    {s : Stack} {r r' : Leaf} {u v : Four} (base : Base b)
    (run : few_time.fors_sign_compact_loop0_loop0 it sk j x e i target b s r u v = ok (y,r')) :
    y.val.take 32 = x.val.take 32 := by
  unfold few_time.fors_sign_compact_loop0_loop0 at run
  refine invariant run (fun t => t.2.1.val.take 32 = x.val.take 32)
    (fun w => w.1.val.take 32 = x.val.take 32) rfl ?_
  rintro ⟨iter,w,t,root,u',v'⟩ hw z body
  simp only [few_time.fors_sign_compact_loop0_loop0.body,Std.lift,bind_ok,Std.Array.to_slice_mut,
    Guards.finishes,Prod.exists,uncurry_apply_pair] at body
  obtain ⟨opt,_,_,step⟩ := body
  cases opt <;> simp only [uncurry_apply_pair,ok.injEq,Guards.finishes,Prod.exists] at step
  · subst z; exact hw
  obtain ⟨_,_, _,_, _,_, _,_, _,_, _,copies,step⟩ := step
  obtain ⟨_,_, _,_, _,_, _,_, _,_, _,_, _,_,_,walk,rfl⟩ := step
  exact (leaves base walk).trans ((raw base copies).trans hw)

omit io in
private theorem index {roots out : Roots} {i : Usize} {root : Leaf}
    (updated : Std.Array.update roots i root = ok out) : i.val < 16 := by
  by_contra tooFar
  simp [Std.Array.update,tooFar] at updated

/-- Recover the index bound from the *subsequent* root write; no
    assumptions about the sequence of outer-loop targets are needed. -/
theorem records {it : Shared U16} {sk : rust_mesh.params.SecretKey} {j : U32}
    {x y : Signature} {e : rust_mesh.engine.HashEngine} {r r' : Roots}
    (run : few_time.fors_sign_compact_loop0 it sk j x e r = ok (y,r')) :
    y.val.take 32 = x.val.take 32 := by
  have beginAt : params.WIRE_FORS_OFF = ok 32#usize :=
    Eq.trans (show _ = rust_host.params.WIRE_FORS_OFF by rfl') Desktop.vc_wire_fors
  have width : params.FORS_RECORD_LEN = ok 192#usize :=
    Eq.trans (show _ = rust_host.params.FORS_RECORD_LEN by rfl') Desktop.vc_fors_rec
  unfold few_time.fors_sign_compact_loop0 at run
  refine invariant run (fun t => t.2.1.val.take 32 = x.val.take 32)
    (fun w => w.1.val.take 32 = x.val.take 32) rfl ?_
  rintro ⟨iter,w,roots⟩ hw z body
  simp only [few_time.fors_sign_compact_loop0.body,beginAt,width,Std.lift,bind_ok,
    Guards.finishes,Prod.exists,uncurry_apply_pair] at body
  obtain ⟨opt,_,_,step⟩ := body
  rcases opt with _ | ⟨i,target⟩ <;> simp only [uncurry_apply_pair,ok.injEq,Guards.finishes,Prod.exists] at step
  · subst z; exact hw
  obtain ⟨_,_, _,_, _,_, _,_,pass, _,stored,rfl⟩ := step
  exact (quads (record (index stored)) pass).trans hw

/-- All five actual release loops, for any secret, public data, indices,
    prior output and any replies to the primitive operations. -/
theorem kept {sk : rust_mesh.params.SecretKey} {pk : rust_mesh.params.PublicKey} {j : U32}
    {indices : A U16 16#usize} {x y : Signature} {r : Leaf}
    (run : few_time.fors_sign_compact sk pk j indices x = ok (r,y)) :
    y.val.take 32 = x.val.take 32 := by
  simp only [few_time.fors_sign_compact,Std.lift,bind_ok,Guards.finishes,Prod.exists,
    uncurry_apply_pair,ok.injEq,Prod.mk.injEq] at run
  obtain ⟨_,_, _,_, _,_, _,_,pass, _,_, _,rfl⟩ := run
  exact records pass
end Source.Compact.Mesh
#print axioms Source.Compact.Mesh.kept
