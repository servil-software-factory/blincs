import SaltTrace
import Rel.Mesh
import Exits.Plans
import Mesh.Funs

/-! A successful call cannot clobber the salt, even when the leaf,
    compression and folding services are arbitrary. We need neither a
    loop bound nor a termination hypothesis for this direction. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace Source.Compact.Mesh

variable {α β : Type}

section
unseal Result
private theorem admissible (p : Prop) (q : β → Prop) :
    Lean.Order.admissible (fun f : Result β => p → ∀ b, f = ok b → q b) := by
  intro c hc ih h b run
  exact ih (ok b) (Data.Coinductive.ITree.csup_ret_mem hc run) h b rfl
end

theorem invariant {body : α → Result (ControlFlow α β)} {a : α} {b : β}
    (run : loop body a = ok b) (p : α → Prop) (q : β → Prop) (start : p a)
    (step : ∀ s, p s → ∀ r, body s = ok r → match r with | cont t => p t | done y => q y) :
    q b := by
  let good (f : α → Result β) := ∀ s, p s → ∀ y, f s = ok y → q y
  have adm : Lean.Order.admissible good := Lean.Order.admissible_pi_apply _ fun s => admissible (p s) q
  refine Std.loop.fixpoint_induct body good adm ?_ a start b run
  intro f ih s hs y endStep
  obtain ⟨v,hv,next⟩ := Guards.finishes.mp endStep
  have h := step s hs v hv
  cases v with
  | cont t => exact ih t h y next
  | done u => exact (ok_injective next : u = y) ▸ h

def Base (b : Usize) : Prop := 32 ≤ b.val ∧ b.val + 192 ≤ 3104

private theorem plus {x y : Usize} (h : x.val + y.val < 2^32) :
    (Usize.wrapping_add x y).val = x.val + y.val := by
  exact (congrArg UScalar.val (ok_injective ((Profile.Keeps.add x y).ret (addW _ _ (small h))))).trans
    (wval (small h))

private theorem times {x y : Usize} (h : x.val * y.val < 2^32) :
    (Usize.wrapping_mul x y).val = x.val * y.val := by
  exact (congrArg UScalar.val (ok_injective ((Profile.Keeps.mul x y).ret (mulW _ _ (small h))))).trans
    (wval (small h))

/-- All sixteen records fit between the salt and the first WOTS layer,
    with no truncation under wrapping arithmetic. -/
theorem record {i : Usize} (index : i.val < 16) :
    Base (Usize.wrapping_add 32#usize (Usize.wrapping_mul i 192#usize)) := by
  have mul := times (x := i) (y := 192#usize) (by rw [valLit]; omega)
  unfold Base
  rw [plus (by rw [valLit,mul,valLit]; omega),mul,valLit,valLit]
  omega

theorem sibling {b h : Usize} (base : Base b) (slot : h.val < 11) :
    32 ≤ (Usize.wrapping_add b (Usize.wrapping_mul (Usize.wrapping_add 1#usize h)
      rust_mesh.release.params.N)).val := by
  obtain ⟨lo,hi⟩ := base
  have inc := plus (x := 1#usize) (y := h) (by rw [valLit]; omega)
  have mul := times (x := Usize.wrapping_add 1#usize h) (y := 16#usize)
    (by rw [inc,valLit,valLit]; omega)
  rw [rust_mesh.release.params.N,plus (by rw [mul,inc,valLit,valLit]; omega)]
  omega

open rust_mesh.release
abbrev Shared (T : Type) := MutEnum.E (core.slice.iter.Iter T)

theorem raw {iter : Shared Leaf} {x y : Signature} {target b off : Usize} (base : Base b)
    (run : few_time.fors_sign_compact_loop0_loop0_loop0 iter x target b off = ok y) :
    y.val.take 32 = x.val.take 32 := by
  unfold few_time.fors_sign_compact_loop0_loop0_loop0 at run
  refine invariant run (fun t => t.2.val.take 32 = x.val.take 32)
    (fun w => w.val.take 32 = x.val.take 32) rfl ?_
  rintro ⟨it,w⟩ hw z body
  simp only [few_time.fors_sign_compact_loop0_loop0_loop0.body,Guards.finishes,
    Prod.exists,uncurry_apply_pair,Std.lift,bind_ok] at body
  obtain ⟨opt,it',_,step⟩ := body
  rcases opt with _ | ⟨k,node⟩ <;> simp only [uncurry_apply_pair,ok.injEq] at step
  · subst z; exact hw
  · split at step
    · simp only [Guards.finishes,Prod.exists,uncurry_apply_pair,ok.injEq] at step
      obtain ⟨_,_,slice,u,_,rfl⟩ := step
      exact (keepsSalt slice base.1 u).trans hw
    · cases ok_injective step; exact hw
end Source.Compact.Mesh
#print axioms Source.Compact.Mesh.raw
