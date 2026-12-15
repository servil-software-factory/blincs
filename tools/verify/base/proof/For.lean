import Layout
import Addresses
open Aeneas Aeneas.Std Result ControlFlow SlincsV2S1
namespace Source

abbrev Enum (T : Type) := core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter T)
def iter {T : Type} {n} (a : A T n) (k : Nat) : Enum T := ⟨⟨a.to_slice,k⟩, word k⟩

theorem init {T : Type} {n} (a : A T n) :
    (do
      let i ← core.slice.Slice.iter a.to_slice
      core.iter.traits.iterator.Iterator.enumerate.trait_default
        (core.iter.traits.iterator.IteratorSliceIter T) i) = ok (iter a 0) := by
  simp only [core.slice.Slice.iter, bind_ok,core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,iter, sz (i := 0) (by decide)]

theorem advance {T : Type} {n} (a : A T n) (k : Fin n.val) :
    core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorSliceIter T) (iter a k.val) =
    ok (some (word k.val,elt a k),iter a (k.val+1)) := by
  have h : k.val < a.to_slice.len.val := by simp
  have wk : (word k.val : Usize).val = k.val := wval (lt_trans k.isLt n.hBounds)
  have hs : k.val + 1 < 2^UScalarTy.Usize.numBits := lt_of_le_of_lt k.isLt n.hBounds
  simp only [core.iter.adapters.enumerate.IteratorEnumerate.next,iter,
    core.slice.iter.IteratorSliceIter.next,h, ↓reduceDIte,bind_ok,uncurry_apply_pair]
  rw [addW _ _ (by rw [wk,valLit]; exact hs),bind_ok,wk,valLit]
  congr 4
  change (a.to_slice.val[k.val]'(by simp)) = a.val[k.val]'(by simp)
  simp [Std.Array.to_slice]

theorem end_iter {T : Type} {n} (a : A T n) :
    core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorSliceIter T) (iter a n.val) =
    ok (none,iter a n.val) := by
  have h : ¬n.val < a.to_slice.len.val := by simp
  simp only [core.iter.adapters.enumerate.IteratorEnumerate.next,iter,
    core.slice.iter.IteratorSliceIter.next,h, ↓reduceDIte,bind_ok,uncurry_apply_pair]

theorem try8 (k : Nat) (h : k < 256) :
    U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from (word k) = ok (.Ok (word k)) := by
  unfold U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from
  have e : (word k : Usize).val = k := wval (small (by omega))
  rw [narrow _ (by rw [e];exact h),e]

/-- One successful write extends the established prefix of a fixed array. -/
def agrees {T : Type} {n} (k : Nat) (a b : A T n) := ∀ i : Fin n.val, i.val < k → elt a i = elt b i

theorem set_next {T : Type} {n} (i : Fin n.val) (a b : A T n) (h : agrees i.val a b) :
    ∃ a', Std.Array.update a (word i.val) (elt b i) = ok a' ∧ agrees (i.val+1) a' b := by
  let a' : A T n := .from (a.val.set i.val (elt b i)) (by simp)
  have e : (word i.val : Usize).val = i.val := wval (lt_trans i.isLt n.hBounds)
  refine ⟨a',?_,?_⟩
  · simp [Std.Array.update,a',e]
  intro j hj
  by_cases ij : i.val = j.val
  · have : i = j := Fin.ext ij; subst j
    simp [elt,a']
  · unfold elt at *
    simp only [a',Std.Array.from_val,List.getElem_set_ne ij]
    exact h j (by omega)

namespace Fors
open blincs_verify Select
abbrev Ind := A U32 16#usize
abbrev Ctrs := A U64 16#usize

def idx (x : Key) : Ind := table (fun i => word (digit x i.val))
def leafs (x : Key) : Ctrs := table (fun i => word (tForsLeaf (slot x) i.val (digit x i.val)))
def bases (x : Key) : Ctrs := table (fun i => word (tForsNode (slot x) i.val 1 0))

theorem idx_v (x : Key) (i : Fin 16) : (elt (idx x) i).val = digit x i.val := by
  rw [idx,elt_table]; have := digit_lt x i; apply wval; change _ < 2^32; omega

theorem leaf_v (x : Key) (i : Fin 16) :
    (elt (leafs x) i).val = tForsLeaf (slot x) i.val (digit x i.val) := by
  rw [leafs,elt_table]; apply wval
  have := slot_lt x; have := digit_lt x i
  have hv : 16#usize.val = 16 := rfl
  unfold tForsLeaf payForsLeaf; change _ < 2^64; omega

theorem base_v (x : Key) (i : Fin 16) :
    (elt (bases x) i).val = tForsNode (slot x) i.val 1 0 := by
  rw [bases,elt_table]; apply wval
  have hv : 16#usize.val = 16 := rfl
  have := slot_lt x; unfold tForsNode payForsNode; change _ < 2^64; omega

theorem at_step (x : Key) (i : Fin 16) (a : Ind) (b c : Ctrs)
    (ha : agrees i.val a (idx x)) (hb : agrees i.val b (leafs x)) (hc : agrees i.val c (bases x)) :
    ∃ a' b' c', verify_slice_from_x_loop0.body (word (slot x)) (iter (indices x) i.val) a b c =
      ok (cont (iter (indices x) (i.val+1),a',b',c')) ∧ agrees (i.val+1) a' (idx x) ∧
      agrees (i.val+1) b' (leafs x) ∧ agrees (i.val+1) c' (bases x) := by
  obtain ⟨a',ea,ha'⟩ := set_next (n := 16#usize) i a _ ha
  obtain ⟨b',eb,hb'⟩ := set_next (n := 16#usize) i b _ hb
  obtain ⟨c',ec,hc'⟩ := set_next (n := 16#usize) i c _ hc
  refine ⟨a',b',c',?_,ha',hb',hc'⟩
  have hi : (word i.val : U8).val = i.val := wval (show i.val < 256 by omega)
  have hj : (word (slot x) : U32).val = slot x := wval (show slot x < 2^32 by have := slot_lt x; omega)
  have hg : (elt (indices x) i).val = digit x i := indices_val x i
  have hx : core.convert.num.FromU32U16.from (elt (indices x) i) = elt (idx x) i := by
    apply UScalar.eq_of_val_eq; simp [idx_v,hg]
  have h1 : t_fors_leaf (word (slot x)) (word i.val) (elt (indices x) i) = ok (elt (leafs x) i) := by
    rw [Addresses.shared.2.2.1,(Addresses.leaf _ _ _ (by rw [hj]; exact slot_lt x)
      (by rw [hi]; exact i.isLt) (by rw [hg];exact digit_lt x i)).1,hi,hj,hg,leafs,elt_table]
  have h2 : t_fors_node (word (slot x)) (word i.val) 1#u8 0#u16 = ok (elt (bases x) i) := by
    rw [Addresses.shared.2.2.2.1,(Addresses.node _ _ _ _ (by rw [hj]; exact slot_lt x)
      (by rw [hi]; exact i.isLt) (by simp) (by simp)).1,hi,hj,valLit,valLit,bases,elt_table]
  simp only [verify_slice_from_x_loop0.body,advance (indices x) i,bind_ok,uncurry_apply_pair,
    try8 _ (show i.val < 256 by omega),core.result.Result.expect,Std.lift,hx,ea,h1,eb,h2,ec]

theorem prepared (x : Key) (rem k : Nat) (h : k+rem = 16) (a : Ind) (b c : Ctrs)
    (ha : agrees k a (idx x)) (hb : agrees k b (leafs x)) (hc : agrees k c (bases x)) :
    verify_slice_from_x_loop0 (iter (indices x) k) (word (slot x)) a b c =
      ok (idx x,leafs x,bases x) := by
  induction rem generalizing k a b c with
  | zero =>
    have e : k = 16 := by omega
    subst k
    have ea := arr_eq (fun i => ha i i.isLt)
    have eb := arr_eq (fun i => hb i i.isLt)
    have ec := arr_eq (fun i => hc i i.isLt)
    unfold verify_slice_from_x_loop0; rw [loop.eq_1]
    have f := end_iter (indices x)
    rw [valLit] at f
    simp only [verify_slice_from_x_loop0.body, f,bind_ok,uncurry_apply_pair,ea,eb,ec]
  | succ n ih =>
    obtain ⟨a',b',c',e,fa,fb,fc⟩ := at_step x ⟨k,by omega⟩ a b c ha hb hc
    unfold verify_slice_from_x_loop0; rw [loop.eq_1]
    simp only [e,bind_ok]
    exact ih (k+1) (by omega) _ _ _ fa fb fc

theorem all (x : Key) (a : Ind) (b c : Ctrs) :
    verify_slice_from_x_loop0 (iter (indices x) 0) (word (slot x)) a b c =
      ok (idx x,leafs x,bases x) :=
  prepared x 16 0 rfl a b c (by intro i; omega) (by intro i; omega) (by intro i; omega)
end Fors
end Source
#print axioms Source.Fors.all
#print axioms Source.Fors.leaf_v
#print axioms Source.Fors.base_v
