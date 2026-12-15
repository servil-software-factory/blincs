import Office.Funs
import Layout
import CompareLaw
open Aeneas Aeneas.Std Result ControlFlow rust_office
namespace Source.Hardware

abbrev Four := A U8 4#usize
abbrev Pair := core.iter.adapters.zip.Zip (core.slice.iter.IterMut U32) (core.slice.iter.Iter Four)

def split (p : Key) : S Four := Views.chunks 4#usize p.to_slice

theorem eight (p : Key) : (split p).val.length = 8 := by simp [split,Views.chunks]

def cv (p : Key) : Words := .from ((split p).val.map core.num.U32.from_le_bytes)
  (by rw [List.length_map,eight];rfl)

def it (s : S U32) (p : Key) (k : Nat) : Pair := ⟨⟨s,k⟩,⟨split p,k⟩⟩
def store (k : Nat) (x : U32) (e : Pair) : Pair :=
  { e with fst := { e.fst with slice := e.fst.slice.setAtNat k x } }

theorem body (s : S U32) (p : Key) (l : s.val.length = 8) (k : Nat) (h : k < 8) (back : Pair → Pair) :
    platform.words_from_le_bytes_32_loop.body (it s p k) back =
      ok (cont (it s p (k+1),fun e => back (store k (elt (cv p) ⟨k,h⟩) e))) := by
  have h0 : k < s.len.val := by simp [l,h]
  have h1 : k < (split p).len.val := by simp [eight,h]
  simp only [platform.words_from_le_bytes_32_loop.body,it,
    rust_office.core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
    core.slice.iter.IteratorIterMut.next,core.slice.iter.IteratorSliceIter.next,h0,h1,↓reduceDIte,
    uncurry_apply_pair,bind_ok,Std.lift,Option.map_some,store,elt,cv,Std.Array.from_val,List.getElem_map]
  rfl

theorem last (s : S U32) (p : Key) (l : s.val.length = 8) (back : Pair → Pair) :
    platform.words_from_le_bytes_32_loop.body (it s p 8) back = ok (done (back (it s p 8))) := by
  have h0 : ¬ 8 < s.len.val := by simp [l]
  simp only [platform.words_from_le_bytes_32_loop.body,it,
    rust_office.core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
    core.slice.iter.IteratorIterMut.next,h0,↓reduceDIte,uncurry_apply_pair,bind_ok]

/-- The two ends advance in lockstep. Each pending backwards function must
    write the actual converted word when the mutable iterator is released. -/
theorem completed (s : S U32) (p : Key) (l : s.val.length = 8) (rem k : Nat) (h : k+rem = 8)
    (back : Pair → Pair) :
    ∃ e, platform.words_from_le_bytes_32_loop (it s p k) back = ok (back e) ∧
      e.fst.slice.val.length = 8 ∧ ∀ i : Fin 8, k ≤ i.val → e.fst.slice.val[i.val]? = some (elt (cv p) i) := by
  induction rem generalizing k back with
  | zero =>
    have : k = 8 := by omega
    subst k
    refine ⟨it s p 8,?_,l,by intro i;omega⟩
    unfold platform.words_from_le_bytes_32_loop
    rw [loop.eq_1];simp only [last _ _ l,bind_ok]
  | succ rem ih =>
    let x := elt (cv p) ⟨k,by change k < 8;omega⟩
    obtain ⟨e,he,le,post⟩ := ih (k+1) (by omega) (fun e => back (store k x e))
    refine ⟨store k x e,?_,?_,?_⟩
    · unfold platform.words_from_le_bytes_32_loop
      rw [loop.eq_1];simp only [body s p l k (by omega),bind_ok];exact he
    · simp [store,Slice.setAtNat,le]
    · intro i hi
      by_cases eq : k = i.val
      · subst k;simp [store,Slice.setAtNat,le,x,i.isLt]
      · simpa [store,Slice.setAtNat,List.getElem?_set,eq,Ne.symm eq] using post i (by omega)

theorem words (p : Key) : platform.words_from_le_bytes_32 p = ok (cv p) := by
  let init := Std.Array.repeat 8#usize 0#u32
  have read : core.slice.Slice.as_chunks 4#usize p.to_slice = ok (split p,Views.tail 4#usize p.to_slice) := by
    simp [core.slice.Slice.as_chunks,split]
  obtain ⟨e,he,l,post⟩ := completed init.to_slice p (by simp [init]) 8 0 rfl id
  have hw : init.from_slice e.fst.slice = cv p := by
    apply Std.Array.ext
    rw [Std.Array.from_slice_val _ _ l]
    apply List.ext_getElem (by simp [l])
    intro i hi _
    exact Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans (post ⟨i,by omega⟩ (Nat.zero_le _)))
  change platform.words_from_le_bytes_32_loop ⟨⟨init.to_slice,0⟩,⟨split p,0⟩⟩ (fun z => z) = ok e at he
  simp only [platform.words_from_le_bytes_32,Std.lift,Std.Array.to_slice_mut,bind_ok,uncurry_apply_pair,
    core.slice.Slice.iter_mut,read,rust_office.core.iter.traits.iterator.Iterator.zip.trait_default,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  rw [he,bind_ok]
  exact congrArg ok hw

theorem cv_le (p : Key) (i : Fin 8) :
    (elt (cv p) i).val = le ((p.val.drop (i.val*4)).take 4) := by
  simp only [elt,cv,Std.Array.from_val,List.getElem_map,fromLE32,split,Views.chunks,Slice.from_val,
    List.getElem_ofFn,Views.block,Std.Array.val_to_slice,valLit]
  rfl
end Source.Hardware
#print axioms Source.Hardware.words
#print axioms Source.Hardware.cv_le
