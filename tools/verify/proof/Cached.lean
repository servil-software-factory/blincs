import Slot
open Aeneas Aeneas.Std Result ControlFlow rust_cache
open SlincsV2EndToEnd SlincsV2S1 SlincsV2Prob Sample Capped
namespace Source.Desktop.Lookup

abbrev E := MutEnum.E (core.slice.iter.IterMut Leaf)
abbrev Auth := A Leaf 14#usize
def it (s : S Leaf) (h : Nat) : E := ⟨⟨s,h⟩,word h⟩
def push (h : Nat) (a : Leaf) (e : E) : E := ⟨⟨e.iter.slice.setAtNat h a,e.iter.i⟩,e.count⟩

def sib (i : Nat) := if i % 2 = 0 then i+1 else i-1

theorem sibling (i : Nat) (hi : i < 2^30) :
    (word i : Usize) ^^^ 1#usize = word (sib i) := by
  apply asWord; rw [UScalar.val_xor,wval (small (by omega)),valLit,xor_one_eq]; rfl

theorem sib_lt {n i : Nat} (hi : i < 2^(n+1)) : sib i < 2^(n+1) := by
  rw [Nat.pow_succ] at hi ⊢
  unfold sib;split <;> omega

theorem step {s : S Leaf} (len : s.val.length = 14) {k : Nat} (hk : k < 14) :
    rust_cache.core.iter.adapters.enumerate.IteratorEnumerate.next
      (rust_cache.core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIteratorMutAT Leaf) (it s k) =
    ok (some (word k,s.val[k]'(by omega)), it s (k+1), fun e v =>
      match v with | some (_,a) => push k a e | none => e) := by
  have h : k < s.len.val := by simp [len,hk]
  simp only [rust_cache.core.iter.adapters.enumerate.IteratorEnumerate.next,MutEnum.next,
    it,core.slice.iter.IteratorIterMut.next,h,↓reduceDIte,bind_ok,uncurry_apply_pair]
  have hw : (word k : Usize).val = k := wval (small (by omega))
  rw [addW _ _ (small (by rw [hw,valLit];omega)),bind_ok,hw,valLit]
  congr 3; funext e v; cases v <;> rfl

theorem stop {s : S Leaf} (len : s.val.length = 14) (c : Cache) (back : E → E) (idx : Usize) :
    one_time.TopCache.auth_verified_loop.body c.nodes (it s 14) back idx = ok (done (back (it s 14))) := by
  have h : ¬14 < s.len.val := by simp [len]
  simp only [one_time.TopCache.auth_verified_loop.body,
    rust_cache.core.iter.adapters.enumerate.IteratorEnumerate.next,MutEnum.next,
    it,core.slice.iter.IteratorIterMut.next,h,↓reduceDIte,bind_ok,uncurry_apply_pair]

variable {P : Prim Msg} {k p : Seed} {c : Cache}

theorem read (hc : Heap P k p c) {h u : Nat} (hh : h ≤ 14) (hu : u < 2^(14-h)) :
    one_time.TopCache.node ⟨c.nodes⟩ (word h) (word u) =
      ok (buffer (n := 16#usize) (topNode P k p h u)) := by
  rw [one_time.TopCache.node,top_heap_slot_ok h u hh hu,bind_ok]
  exact read_node hc _ _ hh hu

/-- Every prior mutable borrow is retained in `back`. The suffix returned to
    it is exactly the remaining authentication path, including its order. -/
theorem fill (hc : Heap P k p c) (s : S Leaf) (len : s.val.length = 14)
    (n h i : Nat) (hn : h+n = 14) (hi : i < 2^n) (back : E → E) :
    ∃ e, one_time.TopCache.auth_verified_loop (it s h) back c.nodes (word i) = ok (back e) ∧
      e.iter.slice.val.length = 14 ∧ e.iter.slice.val.drop h =
        (merkleAuthFrom (P.htNode p 2 0) (tileLeaf P k p 2 0) h n i).map (buffer (n := 16#usize)) := by
  induction n generalizing h i back with
  | zero =>
    have : h = 14 := by omega
    subst h
    refine ⟨it s 14,?_,len,?_⟩
    · unfold one_time.TopCache.auth_verified_loop
      rw [loop.eq_1];simp only [stop len c,bind_ok]
    · simp only [it,merkleAuthFrom,List.map_nil,List.drop_eq_nil_of_le (by omega : s.val.length ≤ 14)]
  | succ n ih =>
    have hp : 2^(n+1) ≤ 2^14 := Nat.pow_le_pow_right (by decide) (by omega)
    have hs : sib i < 2^(14-h) := by rw [show 14-h = n+1 by omega];exact sib_lt hi
    have hi' : i/2 < 2^n := by rw [Nat.pow_succ] at hi; omega
    have hi2 : (word i : Usize) >>> 1#i32 = ok (word (i/2) : Usize) := by
      rw [shri _ _ (by decide) (by cases System.Platform.numBits_eq <;> simp [*]),
        wval (small (by omega)),Nat.shiftRight_eq_div_pow];rfl
    let a := buffer (n := 16#usize) (topNode P k p h (sib i))
    obtain ⟨e,he,l,v⟩ := ih (h+1) (i/2) (by omega) hi' (fun e => back (push h a e))
    refine ⟨push h a e,?_,by simp [push,Slice.setAtNat,l],?_⟩
    · have adv : one_time.TopCache.auth_verified_loop.body c.nodes (it s h) back (word i) =
          ok (cont (it s (h+1),fun e => back (push h a e),word (i/2))) := by
        simp only [one_time.TopCache.auth_verified_loop.body,step len (show h < 14 by omega),
          bind_ok,uncurry_apply_pair,Std.lift,sibling i (by omega),read hc (show h ≤ 14 by omega) hs,hi2]
        rfl
      unfold one_time.TopCache.auth_verified_loop
      rw [loop.eq_1];simp only [adv,bind_ok]
      exact he
    · simp only [push,Slice.setAtNat,Slice.from_val]
      rw [List.drop_eq_getElem_cons (by simp [l];omega),List.getElem_set_self,
        List.drop_set_of_lt (by omega),v,merkleAuthFrom,List.map_cons];rfl

theorem collect (hc : Heap P k p c) (a : Auth) (i : Nat) (hi : i < 2^14) :
    ∃ e, one_time.TopCache.auth_verified_loop ⟨⟨a.to_slice,0⟩,0#usize⟩ (fun e => e) c.nodes (word i) = ok e ∧
      (a.from_slice e.iter.slice).val.map bytes = l2CachedAuthG0 P p (P.prfWots k) i := by
  obtain ⟨e,he,l,v⟩ := fill hc a.to_slice (by simp) 14 0 i rfl hi id
  refine ⟨e,he,?_⟩
  rw [List.drop_zero] at v
  rw [Std.Array.from_slice_val _ _ l,v,List.map_map]
  simp only [Function.comp_def,bytes_buffer];rfl
end Source.Desktop.Lookup
#print axioms Source.Desktop.Lookup.collect
