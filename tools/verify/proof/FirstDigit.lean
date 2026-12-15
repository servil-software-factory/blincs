import SelectDigit
open Aeneas Aeneas.Std Result ControlFlow BlincsVerifyImpl rust_digits.coding
open Source.Desktop.Farm
namespace Source.Desktop.Unrank
abbrev E := MutEnum.E (core.slice.iter.IterMut U8)
def it (s : S U8) (k : Nat) : E := ⟨⟨s,k⟩,word k⟩
def push (k : Nat) (a : U8) (e : E) : E := ⟨⟨e.iter.slice.setAtNat k a,e.iter.i⟩,e.count⟩

theorem advance {s : S U8} (len : s.val.length = 64) {k : Nat} (hk : k < 64) :
    rust_digits.core.iter.adapters.enumerate.IteratorEnumerate.next
      (rust_digits.core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIteratorMutAT U8) (it s k) =
    ok (some (word k,s.val[k]'(by omega)), it s (k+1), fun e v =>
      match v with | some (_,a) => push k a e | none => e) := by
  have h : k < s.len.val := by simp [len,hk]
  simp only [rust_digits.core.iter.adapters.enumerate.IteratorEnumerate.next,MutEnum.next,
    it,core.slice.iter.IteratorIterMut.next,h,↓reduceDIte,bind_ok,uncurry_apply_pair]
  have hw : (word k : Usize).val = k := wval (small (by omega))
  rw [addW _ _ (small (by rw [hw,valLit];omega)),bind_ok,hw,valLit]
  congr 3;funext e v;cases v <;> rfl

theorem exhausted (s : S U8) (len : s.val.length = 64) (m : U64) (back : E → E) (a : Digits) (n : Usize) :
    wots_mt_unrank_loop0.body m (it s 64) back a n = ok (done (a,back (it s 64))) := by
  have h : ¬64 < s.len.val := by simp [len]
  simp only [wots_mt_unrank_loop0.body,rust_digits.core.iter.adapters.enumerate.IteratorEnumerate.next,
    MutEnum.next,it,core.slice.iter.IteratorIterMut.next,h,↓reduceDIte,bind_ok,uncurry_apply_pair]

def first (m i : Nat) : U8 := if m.testBit i then 0#u8 else 4#u8

theorem headStep (s : S U8) (len : s.val.length = 64) (m : Nat) (hm : m < 2^64)
    (i : Nat) (hi : i < 64) (back : E → E) (a : Digits)
    (ha : a.val.take (keep m (List.range 64) i).length = (keep m (List.range 64) i).map word) :
    ∃ a', wots_mt_unrank_loop0.body (word m) (it s i) back a (word (keep m (List.range 64) i).length) =
      ok (cont (it s (i+1),fun e => back (push i (first m i) e),a',word (keep m (List.range 64) (i+1)).length)) ∧
      a'.val.take (keep m (List.range 64) (i+1)).length = (keep m (List.range 64) (i+1)).map word := by
  have idx : i < (List.range 64).length := by simp [hi]
  obtain ⟨a',put,step,_⟩ := update m i (List.range 64) idx hi a ha
  rw [List.getElem_range] at put
  obtain ⟨d,minus,plus⟩ := sizeUpdate m i (List.range 64) idx hi
  obtain ⟨u,shift,bitval,_⟩ := test m i hm hi
  refine ⟨a',?_,step⟩
  simp only [wots_mt_unrank_loop0.body,advance len hi,shift,Std.lift,bitval,trueBit,
    try8 i (by omega),core.result.Result.expect,put,minus,plus,bind_ok,uncurry_apply_pair]
  cases e : m.testBit i <;> simp only [first,e,Bool.false_eq_true,↓reduceIte,bind_ok,uncurry_apply_pair]

theorem headLoop (s : S U8) (len : s.val.length = 64) (m : Nat) (hm : m < 2^64)
    (n i : Nat) (hi : i+n = 64) (back : E → E) (a : Digits)
    (ha : a.val.take (keep m (List.range 64) i).length = (keep m (List.range 64) i).map word) :
    let xs := (partitionByMask m (List.range 64)).2
    ∃ b e, wots_mt_unrank_loop0 (it s i) back (word m) a (word (keep m (List.range 64) i).length) =
      ok (b,back e) ∧ b.val.take xs.length = xs.map word ∧ e.iter.slice.val.length = 64 ∧
      ∀ j : Nat, i ≤ j → j < 64 → e.iter.slice.val[j]? = some (first m j) := by
  intro xs
  induction n generalizing i back a with
  | zero =>
    have : i = 64 := by omega
    subst i
    refine ⟨a,it s 64,?_,?_,len,by intro;omega⟩
    · unfold wots_mt_unrank_loop0;rw [loop.eq_1];simp only [exhausted s len,bind_ok]
    · unfold keep at ha;rw [List.take_of_length_le (by simp : (List.range 64).length ≤ 64)] at ha;exact ha
  | succ n ih =>
    obtain ⟨a1,hbody,v⟩ := headStep s len m hm i (by omega) back a ha
    obtain ⟨b,e,last,u,l,ok⟩ := ih (i+1) (by omega) (fun z => back (push i (first m i) z)) a1 v
    refine ⟨b,push i (first m i) e,?_,u,?_,?_⟩
    · unfold wots_mt_unrank_loop0;rw [loop.eq_1];simp only [hbody,bind_ok];exact last
    · simp [push,Slice.setAtNat,l]
    · intro j ij hj
      by_cases eq : i = j
      · subst j;simp [push,Slice.setAtNat,l,show i < 64 by omega]
      · simpa [push,Slice.setAtNat,List.getElem?_set,eq,Ne.symm eq] using ok j (by omega) hj

theorem firstDigit (a d : Digits) (m : Nat) (hm : m < 2^64) :
    let xs := (partitionByMask m (List.range 64)).2
    ∃ b e, wots_mt_unrank_loop0 ⟨⟨d.to_slice,0⟩,0#usize⟩ (fun e => e) (word m) a 0#usize =
      ok (b,e) ∧ b.val.take xs.length = xs.map word ∧
      ∀ j : Fin 64, (elt (d.from_slice e.iter.slice) j).val =
        if j.val ∈ (partitionByMask m (List.range 64)).1 then 0 else 4 := by
  intro xs
  obtain ⟨b,e,h,q,l,r⟩ := headLoop d.to_slice (by simp) m hm 64 0 rfl id a
    (by simp [keep,partitionByMask,partitionByMask.go])
  refine ⟨b,e,h,q,?_⟩
  intro j
  obtain ⟨u,v⟩ := List.getElem?_eq_some_iff.mp (r j (by omega) j.isLt)
  simp only [firstMask m _ _ j.isLt,elt,Std.Array.from_slice_val d e.iter.slice l,v,first]
  split <;> rfl
end Source.Desktop.Unrank
#print axioms Source.Desktop.Unrank.firstDigit
