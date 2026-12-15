import PlainFirst
open Aeneas Aeneas.Std Result ControlFlow rust_active
open Source.Desktop.Unrank
namespace Source.Const

abbrev A42 := A U8 42#usize
abbrev A49 := A U8 49#usize
abbrev A28 := A U8 28#usize
abbrev A15 := A U8 15#usize

/-- One fallible partition step. Its result depends only on the enumerated
    element and position, not on padding past the end of `take(41)`. -/
def splitSlot (pm : U64) (i : Usize) (ch : U8) (a : A28) (b : A15) (p n : Usize) :
    Result (A28 × A15 × Usize × Usize) := do
  let i1 ← pm >>> i
  let i2 ← lift (i1 &&& 1#u64)
  let bit ← lift (core.convert.num.FromUsizeBool.from (i2 != 0#u64))
  let w ← Std.Array.update b p ch
  let p1 ← p + bit
  let v ← Std.Array.update a n ch
  let d ← 1#usize - bit
  let n1 ← n + d
  ok (v,w,p1,n1)

theorem splitNext {cap} (x : A U8 cap) (i r : Nat) (hi : i < cap.val) (hr : r < 41) (pm : U64)
    (a : A28) (b : A15) (p n : Usize) :
    wots_mt_unrank_active_loop1 ⟨iter x i, word (r+1)⟩ pm a b p n =
    (do let (v,w,j,k) ← splitSlot pm (word i) (elt x ⟨i,hi⟩) a b p n
        wots_mt_unrank_active_loop1 ⟨iter x (i+1), word r⟩ pm v w j k) := by
  unfold wots_mt_unrank_active_loop1
  rw [loop.eq_1]
  simp only [wots_mt_unrank_active_loop1.body,take_next_lt x i (r+1) hi (by omega) (by omega),
    splitSlot,Std.bind_assoc,bind_ok,uncurry_apply_pair,Nat.add_sub_cancel]

theorem same41 (x : A49) (y : A42) (e : x.val.take 41 = y.val.take 41)
    (r i : Nat) (h : i+r = 41) (pm : U64) (a : A28) (b : A15) (p n : Usize) :
    wots_mt_unrank_active_loop1 ⟨iter x i,word r⟩ pm a b p n =
      wots_mt_unrank_active_loop1 ⟨iter y i,word r⟩ pm a b p n := by
  induction r generalizing i a b p n with
  | zero =>
    unfold wots_mt_unrank_active_loop1
    conv_lhs => rw [loop.eq_1]
    conv_rhs => rw [loop.eq_1]
    simp only [wots_mt_unrank_active_loop1.body,take_next_end,bind_ok,uncurry_apply_pair]
  | succ r ih =>
    have hi : i < 41 := by omega
    have he : elt x ⟨i,by rw [valLit];omega⟩ = elt y ⟨i,by rw [valLit];omega⟩ := by
      have f := congrArg (fun l => l[i]?) e
      simp only [List.getElem?_take,ite_eq_left hi,List.getElem?_eq_getElem
        (by rw [x.property,valLit];omega : i < x.val.length),List.getElem?_eq_getElem
        (by rw [y.property,valLit];omega : i < y.val.length)] at f
      exact Option.some.inj f
    rw [splitNext x _ _ (by rw [valLit];omega) (by omega),
        splitNext y _ _ (by rw [valLit];omega) (by omega),he]
    simp only [ih (i+1) (by omega)]

/-- Shared tail also covers p1,p2,p3,p4 count asserts and all four copies. -/
theorem common (x : A49) (y : A42) (e : x.val.take 41 = y.val.take 41) (u v w : U64) :
    shared u v w 41#usize x.to_slice = shared u v w 41#usize y.to_slice := by
  have s := same41 x y e 41 0 rfl u
  rw [sz (i := 41) (by decide)] at s
  simp only [shared,Std.lift,core.slice.Slice.iter,enumerate,
    core.iter.traits.iterator.Iterator.take.trait_default,
    core.iter.traits.iterator.Iterator.take.default,bind_ok,s]
end Source.Const
#print axioms Source.Const.common
