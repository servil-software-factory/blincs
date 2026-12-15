import Reduce
open Aeneas Aeneas.Std Result rust_farms
open SlincsV2EndToEnd SlincsV2Prob Sample Capped
namespace Source.Desktop.Farm
abbrev V := alloc.vec.Vec
abbrev Bank := V Leaf

variable {T : Type}

theorem vOpen (x : V T) (i n : Nat) (h : i+n ≤ x.val.length) :
    ∃ (s : S T) (f : S T → V T),
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice T) x ⟨word i,word (i+n)⟩ = ok (s,f) ∧
        s.val.length = n ∧ ∀ y, (f y).val = x.val.setSlice! i y.val := by
  have he := x.property
  rw [← UScalar.max_USize_eq,UScalar.max] at he
  have := size32
  have wi : (word i : Usize).val = i := wval (by omega)
  have we : (word (i+n) : Usize).val = i+n := wval (by omega)
  obtain ⟨⟨s,f⟩,a,_,size,b⟩ := succeeds (alloc.vec.Vec.index_mut_Range_spec x ⟨word i,word (i+n)⟩
    ((UScalar.le_equiv ..).mpr (by dsimp;rw [wi,we];omega)) (by dsimp;rw [we];exact h))
  refine ⟨s,f,a,?_,?_⟩
  · simpa only [wi,we,Nat.add_sub_cancel_left,Slice.length] using size
  · intro y;rw [b];simp only [wi,alloc.vec.Vec.setSlice!,alloc.vec.Vec.val,Slice.setSlice!_val]

theorem vRead (x : V T) (i n : Nat) (h : i+n ≤ x.val.length) :
    ∃ s, alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice T) x ⟨word i,word (i+n)⟩ = ok s ∧
        s.val = (x.val.drop i).take n := by
  have he := x.property
  rw [← UScalar.max_USize_eq,UScalar.max] at he
  have := size32
  have wi : (word i : Usize).val = i := wval (by omega)
  have we : (word (i+n) : Usize).val = i+n := wval (by omega)
  obtain ⟨s,a,e,_⟩ := succeeds (alloc.vec.Vec.index_Range_spec x ⟨word i,word (i+n)⟩
    ((UScalar.le_equiv ..).mpr (by dsimp;rw [wi,we];omega)) (by dsimp;rw [we];exact h))
  exact ⟨s,a,by simpa only [List.slice,wi,we,Nat.add_sub_cancel_left] using e⟩

theorem vFront (x : V T) (n : Nat) (h : n ≤ x.val.length) :
    ∃ (s : S T) (f : S T → V T),
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice T) x ⟨word n⟩ = ok (s,f) ∧
        s.val.length = n ∧ ∀ y, (f y).val = x.val.setSlice! 0 y.val := by
  have he := x.property
  rw [← UScalar.max_USize_eq,UScalar.max] at he
  have := size32
  have we : (word n : Usize).val = n := wval (by omega)
  obtain ⟨⟨s,f⟩,a,_,size,b⟩ := succeeds (alloc.vec.Vec.index_mut_RangeTo_spec x ⟨word n⟩
    (by dsimp;rw [we];exact h))
  exact ⟨s,f,a,size.trans we,b⟩

theorem vTake (x : V T) (n : Nat) (h : n ≤ x.val.length) :
    ∃ s, alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice T) x ⟨word n⟩ = ok s ∧
        s.val = x.val.take n := by
  have he := x.property
  rw [← UScalar.max_USize_eq,UScalar.max] at he
  have := size32
  have we : (word n : Usize).val = n := wval (by omega)
  obtain ⟨s,a,e,_⟩ := succeeds (alloc.vec.Vec.index_RangeTo_spec x ⟨word n⟩ (by dsimp;rw [we];exact h))
  exact ⟨s,a,by simpa only [List.slice,we,valLit,Nat.sub_zero,List.drop_zero] using e⟩

theorem vBack {x : V T} {f : S T → V T} {n : Nat} (h : n ≤ x.val.length)
    (back : ∀ y, (f y).val = x.val.setSlice! 0 y.val) (s : S T) (l : s.val.length = n) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice T) (f s) ⟨word n⟩ = ok s := by
  obtain ⟨y,a,e⟩ := vTake (f s) n (by rw [back,List.length_setSlice!];exact h)
  rw [a]; apply congrArg ok;apply Slice.ext
  rw [e,back,placed _ _ _ (by omega),List.take_zero,List.nil_append,List.take_left' l]

theorem copyCells (x y : S Leaf) (len : x.val.length = y.val.length) :
    core.slice.Slice.copy_from_slice (Std.Array.Insts.CoreMarkerCopy 16#usize core.marker.CopyU8) x y = ok y := by
  simp only [core.slice.Slice.copy_from_slice,sameLen x y len,↓reduceIte]

theorem unwrap (s : S T) : alloc.vec.Vec.deref ⟨s⟩ = s := by
  apply Slice.ext;rw [alloc.vec.Vec.deref,Slice.from_val];rfl

/-- On the value model of vectors, `vec![[0u8;16];len]` terminates for every
    representable length. The allocator is not modelled by this theorem. -/
theorem allocate (len : Usize) : ∃ v : Bank,
    alloc.vec.from_elem_global (core.clone.CloneArray 16#usize core.clone.CloneU8)
      (Std.Array.repeat 16#usize 0#u8) len = ok v ∧ v.val.length = len.val := by
  have h : (core.clone.CloneArray 16#usize core.clone.CloneU8).clone (Std.Array.repeat 16#usize 0#u8) =
      ok (Std.Array.repeat 16#usize 0#u8) := by
    obtain ⟨a,e,eq⟩ := succeeds (core.array.CloneArray.clone_spec core.clone.CloneU8
      (Std.Array.repeat 16#usize 0#u8) (by intros;simp))
    rw [← eq] at e;exact e
  obtain ⟨v,e,_,l⟩ := succeeds (alloc.vec.from_elem_global_spec _ _ len h)
  exact ⟨v,e,l⟩

theorem slot (h i : Nat) (hh : h ≤ 14) (hi : i < 2^(14-h)) :
    params.top_heap_slot (word h) (word i) = ok (word (2^(14-h)+i)) := by
  rw [show params.top_heap_slot = rust_cache.params.top_heap_slot by rfl']
  exact Lookup.top_heap_slot_ok h i hh hi

theorem times (i : Nat) (n : Usize) (bound : i < 2^32) (h : i*n.val < 2^32) :
    (word i : Usize) * n = ok (word (i*n.val) : Usize) := by
  rw [mulW _ _ (by rw [wval (small bound)];exact small h),wval (small bound)]

theorem bump (i : Nat) (n : Usize) (h : i+n.val < 2^32) :
    (word i : Usize) + n = ok (word (i+n.val) : Usize) := by
  rw [addW _ _ (by rw [wval (small (by omega))];exact small h),wval (small (by omega))]

theorem try16 (x : Nat) (hx : x < 2^16) :
    U16.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from (word x) = ok (.Ok (word x)) := by
  have e : (word x : Usize).val = x := wval (small (by omega))
  rw [U16.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from,narrow _ (by rw [e];exact hx),e]
end Source.Desktop.Farm
#print axioms Source.Desktop.Farm.allocate
