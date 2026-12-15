import Partitions
open Aeneas Aeneas.Std Result ControlFlow BlincsVerifyImpl
namespace Source.Desktop.Unrank
theorem take_next_lt {n : Usize} (a : A U8 n) (k rem : Nat)
    (hk : k < n.val) (hrem : 0 < rem) (hrem_lt : rem < 2^32) :
    core.iter.adapters.take.IteratorTake.next
      (core.iter.traits.iterator.IteratorEnumerate (core.iter.traits.iterator.IteratorSliceIter U8))
      { iter := iter a k, n := word rem } =
    ok (some (word k, elt a ⟨k, hk⟩), { iter := iter a (k + 1), n := word (rem - 1) }) := by
  have wr : (word rem : Usize).val = rem := wval (small hrem_lt)
  have hne : (word rem : Usize).val ≠ 0 := by omega
  have hsub : (word rem : Usize) - 1#usize = ok (word (rem - 1) : Usize) := by
    rw [subW _ _ (by rw [wr, valLit]; omega), wr, valLit]
  simp only [core.iter.adapters.take.IteratorTake.next, hne, ↓reduceIte, hsub, bind_ok,
    advance a ⟨k, hk⟩, uncurry_apply_pair]

theorem take_next_end {n : Usize} (a : A U8 n) (k : Nat) :
    core.iter.adapters.take.IteratorTake.next
      (core.iter.traits.iterator.IteratorEnumerate (core.iter.traits.iterator.IteratorSliceIter U8))
      { iter := iter a k, n := word 0 } =
    ok (none, { iter := iter a k, n := word 0 }) := by
  have w0 : (word 0 : Usize).val = 0 := wval (small (by decide))
  simp only [core.iter.adapters.take.IteratorTake.next, w0, ↓reduceIte]

theorem mask_bit_eq (pm i : Nat) (hpm : pm < 2^64) (hi : i < 64) :
    ∃ i1 : U64, (word pm : U64) >>> (word i : Usize) = ok i1 ∧
      (i1 &&& 1#u64) = if pm.testBit i then 1#u64 else 0#u64 := by
  have wi : (word i : Usize).val = i := wval (small (by omega))
  have wp : (word pm : U64).val = pm := wval (show pm < 2^64 by omega)
  refine ⟨word (pm >>> i), ?_, ?_⟩
  · rw [shr _ _ (by rw [wi]; exact hi), wp, wi]
  · apply UScalar.eq_of_val_eq
    have hlt : pm >>> i < 2^64 := Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) hpm
    change (word (pm >>> i) : U64).val &&& (1#u64 : U64).val = _
    rw [wval (show pm >>> i < 2^64 by omega), valLit, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
    have htb : pm.testBit i = decide (pm / 2^i % 2 = 1) := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
      cases Nat.mod_two_eq_zero_or_one (pm / 2^i) with
      | inl h => rw [h]; rfl
      | inr h => rw [h]; rfl
    rw [htb]
    cases Nat.mod_two_eq_zero_or_one (pm / 2^i) with
    | inl h => rw [h]; rfl
    | inr h => rw [h]; rfl

theorem update_prefix {n : Usize} (a : A U8 n) (pos : Nat) (v : U8)
    (hpos : pos < n.val) :
    ∃ a', Std.Array.update a (word pos) v = ok a' ∧
      a'.val.take pos = a.val.take pos ∧
      a'.val.take (pos + 1) = a.val.take pos ++ [v] := by
  have wp : (word pos : Usize).val = pos := wval (lt_trans hpos n.hBounds)
  have hlen : pos < a.val.length := by rw [a.property]; exact hpos
  let a' : A U8 n := .from (a.val.set pos v) (by simp)
  refine ⟨a', by simp [Std.Array.update, a', wp, hpos], ?_, ?_⟩
  · apply List.ext_getElem (by simp [a', a.property])
    intro j hj1 hj2
    simp only [a', Std.Array.from_val, List.getElem_take]
    have hne : pos ≠ j := by simp only [List.length_take, a', Std.Array.from_val, List.length_set, a.property] at hj1; omega
    exact List.getElem_set_ne hne _
  · apply List.ext_getElem (by simp [a', a.property]; omega)
    intro j hj1 hj2
    have hj_lt : j < pos + 1 := by
      simp only [List.length_take, a', Std.Array.from_val, List.length_set, a.property] at hj1; omega
    simp only [a', Std.Array.from_val, List.getElem_take]
    by_cases hjp : j < pos
    · rw [List.getElem_set_ne (by omega), List.getElem_append_left (by simp [a.property]; omega),
          List.getElem_take]
    · have hjeq : j = pos := by omega
      subst hjeq
      rw [List.getElem_set_self, List.getElem_append_right (by simp [a.property])]
      simp

theorem partition_take_le (pm : Nat) (xs : List Nat) (k : Nat) :
    (partitionByMask pm (xs.take k)).1.length ≤ (partitionByMask pm xs).1.length ∧
    (partitionByMask pm (xs.take k)).2.length ≤ (partitionByMask pm xs).2.length := by
  have h := partitionByMask_go_append pm 0 (xs.take k) (xs.drop k)
  rw [List.take_append_drop] at h
  have h1 := congrArg (fun p => p.1.length) h
  have h2 := congrArg (fun p => p.2.length) h
  simp only [List.length_append] at h1 h2
  change (partitionByMask.go pm 0 xs).1.length = _ at h1
  change (partitionByMask.go pm 0 xs).2.length = _ at h2
  exact ⟨by unfold partitionByMask; omega, by unfold partitionByMask; omega⟩

theorem partition_take_succ (pm : Nat) (xs : List Nat) (k : Nat) (hk : k < xs.length) :
    partitionByMask pm (xs.take (k + 1)) =
      let (p, r) := partitionByMask pm (xs.take k)
      if pm.testBit k then (p ++ [xs[k]], r) else (p, r ++ [xs[k]]) := by
  rw [List.take_succ_eq_append_getElem hk]
  unfold partitionByMask
  rw [partitionByMask_go_append]
  have hlen : (xs.take k).length = k := List.length_take_of_le (by omega)
  rw [Nat.zero_add, hlen]
  simp only [partitionByMask.go]
  cases pm.testBit k <;> simp

end Source.Desktop.Unrank
