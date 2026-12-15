import Coordinates
open Aeneas Aeneas.Std Result SlincsV2EndToEnd SlincsV2Prob.Sample
namespace Source

/- Guarded equations for Aeneas library operations. `part` is just a list
   view. The actual indexing operations have to prove both inequalities. -/
def part {T : Type} (s : S T) (i k : Nat) : S T :=
  .from ((s.val.drop i).take k) (by
    have := s.property; simp only [List.length_take,List.length_drop]; omega)

@[simp] theorem part_val {T : Type} (s : S T) (i k : Nat) :
    (part s i k).val = (s.val.drop i).take k := by simp [part]

theorem range {T : Type} (s : S T) (a b : Usize) (h : a.val ≤ b.val) (hb : b.val ≤ s.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice T) s ⟨a,b⟩ =
      ok (part s a.val (b.val-a.val)) := by
  rw [Slice.index_SliceIndexRangeUsizeSliceInst]
  simp only [core.slice.index.SliceIndexRangeUsizeSlice.index,UScalar.le_equiv,h,hb,Slice.length,
    and_self,↓reduceIte, List.slice,part]

theorem sectionA {T : Type} {n} (x : A T n) (a b : Usize) (h : a.val ≤ b.val) (hb : b.val ≤ n.val) :
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice T)) x ⟨a,b⟩ =
      ok (part x.to_slice a.val (b.val-a.val)) :=
  range _ _ _ h (by simp [hb])

theorem leftA {T : Type} {n} (x : A T n) (a : Usize) (h : a.val ≤ n.val) :
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice T)) x ⟨a⟩ = ok (part x.to_slice 0 a.val) := by
  simp [core.slice.index.SliceIndexRangeToUsizeSlice.index,Slice.length,h,part,List.slice]

theorem rightA {T : Type} {n} (x : A T n) (a : Usize) (h : a.val ≤ n.val) :
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice T)) x ⟨a⟩ =
      ok (part x.to_slice a.val (n.val-a.val)) := by
  simp [core.slice.index.SliceIndexRangeFromUsizeSlice.index,Slice.length,h]
  apply Slice.ext; rw [part_val,List.take_of_length_le (by simp)]
  simp [Slice.drop]

theorem cp (s r : S U8) (h : s.val.length = r.val.length) :
    core.slice.Slice.copy_from_slice core.marker.CopyU8 s r = ok r := by
  have e : s.len = r.len := UScalar.eq_of_val_eq (by simp [h])
  simp only [core.slice.Slice.copy_from_slice,e, ↓reduceIte]

theorem restore {T : Type} {n} (a : A T n) (s : S T) (b : A T n) (h : s.val = b.val) :
    a.from_slice s = b := by
  apply Std.Array.ext
  rw [Std.Array.from_slice_val _ _ (by rw [h,b.property]),h]

def takeBuf {n} (x : A U8 n) (i : Nat) (k : Usize) (h : i+k.val ≤ n.val) : A U8 k :=
  .from ((x.val.drop i).take k.val) (by simp only [List.length_take,List.length_drop,x.property]; omega)

@[simp] theorem take_val {n} (x : A U8 n) (i k) h :
    (takeBuf x i k h).val = (x.val.drop i).take k.val := by simp [takeBuf]

theorem take_bytes {n} (x : A U8 n) (i k) h :
    bytes (takeBuf x i k h) = sliceBytes (bytes x).val i k.val (by rw [(bytes x).property]; exact h) := by
  apply Subtype.ext; simp [sliceBytes,List.map_take,List.map_drop]

def vk0 (k : Public) := takeBuf k 0 32#usize (by simp)
def vk1 (k : Public) := takeBuf k 32 16#usize (by simp)
def salt32 (sig : Signature) := takeBuf sig 0 32#usize (by simp)
def low16 (k : Key) := takeBuf k 0 16#usize (by simp)

theorem low_eq (k : Key) : bytes (low16 k) = (halves (bytes k)).1 := by
  apply Subtype.ext; simp [low16,halves,List.map_take]

theorem decode_pk (k : Public) :
    concreteDecVK (bytes k).val = some (bytes (vk0 k), bytes (vk1 k)) := by
  have h : (bytes k).val.length = 48 := (bytes k).property
  unfold concreteDecVK vk0 vk1
  rw [dite_eq_left h,take_bytes,take_bytes]; rfl

theorem split_pk (pk : blincs_verify.SignetId) :
    pk.split = ok (vk0 pk.bytes, vk1 pk.bytes) := by
  simp (disch := simp) only [blincs_verify.SignetId.split,blincs_verify.KEY_LEN,
    Std.lift,Std.Array.to_slice_mut,bind_ok,uncurry_apply_pair,leftA,rightA,valLit,cp]
  apply congrArg ok; apply Prod.ext
  · apply restore; simp [vk0]
  · apply restore; simp [vk1]

theorem write {n} (x : A U8 n) (a b : Usize) (h : a.val ≤ b.val) (hb : b.val ≤ n.val) :
    ∃ (s : S U8) (back : S U8 → A U8 n),
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice U8)) x ⟨a,b⟩ = ok (s,back) ∧
      s.val.length = b.val-a.val ∧ ∀ y, (back y).val = x.val.setSlice! a.val y.val := by
  obtain ⟨⟨s,f⟩,e,_,hs,hf⟩ := succeeds (Std.Array.index_mut_SliceIndexRangeUsizeSlice.step x ⟨a,b⟩
    (UScalar.le_equiv _ _ |>.mpr h) (UScalar.le_equiv _ _ |>.mpr hb))
  exact ⟨s,f,e,hs,hf⟩

theorem write0 {n} (x : A U8 n) (b : Usize) (hb : b.val ≤ n.val) :
    ∃ (s : S U8) (back : S U8 → A U8 n),
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U8)) x ⟨b⟩ = ok (s,back) ∧
      s.val.length = b.val ∧ ∀ y, (back y).val = x.val.setSlice! 0 y.val := by
  obtain ⟨⟨s,f⟩,e,_,hs,hf⟩ := succeeds (Std.Array.index_mut_SliceIndexRangeToUsizeSlice x ⟨b⟩
    (UScalar.le_equiv _ _ |>.mpr hb))
  exact ⟨s,f,e,hs,hf⟩
end Source
