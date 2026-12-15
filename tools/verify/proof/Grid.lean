import VectorLaw
open Aeneas Aeneas.Std Result
namespace Source.Desktop.Farm
variable {T : Type} {x y : List T} {o n : Nat}

def grid (n : Nat) (f : Nat → Nat → T) (i : Nat) := f (i/n) (i%n)

theorem cell {j : Nat} (f : Nat → Nat → T) (i : Nat) (hj : j < n) :
    grid n f (i*n+j) = f i j := by
  unfold grid
  rw [Nat.mul_comm i n,Nat.mul_add_div (by omega),Nat.div_eq_of_lt hj,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt hj]

theorem inside {i j m : Nat} (hi : i < m) (hj : j < n) : i*n+j < m*n := by
  have e := Nat.mul_le_mul_right n hi
  rw [Nat.succ_mul] at e;omega

theorem gridRun {m : Nat} {f : Nat → Nat → T} (r : Run x 0 (m*n) (grid n f)) {i : Nat} (hi : i < m) :
    Run x (i*n) n (f i) := by
  intro j hj
  have e := r (i*n+j) (inside hi hj)
  rwa [Nat.zero_add,cell _ _ hj] at e

theorem rows {m : Nat} {f : Nat → Nat → T} (hn : 0 < n)
    (r : ∀ i, i < m → Run x (i*n) n (f i)) : Run x 0 (m*n) (grid n f) := by
  intro j hj
  have eq := r (j/n) ((Nat.div_lt_iff_lt_mul hn).mpr hj) (j%n) (Nat.mod_lt _ hn)
  rw [Nat.mul_comm,Nat.div_add_mod] at eq
  rw [Nat.zero_add]; exact eq

/-- List-level equality on precisely the range backing one wire component. -/
def Segment (x : List T) (o : Nat) (y : List T) := (x.drop o).take y.length = y

theorem piece (x y : List T) (o : Nat) (h : o+y.length ≤ x.length) : Segment (x.setSlice! o y) o y := by
  unfold Segment
  apply List.ext_getElem?;intro i
  rw [List.getElem?_take,List.getElem?_drop]
  split
  · exact set_inside x y o i h ‹_›
  · exact (List.getElem?_eq_none (by omega : y.length ≤ i)).symm

theorem Segment.preserve (a : Segment x o y) (s : List T) (p : Nat) (h : p+s.length ≤ x.length)
    (disj : o+y.length ≤ p ∨ p+s.length ≤ o) : Segment (x.setSlice! p s) o y := by
  unfold Segment at a ⊢
  refine Eq.trans ?_ a
  apply List.ext_getElem?; intro i
  rw [List.getElem?_take,List.getElem?_take,List.getElem?_drop,List.getElem?_drop]
  split
  · exact set_outside x s p _ h (by omega)
  · rfl

theorem Segment.atIndex (a : Segment x o y) (i : Nat) (hi : i < y.length) : x[o+i]? = y[i]? := by
  have e := congrArg (fun z => z[i]?) a
  simpa only [List.getElem?_take,List.getElem?_drop,ite_eq_left hi] using e

theorem separated (x : List T) (o d n : Nat) (f : Nat → List T) (length : ∀ i, i < n → (f i).length = d)
    (per : ∀ i, i < n → Segment x (o+i*d) (f i)) :
    (x.drop o).take (n*d) = (line n f).flatten := by
  induction n with
  | zero => simp [line]
  | succ n ih =>
    have first := ih (fun i hi => length i (by omega)) (fun i hi => per i (by omega))
    have a := per n (by omega);unfold Segment at a;rw [length n (by omega)] at a
    rw [Nat.succ_mul,List.take_add,first,List.drop_drop,a,line_add,List.flatten_append]
    have k : line 1 (fun i => f (n+i)) = [f n] := by simp [line]
    rw [k,List.flatten_cons,List.flatten_nil,List.append_nil]

theorem rangeWrite {cap : Usize} [Inhabited T] (a : A T cap) (o n : Nat) (h : o+n ≤ cap.val) :
    ∃ (s : S T) (back : S T → A T cap),
      core.array.Array.index_mut (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice T))
        a ⟨word o,word (o+n)⟩ = ok (s,back) ∧
      s.val.length = n ∧ ∀ z, (back z).val = a.val.setSlice! o z.val := by
  have e := cap.hBounds
  have wi : (word o : Usize).val = o := wval (by omega)
  have we : (word (o+n) : Usize).val = o+n := wval (by omega)
  obtain ⟨⟨s,f⟩,a,_,l,b⟩ := succeeds (Std.Array.index_mut_SliceIndexRangeUsizeSlice.step a
    ⟨word o,word (o+n)⟩ ((UScalar.le_equiv ..).mpr (by dsimp;rw [wi,we];omega))
    ((UScalar.le_equiv ..).mpr (by dsimp;rw [we];exact h)))
  exact ⟨s,f,a,by simpa only [wi,we,Nat.add_sub_cancel_left,Slice.length] using l,by simpa only [wi] using b⟩

theorem rangeRead {cap : Usize} (x : A T cap) (o n : Nat) (h : o+n ≤ cap.val) :
    core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeUsizeSlice T))
        x ⟨word o,word (o+n)⟩ = ok (part x.to_slice o n) := by
  have e := cap.hBounds
  have wi : (word o : Usize).val = o := wval (by omega)
  have we : (word (o+n) : Usize).val = o+n := wval (by omega)
  rw [sectionA _ _ _ (by rw [wi,we];omega) (by rwa [we]),wi,we,Nat.add_sub_cancel_left]
end Source.Desktop.Farm
