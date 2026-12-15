import Farm
open Aeneas Aeneas.Std Result
namespace Source.Desktop.Farm

variable {T U : Type} {x y : List T} {o n : Nat} {f : Nat → T}

def line (n : Nat) (f : Nat → T) : List T := List.ofFn fun i : Fin n => f i.val

@[simp] theorem line_len (n : Nat) (f : Nat → T) : (line n f).length = n := List.length_ofFn

theorem line_eq {n : Nat} {f g : Nat → T} (h : ∀ i, i < n → f i = g i) : line n f = line n g := by
  apply congrArg List.ofFn;funext i;exact h _ i.isLt

theorem line_map (n : Nat) (f : Nat → T) (g : T → U) : (line n f).map g = line n (fun i => g (f i)) := by
  rw [line,List.map_ofFn];rfl

theorem line_add (n m : Nat) (f : Nat → T) : line (n+m) f = line n f ++ line m (fun i => f (n+i)) := by
  unfold line;rw [List.ofFn_add];rfl

/-- An occupied window of array/vector/list cells. No assumption on other
    cells, including stale tails after a ping-pong step. -/
def Run (x : List T) (o n : Nat) (f : Nat → T) := ∀ i : Nat, i < n → x[o+i]? = some (f i)

theorem full (n : Nat) (f : Nat → T) : Run (line n f) 0 n f := by
  intro i hi;rw [Nat.zero_add,line,List.getElem?_ofFn,dite_eq_left hi]

theorem Run.exact (r : Run x 0 n f) (len : x.length = n) : x = line n f := by
  apply List.ext_getElem?;intro i
  by_cases h : i < n
  · have a := r i h; have b := full n f i h;rw [Nat.zero_add] at a b;exact a.trans b.symm
  · rw [List.getElem?_eq_none (by omega : x.length ≤ i),List.getElem?_eq_none (by rw [line_len];omega)]

theorem Run.extract (r : Run x o n f) : (x.drop o).take n = line n f := by
  apply List.ext_getElem?; intro i
  rw [List.getElem?_take,List.getElem?_drop,line,List.getElem?_ofFn]
  split <;> simp only [*]
  exact r i ‹_›

theorem Run.first (r : Run x 0 n f) : x.take n = line n f := by simpa only [List.drop_zero] using r.extract

theorem Run.relabel {p m : Nat} {g : Nat → T} (r : Run x o n f)
    (hoff : p = o) (hlen : m = n) (he : ∀ i, i < n → f i = g i) : Run x p m g := by
  subst p m;intro i hi;rw [r i hi,he i hi]

theorem Run.part (r : Run x o n f) (a k : Nat) (h : a+k ≤ n) : Run x (o+a) k (fun i => f (a+i)) := by
  intro i hi; rw [Nat.add_assoc];exact r _ (by omega)

theorem Run.read {cap} {a : A T cap} (r : Run a.val o n f) (i : Nat) (hi : i < n) (u : Usize)
    (hu : u.val = o+i) : Std.Array.index_usize a u = ok (f i) := by
  have e := r i hi
  rw [← hu] at e
  obtain ⟨bound,eq⟩ := List.getElem?_eq_some_iff.mp e
  rw [ix a u (by rw [← a.property];exact bound),eq]

theorem Run.zero (x : List T) (o : Nat) (f : Nat → T) : Run x o 0 f := by intro i;omega

theorem Run.join {m : Nat} (a : Run x o n f) (b : Run x (o+n) m (fun i => f (n+i))) :
    Run x o (n+m) f := by
  intro i hi
  by_cases e : i < n
  · exact a i e
  · have q := b (i-n) (by omega)
    simpa only [Nat.add_assoc,Nat.add_sub_of_le (by omega : n ≤ i)] using q

theorem placed (x : List T) (o : Nat) (y : List T) (h : o + y.length ≤ x.length) :
    x.setSlice! o y = x.take o ++ y ++ x.drop (o+y.length) := by
  simp only [List.setSlice!,Nat.min_eq_left (by omega : y.length ≤ x.length-o),List.take_length]

theorem set_inside (x y : List T) (o i : Nat) (h : o+y.length ≤ x.length) (hi : i < y.length) :
    (x.setSlice! o y)[o+i]? = y[i]? := by
  have len : (x.take o).length = o := by rw [List.length_take];omega
  rw [placed _ _ _ h,List.getElem?_append_left (by rw [List.length_append,len];omega),
    List.getElem?_append_right (by omega),len,Nat.add_sub_cancel_left]

theorem set_outside (x y : List T) (o i : Nat) (h : o+y.length ≤ x.length)
    (hi : i < o ∨ o+y.length ≤ i) : (x.setSlice! o y)[i]? = x[i]? := by
  have len : (x.take o).length = o := by rw [List.length_take];omega
  rw [placed _ _ _ h]
  rcases hi with hi|hi
  · rw [List.getElem?_append_left (by rw [List.length_append,len];omega),
      List.getElem?_append_left (by omega),List.getElem?_take,ite_eq_left hi]
  · rw [List.getElem?_append_right (by rw [List.length_append,len];omega),List.length_append,
      len,List.getElem?_drop,Nat.add_sub_of_le hi]

theorem run_set (x : List T) (o n : Nat) (f : Nat → T) (h : o+n ≤ x.length) :
    Run (x.setSlice! o (line n f)) o n f := by
  intro i hi
  rw [set_inside _ _ _ _ (by rwa [line_len]) (by rwa [line_len]),line,List.getElem?_ofFn,dite_eq_left hi]

theorem Run.keep (r : Run x o n f) (p : Nat) (y : List T) (h : p+y.length ≤ x.length)
    (sep : o+n ≤ p ∨ p+y.length ≤ o) : Run (x.setSlice! p y) o n f := by
  intro i hi; rw [set_outside _ _ _ _ h (by omega),r _ hi]

theorem front {cap} (a : A T cap) (n : Usize) (h : n.val ≤ cap.val) :
    ∃ (s : S T) (back : S T → A T cap),
    core.array.Array.index_mut (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeToUsizeSlice T))
      a ⟨n⟩ = ok (s,back) ∧ s.val.length = n.val ∧ ∀ z, (back z).val = a.val.setSlice! 0 z.val := by
  obtain ⟨⟨s,g⟩,e,_,l,b⟩ := succeeds (Std.Array.index_mut_SliceIndexRangeToUsizeSlice a ⟨n⟩
    ((UScalar.le_equiv ..).mpr h))
  exact ⟨s,g,e,l,b⟩

theorem prefixA {cap} (a : A T cap) (k : Nat) (hk : k ≤ cap.val) :
    core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice T))
      a ⟨word k⟩ = ok (part a.to_slice 0 k) := by
  have e := wval (t := .Usize) (lt_of_le_of_lt hk cap.hBounds)
  rw [leftA _ _ (by rwa [e]),e]

theorem readFront {cap} {a : A T cap} (r : Run a.val 0 n f) :
    (part a.to_slice 0 n).val = line n f := by
  rw [part_val,List.drop_zero,Std.Array.to_slice,Slice.from_val,r.first]

end Source.Desktop.Farm
#print axioms Source.Desktop.Farm.Run.keep
