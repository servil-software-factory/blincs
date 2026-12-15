import Advance
open Aeneas Aeneas.Std Result blincs_verify
open SlincsV2Prob.Sample SlincsV2Prob.Capped
namespace Source.Fast

/-- A contract on a single raw, batched compression call. It knows nothing of
    chains, active indices, packet schedules, WOTS, or the requested result. -/
def hash (H : Short) (p : Key) {n} (x : A U8 n) (t : Nat) : Leaf :=
  buffer (trunc H (bytes p) (bytes x).val t)

def rows (H : Short) (p : Key) {n} (xs : List (A U8 n)) (ts : List U64) :=
  List.zipWith (fun a (c : U64) => hash H p a c.val) xs ts

def ManyLaw (B : Engine) (H : Short) : Prop :=
  ∀ {n} (p : Key) (x : S (A U8 n)) (c : S U64) (d : S Leaf),
  (n.val = 16 ∨ n.val = 64) → x.val.length = c.val.length → c.val.length = d.val.length →
  x.val.length ≤ 23 → (∀ i (hi : i < c.val.length), c.val[i].val < 2^58) →
  ∃ y, B.many p x c d = ok y ∧ y.val = rows H p x.val c.val

theorem cut_len {T : Type} {n} (a : A T n) (k : Nat) (h : k ≤ n.val) :
    (part a.to_slice 0 k).val.length = k := by simp [Nat.min_eq_left h]

theorem cut_at {T : Type} {n} [NeZero n.val] (a : A T n) (k i : Nat)
    (h : i < (part a.to_slice 0 k).val.length) :
    (part a.to_slice 0 k).val[i] = get a i := by
  have he : i < n.val := by simp at h; omega
  simp only [part_val,List.drop_zero,List.getElem_take,Std.Array.to_slice,Slice.from_val,
    get,pos,dite_eq_left he,elt]

variable {H : Short} [B : Engine]

/-- A payload and counter prefix, and the full mutable writeback closure, just
    as returned from the Rust range borrow. The unused suffix is unconstrained. -/
theorem packet (law : ManyLaw B H) (p : Key) (a : Lane) (c : Ctrs) (d : Lane)
    (k : Usize) (hk : k.val ≤ 23) (hc : Bounded c k.val) :
    ∃ (s : S Leaf) (back : S Leaf → Lane) (res : S Leaf),
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Leaf)) d ⟨k⟩ = ok (s,back) ∧
    B.many p (part a.to_slice 0 k.val) (part c.to_slice 0 k.val) s = ok res ∧
    ∀ i, i < k.val → get (back res) i = hash H p (get a i) (get c i).val := by
  obtain ⟨⟨s,f⟩,e,_,hs,hf⟩ := succeeds (Std.Array.index_mut_SliceIndexRangeToUsizeSlice d ⟨k⟩
    (UScalar.le_equiv _ _ |>.mpr hk))
  change s.val.length = k.val at hs
  have ha := cut_len a k.val hk
  have ht := cut_len c k.val hk
  obtain ⟨r,rh,rv⟩ := law p (part a.to_slice 0 k.val) (part c.to_slice 0 k.val) s
    (.inl rfl) (ha.trans ht.symm) (ht.trans hs.symm) (Nat.le_trans ha.le hk)
    (by intro i hi;rw [cut_at];apply hc;omega)
  refine ⟨s,f,r,e,rh,?_⟩
  intro i hi
  have ih : i < 23#usize.val := Nat.lt_of_lt_of_le hi hk
  have hr : r.val.length = k.val := by rw [rv,rows,List.length_zipWith,ha,ht,min_self]
  have ew : (f r).val = r.val ++ d.val.drop k.val := by
    rw [hf]; simp [List.setSlice!,hr,Nat.min_eq_left hk,List.take_of_length_le (le_of_eq hr)]
  have h' : i < r.val.length := by omega
  simp only [get,pos,dite_eq_left ih,elt,ew,List.getElem_append_left h']
  simp only [rv,rows,List.getElem_zipWith,part_val,List.drop_zero,List.getElem_take,
    Std.Array.to_slice,Slice.from_val]

/-- User of a complete output array, not a subborrow. -/
def matrix {k n} (H : Short) (p : Key) (x : A (A U8 n) k) (c : A U64 k) : A Leaf k :=
  table fun i => hash H p (elt x i) (elt c i).val

theorem batch {k n} (law : ManyLaw B H) (p : Key) (x : A (A U8 n) k) (c : A U64 k) (d : A Leaf k)
    (hw : n.val = 16 ∨ n.val = 64) (hk : k.val ≤ 23) (hc : ∀ i, (elt c i).val < 2^58) :
    B.many p x.to_slice c.to_slice d.to_slice = ok (matrix H p x c).to_slice := by
  obtain ⟨r,h,hr⟩ := law p x.to_slice c.to_slice d.to_slice hw (by simp) (by simp) (by simpa using hk)
    (by intro i hi; simp only [Std.Array.val_to_slice]; exact hc ⟨i,by simpa using hi⟩)
  rw [h]; apply congrArg ok; apply Slice.ext
  simp only [hr,rows,Std.Array.to_slice,Slice.from_val,matrix,table_val]
  apply List.ext_getElem (by simp)
  intro i _ _;rw [List.getElem_zipWith,List.getElem_ofFn];rfl
end Source.Fast
#print axioms Source.Fast.packet
#print axioms Source.Fast.batch
