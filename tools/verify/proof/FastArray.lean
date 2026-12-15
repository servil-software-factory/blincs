import Security
import Wave.Funs

/- Lemmas about the actual Aeneas primitives in the fast verifier. Each effect
   equation is a successful return, not a partial-correctness implication. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace Source.Fast
abbrev Rng := core.ops.range.Range Usize
def spanR (k n : Nat) : Rng := ⟨word k, word n⟩

theorem next (k n : Nat) (hk : k < n) (hn : n < 2^32) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize (spanR k n) =
      ok (some (word k), spanR (k+1) n) := by
  have wk : (word k : Usize).val = k := wval (small (by omega))
  have wn : (word n : Usize).val = n := wval (small (by omega))
  have hlt : core.cmp.impls.PartialOrdUsize.lt (word k) (word n) = true := by
    change decide ((word k : Usize) < word n) = true
    rw [decide_eq_true_iff, UScalar.lt_equiv, wk, wn]; exact hk
  have hsum : k + 1 ≤ UScalar.max .Usize := by
    rw [UScalar.max]; have := small (show k + 1 < 2^32 by omega); omega
  simp only [spanR,core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
    core.iter.range.UScalarStep, core.cmp.PartialOrdUsize, core.clone.CloneUsize,
    core.iter.range.UScalarStep.forward_checked, liftFun2, liftFun1, hlt, ↓reduceIte, bind_ok]
  simp only [core.clone.impls.CloneUsize.clone, wk, valLit, hsum, ↓reduceDIte, bind_ok]
  congr 3
  exact UScalar.eq_of_val_eq (by rw [UScalar.ofNatCore_val_eq, wval (small (by omega))])

theorem stop (n : Nat) : core.iter.range.IteratorRange.next core.iter.range.StepUsize
    (spanR n n) = ok (none, spanR n n) := by
  have hlt : core.cmp.impls.PartialOrdUsize.lt (word n) (word n) = false := by
    change decide ((word n : Usize) < word n) = false
    rw [decide_eq_false_iff_not, UScalar.lt_equiv]; omega
  simp only [spanR,core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
    core.iter.range.UScalarStep, core.cmp.PartialOrdUsize, liftFun2, hlt, Bool.false_eq_true, ↓reduceIte, bind_ok]

/-- A finite proof of total execution of an extracted Rust for-loop, including
    exhaustion of the iterator. -/
theorem counted {σ β : Type} (body : σ → Result (ControlFlow σ β)) (x : Nat → σ) (n : Nat) (z : β)
    (advance : ∀ i, i < n → body (x i) = ok (cont (x (i+1))))
    (finish : body (x n) = ok (done z)) : loop body (x 0) = ok z := by
  suffices ∀ r k : Nat, k + r = n → loop body (x k) = ok z from this n 0 (by omega)
  intro r
  induction r with
  | zero =>
    intro k h
    have : k = n := by omega
    subst k
    rw [loop.eq_1,finish,bind_ok]
  | succ r ih =>
    intro k h
    rw [loop.eq_1, advance k (by omega), bind_ok]
    exact ih (k+1) (by omega)

theorem plus (a : Usize) (k : Nat) (h : a.val + k < 2^32) :
    a + (word k : Usize) = ok (word (a.val+k) : Usize) := by
  have e : (word k : Usize).val = k := wval (small (by omega))
  rw [addW _ _ (by rw [e]; exact small h),e]

-- Total mathematical lookup; the reduction to the actual Rust read always
-- proves i < n first. The fallback is never used by a translated array read.
variable {T : Type} {n : Usize}
def pos (m : Nat) [NeZero m] (k : Nat) : Fin m :=
  if h : k < m then ⟨k,h⟩ else ⟨0,Nat.pos_of_ne_zero (NeZero.ne m)⟩

theorem pos_fin {m} [NeZero m] (i : Fin m) : pos m i.val = i := by simp [pos,i.isLt]

def get [NeZero n.val] (a : A T n) (k : Nat) := elt a (pos n.val k)

theorem read [NeZero n.val] (a : A T n) (k : Nat) (h : k < n.val) :
    Std.Array.index_usize a (word k) = ok (get a k) := by
  unfold get
  apply read_elt
  rw [wval (lt_trans h n.hBounds)];simp [pos,h]

theorem readS [NeZero n.val] (a : A T n) (k : Usize) (h : k.val < n.val) :
    Slice.index_usize a.to_slice k = ok (get a k.val) := by
  simp [Slice.index_usize,get,elt,pos,h]

def put (a : A T n) (i : Nat) (value : T) : A T n :=
  table fun j => if j.val = i then value else elt a j

theorem put_eq (a : A T n) (i : Usize) (v : T) (hi : i.val < n.val) :
    Std.Array.update a i v = ok (put a i.val v) := by
  have e : put a i.val v = Std.Array.from (n:=n) (a.val.set i.val v) (by simp) := by
    apply arr_eq; intro j
    rw [put,elt_table]; unfold elt
    by_cases eq : j.val = i.val
    · simp [eq]
    · simp only [eq,ite_false,Std.Array.from_val,List.getElem_set_ne (Ne.symm eq)]
  rw [e];simp [Std.Array.update,hi]

theorem put_nat (a : A T n) (i : Nat) (v : T) (hi : i < n.val) :
    Std.Array.update a (word i) v = ok (put a i v) := by
  have e : (word i : Usize).val = i := wval (lt_trans hi n.hBounds)
  rw [put_eq _ _ _ (by rwa [e]), e]

/-- Replace a contiguous run; the parameter of f is relative to its start. -/
def patch (a : A T n) (off len : Nat) (f : Nat → T) : A T n :=
  table fun i => if off ≤ i.val ∧ i.val < off+len then f (i.val-off) else elt a i

theorem patch0 (a : A T n) (o : Nat) (f : Nat → T) : patch a o 0 f = a := by
  apply arr_eq;intro i;rw [patch,elt_table,ite_eq_right (by omega)]

theorem patch_next (a : A T n) (o k : Nat) (f : Nat → T) :
    put (patch a o k f) (o+k) (f k) = patch a o (k+1) f := by
  apply arr_eq;intro i
  simp only [put,patch,elt_table]
  split_ifs <;> first | rfl | omega | (congr 1; omega)

theorem patch_get [NeZero n.val] (a : A T n) (o k : Nat) (f : Nat → T) (i : Nat) (h : i < n.val) :
    get (patch a o k f) i = if o ≤ i ∧ i < o+k then f (i-o) else get a i := by
  simp only [get,patch,elt_table,pos,dite_eq_left h]

instance nz23 : NeZero 23#usize.val := ⟨by simp⟩
instance nz64 : NeZero 64#usize.val := ⟨by simp⟩
instance nz41 : NeZero 41#usize.val := ⟨by simp⟩
instance nz16 : NeZero 16#usize.val := ⟨by simp⟩
instance nz4 : NeZero 4#usize.val := ⟨by simp⟩
abbrev Lane := A Leaf 23#usize
abbrev Ctrs := A U64 23#usize
abbrev EP := A Leaf 64#usize
abbrev Dst := A U8 41#usize
end Source.Fast
