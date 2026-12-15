import FirstDigit
open Aeneas Aeneas.Std Result ControlFlow BlincsVerifyImpl rust_digits.coding
open Source.Desktop.Farm
namespace Source.Desktop.Unrank

/-- Unread cells remain in place. The kept prefix may overwrite earlier
    cells or the *current* index, never a future source index. -/
def Unread (a : Digits) (xs : List Nat) (i : Nat) :=
  ∀ j, i ≤ j → ∀ hj : j < xs.length, Fast.get a j = word xs[j]

theorem unread (a : Digits) (xs : List Nat) (len : xs.length ≤ 64)
    (ha : a.val.take xs.length = xs.map word) : Unread a xs 0 := by
  intro j _ hj
  have lt : j < 64#usize.val := lt_of_lt_of_le hj len
  have e := congrArg (fun v => v[j]?) ha
  simp only [List.getElem?_take,ite_eq_left hj,List.getElem?_eq_getElem
    (by rw [a.property];exact lt : j < a.val.length),List.getElem?_eq_getElem
    (by rw [List.length_map];exact hj : j < (xs.map (word (t := .U8))).length),List.getElem_map] at e
  simp only [Fast.get,Fast.pos,dite_eq_left lt,elt];exact Option.some.inj e

/-- Membership rather than order of updates determines the final digits. -/
def Painted (d a : Digits) (label : U8) (xs : List Nat) :=
  ∀ j : Fin 64, elt a j = if j.val ∈ xs then label else elt d j

theorem initial (a : Digits) (m : Nat) (xs : List Nat) (label : U8) : Painted a a label (pick m xs 0) := by
  intro j;simp [pick,partitionByMask,partitionByMask.go]

theorem paint (init d : Digits) (label : U8) (m : Nat) (xs : List Nat) (i : Nat) (hi : i < xs.length)
    (hc : xs[i] < 64) (h : Painted init d label (pick m xs i)) :
    ∃ d' val, (if m.testBit i then ok label else Std.Array.index_usize d (word xs[i])) = ok val ∧
      Std.Array.update d (word xs[i]) val = ok d' ∧ Painted init d' label (pick m xs (i+1)) := by
  let c := xs[i]
  let v := if m.testBit i then label else Fast.get d c
  refine ⟨Fast.put d c v,v,?_,Fast.put_nat d c v hc,?_⟩
  · rw [Fast.read d _ hc];unfold v;split <;> rfl
  · intro j
    have read : Fast.get d j.val = elt d j := by rw [Fast.get,Fast.pos_fin]
    rw [add m i _ hi,Fast.put,elt_table]
    by_cases eq : j.val = c
    · have e : Fast.get d c = elt d j := by rw [← eq,read]
      rw [ite_eq_left eq];unfold v;rw [e]
      cases ht : m.testBit i
      · simpa only [Bool.false_eq_true,↓reduceIte] using h j
      · simp [eq,c]
    · have ne : j.val ≠ xs[i] := eq
      rw [ite_eq_right eq,h j];cases m.testBit i <;> simp [ne]

/-- Common translated body for layers 1 and 2. Both specializations are
    checked definitionally against the Aeneas loops below. -/
def colorStep (label : U8) (pm : U64) (r : Fast.Rng) (d a : Digits) (n : Usize) :
    Result (ControlFlow (Fast.Rng × Digits × Digits × Usize) (Digits × Digits)) := do
  let (o,r') ← core.iter.range.IteratorRange.next core.iter.range.StepUsize r
  match o with
  | none => ok (done (d,a))
  | some i =>
    let c ← Std.Array.index_usize a i
    let sh ← pm >>> i
    let x ← lift (sh &&& 1#u64)
    let b ← lift (core.convert.num.FromUsizeBool.from (x != 0#u64))
    let idx ← lift (core.convert.num.FromUsizeU8.from c)
    let v ← if b != 0#usize then ok label else Std.Array.index_usize d idx
    let d' ← Std.Array.update d idx v
    let a' ← Std.Array.update a n c
    let inc ← 1#usize - b
    let n' ← n + inc
    ok (cont (r',d',a',n'))

def color (label : U8) (r : Fast.Rng) (pm : U64) (d a : Digits) (n : Usize) :=
  loop (fun (r',d',a',n') => colorStep label pm r' d' a' n') (r,d,a,n)

theorem loop1 : wots_mt_unrank_loop1 = color 1#u8 := by rfl'
theorem loop2 : wots_mt_unrank_loop2 = color 2#u8 := by rfl'

theorem advanceColor (v : U8) (m : Nat) (hm : m < 2^64) (xs : List Nat) (le : xs.length ≤ 64)
    (fit : ∀ x ∈ xs, x < 64) (init a d : Digits) (i : Nat) (hi : i < xs.length)
    (u : Unread a xs i) (used : a.val.take (keep m xs i).length = (keep m xs i).map word)
    (h : Painted init d v (pick m xs i)) :
    ∃ a' d', colorStep v (word m) (Fast.spanR i xs.length) d a (word (keep m xs i).length) =
      ok (cont (Fast.spanR (i+1) xs.length,d',a',word (keep m xs (i+1)).length)) ∧
      Unread a' xs (i+1) ∧ a'.val.take (keep m xs (i+1)).length = (keep m xs (i+1)).map word ∧
      Painted init d' v (pick m xs (i+1)) := by
  have hc := fit _ (List.getElem_mem hi)
  have h64 : i < 64 := by omega
  obtain ⟨d',val,e,q,painted⟩ := paint init d v m xs i hi hc h
  obtain ⟨a',put,pre,future⟩ := update m i xs hi h64 a used
  obtain ⟨k,sub,plus⟩ := sizeUpdate m i xs hi h64
  obtain ⟨t,shift,hbit,_⟩ := test m i hm h64
  refine ⟨a',d',?_,?_,pre,painted⟩
  · have read := (Fast.read a i h64).trans (congrArg ok (u i (le_refl _) hi))
    simp only [colorStep,Fast.next i xs.length hi (by omega),read,shift,hbit,trueBit,
      Chain.cast8 _ (show xs[i] < 256 by omega),e,q,put,sub,plus,Std.lift,bind_ok,uncurry_apply_pair]
  · intro j hj h';rw [future j hj (by omega),u j (by omega) h']

theorem middle (v : U8) (m : Nat) (hm : m < 2^64) (xs : List Nat) (le : xs.length ≤ 64)
    (fit : ∀ x ∈ xs, x < 64) (init a d : Digits) (n i : Nat) (hi : i+n = xs.length)
    (u : Unread a xs i) (used : a.val.take (keep m xs i).length = (keep m xs i).map word)
    (h : Painted init d v (pick m xs i)) :
    ∃ d' a', color v (Fast.spanR i xs.length) (word m) d a (word (keep m xs i).length) = ok (d',a') ∧
      a'.val.take (partitionByMask m xs).2.length = (partitionByMask m xs).2.map word ∧
      Painted init d' v (partitionByMask m xs).1 := by
  induction n generalizing i d a with
  | zero =>
    have : i = xs.length := by omega
    subst i;rw [allKeep] at used;rw [allPick] at h
    refine ⟨d,a,?_,used,h⟩
    unfold color;rw [loop.eq_1];simp only [colorStep,Fast.stop,bind_ok,uncurry_apply_pair]
  | succ n ih =>
    obtain ⟨b,w,e,f,g,h'⟩ := advanceColor v m hm xs le fit init a d i (by omega) u used h
    obtain ⟨d',a',stop,l,p⟩ := ih b w (i+1) (by omega) f g h'
    refine ⟨d',a',?_,l,p⟩
    unfold color;rw [loop.eq_1];simp only [e,bind_ok];exact stop
end Source.Desktop.Unrank
#print axioms Source.Desktop.Unrank.loop1
#print axioms Source.Desktop.Unrank.loop2
#print axioms Source.Desktop.Unrank.middle
