import Tokens
import Labels
open Aeneas Aeneas.Std Result ControlFlow BlincsVerifyImpl
open Source.Desktop.Farm
namespace Source.Desktop.Unrank

def keep (pm : Nat) (xs : List Nat) (i : Nat) := (partitionByMask pm (xs.take i)).2
def pick (pm : Nat) (xs : List Nat) (i : Nat) := (partitionByMask pm (xs.take i)).1

theorem kept (pm i : Nat) (xs : List Nat) : (keep pm xs i).length ≤ i := by
  have e := partitionByMask_go_len pm 0 (xs.take i)
  rw [List.length_take] at e
  unfold keep partitionByMask;omega

theorem more (pm i : Nat) (xs : List Nat) (hi : i < xs.length) :
    keep pm xs (i+1) = if pm.testBit i then keep pm xs i else keep pm xs i ++ [xs[i]] := by
  unfold keep;rw [partition_take_succ _ _ _ hi];cases pm.testBit i <;> rfl

theorem add (pm i : Nat) (xs : List Nat) (hi : i < xs.length) :
    pick pm xs (i+1) = if pm.testBit i then pick pm xs i ++ [xs[i]] else pick pm xs i := by
  unfold pick;rw [partition_take_succ _ _ _ hi];cases pm.testBit i <;> rfl

theorem allKeep (pm : Nat) (xs : List Nat) : keep pm xs xs.length = (partitionByMask pm xs).2 := by
  rw [keep,List.take_length]

theorem allPick (pm : Nat) (xs : List Nat) : pick pm xs xs.length = (partitionByMask pm xs).1 := by
  rw [pick,List.take_length]

theorem firstMask (pm c n : Nat) (hc : c < n) :
    c ∈ (partitionByMask pm (List.range n)).1 ↔ pm.testBit c = true := by
  suffices ∀ k, k ≤ n → (c ∈ pick pm (List.range n) k ↔ c < k ∧ pm.testBit c = true) by
    have e := this n (le_refl _)
    unfold pick at e
    simpa only [List.take_of_length_le (by simp : (List.range n).length ≤ n),hc,true_and] using e
  intro k
  induction k with
  | zero => intro _;simp [pick,partitionByMask,partitionByMask.go]
  | succ k ih =>
    intro hk
    rw [add _ _ _ (by simp;omega),List.getElem_range]
    cases bit : pm.testBit k
    · simp only [Bool.false_eq_true,↓reduceIte,ih (by omega)]
      by_cases eq : c = k
      · simp [eq,bit]
      · rw [show c < k+1 ↔ c < k by omega]
    · simp only [↓reduceIte,List.mem_append,List.mem_singleton,ih (by omega)]
      by_cases eq : c = k
      · simp [eq,bit]
      · simp [eq,show c < k+1 ↔ c < k by omega]

def bit (m i : Nat) : Usize := if m.testBit i then 1#usize else 0#usize

theorem test (m i : Nat) (hm : m < 2^64) (hi : i < 64) :
    ∃ u : U64, (word m : U64) >>> (word i : Usize) = ok u ∧
      core.convert.num.FromUsizeBool.from ((u &&& 1#u64) != 0#u64) = bit m i ∧
      (((u &&& 1#u64) != 0#u64) = m.testBit i) := by
  obtain ⟨u,shift,e⟩ := mask_bit_eq _ _ hm hi
  refine ⟨u,shift,?_⟩
  rw [e];unfold bit
  cases m.testBit i <;> exact ⟨rfl,rfl⟩

theorem trueBit (m i : Nat) : ((bit m i != 0#usize) = true) = (m.testBit i = true) := by
  unfold bit;cases m.testBit i <;> rfl

theorem sizeUpdate (m i : Nat) (xs : List Nat) (hi : i < xs.length) (le : i < 64) :
    ∃ k : Usize, 1#usize - bit m i = ok k ∧
      (word (keep m xs i).length : Usize) + k = ok (word (keep m xs (i+1)).length : Usize) := by
  have := kept m i xs
  have n := wval (t := .Usize) (n := (keep m xs i).length) (small (by omega))
  rw [more _ _ _ hi];unfold bit
  cases m.testBit i <;> simp only [Bool.false_eq_true,↓reduceIte,List.length_append,List.length_singleton]
  · refine ⟨1#usize,size_sub _ _ _ (by simp) rfl,?_⟩
    rw [addW _ _ (by rw [n,valLit];exact small (by omega)),n,valLit]
  · refine ⟨0#usize,size_sub _ _ _ (by simp) rfl,?_⟩
    rw [addW _ _ (by rw [n,valLit];exact small (by omega)),n,valLit,Nat.add_zero]

theorem update (m i : Nat) (xs : List Nat) (hi : i < xs.length) (le : i < 64)
    (a : Digits) (h : a.val.take (keep m xs i).length = (keep m xs i).map word) :
    ∃ b, Std.Array.update a (word (keep m xs i).length) (word xs[i]) = ok b ∧
      b.val.take (keep m xs (i+1)).length = (keep m xs (i+1)).map word ∧
      ∀ j, i < j → j < 64 → Fast.get b j = Fast.get a j := by
  have n := kept m i xs
  have hn : (keep m xs i).length < 64#usize.val := by rw [valLit];omega
  obtain ⟨b,e,v,w⟩ := update_prefix a (keep m xs i).length (word xs[i]) hn
  refine ⟨b,e,?_,?_⟩
  · rw [more _ _ _ hi];cases m.testBit i <;>
      simp only [Bool.false_eq_true,↓reduceIte,List.length_append,List.length_singleton,List.map_append,
        List.map_singleton,w,v,h]
  · rw [Fast.put_nat _ _ _ hn,Result.ok.injEq] at e
    intro j ht hj
    rw [← e,atPut _ _ _ _ hj,ite_eq_right (by omega)]
end Source.Desktop.Unrank
