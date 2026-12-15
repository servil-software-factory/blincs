import Equality
open Aeneas Aeneas.Std Result ControlFlow BlincsVerifyImpl
namespace Source.Desktop.Unrank
def maskList (pm idx : Nat) : Nat → List Nat
  | 0 => []
  | len + 1 =>
    if pm.testBit idx then idx :: maskList pm (idx + 1) len
    else maskList pm (idx + 1) len

theorem maskList_gt (pm idx len : Nat) : ∀ y ∈ maskList pm idx len, idx ≤ y := by
  induction len generalizing idx with
  | zero => intro y hy; cases hy
  | succ len ih =>
    intro y hy
    unfold maskList at hy
    split at hy
    · rcases List.mem_cons.mp hy with rfl | hrest
      · exact Nat.le_refl _
      · exact Nat.le_of_succ_le (ih _ _ hrest)
    · exact Nat.le_of_succ_le (ih _ _ hy)

theorem maskList_eq_filter (pm idx len : Nat) :
    maskList pm idx len = ((List.range len).map (· + idx)).filter (fun i => pm.testBit i) := by
  induction len generalizing idx with
  | zero => rfl
  | succ len ih =>
    have hr : (List.range (len + 1)).map (· + idx) = idx :: (List.range len).map (· + (idx + 1)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      · simp
      · apply List.map_congr_left; intro a _; dsimp only [Function.comp_def]; omega
    rw [hr, List.filter_cons, maskList, ih (idx + 1)]

theorem maskList_zero (pm n : Nat) :
    maskList pm 0 n = (List.range n).filter (fun i => pm.testBit i) := by
  rw [maskList_eq_filter]
  have : (List.range n).map (· + 0) = List.range n := by simp
  rw [this]

theorem partitionByMask_go_append (pm off : Nat) (xs ys : List Nat) :
    partitionByMask.go pm off (xs ++ ys) =
      ((partitionByMask.go pm off xs).1 ++ (partitionByMask.go pm (off + xs.length) ys).1,
       (partitionByMask.go pm off xs).2 ++ (partitionByMask.go pm (off + xs.length) ys).2) := by
  induction xs generalizing off with
  | nil => simp [partitionByMask.go]
  | cons a rest ih =>
    simp only [List.cons_append, partitionByMask.go, List.length_cons]
    have hrec := ih (off + 1)
    have hadd : off + 1 + rest.length = off + (rest.length + 1) := by omega
    rw [hadd] at hrec
    rw [hrec]
    split <;> simp

theorem partitionByMask_go_mem (pm off : Nat) (xs : List Nat) :
    ∀ c, c ∈ xs ↔ c ∈ (partitionByMask.go pm off xs).1 ∨ c ∈ (partitionByMask.go pm off xs).2 := by
  induction xs generalizing off with
  | nil => simp [partitionByMask.go]
  | cons a rest ih =>
    intro c
    simp only [partitionByMask.go, List.mem_cons]
    have hrec := ih (off + 1) c
    split <;> simp only [List.mem_cons] <;> tauto

theorem partitionByMask_go_len (pm off : Nat) (xs : List Nat) :
    (partitionByMask.go pm off xs).1.length + (partitionByMask.go pm off xs).2.length = xs.length := by
  induction xs generalizing off with
  | nil => rfl
  | cons a rest ih =>
    simp only [partitionByMask.go, List.length_cons]
    have := ih (off + 1)
    split <;> simp <;> omega

theorem mergeBucketAt_partition (val pm idx : Nat) (xs : List Nat) (f : Nat → Nat)
    (hnd : xs.Nodup) :
    SlincsV2S1.mergeBucketAt val idx xs.length (maskList pm idx xs.length)
      ((partitionByMask.go pm idx xs).2.map f) =
    xs.map (fun c => if c ∈ (partitionByMask.go pm idx xs).1 then val else f c) := by
  induction xs generalizing idx with
  | nil => rfl
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨ha_not, hnd_rest⟩
    have hrec := ih (idx + 1) hnd_rest
    have ha_not_p : a ∉ (partitionByMask.go pm (idx + 1) rest).1 := fun hm =>
      ha_not ((partitionByMask_go_mem pm (idx + 1) rest a).mpr (Or.inl hm))
    simp only [List.length_cons, maskList, partitionByMask.go, List.map_cons]
    by_cases hbit : pm.testBit idx = true
    · simp only [hbit, ↓reduceIte, SlincsV2S1.mergeBucketAt, List.mem_cons, true_or]
      rw [hrec]
      congr 1
      apply List.map_congr_left
      intro c hc
      have hne : c ≠ a := fun heq => ha_not (heq ▸ hc)
      simp [hne]
    · have hbf : pm.testBit idx = false := Bool.eq_false_iff.mpr hbit
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, List.map_cons]
      have hmerge : SlincsV2S1.mergeBucketAt val idx (rest.length + 1) (maskList pm (idx + 1) rest.length)
          (f a :: (partitionByMask.go pm (idx + 1) rest).2.map f) =
          f a :: SlincsV2S1.mergeBucketAt val (idx + 1) rest.length (maskList pm (idx + 1) rest.length)
            ((partitionByMask.go pm (idx + 1) rest).2.map f) := by
        cases hml : maskList pm (idx + 1) rest.length with
        | nil => rfl
        | cons p ps =>
          have hgt : idx + 1 ≤ p := maskList_gt pm (idx + 1) rest.length p (hml ▸ List.mem_cons_self)
          have hne : p ≠ idx := by omega
          simp [SlincsV2S1.mergeBucketAt, hne]
      rw [hmerge, hrec, ite_eq_right ha_not_p]

theorem specCnsLoop_lt64 (x m r pm : Nat) (hx : x ≤ 63) (hpm : pm < 2^64) :
    specCnsLoop x m r pm < 2^64 := by
  induction x generalizing m r pm with
  | zero =>
    unfold specCnsLoop; split
    · exact (u64_or_bit_toNat hpm (x := 0) (by omega)).2
    · exact hpm
  | succ x ih =>
    unfold specCnsLoop; dsimp only
    apply ih _ _ _ (by omega)
    split
    · exact (u64_or_bit_toNat hpm (x := x + 1) (by omega)).2
    · exact hpm

theorem specCnsLoop_pop (x m r : Nat) (hm : m ≤ x + 1)
    (hr : r < choose (x + 1) m) :
    maskPopcount (specCnsLoop x m r 0) (x + 1) = m :=
  specCnsLoop_popcount x m r 0 hm hr (fun _ _ => Nat.zero_testBit _)

theorem slice_caps (d : Nat) :
    d % 2^57 < choose 64 23 ∧
    d / 2^57 % 2^35 < choose 41 14 ∧
    d / 2^92 % 2^24 < choose 27 12 ∧
    d / 2^116 % 2^12 < choose 15 9 := by
  have h := SlincsV2S1.s1_slice_capacities
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Review.Cns.choose_eq]; exact Nat.lt_trans (Nat.mod_lt _ (by decide)) h.1
  · rw [Review.Cns.choose_eq]; exact Nat.lt_trans (Nat.mod_lt _ (by decide)) h.2.1
  · rw [Review.Cns.choose_eq]; exact Nat.lt_trans (Nat.mod_lt _ (by decide)) h.2.2.1
  · rw [Review.Cns.choose_eq]; exact Nat.lt_trans (Nat.mod_lt _ (by decide)) h.2.2.2.1

theorem mixedList_eq_maskList (x k r : Nat) (hx : x ≤ 63) (hk : 1 ≤ k) (hk' : k ≤ x + 1)
    (small : k ≤ 23) (hr : r < choose (x + 1) k) :
    Review.Cns.mixedList x k r = maskList (specCnsLoop x k r 0) 0 (x + 1) := by
  unfold Review.Cns.mixedList
  rw [maskList_zero]
  have h := runCnsMixed_eq_spec (x0 := x) (m0 := k) (r := r) hx hk hk' small hr
  simp only [h]

end Source.Desktop.Unrank
