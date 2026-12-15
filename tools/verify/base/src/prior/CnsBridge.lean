import SlincsV2Wire
import BlincsVerifyImpl

/-! Close the *model to model* rank gap. Reuse Devon Jonte's mixed-width
    calculation and identify each position with the encoder in the byte game.
    No assertion that the two Rust implementations have been extracted. -/
namespace Review.Cns
open SlincsV2S1 SlincsV2Prob SlincsV2Prob.Capped SlincsV2Prob.Sample

theorem choose_eq (n k : Nat) : BlincsVerifyImpl.choose n k = choose n k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
    cases k with
    | zero => exact BlincsVerifyImpl.choose_zero _
    | succ k => rw [BlincsVerifyImpl.choose_succ_succ,ih,ih]; rfl

-- Exact agreement, even of the indices, not just the weight of the mask.
theorem loop (x k r pm i : Nat) (hr : r < choose (x+1) k) :
    (BlincsVerifyImpl.specCnsLoop x k r pm).testBit i = true ↔
    pm.testBit i = true ∨ i ∈ cnsUnrankDesc (x+1) k r := by
  induction x generalizing k r pm with
  | zero =>
    match k with
    | 0 => simp [BlincsVerifyImpl.specCnsLoop,cnsUnrankDesc]
    | 1 =>
      have b := BlincsVerifyImpl.testBit_or_bit pm 0 i
      simp only [Nat.shiftLeft_zero] at b
      simp [BlincsVerifyImpl.specCnsLoop,b,cnsUnrankDesc,cnsFindDigit]
    | k+2 => simp [choose] at hr
  | succ x ih =>
    cases k with
    | zero =>
      simpa [BlincsVerifyImpl.specCnsLoop,cnsUnrankDesc] using ih 0 r pm (by simpa [choose] using hr)
    | succ k =>
      by_cases e : choose (x+1) (k+1) ≤ r
      · have h : r - choose (x+1) (k+1) < choose (x+1) k := by
          rw [choose] at hr; omega
        rw [BlincsVerifyImpl.specCnsLoop]
        simp only [choose_eq,ge_iff_le,e,Nat.succ_pos,decide_true,Bool.and_self,ite_true,
          Nat.add_sub_cancel,ih _ _ _ h,BlincsVerifyImpl.testBit_or_bit,cnsUnrankDesc,cnsFindDigit,
          Bool.or_eq_true,beq_iff_eq,List.mem_cons]
        simp [or_assoc]
      · have h := Nat.lt_of_not_ge e
        rw [BlincsVerifyImpl.specCnsLoop]
        simp only [choose_eq,ge_iff_le,e,decide_false,Bool.and_false,Bool.false_eq_true,ite_false,
          ih _ _ _ h]
        simp [cnsUnrankDesc,cnsFindDigit,e]

theorem mixed_positions (x k r i : Nat) (hx : x ≤ 63) (hk : 1 ≤ k) (hk' : k ≤ x+1)
    (small : k ≤ 23) (hr : r < choose (x+1) k) :
    (BlincsVerifyImpl.runCnsMixed x k (UInt64.ofNat r)).toNat.testBit i = true ↔
    i ∈ cnsUnrankDesc (x+1) k r := by
  rw [BlincsVerifyImpl.runCnsMixed_eq_spec hx hk hk' small (by rw [choose_eq]; exact hr),
    loop x k r 0 i hr]
  simp

private theorem desc_lt {n xs} (h : StrictDesc n xs) : ∀ i ∈ xs, i < n := by
  induction h with
  | nil => simp
  | cons e _ ih =>
    intro i hi
    rcases List.mem_cons.mp hi with rfl | h
    · exact e
    · exact Nat.lt_trans (ih i h) e

theorem list_order {n xs} (h : StrictDesc n xs) (f : Nat → Bool)
    (hf : ∀ i, i < n → (f i = true ↔ i ∈ xs)) :
    (List.range n).filter f = xs.reverse := by
  induction n generalizing xs with
  | zero =>
    have z := desc_lt h
    cases xs with
    | nil => rfl
    | cons a t => have := z a (by simp); omega
  | succ n ih =>
    rw [List.range_succ,List.filter_append]
    cases h with
    | nil =>
      have hn := hf n (by omega)
      have h0 := ih StrictDesc.nil (fun i hi => hf i (by omega))
      simp [h0,hn]
    | @cons b x xs lt tail =>
      by_cases e : n = x
      · subst x
        have h0 := ih tail (by intro i hi; simpa [show i ≠ n by omega] using hf i (by omega))
        have hh := (hf n (by omega)).mpr (by simp)
        simp [h0,hh]
      · have h0 := ih (StrictDesc.cons (show x < n by omega) tail) (fun i hi => hf i (by omega))
        have hh : f n = false := by
          have hnot : n ∉ x::xs := fun h => Nat.lt_irrefl _ (desc_lt (StrictDesc.cons (show x < n by omega) tail) n h)
          have q : ¬f n = true := fun ok => hnot ((hf n (by omega)).mp ok)
          simpa using q
        simp [h0,hh]

def mixedList (x k r : Nat) :=
  (List.range (x+1)).filter fun i => (BlincsVerifyImpl.runCnsMixed x k (UInt64.ofNat r)).toNat.testBit i

theorem mixed_list (x k r : Nat) (hx : x ≤ 63) (hk : 1 ≤ k) (hk' : k ≤ x+1)
    (small : k ≤ 23) (hr : r < choose (x+1) k) :
    mixedList x k r = (cnsUnrankDesc (x+1) k r).reverse :=
  list_order (cnsUnrankDesc_spec _ _ _ hr).1 _ (fun i _ => mixed_positions x k r i hx hk hk' small hr)

def fromMasks (d : Nat) : List Nat :=
  let p0 := mixedList 63 23 (d % 2^57)
  let p1 := mixedList 40 14 (d / 2^57 % 2^35)
  let p2 := mixedList 26 12 (d / 2^92 % 2^24)
  let p3 := mixedList 14 9 (d / 2^116 % 2^12)
  let v3 := mergeBucketAt 3 0 15 p3 (List.replicate 6 4)
  let v2 := mergeBucketAt 2 0 27 p2 v3
  let v1 := mergeBucketAt 1 0 41 p1 v2
  mergeBucketAt 0 0 64 p0 v1

theorem four_slices (d : Nat) : fromMasks d = wotsMtUnrank d := by
  have a := s1_slice_capacities
  unfold fromMasks
  rw [mixed_list 63 23 _ (by decide) (by decide) (by decide) (by decide)
        (Nat.lt_trans (Nat.mod_lt d (by decide)) a.1),
      mixed_list 40 14 _ (by decide) (by decide) (by decide) (by decide)
        (Nat.lt_trans (Nat.mod_lt (d / 2^57) (by decide)) a.2.1),
      mixed_list 26 12 _ (by decide) (by decide) (by decide) (by decide)
        (Nat.lt_trans (Nat.mod_lt (d / 2^92) (by decide)) a.2.2.1),
      mixed_list 14 9 _ (by decide) (by decide) (by decide) (by decide)
        (Nat.lt_trans (Nat.mod_lt (d / 2^116) (by decide)) a.2.2.2.1)]
  rfl

theorem encoded (H : Short) (D : Seed → List UInt8 → Seed) (b : Node) :
    fromMasks (bytes16ToNat b) = (packed H D).wotsVerSteps b :=
  four_slices _
end Review.Cns

#print axioms Review.Cns.choose_eq
#print axioms Review.Cns.loop
#print axioms Review.Cns.mixed_positions
#print axioms Review.Cns.list_order
#print axioms Review.Cns.mixed_list
#print axioms Review.Cns.four_slices
#print axioms Review.Cns.encoded
