import Partitions
open Aeneas Aeneas.Std Result ControlFlow BlincsVerifyImpl
namespace Source.Desktop.Unrank
theorem labels (H : SlincsV2Prob.Capped.Short)
    (D : SlincsV2Prob.Sample.Seed → List UInt8 → SlincsV2Prob.Sample.Seed) (x : Leaf) :
    let d := SlincsV2Prob.bytes16ToNat (bytes x)
    let m0 := specCnsLoop 63 23 (d % 2^57) 0
    let m1 := specCnsLoop 40 14 (d / 2^57 % 2^35) 0
    let m2 := specCnsLoop 26 12 (d / 2^92 % 2^24) 0
    let m3 := specCnsLoop 14 9  (d / 2^116 % 2^12) 0
    let p0 := (partitionByMask m0 (List.range 64)).1
    let k0 := (partitionByMask m0 (List.range 64)).2
    let p1 := (partitionByMask m1 k0).1
    let k1 := (partitionByMask m1 k0).2
    let p2 := (partitionByMask m2 k1).1
    let k2 := (partitionByMask m2 k1).2
    let p3 := (partitionByMask m3 k2).1
    let _k3 := (partitionByMask m3 k2).2
    m0 < 2^64 ∧ m1 < 2^64 ∧ m2 < 2^64 ∧ m3 < 2^64 ∧
    k0.length = 41 ∧ k1.length = 27 ∧ k2.length = 15 ∧
    (∀ c ∈ k0, c < 64) ∧ (∀ c ∈ k1, c < 64) ∧ (∀ c ∈ k2, c < 64) ∧
    ∀ c : Fin 64, SlincsV2EndToEnd.verStepOf (SlincsV2Prob.Capped.packed H D) (bytes x) c =
      (if c.val ∈ p3 then 3 else if c.val ∈ p2 then 2 else if c.val ∈ p1 then 1 else if c.val ∈ p0 then 0 else 4) := by
  intro d m0 m1 m2 m3 p0 k0 p1 k1 p2 k2 p3 k3
  have hcap := slice_caps d
  have hp0 : maskPopcount m0 64 = 23 := specCnsLoop_pop 63 23 _ (by decide) hcap.1
  have hp1 : maskPopcount m1 41 = 14 := specCnsLoop_pop 40 14 _ (by decide) hcap.2.1
  have hp2 : maskPopcount m2 27 = 12 := specCnsLoop_pop 26 12 _ (by decide) hcap.2.2.1
  have hp3 : maskPopcount m3 15 = 9  := specCnsLoop_pop 14 9  _ (by decide) hcap.2.2.2
  have hs0 := partitionByMask_spec m0 (List.range 64)
  dsimp only at hs0; simp only [List.length_range, hp0] at hs0
  have hnd0 := hs0.2.2.2 List.nodup_range
  have hk0_len : k0.length = 41 := by have h1 := hs0.1; have h2 := hs0.2.1; change p0.length + k0.length = 64 at h1; change p0.length = 23 at h2; omega
  have hs1 := partitionByMask_spec m1 k0
  dsimp only at hs1; rw [hk0_len, hp1] at hs1
  have hnd1 := hs1.2.2.2 hnd0.2.1
  have hp1_len : p1.length = 14 := hs1.2.1
  have hk1_len : k1.length = 27 := by have h1 := hs1.1; change p1.length + k1.length = 41 at h1; omega
  have hs2 := partitionByMask_spec m2 k1
  dsimp only at hs2; rw [hk1_len, hp2] at hs2
  have hnd2 := hs2.2.2.2 hnd1.2.1
  have hp2_len : p2.length = 12 := hs2.2.1
  have hk2_len : k2.length = 15 := by have h1 := hs2.1; change p2.length + k2.length = 27 at h1; omega
  have hs3 := partitionByMask_spec m3 k2
  dsimp only at hs3; rw [hk2_len, hp3] at hs3
  have hp3_len : p3.length = 9 := hs3.2.1
  have hk3_len : k3.length = 6 := by have h1 := hs3.1; change p3.length + k3.length = 15 at h1; omega
  have hmem_k0 : ∀ c ∈ k0, c < 64 := fun c hc => List.mem_range.mp ((hs0.2.2.1 c).mpr (Or.inr hc))
  have hmem_p1 : ∀ c ∈ p1, c ∈ k0 := fun c hc => (hs1.2.2.1 c).mpr (Or.inl hc)
  have hmem_k1 : ∀ c ∈ k1, c ∈ k0 := fun c hc => (hs1.2.2.1 c).mpr (Or.inr hc)
  have hmem_p2 : ∀ c ∈ p2, c ∈ k1 := fun c hc => (hs2.2.2.1 c).mpr (Or.inl hc)
  have hmem_k2 : ∀ c ∈ k2, c ∈ k1 := fun c hc => (hs2.2.2.1 c).mpr (Or.inr hc)
  have hmem_p3 : ∀ c ∈ p3, c ∈ k2 := fun c hc => (hs3.2.2.1 c).mpr (Or.inl hc)
  have hsteps : (SlincsV2Prob.Capped.packed H D).wotsVerSteps (bytes x) =
      (List.range 64).map (fun c =>
        if c ∈ p0 then 0 else if c ∈ p1 then 1 else if c ∈ p2 then 2 else if c ∈ p3 then 3 else 4) := by
    rw [← Review.Cns.encoded H D (bytes x)]
    unfold Review.Cns.fromMasks
    rw [mixedList_eq_maskList 63 23 _ (by decide) (by decide) (by decide) (by decide) hcap.1,
        mixedList_eq_maskList 40 14 _ (by decide) (by decide) (by decide) (by decide) hcap.2.1,
        mixedList_eq_maskList 26 12 _ (by decide) (by decide) (by decide) (by decide) hcap.2.2.1,
        mixedList_eq_maskList 14 9  _ (by decide) (by decide) (by decide) (by decide) hcap.2.2.2]
    have hrep : List.replicate 6 4 = k3.map (fun _ => 4) := by
      rw [List.map_const', hk3_len]
    rw [hrep]
    have hm3_eq : SlincsV2S1.mergeBucketAt 3 0 15 (maskList m3 0 15) (k3.map (fun _ => 4)) =
        k2.map (fun c => if c ∈ p3 then 3 else 4) := by
      have h := mergeBucketAt_partition 3 m3 0 k2 (fun _ => 4) hnd2.2.1; rw [hk2_len] at h; exact h
    have hm2_eq : SlincsV2S1.mergeBucketAt 2 0 27 (maskList m2 0 27)
        (k2.map (fun c => if c ∈ p3 then 3 else 4)) =
        k1.map (fun c => if c ∈ p2 then 2 else if c ∈ p3 then 3 else 4) := by
      have h := mergeBucketAt_partition 2 m2 0 k1 (fun c => if c ∈ p3 then 3 else 4) hnd1.2.1; rw [hk1_len] at h; exact h
    have hm1_eq : SlincsV2S1.mergeBucketAt 1 0 41 (maskList m1 0 41)
        (k1.map (fun c => if c ∈ p2 then 2 else if c ∈ p3 then 3 else 4)) =
        k0.map (fun c => if c ∈ p1 then 1 else if c ∈ p2 then 2 else if c ∈ p3 then 3 else 4) := by
      have h := mergeBucketAt_partition 1 m1 0 k0 (fun c => if c ∈ p2 then 2 else if c ∈ p3 then 3 else 4) hnd0.2.1; rw [hk0_len] at h; exact h
    have hm0_eq : SlincsV2S1.mergeBucketAt 0 0 64 (maskList m0 0 64)
        (k0.map (fun c => if c ∈ p1 then 1 else if c ∈ p2 then 2 else if c ∈ p3 then 3 else 4)) =
        (List.range 64).map (fun c => if c ∈ p0 then 0 else if c ∈ p1 then 1 else if c ∈ p2 then 2 else if c ∈ p3 then 3 else 4) := by
      have h := mergeBucketAt_partition 0 m0 0 (List.range 64)
        (fun c => if c ∈ p1 then 1 else if c ∈ p2 then 2 else if c ∈ p3 then 3 else 4) List.nodup_range
      simp only [List.length_range] at h; exact h
    change SlincsV2S1.mergeBucketAt 0 0 64 (maskList m0 0 64)
      (SlincsV2S1.mergeBucketAt 1 0 41 (maskList m1 0 41)
        (SlincsV2S1.mergeBucketAt 2 0 27 (maskList m2 0 27)
          (SlincsV2S1.mergeBucketAt 3 0 15 (maskList m3 0 15) (k3.map (fun _ => 4))))) = _
    rw [hm3_eq, hm2_eq, hm1_eq, hm0_eq]
  have hval : ∀ c : Fin 64,
      SlincsV2EndToEnd.verStepOf (SlincsV2Prob.Capped.packed H D) (bytes x) c =
      (if c.val ∈ p0 then 0 else if c.val ∈ p1 then 1 else if c.val ∈ p2 then 2 else if c.val ∈ p3 then 3 else 4) := by
    intro c
    unfold SlincsV2EndToEnd.verStepOf
    simp only [hsteps, List.getElem_map, List.getElem_range]
  refine ⟨specCnsLoop_lt64 _ _ _ _ (by decide) (by decide),
    specCnsLoop_lt64 _ _ _ _ (by decide) (by decide),specCnsLoop_lt64 _ _ _ _ (by decide) (by decide),
    specCnsLoop_lt64 _ _ _ _ (by decide) (by decide),hk0_len,hk1_len,hk2_len,hmem_k0,
    fun c m => hmem_k0 c (hmem_k1 c m),fun c m => hmem_k0 c (hmem_k1 c (hmem_k2 c m)),?_⟩
  intro c;rw [hval]
  by_cases h : c.val ∈ p3
  · have h2 := hmem_p3 _ h
    have h1 := hmem_k2 _ h2
    simp [h,(show c.val ∉ p2 from fun e => hnd2.2.2 c.val e h2),(show c.val ∉ p1 from fun e => hnd1.2.2 c.val e h1),(show c.val ∉ p0 from fun e => hnd0.2.2 c.val e (hmem_k1 _ h1))]
  by_cases a : c.val ∈ p2
  · have h1 := hmem_p2 _ a
    simp [h,a,(show c.val ∉ p1 from fun e => hnd1.2.2 c.val e h1),(show c.val ∉ p0 from fun e => hnd0.2.2 c.val e (hmem_k1 _ h1))]
  by_cases b : c.val ∈ p1
  · simp [h,a,b,(show c.val ∉ p0 from fun e => hnd0.2.2 c.val e (hmem_p1 _ b))]
  simp [h,a,b]
end Source.Desktop.Unrank
#print axioms Source.Desktop.Unrank.labels
