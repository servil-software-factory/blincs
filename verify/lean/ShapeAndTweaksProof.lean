/-
  ShapeAndTweaksProof.lean — Lean 4.36.0 proofs of:
    1. Option 3 `shape.Shape.from_bytes` ≡ `BlincsSpec.shapeFromBytes` (across all 2^32 headers!)
    2. `verified_path.parse_and_validate_header` ≡ `BlincsSpec.parseHeaderSpec`
    3. All 10 Design X counter-tweak domains ≡ `BlincsSpec.t*` (exact `u64ToUInt64` equality!)
-/
import Aeneas
import BlincsFlagshipVerify
import BlincsSpec
import BackendContract

open Aeneas Aeneas.Std Result
open blincs_verify
open BlincsFlagshipProof

namespace BlincsShapeProof

def shapeToSpec (s : shape.Shape) : BlincsSpec.ShapeSpec where
  raw := bytesToList s.raw
  d := s.d.val
  heights := s.heights.val.map (fun b => b.val)
  totalHeight := s.total_height.val

def parsedHeaderToSpec (h : verified_path.ParsedHeader) : BlincsSpec.ParsedHeaderSpec where
  shape := shapeToSpec h.shape
  p := bytesToList h.p
  r := bytesToList h.r

def ShapeValid (s : shape.Shape) : Prop :=
  1 ≤ s.d.val ∧ s.d.val ≤ 4 ∧
  8 ≤ s.total_height.val ∧ s.total_height.val ≤ 46 ∧
  (∀ i (hi : i < 4),
    if i < s.d.val then 1 ≤ (s.heights.val[i]'(by rw [s.heights.property]; exact hi)).val ∧
                        (s.heights.val[i]'(by rw [s.heights.property]; exact hi)).val ≤ 40
    else (s.heights.val[i]'(by rw [s.heights.property]; exact hi)).val = 0) ∧
  s.total_height.val =
    (if 0 < s.d.val then (s.heights.val[0]'(by rw [s.heights.property]; decide)).val else 0) +
    (if 1 < s.d.val then (s.heights.val[1]'(by rw [s.heights.property]; decide)).val else 0) +
    (if 2 < s.d.val then (s.heights.val[2]'(by rw [s.heights.property]; decide)).val else 0) +
    (if 3 < s.d.val then (s.heights.val[3]'(by rw [s.heights.property]; decide)).val else 0)

@[step]
theorem rust_shape_sig_len_spec (s : shape.Shape) (hv : ShapeValid s) :
    shape.Shape.sig_len s ⦃ n => n.val = (shapeToSpec s).sigLen ∧ n.val ≤ 7200 ⦄ := by
  unfold shape.Shape.sig_len BlincsSpec.ShapeSpec.sigLen
  have ⟨hd1, hd4, htot8, htot46, _, _⟩ := hv
  have hmax := usize_max_ge
  have hwl : shape.WOTS_LAYER_LEN ⦃ x => x.val = 1024 ⦄ := by
    unfold shape.WOTS_LAYER_LEN shape.WOTS_LEN shape.N; step*
  have hfl : shape.FORS_SECTION_LEN ⦃ x => x.val = 2288 ⦄ := by
    unfold shape.FORS_SECTION_LEN shape.FORS_A shape.FORS_K shape.N; step*
  have hbase : shape.BASE_HEADER_LEN.val = 68 := by unfold shape.BASE_HEADER_LEN; rfl
  step with hfl as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  have hi3v : i3.val = s.d.val := hi3 ▸ cast_usize_val s.d (by omega)
  step with hwl as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  step as ⟨i7, hi7⟩
  have hi7v : i7.val = s.total_height.val := hi7 ▸ cast_usize_val s.total_height (by omega)
  have hnv : shape.N.val = 16 := by unfold shape.N; rfl
  step as ⟨i8, hi8⟩
  step as ⟨n, hn⟩
  rw [hn, hi6, hi2, hi5, hi8, hbase, hi1, hi3v, hi4, hi7v, hnv]
  unfold BlincsSpec.ShapeSpec.headerLen shapeToSpec
  dsimp only
  exact ⟨by omega, by omega⟩

@[step]
theorem rust_shape_height_spec (s : shape.Shape) (hv : ShapeValid s) (l : Std.Usize) (hl : l.val < 4) :
    shape.Shape.height s l ⦃ h => h.val = (shapeToSpec s).heights.getD l.val 0 ⦄ := by
  unfold shape.Shape.height shapeToSpec
  have ⟨hd1, hd4, _, _, hslots, _⟩ := hv
  have hmax := usize_max_ge
  step as ⟨i, hi⟩
  have hiv : i.val = s.d.val := hi ▸ cast_usize_val s.d (by omega)
  have hget : (List.map (fun b => b.val) s.heights.val).getD l.val 0 =
              (s.heights.val[l.val]'(by have h : s.heights.val.length = 4 := s.heights.property; omega)).val := by
    rw [List.getD_eq_getElem _ _ (by simp [s.heights.property]; exact hl), List.getElem_map]
  rw [hget]
  by_cases hlt : l < i
  · simp only [hlt, ↓reduceIte]; step as ⟨h, hh⟩; rw [hh]
  · simp only [hlt, ↓reduceIte]; apply wp_ok
    have hge : ¬ (l.val < s.d.val) := by have : ¬ (l.val < i.val) := hlt; omega
    have hslot := hslots l.val hl
    simp only [hge, ↓reduceIte] at hslot
    exact hslot.symm

@[step]
theorem rust_shape_layers_spec (s : shape.Shape) (hv : ShapeValid s) :
    shape.Shape.layers s ⦃ n => n.val = s.d.val ⦄ := by
  unfold shape.Shape.layers
  have ⟨_, hd4, _, _, _, _⟩ := hv
  apply wp_ok
  exact cast_usize_val s.d (by omega)

-- ========================================================================== --
-- 2. Option 3 `Shape.from_bytes` ≡ `BlincsSpec.shapeFromBytes`               --
-- ========================================================================== --

private theorem nat_or_add_shift (a b s : Nat) (hb : b < 2 ^ s) :
    ((a * 2 ^ s) ||| b) = a * 2 ^ s + b := by
  induction s generalizing a b with
  | zero =>
    have hb0 : b = 0 := by omega
    subst hb0; simp
  | succ k ih =>
    have hdiv : b / 2 < 2 ^ k := by rw [Nat.pow_succ] at hb; omega
    have h1 := ih a (b / 2) hdiv
    have hpow : a * 2 ^ (k + 1) = 2 * (a * 2 ^ k) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, ← Nat.mul_assoc, Nat.mul_comm a 2, Nat.mul_assoc]
    have hbit : ∀ x y : Nat, (2 * x ||| y) = 2 * (x ||| (y / 2)) + y % 2 := by
      intro x y
      apply Nat.eq_of_testBit_eq
      intro i
      cases i with
      | zero =>
        have hm0 : (2 * x) % 2 = 0 := by omega
        have hm1 : (2 * (x ||| y / 2) + y % 2) % 2 = y % 2 := by omega
        rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, hm0, hm1]; simp
      | succ j =>
        have hd0 : (2 * x) / 2 = x := by omega
        have hd1 : (2 * (x ||| y / 2) + y % 2) / 2 = (x ||| y / 2) := by omega
        rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, hd0, hd1, Nat.testBit_or]
    rw [hpow, hbit, h1]; omega

theorem rust_shape_from_bytes_spec (raw : Array Std.U8 4#usize) :
    shape.Shape.from_bytes raw ⦃ res =>
      match res with
      | .Ok s => ShapeValid s ∧ BlincsSpec.shapeFromBytes (bytesToList raw) = some (shapeToSpec s)
      | .Err _ => BlincsSpec.shapeFromBytes (bytesToList raw) = none ⦄ := by
  unfold shape.Shape.from_bytes
  have hraw4 : raw.val.length = 4 := raw.property
  have hmax := usize_max_ge
  step as ⟨v, hv_bv⟩
  have hv_eq : u32ToUInt32 v = BlincsSpec.loadLE32 (bytesToList raw) 0 := by
    have hmake : raw = Array.make 4#usize [raw.val[0]'(by omega), raw.val[1]'(by omega),
        raw.val[2]'(by omega), raw.val[3]'(by omega)] := by
      apply Aeneas.Std.Array.ext
      apply List.ext_getElem (by simp [hraw4])
      intro k hk1 hk2
      have hk4 : k < 4 := by omega
      have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hcases with rfl | rfl | rfl | rfl <;> simp [Array.make]
    have hv_from : v = core.num.U32.from_le_bytes raw := by
      apply UScalar.eq_of_val_eq
      exact congrArg BitVec.toNat hv_bv
    rw [hv_from, hmake, u32_from_le_bytes_bridge]
    unfold BlincsSpec.loadLE32
    rw [List.getD_eq_getElem _ _ (by rw [bytesToList_len4]; decide),
        List.getD_eq_getElem _ _ (by rw [bytesToList_len4]; decide),
        List.getD_eq_getElem _ _ (by rw [bytesToList_len4]; decide),
        List.getD_eq_getElem _ _ (by rw [bytesToList_len4]; decide)]
    unfold bytesToList; simp only [List.getElem_map]; rfl
  have hv_nat : v.val = (BlincsSpec.loadLE32 (bytesToList raw) 0).toNat :=
    congrArg UInt32.toNat hv_eq
  step as ⟨i, hi, _⟩
  step as ⟨i1, hi1, hi1_bv⟩
  step as ⟨ver, hver⟩
  have hver_val : ver.val = (v.val >>> 27) &&& 31 := by
    rw [hver, UScalar.cast_val_eq]
    have h1 : i1.val = (v.val >>> 27) &&& 31 := by
      have := congrArg BitVec.toNat hi1_bv
      simpa [BitVec.toNat_and, hi] using this
    rw [h1]; change ((v.val >>> 27) &&& 31) % 2 ^ 8 = _
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_right (by decide))
  unfold BlincsSpec.shapeFromBytes
  have hlen4 : (bytesToList raw).length = 4 := bytesToList_len 4 raw
  simp only [hlen4, ne_eq, not_true_eq_false, ↓reduceIte, ← hv_nat]
  by_cases hne1 : ver != 1#u8
  · rw [ite_eq_left_iff.mpr (fun h => absurd hne1 h)]; apply wp_ok
    have hvne : (v.val >>> 27) &&& 31 ≠ 1 := by
      intro h
      have hne : ver ≠ 1#u8 := by simpa [bne_iff_ne] using hne1
      have h1v : (1#u8).val = 1 := rfl
      exact hne (UScalar.eq_of_val_eq (by omega))
    simp [hvne]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hne1)]
    have hver1 : ver.val = 1 := by simpa [bne_iff_ne] using hne1
    have hveq1 : (v.val >>> 27) &&& 31 = 1 := by omega
    simp only [hveq1, not_true_eq_false, ↓reduceIte]
    step as ⟨i2, hi2, _⟩; step as ⟨i3, hi3, hi3_bv⟩
    have hi3v : i3.val = (v.val >>> 26) &&& 1 := by
      have := congrArg BitVec.toNat hi3_bv; simpa [BitVec.toNat_and, hi2] using this
    by_cases hbit26 : i3 != 0#u32
    · rw [ite_eq_left_iff.mpr (fun h => absurd hbit26 h)]; apply wp_ok
      have hne0 : (v.val >>> 26) &&& 1 ≠ 0 := by
        intro h; have hne : i3 ≠ 0#u32 := by simpa [bne_iff_ne] using hbit26
        have h0v : (0#u32).val = 0 := rfl
        exact hne (UScalar.eq_of_val_eq (by omega))
      simp only [hne0, not_false_eq_true, ↓reduceIte]
    rw [ite_eq_right_iff.mpr (fun h => absurd h hbit26)]
    have hi3z : (v.val >>> 26) &&& 1 = 0 := by
      have hv0 : i3.val = 0 := by simpa [bne_iff_ne] using hbit26
      omega
    simp only [hi3z, not_true_eq_false, ↓reduceIte]
    step as ⟨i4, hi4, hi4_bv⟩
    have hi4v : i4.val = v.val &&& 3 := by
      have := congrArg BitVec.toNat hi4_bv; simpa [BitVec.toNat_and] using this
    have hi4_le : i4.val ≤ 3 := by rw [hi4v]; exact Nat.and_le_right
    have hi4_lt : i4.val + 1 ≤ U32.max := by
      have : U32.max = 2 ^ 32 - 1 := by simp [U32.max, U32.numBits]
      omega
    step as ⟨i5, hi5⟩; step as ⟨d, hd⟩
    step as ⟨i6, hi6, _⟩; step as ⟨i7, hi7, hi7_bv⟩; step as ⟨h0, hh0⟩
    step as ⟨i9, hi9, _⟩; step as ⟨i10, hi10, hi10_bv⟩; step as ⟨h1, hh1⟩
    step as ⟨i12, hi12, _⟩; step as ⟨i13, hi13, hi13_bv⟩; step as ⟨h2, hh2⟩
    step as ⟨i15, hi15, _⟩; step as ⟨i16, hi16, hi16_bv⟩; step as ⟨h3, hh3⟩
    have hdv : d.val = (v.val &&& 3) + 1 := by
      rw [hd, UScalar.cast_val_eq, hi5, hi4v]
      change ((v.val &&& 3) + 1) % 2 ^ 8 = _
      exact Nat.mod_eq_of_lt (by omega)
    have hh0v : h0.val = (v.val >>> 2) &&& 63 := by
      have := congrArg BitVec.toNat hi7_bv
      have hi7v : i7.val = (v.val >>> 2) &&& 63 := by simpa [BitVec.toNat_and, hi6] using this
      rw [hh0, UScalar.cast_val_eq, hi7v]; exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_right (by decide))
    have hh1v : h1.val = (v.val >>> 8) &&& 63 := by
      have := congrArg BitVec.toNat hi10_bv
      have hi10v : i10.val = (v.val >>> 8) &&& 63 := by simpa [BitVec.toNat_and, hi9] using this
      rw [hh1, UScalar.cast_val_eq, hi10v]; exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_right (by decide))
    have hh2v : h2.val = (v.val >>> 14) &&& 63 := by
      have := congrArg BitVec.toNat hi13_bv
      have hi13v : i13.val = (v.val >>> 14) &&& 63 := by simpa [BitVec.toNat_and, hi12] using this
      rw [hh2, UScalar.cast_val_eq, hi13v]; exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_right (by decide))
    have hh3v : h3.val = (v.val >>> 20) &&& 63 := by
      have := congrArg BitVec.toNat hi16_bv
      have hi16v : i16.val = (v.val >>> 20) &&& 63 := by simpa [BitVec.toNat_and, hi15] using this
      rw [hh3, UScalar.cast_val_eq, hi16v]; exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_right (by decide))
    -- Unroll `validate_parts_loop` for i = 0, 1, 2, 3, 4 directly via `loop.spec_decr_nat`!
    unfold shape.Shape.validate_parts shape.Shape.validate_parts_loop
    let h_arr := Array.make 4#usize [h0, h1, h2, h3]
    let slotOk (k : Nat) : Bool :=
      let hk := if k == 0 then h0.val else if k == 1 then h1.val else if k == 2 then h2.val else h3.val
      if k < d.val then decide (1 ≤ hk) && decide (hk ≤ 40) else hk == 0
    let partialSum (n : Nat) : Nat :=
      (if 0 < n ∧ 0 < d.val then h0.val else 0) +
      (if 1 < n ∧ 1 < d.val then h1.val else 0) +
      (if 2 < n ∧ 2 < d.val then h2.val else 0) +
      (if 3 < n ∧ 3 < d.val then h3.val else 0)
    have h40 : shape.MAX_LAYER_HEIGHT.val = 40 := by unfold shape.MAX_LAYER_HEIGHT; rfl
    have h4l : shape.MAX_HT_LAYERS.val = 4 := by unfold shape.MAX_HT_LAYERS; rfl
    have hmin : shape.MIN_TOTAL_HEIGHT.val = 8 := by unfold shape.MIN_TOTAL_HEIGHT; rfl
    have hmaxh : shape.MAX_TOTAL_HEIGHT.val = 46 := by unfold shape.MAX_TOTAL_HEIGHT; rfl
    apply loop.spec_decr_nat
      (inv := fun p => ∃ (hi : p.2.val ≤ 4),
        p.1.val = partialSum p.2.val ∧
        (∀ k, k < p.2.val → slotOk k = true))
      (measure := fun p => 4 - p.2.val)
    · intro ⟨tot, idx⟩ ⟨hidx, htot, hprev⟩
      dsimp only at hidx htot hprev
      unfold shape.Shape.validate_parts_loop.body
      by_cases hlt4 : idx < shape.MAX_HT_LAYERS
      · simp only [hlt4, ↓reduceIte]
        have hidxv : idx.val < 4 := by have : idx.val < shape.MAX_HT_LAYERS.val := hlt4; omega
        step as ⟨du, hdu⟩
        have hduv : du.val = d.val := hdu ▸ cast_usize_val d (by omega)
        have hget : (h_arr.val[idx.val]'(by have h : h_arr.val.length = 4 := h_arr.property; omega)).val =
            if idx.val == 0 then h0.val else if idx.val == 1 then h1.val else if idx.val == 2 then h2.val else h3.val := by
          have hcases : idx.val = 0 ∨ idx.val = 1 ∨ idx.val = 2 ∨ idx.val = 3 := by omega
          rcases hcases with heq | heq | heq | heq <;> simp [h_arr, Array.make, heq]
        have hbad_none : slotOk idx.val = false →
            (let hs := [(v.val >>> 2) &&& 63, (v.val >>> 8) &&& 63, (v.val >>> 14) &&& 63, (v.val >>> 20) &&& 63]
             let okSlot (i : Nat) : Bool := if i < (v.val &&& 3) + 1 then 1 ≤ hs.getD i 0 && hs.getD i 0 ≤ 40 else hs.getD i 0 == 0
             okSlot 0 && okSlot 1 && okSlot 2 && okSlot 3) = false := by
          intro hfalse
          have hcases : idx.val = 0 ∨ idx.val = 1 ∨ idx.val = 2 ∨ idx.val = 3 := by omega
          rcases hcases with heq | heq | heq | heq
          · rw [heq] at hfalse; unfold slotOk at hfalse
            have h0f : (if 0 < (v.val &&& 3) + 1 then decide (1 ≤ ((v.val >>> 2) &&& 63)) && decide (((v.val >>> 2) &&& 63) ≤ 40) else (((v.val >>> 2) &&& 63) == 0)) = false := by
              rw [← hdv, ← hh0v]; simpa using hfalse
            dsimp only; simp only [List.getD_cons_zero, h0f, Bool.false_and]
          · rw [heq] at hfalse; unfold slotOk at hfalse
            have h1f : (if 1 < (v.val &&& 3) + 1 then decide (1 ≤ ((v.val >>> 8) &&& 63)) && decide (((v.val >>> 8) &&& 63) ≤ 40) else (((v.val >>> 8) &&& 63) == 0)) = false := by
              rw [← hdv, ← hh1v]; simpa using hfalse
            dsimp only; simp only [List.getD_cons_succ, List.getD_cons_zero, h1f, Bool.and_false, Bool.false_and]
          · rw [heq] at hfalse; unfold slotOk at hfalse
            have h2f : (if 2 < (v.val &&& 3) + 1 then decide (1 ≤ ((v.val >>> 14) &&& 63)) && decide (((v.val >>> 14) &&& 63) ≤ 40) else (((v.val >>> 14) &&& 63) == 0)) = false := by
              rw [← hdv, ← hh2v]; simpa using hfalse
            dsimp only; simp only [List.getD_cons_succ, List.getD_cons_zero, h2f, Bool.and_false, Bool.false_and]
          · rw [heq] at hfalse; unfold slotOk at hfalse
            have h3f : (if 3 < (v.val &&& 3) + 1 then decide (1 ≤ ((v.val >>> 20) &&& 63)) && decide (((v.val >>> 20) &&& 63) ≤ 40) else (((v.val >>> 20) &&& 63) == 0)) = false := by
              rw [← hdv, ← hh3v]; simpa using hfalse
            dsimp only; simp only [List.getD_cons_succ, List.getD_cons_zero, h3f, Bool.and_false]
        by_cases hlt_d : idx < du
        · simp only [hlt_d, ↓reduceIte]; have hlt_dv : idx.val < d.val := by have : idx.val < du.val := hlt_d; omega
          step as ⟨hv, hhv⟩
          have hvv : hv.val = (if idx.val == 0 then h0.val else if idx.val == 1 then h1.val else if idx.val == 2 then h2.val else h3.val) := by
            rw [hhv, hget]
          by_cases hz : hv = 0#u8
          · simp only [hz, ↓reduceIte]; apply wp_ok
            have hfalse : slotOk idx.val = false := by
              unfold slotOk; simp only [hlt_dv, ↓reduceIte, ← hvv, hz]; decide
            have hb := hbad_none hfalse; simp only [hb, Bool.not_false, ↓reduceIte]
          · simp only [hz, ↓reduceIte]
            by_cases hgt40 : hv > shape.MAX_LAYER_HEIGHT
            · simp only [hgt40, ↓reduceIte]; apply wp_ok
              have hgt40v : hv.val > 40 := by have : hv.val > shape.MAX_LAYER_HEIGHT.val := hgt40; omega
              have hfalse : slotOk idx.val = false := by
                unfold slotOk; simp only [hlt_dv, ↓reduceIte, ← hvv]
                have : decide (hv.val ≤ 40) = false := by simp; omega
                simp [this]
              have hb := hbad_none hfalse; simp only [hb, Bool.not_false, ↓reduceIte]
            · simp only [hgt40, ↓reduceIte]
              have hhv1 : 1 ≤ hv.val := by
                have hne : hv.val ≠ 0 := fun h => hz (UScalar.eq_of_val_eq h)
                omega
              have hhv40 : hv.val ≤ 40 := by have : ¬ (hv.val > shape.MAX_LAYER_HEIGHT.val) := hgt40; omega
              have htot_le : tot.val ≤ 160 := by
                rw [htot]; unfold partialSum
                have hh0b : h0.val < 64 := by rw [hh0v]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
                have hh1b : h1.val < 64 := by rw [hh1v]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
                have hh2b : h2.val < 64 := by rw [hh2v]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
                have hh3b : h3.val < 64 := by rw [hh3v]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
                have h0_40 : 0 < idx.val ∧ 0 < d.val → h0.val ≤ 40 := fun h => by
                  have := hprev 0 h.1; unfold slotOk at this; simp [h.2] at this; exact this.2
                have h1_40 : 1 < idx.val ∧ 1 < d.val → h1.val ≤ 40 := fun h => by
                  have := hprev 1 h.1; unfold slotOk at this; simp [h.2] at this; exact this.2
                have h2_40 : 2 < idx.val ∧ 2 < d.val → h2.val ≤ 40 := fun h => by
                  have := hprev 2 h.1; unfold slotOk at this; simp [h.2] at this; exact this.2
                split_ifs <;> omega
              step as ⟨hv16, hhv16⟩
              have hhv16v : hv16.val = hv.val := by
                rw [hhv16, UScalar.cast_val_eq]; change hv.val % 2 ^ 16 = hv.val; exact Nat.mod_eq_of_lt (by omega)
              step as ⟨tot1, htot1⟩; step as ⟨idx1, hidx1⟩
              refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
              · rw [htot1, htot, hhv16v, hidx1, hvv]
                unfold partialSum
                have hcases : idx.val = 0 ∨ idx.val = 1 ∨ idx.val = 2 ∨ idx.val = 3 := by omega
                rcases hcases with heq | heq | heq | heq <;> simp [heq] <;> omega
              · intro k hk
                by_cases hkeq : k = idx.val
                · subst hkeq; unfold slotOk; dsimp only; rw [← hvv]; simp [hlt_dv, hhv1, hhv40]
                · exact hprev k (by omega)
        · simp only [hlt_d, ↓reduceIte]; have hge_dv : ¬ (idx.val < d.val) := by have : ¬ (idx.val < du.val) := hlt_d; omega
          step as ⟨hv, hhv⟩
          have hvv : hv.val = (if idx.val == 0 then h0.val else if idx.val == 1 then h1.val else if idx.val == 2 then h2.val else h3.val) := by
            rw [hhv, hget]
          by_cases hnz : hv != 0#u8
          · rw [ite_eq_left_iff.mpr (fun h => absurd hnz h)]; apply wp_ok
            have hfalse : slotOk idx.val = false := by
              unfold slotOk; simp only [hge_dv, ↓reduceIte, ← hvv]
              have hne : hv.val ≠ 0 := by simpa [bne_iff_ne] using hnz
              simp [hne]
            have hb := hbad_none hfalse; simp only [hb, Bool.not_false, ↓reduceIte]
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hnz)]
            have hv0 : hv.val = 0 := by simpa [bne_iff_ne] using hnz
            step as ⟨idx1, hidx1⟩
            refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
            · rw [htot, hidx1]; unfold partialSum
              have hcases : idx.val = 0 ∨ idx.val = 1 ∨ idx.val = 2 ∨ idx.val = 3 := by omega
              rcases hcases with heq | heq | heq | heq <;> simp [heq] <;> omega
            · intro k hk
              by_cases hkeq : k = idx.val
              · subst hkeq; unfold slotOk; dsimp only; rw [← hvv]; simp [hge_dv, hv0]
              · exact hprev k (by omega)
      · simp only [hlt4, ↓reduceIte]
        have hi4_eq : idx.val = 4 := by have : ¬ (idx.val < shape.MAX_HT_LAYERS.val) := hlt4; omega
        have hall_ok : slotOk 0 = true ∧ slotOk 1 = true ∧ slotOk 2 = true ∧ slotOk 3 = true :=
          ⟨hprev 0 (by omega), hprev 1 (by omega), hprev 2 (by omega), hprev 3 (by omega)⟩
        have hok_spec : (let hs := [(v.val >>> 2) &&& 63, (v.val >>> 8) &&& 63, (v.val >>> 14) &&& 63, (v.val >>> 20) &&& 63]
          let okSlot (i : Nat) : Bool := if i < (v.val &&& 3) + 1 then 1 ≤ hs.getD i 0 && hs.getD i 0 ≤ 40 else hs.getD i 0 == 0
          okSlot 0 && okSlot 1 && okSlot 2 && okSlot 3) = true := by
          have ⟨s0, s1, s2, s3⟩ := hall_ok
          unfold slotOk at s0 s1 s2 s3
          dsimp only; rw [← hdv, ← hh0v, ← hh1v, ← hh2v, ← hh3v]
          simp only [List.getD_cons_zero, List.getD_cons_succ]
          simpa using And.intro (And.intro (And.intro s0 s1) s2) s3
        have htot_eq : tot.val =
            (if 0 < d.val then h0.val else 0) + (if 1 < d.val then h1.val else 0) +
            (if 2 < d.val then h2.val else 0) + (if 3 < d.val then h3.val else 0) := by
          rw [htot, hi4_eq]; unfold partialSum; simp
        step as ⟨min16, hmin16⟩
        have hmin16v : min16.val = 8 := by rw [hmin16, UScalar.cast_val_eq, hmin]; rfl
        by_cases hlt8 : tot < min16
        · simp only [hlt8, ↓reduceIte]; step*
          have hlt8v : tot.val < 8 := by have : tot.val < min16.val := hlt8; omega
          rw [hok_spec]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ← hdv, ← hh0v, ← hh1v, ← hh2v, ← hh3v, ← htot_eq, hlt8v, decide_true, Bool.true_or]
        · simp only [hlt8, ↓reduceIte]
          have hge8v : 8 ≤ tot.val := by have : ¬ (tot.val < min16.val) := hlt8; omega
          step as ⟨max16, hmax16⟩
          have hmax16v : max16.val = 46 := by rw [hmax16, UScalar.cast_val_eq, hmaxh]; rfl
          by_cases hgt46 : tot > max16
          · simp only [hgt46, ↓reduceIte]; step*
            have hgt46v : tot.val > 46 := by have : tot.val > max16.val := hgt46; omega
            rw [hok_spec]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ← hdv, ← hh0v, ← hh1v, ← hh2v, ← hh3v, ← htot_eq, hgt46v, decide_true, Bool.or_true]
          · simp only [hgt46, ↓reduceIte]
            have hle46v : tot.val ≤ 46 := by have : ¬ (tot.val > max16.val) := hgt46; omega
            step as ⟨th, hth⟩
            have hthv : th.val = tot.val := by
              rw [hth, UScalar.cast_val_eq]; change tot.val % 2 ^ 8 = tot.val; exact Nat.mod_eq_of_lt (by omega)
            have hvalid_base : 1 ≤ d.val ∧ d.val ≤ 4 ∧ 8 ≤ th.val ∧ th.val ≤ 46 ∧
                (∀ k (hk : k < 4),
                  if k < d.val then 1 ≤ (h_arr.val[k]'(by have h : h_arr.val.length = 4 := h_arr.property; omega)).val ∧
                                      (h_arr.val[k]'(by have h : h_arr.val.length = 4 := h_arr.property; omega)).val ≤ 40
                  else (h_arr.val[k]'(by have h : h_arr.val.length = 4 := h_arr.property; omega)).val = 0) ∧
                th.val = (if 0 < d.val then h0.val else 0) + (if 1 < d.val then h1.val else 0) +
                         (if 2 < d.val then h2.val else 0) + (if 3 < d.val then h3.val else 0) := by
              refine ⟨by omega, by omega, by omega, by omega, ?_, by omega⟩
              intro k hk
              have hslotk := hprev k (by omega)
              unfold slotOk at hslotk
              have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
              by_cases hkd : k < d.val <;>
                (rcases hcases with rfl | rfl | rfl | rfl <;> simpa [h_arr, Array.make, hkd] using hslotk)
            have hnot_lt8 : ¬ (tot.val < 8) := by omega
            have hnot_gt46 : ¬ (tot.val > 46) := by omega
            refine ⟨hvalid_base, ?_⟩
            rw [hok_spec]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ← hdv, ← hh0v, ← hh1v, ← hh2v, ← hh3v, ← htot_eq,
              hnot_lt8, hnot_gt46, decide_false, Bool.false_or]
            unfold shapeToSpec; simp [Array.make, hthv]
    · exact ⟨Nat.zero_le _, by unfold partialSum; rfl, fun k hk => absurd hk (Nat.not_lt_zero k)⟩

private def shapeResToOpt : core.result.Result shape.Shape shape.InvalidShape → Option shape.Shape
  | .Ok s => some s
  | .Err _ => none

private theorem wp_exists_ok {α : Type _} {m : Result α} {p : α → Prop} (h : m ⦃ p ⦄) :
    ∃ x, m = ok x ∧ p x := by
  cases m with
  | ret x => exact ⟨x, rfl, (WP.spec_ok x).mp h⟩
  | vis e k => exact False.elim ((WP.spec_vis e k).mp h)
  | div => exact False.elim (WP.spec_div.mp h)

-- ========================================================================== --
-- 3. `verified_path.parse_and_validate_header` ≡ `BlincsSpec.parseHeaderSpec` --
-- ========================================================================== --

def ParsedHeaderValid (h : verified_path.ParsedHeader) : Prop :=
  ShapeValid h.shape

theorem rust_parse_and_validate_header_spec (sig : Slice Std.U8) :
    verified_path.parse_and_validate_header sig ⦃ res =>
      match res with
      | some hdr =>
        ParsedHeaderValid hdr ∧
        sig.val.length = (shapeToSpec hdr.shape).sigLen ∧
        BlincsSpec.parseHeaderSpec (sliceToList sig) = some (parsedHeaderToSpec hdr)
      | none =>
        BlincsSpec.parseHeaderSpec (sliceToList sig) = none ⦄ := by
  unfold verified_path.parse_and_validate_header BlincsSpec.parseHeaderSpec
  have hmax := usize_max_ge
  have hsig_len : (sliceToList sig).length = sig.val.length := sliceToList_length sig
  have hsig_len_val : (Slice.len sig).val = sig.val.length := Slice.len_val sig
  have hbase : shape.BASE_HEADER_LEN.val = 68 := by unfold shape.BASE_HEADER_LEN; rfl
  by_cases hlt68 : Slice.len sig < shape.BASE_HEADER_LEN
  · simp only [hlt68, ↓reduceIte]; apply wp_ok
    have hlt : sig.val.length < 68 := by have : (Slice.len sig).val < shape.BASE_HEADER_LEN.val := hlt68; omega
    simp [hsig_len, hlt]
  · simp only [hlt68, ↓reduceIte]
    have hge68 : 68 ≤ sig.val.length := by have : ¬ ((Slice.len sig).val < shape.BASE_HEADER_LEN.val) := hlt68; omega
    have hge68s : ¬ ((sliceToList sig).length < 68) := by omega
    simp only [hge68s, ↓reduceIte]
    step as ⟨b0, hb0⟩; step as ⟨b1, hb1⟩; step as ⟨b2, hb2⟩; step as ⟨b3, hb3⟩
    have hraw_eq : bytesToList (Array.make 4#usize [b0, b1, b2, b3]) = (sliceToList sig).take 4 := by
      apply bytesToList_ext 4 rfl (by rw [List.length_take, hsig_len]; omega)
      intro k hk4
      rw [List.getElem_take]
      have hmap : (sliceToList sig)[k]'(by rw [hsig_len]; omega) = u8ToUInt8 (sig.val[k]'(by omega)) := by
        unfold sliceToList; exact List.getElem_map _
      rw [hmap]
      have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hcases with rfl | rfl | rfl | rfl <;> simp [Array.make, hb0, hb1, hb2, hb3]
    step with rust_shape_from_bytes_spec as ⟨r, hr⟩
    rw [hraw_eq] at hr
    cases r with
    | Err _ =>
      simp only; apply wp_ok; simp [hr]
    | Ok s =>
      have ⟨hsv, hsh_eq⟩ := hr
      simp only [hsh_eq]
      step with rust_shape_sig_len_spec s hsv as ⟨slen, hslen, hslen_le⟩
      by_cases hne_len : Slice.len sig != slen
      · rw [ite_eq_left_iff.mpr (fun h => absurd hne_len h)]; apply wp_ok
        have hne : (sliceToList sig).length ≠ (shapeToSpec s).sigLen := by
          intro h
          have hne' : Slice.len sig ≠ slen := by simpa [bne_iff_ne] using hne_len
          exact hne' (UScalar.eq_of_val_eq (by omega))
        simp [hne]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hne_len)]
        have hlen_eq : sig.val.length = (shapeToSpec s).sigLen := by
          have heq : sig.val.length = slen.val := by simpa [bne_iff_ne] using hne_len
          omega
        have hlen_spec : (sliceToList sig).length = (shapeToSpec s).sigLen := by omega
        simp only [hlen_spec, ne_eq, not_true_eq_false, ↓reduceIte]
        have hkey32 : shape.KEY_LEN.val = 32 := by unfold shape.KEY_LEN; rfl
        have hcopy_pr :
            verified_path.parse_and_validate_header_loop sig (Array.repeat 32#usize 0#u8) (Array.repeat 32#usize 0#u8) 0#usize ⦃ pr =>
              bytesToList pr.1 = ((sliceToList sig).drop 4).take 32 ∧
              bytesToList pr.2 = ((sliceToList sig).drop 36).take 32 ⦄ := by
          unfold verified_path.parse_and_validate_header_loop
          apply loop.spec_decr_nat
            (inv := fun q => ∃ (hi : q.2.2.val ≤ 32),
              ∀ k (hk : k < q.2.2.val),
                (q.1.val[k]'(by have h : q.1.val.length = 32 := q.1.property; omega)) = sig.val[4 + k]'(by omega) ∧
                (q.2.1.val[k]'(by have h : q.2.1.val.length = 32 := q.2.1.property; omega)) = sig.val[36 + k]'(by omega))
            (measure := fun q => 32 - q.2.2.val)
          · intro ⟨p, r1, i⟩ ⟨hi, hinv⟩
            dsimp only at hi hinv
            unfold verified_path.parse_and_validate_header_loop.body
            by_cases hlt : i < shape.KEY_LEN
            · simp only [hlt, ↓reduceIte]; have hiv : i.val < 32 := by have : i.val < shape.KEY_LEN.val := hlt; omega
              step*
              refine ⟨⟨by omega, ?_⟩, by omega⟩
              intro k hk
              by_cases hki : k = i.val
              · subst hki; refine ⟨?_, ?_⟩
                · rw [a_post, array_set_get_self, i2_post]; congr 1
                · rw [a1_post, array_set_get_self, i4_post]; congr 1
              · have ⟨hp0, hr0⟩ := hinv k (by omega)
                exact ⟨by rw [a_post, array_set_get_ne _ _ _ _ _ (by omega)]; exact hp0,
                       by rw [a1_post, array_set_get_ne _ _ _ _ _ (by omega)]; exact hr0⟩
            · simp only [hlt, ↓reduceIte]; apply wp_ok
              have hi32 : i.val = 32 := by have : ¬ (i.val < shape.KEY_LEN.val) := hlt; omega
              constructor
              · apply bytesToList_ext 32 rfl (by rw [List.length_take, List.length_drop, hsig_len]; omega)
                intro k hk32; rw [List.getElem_take, List.getElem_drop]
                have hmap : (sliceToList sig)[4 + k]'(by rw [hsig_len]; omega) =
                    u8ToUInt8 (sig.val[4 + k]'(by omega)) := by
                  unfold sliceToList; exact List.getElem_map _
                rw [hmap, (hinv k (by omega)).1]
              · apply bytesToList_ext 32 rfl (by rw [List.length_take, List.length_drop, hsig_len]; omega)
                intro k hk32; rw [List.getElem_take, List.getElem_drop]
                have hmap : (sliceToList sig)[36 + k]'(by rw [hsig_len]; omega) =
                    u8ToUInt8 (sig.val[36 + k]'(by omega)) := by
                  unfold sliceToList; exact List.getElem_map _
                rw [hmap, (hinv k (by omega)).2]
          · exact ⟨Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
        step with hcopy_pr as ⟨p1, r2, hp1, hr2⟩
        refine ⟨hsv, hlen_eq, ?_⟩
        unfold parsedHeaderToSpec; simp [hp1, hr2]

-- ========================================================================== --
-- 4. All 10 Design X Counter-Tweak Functions ≡ `BlincsSpec.t*`               --
-- ========================================================================== --

private theorem shl_val_of_lt (x : Std.U64) (s : Nat) (r : Std.U64)
    (hr : r.bv = x.bv <<< s) (hlt : x.val * 2 ^ s < 2 ^ 64) :
    r.val = x.val * 2 ^ s := by
  have := congrArg BitVec.toNat hr
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq] at this
  exact this.trans (Nat.mod_eq_of_lt hlt)

private theorem or_val_of_mul (x y r : Std.U64) (q s : Nat)
    (hr : r.bv = x.bv ||| y.bv) (hx : x.val = q * 2 ^ s) (hy : y.val < 2 ^ s) :
    r.val = x.val + y.val := by
  have h1 : r.val = x.val ||| y.val := by
    have := congrArg BitVec.toNat hr; simpa [BitVec.toNat_or] using this
  rw [h1, hx]
  exact nat_or_add_shift q y.val s hy

private theorem mul_pow2_add_mul (a b k d : Nat) :
    a * 2 ^ (k + d) + b * 2 ^ k = (a * 2 ^ d + b) * 2 ^ k := by
  rw [Nat.pow_add, Nat.add_mul, Nat.mul_comm (2 ^ k) (2 ^ d), ← Nat.mul_assoc]

private theorem mul_pow2_add_one (a k d : Nat) :
    a * 2 ^ (k + d) + 2 ^ k = (a * 2 ^ d + 1) * 2 ^ k := by
  have := mul_pow2_add_mul a 1 k d; rwa [Nat.one_mul] at this

@[step]
theorem rust_shape_hi6_spec (x : Std.U64) (hx : x.val < 2 ^ 46) :
    shape.hi6 x ⦃ r => r.val = BlincsSpec.hi6 x.val ⦄ := by
  unfold shape.hi6 BlincsSpec.hi6; step*

@[step]
theorem rust_shape_m40_spec :
    shape.M40 ⦃ m => m.val = 2 ^ 40 - 1 ⦄ := by
  unfold shape.M40; step*

private theorem and_m40_eq_lo40 (x m : Std.U64) (hm : m.val = 2 ^ 40 - 1) (r : Std.U64)
    (hr : r.bv = x.bv &&& m.bv) :
    r.val = BlincsSpec.lo40 x.val ∧ r.val < 2 ^ 40 := by
  have h1 : r.val = x.val &&& (2 ^ 40 - 1) := by
    have := congrArg BitVec.toNat hr
    simpa [BitVec.toNat_and, hm] using this
  rw [Nat.and_two_pow_sub_one_eq_mod] at h1
  exact ⟨h1, by rw [h1]; exact Nat.mod_lt _ (by decide)⟩

@[step]
theorem rust_shape_t_kdf_spec (dom : Std.U8) (tag : Std.U64) (hd : dom.val < 16) (ht : tag.val < 2 ^ 47) :
    shape.t_kdf dom tag ⦃ r => u64ToUInt64 r = UInt64.ofNat (BlincsSpec.tKdf dom.val tag.val) ∧ r.val = BlincsSpec.tKdf dom.val tag.val ⦄ := by
  unfold shape.t_kdf BlincsSpec.tKdf
  step*
  have hi_v : i.val = 2 ^ 54 := by
    have h := shl_val_of_lt 1#u64 54 i i_post1 (mul_pow2_lt 1 54 1 64 (by decide) (by decide))
    rwa [show (1#u64).val = 1 from rfl, Nat.one_mul] at h
  have hi1_v : i1.val = 5 * 2 ^ 51 := shl_val_of_lt 5#u64 51 i1 i1_post1 (mul_pow2_lt 5 51 3 64 (by decide) (by decide))
  have hi2_v : i2.val = 2 ^ 54 + 5 * 2 ^ 51 := by
    have := or_val_of_mul i i1 i2 1 54 i2_post1 (by rw [hi_v, Nat.one_mul]) (by rw [hi1_v]; exact mul_pow2_lt 5 51 3 54 (by decide) (by decide))
    rw [this, hi_v, hi1_v]
  have hi3_v : i3.val = dom.val := i3_post ▸ cast_u64_val dom (by omega)
  have hi4_v : i4.val = dom.val * 2 ^ 47 := hi3_v ▸ shl_val_of_lt i3 47 i4 i4_post1 (by rw [hi3_v]; exact mul_pow2_lt _ 47 4 64 hd (by decide))
  have h13 : 2 ^ 54 + 5 * 2 ^ 51 = 13 * 2 ^ 51 := by
    rw [← Nat.one_mul (2 ^ 54)]; exact mul_pow2_add_mul 1 5 51 3
  have hi5_v : i5.val = 2 ^ 54 + 5 * 2 ^ 51 + dom.val * 2 ^ 47 := by
    have := or_val_of_mul i2 i4 i5 13 51 i5_post1 (by rw [hi2_v, h13]) (by rw [hi4_v]; exact mul_pow2_lt _ 47 4 51 hd (by decide))
    rw [this, hi2_v, hi4_v]
  have hres : (i5 ||| tag).val = 2 ^ 54 + 5 * 2 ^ 51 + dom.val * 2 ^ 47 + tag.val := by
    have hmul : i5.val = (13 * 16 + dom.val) * 2 ^ 47 := by
      rw [hi5_v, h13]; exact mul_pow2_add_mul 13 dom.val 47 4
    have := or_val_of_mul i5 tag (i5 ||| tag) (13 * 16 + dom.val) 47 rfl hmul ht
    rw [this, hi5_v]
  exact ⟨u64_ofNat_eq hres, hres⟩

@[step]
theorem rust_shape_T_K_MSG_spec :
    shape.T_K_MSG ⦃ r => u64ToUInt64 r = UInt64.ofNat (BlincsSpec.tKdf 12 0) ⦄ := by
  unfold shape.T_K_MSG
  step with rust_shape_t_kdf_spec 12#u8 0#u64 (by decide) (by decide) as ⟨r, hr, _⟩
  exact hr

@[step]
theorem rust_shape_T_H_MSG_X_spec :
    shape.T_H_MSG_X ⦃ r => u64ToUInt64 r = UInt64.ofNat (BlincsSpec.tKdf 1 0) ⦄ := by
  unfold shape.T_H_MSG_X
  step with rust_shape_t_kdf_spec 1#u8 0#u64 (by decide) (by decide) as ⟨r, hr, _⟩
  exact hr

@[step]
theorem rust_shape_t_wots_chain_spec (layer : Std.U8) (pos : Std.U64) (chain step_ : Std.U8)
    (hl : layer.val < 4) (hp : pos.val < 2 ^ 46) (hc : chain.val < 64) (hs : step_.val < 4) :
    shape.t_wots_chain layer pos chain step_ ⦃ r =>
      u64ToUInt64 r = UInt64.ofNat (BlincsSpec.tWotsChain layer.val pos.val chain.val step_.val) ∧
      r.val = BlincsSpec.tWotsChain layer.val pos.val chain.val step_.val ⦄ := by
  unfold shape.t_wots_chain BlincsSpec.tWotsChain
  step*
  have hi1_v : i1.val = 2 ^ 54 := by
    have h := shl_val_of_lt 1#u64 54 i1 i1_post1 (mul_pow2_lt 1 54 1 64 (by decide) (by decide))
    rwa [show (1#u64).val = 1 from rfl, Nat.one_mul] at h
  have hi2_v : i2.val = BlincsSpec.hi6 pos.val + 2 ^ 54 := by
    have := or_val_of_mul i i1 i2 (pos.val / 2 ^ 40) 58 i2_post1 i_post (by rw [hi1_v]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [this, i_post, hi1_v]
  have hi3_v : i3.val = layer.val := i3_post ▸ cast_u64_val layer (by omega)
  have hi4_v : i4.val = layer.val * 2 ^ 49 := hi3_v ▸ shl_val_of_lt i3 49 i4 i4_post1 (by rw [hi3_v]; exact mul_pow2_lt _ 49 2 64 hl (by decide))
  have hm2 : i2.val = (pos.val / 2 ^ 40 * 16 + 1) * 2 ^ 54 := by
    rw [hi2_v]; unfold BlincsSpec.hi6; exact mul_pow2_add_one (pos.val / 2 ^ 40) 54 4
  have hi5_v : i5.val = BlincsSpec.hi6 pos.val + 2 ^ 54 + layer.val * 2 ^ 49 := by
    have := or_val_of_mul i2 i4 i5 (pos.val / 2 ^ 40 * 16 + 1) 54 i5_post1 hm2 (by rw [hi4_v]; exact mul_pow2_lt _ 49 2 54 hl (by decide))
    rw [this, hi2_v, hi4_v]
  have ⟨hi7_v, hi7_lt⟩ := and_m40_eq_lo40 pos i6 i6_post i7 i7_post1
  have hi8_v : i8.val = BlincsSpec.lo40 pos.val * 2 ^ 8 := hi7_v ▸ shl_val_of_lt i7 8 i8 i8_post1 (by rw [hi7_v]; exact mul_pow2_lt _ 8 40 64 (hi7_v ▸ hi7_lt) (by decide))
  have hm5 : i5.val = ((pos.val / 2 ^ 40 * 16 + 1) * 32 + layer.val) * 2 ^ 49 := by
    rw [hi5_v, ← hi2_v, hm2]; exact mul_pow2_add_mul _ layer.val 49 5
  have hi9_v : i9.val = BlincsSpec.hi6 pos.val + 2 ^ 54 + layer.val * 2 ^ 49 + BlincsSpec.lo40 pos.val * 2 ^ 8 := by
    have := or_val_of_mul i5 i8 i9 ((pos.val / 2 ^ 40 * 16 + 1) * 32 + layer.val) 49 i9_post1 hm5 (by rw [hi8_v]; exact mul_pow2_lt _ 8 40 49 (hi7_v ▸ hi7_lt) (by decide))
    rw [this, hi5_v, hi8_v]
  have hi10_v : i10.val = chain.val := i10_post ▸ cast_u64_val chain (by omega)
  have hi11_v : i11.val = chain.val * 4 := hi10_v ▸ shl_val_of_lt i10 2 i11 i11_post1 (by rw [hi10_v]; omega)
  have hm9 : i9.val = (((pos.val / 2 ^ 40 * 16 + 1) * 32 + layer.val) * 2 ^ 41 + BlincsSpec.lo40 pos.val) * 2 ^ 8 := by
    rw [hi9_v, ← hi5_v, hm5]; exact mul_pow2_add_mul _ (BlincsSpec.lo40 pos.val) 8 41
  have hi12_v : i12.val = BlincsSpec.hi6 pos.val + 2 ^ 54 + layer.val * 2 ^ 49 + BlincsSpec.lo40 pos.val * 2 ^ 8 + chain.val * 4 := by
    have := or_val_of_mul i9 i11 i12 (((pos.val / 2 ^ 40 * 16 + 1) * 32 + layer.val) * 2 ^ 41 + BlincsSpec.lo40 pos.val) 8 i12_post1 hm9 (by rw [hi11_v]; omega)
    rw [this, hi9_v, hi11_v]
  have hi13_v : i13.val = step_.val := i13_post ▸ cast_u64_val step_ (by omega)
  have hm12 : i12.val = ((((pos.val / 2 ^ 40 * 16 + 1) * 32 + layer.val) * 2 ^ 41 + BlincsSpec.lo40 pos.val) * 64 + chain.val) * 2 ^ 2 := by
    rw [hi12_v, ← hi9_v, hm9]; exact mul_pow2_add_mul _ chain.val 2 6
  have hres : (i12 ||| i13).val = BlincsSpec.hi6 pos.val + 2 ^ 54 + layer.val * 2 ^ 49 + BlincsSpec.lo40 pos.val * 2 ^ 8 + chain.val * 4 + step_.val := by
    have := or_val_of_mul i12 i13 (i12 ||| i13) ((((pos.val / 2 ^ 40 * 16 + 1) * 32 + layer.val) * 2 ^ 41 + BlincsSpec.lo40 pos.val) * 64 + chain.val) 2 rfl hm12 (by rw [hi13_v]; omega)
    rw [this, hi12_v, hi13_v]
  exact ⟨u64_ofNat_eq hres, hres⟩

@[step]
theorem rust_shape_t_wots_fold_spec (layer : Std.U8) (pos : Std.U64) (st : Std.U8)
    (hl : layer.val < 4) (hp : pos.val < 2 ^ 46) (hs : st.val < 512) :
    shape.t_wots_fold layer pos st ⦃ r =>
      u64ToUInt64 r = UInt64.ofNat (BlincsSpec.tWotsFold layer.val pos.val st.val) ∧
      r.val = BlincsSpec.tWotsFold layer.val pos.val st.val ⦄ := by
  unfold shape.t_wots_fold BlincsSpec.tWotsFold
  step*
  have hi1_v : i1.val = 2 ^ 54 := by
    have h := shl_val_of_lt 1#u64 54 i1 i1_post1 (mul_pow2_lt 1 54 1 64 (by decide) (by decide))
    rwa [show (1#u64).val = 1 from rfl, Nat.one_mul] at h
  have hi2_v : i2.val = BlincsSpec.hi6 pos.val + 2 ^ 54 := by
    have := or_val_of_mul i i1 i2 (pos.val / 2 ^ 40) 58 i2_post1 i_post (by rw [hi1_v]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [this, i_post, hi1_v]
  have hi3_v : i3.val = 2 * 2 ^ 51 := shl_val_of_lt 2#u64 51 i3 i3_post1 (mul_pow2_lt 2 51 2 64 (by decide) (by decide))
  have hm2 : i2.val = (pos.val / 2 ^ 40 * 16 + 1) * 2 ^ 54 := by
    rw [hi2_v]; unfold BlincsSpec.hi6; exact mul_pow2_add_one (pos.val / 2 ^ 40) 54 4
  have hi4_v : i4.val = BlincsSpec.hi6 pos.val + 2 ^ 54 + 2 * 2 ^ 51 := by
    have := or_val_of_mul i2 i3 i4 (pos.val / 2 ^ 40 * 16 + 1) 54 i4_post1 hm2 (by rw [hi3_v]; exact mul_pow2_lt 2 51 2 54 (by decide) (by decide))
    rw [this, hi2_v, hi3_v]
  have hi5_v : i5.val = layer.val := i5_post ▸ cast_u64_val layer (by omega)
  have hi6_v : i6.val = layer.val * 2 ^ 49 := hi5_v ▸ shl_val_of_lt i5 49 i6 i6_post1 (by rw [hi5_v]; exact mul_pow2_lt _ 49 2 64 hl (by decide))
  have hm4 : i4.val = ((pos.val / 2 ^ 40 * 16 + 1) * 8 + 2) * 2 ^ 51 := by
    rw [hi4_v, ← hi2_v, hm2]; exact mul_pow2_add_mul _ 2 51 3
  have hi7_v : i7.val = BlincsSpec.hi6 pos.val + 2 ^ 54 + 2 * 2 ^ 51 + layer.val * 2 ^ 49 := by
    have := or_val_of_mul i4 i6 i7 ((pos.val / 2 ^ 40 * 16 + 1) * 8 + 2) 51 i7_post1 hm4 (by rw [hi6_v]; exact mul_pow2_lt _ 49 2 51 hl (by decide))
    rw [this, hi4_v, hi6_v]
  have ⟨hi9_v, hi9_lt⟩ := and_m40_eq_lo40 pos i8 i8_post i9 i9_post1
  have hi10_v : i10.val = BlincsSpec.lo40 pos.val * 2 ^ 9 := hi9_v ▸ shl_val_of_lt i9 9 i10 i10_post1 (by rw [hi9_v]; exact mul_pow2_lt _ 9 40 64 (hi9_v ▸ hi9_lt) (by decide))
  have hm7 : i7.val = (((pos.val / 2 ^ 40 * 16 + 1) * 8 + 2) * 4 + layer.val) * 2 ^ 49 := by
    rw [hi7_v, ← hi4_v, hm4]; exact mul_pow2_add_mul _ layer.val 49 2
  have hi11_v : i11.val = BlincsSpec.hi6 pos.val + 2 ^ 54 + 2 * 2 ^ 51 + layer.val * 2 ^ 49 + BlincsSpec.lo40 pos.val * 2 ^ 9 := by
    have := or_val_of_mul i7 i10 i11 (((pos.val / 2 ^ 40 * 16 + 1) * 8 + 2) * 4 + layer.val) 49 i11_post1 hm7 (by rw [hi10_v]; exact mul_pow2_lt _ 9 40 49 (hi9_v ▸ hi9_lt) (by decide))
    rw [this, hi7_v, hi10_v]
  have hi12_v : i12.val = st.val := i12_post ▸ cast_u64_val st (by omega)
  have hm11 : i11.val = ((((pos.val / 2 ^ 40 * 16 + 1) * 8 + 2) * 4 + layer.val) * 2 ^ 40 + BlincsSpec.lo40 pos.val) * 2 ^ 9 := by
    rw [hi11_v, ← hi7_v, hm7]; exact mul_pow2_add_mul _ (BlincsSpec.lo40 pos.val) 9 40
  have hres : (i11 ||| i12).val = BlincsSpec.hi6 pos.val + 2 ^ 54 + 2 * 2 ^ 51 + layer.val * 2 ^ 49 + BlincsSpec.lo40 pos.val * 2 ^ 9 + st.val := by
    have := or_val_of_mul i11 i12 (i11 ||| i12) ((((pos.val / 2 ^ 40 * 16 + 1) * 8 + 2) * 4 + layer.val) * 2 ^ 40 + BlincsSpec.lo40 pos.val) 9 rfl hm11 (by rw [hi12_v]; omega)
    rw [this, hi11_v, hi12_v]
  exact ⟨u64_ofNat_eq hres, hres⟩

@[step]
theorem rust_shape_t_fors_fold_spec (j : Std.U64) (st : Std.U8) (hj : j.val < 2 ^ 46) (hs : st.val < 16) :
    shape.t_fors_fold j st ⦃ r =>
      u64ToUInt64 r = UInt64.ofNat (BlincsSpec.tForsFold j.val st.val) ∧
      r.val = BlincsSpec.tForsFold j.val st.val ⦄ := by
  unfold shape.t_fors_fold BlincsSpec.tForsFold
  step*
  have hi1_v : i1.val = 2 ^ 54 := by
    have h := shl_val_of_lt 1#u64 54 i1 i1_post1 (mul_pow2_lt 1 54 1 64 (by decide) (by decide))
    rwa [show (1#u64).val = 1 from rfl, Nat.one_mul] at h
  have hi2_v : i2.val = BlincsSpec.hi6 j.val + 2 ^ 54 := by
    have := or_val_of_mul i i1 i2 (j.val / 2 ^ 40) 58 i2_post1 i_post (by rw [hi1_v]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [this, i_post, hi1_v]
  have hi3_v : i3.val = 3 * 2 ^ 51 := shl_val_of_lt 3#u64 51 i3 i3_post1 (mul_pow2_lt 3 51 2 64 (by decide) (by decide))
  have hm2 : i2.val = (j.val / 2 ^ 40 * 16 + 1) * 2 ^ 54 := by
    rw [hi2_v]; unfold BlincsSpec.hi6; exact mul_pow2_add_one (j.val / 2 ^ 40) 54 4
  have hi4_v : i4.val = BlincsSpec.hi6 j.val + 2 ^ 54 + 3 * 2 ^ 51 := by
    have := or_val_of_mul i2 i3 i4 (j.val / 2 ^ 40 * 16 + 1) 54 i4_post1 hm2 (by rw [hi3_v]; exact mul_pow2_lt 3 51 2 54 (by decide) (by decide))
    rw [this, hi2_v, hi3_v]
  have ⟨hi6_v, hi6_lt⟩ := and_m40_eq_lo40 j i5 i5_post i6 i6_post1
  have hi7_v : i7.val = BlincsSpec.lo40 j.val * 2 ^ 4 := hi6_v ▸ shl_val_of_lt i6 4 i7 i7_post1 (by rw [hi6_v]; exact mul_pow2_lt _ 4 40 64 (hi6_v ▸ hi6_lt) (by decide))
  have hm4 : i4.val = ((j.val / 2 ^ 40 * 16 + 1) * 8 + 3) * 2 ^ 51 := by
    rw [hi4_v, ← hi2_v, hm2]; exact mul_pow2_add_mul _ 3 51 3
  have hi8_v : i8.val = BlincsSpec.hi6 j.val + 2 ^ 54 + 3 * 2 ^ 51 + BlincsSpec.lo40 j.val * 2 ^ 4 := by
    have := or_val_of_mul i4 i7 i8 ((j.val / 2 ^ 40 * 16 + 1) * 8 + 3) 51 i8_post1 hm4 (by rw [hi7_v]; exact mul_pow2_lt _ 4 40 51 (hi6_v ▸ hi6_lt) (by decide))
    rw [this, hi4_v, hi7_v]
  have hi9_v : i9.val = st.val := i9_post ▸ cast_u64_val st (by omega)
  have hm8 : i8.val = (((j.val / 2 ^ 40 * 16 + 1) * 8 + 3) * 2 ^ 47 + BlincsSpec.lo40 j.val) * 2 ^ 4 := by
    rw [hi8_v, ← hi4_v, hm4]; exact mul_pow2_add_mul _ (BlincsSpec.lo40 j.val) 4 47
  have hres : (i8 ||| i9).val = BlincsSpec.hi6 j.val + 2 ^ 54 + 3 * 2 ^ 51 + BlincsSpec.lo40 j.val * 2 ^ 4 + st.val := by
    have := or_val_of_mul i8 i9 (i8 ||| i9) (((j.val / 2 ^ 40 * 16 + 1) * 8 + 3) * 2 ^ 47 + BlincsSpec.lo40 j.val) 4 rfl hm8 (by rw [hi9_v]; omega)
    rw [this, hi8_v, hi9_v]
  exact ⟨u64_ofNat_eq hres, hres⟩

@[step]
theorem rust_shape_t_fors_spec (role : Std.U8) (j : Std.U64) (tree : Std.U8) (low12 : Std.U16)
    (hr : role.val < 4) (hj : j.val < 2 ^ 46) (ht : tree.val < 16) (hl : low12.val < 4096) :
    shape.t_fors role j tree low12 ⦃ r =>
      u64ToUInt64 r = UInt64.ofNat (BlincsSpec.tFors role.val j.val tree.val low12.val) ∧
      r.val = BlincsSpec.tFors role.val j.val tree.val low12.val ⦄ := by
  unfold shape.t_fors BlincsSpec.tFors
  step*
  have hi1_v : i1.val = role.val := i1_post ▸ cast_u64_val role (by omega)
  have hi2_v : i2.val = role.val * 2 ^ 56 := hi1_v ▸ shl_val_of_lt i1 56 i2 i2_post1 (by rw [hi1_v]; exact mul_pow2_lt _ 56 2 64 hr (by decide))
  have hi3_v : i3.val = BlincsSpec.hi6 j.val + role.val * 2 ^ 56 := by
    have := or_val_of_mul i i2 i3 (j.val / 2 ^ 40) 58 i3_post1 i_post (by rw [hi2_v]; exact mul_pow2_lt _ 56 2 58 hr (by decide))
    rw [this, i_post, hi2_v]
  have ⟨hi5_v, hi5_lt⟩ := and_m40_eq_lo40 j i4 i4_post i5 i5_post1
  have hi6_v : i6.val = BlincsSpec.lo40 j.val * 2 ^ 16 := hi5_v ▸ shl_val_of_lt i5 16 i6 i6_post1 (by rw [hi5_v]; exact mul_pow2_lt _ 16 40 64 (hi5_v ▸ hi5_lt) (by decide))
  have hm3 : i3.val = (j.val / 2 ^ 40 * 4 + role.val) * 2 ^ 56 := by
    rw [hi3_v]; unfold BlincsSpec.hi6; exact mul_pow2_add_mul (j.val / 2 ^ 40) role.val 56 2
  have hi7_v : i7.val = BlincsSpec.hi6 j.val + role.val * 2 ^ 56 + BlincsSpec.lo40 j.val * 2 ^ 16 := by
    have := or_val_of_mul i3 i6 i7 (j.val / 2 ^ 40 * 4 + role.val) 56 i7_post1 hm3 (by rw [hi6_v]; exact mul_pow2_lt _ 16 40 56 (hi5_v ▸ hi5_lt) (by decide))
    rw [this, hi3_v, hi6_v]
  have hi8_v : i8.val = tree.val := i8_post ▸ cast_u64_val tree (by omega)
  have hi9_v : i9.val = tree.val * 2 ^ 12 := hi8_v ▸ shl_val_of_lt i8 12 i9 i9_post1 (by rw [hi8_v]; exact mul_pow2_lt _ 12 4 64 ht (by decide))
  have hm7 : i7.val = ((j.val / 2 ^ 40 * 4 + role.val) * 2 ^ 40 + BlincsSpec.lo40 j.val) * 2 ^ 16 := by
    rw [hi7_v, ← hi3_v, hm3]; exact mul_pow2_add_mul _ (BlincsSpec.lo40 j.val) 16 40
  have hi10_v : i10.val = BlincsSpec.hi6 j.val + role.val * 2 ^ 56 + BlincsSpec.lo40 j.val * 2 ^ 16 + tree.val * 2 ^ 12 := by
    have := or_val_of_mul i7 i9 i10 ((j.val / 2 ^ 40 * 4 + role.val) * 2 ^ 40 + BlincsSpec.lo40 j.val) 16 i10_post1 hm7 (by rw [hi9_v]; exact mul_pow2_lt _ 12 4 16 ht (by decide))
    rw [this, hi7_v, hi9_v]
  have hi11_v : i11.val = low12.val := i11_post ▸ cast_u64_val low12 (by omega)
  have hm10 : i10.val = (((j.val / 2 ^ 40 * 4 + role.val) * 2 ^ 40 + BlincsSpec.lo40 j.val) * 16 + tree.val) * 2 ^ 12 := by
    rw [hi10_v, ← hi7_v, hm7]; exact mul_pow2_add_mul _ tree.val 12 4
  have hres : (i10 ||| i11).val = BlincsSpec.hi6 j.val + role.val * 2 ^ 56 + BlincsSpec.lo40 j.val * 2 ^ 16 + tree.val * 2 ^ 12 + low12.val := by
    have := or_val_of_mul i10 i11 (i10 ||| i11) (((j.val / 2 ^ 40 * 4 + role.val) * 2 ^ 40 + BlincsSpec.lo40 j.val) * 16 + tree.val) 12 rfl hm10 (by rw [hi11_v]; omega)
    rw [this, hi10_v, hi11_v]
  exact ⟨u64_ofNat_eq hres, hres⟩

@[step]
theorem rust_shape_t_fors_leaf_spec (j : Std.U64) (tree : Std.U8) (leaf : Std.U16)
    (hj : j.val < 2 ^ 46) (ht : tree.val < 11) (hl : leaf.val < 4096) :
    shape.t_fors_leaf j tree leaf ⦃ r =>
      u64ToUInt64 r = UInt64.ofNat (BlincsSpec.tForsLeaf j.val tree.val leaf.val) ∧
      r.val = BlincsSpec.tForsLeaf j.val tree.val leaf.val ⦄ := by
  unfold shape.t_fors_leaf BlincsSpec.tForsLeaf
  exact rust_shape_t_fors_spec 2#u8 j tree leaf (by decide) hj (by omega) hl

@[step]
theorem rust_shape_t_fors_node_spec (j : Std.U64) (tree h : Std.U8) (u : Std.U16)
    (hj : j.val < 2 ^ 46) (ht : tree.val < 11) (hh1 : 1 ≤ h.val) (hh12 : h.val ≤ 12)
    (hu : u.val < 2 ^ (12 - h.val)) :
    shape.t_fors_node j tree h u ⦃ r =>
      u64ToUInt64 r = UInt64.ofNat (BlincsSpec.tForsNode j.val tree.val h.val u.val) ∧
      r.val = BlincsSpec.tForsNode j.val tree.val h.val u.val ⦄ := by
  unfold shape.t_fors_node BlincsSpec.tForsNode
  have hFA : shape.FORS_A.val = 12 := by unfold shape.FORS_A; rfl
  step as ⟨fa_u8, hfa_u8⟩
  have hfa_v : fa_u8.val = 12 := by
    rw [hfa_u8]; change (BitVec.setWidth 8 shape.FORS_A.bv).toNat = 12
    rw [BitVec.toNat_setWidth, show shape.FORS_A.bv.toNat = 12 from hFA]
  step as ⟨shf, hshf⟩
  have hshf_v : shf.val = 12 - h.val := by omega
  have hshf_lt16 : shf.val < 16 := by omega
  step as ⟨pow, hpow, _⟩
  have hpow_v : pow.val = 2 ^ (12 - h.val) := by
    have hpow16 : 2 ^ (12 - h.val) < 2 ^ 16 :=
      Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 12 - h.val ≤ 11)) (by decide)
    have hu16 : U16.size = 2 ^ 16 := by simp [U16.size, U16.numBits]
    rw [hu16] at hpow
    rw [hpow, Nat.shiftLeft_eq, Nat.one_mul, hshf_v, Nat.mod_eq_of_lt hpow16]
  have hsum_lt4096 : 2 ^ (12 - h.val) + u.val < 4096 := by
    have h2le : 2 * 2 ^ (12 - h.val) ≤ 4096 := by
      have : 2 ^ (12 - h.val + 1) ≤ 2 ^ 12 := Nat.pow_le_pow_right (n := 2) (by decide) (by omega)
      rw [Nat.pow_succ, Nat.mul_comm] at this; exact this
    omega
  step as ⟨low12, hlow12⟩
  have hlow12_v : low12.val = 2 ^ (12 - h.val) + u.val := by omega
  refine Std.WP.spec_mono (rust_shape_t_fors_spec 3#u8 j tree low12 (by decide) hj (by omega) (by omega)) fun r hr => ?_
  rw [hlow12_v] at hr
  exact hr

@[step]
theorem rust_shape_t_ht_node_spec (layer : Std.U8) (tree : Std.U64) (hl h : Std.U8) (u : Std.U64)
    (hlay : layer.val < 4) (hhl : hl.val ≤ 40) (hh1 : 1 ≤ h.val) (hh2 : h.val ≤ hl.val)
    (hu : u.val < 2 ^ (hl.val - h.val)) (hq : tree.val * 2 ^ hl.val + (2 ^ (hl.val - h.val) + u.val) < 2 ^ 46) :
    shape.t_ht_node layer tree hl h u ⦃ r =>
      u64ToUInt64 r = UInt64.ofNat (BlincsSpec.tHtNode layer.val tree.val hl.val h.val u.val) ∧
      r.val = BlincsSpec.tHtNode layer.val tree.val hl.val h.val u.val ⦄ := by
  unfold shape.t_ht_node BlincsSpec.tHtNode
  have hpow_le : 2 ^ (hl.val - h.val) < 2 ^ hl.val := Nat.pow_lt_pow_right (by decide) (by omega)
  have hpow2 : 2 ^ (hl.val - h.val) + u.val < 2 ^ hl.val := by
    have : 2 ^ (hl.val - h.val) + 2 ^ (hl.val - h.val) = 2 ^ (hl.val - h.val + 1) := by rw [Nat.pow_succ]; omega
    have hle2 : 2 ^ (hl.val - h.val + 1) ≤ 2 ^ hl.val := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hsh_tree : tree.val * 2 ^ hl.val < 2 ^ 64 := by omega
  have hi1_lt64 : hl.val - h.val < 64 := by omega
  have hhl_lt64 : hl.val < 64 := by omega
  step as ⟨i, hi, hi_bv⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2, hi2_bv⟩
  have hi2_v : i2.val = 2 ^ (hl.val - h.val) := by
    have hlt64 : 1 * 2 ^ (hl.val - h.val) < 2 ^ 64 := by
      rw [Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide) (by omega)
    have := shl_val_of_lt 1#u64 (hl.val - h.val) i2 (by rw [← hi1]; exact hi2_bv) hlt64
    simpa using this
  have hi3_lt : i2.val + u.val ≤ U64.max := by rw [u64_max_eq]; omega
  step as ⟨i3, hi3⟩
  step as ⟨q, hq1, hq_bv⟩
  have hi_v : i.val = tree.val * 2 ^ hl.val := shl_val_of_lt tree hl.val i hi_bv hsh_tree
  have hq_v : q.val = tree.val * 2 ^ hl.val + (2 ^ (hl.val - h.val) + u.val) := by
    have := or_val_of_mul i i3 q tree.val hl.val hq_bv hi_v (by omega); omega
  step*
  have hi5_v : i5.val = 2 ^ 54 := by
    have h := shl_val_of_lt 1#u64 54 i5 i5_post1 (mul_pow2_lt 1 54 1 64 (by decide) (by decide))
    rwa [show (1#u64).val = 1 from rfl, Nat.one_mul] at h
  have hi6_v : i6.val = BlincsSpec.hi6 q.val + 2 ^ 54 := by
    have := or_val_of_mul i4 i5 i6 (q.val / 2 ^ 40) 58 i6_post1 i4_post (by rw [hi5_v]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [this, i4_post, hi5_v]
  have hi7_v : i7.val = 4 * 2 ^ 51 := shl_val_of_lt 4#u64 51 i7 i7_post1 (mul_pow2_lt 4 51 3 64 (by decide) (by decide))
  have hm6 : i6.val = (q.val / 2 ^ 40 * 16 + 1) * 2 ^ 54 := by
    rw [hi6_v]; unfold BlincsSpec.hi6; exact mul_pow2_add_one (q.val / 2 ^ 40) 54 4
  have hi8_v : i8.val = BlincsSpec.hi6 q.val + 2 ^ 54 + 4 * 2 ^ 51 := by
    have := or_val_of_mul i6 i7 i8 (q.val / 2 ^ 40 * 16 + 1) 54 i8_post1 hm6 (by rw [hi7_v]; exact mul_pow2_lt 4 51 3 54 (by decide) (by decide))
    rw [this, hi6_v, hi7_v]
  have hi9_v : i9.val = layer.val := i9_post ▸ cast_u64_val layer (by omega)
  have hi10_v : i10.val = layer.val * 2 ^ 40 := hi9_v ▸ shl_val_of_lt i9 40 i10 i10_post1 (by rw [hi9_v]; exact mul_pow2_lt _ 40 2 64 hlay (by decide))
  have hm8 : i8.val = ((q.val / 2 ^ 40 * 16 + 1) * 8 + 4) * 2 ^ 51 := by
    rw [hi8_v, ← hi6_v, hm6]; exact mul_pow2_add_mul _ 4 51 3
  have hi11_v : i11.val = BlincsSpec.hi6 q.val + 2 ^ 54 + 4 * 2 ^ 51 + layer.val * 2 ^ 40 := by
    have := or_val_of_mul i8 i10 i11 ((q.val / 2 ^ 40 * 16 + 1) * 8 + 4) 51 i11_post1 hm8 (by rw [hi10_v]; exact mul_pow2_lt _ 40 2 51 hlay (by decide))
    rw [this, hi8_v, hi10_v]
  have ⟨hi13_v, hi13_lt⟩ := and_m40_eq_lo40 q i12 i12_post i13 i13_post1
  have hm11 : i11.val = (((q.val / 2 ^ 40 * 16 + 1) * 8 + 4) * 2 ^ 11 + layer.val) * 2 ^ 40 := by
    rw [hi11_v, ← hi8_v, hm8]; exact mul_pow2_add_mul _ layer.val 40 11
  have hres : (i11 ||| i13).val = BlincsSpec.hi6 q.val + 2 ^ 54 + 4 * 2 ^ 51 + layer.val * 2 ^ 40 + BlincsSpec.lo40 q.val := by
    have := or_val_of_mul i11 i13 (i11 ||| i13) (((q.val / 2 ^ 40 * 16 + 1) * 8 + 4) * 2 ^ 11 + layer.val) 40 rfl hm11 hi13_lt
    rw [this, hi11_v, hi13_v]
  rw [hq_v] at hres
  exact ⟨u64_ofNat_eq hres, hres⟩

end BlincsShapeProof
