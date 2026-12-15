import Seeds
open Aeneas Aeneas.Std Result blincs_masks BlincsVerifyImpl
namespace Source.Cns

/-! Complete, unconditional proof of the unmodified extracted Rust function
    `blincs_masks.wots_mt_unrank_masks` via the definitionally-equal CPS
    refolding in `Refold.lean` and the step invariants in `BlincsVerifyImpl`. -/

private theorem u64_val (x : UInt64) : (u64 x).val = x.toNat := rfl
private theorem u32_val (x : UInt32) : (u32 x).val = x.toNat := rfl
private theorem u64_ofNat (n : Nat) : u64 (UInt64.ofNat n) = word n := rfl
private theorem u32_ofNat (n : Nat) : u32 (UInt32.ofNat n) = word n := rfl

private theorem u64_mul (a b : UInt64) :
    core.num.U64.wrapping_mul (u64 a) (u64 b) = u64 (a * b) := rfl
private theorem u32_mul (a b : UInt32) :
    core.num.U32.wrapping_mul (u32 a) (u32 b) = u32 (a * b) := rfl
private theorem u64_or (a b : UInt64) : (u64 a ||| u64 b) = u64 (a ||| b) := rfl

private theorem fromU64U32_word (n : Nat) (h : n < 2^32) :
    core.convert.num.FromU64U32.from (word n : U32) = u64 (UInt64.ofNat n) := by
  apply UScalar.eq_of_val_eq
  rw [u64_ofNat, wval (show n < 2^64 by omega)]
  change ((BitVec.ofNat 32 n).setWidth 64).toNat = n
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (show n < 2^64 by omega)]

private theorem wrapSub32_word (x m : Nat) (hm : m ≤ x) (hx : x < 2^32) :
    core.num.U32.wrapping_sub (word x) (word m) = word (x - m) := by
  change u32 (UInt32.ofNat x - UInt32.ofNat m) = word (x - m)
  apply UScalar.eq_of_val_eq
  have hx' : (UInt32.ofNat x).toNat = x := Nat.mod_eq_of_lt hx
  have hm' : (UInt32.ofNat m).toNat = m := Nat.mod_eq_of_lt (by omega)
  rw [u32_val, wval (show x - m < 2^32 by omega),
      UInt32.toNat_sub_of_le _ _ (by show (UInt32.ofNat m).toNat ≤ (UInt32.ofNat x).toNat; omega),
      hx', hm']

private theorem u64_shr (a : UInt64) (tz : Nat) (ht : tz < 64) :
    u64 a >>> (word tz : U32) = ok (u64 (a >>> UInt64.ofNat tz)) := by
  have htz32 : (word tz : U32).val = tz := wval (show tz < 2^32 by omega)
  rw [shr _ _ (by rw [htz32]; exact ht)]
  apply congrArg ok; apply UScalar.eq_of_val_eq
  rw [htz32, u64_val, u64_val, UInt64.toNat_shiftRight, valWord]
  have hlt : a.toNat >>> tz < 2^64 := Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) a.toNat_lt
  change a.toNat >>> tz % 2^64 = a.toNat >>> ((UInt64.ofNat tz).toNat % 64)
  rw [Nat.mod_eq_of_lt hlt]
  have htz : (UInt64.ofNat tz).toNat % 64 = tz := by
    have : (UInt64.ofNat tz).toNat = tz := Nat.mod_eq_of_lt (by omega)
    rw [this, Nat.mod_eq_of_lt ht]
  rw [htz]

private theorem u32_shr (a : UInt32) (tz : Nat) (ht : tz < 32) :
    u32 a >>> (word tz : U32) = ok (u32 (a >>> UInt32.ofNat tz)) := by
  have htz32 : (word tz : U32).val = tz := wval (show tz < 2^32 by omega)
  rw [shr _ _ (by rw [htz32]; exact ht)]
  apply congrArg ok; apply UScalar.eq_of_val_eq
  rw [htz32, u32_val, u32_val, UInt32.toNat_shiftRight, valWord]
  have hlt : a.toNat >>> tz < 2^32 := Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) a.toNat_lt
  change a.toNat >>> tz % 2^32 = a.toNat >>> ((UInt32.ofNat tz).toNat % 32)
  rw [Nat.mod_eq_of_lt hlt]
  have htz : (UInt32.ofNat tz).toNat % 32 = tz := by
    have : (UInt32.ofNat tz).toNat = tz := Nat.mod_eq_of_lt (by omega)
    rw [this, Nat.mod_eq_of_lt ht]
  rw [htz]

private theorem u64_shl_one (x : Nat) (hx : x < 64) :
    1#u64 <<< (word x : U32) = ok (u64 ((1 : UInt64) <<< UInt64.ofNat x)) := by
  have hx32 : (word x : U32).val = x := wval (show x < 2^32 by omega)
  rw [shl _ _ (by rw [hx32]; exact hx)]
  apply congrArg ok; apply UScalar.eq_of_val_eq
  rw [hx32, valLit, valWord, u64_val, UInt64.toNat_shiftLeft]
  have hx' : (UInt64.ofNat x).toNat % 64 = x := by
    have : (UInt64.ofNat x).toNat = x := Nat.mod_eq_of_lt (by omega)
    rw [this, Nat.mod_eq_of_lt hx]
  rw [hx']; rfl

private theorem u64_shl_zero (x : Nat) (hx : x < 64) :
    0#u64 <<< (word x : U32) = ok (u64 0) := by
  rw [shl _ _ (by rw [wval (show x < 2^32 by omega)]; exact hx)]
  apply congrArg ok; apply UScalar.eq_of_val_eq
  simp [valWord, u64_val]

def Inv64 (x : Nat) (s : W) (m r pm : Nat) : Prop :=
  m ≤ x + 1 ∧ m ≤ 23 ∧ r < choose (x + 1) m ∧ pm < 2^64 ∧
  s = (if m > 0 then word (choose x m) else 0#u64, word m, word r, word pm)

def Inv32 (x : Nat) (s : N) (m r pm : Nat) : Prop :=
  m ≤ x + 1 ∧ r < choose (x + 1) m ∧ pm < 2^64 ∧
  s = (if m > 0 then word (choose x m) else 0#u32, word m, word r, word pm)

def Inv64Spec (target x : Nat) (s : W) : Prop :=
  ∃ m r pm, Inv64 x s m r pm ∧ specCnsLoop x m r pm = target

def Inv32Spec (target x : Nat) (s : N) : Prop :=
  ∃ m r pm, Inv32 x s m r pm ∧ specCnsLoop x m r pm = target

private theorem step64_eq {x m r pm : Nat} (hx1 : 1 ≤ x) (hx63 : x ≤ 63)
    (hm : m ≤ x + 1) (hr : r < choose (x + 1) m) :
    let c := if m > 0 then UInt64.ofNat (choose x m) else 0
    let res := cnsStepU64 x c m (UInt64.ofNat r) (UInt64.ofNat pm)
    apply64 x (word (ctz32 x)) (u64 (oddInvU64 x).2)
      (u64 c, word m, word r, word pm) =
    ok (u64 res.1, word res.2.1, u64 res.2.2.1, u64 res.2.2.2) := by
  have hx64 : x < 64 := by omega
  have htz : ctz32 x < 64 := by have := tz_le x; omega
  have hcx : choose x m < 2^64 := choose_lt_u64 (by omega)
  have hr64 : r < 2^64 := Nat.lt_trans hr (choose_lt_u64 (by omega))
  have hmw : (word m : U32).val = m := wval (show m < 2^32 by omega)
  have hrw : (word r : U64).val = r := wval hr64
  have hcw : (word (choose x m) : U64).val = choose x m := wval hcx
  dsimp only [apply64, cns_step_u64, cnsStepU64]
  by_cases hm0 : m = 0
  · subst hm0
    simp only [gt_iff_lt, Nat.lt_irrefl, ↓reduceIte, decide_false, Bool.false_and,
      Bool.false_eq_true, UScalar.lt_equiv, valLit, hmw, bind_ok, Std.lift,
      core.convert.num.FromU64Bool.from, core.convert.num.FromU32Bool.from,
      u64_shl_zero x hx64]
    rw [subW _ _ (by simp), hmw, valLit, Nat.sub_zero, bind_ok]
    simp only [hmw, Nat.lt_irrefl, ↓reduceIte]
    rfl
  · have hm_pos : m > 0 := by omega
    have hm_gt : (0#u32 : U32) < word m := by rw [UScalar.lt_equiv, valLit, hmw]; exact hm_pos
    have hcx_u : (UInt64.ofNat (choose x m)).toNat = choose x m := Nat.mod_eq_of_lt hcx
    have hr_u : (UInt64.ofNat r).toNat = r := Nat.mod_eq_of_lt hr64
    have hge_iff : (word (choose x m) : U64) ≤ word r ↔ UInt64.ofNat (choose x m) ≤ UInt64.ofNat r := by
      rw [UScalar.le_equiv, hcw, hrw]
      show choose x m ≤ r ↔ (UInt64.ofNat (choose x m)).toNat ≤ (UInt64.ofNat r).toNat
      rw [hcx_u, hr_u]
    by_cases hpick : choose x m ≤ r
    · have hp_u : (word (choose x m) : U64) ≤ word r := by rw [UScalar.le_equiv, hcw, hrw]; exact hpick
      have hp_d : decide (UInt64.ofNat r ≥ UInt64.ofNat (choose x m)) = true :=
        decide_eq_true (hge_iff.mp hp_u)
      have hsub_r : (word r : U64) - (word (choose x m) : U64) =
          ok (u64 (UInt64.ofNat r - UInt64.ofNat (choose x m))) := by
        rw [subW _ _ (by rw [hcw, hrw]; exact hpick)]
        apply congrArg ok; apply UScalar.eq_of_val_eq
        rw [hrw, hcw, wval (show r - choose x m < 2^64 by omega), u64_val,
            UInt64.toNat_sub_of_le _ _ (hge_iff.mp hp_u)]
        show r - choose x m = (UInt64.ofNat r).toNat - (UInt64.ofNat (choose x m)).toNat
        rw [hr_u, hcx_u]
      have hsub_m : (word m : U32) - 1#u32 = ok (word (m - 1) : U32) := by
        rw [subW _ _ (by rw [hmw, valLit]; omega), hmw, valLit]
      simp only [hm_pos, hm_gt, ge_iff_le, u64_ofNat, hp_u, hp_d, ↓reduceIte, decide_true, Bool.true_and,
        bind_ok, Std.lift, core.convert.num.FromU64Bool.from, core.convert.num.FromU32Bool.from,
        u64_shl_one x hx64]
      rw [hsub_r, bind_ok, hsub_m, bind_ok]
      have hm1w : (word (m - 1) : U32).val = m - 1 := wval (show m - 1 < 2^32 by omega)
      by_cases hm1 : m - 1 > 0
      · have hm1_gt : (0#u32 : U32) < word (m - 1) := by rw [UScalar.lt_equiv, valLit, hm1w]; exact hm1
        simp only [hm1, hm1_gt, ↓reduceIte, fromU64U32_word m (by omega), ← u64_ofNat, u64_or, u64_mul,
          u64_shr _ (ctz32 x) htz, bind_ok]; rfl
      · have hm1_ng : ¬((0#u32 : U32) < word (m - 1)) := by rw [UScalar.lt_equiv, valLit, hm1w]; omega
        simp only [hm1, hm1_ng, ↓reduceIte, ← u64_ofNat, u64_or]; rfl
    · have hp_nu : ¬((word (choose x m) : U64) ≤ word r) := by rw [UScalar.le_equiv, hcw, hrw]; exact hpick
      have hp_d : decide (UInt64.ofNat r ≥ UInt64.ofNat (choose x m)) = false :=
        decide_eq_false (mt hge_iff.mpr hp_nu)
      have hmx : m ≤ x := by
        by_contra hlt
        have hmeq : m = x + 1 := by omega
        subst hmeq; rw [choose_gt (by omega)] at hpick; omega
      have hsub_m : (word m : U32) - 0#u32 = ok (word m : U32) := by
        rw [subW _ _ (by rw [valLit]; omega), hmw, valLit, Nat.sub_zero]
      simp only [hm_pos, hm_gt, ge_iff_le, u64_ofNat, hp_nu, hp_d, ↓reduceIte, decide_true,
        decide_false, Bool.true_and, Bool.false_eq_true, bind_ok, Std.lift,
        core.convert.num.FromU64Bool.from, core.convert.num.FromU32Bool.from, u64_shl_zero x hx64]
      rw [hsub_m, bind_ok]
      simp only [hm_gt, ↓reduceIte, wrapSub32_word x m hmx (by omega),
        fromU64U32_word (x - m) (by omega), ← u64_ofNat, u64_or, u64_mul,
        u64_shr _ (ctz32 x) htz, bind_ok]; rfl

private theorem step32_eq {x m r pm : Nat} (hx1 : 1 ≤ x) (hx26 : x ≤ 26)
    (hm : m ≤ x + 1) (hr : r < choose (x + 1) m) :
    let c := if m > 0 then UInt32.ofNat (choose x m) else 0
    let res := cnsStepU32 x c m (UInt32.ofNat r) (UInt64.ofNat pm)
    apply32 x (word (ctz32 x)) (u32 (oddInvU32 x).2)
      (u32 c, word m, word r, word pm) =
    ok (u32 res.1, word res.2.1, u32 res.2.2.1, u64 res.2.2.2) := by
  have hx64 : x < 64 := by omega
  have htz : ctz32 x < 32 := by have := tz_le x; omega
  have hcx : choose x m < 2^32 := choose_lt_u32 (by omega)
  have hr32 : r < 2^32 := Nat.lt_trans hr (choose_lt_u32 (by omega))
  have hmw : (word m : U32).val = m := wval (show m < 2^32 by omega)
  have hrw : (word r : U32).val = r := wval hr32
  have hcw : (word (choose x m) : U32).val = choose x m := wval hcx
  dsimp only [apply32, cns_step_u32, cnsStepU32]
  by_cases hm0 : m = 0
  · subst hm0
    simp only [gt_iff_lt, Nat.lt_irrefl, ↓reduceIte, decide_false, Bool.false_and,
      Bool.false_eq_true, UScalar.lt_equiv, valLit, hmw, bind_ok, Std.lift,
      core.convert.num.FromU64Bool.from, core.convert.num.FromU32Bool.from,
      u64_shl_zero x hx64]
    rw [subW _ _ (by simp), hmw, valLit, Nat.sub_zero, bind_ok]
    simp only [hmw, Nat.lt_irrefl, ↓reduceIte]
    rfl
  · have hm_pos : m > 0 := by omega
    have hm_gt : (0#u32 : U32) < word m := by rw [UScalar.lt_equiv, valLit, hmw]; exact hm_pos
    have hcx_u : (UInt32.ofNat (choose x m)).toNat = choose x m := Nat.mod_eq_of_lt hcx
    have hr_u : (UInt32.ofNat r).toNat = r := Nat.mod_eq_of_lt hr32
    have hge_iff : (word (choose x m) : U32) ≤ word r ↔ UInt32.ofNat (choose x m) ≤ UInt32.ofNat r := by
      rw [UScalar.le_equiv, hcw, hrw]
      show choose x m ≤ r ↔ (UInt32.ofNat (choose x m)).toNat ≤ (UInt32.ofNat r).toNat
      rw [hcx_u, hr_u]
    by_cases hpick : choose x m ≤ r
    · have hp_u : (word (choose x m) : U32) ≤ word r := by rw [UScalar.le_equiv, hcw, hrw]; exact hpick
      have hp_d : decide (UInt32.ofNat r ≥ UInt32.ofNat (choose x m)) = true :=
        decide_eq_true (hge_iff.mp hp_u)
      have hsub_r : (word r : U32) - (word (choose x m) : U32) =
          ok (u32 (UInt32.ofNat r - UInt32.ofNat (choose x m))) := by
        rw [subW _ _ (by rw [hcw, hrw]; exact hpick)]
        apply congrArg ok; apply UScalar.eq_of_val_eq
        rw [hrw, hcw, wval (show r - choose x m < 2^32 by omega), u32_val,
            UInt32.toNat_sub_of_le _ _ (hge_iff.mp hp_u)]
        show r - choose x m = (UInt32.ofNat r).toNat - (UInt32.ofNat (choose x m)).toNat
        rw [hr_u, hcx_u]
      have hsub_m : (word m : U32) - 1#u32 = ok (word (m - 1) : U32) := by
        rw [subW _ _ (by rw [hmw, valLit]; omega), hmw, valLit]
      simp only [hm_pos, hm_gt, ge_iff_le, u32_ofNat, hp_u, hp_d, ↓reduceIte, decide_true, Bool.true_and,
        bind_ok, Std.lift, core.convert.num.FromU64Bool.from, core.convert.num.FromU32Bool.from,
        u64_shl_one x hx64]
      rw [hsub_r, bind_ok, hsub_m, bind_ok]
      have hm1w : (word (m - 1) : U32).val = m - 1 := wval (show m - 1 < 2^32 by omega)
      by_cases hm1 : m - 1 > 0
      · have hm1_gt : (0#u32 : U32) < word (m - 1) := by rw [UScalar.lt_equiv, valLit, hm1w]; exact hm1
        simp only [hm1, hm1_gt, ↓reduceIte]
        rw [show (word (choose x m) : U32) = u32 (UInt32.ofNat (choose x m)) from rfl,
            show (word m : U32) = u32 (UInt32.ofNat m) from rfl, u32_mul,
            u32_shr _ (ctz32 x) htz, bind_ok, u32_mul, ← u64_ofNat, u64_or]; rfl
      · have hm1_ng : ¬((0#u32 : U32) < word (m - 1)) := by rw [UScalar.lt_equiv, valLit, hm1w]; omega
        simp only [hm1, hm1_ng, ↓reduceIte, ← u64_ofNat, u64_or]; rfl
    · have hp_nu : ¬((word (choose x m) : U32) ≤ word r) := by rw [UScalar.le_equiv, hcw, hrw]; exact hpick
      have hp_d : decide (UInt32.ofNat r ≥ UInt32.ofNat (choose x m)) = false :=
        decide_eq_false (mt hge_iff.mpr hp_nu)
      have hmx : m ≤ x := by
        by_contra hlt
        have hmeq : m = x + 1 := by omega
        subst hmeq; rw [choose_gt (by omega)] at hpick; omega
      have hsub_m : (word m : U32) - 0#u32 = ok (word m : U32) := by
        rw [subW _ _ (by rw [valLit]; omega), hmw, valLit, Nat.sub_zero]
      simp only [hm_pos, hm_gt, ge_iff_le, u32_ofNat, hp_nu, hp_d, ↓reduceIte, decide_true,
        decide_false, Bool.true_and, Bool.false_eq_true, bind_ok, Std.lift,
        core.convert.num.FromU64Bool.from, core.convert.num.FromU32Bool.from, u64_shl_zero x hx64]
      rw [hsub_m, bind_ok]
      simp only [hm_gt, ↓reduceIte, wrapSub32_word x m hmx (by omega)]
      rw [show (word (choose x m) : U32) = u32 (UInt32.ofNat (choose x m)) from rfl,
          show (word (x - m) : U32) = u32 (UInt32.ofNat (x - m)) from rfl, u32_mul,
          u32_shr _ (ctz32 x) htz, bind_ok, u32_mul, ← u64_ofNat, u64_or]; rfl

private theorem step64 {target x : Nat} {s : W} (hx1 : 1 ≤ x) (hx63 : x ≤ 63)
    (h : Inv64Spec target x s) :
    ∃ s', apply64 x (word (ctz32 x)) (u64 (oddInvU64 x).2) s = ok s' ∧
      Inv64Spec target (x - 1) s' := by
  rcases h with ⟨m, r, pm, ⟨hm, hm23, hr, hpm, hs⟩, hspec⟩
  have hinv := cnsStepU64_invariant hx1 hx63 hm hm23 hr hpm
  have heq := step64_eq (pm := pm) hx1 hx63 hm hr
  set c := if m > 0 then UInt64.ofNat (choose x m) else 0
  have hcu : u64 c = if m > 0 then word (choose x m) else 0#u64 := by
    dsimp only [c]; split <;> rfl
  dsimp only at heq
  rw [hcu] at heq
  rw [hs, heq]
  generalize hres : cnsStepU64 x c m (UInt64.ofNat r) (UInt64.ofNat pm) = res at hinv
  rcases res with ⟨c', m', r', pm'⟩
  rcases hinv with ⟨hm'_eq, hm'_le, hm'_23, hr'_eq, hr'_lt, hc'_eq, hpm'_eq, hpm'_lt⟩
  refine ⟨(u64 c', word m', u64 r', u64 pm'), rfl, m', r'.toNat, pm'.toNat, ?_, ?_⟩
  · refine ⟨by omega, hm'_23, by rwa [Nat.sub_add_cancel hx1], hpm'_lt, ?_⟩
    have hc_w : u64 c' = if m' > 0 then word (choose (x - 1) m') else 0#u64 := by
      apply UScalar.eq_of_val_eq
      rw [u64_val, hc'_eq]
      split
      · rw [wval (choose_lt_u64 (by omega))]
      · rfl
    have hr_w : u64 r' = word r'.toNat := by
      apply UScalar.eq_of_val_eq; rw [u64_val, wval r'.toNat_lt]
    have hpm_w : u64 pm' = word pm'.toNat := by
      apply UScalar.eq_of_val_eq; rw [u64_val, wval hpm'_lt]
    rw [hc_w, hr_w, hpm_w]
  · rw [← hspec]
    obtain ⟨k, rfl⟩ : ∃ k, x = k + 1 := ⟨x - 1, by omega⟩
    simp only [Nat.add_sub_cancel, specCnsLoop]
    rw [hm'_eq, hr'_eq, hpm'_eq]

private theorem step32 {target x : Nat} {s : N} (hx1 : 1 ≤ x) (hx26 : x ≤ 26)
    (h : Inv32Spec target x s) :
    ∃ s', apply32 x (word (ctz32 x)) (u32 (oddInvU32 x).2) s = ok s' ∧
      Inv32Spec target (x - 1) s' := by
  rcases h with ⟨m, r, pm, ⟨hm, hr, hpm, hs⟩, hspec⟩
  have hinv := cnsStepU32_invariant hx1 hx26 hm hr hpm
  have heq := step32_eq (pm := pm) hx1 hx26 hm hr
  set c := if m > 0 then UInt32.ofNat (choose x m) else 0
  have hcu : u32 c = if m > 0 then word (choose x m) else 0#u32 := by
    dsimp only [c]; split <;> rfl
  dsimp only at heq
  rw [hcu] at heq
  rw [hs, heq]
  generalize hres : cnsStepU32 x c m (UInt32.ofNat r) (UInt64.ofNat pm) = res at hinv
  rcases res with ⟨c', m', r', pm'⟩
  rcases hinv with ⟨hm'_eq, hm'_le, hr'_eq, hr'_lt, hc'_eq, hpm'_eq, hpm'_lt⟩
  refine ⟨(u32 c', word m', u32 r', u64 pm'), rfl, m', r'.toNat, pm'.toNat, ?_, ?_⟩
  · refine ⟨by omega, by rwa [Nat.sub_add_cancel hx1], hpm'_lt, ?_⟩
    have hc_w : u32 c' = if m' > 0 then word (choose (x - 1) m') else 0#u32 := by
      apply UScalar.eq_of_val_eq
      rw [u32_val, hc'_eq]
      split
      · rw [wval (choose_lt_u32 (by omega))]
      · rfl
    have hr_w : u32 r' = word r'.toNat := by
      apply UScalar.eq_of_val_eq; rw [u32_val, wval r'.toNat_lt]
    have hpm_w : u64 pm' = word pm'.toNat := by
      apply UScalar.eq_of_val_eq; rw [u64_val, wval hpm'_lt]
    rw [hc_w, hr_w, hpm_w]
  · rw [← hspec]
    obtain ⟨k, rfl⟩ : ∃ k, x = k + 1 := ⟨x - 1, by omega⟩
    simp only [Nat.add_sub_cancel, specCnsLoop]
    rw [hm'_eq, hr'_eq, hpm'_eq]

private theorem down_ok {T : Type} (f : Stage T) (Inv : Nat → T → Prop) (stop n : Nat)
    (hstep : ∀ x a k, stop < x → x ≤ stop + n → Inv x a →
      ∃ b, Inv (x - 1) b ∧ f x a k = k b)
    (a : T) (ha : Inv (stop + n) a) (k : K T) {out : Masks}
    (hk : ∀ b, Inv stop b → k b = ok out) :
    down f stop n a k = ok out := by
  induction n generalizing a with
  | zero => exact hk a ha
  | succ n ih =>
    obtain ⟨b, hb, hf⟩ := hstep (stop + n + 1) a (fun b => down f stop n b k)
      (by omega) (by omega) ha
    rw [down, hf]
    exact ih (fun x a k h1 h2 => hstep x a k h1 (by omega)) b (by simpa using hb)

private theorem shrink_ok {t : Nat} {a : W} (ha : Inv64Spec t 26 a) (k : K N) {out : Masks}
    (hk : ∀ b, Inv32Spec t 26 b → k b = ok out) :
    shrink a k = ok out := by
  rcases ha with ⟨m, r, pm, ⟨hm, _, hr, hpm, rfl⟩, hspec⟩
  have hcx : choose 26 m < 2^32 := choose_lt_u32 (by omega)
  have hr32 : r < 2^32 := Nat.lt_trans hr (choose_lt_u32 (by omega))
  have hc_lt : (if m > 0 then (word (choose 26 m) : U64) else 0#u64).val < 2^32 := by
    split
    · rw [wval (choose_lt_u64 (by omega))]; exact hcx
    · simp
  have hc_w : (word (if m > 0 then (word (choose 26 m) : U64) else 0#u64).val : U32) =
      if m > 0 then word (choose 26 m) else 0#u32 := by
    split
    · rw [wval (choose_lt_u64 (by omega))]
    · rfl
  unfold shrink
  rw [U32.Insts.CoreConvertTryFromU64TryFromIntError.try_from,
      narrow _ hc_lt, bind_ok, core.result.Result.expect, bind_ok,
      U32.Insts.CoreConvertTryFromU64TryFromIntError.try_from,
      narrow _ (by rw [wval (show r < 2^64 by omega)]; exact hr32), bind_ok,
      core.result.Result.expect, bind_ok, wval (show r < 2^64 by omega), hc_w]
  exact hk _ ⟨m, r, pm, ⟨hm, hr, hpm, rfl⟩, hspec⟩

private theorem finish_lane {t : Nat} {s : N} (h : Inv32Spec t 0 s) :
    (s.2.2.2 ||| core.convert.num.FromU64Bool.from (s.2.1 > 0#u32)) = word t := by
  rcases h with ⟨m, r, pm, ⟨hm, _, hpm, rfl⟩, hspec⟩
  have hmw : (word m : U32).val = m := wval (show m < 2^32 by omega)
  have hgt : (0#u32 : U32) < word m ↔ m > 0 := by rw [UScalar.lt_equiv, valLit, hmw]
  rw [← hspec, specCnsLoop]
  by_cases hm0 : m > 0
  · have h1 : (0#u32 : U32) < word m := hgt.mpr hm0
    simp only [gt_iff_lt, hm0, h1, ↓reduceIte, core.convert.num.FromU64Bool.from]
    apply UScalar.eq_of_val_eq
    have hor := u64_or_bit_toNat hpm (x := 0) (by omega)
    have hpmw : (word pm : U64).val = pm := wval (show pm < 2^64 by omega)
    have hpm1w : (word (pm ||| 1) : U64).val = pm ||| 1 :=
      wval (show pm ||| 1 < 2^64 by simpa using hor.2)
    change (word pm : U64).val ||| 1 = (word (pm ||| 1) : U64).val
    rw [hpmw, hpm1w]
  · have h0 : ¬((0#u32 : U32) < word m) := by intro c; exact hm0 (hgt.mp c)
    simp only [gt_iff_lt, hm0, h0, ↓reduceIte, core.convert.num.FromU64Bool.from]
    apply UScalar.eq_of_val_eq
    change (word pm).val ||| 0 = (word pm).val
    simp

private theorem finish_ok {t0 t1 t2 t3 : Nat} {z : N × N × N × N}
    (h0 : Inv32Spec t0 0 z.1) (h1 : Inv32Spec t1 0 z.2.1)
    (h2 : Inv32Spec t2 0 z.2.2.1) (h3 : Inv32Spec t3 0 z.2.2.2) :
    finish z = ok (word t0, word t1, word t2, word t3) := by
  simp only [finish, Std.lift, bind_ok, finish_lane h0, finish_lane h1, finish_lane h2, finish_lane h3]

private theorem circuit_ok {t0 t1 t2 t3 : Nat} {a b : W} {c d : N}
    (ha : Inv64Spec t0 63 a) (hb : Inv64Spec t1 40 b)
    (hc : Inv32Spec t2 26 c) (hd : Inv32Spec t3 14 d) :
    circuit a b c d = ok (word t0, word t1, word t2, word t3) := by
  unfold circuit
  refine down_ok one (Inv64Spec t0) 40 23 ?_ a ha _ ?_
  · intro x s k hx1 hx2 hs
    obtain ⟨s', hstep, hs'⟩ := step64 (by omega) (by omega) hs
    exact ⟨s', hs', by simp only [one, inv64 x (by omega) (by omega), bind_ok, uncurry_apply_pair, hstep]; rfl⟩
  · intro s0 hs0
    refine down_ok two (fun x z => Inv64Spec t0 x z.1 ∧ Inv64Spec t1 x z.2) 26 14 ?_ (s0, b) ⟨hs0, hb⟩ _ ?_
    · intro x z k hx1 hx2 ⟨h0, h1⟩
      obtain ⟨a', ha', h0'⟩ := step64 (by omega) (by omega) h0
      obtain ⟨b', hb', h1'⟩ := step64 (by omega) (by omega) h1
      exact ⟨(a', b'), ⟨h0', h1'⟩, by
        simp only [two, inv64 x (by omega) (by omega), bind_ok, uncurry_apply_pair, ha', hb']; rfl⟩
    · intro t ⟨ht0, ht1⟩
      refine shrink_ok ht0 _ fun v hv => shrink_ok ht1 _ fun w hw => ?_
      refine down_ok three (fun x z => Inv32Spec t0 x z.1 ∧ Inv32Spec t1 x z.2.1 ∧ Inv32Spec t2 x z.2.2)
        14 12 ?_ (v, w, c) ⟨hv, hw, hc⟩ _ ?_
      · intro x z k hx1 hx2 ⟨h0, h1, h2⟩
        obtain ⟨a', ha', h0'⟩ := step32 (by omega) (by omega) h0
        obtain ⟨b', hb', h1'⟩ := step32 (by omega) (by omega) h1
        obtain ⟨c', hc', h2'⟩ := step32 (by omega) (by omega) h2
        exact ⟨(a', b', c'), ⟨h0', h1', h2'⟩, by
          simp only [three, inv32 x (by omega) (by omega), bind_ok, uncurry_apply_pair, ha', hb', hc']; rfl⟩
      · intro u ⟨hu0, hu1, hu2⟩
        refine down_ok four
          (fun x z => Inv32Spec t0 x z.1 ∧ Inv32Spec t1 x z.2.1 ∧ Inv32Spec t2 x z.2.2.1 ∧ Inv32Spec t3 x z.2.2.2)
          0 14 ?_ (u.1, u.2.1, u.2.2, d) ⟨hu0, hu1, hu2, hd⟩ finish ?_
        · intro x z k hx1 hx2 ⟨h0, h1, h2, h3⟩
          obtain ⟨a', ha', h0'⟩ := step32 (by omega) (by omega) h0
          obtain ⟨b', hb', h1'⟩ := step32 (by omega) (by omega) h1
          obtain ⟨c', hc', h2'⟩ := step32 (by omega) (by omega) h2
          obtain ⟨d', hd', h3'⟩ := step32 (by omega) (by omega) h3
          exact ⟨(a', b', c', d'), ⟨h0', h1', h2', h3'⟩, by
            simp only [four, inv32 x (by omega) (by omega), bind_ok, uncurry_apply_pair, ha', hb', hc', hd']; rfl⟩
        · intro z ⟨hz0, hz1, hz2, hz3⟩
          exact finish_ok hz0 hz1 hz2 hz3

private theorem and_mask_pow (x : U64) (k : Nat) (hk : k < 64) :
    (x &&& (word (2^k - 1) : U64)) = word (x.val % 2^k) := by
  apply UScalar.eq_of_val_eq
  have hlt : 2^k - 1 < 2^64 := by
    have := Nat.pow_lt_pow_right (a := 2) (by decide) hk; omega
  have hmod : x.val % 2^k < 2^64 :=
    Nat.lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero (by positivity)))
      (Nat.pow_lt_pow_right (by decide) hk)
  rw [wval hmod]
  change x.val &&& (word (2^k - 1) : U64).val = x.val % 2^k
  rw [wval hlt, Nat.and_two_pow_sub_one_eq_mod]

private theorem seed_ok (lo hi : U64) :
    let d := lo.val + 2^64 * hi.val
    seed lo hi = ok (
      word (specCnsLoop 63 23 (d % 2^57) 0),
      word (specCnsLoop 40 14 (d / 2^57 % 2^35) 0),
      word (specCnsLoop 26 12 (d / 2^92 % 2^24) 0),
      word (specCnsLoop 14 9  (d / 2^116 % 2^12) 0)) := by
  intro d
  have hlo : lo.val < 2^64 := lo.hBounds
  have hhi : hi.val < 2^64 := hi.hBounds
  have s57 : (1#u64 <<< 57#i32) = ok (word (2^57) : U64) := by rfl'
  have m57 : (word (2^57) : U64) - 1#u64 = ok (word (2^57 - 1) : U64) := by rfl'
  have s35 : (1#u64 <<< 35#i32) = ok (word (2^35) : U64) := by rfl'
  have m35 : (word (2^35) : U64) - 1#u64 = ok (word (2^35 - 1) : U64) := by rfl'
  have s24 : (1#u64 <<< 24#i32) = ok (word (2^24) : U64) := by rfl'
  have m24 : (word (2^24) : U64) - 1#u64 = ok (word (2^24 - 1) : U64) := by rfl'
  have s12 : (1#u64 <<< 12#i32) = ok (word (2^12) : U64) := by rfl'
  have m12 : (word (2^12) : U64) - 1#u64 = ok (word (2^12 - 1) : U64) := by rfl'
  have hr0_eq : lo.val % 2^57 = d % 2^57 := by
    have : 2^64 = 2^57 * 2^7 := by decide
    dsimp only [d]; rw [this, Nat.mul_assoc, Nat.add_mul_mod_self_left]
  have h_lo57 : lo >>> 57#i32 = ok (word (lo.val / 2^57) : U64) := by
    rw [shri _ _ (by decide) (by decide)]; simp [Nat.shiftRight_eq_div_pow]
  have h_hi7 : hi <<< 7#i32 = ok (word (hi.val * 2^7) : U64) := by
    rw [shli _ _ (by decide) (by decide)]; simp [Nat.shiftLeft_eq]
  have h_or1 : ((word (lo.val / 2^57) : U64) ||| (word (hi.val * 2^7) : U64)).val % 2^35 =
      d / 2^57 % 2^35 := by
    have hq : lo.val / 2^57 < 2^7 := by omega
    have hhi_mod : (hi.val * 2^7) % 2^64 = (hi.val % 2^57) * 2^7 := by
      have : 2^64 = 2^57 * 2^7 := by decide
      rw [this, Nat.mul_mod_mul_right]
    change ((word (lo.val / 2^57) : U64).val ||| (word (hi.val * 2^7) : U64).val) % 2^35 = _
    rw [wval (show lo.val / 2^57 < 2^64 by omega), valWord]
    change (lo.val / 2^57 ||| hi.val * 2^7 % 2^64) % 2^35 = _
    rw [hhi_mod, Nat.or_comm, ← Nat.shiftLeft_eq,
        pack (hi.val % 2^57) 7 (lo.val / 2^57) hq]
    have hd57 : d / 2^57 = lo.val / 2^57 + hi.val * 2^7 := by
      dsimp only [d]; have : 2^64 = 2^57 * 2^7 := by decide
      rw [this, Nat.mul_assoc, Nat.mul_comm (2^57), Nat.add_mul_div_right _ _ (by decide), Nat.mul_comm]
    rw [hd57, Nat.add_comm (lo.val / 2^57)]
    have hmod35 : (hi.val * 2^7) % 2^35 = ((hi.val % 2^57) * 2^7) % 2^35 := by
      have : hi.val * 2^7 = (hi.val % 2^57) * 2^7 + 2^35 * (2^29 * (hi.val / 2^57)) := by omega
      rw [this, Nat.add_mul_mod_self_left]
    rw [Nat.add_mod, ← hmod35, ← Nat.add_mod]
  have h_hi28 : hi >>> 28#i32 = ok (word (hi.val / 2^28) : U64) := by
    rw [shri _ _ (by decide) (by decide)]; simp [Nat.shiftRight_eq_div_pow]
  have hr2_eq : hi.val / 2^28 % 2^24 = d / 2^92 % 2^24 := by
    have hd92 : d / 2^92 = hi.val / 2^28 := by
      dsimp only [d]
      rw [show (2^92 : Nat) = 2^64 * 2^28 by decide, ← Nat.div_div_eq_div_mul,
          Nat.mul_comm (2^64), Nat.add_mul_div_right _ _ (by decide),
          Nat.div_eq_of_lt hlo, Nat.zero_add]
    rw [hd92]
  have h_hi52 : hi >>> 52#i32 = ok (word (hi.val / 2^52) : U64) := by
    rw [shri _ _ (by decide) (by decide)]; simp [Nat.shiftRight_eq_div_pow]
  have hr3_eq : hi.val / 2^52 % 2^12 = d / 2^116 % 2^12 := by
    have hd116 : d / 2^116 = hi.val / 2^52 := by
      dsimp only [d]
      rw [show (2^116 : Nat) = 2^64 * 2^52 by decide, ← Nat.div_div_eq_div_mul,
          Nat.mul_comm (2^64), Nat.add_mul_div_right _ _ (by decide),
          Nat.div_eq_of_lt hlo, Nat.zero_add]
    rw [hd116]
  have hc2_lt : choose 26 12 < 2^32 := choose_lt_u32 (by omega)
  have hc3_lt : choose 14 9 < 2^32 := choose_lt_u32 (by omega)
  have hr2_lt : d / 2^92 % 2^24 < 2^32 := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  have hr3_lt : d / 2^116 % 2^12 < 2^32 := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  have hcap := SlincsV2S1.s1_slice_capacities
  have hcap0 : d % 2^57 < choose 64 23 := by
    rw [Review.Cns.choose_eq]; exact Nat.lt_trans (Nat.mod_lt _ (by decide)) hcap.1
  have hcap1 : d / 2^57 % 2^35 < choose 41 14 := by
    rw [Review.Cns.choose_eq]; exact Nat.lt_trans (Nat.mod_lt _ (by decide)) hcap.2.1
  have hcap2 : d / 2^92 % 2^24 < choose 27 12 := by
    rw [Review.Cns.choose_eq]; exact Nat.lt_trans (Nat.mod_lt _ (by decide)) hcap.2.2.1
  have hcap3 : d / 2^116 % 2^12 < choose 15 9 := by
    rw [Review.Cns.choose_eq]; exact Nat.lt_trans (Nat.mod_lt _ (by decide)) hcap.2.2.2.1
  have hhi28_w : (word (hi.val / 2^28) : U64).val = hi.val / 2^28 := wval (show hi.val / 2^28 < 2^64 by omega)
  have hhi52_w : (word (hi.val / 2^52) : U64).val = hi.val / 2^52 := wval (show hi.val / 2^52 < 2^64 by omega)
  have hr2_w : (word (d / 2^92 % 2^24) : U64).val = d / 2^92 % 2^24 := wval (show d / 2^92 % 2^24 < 2^64 by omega)
  have hr3_w : (word (d / 2^116 % 2^12) : U64).val = d / 2^116 % 2^12 := wval (show d / 2^116 % 2^12 < 2^64 by omega)
  have hc2_w : (word (choose 26 12) : U64).val = choose 26 12 := wval (choose_lt_u64 (by omega))
  have hc3_w : (word (choose 14 9) : U64).val = choose 14 9 := wval (choose_lt_u64 (by omega))
  unfold seed
  simp only [s57, m57, s35, m35, s24, m24, s12, m12, h_lo57, h_hi7, h_hi28, h_hi52,
    c0, c1, c2, c3, bind_ok, Std.lift,
    and_mask_pow _ 57 (by decide), and_mask_pow _ 35 (by decide),
    and_mask_pow _ 24 (by decide), and_mask_pow _ 12 (by decide),
    hr0_eq, h_or1, hhi28_w, hr2_eq, hhi52_w, hr3_eq]
  rw [U32.Insts.CoreConvertTryFromU64TryFromIntError.try_from,
      narrow _ (by rw [hr2_w]; exact hr2_lt), bind_ok, core.result.Result.expect, bind_ok, hr2_w,
      U32.Insts.CoreConvertTryFromU64TryFromIntError.try_from,
      narrow _ (by rw [hr3_w]; exact hr3_lt), bind_ok, core.result.Result.expect, bind_ok, hr3_w,
      U32.Insts.CoreConvertTryFromU64TryFromIntError.try_from,
      narrow _ (by rw [hc2_w]; exact hc2_lt), bind_ok, core.result.Result.expect, bind_ok, hc2_w,
      U32.Insts.CoreConvertTryFromU64TryFromIntError.try_from,
      narrow _ (by rw [hc3_w]; exact hc3_lt), bind_ok, core.result.Result.expect, bind_ok, hc3_w]
  exact circuit_ok
    ⟨23, d % 2^57, 0, ⟨by omega, by omega, hcap0, by decide, rfl⟩, rfl⟩
    ⟨14, d / 2^57 % 2^35, 0, ⟨by omega, by omega, hcap1, by decide, rfl⟩, rfl⟩
    ⟨12, d / 2^92 % 2^24, 0, ⟨by omega, hcap2, by decide, rfl⟩, rfl⟩
    ⟨9, d / 2^116 % 2^12, 0, ⟨by omega, hcap3, by decide, rfl⟩, rfl⟩

/-- Unconditional bit-exact correctness of the unmodified extracted Rust function
    `blincs_masks.wots_mt_unrank_masks` against `BlincsVerifyImpl.specCnsLoop`. -/
theorem masks (x : Leaf) :
    let d := SlincsV2Prob.bytes16ToNat (bytes x)
    wots_mt_unrank_masks x = ok (
      word (specCnsLoop 63 23 (d % 2^57) 0),
      word (specCnsLoop 40 14 (d / 2^57 % 2^35) 0),
      word (specCnsLoop 26 12 (d / 2^92 % 2^24) 0),
      word (specCnsLoop 14 9  (d / 2^116 % 2^12) 0)) := by
  intro d
  rw [refold]
  unfold load
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hlist⟩ :
      ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15,
        x.val = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] := by
    have hx : x.val.length = 16 := x.property
    match h : x.val, hx with
    | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15], _ =>
      exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, rfl⟩
  simp (disch := simp) only [ix, hlist, valLit, bind_ok, Std.lift,
    List.getElem_cons_zero, List.getElem_cons_succ]
  rw [seed_ok]
  have hd : (core.num.U64.from_le_bytes (Std.Array.make 8#usize [b0, b1, b2, b3, b4, b5, b6, b7])).val +
      2^64 * (core.num.U64.from_le_bytes (Std.Array.make 8#usize [b8, b9, b10, b11, b12, b13, b14, b15])).val = d := by
    rw [fromLE64, fromLE64]
    have hsplit : [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] =
        [b0, b1, b2, b3, b4, b5, b6, b7] ++ [b8, b9, b10, b11, b12, b13, b14, b15] := rfl
    have hle : d = le x.val := rfl
    rw [hle, hlist, hsplit, le_app]
    rfl
  rw [hd]

end Source.Cns

#print axioms Source.Cns.masks
