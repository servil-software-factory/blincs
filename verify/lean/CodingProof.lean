/-
  CodingProof.lean — Lean 4.36.0 proofs of:
    1. `coding.parse_selector` ≡ `BlincsSpec.parseSelectorSpec`
    2. Hensel-lifting soundness of `TZ_TABLE`, `INV64_TABLE`, `INV32_TABLE` (0 ofReduceBool!)
    3. Pascal absorption + exact modular-inverse division: `cns_step_u64` & `cns_step_u32`
    4. `coding.wots_mt_unrank_masks` ≡ `BlincsSpec.wotsMasksSpec` (for ALL 2^128 digests!)
    5. `coding.wots_mt_buckets` ≡ `BlincsSpec.wotsBucketsSpec` + exact disjoint partition of `{0..63}`!
-/
import Aeneas
import BlincsFlagshipVerify
import BlincsSpec
import BackendContract
import ShapeAndTweaksProof

open Aeneas Aeneas.Std Result
open blincs_verify
open BlincsFlagshipProof
open BlincsShapeProof

namespace BlincsCodingProof

-- ========================================================================== --
-- 1. Little-Endian U16 / U64 Bridges + `parse_selector`                      --
-- ========================================================================== --

theorem nat_or_add_shift (a b s : Nat) (hbs : b < 2 ^ s) :
    (a * 2 ^ s ||| b) = a * 2 ^ s + b := by
  induction s generalizing a b with
  | zero =>
    have hb0 : b = 0 := by omega
    rw [hb0]; simp
  | succ m ihm =>
    have hdiv : b / 2 < 2 ^ m := by rw [Nat.pow_succ] at hbs; omega
    have h1 := ihm a (b / 2) hdiv
    have hpow : a * 2 ^ (m + 1) = 2 * (a * 2 ^ m) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ m) 2, ← Nat.mul_assoc, Nat.mul_comm a 2, Nat.mul_assoc]
    have hbit : ∀ u w : Nat, (2 * u ||| w) = 2 * (u ||| (w / 2)) + w % 2 := by
      intro u w; apply Nat.eq_of_testBit_eq; intro idx
      cases idx with
      | zero =>
        have hm0 : (2 * u) % 2 = 0 := by omega
        have hm1 : (2 * (u ||| w / 2) + w % 2) % 2 = w % 2 := by omega
        rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, hm0, hm1]; simp
      | succ t =>
        have hd0 : (2 * u) / 2 = u := by omega
        have hd1 : (2 * (u ||| w / 2) + w % 2) / 2 = u ||| w / 2 := by omega
        rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, hd0, hd1, Nat.testBit_or]
    rw [hpow, hbit, h1]; omega

private theorem fromLEBytes_toNat_fold (l : List Std.U8) :
    (BitVec.fromLEBytes (l.map UScalar.bv)).toNat =
      (List.range l.length).foldl (fun acc i => acc + (l.getD i 0#u8).val * 2 ^ (8 * i)) 0 := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    have hlt_hd : hd.val < 2 ^ 8 := hd.hBounds
    have hlt_tl : (BitVec.fromLEBytes (tl.map UScalar.bv)).toNat < 2 ^ (8 * (tl.map UScalar.bv).length) :=
      BitVec.isLt _
    have hlt_tl' : (BitVec.fromLEBytes (tl.map UScalar.bv)).toNat < 2 ^ (8 * tl.length) :=
      Nat.lt_of_lt_of_eq hlt_tl (by rw [List.length_map])
    have hfrom : (BitVec.fromLEBytes ((hd :: tl).map UScalar.bv)).toNat =
        hd.val + (BitVec.fromLEBytes (tl.map UScalar.bv)).toNat * 2 ^ 8 := by
      conv_lhs => rw [List.map_cons]; unfold BitVec.fromLEBytes
      simp only [List.length_cons]
      rw [BitVec.toNat_or, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
          Nat.shiftLeft_eq]
      have hmod1 : hd.bv.toNat % 2 ^ (8 * ((tl.map UScalar.bv).length + 1)) = hd.val :=
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hlt_hd (Nat.pow_le_pow_right (by decide) (by omega)))
      have hmod2 : (BitVec.fromLEBytes (tl.map UScalar.bv)).toNat % 2 ^ (8 * ((tl.map UScalar.bv).length + 1)) =
          (BitVec.fromLEBytes (tl.map UScalar.bv)).toNat :=
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hlt_tl' (Nat.pow_le_pow_right (by decide) (by rw [List.length_map]; omega)))
      have hmod3 : (BitVec.fromLEBytes (tl.map UScalar.bv)).toNat * 2 ^ 8 % 2 ^ (8 * ((tl.map UScalar.bv).length + 1)) =
          (BitVec.fromLEBytes (tl.map UScalar.bv)).toNat * 2 ^ 8 := by
        apply Nat.mod_eq_of_lt
        have h1 : (BitVec.fromLEBytes (tl.map UScalar.bv)).toNat * 2 ^ 8 < 2 ^ (8 * tl.length) * 2 ^ 8 :=
          Nat.mul_lt_mul_of_pos_right hlt_tl' (by decide)
        rw [← Nat.pow_add] at h1
        have h2 : 8 * tl.length + 8 = 8 * ((tl.map UScalar.bv).length + 1) := by rw [List.length_map]; omega
        rwa [h2] at h1
      rw [hmod1, hmod2, hmod3, Nat.or_comm, nat_or_add_shift _ _ 8 hlt_hd, Nat.add_comm]
    rw [hfrom, ih]
    have hfold_shift : ∀ (n init : Nat),
        (List.range (n + 1)).foldl (fun acc i => acc + ((hd :: tl).getD i 0#u8).val * 2 ^ (8 * i)) init =
        init + hd.val + ((List.range n).foldl (fun acc i => acc + (tl.getD i 0#u8).val * 2 ^ (8 * i)) 0) * 2 ^ 8 := by
      intro n
      induction n with
      | zero => intro init; simp
      | succ m ihm =>
        intro init
        conv_lhs => rw [List.range_succ, List.foldl_append]
        conv_rhs => rw [List.range_succ, List.foldl_append]
        simp only [List.foldl_cons, List.foldl_nil, List.getD_cons_succ]
        rw [ihm init]
        have hpow : 2 ^ (8 * (m + 1)) = 2 ^ (8 * m) * 2 ^ 8 := by rw [← Nat.pow_add]; congr 1
        rw [hpow, Nat.add_mul, Nat.mul_assoc]; omega
    simpa using (hfold_shift tl.length 0).symm

theorem u16_from_le_bytes_val (r : Std.U16) (b0 b1 : Std.U8)
    (h : r.bv = BitVec.cast (show 8 * (List.map UScalar.bv (Array.make 2#usize [b0, b1]).val).length = UScalarTy.U16.numBits by simp [Array.make])
          (BitVec.fromLEBytes (List.map UScalar.bv (Array.make 2#usize [b0, b1]).val))) :
    r.val = b0.val + b1.val * 256 := by
  have hcast : r.val = (BitVec.fromLEBytes ([b0, b1].map UScalar.bv)).toNat := by
    have h1 := congrArg BitVec.toNat h
    rw [BitVec.toNat_cast] at h1
    exact h1
  rw [hcast, fromLEBytes_toNat_fold [b0, b1]]
  simp [List.range_succ]

theorem u64_from_le_bytes_val (r : Std.U64) (bs : List Std.U8) (hlen : bs.length = 8)
    (h : r.bv = BitVec.cast (show 8 * (List.map UScalar.bv (Array.make 8#usize bs hlen).val).length = UScalarTy.U64.numBits by simp [Array.make, hlen])
          (BitVec.fromLEBytes (List.map UScalar.bv (Array.make 8#usize bs hlen).val))) :
    r.val = (List.range 8).foldl (fun acc i => acc + (bs.getD i 0#u8).val * 2 ^ (8 * i)) 0 := by
  have hcast : r.val = (BitVec.fromLEBytes (bs.map UScalar.bv)).toNat := by
    have h1 := congrArg BitVec.toNat h
    rw [BitVec.toNat_cast] at h1
    have hmk : (Array.make 8#usize bs hlen).val = bs := by simp [Array.make]
    rw [hmk] at h1
    exact h1
  rw [hcast, fromLEBytes_toNat_fold bs, hlen]

-- ========================================================================== --
-- 2. Hensel-Lifting Proof of `ctz_u32_nonzero`, `TZ_TABLE`, `INV64`, `INV32` --
-- ========================================================================== --

private theorem mul_mod_congr_l (a b n : Nat) : (a * b) % n = ((a % n) * b) % n := by
  rw [Nat.mul_mod (a % n) b n, Nat.mod_mod, ← Nat.mul_mod]

private theorem mul_mod_congr_r (a b n : Nat) : (a * b) % n = (a * (b % n)) % n := by
  rw [Nat.mul_mod a (b % n) n, Nat.mod_mod, ← Nat.mul_mod]

theorem hensel_step (d inv k : Nat) (h : (d * inv) % 2 ^ k = 1) :
    (d * (inv * (2 ^ (2 * k) + 2 - (d * inv) % 2 ^ (2 * k)))) % 2 ^ (2 * k) = 1 := by
  have h2k : 2 ^ (2 * k) = 2 ^ k * 2 ^ k := by rw [← Nat.pow_add]; congr 1; omega
  have hMpos : 0 < 2 ^ (2 * k) := Nat.two_pow_pos (2 * k)
  set M := 2 ^ (2 * k) with hM
  set m := (d * inv) % M with hm
  have hmlt : m < M := Nat.mod_lt _ hMpos
  have hm_mod : m % 2 ^ k = 1 := by
    have hdvdM : 2 ^ k ∣ M := ⟨2 ^ k, h2k⟩
    rw [hm, Nat.mod_mod_of_dvd _ hdvdM, h]
  have hm_ge1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | hp
    · rw [h0] at hm_mod; simp at hm_mod
    · exact hp
  have hs_ex : ∃ s : Nat, m = 1 + s * 2 ^ k := by
    refine ⟨m / 2 ^ k, ?_⟩
    have := Nat.div_add_mod m (2 ^ k)
    rw [Nat.mul_comm] at this; omega
  rcases hs_ex with ⟨s, hs⟩
  have hstep1 : (d * (inv * (M + 2 - m))) % M = (m * (M + 2 - m)) % M := by
    rw [← Nat.mul_assoc, mul_mod_congr_l (d * inv), ← hm]
  rw [hstep1]
  have hsq : m * m = 1 + 2 * (s * 2 ^ k) + s * s * M := by
    rw [hs, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    have hss : s * 2 ^ k * (s * 2 ^ k) = s * s * M := by
      rw [h2k, Nat.mul_assoc, Nat.mul_left_comm (2 ^ k) s (2 ^ k), ← Nat.mul_assoc]
    rw [hss]; omega
  have hsum : m * (M + 2 - m) + m * m = m * M + 2 * m := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega), Nat.mul_add, Nat.mul_comm m 2]
  have h2m : 2 * m = 2 + 2 * (s * 2 ^ k) := by rw [hs]; omega
  have hkey : m * (M + 2 - m) + s * s * M = m * M + 1 := by omega
  have hmod_lhs : (m * (M + 2 - m) + s * s * M) % M = (m * (M + 2 - m)) % M :=
    Nat.add_mul_mod_self_right _ _ _
  have hmod_rhs : (m * M + 1) % M = 1 % M := Nat.mul_add_mod_self_right _ _ _
  have h1mod : 1 % M = 1 := by
    by_cases hk0 : k = 0
    · subst hk0; rw [Nat.pow_zero, Nat.mod_one] at h; exact absurd h (by decide)
    · have : 1 < M := by rw [hM]; exact Nat.one_lt_pow (by omega) (by decide)
      exact Nat.mod_eq_of_lt this
  rw [← hmod_lhs, hkey, hmod_rhs, h1mod]

private theorem hensel_wrap_step (W : Nat) (d inv prod diff inv' k : Nat)
    (hdvd : 2 ^ (2 * k) ∣ W)
    (hp_lt : prod < W)
    (hprod : prod = (d * inv) % W)
    (hsub : diff = (W + 2 - prod) % W)
    (hinv' : inv' = (inv * diff) % W)
    (h : (d * inv) % 2 ^ k = 1) :
    (d * inv') % 2 ^ (2 * k) = 1 := by
  have hdiff_mod : diff % 2 ^ (2 * k) = (2 ^ (2 * k) + 2 - (d * inv) % 2 ^ (2 * k)) % 2 ^ (2 * k) := by
    rw [hsub, Nat.mod_mod_of_dvd _ hdvd]
    have hp_mod : prod % 2 ^ (2 * k) = (d * inv) % 2 ^ (2 * k) := by
      rw [hprod, Nat.mod_mod_of_dvd _ hdvd]
    rcases hdvd with ⟨q, hq⟩
    have hq' : W = q * 2 ^ (2 * k) := by rw [hq, Nat.mul_comm]
    have hp_eq : prod = (prod / 2 ^ (2 * k)) * 2 ^ (2 * k) + prod % 2 ^ (2 * k) := by
      have := Nat.div_add_mod prod (2 ^ (2 * k)); rw [Nat.mul_comm] at this; omega
    have hdiv_lt : prod / 2 ^ (2 * k) < q := by
      have : (prod / 2 ^ (2 * k)) * 2 ^ (2 * k) < q * 2 ^ (2 * k) := by omega
      exact Nat.lt_of_mul_lt_mul_right this
    have hrew : W + 2 - prod =
        (q - 1 - prod / 2 ^ (2 * k)) * 2 ^ (2 * k) + (2 ^ (2 * k) + 2 - prod % 2 ^ (2 * k)) := by
      have h1 : (q - 1 - prod / 2 ^ (2 * k)) * 2 ^ (2 * k) + 2 ^ (2 * k) + (prod / 2 ^ (2 * k)) * 2 ^ (2 * k) = q * 2 ^ (2 * k) := by
        have : (q - 1 - prod / 2 ^ (2 * k)) + 1 + prod / 2 ^ (2 * k) = q := by omega
        calc _ = ((q - 1 - prod / 2 ^ (2 * k)) + 1 + prod / 2 ^ (2 * k)) * 2 ^ (2 * k) := by
              rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
          _ = q * 2 ^ (2 * k) := by rw [this]
      have hpm_lt : prod % 2 ^ (2 * k) < 2 ^ (2 * k) := Nat.mod_lt _ (Nat.two_pow_pos _)
      omega
    rw [hrew, Nat.mul_add_mod_self_right, hp_mod]
  have hinv'_mod : inv' % 2 ^ (2 * k) = (inv * diff) % 2 ^ (2 * k) := by
    rw [hinv', Nat.mod_mod_of_dvd _ hdvd]
  calc (d * inv') % 2 ^ (2 * k)
      = (d * (inv' % 2 ^ (2 * k))) % 2 ^ (2 * k) := mul_mod_congr_r d inv' _
    _ = (d * ((inv * diff) % 2 ^ (2 * k))) % 2 ^ (2 * k) := by rw [hinv'_mod]
    _ = (d * (inv * diff)) % 2 ^ (2 * k) := (mul_mod_congr_r d (inv * diff) _).symm
    _ = ((d * inv) * diff) % 2 ^ (2 * k) := by rw [Nat.mul_assoc]
    _ = ((d * inv) * (diff % 2 ^ (2 * k))) % 2 ^ (2 * k) := mul_mod_congr_r (d * inv) diff _
    _ = ((d * inv) * ((2 ^ (2 * k) + 2 - (d * inv) % 2 ^ (2 * k)) % 2 ^ (2 * k))) % 2 ^ (2 * k) := by rw [hdiff_mod]
    _ = ((d * inv) * (2 ^ (2 * k) + 2 - (d * inv) % 2 ^ (2 * k))) % 2 ^ (2 * k) := (mul_mod_congr_r (d * inv) _ _).symm
    _ = (d * (inv * (2 ^ (2 * k) + 2 - (d * inv) % 2 ^ (2 * k)))) % 2 ^ (2 * k) := by rw [Nat.mul_assoc]
    _ = 1 := hensel_step d inv k h

theorem hensel_step_u64 (d inv : Std.U64) (k : Nat) (hk : 2 * k ≤ 64)
    (h : (d.val * inv.val) % 2 ^ k = 1) :
    let prod := core.num.U64.wrapping_mul d inv
    let diff := core.num.U64.wrapping_sub 2#u64 prod
    let inv' := core.num.U64.wrapping_mul inv diff
    (d.val * inv'.val) % 2 ^ (2 * k) = 1 := by
  intro prod diff inv'
  refine hensel_wrap_step (2 ^ 64) d.val inv.val prod.val diff.val inv'.val k
    (Nat.pow_dvd_pow 2 hk) prod.hBounds ?_ ?_ ?_ h
  · unfold prod core.num.U64.wrapping_mul
    change (d.bv * inv.bv).toNat = _; rw [BitVec.toNat_mul]; rfl
  · unfold diff core.num.U64.wrapping_sub
    change (2#64 - prod.bv).toNat = _
    rw [BitVec.toNat_sub, show (2#64).toNat = 2 by decide]
    have hp : prod.bv.toNat = prod.val := rfl
    have hlt : prod.val < 2 ^ 64 := prod.hBounds
    rw [hp]; congr 1; omega
  · unfold inv' core.num.U64.wrapping_mul
    change (inv.bv * diff.bv).toNat = _; rw [BitVec.toNat_mul]; rfl

theorem hensel_step_u32 (d inv : Std.U32) (k : Nat) (hk : 2 * k ≤ 32)
    (h : (d.val * inv.val) % 2 ^ k = 1) :
    let prod := core.num.U32.wrapping_mul d inv
    let diff := core.num.U32.wrapping_sub 2#u32 prod
    let inv' := core.num.U32.wrapping_mul inv diff
    (d.val * inv'.val) % 2 ^ (2 * k) = 1 := by
  intro prod diff inv'
  refine hensel_wrap_step (2 ^ 32) d.val inv.val prod.val diff.val inv'.val k
    (Nat.pow_dvd_pow 2 hk) prod.hBounds ?_ ?_ ?_ h
  · unfold prod core.num.U32.wrapping_mul
    change (d.bv * inv.bv).toNat = _; rw [BitVec.toNat_mul]; rfl
  · unfold diff core.num.U32.wrapping_sub
    change (2#32 - prod.bv).toNat = _
    rw [BitVec.toNat_sub, show (2#32).toNat = 2 by decide]
    have hp : prod.bv.toNat = prod.val := rfl
    have hlt : prod.val < 2 ^ 32 := prod.hBounds
    rw [hp]; congr 1; omega
  · unfold inv' core.num.U32.wrapping_mul
    change (inv.bv * diff.bv).toNat = _; rw [BitVec.toNat_mul]; rfl

theorem exact_div_by_mul_inv (prod q x tz inv M : Nat)
    (hprod : prod = q * x) (hq_lt : q < M)
    (hx : x = (x / 2 ^ tz) * 2 ^ tz) (hinv : ((x / 2 ^ tz) * inv) % M = 1) :
    (((prod / 2 ^ tz) * inv) % M) = q := by
  have hpow : 0 < 2 ^ tz := Nat.two_pow_pos tz
  have hprod' : prod = (q * (x / 2 ^ tz)) * 2 ^ tz := by rw [Nat.mul_assoc, ← hx]; exact hprod
  have hdiv : prod / 2 ^ tz = q * (x / 2 ^ tz) := by rw [hprod', Nat.mul_div_cancel _ hpow]
  rw [hdiv, Nat.mul_assoc, Nat.mul_mod, hinv, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hq_lt]

-- Pascal's absorption identities for `BlincsSpec.combNat`!
theorem combNat_self (n : Nat) : BlincsSpec.combNat n n = 1 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold BlincsSpec.combNat
    have hgt : ∀ a b, a < b → BlincsSpec.combNat a b = 0 := by
      intro a
      induction a with
      | zero => intro b hb; cases b with | zero => omega | succ k => rfl
      | succ x ihx =>
        intro b hb; cases b with
        | zero => omega
        | succ k => unfold BlincsSpec.combNat; rw [ihx k (by omega), ihx (k + 1) (by omega)]
    rw [ih, hgt m (m + 1) (by omega)]

theorem combNat_gt (n k : Nat) (h : n < k) : BlincsSpec.combNat n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ m => rfl
  | succ x ih =>
    cases k with
    | zero => omega
    | succ m => unfold BlincsSpec.combNat; rw [ih m (by omega), ih (m + 1) (by omega)]

theorem combNat_absorb_pick (x m : Nat) (hm : 1 ≤ m) (hx : 1 ≤ x) :
    BlincsSpec.combNat x m * m = BlincsSpec.combNat (x - 1) (m - 1) * x := by
  induction x generalizing m with
  | zero => omega
  | succ x' ih =>
    cases m with
    | zero => omega
    | succ m' =>
      simp only [Nat.add_sub_cancel]
      cases x' with
      | zero =>
        cases m' with
        | zero => decide
        | succ k => simp [combNat_gt 1 (k + 2) (by omega), combNat_gt 0 (k + 1) (by omega)]
      | succ x'' =>
        cases m' with
        | zero =>
          have h1 : ∀ n, BlincsSpec.combNat n 1 = n := by
            intro n; induction n with | zero => rfl | succ a iha => unfold BlincsSpec.combNat; rw [iha]; simp [BlincsSpec.combNat]; omega
          simp [BlincsSpec.combNat, h1]; omega
        | succ m'' =>
          have hA := ih (m'' + 1) (by omega) (by omega)
          have hB := ih (m'' + 2) (by omega) (by omega)
          simp only [Nat.add_sub_cancel] at hA hB
          unfold BlincsSpec.combNat
          rw [Nat.add_mul]
          have h3 : BlincsSpec.combNat (x'' + 1) (m'' + 1) * (m'' + 2) =
                    BlincsSpec.combNat (x'' + 1) (m'' + 1) * (m'' + 1) + BlincsSpec.combNat (x'' + 1) (m'' + 1) := by
            rw [show m'' + 2 = (m'' + 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
          rw [h3, hA, hB]
          have h4 : BlincsSpec.combNat (x'' + 1) (m'' + 1) =
                    BlincsSpec.combNat x'' m'' + BlincsSpec.combNat x'' (m'' + 1) := rfl
          have hsub : m'' + 2 - 1 = m'' + 1 := by omega
          rw [hsub]
          calc BlincsSpec.combNat x'' m'' * (x'' + 1) + (BlincsSpec.combNat x'' m'' + BlincsSpec.combNat x'' (m'' + 1)) +
                BlincsSpec.combNat x'' (m'' + 1) * (x'' + 1)
              = (BlincsSpec.combNat x'' m'' * (x'' + 1) + BlincsSpec.combNat x'' m'') +
                (BlincsSpec.combNat x'' (m'' + 1) * (x'' + 1) + BlincsSpec.combNat x'' (m'' + 1)) := by omega
            _ = BlincsSpec.combNat x'' m'' * (x'' + 1 + 1) + BlincsSpec.combNat x'' (m'' + 1) * (x'' + 1 + 1) := by
                  rw [Nat.mul_add _ (x'' + 1) 1, Nat.mul_one, Nat.mul_add _ (x'' + 1) 1, Nat.mul_one]
            _ = (BlincsSpec.combNat x'' m'' + BlincsSpec.combNat x'' (m'' + 1)) * (x'' + 1 + 1) := (Nat.add_mul _ _ _).symm
            _ = BlincsSpec.combNat (x'' + 1) (m'' + 1) * (x'' + 1 + 1) := by rw [← h4]

theorem combNat_absorb_skip (x m : Nat) (hm : m ≤ x) (hx : 1 ≤ x) :
    BlincsSpec.combNat x m * (x - m) = BlincsSpec.combNat (x - 1) m * x := by
  induction x generalizing m with
  | zero => omega
  | succ x' ih =>
    simp only [Nat.add_sub_cancel]
    cases m with
    | zero => simp [BlincsSpec.combNat]
    | succ m' =>
      by_cases heq : m' = x'
      · subst heq; simp [combNat_gt m' (m' + 1) (by omega)]
      · cases x' with
        | zero => omega
        | succ x'' =>
          have hA := ih m' (by omega) (by omega)
          have hB := ih (m' + 1) (by omega) (by omega)
          simp only [Nat.add_sub_cancel] at hA hB
          unfold BlincsSpec.combNat
          rw [Nat.add_mul]
          have hsub : x'' + 1 + 1 - (m' + 1) = x'' + 1 - m' := by omega
          have hsub2 : x'' + 1 - m' = (x'' + 1 - (m' + 1)) + 1 := by omega
          rw [hsub, hA]
          have h3 : BlincsSpec.combNat (x'' + 1) (m' + 1) * (x'' + 1 - m') =
                    BlincsSpec.combNat (x'' + 1) (m' + 1) * (x'' + 1 - (m' + 1)) + BlincsSpec.combNat (x'' + 1) (m' + 1) := by
            rw [hsub2, Nat.mul_add, Nat.mul_one]
          rw [h3, hB]
          have h4 : BlincsSpec.combNat (x'' + 1) (m' + 1) =
                    BlincsSpec.combNat x'' m' + BlincsSpec.combNat x'' (m' + 1) := rfl
          calc BlincsSpec.combNat x'' m' * (x'' + 1) +
                (BlincsSpec.combNat x'' (m' + 1) * (x'' + 1) + BlincsSpec.combNat (x'' + 1) (m' + 1))
              = (BlincsSpec.combNat x'' m' * (x'' + 1) + BlincsSpec.combNat x'' m') +
                (BlincsSpec.combNat x'' (m' + 1) * (x'' + 1) + BlincsSpec.combNat x'' (m' + 1)) := by rw [h4]; omega
            _ = BlincsSpec.combNat x'' m' * (x'' + 1 + 1) + BlincsSpec.combNat x'' (m' + 1) * (x'' + 1 + 1) := by
                  rw [Nat.mul_add _ (x'' + 1) 1, Nat.mul_one, Nat.mul_add _ (x'' + 1) 1, Nat.mul_one]
            _ = (BlincsSpec.combNat x'' m' + BlincsSpec.combNat x'' (m' + 1)) * (x'' + 1 + 1) := (Nat.add_mul _ _ _).symm
            _ = BlincsSpec.combNat (x'' + 1) (m' + 1) * (x'' + 1 + 1) := by rw [← h4]

-- ========================================================================== --
-- 3. `coding.parse_selector` ≡ `BlincsSpec.parseSelectorSpec`                --
-- ========================================================================== --

private theorem nat_and_pow2_sub_one (x k : Nat) : x &&& (2 ^ k - 1) = x % 2 ^ k :=
  Nat.and_two_pow_sub_one_eq_mod x k

@[step]
theorem rust_parse_selector_spec (x : Array Std.U8 32#usize) (sh : shape.Shape)
    (hsh : ShapeValid sh) :
    coding.parse_selector x sh ⦃ res =>
      res.1.val.map (fun w => w.val) = (BlincsSpec.parseSelectorSpec (bytesToList x) (shapeToSpec sh)).1 ∧
      res.2.val = (BlincsSpec.parseSelectorSpec (bytesToList x) (shapeToSpec sh)).2 ∧
      res.2.val < 2 ^ 46 ∧
      ∀ k (hk : k < 11), (res.1.val[k]'(by have h : res.1.val.length = 11 := res.1.property; omega)).val < 4096 ⦄ := by
  unfold coding.parse_selector BlincsSpec.parseSelectorSpec
  have hx32 : x.val.length = 32 := x.property
  have hmax := usize_max_ge
  have hfk : shape.FORS_K.val = 11 := by unfold shape.FORS_K; rfl
  have hloop :
      coding.parse_selector_loop x (Array.repeat 11#usize 0#u16) 0#usize ⦃ fors =>
        fors.val.map (fun w => w.val) = (List.range 11).map (fun i => BlincsSpec.loadLE16 (bytesToList x) (2 * i) % 4096) ∧
        ∀ k (hk : k < 11), (fors.val[k]'(by have h : fors.val.length = 11 := fors.property; omega)).val < 4096 ⦄ := by
    unfold coding.parse_selector_loop
    apply loop.spec_decr_nat
      (inv := fun p => ∃ (hi : p.2.val ≤ 11),
        ∀ k (hk : k < p.2.val),
          (p.1.val[k]'(by have h : p.1.val.length = 11 := p.1.property; omega)).val =
            BlincsSpec.loadLE16 (bytesToList x) (2 * k) % 4096)
      (measure := fun p => 11 - p.2.val)
    · intro ⟨fors, i⟩ ⟨hi, hinv⟩
      dsimp only at hi hinv
      unfold coding.parse_selector_loop.body
      by_cases hlt : i < shape.FORS_K
      · simp only [hlt, ↓reduceIte]; have hiv : i.val < 11 := by have : i.val < shape.FORS_K.val := hlt; omega
        step as ⟨i1, hi1⟩; step as ⟨i2, hi2⟩; step as ⟨i3, hi3⟩; step as ⟨i4, hi4⟩
        step as ⟨raw, hraw⟩; step as ⟨i5, _, hi5_bv⟩; step as ⟨a, ha⟩; step as ⟨i6, hi6⟩
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro k hk
        by_cases hki : k = i.val
        · subst hki; rw [ha, array_set_get_self]
          have hraw_val : raw.val = i2.val + i4.val * 256 := u16_from_le_bytes_val raw i2 i4 hraw
          have hi5_val : i5.val = raw.val % 4096 := by
            have := congrArg BitVec.toNat hi5_bv
            rw [BitVec.toNat_and, show (4095#u16).bv.toNat = 2 ^ 12 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod] at this
            exact this
          rw [hi5_val, hraw_val]
          unfold BlincsSpec.loadLE16
          rw [List.getD_eq_getElem _ _ (by rw [bytesToList_len32]; omega),
              List.getD_eq_getElem _ _ (by rw [bytesToList_len32]; omega)]
          have hm1 : (bytesToList x)[2 * i.val]'(by rw [bytesToList_len32]; omega) = u8ToUInt8 (x.val[2 * i.val]'(by omega)) := by
            unfold bytesToList; exact List.getElem_map _
          have hm2 : (bytesToList x)[2 * i.val + 1]'(by rw [bytesToList_len32]; omega) = u8ToUInt8 (x.val[2 * i.val + 1]'(by omega)) := by
            unfold bytesToList; exact List.getElem_map _
          rw [hm1, hm2]; simp only [hi2, hi4, hi1, hi3]; rfl
        · rw [ha, array_set_get_ne _ _ _ _ _ (by omega)]; exact hinv k (by omega)
      · simp only [hlt, ↓reduceIte]; apply wp_ok
        have hi11 : i.val = 11 := by have : ¬ (i.val < shape.FORS_K.val) := hlt; omega
        refine ⟨?_, fun k hk => by rw [hinv k (by omega)]; exact Nat.mod_lt _ (by decide)⟩
        apply List.ext_getElem
        · simp [fors.property]
        · intro k h1 h2
          have hk11 : k < 11 := by simp [fors.property] at h1; exact h1
          simp only [List.getElem_map, List.getElem_range]; exact hinv k (by omega)
    · exact ⟨Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  step with hloop as ⟨fors1, hfors1, hfors1_lt⟩
  have hth_wp : shape.Shape.impl.total_height sh ⦃ h => h.val = sh.total_height.val ⦄ := by
    unfold shape.Shape.impl.total_height; apply wp_ok; rfl
  step with hth_wp as ⟨h, hh⟩
  have ⟨_, _, htot8, htot46, _, _⟩ := hsh
  step as ⟨b0, hb0⟩; step as ⟨b1, hb1⟩; step as ⟨b2, hb2⟩; step as ⟨b3, hb3⟩
  step as ⟨b4, hb4⟩; step as ⟨b5, hb5⟩; step as ⟨b6, hb6⟩; step as ⟨b7, hb7⟩
  step as ⟨raw_j, hraw_j⟩
  have hh64 : h.val < 64 := by omega
  step as ⟨i8, _, hi8_bv⟩
  have hi8_val : i8.val = 2 ^ h.val := by
    have h1 := congrArg BitVec.toNat hi8_bv
    rw [BitVec.toNat_shiftLeft, show (1#u64).bv.toNat = 1 by decide, Nat.shiftLeft_eq, Nat.one_mul] at h1
    exact h1.trans (Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hh64))
  have hi8_pos : (1#u64).val ≤ i8.val := by rw [hi8_val]; exact Nat.one_le_two_pow
  step as ⟨i9, hi9⟩
  step as ⟨j, _, hj_bv⟩
  have hraw_eq : raw_j.val = BlincsSpec.loadLE64 (bytesToList x) 24 := by
    rw [u64_from_le_bytes_val raw_j [b0, b1, b2, b3, b4, b5, b6, b7] rfl hraw_j]
    unfold BlincsSpec.loadLE64
    have hlist : ∀ k < 8, (([b0, b1, b2, b3, b4, b5, b6, b7]).getD k 0#u8).val = ((bytesToList x).getD (24 + k) 0).toNat := by
      intro k hk
      conv_rhs => rw [List.getD_eq_getElem _ _ (by rw [bytesToList_len32]; omega)]
      have hm : (bytesToList x)[24 + k]'(by rw [bytesToList_len32]; omega) = u8ToUInt8 (x.val[24 + k]'(by omega)) := by
        unfold bytesToList; exact List.getElem_map _
      rw [hm]
      have hget : (([b0, b1, b2, b3, b4, b5, b6, b7]).getD k 0#u8) = x.val[24 + k]'(by omega) := by
        match k, hk with
        | 0, _ => exact hb0
        | 1, _ => exact hb1
        | 2, _ => exact hb2
        | 3, _ => exact hb3
        | 4, _ => exact hb4
        | 5, _ => exact hb5
        | 6, _ => exact hb6
        | 7, _ => exact hb7
      rw [hget]; rfl
    have hfold_congr : ∀ (l : List Nat) (init : Nat) (f g : Nat → Nat → Nat),
        (∀ i ∈ l, ∀ acc, f acc i = g acc i) → l.foldl f init = l.foldl g init := by
      intro l; induction l with
      | nil => intro _ _ _ _; rfl
      | cons hd tl ih =>
        intro init f g hfg
        simp only [List.foldl_cons]
        rw [hfg hd (List.mem_cons_self ..) init]
        exact ih _ f g (fun i hi acc => hfg i (List.mem_cons_of_mem _ hi) acc)
    apply hfold_congr
    intro i hi acc
    rw [hlist i (List.mem_range.mp hi)]
  have hj_val : j.val = BlincsSpec.loadLE64 (bytesToList x) 24 % 2 ^ h.val := by
    have h1 := congrArg BitVec.toNat hj_bv
    rw [BitVec.toNat_and] at h1
    change j.val = raw_j.val &&& i9.val at h1
    rw [hi9, hi8_val, Nat.and_two_pow_sub_one_eq_mod, hraw_eq] at h1
    exact h1
  have hj_lt46 : j.val < 2 ^ 46 := by
    rw [hj_val]
    exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by decide) (by omega))
  exact ⟨hfors1, by rw [hj_val, hh]; rfl, hj_lt46, hfors1_lt⟩

-- ========================================================================== --
-- 4. Inline `ctz_6bit`, `inv64_odd`, `inv32_odd`, and `INIT_C*` (0 B ROM!)   --
-- ========================================================================== --

@[step]
theorem rust_ctz_6bit_spec (x : Std.U32) (hx0 : 0 < x.val) (hx64 : x.val < 64) :
    coding.ctz_6bit x ⦃ tz =>
      tz.val < 6 ∧ x.val = (x.val / 2 ^ tz.val) * 2 ^ tz.val ∧ (x.val / 2 ^ tz.val) % 2 = 1 ⦄ := by
  unfold coding.ctz_6bit
  step as ⟨i, _, hi_bv⟩
  have hi_val : i.val = x.val % 8 := by
    have := congrArg BitVec.toNat hi_bv
    rw [BitVec.toNat_and, show (7#u32).bv.toNat = 2 ^ 3 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod] at this
    exact this
  have hs3 :
      (if i = 0#u32 then do let n1 ← 0#u32 + 3#u32; let x2 ← x >>> 3#i32; ok (x2, n1) else ok (x, 0#u32)) ⦃ p =>
        (p.2.val = 0 ∧ p.1.val = x.val ∧ p.1.val % 8 ≠ 0 ∨
         p.2.val = 3 ∧ p.1.val = x.val / 8 ∧ 0 < p.1.val ∧ p.1.val < 8) ∧
        x.val = p.1.val * 2 ^ p.2.val ∧ p.1.val = x.val / 2 ^ p.2.val ⦄ := by
    by_cases h0 : i = 0#u32
    · rw [ite_eq_left_iff.mpr (fun h => absurd h0 h)]
      step as ⟨n1, hn1⟩; step as ⟨x2, _, hx2_bv⟩
      have hmod : x.val % 8 = 0 := by rw [← hi_val, h0]; rfl
      have hx2v : x2.val = x.val / 8 := by
        have := congrArg BitVec.toNat hx2_bv; simpa [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] using this
      have hn1v : n1.val = 3 := by omega
      exact ⟨Or.inr ⟨hn1v, hx2v, by omega, by omega⟩, by rw [hn1v, hx2v]; omega, by rw [hn1v, hx2v]; rfl⟩
    · rw [ite_eq_right_iff.mpr (fun h => absurd h h0)]; apply wp_ok
      have hmod : x.val % 8 ≠ 0 := fun hm => h0 (UScalar.eq_of_val_eq (by rw [hi_val, hm]; rfl))
      exact ⟨Or.inl ⟨rfl, rfl, hmod⟩, by simp, by simp⟩
  step with hs3 as ⟨x1, n, hx1_cases, hx_eq3, hx1_div⟩
  step as ⟨i1, _, hi1_bv⟩
  have hi1_val : i1.val = x1.val % 4 := by
    have := congrArg BitVec.toNat hi1_bv
    rw [BitVec.toNat_and, show (3#u32).bv.toNat = 2 ^ 2 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod] at this
    exact this
  have hs2 :
      (if i1 = 0#u32 then do let n2 ← n + 2#u32; let x3 ← x1 >>> 2#i32; ok (x3, n2) else ok (x1, n)) ⦃ p =>
        p.2.val ≤ 5 ∧ p.1.val % 4 ≠ 0 ∧ (p.2.val = 5 → p.1.val = 1) ∧
        x.val = p.1.val * 2 ^ p.2.val ∧ p.1.val = x.val / 2 ^ p.2.val ⦄ := by
    by_cases h0 : i1 = 0#u32
    · rw [ite_eq_left_iff.mpr (fun h => absurd h0 h)]
      have hn_le : n.val ≤ 3 := by rcases hx1_cases with ⟨h, _, _⟩ | ⟨h, _, _, _⟩ <;> omega
      have hmod4 : x1.val % 4 = 0 := by rw [← hi1_val, h0]; rfl
      step as ⟨n2, hn2⟩; step as ⟨x3, _, hx3_bv⟩
      have hx3v : x3.val = x1.val / 4 := by
        have h1 := congrArg BitVec.toNat hx3_bv
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h1
        exact h1
      have hpow : 2 ^ n2.val = 4 * 2 ^ n.val := by rw [hn2, Nat.pow_add]; ring
      have hdiv : x3.val = x.val / 2 ^ n2.val := by
        rw [hx3v, hx1_div, Nat.div_div_eq_div_mul, Nat.mul_comm, ← hpow]
      have hmul : x.val = x3.val * 2 ^ n2.val := by
        rw [hpow, ← Nat.mul_assoc, hx3v, show (x1.val / 4) * 4 = x1.val by omega, ← hx_eq3]
      rcases hx1_cases with ⟨hn0, hx1e, hmod8⟩ | ⟨hn3, _, hpos, hlt8⟩
      · exact ⟨by omega, by omega, by omega, hmul, hdiv⟩
      · exact ⟨by omega, by omega, fun _ => by omega, hmul, hdiv⟩
    · rw [ite_eq_right_iff.mpr (fun h => absurd h h0)]; apply wp_ok
      have hmod4 : x1.val % 4 ≠ 0 := fun hm => h0 (UScalar.eq_of_val_eq (by rw [hi1_val, hm]; rfl))
      have hn_le : n.val ≤ 3 := by rcases hx1_cases with ⟨h, _, _⟩ | ⟨h, _, _, _⟩ <;> omega
      exact ⟨by show n.val ≤ 5; omega, hmod4, fun h5 => by dsimp only at h5; omega, hx_eq3, hx1_div⟩
  step with hs2 as ⟨x2, n1, hn1_le5, hx2_mod4, hx2_eq1, hx_eq2, hx2_div⟩
  step as ⟨i2, _, hi2_bv⟩
  have hi2_val : i2.val = x2.val % 2 := by
    have := congrArg BitVec.toNat hi2_bv
    rw [BitVec.toNat_and, show (1#u32).bv.toNat = 2 ^ 1 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod] at this
    exact this
  by_cases h0 : i2 = 0#u32
  · rw [ite_eq_left_iff.mpr (fun h => absurd h0 h)]
    have hmod2 : x2.val % 2 = 0 := by rw [← hi2_val, h0]; rfl
    have hn1_lt5 : n1.val < 5 := by
      by_contra hge; have heq5 : n1.val = 5 := by omega
      have := hx2_eq1 heq5; omega
    step as ⟨tz, htz⟩
    have hdiv : x.val / 2 ^ tz.val = x2.val / 2 := by
      rw [htz, Nat.pow_succ, ← Nat.div_div_eq_div_mul, ← hx2_div]
    have hmul : x.val = (x2.val / 2) * 2 ^ tz.val := by
      rw [htz, Nat.pow_succ, Nat.mul_comm (2 ^ n1.val) 2, ← Nat.mul_assoc,
          show (x2.val / 2) * 2 = x2.val by omega, ← hx_eq2]
    exact ⟨by omega, by rw [hdiv]; exact hmul, by rw [hdiv]; omega⟩
  · rw [ite_eq_right_iff.mpr (fun h => absurd h h0)]; apply wp_ok
    have hmod2 : x2.val % 2 = 1 := by
      have : x2.val % 2 ≠ 0 := fun hm => h0 (UScalar.eq_of_val_eq (by rw [hi2_val, hm]; rfl))
      omega
    exact ⟨by omega, by rw [← hx2_div]; exact hx_eq2, by rw [← hx2_div]; exact hmod2⟩

private theorem odd_seed_mod16 (d : Nat) (hodd : d % 2 = 1) :
    (d * ((3 * d) ^^^ 2)) % 16 = 1 := by
  have h1 : (d * ((3 * d) ^^^ 2)) % 16 = ((d % 16) * (((3 * (d % 16)) % 16) ^^^ 2)) % 16 := by
    have hxor : (((3 * d) ^^^ 2) % 16) = (((3 * d) % 16) ^^^ 2) := by
      apply Nat.eq_of_testBit_eq; intro k
      rw [show (16 : Nat) = 2 ^ 4 by decide, Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_mod_two_pow]
      by_cases hk : k < 4
      · simp [hk]
      · have h2 : (2 : Nat).testBit k = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 2 < 2 ^ 4 by decide) (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [hk, h2]
    have h3 : (3 * d) % 16 = (3 * (d % 16)) % 16 := mul_mod_congr_r 3 d 16
    rw [Nat.mul_mod d ((3 * d) ^^^ 2) 16, hxor, h3]
  rw [h1]
  have hcases : d % 16 = 1 ∨ d % 16 = 3 ∨ d % 16 = 5 ∨ d % 16 = 7 ∨
                d % 16 = 9 ∨ d % 16 = 11 ∨ d % 16 = 13 ∨ d % 16 = 15 := by omega
  rcases hcases with h | h | h | h | h | h | h | h <;> (rw [h]; decide)

@[step]
theorem rust_inv64_odd_spec (d : Std.U64) (hodd : d.val % 2 = 1) (hd_lt : d.val < 64) :
    coding.inv64_odd d ⦃ inv => (d.val * inv.val) % 2 ^ 64 = 1 ⦄ := by
  unfold coding.inv64_odd
  step as ⟨i, hi⟩; step as ⟨inv, _, hinv_bv⟩
  step as ⟨i1, hi1⟩; step as ⟨i2, hi2⟩; step as ⟨inv1, hinv1⟩
  step as ⟨i3, hi3⟩; step as ⟨i4, hi4⟩; step as ⟨inv2, hinv2⟩
  step as ⟨i5, hi5⟩; step as ⟨i6, hi6⟩; step as ⟨inv3, hinv3⟩
  step as ⟨i7, hi7⟩; step as ⟨i8, hi8⟩
  have hseed : (d.val * inv.val) % 2 ^ 4 = 1 := by
    have hiv : i.val = 3 * d.val := by
      rw [hi]; unfold core.num.U64.wrapping_mul
      change (3#64 * d.bv).toNat = _; rw [BitVec.toNat_mul, show (3#64).toNat = 3 by decide]
      change (3 * d.val) % 2 ^ 64 = 3 * d.val
      exact Nat.mod_eq_of_lt (by omega)
    have hinvv : inv.val = (3 * d.val) ^^^ 2 := by
      have h1 := congrArg BitVec.toNat hinv_bv
      rw [BitVec.toNat_xor] at h1
      change inv.val = i.val ^^^ 2 at h1
      rw [hiv] at h1; exact h1
    rw [hinvv]; exact odd_seed_mod16 d.val hodd
  have h8  : (d.val * inv1.val) % 2 ^ 8  = 1 := by rw [hinv1, hi2, hi1]; exact hensel_step_u64 d inv 4 (by decide) hseed
  have h16 : (d.val * inv2.val) % 2 ^ 16 = 1 := by rw [hinv2, hi4, hi3]; exact hensel_step_u64 d inv1 8 (by decide) h8
  have h32 : (d.val * inv3.val) % 2 ^ 32 = 1 := by rw [hinv3, hi6, hi5]; exact hensel_step_u64 d inv2 16 (by decide) h16
  rw [hi8, hi7]; exact hensel_step_u64 d inv3 32 (by decide) h32

@[step]
theorem rust_inv32_odd_spec (d : Std.U32) (hodd : d.val % 2 = 1) (hd_lt : d.val < 64) :
    coding.inv32_odd d ⦃ inv => (d.val * inv.val) % 2 ^ 32 = 1 ⦄ := by
  unfold coding.inv32_odd
  step as ⟨i, hi⟩; step as ⟨inv, _, hinv_bv⟩
  step as ⟨i1, hi1⟩; step as ⟨i2, hi2⟩; step as ⟨inv1, hinv1⟩
  step as ⟨i3, hi3⟩; step as ⟨i4, hi4⟩; step as ⟨inv2, hinv2⟩
  step as ⟨i5, hi5⟩; step as ⟨i6, hi6⟩
  have hseed : (d.val * inv.val) % 2 ^ 4 = 1 := by
    have hiv : i.val = 3 * d.val := by
      rw [hi]; unfold core.num.U32.wrapping_mul
      change (3#32 * d.bv).toNat = _; rw [BitVec.toNat_mul, show (3#32).toNat = 3 by decide]
      change (3 * d.val) % 2 ^ 32 = 3 * d.val
      exact Nat.mod_eq_of_lt (by omega)
    have hinvv : inv.val = (3 * d.val) ^^^ 2 := by
      have h1 := congrArg BitVec.toNat hinv_bv
      rw [BitVec.toNat_xor] at h1
      change inv.val = i.val ^^^ 2 at h1
      rw [hiv] at h1; exact h1
    rw [hinvv]; exact odd_seed_mod16 d.val hodd
  have h8  : (d.val * inv1.val) % 2 ^ 8  = 1 := by rw [hinv1, hi2, hi1]; exact hensel_step_u32 d inv 4 (by decide) hseed
  have h16 : (d.val * inv2.val) % 2 ^ 16 = 1 := by rw [hinv2, hi4, hi3]; exact hensel_step_u32 d inv1 8 (by decide) h8
  rw [hi6, hi5]; exact hensel_step_u32 d inv2 16 (by decide) h16

private theorem combNat_le_two_pow (n k : Nat) : BlincsSpec.combNat n k ≤ 2 ^ n := by
  induction n generalizing k with
  | zero => cases k with | zero => decide | succ _ => simp [BlincsSpec.combNat]
  | succ m ih =>
    cases k with
    | zero => exact Nat.one_le_two_pow
    | succ j =>
      unfold BlincsSpec.combNat
      have h1 := ih j
      have h2 := ih (j + 1)
      rw [Nat.pow_succ]; omega

private def combFastAux (n m : Nat) : Nat → Nat → Nat
  | 0, res => res
  | rem + 1, res =>
    let i := m - rem
    combFastAux n m rem (res * (n - m + i) / i)

private def combFast (n k : Nat) : Nat :=
  if k > n then 0
  else
    let m := if k > n - k then n - k else k
    combFastAux n m m 1

private theorem combNat_symm (n k : Nat) (hk : k ≤ n) :
    BlincsSpec.combNat n (n - k) = BlincsSpec.combNat n k := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    rw [hk0]
  | succ m ih =>
    by_cases hk0 : k = 0
    · subst hk0; simp [combNat_self, BlincsSpec.combNat]
    · by_cases hkeq : k = m + 1
      · subst hkeq; simp [combNat_self, combNat_gt m (m + 1) (by omega), BlincsSpec.combNat]
      · have hsub : m + 1 - k = (m - k) + 1 := by omega
        have hsub2 : m - (k - 1) = m - k + 1 := by omega
        rw [hsub]
        conv_lhs => unfold BlincsSpec.combNat
        have h1 := ih k (by omega)
        have h2 := ih (k - 1) (by omega)
        rw [hsub2] at h2
        rw [h1, h2]
        have hk_eq : k = (k - 1) + 1 := by omega
        have hkm : BlincsSpec.combNat m k = BlincsSpec.combNat m ((k - 1) + 1) := by rw [← hk_eq]
        conv_rhs => rw [hk_eq]; unfold BlincsSpec.combNat
        rw [hkm]; omega

private theorem combFastAux_eq (n m rem : Nat) (hmn : m ≤ n) (hrem : rem ≤ m) :
    combFastAux n m rem (BlincsSpec.combNat (n - rem) (m - rem)) = BlincsSpec.combNat n m := by
  induction rem with
  | zero => simp [combFastAux]
  | succ r ih =>
    unfold combFastAux
    dsimp only
    have hadd : n - m + (m - r) = n - r := by omega
    have habs := combNat_absorb_pick (n - r) (m - r) (by omega) (by omega)
    have hsub1 : n - r - 1 = n - (r + 1) := by omega
    have hsub2 : m - r - 1 = m - (r + 1) := by omega
    rw [hsub1, hsub2] at habs
    have hdiv : BlincsSpec.combNat (n - (r + 1)) (m - (r + 1)) * (n - r) / (m - r) =
        BlincsSpec.combNat (n - r) (m - r) := by
      rw [← habs, Nat.mul_div_cancel _ (by omega)]
    rw [hadd, hdiv]
    exact ih (by omega)

private theorem combFast_eq_combNat (n k : Nat) : combFast n k = BlincsSpec.combNat n k := by
  unfold combFast
  by_cases hgt : k > n
  · simp only [hgt, ↓reduceIte]; exact (combNat_gt n k (by omega)).symm
  · simp only [hgt, ↓reduceIte]
    by_cases hhalf : k > n - k
    · simp only [hhalf, ↓reduceIte]
      have h0 : BlincsSpec.combNat (n - (n - k)) ((n - k) - (n - k)) = 1 := by simp [BlincsSpec.combNat]
      rw [← h0, combFastAux_eq n (n - k) (n - k) (by omega) (Nat.le_refl _), combNat_symm n k (by omega)]
    · simp only [hhalf, ↓reduceIte]
      have h0 : BlincsSpec.combNat (n - k) (k - k) = 1 := by simp [BlincsSpec.combNat]
      rw [← h0, combFastAux_eq n k k (by omega) (Nat.le_refl _)]

private theorem combNat_mono_n (a b c : Nat) (hab : a ≤ b) :
    BlincsSpec.combNat a c ≤ BlincsSpec.combNat b c := by
  induction hab with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    rename_i m _
    cases c with
    | zero => simp [BlincsSpec.combNat]
    | succ j =>
      have hstep : BlincsSpec.combNat (m + 1) (j + 1) = BlincsSpec.combNat m j + BlincsSpec.combNat m (j + 1) := rfl
      rw [hstep]; omega

private theorem combNat_mono_k (a k1 k2 : Nat) (h12 : k1 ≤ k2) (hhalf : 2 * k2 ≤ a) :
    BlincsSpec.combNat a k1 ≤ BlincsSpec.combNat a k2 := by
  induction h12 with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    rename_i m _
    have h1 := ih (by omega)
    have hA := combNat_absorb_pick (a + 1) (m + 1) (by omega) (by omega)
    have hB := combNat_absorb_skip (a + 1) (m + 1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at hA hB
    have hmul : BlincsSpec.combNat a m * (a + 1) ≤ BlincsSpec.combNat a (m + 1) * (a + 1) := by
      rw [← hA, ← hB]; exact Nat.mul_le_mul_left _ (by omega)
    exact Nat.le_trans h1 (Nat.le_of_mul_le_mul_right hmul (by omega))

theorem combNat_62_23_eq : BlincsSpec.combNat 62 23 = 59678358445158600 := by
  rw [← combFast_eq_combNat]; decide

theorem combNat_63_23_eq : BlincsSpec.combNat 63 23 = 93993414551124795 := by
  rw [← combFast_eq_combNat]; decide

theorem combNat_mul_lt_u64 (x m fac m' : Nat) (_hx1 : 1 ≤ x) (hx63 : x ≤ 63) (_hm : m ≤ 23)
    (hprod : BlincsSpec.combNat x m * fac = BlincsSpec.combNat (x - 1) m' * x) (hm' : m' ≤ 23) :
    BlincsSpec.combNat x m * fac < 2 ^ 64 := by
  rw [hprod]
  have h1 : BlincsSpec.combNat (x - 1) m' ≤ BlincsSpec.combNat 62 23 :=
    Nat.le_trans (combNat_mono_n (x - 1) 62 m' (by omega)) (combNat_mono_k 62 m' 23 hm' (by decide))
  rw [combNat_62_23_eq] at h1
  have h2 : BlincsSpec.combNat (x - 1) m' * x ≤ 59678358445158600 * 63 :=
    Nat.mul_le_mul h1 hx63
  omega

theorem combNat_25_12_lt_u32 (x m fac m' : Nat) (_hx1 : 1 ≤ x) (hx26 : x ≤ 26)
    (hprod : BlincsSpec.combNat x m * fac = BlincsSpec.combNat (x - 1) m' * x) :
    BlincsSpec.combNat x m * fac < 2 ^ 32 := by
  rw [hprod]
  have h1 : BlincsSpec.combNat (x - 1) m' ≤ 2 ^ 25 :=
    Nat.le_trans (combNat_le_two_pow (x - 1) m') (Nat.pow_le_pow_right (by decide) (by omega))
  have h2 : BlincsSpec.combNat (x - 1) m' * x ≤ 2 ^ 25 * 26 := Nat.mul_le_mul h1 hx26
  omega

@[step]
theorem rust_comb_u64_spec (n k : Std.U32) (hn : n.val ≤ 63) (hk : k.val ≤ 23) :
    coding.comb_u64 n k ⦃ res => res.val = BlincsSpec.combNat n.val k.val ⦄ := by
  unfold coding.comb_u64
  by_cases hgt : k > n
  · simp only [hgt, ↓reduceIte]; apply wp_ok
    have : n.val < k.val := hgt
    exact (combNat_gt n.val k.val this).symm
  · simp only [hgt, ↓reduceIte]
    have hkn : k.val ≤ n.val := by have : ¬ (k.val > n.val) := hgt; omega
    step as ⟨i, hi⟩
    have hm_spec : (if k > i then ok i else ok k) ⦃ m => m.val ≤ n.val ∧ m.val ≤ 23 ∧ BlincsSpec.combNat n.val m.val = BlincsSpec.combNat n.val k.val ⦄ := by
      by_cases hki : k > i
      · rw [ite_eq_left_iff.mpr (fun h => absurd hki h)]; apply wp_ok
        have hgt_ki : i.val < k.val := hki
        refine ⟨by omega, by omega, ?_⟩
        rw [hi]; exact combNat_symm n.val k.val hkn
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hki)]; apply wp_ok
        exact ⟨hkn, hk, rfl⟩
    step with hm_spec as ⟨m, hm_le_n, hm23, hcm_eq⟩
    unfold coding.comb_u64_loop
    apply loop.spec_decr_nat
      (inv := fun p => ∃ (hi1 : 1 ≤ p.2.val) (hi2 : p.2.val ≤ m.val + 1),
        p.1.val = BlincsSpec.combNat (n.val - m.val + (p.2.val - 1)) (p.2.val - 1))
      (measure := fun p => m.val + 1 - p.2.val)
    · intro ⟨res, idx⟩ ⟨hi1, hi2, hres⟩
      dsimp only at hi1 hi2 hres
      unfold coding.comb_u64_loop.body
      by_cases hle : idx <= m
      · simp only [hle, ↓reduceIte]; have hlev : idx.val ≤ m.val := hle
        step as ⟨i1, hi1'⟩; step as ⟨i2, hi2'⟩; step as ⟨i3, hi3'⟩
        have hi3v : i3.val = n.val - m.val + idx.val := by
          have := hi3' ▸ cast_u64_val i2 (by omega); omega
        have habs := combNat_absorb_pick (n.val - m.val + idx.val) idx.val hi1 (by omega)
        have hsub1 : n.val - m.val + idx.val - 1 = n.val - m.val + (idx.val - 1) := by omega
        rw [hsub1] at habs
        have hprod_lt : res.val * i3.val < 2 ^ 64 := by
          rw [hres, hi3v]
          have h1 : BlincsSpec.combNat (n.val - m.val + (idx.val - 1)) (idx.val - 1) ≤ BlincsSpec.combNat 62 23 :=
            Nat.le_trans (combNat_mono_n _ 62 _ (by omega)) (combNat_mono_k 62 _ 23 (by omega) (by decide))
          rw [combNat_62_23_eq] at h1
          have h2 := Nat.mul_le_mul h1 (show n.val - m.val + idx.val ≤ 63 by omega)
          omega
        have hprod_le : res.val * i3.val ≤ U64.max := by rw [u64_max_eq]; omega
        step as ⟨i4, hi4'⟩; step as ⟨i5, hi5'⟩
        have hi5v : i5.val = idx.val := hi5' ▸ cast_u64_val idx (by omega)
        have hi5pos : i5.val ≠ 0 := by omega
        step as ⟨res1, hres1⟩; step as ⟨i6, hi6'⟩
        refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
        rw [hres1, hi4', hres, hi3v, hi5v, ← habs, Nat.mul_div_cancel _ hi1, hi6', Nat.add_sub_cancel]
      · simp only [hle, ↓reduceIte]; apply wp_ok; dsimp only
        have heq : idx.val = m.val + 1 := by have : ¬ (idx.val ≤ m.val) := hle; omega
        rw [hres, heq, Nat.add_sub_cancel, Nat.sub_add_cancel hm_le_n, hcm_eq]
    · exact ⟨by decide, by change 1 ≤ m.val + 1; omega, by simp [BlincsSpec.combNat]⟩

@[step]
theorem rust_init_c0_spec : coding.INIT_C0 ⦃ c => c.val = BlincsSpec.combNat 63 23 ⦄ := by
  unfold coding.INIT_C0
  step with rust_comb_u64_spec 63#u32 23#u32 (by decide) (by decide) as ⟨c, hc⟩
  exact hc

@[step]
theorem rust_init_c1_spec : coding.INIT_C1 ⦃ c => c.val = BlincsSpec.combNat 40 14 ⦄ := by
  unfold coding.INIT_C1; exact rust_comb_u64_spec 40#u32 14#u32 (by decide) (by decide)

@[step]
theorem rust_init_c2_spec : coding.INIT_C2 ⦃ c => c.val = BlincsSpec.combNat 26 12 ⦄ := by
  unfold coding.INIT_C2
  step with rust_comb_u64_spec 26#u32 12#u32 (by decide) (by decide) as ⟨i, hi⟩
  rw [UScalar.cast_val_eq, hi]; change BlincsSpec.combNat 26 12 % 2 ^ 32 = _
  have hlt : BlincsSpec.combNat 26 12 < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (combNat_le_two_pow 26 12) (Nat.pow_lt_pow_right (by decide) (by decide))
  exact Nat.mod_eq_of_lt hlt

@[step]
theorem rust_init_c3_spec : coding.INIT_C3 ⦃ c => c.val = BlincsSpec.combNat 14 9 ⦄ := by
  unfold coding.INIT_C3
  step with rust_comb_u64_spec 14#u32 9#u32 (by decide) (by decide) as ⟨i, hi⟩
  rw [UScalar.cast_val_eq, hi]; change BlincsSpec.combNat 14 9 % 2 ^ 32 = _
  have hlt : BlincsSpec.combNat 14 9 < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (combNat_le_two_pow 14 9) (Nat.pow_lt_pow_right (by decide) (by decide))
  exact Nat.mod_eq_of_lt hlt

-- ========================================================================== --
-- 5. `cns_step_u64`, `cns_step_u32`, `wots_mt_unrank_masks`                  --
-- ========================================================================== --

def maskPopcount (mask n : Nat) : Nat :=
  ((List.range n).filter (fun i => ((mask / 2 ^ i) % 2) == 1)).length

private theorem bit_or_pow2_eq (pm x j : Nat) (_hpm : pm < 2 ^ 64) (_hx : x < 64) :
    ((pm ||| 2 ^ x) / 2 ^ j) % 2 = if j = x then 1 else (pm / 2 ^ j) % 2 := by
  have h1 : (((pm ||| 2 ^ x) / 2 ^ j) % 2 == 1) = (pm ||| 2 ^ x).testBit j := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    have hc : ((pm ||| 2 ^ x) / 2 ^ j) % 2 = 0 ∨ ((pm ||| 2 ^ x) / 2 ^ j) % 2 = 1 := by omega
    rcases hc with h | h <;> simp [h]
  have h2 : ((pm / 2 ^ j) % 2 == 1) = pm.testBit j := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    have hc : (pm / 2 ^ j) % 2 = 0 ∨ (pm / 2 ^ j) % 2 = 1 := by omega
    rcases hc with h | h <;> simp [h]
  have htb : (pm ||| 2 ^ x).testBit j = (pm.testBit j || (2 ^ x).testBit j) := Nat.testBit_or pm (2 ^ x) j
  rw [Nat.testBit_two_pow] at htb
  by_cases hjx : j = x
  · subst hjx
    simp only [↓reduceIte, decide_true, Bool.or_true] at htb ⊢
    rw [htb] at h1
    exact beq_iff_eq.mp h1
  · have hne : decide (x = j) = false := decide_eq_false (Ne.symm hjx)
    simp only [hjx, ↓reduceIte, hne, Bool.or_false] at htb ⊢
    rw [htb] at h1
    have hlt1 : ((pm ||| 2 ^ x) / 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hlt2 : (pm / 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by decide)
    have heq : (((pm ||| 2 ^ x) / 2 ^ j) % 2 == 1) = ((pm / 2 ^ j) % 2 == 1) := h1.trans h2.symm
    cases hb : ((pm / 2 ^ j) % 2 == 1)
    · rw [hb] at heq
      have ha := beq_eq_false_iff_ne.mp heq
      have hb' := beq_eq_false_iff_ne.mp hb
      omega
    · rw [hb] at heq
      rw [beq_iff_eq.mp heq, beq_iff_eq.mp hb]

private theorem cnsMaskSpecAux_bits (x m r pm : Nat) (hx : x < 64) (hm : m ≤ x + 1)
    (hr : r < BlincsSpec.combNat (x + 1) m) (hpm : pm < 2 ^ 64)
    (hlow : ∀ j ≤ x, (pm / 2 ^ j) % 2 = 0) :
    BlincsSpec.cnsMaskSpecAux x m r pm < 2 ^ 64 ∧
    (∀ j, x < j → ((BlincsSpec.cnsMaskSpecAux x m r pm) / 2 ^ j) % 2 = (pm / 2 ^ j) % 2) ∧
    maskPopcount (BlincsSpec.cnsMaskSpecAux x m r pm) (x + 1) = m := by
  induction x generalizing m r pm with
  | zero =>
    unfold BlincsSpec.cnsMaskSpecAux maskPopcount
    have h1 : List.range 1 = [0] := rfl
    rw [h1]
    by_cases hm0 : m > 0
    · have hm1 : m = 1 := by omega
      simp only [hm0, ↓reduceIte]
      have hlt64 : pm ||| 1 < 2 ^ 64 := Nat.or_lt_two_pow hpm (by decide)
      refine ⟨hlt64, ?_, ?_⟩
      · intro j hj
        have := bit_or_pow2_eq pm 0 j hpm (by decide)
        simp only [show j ≠ 0 by omega, ↓reduceIte] at this; exact this
      · have h0 := bit_or_pow2_eq pm 0 0 hpm (by decide)
        simp only [↓reduceIte, Nat.pow_zero, Nat.div_one] at h0
        simp [hm1, h0]
    · have hm0' : m = 0 := by omega
      simp only [hm0, ↓reduceIte]
      refine ⟨hpm, fun _ _ => trivial, ?_⟩
      have h0 : pm % 2 = 0 := by simpa using hlow 0 (Nat.le_refl 0)
      simp [hm0', h0]
  | succ x' ih =>
    unfold BlincsSpec.cnsMaskSpecAux
    dsimp only
    by_cases hpick : m > 0 ∧ r ≥ BlincsSpec.combNat (x' + 1) m
    · have hcond : (decide (m > 0) && decide (r ≥ BlincsSpec.combNat (x' + 1) m)) = true := by
        simp [hpick.1, hpick.2]
      rw [hcond]; simp only [↓reduceIte]
      have hpas : BlincsSpec.combNat (x' + 1 + 1) m =
          BlincsSpec.combNat (x' + 1) (m - 1) + BlincsSpec.combNat (x' + 1) m := by
        have hm_eq : m = (m - 1) + 1 := by omega
        conv_lhs => rw [hm_eq]; unfold BlincsSpec.combNat
        rw [← hm_eq]
      have hr' : r - BlincsSpec.combNat (x' + 1) m < BlincsSpec.combNat (x' + 1) (m - 1) := by omega
      have hpm' : pm ||| 2 ^ (x' + 1) < 2 ^ 64 :=
        Nat.or_lt_two_pow hpm (Nat.pow_lt_pow_right (by decide) hx)
      have hlow' : ∀ j ≤ x', ((pm ||| 2 ^ (x' + 1)) / 2 ^ j) % 2 = 0 := by
        intro j hj
        rw [bit_or_pow2_eq pm (x' + 1) j hpm hx, ite_eq_right_iff.mpr (fun h => by omega)]
        exact hlow j (by omega)
      have ⟨h1, h2, h3⟩ := ih (m - 1) (r - BlincsSpec.combNat (x' + 1) m) (pm ||| 2 ^ (x' + 1))
        (by omega) (by omega) hr' hpm' hlow'
      refine ⟨h1, ?_, ?_⟩
      · intro j hj
        rw [h2 j (by omega), bit_or_pow2_eq pm (x' + 1) j hpm hx, ite_eq_right_iff.mpr (fun h => by omega)]
      · unfold maskPopcount at h3 ⊢
        rw [List.range_succ, List.filter_append, List.length_append, h3]
        have htop : (BlincsSpec.cnsMaskSpecAux x' (m - 1) (r - BlincsSpec.combNat (x' + 1) m) (pm ||| 2 ^ (x' + 1)) / 2 ^ (x' + 1)) % 2 = 1 := by
          rw [h2 (x' + 1) (by omega), bit_or_pow2_eq pm (x' + 1) (x' + 1) hpm hx, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
        simp [htop]; omega
    · have hcond : (decide (m > 0) && decide (r ≥ BlincsSpec.combNat (x' + 1) m)) = false := by
        by_cases h1 : m > 0
        · have h2 : ¬ (r ≥ BlincsSpec.combNat (x' + 1) m) := fun hc => hpick ⟨h1, hc⟩
          simp [h1, h2]
        · simp [h1]
      rw [hcond]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hr' : r < BlincsSpec.combNat (x' + 1) m := by
        by_cases h1 : m > 0
        · have : ¬ (r ≥ BlincsSpec.combNat (x' + 1) m) := fun hc => hpick ⟨h1, hc⟩
          omega
        · have hm0 : m = 0 := by omega
          subst hm0; simp [BlincsSpec.combNat] at hr ⊢; exact hr
      have hm' : m ≤ x' + 1 := by
        by_contra hgt
        have h0 := combNat_gt (x' + 1) m (by omega)
        omega
      have ⟨h1, h2, h3⟩ := ih m r pm (by omega) hm' hr' hpm (fun j hj => hlow j (by omega))
      refine ⟨h1, fun j hj => h2 j (by omega), ?_⟩
      unfold maskPopcount at h3 ⊢
      rw [List.range_succ, List.filter_append, List.length_append, h3]
      have htop : (BlincsSpec.cnsMaskSpecAux x' m r pm / 2 ^ (x' + 1)) % 2 = 0 := by
        rw [h2 (x' + 1) (by omega)]; exact hlow (x' + 1) (Nat.le_refl _)
      simp [htop]

theorem rust_cns_step_u64_spec (x tz : Std.U32) (inv c : Std.U64) (m : Std.U32) (r pm : Std.U64)
    (hx1 : 1 ≤ x.val) (hx63 : x.val ≤ 63) (hm : m.val ≤ x.val + 1) (hm23 : m.val ≤ 23)
    (hr : r.val < BlincsSpec.combNat (x.val + 1) m.val)
    (hc : m.val > 0 → c.val = BlincsSpec.combNat x.val m.val)
    (htz6 : tz.val < 6) (htz_mul : x.val = (x.val / 2 ^ tz.val) * 2 ^ tz.val)
    (hinv : ((x.val / 2 ^ tz.val) * inv.val) % 2 ^ 64 = 1) :
    coding.cns_step_u64 x tz inv c m r pm ⦃ res =>
      res.2.1.val ≤ x.val ∧ res.2.1.val ≤ 23 ∧
      res.2.2.1.val < BlincsSpec.combNat x.val res.2.1.val ∧
      (res.2.1.val > 0 → res.1.val = BlincsSpec.combNat (x.val - 1) res.2.1.val) ∧
      BlincsSpec.cnsMaskSpecAux x.val m.val r.val pm.val =
        BlincsSpec.cnsMaskSpecAux (x.val - 1) res.2.1.val res.2.2.1.val res.2.2.2.val ⦄ := by
  unfold coding.cns_step_u64
  have hx64 : x.val < 64 := by omega
  have hpick_wp :
      (if m > 0#u32 then ok (decide (r >= c)) else ok false) ⦃ pick =>
        pick = (decide (m.val > 0) && decide (r.val ≥ BlincsSpec.combNat x.val m.val)) ∧
        (pick = true → m.val > 0 ∧ r.val ≥ c.val) ⦄ := by
    by_cases hm0 : m > 0#u32
    · rw [ite_eq_left_iff.mpr (fun h => absurd hm0 h)]; apply wp_ok
      have hmv : m.val > 0 := hm0
      have hceq := hc hmv
      refine ⟨?_, fun h => ⟨hmv, of_decide_eq_true h⟩⟩
      simp only [hmv, decide_true, Bool.true_and]
      by_cases hrc : r.val ≥ c.val
      · have h1 : r ≥ c := hrc
        rw [decide_eq_true h1, decide_eq_true (by rw [← hceq]; exact hrc)]
      · have h1 : ¬ (r ≥ c) := hrc
        rw [decide_eq_false h1, decide_eq_false (by rw [← hceq]; exact hrc)]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hm0)]; apply wp_ok
      have hmv : ¬ (m.val > 0) := hm0
      simp [hmv]
  step with hpick_wp as ⟨pick, hpick_eq, hpick_imp⟩
  have hfac_wp :
      (if pick then ok m else ok (core.num.U32.wrapping_sub x m)) ⦃ fac =>
        (pick = true → fac.val = m.val) ∧
        (pick = false → m.val > 0 → m.val ≤ x.val ∧ fac.val = x.val - m.val) ⦄ := by
    by_cases hp : pick = true
    · subst hp; rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]; apply wp_ok; exact ⟨fun _ => rfl, fun h => absurd h (by decide)⟩
    · have hpf : pick = false := Bool.eq_false_iff.mpr hp
      subst hpf; rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))]; apply wp_ok
      refine ⟨fun h => absurd h (by decide), ?_⟩
      intro _ hmpos
      have hrlt : r.val < BlincsSpec.combNat x.val m.val := by
        simp [hmpos] at hpick_eq; omega
      have hmle : m.val ≤ x.val := by
        by_contra hgt; have := combNat_gt x.val m.val (by omega); omega
      refine ⟨hmle, ?_⟩
      unfold core.num.U32.wrapping_sub
      change (x.bv - m.bv).toNat = x.val - m.val
      rw [BitVec.toNat_sub]
      have hlt_x : x.val < 2 ^ 32 := x.hBounds
      have hxbv : x.bv.toNat = x.val := rfl
      have hmbv : m.bv.toNat = m.val := rfl
      rw [hxbv, hmbv]
      have hrew : 2 ^ 32 - m.val + x.val = 2 ^ 32 + (x.val - m.val) := by omega
      rw [hrew, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  step with hfac_wp as ⟨fac, hfac_t, hfac_f⟩
  have hi_wp : (if pick then ok 1#u64 else ok 0#u64) ⦃ i => i.val = if pick then 1 else 0 ⦄ := by
    cases pick
    · rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))]; apply wp_ok; rfl
    · rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]; apply wp_ok; rfl
  step with hi_wp as ⟨i, hi_val⟩
  step as ⟨i1, _, hi1_bv⟩
  have hi1_val : i1.val = if pick then 2 ^ x.val else 0 := by
    have h1 := congrArg BitVec.toNat hi1_bv
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq] at h1
    change i1.val = i.val * 2 ^ x.val % 2 ^ 64 at h1
    rw [hi_val] at h1
    cases pick
    · simpa using h1
    · simp only [↓reduceIte, Nat.one_mul] at h1 ⊢
      exact h1.trans (Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hx64))
  step as ⟨next_pm, _, hnpm_bv⟩
  have hnpm_val : next_pm.val = if pick then pm.val ||| 2 ^ x.val else pm.val := by
    have h1 := congrArg BitVec.toNat hnpm_bv
    rw [BitVec.toNat_or] at h1
    change next_pm.val = pm.val ||| i1.val at h1
    rw [hi1_val] at h1
    cases pick <;> simpa using h1
  have hnr_wp : (if pick then r - c else ok r) ⦃ nr => nr.val = if pick then r.val - c.val else r.val ⦄ := by
    cases pick
    · rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))]; apply wp_ok; rfl
    · rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      have hrc : c.val ≤ r.val := (hpick_imp rfl).2
      step as ⟨nr, hnr⟩; exact hnr
  step with hnr_wp as ⟨next_r, hnr_val⟩
  have hnm_wp : (if pick then m - 1#u32 else ok m) ⦃ nm => nm.val = if pick then m.val - 1 else m.val ⦄ := by
    cases pick
    · rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))]; apply wp_ok; rfl
    · rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      have hm1 : (1#u32).val ≤ m.val := (hpick_imp rfl).1
      step as ⟨nm, hnm⟩; exact hnm
  step with hnm_wp as ⟨next_m, hnm_val⟩
  have hspec_eq : BlincsSpec.cnsMaskSpecAux x.val m.val r.val pm.val =
      BlincsSpec.cnsMaskSpecAux (x.val - 1) next_m.val next_r.val next_pm.val := by
    have hx_eq : x.val = (x.val - 1) + 1 := by omega
    conv_lhs => rw [hx_eq]; unfold BlincsSpec.cnsMaskSpecAux
    dsimp only
    rw [← hx_eq, ← hpick_eq]
    cases hp : pick
    · rw [hp] at hnm_val hnr_val hnpm_val
      simp only [Bool.false_eq_true, ↓reduceIte] at hnm_val hnr_val hnpm_val ⊢
      rw [hnm_val, hnr_val, hnpm_val]
    · have hmpos := (hpick_imp hp).1
      have hceq := hc hmpos
      rw [hp] at hnm_val hnr_val hnpm_val
      simp only [↓reduceIte] at hnm_val hnr_val hnpm_val ⊢
      rw [hnm_val, hnr_val, hnpm_val, hceq]
  have hnm_bounds : next_m.val ≤ x.val ∧ next_m.val ≤ 23 ∧ next_r.val < BlincsSpec.combNat x.val next_m.val := by
    cases hp : pick
    · rw [hp] at hnm_val hnr_val hpick_eq
      simp only [Bool.false_eq_true, ↓reduceIte] at hnm_val hnr_val
      rw [hnm_val, hnr_val]
      by_cases hm0 : m.val > 0
      · have hrlt : r.val < BlincsSpec.combNat x.val m.val := by simp [hm0] at hpick_eq; omega
        have hmle : m.val ≤ x.val := by by_contra hgt; have := combNat_gt x.val m.val (by omega); omega
        exact ⟨hmle, hm23, hrlt⟩
      · have hm0' : m.val = 0 := by omega
        rw [hm0'] at hr ⊢
        have h1 : BlincsSpec.combNat x.val 0 = 1 := by simp [BlincsSpec.combNat]
        have h2 : BlincsSpec.combNat (x.val + 1) 0 = 1 := by simp [BlincsSpec.combNat]
        rw [h1]; rw [h2] at hr; exact ⟨by omega, by omega, hr⟩
    · have hmpos := (hpick_imp hp).1
      have hrc := (hpick_imp hp).2
      have hceq := hc hmpos
      rw [hp] at hnm_val hnr_val
      simp only [↓reduceIte] at hnm_val hnr_val
      rw [hnm_val, hnr_val, hceq]
      have hpas : BlincsSpec.combNat (x.val + 1) m.val =
          BlincsSpec.combNat x.val (m.val - 1) + BlincsSpec.combNat x.val m.val := by
        have hme : m.val = (m.val - 1) + 1 := by omega
        conv_lhs => rw [hme]; unfold BlincsSpec.combNat
        rw [← hme]
      exact ⟨by omega, by omega, by omega⟩
  by_cases hnm0 : next_m > 0#u32
  · simp only [hnm0, ↓reduceIte]
    have hnm_pos : next_m.val > 0 := hnm0
    have hm_pos : m.val > 0 := by cases pick <;> (simp only [↓reduceIte, Bool.false_eq_true] at hnm_val; omega)
    have hceq := hc hm_pos
    have htz64 : tz.val < 64 := by omega
    step as ⟨i2, hi2⟩
    have hi2_val : i2.val = fac.val := hi2 ▸ cast_u64_val fac (Nat.lt_trans fac.hBounds (Nat.pow_lt_pow_right (by omega) (by decide)))
    step as ⟨i3, hi3⟩
    step as ⟨i4, _, hi4_bv⟩
    step as ⟨next_c, hnc⟩
    have habs : BlincsSpec.combNat x.val m.val * fac.val = BlincsSpec.combNat (x.val - 1) next_m.val * x.val := by
      cases hp : pick
      · rw [hp] at hnm_val; simp only [Bool.false_eq_true, ↓reduceIte] at hnm_val
        have ⟨hmle, hfv⟩ := hfac_f hp hm_pos
        rw [hfv, hnm_val]; exact combNat_absorb_skip x.val m.val hmle hx1
      · rw [hp] at hnm_val; simp only [↓reduceIte] at hnm_val
        rw [hfac_t hp, hnm_val]; exact combNat_absorb_pick x.val m.val hm_pos hx1
    have hprod_lt : BlincsSpec.combNat x.val m.val * fac.val < 2 ^ 64 :=
      combNat_mul_lt_u64 x.val m.val fac.val next_m.val hx1 hx63 hm23 habs hnm_bounds.2.1
    have hi3_val : i3.val = BlincsSpec.combNat (x.val - 1) next_m.val * x.val := by
      rw [hi3]; unfold core.num.U64.wrapping_mul
      change (c.bv * i2.bv).toNat = _
      rw [BitVec.toNat_mul]
      change (c.val * i2.val) % 2 ^ 64 = _
      rw [hceq, hi2_val, Nat.mod_eq_of_lt hprod_lt, habs]
    have hi4_val : i4.val = i3.val / 2 ^ tz.val := by
      have h1 := congrArg BitVec.toNat hi4_bv
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h1; exact h1
    have hq_lt : BlincsSpec.combNat (x.val - 1) next_m.val < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (combNat_le_two_pow _ _) (Nat.pow_lt_pow_right (by decide) (by omega))
    have hnc_val : next_c.val = BlincsSpec.combNat (x.val - 1) next_m.val := by
      rw [hnc]; unfold core.num.U64.wrapping_mul
      change (i4.bv * inv.bv).toNat = _
      rw [BitVec.toNat_mul]
      change (i4.val * inv.val) % 2 ^ 64 = _
      rw [hi4_val]
      exact exact_div_by_mul_inv i3.val (BlincsSpec.combNat (x.val - 1) next_m.val) x.val tz.val inv.val (2 ^ 64)
        hi3_val hq_lt htz_mul hinv
    exact ⟨hnm_bounds.1, hnm_bounds.2.1, hnm_bounds.2.2, fun _ => hnc_val, hspec_eq⟩
  · simp only [hnm0, ↓reduceIte]; apply wp_ok
    have hnm_z : ¬ (next_m.val > 0) := hnm0
    exact ⟨hnm_bounds.1, hnm_bounds.2.1, hnm_bounds.2.2, fun h => absurd h hnm_z, hspec_eq⟩

theorem rust_cns_step_u32_spec (x tz inv c m r : Std.U32) (pm : Std.U64)
    (hx1 : 1 ≤ x.val) (hx26 : x.val ≤ 26) (hm : m.val ≤ x.val + 1) (hm23 : m.val ≤ 23)
    (hr : r.val < BlincsSpec.combNat (x.val + 1) m.val)
    (hc : m.val > 0 → c.val = BlincsSpec.combNat x.val m.val)
    (htz6 : tz.val < 6) (htz_mul : x.val = (x.val / 2 ^ tz.val) * 2 ^ tz.val)
    (hinv : ((x.val / 2 ^ tz.val) * inv.val) % 2 ^ 32 = 1) :
    coding.cns_step_u32 x tz inv c m r pm ⦃ res =>
      res.2.1.val ≤ x.val ∧ res.2.1.val ≤ 23 ∧
      res.2.2.1.val < BlincsSpec.combNat x.val res.2.1.val ∧
      (res.2.1.val > 0 → res.1.val = BlincsSpec.combNat (x.val - 1) res.2.1.val) ∧
      BlincsSpec.cnsMaskSpecAux x.val m.val r.val pm.val =
        BlincsSpec.cnsMaskSpecAux (x.val - 1) res.2.1.val res.2.2.1.val res.2.2.2.val ⦄ := by
  unfold coding.cns_step_u32
  have hx64 : x.val < 64 := by omega
  have hpick_wp :
      (if m > 0#u32 then ok (decide (r >= c)) else ok false) ⦃ pick =>
        pick = (decide (m.val > 0) && decide (r.val ≥ BlincsSpec.combNat x.val m.val)) ∧
        (pick = true → m.val > 0 ∧ r.val ≥ c.val) ⦄ := by
    by_cases hm0 : m > 0#u32
    · rw [ite_eq_left_iff.mpr (fun h => absurd hm0 h)]; apply wp_ok
      have hmv : m.val > 0 := hm0
      have hceq := hc hmv
      refine ⟨?_, fun h => ⟨hmv, of_decide_eq_true h⟩⟩
      simp only [hmv, decide_true, Bool.true_and]
      by_cases hrc : r.val ≥ c.val
      · have h1 : r ≥ c := hrc
        rw [decide_eq_true h1, decide_eq_true (by rw [← hceq]; exact hrc)]
      · have h1 : ¬ (r ≥ c) := hrc
        rw [decide_eq_false h1, decide_eq_false (by rw [← hceq]; exact hrc)]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hm0)]; apply wp_ok
      have hmv : ¬ (m.val > 0) := hm0
      simp [hmv]
  step with hpick_wp as ⟨pick, hpick_eq, hpick_imp⟩
  have hfac_wp :
      (if pick then ok m else ok (core.num.U32.wrapping_sub x m)) ⦃ fac =>
        (pick = true → fac.val = m.val) ∧
        (pick = false → m.val > 0 → m.val ≤ x.val ∧ fac.val = x.val - m.val) ⦄ := by
    by_cases hp : pick = true
    · subst hp; rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]; apply wp_ok; exact ⟨fun _ => rfl, fun h => absurd h (by decide)⟩
    · have hpf : pick = false := Bool.eq_false_iff.mpr hp
      subst hpf; rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))]; apply wp_ok
      refine ⟨fun h => absurd h (by decide), ?_⟩
      intro _ hmpos
      have hrlt : r.val < BlincsSpec.combNat x.val m.val := by
        simp [hmpos] at hpick_eq; omega
      have hmle : m.val ≤ x.val := by
        by_contra hgt; have := combNat_gt x.val m.val (by omega); omega
      refine ⟨hmle, ?_⟩
      unfold core.num.U32.wrapping_sub
      change (x.bv - m.bv).toNat = x.val - m.val
      rw [BitVec.toNat_sub]
      have hxbv : x.bv.toNat = x.val := rfl
      have hmbv : m.bv.toNat = m.val := rfl
      rw [hxbv, hmbv]
      have hrew : 2 ^ 32 - m.val + x.val = 2 ^ 32 + (x.val - m.val) := by omega
      rw [hrew, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  step with hfac_wp as ⟨fac, hfac_t, hfac_f⟩
  have hi_wp : (if pick then ok 1#u64 else ok 0#u64) ⦃ i => i.val = if pick then 1 else 0 ⦄ := by
    cases pick
    · rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))]; apply wp_ok; rfl
    · rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]; apply wp_ok; rfl
  step with hi_wp as ⟨i, hi_val⟩
  step as ⟨i1, _, hi1_bv⟩
  have hi1_val : i1.val = if pick then 2 ^ x.val else 0 := by
    have h1 := congrArg BitVec.toNat hi1_bv
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq] at h1
    change i1.val = i.val * 2 ^ x.val % 2 ^ 64 at h1
    rw [hi_val] at h1
    cases pick
    · simpa using h1
    · simp only [↓reduceIte, Nat.one_mul] at h1 ⊢
      exact h1.trans (Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hx64))
  step as ⟨next_pm, _, hnpm_bv⟩
  have hnpm_val : next_pm.val = if pick then pm.val ||| 2 ^ x.val else pm.val := by
    have h1 := congrArg BitVec.toNat hnpm_bv
    rw [BitVec.toNat_or] at h1
    change next_pm.val = pm.val ||| i1.val at h1
    rw [hi1_val] at h1
    cases pick <;> simpa using h1
  have hnr_wp : (if pick then r - c else ok r) ⦃ nr => nr.val = if pick then r.val - c.val else r.val ⦄ := by
    cases pick
    · rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))]; apply wp_ok; rfl
    · rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      have hrc : c.val ≤ r.val := (hpick_imp rfl).2
      step as ⟨nr, hnr⟩; exact hnr
  step with hnr_wp as ⟨next_r, hnr_val⟩
  have hnm_wp : (if pick then m - 1#u32 else ok m) ⦃ nm => nm.val = if pick then m.val - 1 else m.val ⦄ := by
    cases pick
    · rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))]; apply wp_ok; rfl
    · rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      have hm1 : (1#u32).val ≤ m.val := (hpick_imp rfl).1
      step as ⟨nm, hnm⟩; exact hnm
  step with hnm_wp as ⟨next_m, hnm_val⟩
  have hspec_eq : BlincsSpec.cnsMaskSpecAux x.val m.val r.val pm.val =
      BlincsSpec.cnsMaskSpecAux (x.val - 1) next_m.val next_r.val next_pm.val := by
    have hx_eq : x.val = (x.val - 1) + 1 := by omega
    conv_lhs => rw [hx_eq]; unfold BlincsSpec.cnsMaskSpecAux
    dsimp only
    rw [← hx_eq, ← hpick_eq]
    cases hp : pick
    · rw [hp] at hnm_val hnr_val hnpm_val
      simp only [Bool.false_eq_true, ↓reduceIte] at hnm_val hnr_val hnpm_val ⊢
      rw [hnm_val, hnr_val, hnpm_val]
    · have hmpos := (hpick_imp hp).1
      have hceq := hc hmpos
      rw [hp] at hnm_val hnr_val hnpm_val
      simp only [↓reduceIte] at hnm_val hnr_val hnpm_val ⊢
      rw [hnm_val, hnr_val, hnpm_val, hceq]
  have hnm_bounds : next_m.val ≤ x.val ∧ next_m.val ≤ 23 ∧ next_r.val < BlincsSpec.combNat x.val next_m.val := by
    cases hp : pick
    · rw [hp] at hnm_val hnr_val hpick_eq
      simp only [Bool.false_eq_true, ↓reduceIte] at hnm_val hnr_val
      rw [hnm_val, hnr_val]
      by_cases hm0 : m.val > 0
      · have hrlt : r.val < BlincsSpec.combNat x.val m.val := by simp [hm0] at hpick_eq; omega
        have hmle : m.val ≤ x.val := by by_contra hgt; have := combNat_gt x.val m.val (by omega); omega
        exact ⟨hmle, hm23, hrlt⟩
      · have hm0' : m.val = 0 := by omega
        rw [hm0'] at hr ⊢
        have h1 : BlincsSpec.combNat x.val 0 = 1 := by simp [BlincsSpec.combNat]
        have h2 : BlincsSpec.combNat (x.val + 1) 0 = 1 := by simp [BlincsSpec.combNat]
        rw [h1]; rw [h2] at hr; exact ⟨by omega, by omega, hr⟩
    · have hmpos := (hpick_imp hp).1
      have hrc := (hpick_imp hp).2
      have hceq := hc hmpos
      rw [hp] at hnm_val hnr_val
      simp only [↓reduceIte] at hnm_val hnr_val
      rw [hnm_val, hnr_val, hceq]
      have hpas : BlincsSpec.combNat (x.val + 1) m.val =
          BlincsSpec.combNat x.val (m.val - 1) + BlincsSpec.combNat x.val m.val := by
        have hme : m.val = (m.val - 1) + 1 := by omega
        conv_lhs => rw [hme]; unfold BlincsSpec.combNat
        rw [← hme]
      exact ⟨by omega, by omega, by omega⟩
  by_cases hnm0 : next_m > 0#u32
  · simp only [hnm0, ↓reduceIte]
    have hnm_pos : next_m.val > 0 := hnm0
    have hm_pos : m.val > 0 := by cases pick <;> (simp only [↓reduceIte, Bool.false_eq_true] at hnm_val; omega)
    have hceq := hc hm_pos
    have htz32 : tz.val < 32 := by omega
    step as ⟨i2, hi2⟩
    step as ⟨i3, _, hi3_bv⟩
    step as ⟨next_c, hnc⟩
    have habs : BlincsSpec.combNat x.val m.val * fac.val = BlincsSpec.combNat (x.val - 1) next_m.val * x.val := by
      cases hp : pick
      · rw [hp] at hnm_val; simp only [Bool.false_eq_true, ↓reduceIte] at hnm_val
        have ⟨hmle, hfv⟩ := hfac_f hp hm_pos
        rw [hfv, hnm_val]; exact combNat_absorb_skip x.val m.val hmle hx1
      · rw [hp] at hnm_val; simp only [↓reduceIte] at hnm_val
        rw [hfac_t hp, hnm_val]; exact combNat_absorb_pick x.val m.val hm_pos hx1
    have hprod_lt : BlincsSpec.combNat x.val m.val * fac.val < 2 ^ 32 :=
      combNat_25_12_lt_u32 x.val m.val fac.val next_m.val hx1 hx26 habs
    have hi2_val : i2.val = BlincsSpec.combNat (x.val - 1) next_m.val * x.val := by
      rw [hi2]; unfold core.num.U32.wrapping_mul
      change (c.bv * fac.bv).toNat = _
      rw [BitVec.toNat_mul]
      change (c.val * fac.val) % 2 ^ 32 = _
      rw [hceq, Nat.mod_eq_of_lt hprod_lt, habs]
    have hi3_val : i3.val = i2.val / 2 ^ tz.val := by
      have h1 := congrArg BitVec.toNat hi3_bv
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h1; exact h1
    have hq_lt : BlincsSpec.combNat (x.val - 1) next_m.val < 2 ^ 32 :=
      Nat.lt_of_le_of_lt (combNat_le_two_pow _ _) (Nat.pow_lt_pow_right (by decide) (by omega))
    have hnc_val : next_c.val = BlincsSpec.combNat (x.val - 1) next_m.val := by
      rw [hnc]; unfold core.num.U32.wrapping_mul
      change (i3.bv * inv.bv).toNat = _
      rw [BitVec.toNat_mul]
      change (i3.val * inv.val) % 2 ^ 32 = _
      rw [hi3_val]
      exact exact_div_by_mul_inv i2.val (BlincsSpec.combNat (x.val - 1) next_m.val) x.val tz.val inv.val (2 ^ 32)
        hi2_val hq_lt htz_mul hinv
    exact ⟨hnm_bounds.1, hnm_bounds.2.1, hnm_bounds.2.2, fun _ => hnc_val, hspec_eq⟩
  · simp only [hnm0, ↓reduceIte]; apply wp_ok
    have hnm_z : ¬ (next_m.val > 0) := hnm0
    exact ⟨hnm_bounds.1, hnm_bounds.2.1, hnm_bounds.2.2, fun h => absurd h hnm_z, hspec_eq⟩

private theorem combNat_64_23_gt : 2 ^ 57 < BlincsSpec.combNat 64 23 := by
  have h : BlincsSpec.combNat 64 23 = 146721427591999680 := by rw [← combFast_eq_combNat]; decide
  rw [h]; omega

private theorem combNat_41_14_gt : 2 ^ 35 < BlincsSpec.combNat 41 14 := by
  have h : BlincsSpec.combNat 41 14 = 35240152720 := by rw [← combFast_eq_combNat]; decide
  rw [h]; omega

private theorem combNat_27_12_gt : 2 ^ 24 < BlincsSpec.combNat 27 12 := by
  have h : BlincsSpec.combNat 27 12 = 17383860 := by rw [← combFast_eq_combNat]; decide
  rw [h]; omega

private theorem combNat_15_9_gt : 2 ^ 12 < BlincsSpec.combNat 15 9 := by
  have h : BlincsSpec.combNat 15 9 = 5005 := by rw [← combFast_eq_combNat]; decide
  rw [h]; omega

private theorem u64_load_slice16 (digest : Array Std.U8 16#usize) (off : Nat) (hoff : off + 8 ≤ 16)
    (b0 b1 b2 b3 b4 b5 b6 b7 : Std.U8) (r : Std.U64)
    (h0 : b0 = digest.val[off]'(by have h : digest.val.length = 16 := digest.property; omega))
    (h1 : b1 = digest.val[off + 1]'(by have h : digest.val.length = 16 := digest.property; omega))
    (h2 : b2 = digest.val[off + 2]'(by have h : digest.val.length = 16 := digest.property; omega))
    (h3 : b3 = digest.val[off + 3]'(by have h : digest.val.length = 16 := digest.property; omega))
    (h4 : b4 = digest.val[off + 4]'(by have h : digest.val.length = 16 := digest.property; omega))
    (h5 : b5 = digest.val[off + 5]'(by have h : digest.val.length = 16 := digest.property; omega))
    (h6 : b6 = digest.val[off + 6]'(by have h : digest.val.length = 16 := digest.property; omega))
    (h7 : b7 = digest.val[off + 7]'(by have h : digest.val.length = 16 := digest.property; omega))
    (hr : r.bv = BitVec.cast (show 8 * (List.map UScalar.bv (Array.make 8#usize [b0, b1, b2, b3, b4, b5, b6, b7]).val).length = UScalarTy.U64.numBits by simp [Array.make])
          (BitVec.fromLEBytes (List.map UScalar.bv (Array.make 8#usize [b0, b1, b2, b3, b4, b5, b6, b7]).val))) :
    r.val = BlincsSpec.loadLE64 (bytesToList digest) off := by
  rw [u64_from_le_bytes_val r [b0, b1, b2, b3, b4, b5, b6, b7] rfl hr]
  unfold BlincsSpec.loadLE64
  have hlen16 : digest.val.length = 16 := digest.property
  have hlist : ∀ k < 8, (([b0, b1, b2, b3, b4, b5, b6, b7]).getD k 0#u8).val = ((bytesToList digest).getD (off + k) 0).toNat := by
    intro k hk
    conv_rhs => rw [List.getD_eq_getElem _ _ (by rw [bytesToList_len16]; omega)]
    have hm : (bytesToList digest)[off + k]'(by rw [bytesToList_len16]; omega) = u8ToUInt8 (digest.val[off + k]'(by omega)) := by
      unfold bytesToList; exact List.getElem_map _
    rw [hm]
    have hget : (([b0, b1, b2, b3, b4, b5, b6, b7]).getD k 0#u8) = digest.val[off + k]'(by omega) := by
      match k, hk with
      | 0, _ => exact h0
      | 1, _ => exact h1
      | 2, _ => exact h2
      | 3, _ => exact h3
      | 4, _ => exact h4
      | 5, _ => exact h5
      | 6, _ => exact h6
      | 7, _ => exact h7
    rw [hget]; rfl
  have hfold_congr : ∀ (l : List Nat) (init : Nat) (f g : Nat → Nat → Nat),
      (∀ i ∈ l, ∀ acc, f acc i = g acc i) → l.foldl f init = l.foldl g init := by
    intro l; induction l with
    | nil => intro _ _ _ _; rfl
    | cons hd tl ih =>
      intro init f g hfg
      simp only [List.foldl_cons]
      rw [hfg hd (List.mem_cons_self ..) init]
      exact ih _ f g (fun i hi acc => hfg i (List.mem_cons_of_mem _ hi) acc)
  apply hfold_congr; intro i hi acc; rw [hlist i (List.mem_range.mp hi)]

private def CnsLane (target x m r c pm : Nat) : Prop :=
  m ≤ x + 1 ∧ m ≤ 23 ∧ r < BlincsSpec.combNat (x + 1) m ∧
  (m > 0 → c = BlincsSpec.combNat x m) ∧
  target = BlincsSpec.cnsMaskSpecAux x m r pm

private theorem cns_step_u64_lane (target : Nat) (x tz : Std.U32) (inv c : Std.U64) (m : Std.U32) (r pm : Std.U64)
    (hx1 : 1 ≤ x.val) (hx63 : x.val ≤ 63) (hlane : CnsLane target x.val m.val r.val c.val pm.val)
    (htz6 : tz.val < 6) (htz_mul : x.val = (x.val / 2 ^ tz.val) * 2 ^ tz.val)
    (hinv : ((x.val / 2 ^ tz.val) * inv.val) % 2 ^ 64 = 1) :
    coding.cns_step_u64 x tz inv c m r pm ⦃ res =>
      CnsLane target (x.val - 1) res.2.1.val res.2.2.1.val res.1.val res.2.2.2.val ⦄ := by
  have ⟨hm, hm23, hr, hc, ht⟩ := hlane
  step with rust_cns_step_u64_spec x tz inv c m r pm hx1 hx63 hm hm23 hr hc htz6 htz_mul hinv
    as ⟨res, h1, h2, h3, h4, h5⟩
  have hx_add : x.val - 1 + 1 = x.val := by omega
  exact ⟨by omega, h2, by rw [hx_add]; exact h3, h4, ht.trans h5⟩

private theorem cns_step_u32_lane (target : Nat) (x tz inv c m r : Std.U32) (pm : Std.U64)
    (hx1 : 1 ≤ x.val) (hx26 : x.val ≤ 26) (hlane : CnsLane target x.val m.val r.val c.val pm.val)
    (htz6 : tz.val < 6) (htz_mul : x.val = (x.val / 2 ^ tz.val) * 2 ^ tz.val)
    (hinv : ((x.val / 2 ^ tz.val) * inv.val) % 2 ^ 32 = 1) :
    coding.cns_step_u32 x tz inv c m r pm ⦃ res =>
      CnsLane target (x.val - 1) res.2.1.val res.2.2.1.val res.1.val res.2.2.2.val ⦄ := by
  have ⟨hm, hm23, hr, hc, ht⟩ := hlane
  step with rust_cns_step_u32_spec x tz inv c m r pm hx1 hx26 hm hm23 hr hc htz6 htz_mul hinv
    as ⟨res, h1, h2, h3, h4, h5⟩
  have hx_add : x.val - 1 + 1 = x.val := by omega
  exact ⟨by omega, h2, by rw [hx_add]; exact h3, h4, ht.trans h5⟩

private theorem rust_unrank_loop0_spec (t0 : Nat) (r0 c0 : Std.U64) (m0 : Std.U32) (pm0 : Std.U64) (x : Std.U32)
    (hx40 : 40 ≤ x.val) (hx63 : x.val ≤ 63) (h0 : CnsLane t0 x.val m0.val r0.val c0.val pm0.val) :
    coding.wots_mt_unrank_masks_loop0 r0 c0 m0 pm0 x ⦃ p =>
      p.2.2.2.2.val = 40 ∧ CnsLane t0 40 p.2.2.1.val p.1.val p.2.1.val p.2.2.2.1.val ⦄ := by
  unfold coding.wots_mt_unrank_masks_loop0
  apply loop.spec_decr_nat
    (inv := fun p => 40 ≤ p.2.2.2.2.val ∧ p.2.2.2.2.val ≤ 63 ∧
      CnsLane t0 p.2.2.2.2.val p.2.2.1.val p.1.val p.2.1.val p.2.2.2.1.val)
    (measure := fun p => p.2.2.2.2.val - 40)
  · intro ⟨r0', c0', m0', pm0', xv⟩ ⟨h40, h63, hl0⟩
    dsimp only at h40 h63 hl0
    unfold coding.wots_mt_unrank_masks_loop0.body
    by_cases hge : xv >= 41#u32
    · simp only [hge, ↓reduceIte]; have hxv : 41 ≤ xv.val := hge
      step with rust_ctz_6bit_spec xv (by omega) (by omega) as ⟨tz, htz6, htz_mul, htz_odd⟩
      have htz32 : tz.val < 32 := by omega
      step as ⟨odd, _, hodd_bv⟩
      have hoddv : odd.val = xv.val / 2 ^ tz.val := by
        have h1 := congrArg BitVec.toNat hodd_bv
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h1; exact h1
      step as ⟨odd64, hodd64⟩
      have hodd64v : odd64.val = xv.val / 2 ^ tz.val :=
        hodd64 ▸ cast_u64_val odd (Nat.lt_trans odd.hBounds (Nat.pow_lt_pow_right (by omega) (by decide))) |>.trans hoddv
      step with rust_inv64_odd_spec odd64 (by rw [hodd64v]; exact htz_odd)
        (by rw [hodd64v]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)) as ⟨inv, hinv⟩
      rw [hodd64v] at hinv
      step with cns_step_u64_lane t0 xv tz inv c0' m0' r0' pm0' (by omega) (by omega) hl0 htz6 htz_mul hinv
        as ⟨c0'', m0'', r0'', pm0'', hl0'⟩
      step as ⟨x1, hx1⟩
      exact ⟨by omega, by omega, by rw [hx1]; exact hl0', by omega⟩
    · simp only [hge, ↓reduceIte]; apply wp_ok; dsimp only
      have hx40' : xv.val = 40 := by have : ¬ (41 ≤ xv.val) := hge; omega
      exact ⟨hx40', by rw [← hx40']; exact hl0⟩
  · exact ⟨hx40, hx63, h0⟩

private theorem rust_unrank_loop1_spec (t0 t1 : Nat) (r0 r1 c0 : Std.U64) (m0 : Std.U32) (pm0 c1 : Std.U64)
    (m1 : Std.U32) (pm1 : Std.U64) (x : Std.U32)
    (hx26 : 26 ≤ x.val) (hx40 : x.val ≤ 40)
    (h0 : CnsLane t0 x.val m0.val r0.val c0.val pm0.val)
    (h1 : CnsLane t1 x.val m1.val r1.val c1.val pm1.val) :
    coding.wots_mt_unrank_masks_loop1 r0 r1 c0 m0 pm0 c1 m1 pm1 x ⦃ p =>
      p.2.2.2.2.2.2.2.2.val = 26 ∧
      CnsLane t0 26 p.2.2.2.1.val p.1.val p.2.2.1.val p.2.2.2.2.1.val ∧
      CnsLane t1 26 p.2.2.2.2.2.2.1.val p.2.1.val p.2.2.2.2.2.1.val p.2.2.2.2.2.2.2.1.val ⦄ := by
  unfold coding.wots_mt_unrank_masks_loop1
  apply loop.spec_decr_nat
    (inv := fun p => 26 ≤ p.2.2.2.2.2.2.2.2.val ∧ p.2.2.2.2.2.2.2.2.val ≤ 40 ∧
      CnsLane t0 p.2.2.2.2.2.2.2.2.val p.2.2.2.1.val p.1.val p.2.2.1.val p.2.2.2.2.1.val ∧
      CnsLane t1 p.2.2.2.2.2.2.2.2.val p.2.2.2.2.2.2.1.val p.2.1.val p.2.2.2.2.2.1.val p.2.2.2.2.2.2.2.1.val)
    (measure := fun p => p.2.2.2.2.2.2.2.2.val - 26)
  · intro ⟨r0', r1', c0', m0', pm0', c1', m1', pm1', xv⟩ ⟨h26, h40, hl0, hl1⟩
    dsimp only at h26 h40 hl0 hl1
    unfold coding.wots_mt_unrank_masks_loop1.body
    by_cases hge : xv >= 27#u32
    · simp only [hge, ↓reduceIte]; have hxv : 27 ≤ xv.val := hge
      step with rust_ctz_6bit_spec xv (by omega) (by omega) as ⟨tz, htz6, htz_mul, htz_odd⟩
      have htz32 : tz.val < 32 := by omega
      step as ⟨odd, _, hodd_bv⟩
      have hoddv : odd.val = xv.val / 2 ^ tz.val := by
        have h1 := congrArg BitVec.toNat hodd_bv
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h1; exact h1
      step as ⟨odd64, hodd64⟩
      have hodd64v : odd64.val = xv.val / 2 ^ tz.val :=
        hodd64 ▸ cast_u64_val odd (Nat.lt_trans odd.hBounds (Nat.pow_lt_pow_right (by omega) (by decide))) |>.trans hoddv
      step with rust_inv64_odd_spec odd64 (by rw [hodd64v]; exact htz_odd)
        (by rw [hodd64v]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)) as ⟨inv, hinv⟩
      rw [hodd64v] at hinv
      step with cns_step_u64_lane t0 xv tz inv c0' m0' r0' pm0' (by omega) (by omega) hl0 htz6 htz_mul hinv
        as ⟨c0'', m0'', r0'', pm0'', hl0'⟩
      step with cns_step_u64_lane t1 xv tz inv c1' m1' r1' pm1' (by omega) (by omega) hl1 htz6 htz_mul hinv
        as ⟨c1'', m1'', r1'', pm1'', hl1'⟩
      step as ⟨x1, hx1⟩
      exact ⟨by omega, by omega, by rw [hx1]; exact hl0', by rw [hx1]; exact hl1', by omega⟩
    · simp only [hge, ↓reduceIte]; apply wp_ok; dsimp only
      have hx26' : xv.val = 26 := by have : ¬ (27 ≤ xv.val) := hge; omega
      exact ⟨hx26', by rw [← hx26']; exact hl0, by rw [← hx26']; exact hl1⟩
  · exact ⟨hx26, hx40, h0, h1⟩

private theorem rust_unrank_loop2_spec (t0 t1 t2 : Nat)
    (r2 m0 : Std.U32) (pm0 : Std.U64) (m1 : Std.U32) (pm1 : Std.U64) (c2 m2 : Std.U32) (pm2 : Std.U64)
    (x : Std.U32) (c0s r0s c1s r1s : Std.U32)
    (hx14 : 14 ≤ x.val) (hx26 : x.val ≤ 26)
    (h0 : CnsLane t0 x.val m0.val r0s.val c0s.val pm0.val)
    (h1 : CnsLane t1 x.val m1.val r1s.val c1s.val pm1.val)
    (h2 : CnsLane t2 x.val m2.val r2.val c2.val pm2.val) :
    coding.wots_mt_unrank_masks_loop2 r2 m0 pm0 m1 pm1 c2 m2 pm2 x c0s r0s c1s r1s ⦃ p =>
      p.2.2.2.2.2.2.2.2.1.val = 14 ∧
      CnsLane t0 14 p.2.1.val p.2.2.2.2.2.2.2.2.2.2.1.val p.2.2.2.2.2.2.2.2.2.1.val p.2.2.1.val ∧
      CnsLane t1 14 p.2.2.2.1.val p.2.2.2.2.2.2.2.2.2.2.2.2.val p.2.2.2.2.2.2.2.2.2.2.2.1.val p.2.2.2.2.1.val ∧
      CnsLane t2 14 p.2.2.2.2.2.2.1.val p.1.val p.2.2.2.2.2.1.val p.2.2.2.2.2.2.2.1.val ⦄ := by
  unfold coding.wots_mt_unrank_masks_loop2
  apply loop.spec_decr_nat
    (inv := fun p => 14 ≤ p.2.2.2.2.2.2.2.2.1.val ∧ p.2.2.2.2.2.2.2.2.1.val ≤ 26 ∧
      CnsLane t0 p.2.2.2.2.2.2.2.2.1.val p.2.1.val p.2.2.2.2.2.2.2.2.2.2.1.val p.2.2.2.2.2.2.2.2.2.1.val p.2.2.1.val ∧
      CnsLane t1 p.2.2.2.2.2.2.2.2.1.val p.2.2.2.1.val p.2.2.2.2.2.2.2.2.2.2.2.2.val p.2.2.2.2.2.2.2.2.2.2.2.1.val p.2.2.2.2.1.val ∧
      CnsLane t2 p.2.2.2.2.2.2.2.2.1.val p.2.2.2.2.2.2.1.val p.1.val p.2.2.2.2.2.1.val p.2.2.2.2.2.2.2.1.val)
    (measure := fun p => p.2.2.2.2.2.2.2.2.1.val - 14)
  · intro ⟨r2', m0', pm0', m1', pm1', c2', m2', pm2', xv, c0s', r0s', c1s', r1s'⟩ ⟨h14, h26, hl0, hl1, hl2⟩
    dsimp only at h14 h26 hl0 hl1 hl2
    unfold coding.wots_mt_unrank_masks_loop2.body
    by_cases hge : xv >= 15#u32
    · simp only [hge, ↓reduceIte]; have hxv : 15 ≤ xv.val := hge
      step with rust_ctz_6bit_spec xv (by omega) (by omega) as ⟨tz, htz6, htz_mul, htz_odd⟩
      have htz32 : tz.val < 32 := by omega
      step as ⟨odd, _, hodd_bv⟩
      have hoddv : odd.val = xv.val / 2 ^ tz.val := by
        have h1 := congrArg BitVec.toNat hodd_bv
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h1; exact h1
      step with rust_inv32_odd_spec odd (by rw [hoddv]; exact htz_odd)
        (by rw [hoddv]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)) as ⟨inv, hinv⟩
      rw [hoddv] at hinv
      step with cns_step_u32_lane t0 xv tz inv c0s' m0' r0s' pm0' (by omega) (by omega) hl0 htz6 htz_mul hinv
        as ⟨c0s'', m0'', r0s'', pm0'', hl0'⟩
      step with cns_step_u32_lane t1 xv tz inv c1s' m1' r1s' pm1' (by omega) (by omega) hl1 htz6 htz_mul hinv
        as ⟨c1s'', m1'', r1s'', pm1'', hl1'⟩
      step with cns_step_u32_lane t2 xv tz inv c2' m2' r2' pm2' (by omega) (by omega) hl2 htz6 htz_mul hinv
        as ⟨c2'', m2'', r2'', pm2'', hl2'⟩
      step as ⟨x1, hx1⟩
      exact ⟨by omega, by omega, by rw [hx1]; exact hl0', by rw [hx1]; exact hl1', by rw [hx1]; exact hl2', by omega⟩
    · simp only [hge, ↓reduceIte]; apply wp_ok; dsimp only
      have hx14' : xv.val = 14 := by have : ¬ (15 ≤ xv.val) := hge; omega
      exact ⟨hx14', by rw [← hx14']; exact hl0, by rw [← hx14']; exact hl1, by rw [← hx14']; exact hl2⟩
  · exact ⟨hx14, hx26, h0, h1, h2⟩

private theorem rust_unrank_loop3_spec (t0 t1 t2 t3 : Nat)
    (r2 r3 m0 : Std.U32) (pm0 : Std.U64) (m1 : Std.U32) (pm1 : Std.U64) (c2 m2 : Std.U32) (pm2 : Std.U64)
    (c3 m3 : Std.U32) (pm3 : Std.U64) (x : Std.U32) (c0s r0s c1s r1s : Std.U32)
    (hx14 : x.val ≤ 14)
    (h0 : CnsLane t0 x.val m0.val r0s.val c0s.val pm0.val)
    (h1 : CnsLane t1 x.val m1.val r1s.val c1s.val pm1.val)
    (h2 : CnsLane t2 x.val m2.val r2.val c2.val pm2.val)
    (h3 : CnsLane t3 x.val m3.val r3.val c3.val pm3.val) :
    coding.wots_mt_unrank_masks_loop3 r2 r3 m0 pm0 m1 pm1 c2 m2 pm2 c3 m3 pm3 x c0s r0s c1s r1s ⦃ p =>
      t0 = (if p.1.val > 0 then p.2.1.val ||| 1 else p.2.1.val) ∧
      t1 = (if p.2.2.1.val > 0 then p.2.2.2.1.val ||| 1 else p.2.2.2.1.val) ∧
      t2 = (if p.2.2.2.2.1.val > 0 then p.2.2.2.2.2.1.val ||| 1 else p.2.2.2.2.2.1.val) ∧
      t3 = (if p.2.2.2.2.2.2.1.val > 0 then p.2.2.2.2.2.2.2.val ||| 1 else p.2.2.2.2.2.2.2.val) ⦄ := by
  unfold coding.wots_mt_unrank_masks_loop3
  apply loop.spec_decr_nat
    (inv := fun p => p.2.2.2.2.2.2.2.2.2.2.2.2.1.val ≤ 14 ∧
      CnsLane t0 p.2.2.2.2.2.2.2.2.2.2.2.2.1.val p.2.2.1.val p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.val p.2.2.2.2.2.2.2.2.2.2.2.2.2.1.val p.2.2.2.1.val ∧
      CnsLane t1 p.2.2.2.2.2.2.2.2.2.2.2.2.1.val p.2.2.2.2.1.val p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.val p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.val p.2.2.2.2.2.1.val ∧
      CnsLane t2 p.2.2.2.2.2.2.2.2.2.2.2.2.1.val p.2.2.2.2.2.2.2.1.val p.1.val p.2.2.2.2.2.2.1.val p.2.2.2.2.2.2.2.2.1.val ∧
      CnsLane t3 p.2.2.2.2.2.2.2.2.2.2.2.2.1.val p.2.2.2.2.2.2.2.2.2.2.1.val p.2.1.val p.2.2.2.2.2.2.2.2.2.1.val p.2.2.2.2.2.2.2.2.2.2.2.1.val)
    (measure := fun p => p.2.2.2.2.2.2.2.2.2.2.2.2.1.val)
  · intro ⟨r2', r3', m0', pm0', m1', pm1', c2', m2', pm2', c3', m3', pm3', xv, c0s', r0s', c1s', r1s'⟩ ⟨h14, hl0, hl1, hl2, hl3⟩
    dsimp only at h14 hl0 hl1 hl2 hl3
    unfold coding.wots_mt_unrank_masks_loop3.body
    by_cases hge : xv >= 1#u32
    · simp only [hge, ↓reduceIte]; have hxv : 1 ≤ xv.val := hge
      step with rust_ctz_6bit_spec xv (by omega) (by omega) as ⟨tz, htz6, htz_mul, htz_odd⟩
      have htz32 : tz.val < 32 := by omega
      step as ⟨odd, _, hodd_bv⟩
      have hoddv : odd.val = xv.val / 2 ^ tz.val := by
        have h1 := congrArg BitVec.toNat hodd_bv
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h1; exact h1
      step with rust_inv32_odd_spec odd (by rw [hoddv]; exact htz_odd)
        (by rw [hoddv]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)) as ⟨inv, hinv⟩
      rw [hoddv] at hinv
      step with cns_step_u32_lane t0 xv tz inv c0s' m0' r0s' pm0' (by omega) (by omega) hl0 htz6 htz_mul hinv
        as ⟨c0s'', m0'', r0s'', pm0'', hl0'⟩
      step with cns_step_u32_lane t1 xv tz inv c1s' m1' r1s' pm1' (by omega) (by omega) hl1 htz6 htz_mul hinv
        as ⟨c1s'', m1'', r1s'', pm1'', hl1'⟩
      step with cns_step_u32_lane t2 xv tz inv c2' m2' r2' pm2' (by omega) (by omega) hl2 htz6 htz_mul hinv
        as ⟨c2'', m2'', r2'', pm2'', hl2'⟩
      step with cns_step_u32_lane t3 xv tz inv c3' m3' r3' pm3' (by omega) (by omega) hl3 htz6 htz_mul hinv
        as ⟨c3'', m3'', r3'', pm3'', hl3'⟩
      step as ⟨x1, hx1⟩
      exact ⟨by omega, by rw [hx1]; exact hl0', by rw [hx1]; exact hl1',
        by rw [hx1]; exact hl2', by rw [hx1]; exact hl3', by omega⟩
    · simp only [hge, ↓reduceIte]; apply wp_ok; dsimp only
      have hx0' : xv.val = 0 := by have : ¬ (1 ≤ xv.val) := hge; omega
      rw [hx0'] at hl0 hl1 hl2 hl3
      exact ⟨hl0.2.2.2.2, hl1.2.2.2.2, hl2.2.2.2.2, hl3.2.2.2.2⟩
  · exact ⟨hx14, h0, h1, h2, h3⟩

@[step]
theorem rust_wots_mt_unrank_masks_spec (digest : Array Std.U8 16#usize) :
    coding.wots_mt_unrank_masks digest ⦃ res =>
      let spec := BlincsSpec.wotsMasksSpec (bytesToList digest)
      res.1.val = spec.1 ∧ res.2.1.val = spec.2.1 ∧ res.2.2.1.val = spec.2.2.1 ∧ res.2.2.2.val = spec.2.2.2 ∧
      maskPopcount res.1.val 64 = 23 ∧ maskPopcount res.2.1.val 41 = 14 ∧
      maskPopcount res.2.2.1.val 27 = 12 ∧ maskPopcount res.2.2.2.val 15 = 9 ⦄ := by
  unfold coding.wots_mt_unrank_masks BlincsSpec.wotsMasksSpec BlincsSpec.cnsMaskSpec
  have hmax := usize_max_ge
  step as ⟨b0, hb0⟩; step as ⟨b1, hb1⟩; step as ⟨b2, hb2⟩; step as ⟨b3, hb3⟩
  step as ⟨b4, hb4⟩; step as ⟨b5, hb5⟩; step as ⟨b6, hb6⟩; step as ⟨b7, hb7⟩
  step as ⟨lo, hlo⟩
  step as ⟨b8, hb8⟩; step as ⟨b9, hb9⟩; step as ⟨b10, hb10⟩; step as ⟨b11, hb11⟩
  step as ⟨b12, hb12⟩; step as ⟨b13, hb13⟩; step as ⟨b14, hb14⟩; step as ⟨b15, hb15⟩
  step as ⟨hi, hhi⟩
  have hlo_eq : lo.val = BlincsSpec.loadLE64 (bytesToList digest) 0 :=
    u64_load_slice16 digest 0 (by decide) b0 b1 b2 b3 b4 b5 b6 b7 lo hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 hlo
  have hhi_eq : hi.val = BlincsSpec.loadLE64 (bytesToList digest) 8 :=
    u64_load_slice16 digest 8 (by decide) b8 b9 b10 b11 b12 b13 b14 b15 hi hb8 hb9 hb10 hb11 hb12 hb13 hb14 hb15 hhi
  step as ⟨i16, _, hi16_bv⟩
  have hi16_val : i16.val = 2 ^ 57 := by
    have h1 := congrArg BitVec.toNat hi16_bv
    rw [BitVec.toNat_shiftLeft, show (1#u64).bv.toNat = 1 by decide, Nat.shiftLeft_eq, Nat.one_mul] at h1
    exact h1.trans (Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by decide)))
  have hi16_ge : (1#u64).val ≤ i16.val := by rw [hi16_val]; exact Nat.one_le_two_pow
  step as ⟨i17, hi17⟩; step as ⟨r0, _, hr0_bv⟩
  have hr0_val : r0.val = lo.val % 2 ^ 57 := by
    have h1 := congrArg BitVec.toNat hr0_bv
    rw [BitVec.toNat_and] at h1; change r0.val = lo.val &&& i17.val at h1
    rw [hi17, hi16_val, Nat.and_two_pow_sub_one_eq_mod] at h1; exact h1
  step as ⟨i18, _, hi18_bv⟩; step as ⟨i19, _, hi19_bv⟩; step as ⟨i20, _, hi20_bv⟩
  step as ⟨i21, _, hi21_bv⟩
  have hi21_val : i21.val = 2 ^ 35 := by
    have h1 := congrArg BitVec.toNat hi21_bv
    rw [BitVec.toNat_shiftLeft, show (1#u64).bv.toNat = 1 by decide, Nat.shiftLeft_eq, Nat.one_mul] at h1
    exact h1.trans (Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by decide)))
  have hi21_ge : (1#u64).val ≤ i21.val := by rw [hi21_val]; exact Nat.one_le_two_pow
  step as ⟨i22, hi22⟩; step as ⟨r1, _, hr1_bv⟩
  have hr1_val : r1.val = ((lo.val / 2 ^ 57) ||| ((hi.val * 2 ^ 7) % 2 ^ 64)) % 2 ^ 35 := by
    have h18 : i18.val = lo.val / 2 ^ 57 := by
      have h1 := congrArg BitVec.toNat hi18_bv; rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h1; exact h1
    have h19 : i19.val = (hi.val * 2 ^ 7) % 2 ^ 64 := by
      have h1 := congrArg BitVec.toNat hi19_bv; rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq] at h1; exact h1
    have h20 : i20.val = i18.val ||| i19.val := by
      have h1 := congrArg BitVec.toNat hi20_bv; rw [BitVec.toNat_or] at h1; exact h1
    have h1 := congrArg BitVec.toNat hr1_bv; rw [BitVec.toNat_and] at h1
    change r1.val = i20.val &&& i22.val at h1
    rw [hi22, hi21_val, Nat.and_two_pow_sub_one_eq_mod, h20, h18, h19] at h1; exact h1
  step as ⟨i23, _, hi23_bv⟩; step as ⟨i24, _, hi24_bv⟩
  have hi24_val : i24.val = 2 ^ 24 := by
    have h1 := congrArg BitVec.toNat hi24_bv
    rw [BitVec.toNat_shiftLeft, show (1#u64).bv.toNat = 1 by decide, Nat.shiftLeft_eq, Nat.one_mul] at h1
    exact h1.trans (Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by decide)))
  have hi24_ge : (1#u64).val ≤ i24.val := by rw [hi24_val]; exact Nat.one_le_two_pow
  step as ⟨i25, hi25⟩; step as ⟨i26, _, hi26_bv⟩; step as ⟨r2, hr2⟩
  have hr2_val : r2.val = (hi.val / 2 ^ 28) % 2 ^ 24 := by
    have h23 : i23.val = hi.val / 2 ^ 28 := by
      have h1 := congrArg BitVec.toNat hi23_bv; rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h1; exact h1
    have h26 : i26.val = (hi.val / 2 ^ 28) % 2 ^ 24 := by
      have h1 := congrArg BitVec.toNat hi26_bv; rw [BitVec.toNat_and] at h1
      change i26.val = i23.val &&& i25.val at h1
      rw [hi25, hi24_val, Nat.and_two_pow_sub_one_eq_mod, h23] at h1; exact h1
    rw [hr2, UScalar.cast_val_eq, h26]; change _ % 2 ^ 32 = _
    exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))
  step as ⟨i27, _, hi27_bv⟩; step as ⟨i28, _, hi28_bv⟩
  have hi28_val : i28.val = 2 ^ 12 := by
    have h1 := congrArg BitVec.toNat hi28_bv
    rw [BitVec.toNat_shiftLeft, show (1#u64).bv.toNat = 1 by decide, Nat.shiftLeft_eq, Nat.one_mul] at h1
    exact h1.trans (Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by decide)))
  have hi28_ge : (1#u64).val ≤ i28.val := by rw [hi28_val]; exact Nat.one_le_two_pow
  step as ⟨i29, hi29⟩; step as ⟨i30, _, hi30_bv⟩; step as ⟨r3, hr3⟩
  have hr3_val : r3.val = (hi.val / 2 ^ 52) % 2 ^ 12 := by
    have h27 : i27.val = hi.val / 2 ^ 52 := by
      have h1 := congrArg BitVec.toNat hi27_bv; rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h1; exact h1
    have h30 : i30.val = (hi.val / 2 ^ 52) % 2 ^ 12 := by
      have h1 := congrArg BitVec.toNat hi30_bv; rw [BitVec.toNat_and] at h1
      change i30.val = i27.val &&& i29.val at h1
      rw [hi29, hi28_val, Nat.and_two_pow_sub_one_eq_mod, h27] at h1; exact h1
    rw [hr3, UScalar.cast_val_eq, h30]; change _ % 2 ^ 32 = _
    exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))
  step with rust_init_c0_spec as ⟨c0, hc0⟩
  step with rust_init_c1_spec as ⟨c1, hc1⟩
  step with rust_init_c2_spec as ⟨c2, hc2⟩
  step with rust_init_c3_spec as ⟨c3, hc3⟩
  have hr0_lt : r0.val < BlincsSpec.combNat 64 23 := by
    rw [hr0_val]; exact Nat.lt_trans (Nat.mod_lt _ (Nat.two_pow_pos 57)) combNat_64_23_gt
  have hr1_lt : r1.val < BlincsSpec.combNat 41 14 := by
    rw [hr1_val]; exact Nat.lt_trans (Nat.mod_lt _ (Nat.two_pow_pos 35)) combNat_41_14_gt
  have hr2_lt : r2.val < BlincsSpec.combNat 27 12 := by
    rw [hr2_val]; exact Nat.lt_trans (Nat.mod_lt _ (Nat.two_pow_pos 24)) combNat_27_12_gt
  have hr3_lt : r3.val < BlincsSpec.combNat 15 9 := by
    rw [hr3_val]; exact Nat.lt_trans (Nat.mod_lt _ (Nat.two_pow_pos 12)) combNat_15_9_gt
  have hl0_init : CnsLane (BlincsSpec.cnsMaskSpecAux 63 23 r0.val 0) 63 23 r0.val c0.val 0 :=
    ⟨by decide, by decide, hr0_lt, fun _ => hc0, rfl⟩
  have hl1_init : CnsLane (BlincsSpec.cnsMaskSpecAux 40 14 r1.val 0) 40 14 r1.val c1.val 0 :=
    ⟨by decide, by decide, hr1_lt, fun _ => hc1, rfl⟩
  have hl2_init : CnsLane (BlincsSpec.cnsMaskSpecAux 26 12 r2.val 0) 26 12 r2.val c2.val 0 :=
    ⟨by decide, by decide, hr2_lt, fun _ => hc2, rfl⟩
  have hl3_init : CnsLane (BlincsSpec.cnsMaskSpecAux 14 9 r3.val 0) 14 9 r3.val c3.val 0 :=
    ⟨by decide, by decide, hr3_lt, fun _ => hc3, rfl⟩
  step with rust_unrank_loop0_spec (BlincsSpec.cnsMaskSpecAux 63 23 r0.val 0) r0 c0 23#u32 0#u64 63#u32
    (by decide) (by decide) hl0_init as ⟨r01, c01, m0, pm0, x0, hx0_40, hl0_40⟩
  step with rust_unrank_loop1_spec (BlincsSpec.cnsMaskSpecAux 63 23 r0.val 0) (BlincsSpec.cnsMaskSpecAux 40 14 r1.val 0)
    r01 r1 c01 m0 pm0 c1 14#u32 0#u64 x0 (by omega) (by omega)
    (by rw [hx0_40]; exact hl0_40) (by rw [hx0_40]; exact hl1_init)
    as ⟨r02, r11, c02, m01, pm01, c11, m1, pm1, x1, hx1_26, hl0_26, hl1_26⟩
  step as ⟨c0s, hc0s⟩; step as ⟨r0s, hr0s⟩; step as ⟨c1s, hc1s⟩; step as ⟨r1s, hr1s⟩
  have hlt27_32 : ∀ k, BlincsSpec.combNat 27 k < 2 ^ 32 := fun k =>
    Nat.lt_of_le_of_lt (combNat_le_two_pow 27 k) (Nat.pow_lt_pow_right (by decide) (by decide))
  have hlt26_32 : ∀ k, BlincsSpec.combNat 26 k < 2 ^ 32 := fun k =>
    Nat.lt_of_le_of_lt (combNat_le_two_pow 26 k) (Nat.pow_lt_pow_right (by decide) (by decide))
  have hl0_26s : CnsLane (BlincsSpec.cnsMaskSpecAux 63 23 r0.val 0) 26 m01.val r0s.val c0s.val pm01.val := by
    have ⟨h1, h2, h3, h4, h5⟩ := hl0_26
    have hr' : r0s.val = r02.val := by
      rw [hr0s, UScalar.cast_val_eq]; change r02.val % 2 ^ 32 = _; exact Nat.mod_eq_of_lt (Nat.lt_trans h3 (hlt27_32 _))
    have hc' : m01.val > 0 → c0s.val = BlincsSpec.combNat 26 m01.val := fun hp => by
      rw [hc0s, UScalar.cast_val_eq, h4 hp]; change _ % 2 ^ 32 = _; exact Nat.mod_eq_of_lt (hlt26_32 _)
    exact ⟨h1, h2, by rw [hr']; exact h3, hc', by rw [hr']; exact h5⟩
  have hl1_26s : CnsLane (BlincsSpec.cnsMaskSpecAux 40 14 r1.val 0) 26 m1.val r1s.val c1s.val pm1.val := by
    have ⟨h1, h2, h3, h4, h5⟩ := hl1_26
    have hr' : r1s.val = r11.val := by
      rw [hr1s, UScalar.cast_val_eq]; change r11.val % 2 ^ 32 = _; exact Nat.mod_eq_of_lt (Nat.lt_trans h3 (hlt27_32 _))
    have hc' : m1.val > 0 → c1s.val = BlincsSpec.combNat 26 m1.val := fun hp => by
      rw [hc1s, UScalar.cast_val_eq, h4 hp]; change _ % 2 ^ 32 = _; exact Nat.mod_eq_of_lt (hlt26_32 _)
    exact ⟨h1, h2, by rw [hr']; exact h3, hc', by rw [hr']; exact h5⟩
  step with rust_unrank_loop2_spec (BlincsSpec.cnsMaskSpecAux 63 23 r0.val 0)
    (BlincsSpec.cnsMaskSpecAux 40 14 r1.val 0) (BlincsSpec.cnsMaskSpecAux 26 12 r2.val 0)
    r2 m01 pm01 m1 pm1 c2 12#u32 0#u64 x1 c0s r0s c1s r1s
    (by omega) (by omega)
    (by rw [hx1_26]; exact hl0_26s) (by rw [hx1_26]; exact hl1_26s) (by rw [hx1_26]; exact hl2_init)
    as ⟨r21, m02, pm02, m11, pm11, c21, m2, pm2, x2, c0s1, r0s1, c1s1, r1s1, hx2_14, hl0_14, hl1_14, hl2_14⟩
  step with rust_unrank_loop3_spec (BlincsSpec.cnsMaskSpecAux 63 23 r0.val 0)
    (BlincsSpec.cnsMaskSpecAux 40 14 r1.val 0) (BlincsSpec.cnsMaskSpecAux 26 12 r2.val 0)
    (BlincsSpec.cnsMaskSpecAux 14 9 r3.val 0)
    r21 r3 m02 pm02 m11 pm11 c21 m2 pm2 c3 9#u32 0#u64 x2 c0s1 r0s1 c1s1 r1s1
    (by omega)
    (by rw [hx2_14]; exact hl0_14) (by rw [hx2_14]; exact hl1_14) (by rw [hx2_14]; exact hl2_14) (by rw [hx2_14]; exact hl3_init)
    as ⟨m03, pm03, m12, pm12, m21, pm21, m3, pm3, hfin0, hfin1, hfin2, hfin3⟩
  have hbit0_wp : ∀ (m : Std.U32) (pm : Std.U64),
      (if m > 0#u32 then ok (pm ||| 1#u64) else ok pm) ⦃ out => out.val = if m.val > 0 then pm.val ||| 1 else pm.val ⦄ := by
    intro m pm; by_cases hm : m > 0#u32
    · rw [ite_eq_left_iff.mpr (fun h => absurd hm h)]; apply wp_ok
      have hmv : m.val > 0 := hm; simp only [hmv, ↓reduceIte]
      change (pm.bv ||| 1#64).toNat = _; rw [BitVec.toNat_or]; rfl
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hm)]; apply wp_ok
      have hmv : ¬ (m.val > 0) := hm; simp only [hmv, ↓reduceIte]
  step with hbit0_wp m03 pm03 as ⟨pm04, hpm04⟩
  step with hbit0_wp m12 pm12 as ⟨pm13, hpm13⟩
  step with hbit0_wp m21 pm21 as ⟨pm22, hpm22⟩
  have hpop0 := (cnsMaskSpecAux_bits 63 23 r0.val 0 (by decide) (by decide) hr0_lt (by decide) (fun _ _ => by simp)).2.2
  have hpop1 := (cnsMaskSpecAux_bits 40 14 r1.val 0 (by decide) (by decide) hr1_lt (by decide) (fun _ _ => by simp)).2.2
  have hpop2 := (cnsMaskSpecAux_bits 26 12 r2.val 0 (by decide) (by decide) hr2_lt (by decide) (fun _ _ => by simp)).2.2
  have hpop3 := (cnsMaskSpecAux_bits 14 9  r3.val 0 (by decide) (by decide) hr3_lt (by decide) (fun _ _ => by simp)).2.2
  have heq0 : pm04.val = BlincsSpec.cnsMaskSpecAux 63 23 r0.val 0 := by rw [hpm04, hfin0]
  have heq1 : pm13.val = BlincsSpec.cnsMaskSpecAux 40 14 r1.val 0 := by rw [hpm13, hfin1]
  have heq2 : pm22.val = BlincsSpec.cnsMaskSpecAux 26 12 r2.val 0 := by rw [hpm22, hfin2]
  by_cases hm : m3 > 0#u32
  · rw [ite_eq_left_iff.mpr (fun h => absurd hm h)]
    step as ⟨pm31, _, hpm31_bv⟩
    have hmv : m3.val > 0 := hm
    have heq3 : pm31.val = BlincsSpec.cnsMaskSpecAux 14 9 r3.val 0 := by
      have h1 := congrArg BitVec.toNat hpm31_bv; rw [BitVec.toNat_or] at h1
      rw [hfin3, ite_eq_left_iff.mpr (fun h => absurd hmv h)]; exact h1
    refine ⟨?_, ?_, ?_, ?_, by rw [heq0]; exact hpop0, by rw [heq1]; exact hpop1, by rw [heq2]; exact hpop2, by rw [heq3]; exact hpop3⟩
    · rw [heq0, hr0_val, hlo_eq]
    · rw [heq1, hr1_val, hlo_eq, hhi_eq]
    · rw [heq2, hr2_val, hhi_eq]
    · rw [heq3, hr3_val, hhi_eq]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hm)]; apply wp_ok
    have hmv : ¬ (m3.val > 0) := hm
    have heq3 : pm3.val = BlincsSpec.cnsMaskSpecAux 14 9 r3.val 0 := by
      rw [hfin3, ite_eq_right_iff.mpr (fun h => absurd h hmv)]
    refine ⟨?_, ?_, ?_, ?_, by rw [heq0]; exact hpop0, by rw [heq1]; exact hpop1, by rw [heq2]; exact hpop2, by rw [heq3]; exact hpop3⟩
    · rw [heq0, hr0_val, hlo_eq]
    · rw [heq1, hr1_val, hlo_eq, hhi_eq]
    · rw [heq2, hr2_val, hhi_eq]
    · rw [heq3, hr3_val, hhi_eq]

-- ========================================================================== --
-- 6. `coding.wots_mt_buckets` ≡ `BlincsSpec.wotsBucketsSpec` + Disjointness  --
-- ========================================================================== --

private def selPrefix (xs : List Nat) (pm k : Nat) : List Nat :=
  ((xs.take k).zipIdx.filter (fun p => ((pm / 2 ^ p.2) % 2) == 1)).map Prod.fst

private def remPrefix (xs : List Nat) (pm k : Nat) : List Nat :=
  ((xs.take k).zipIdx.filter (fun p => ((pm / 2 ^ p.2) % 2) == 0)).map Prod.fst

private theorem take_succ_eq_append (xs : List Nat) (k : Nat) (hk : k < xs.length) :
    xs.take (k + 1) = xs.take k ++ [xs[k]] := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons a tl ih =>
    cases k with
    | zero => simp
    | succ m =>
      simp only [List.take_succ_cons, List.getElem_cons_succ, List.cons_append]
      congr 1; exact ih m (by simp at hk; omega)

private theorem zipIdx_append_singleton {α : Type} (l : List α) (a : α) :
    (l ++ [a]).zipIdx = l.zipIdx ++ [(a, l.length)] := by
  have h : ∀ (l : List α) (n : Nat), (l ++ [a]).zipIdx n = l.zipIdx n ++ [(a, n + l.length)] := by
    intro l; induction l with
    | nil => intro n; simp [List.zipIdx]
    | cons x xs ih =>
      intro n; simp only [List.cons_append, List.zipIdx_cons, List.length_cons]
      rw [ih (n + 1), show n + 1 + xs.length = n + (xs.length + 1) by omega]
  simpa [List.zipIdx] using h l 0

private theorem selPrefix_succ (xs : List Nat) (pm k : Nat) (hk : k < xs.length) :
    selPrefix xs pm (k + 1) =
      if (pm / 2 ^ k) % 2 = 1 then selPrefix xs pm k ++ [xs[k]] else selPrefix xs pm k := by
  unfold selPrefix
  rw [take_succ_eq_append xs k hk, zipIdx_append_singleton, List.length_take_of_le (by omega),
      List.filter_append, List.map_append]
  have hlt : (pm / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
  by_cases h1 : (pm / 2 ^ k) % 2 = 1
  · simp [h1]
  · have h0 : (pm / 2 ^ k) % 2 = 0 := by omega
    simp [h0]

private theorem remPrefix_succ (xs : List Nat) (pm k : Nat) (hk : k < xs.length) :
    remPrefix xs pm (k + 1) =
      if (pm / 2 ^ k) % 2 = 0 then remPrefix xs pm k ++ [xs[k]] else remPrefix xs pm k := by
  unfold remPrefix
  rw [take_succ_eq_append xs k hk, zipIdx_append_singleton, List.length_take_of_le (by omega),
      List.filter_append, List.map_append]
  have hlt : (pm / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
  by_cases h0 : (pm / 2 ^ k) % 2 = 0
  · simp [h0]
  · have h1 : (pm / 2 ^ k) % 2 = 1 := by omega
    simp [h1]

private theorem sel_rem_lengths (xs : List Nat) (pm k : Nat) (hk : k ≤ xs.length) :
    (selPrefix xs pm k).length = maskPopcount pm k ∧
    (selPrefix xs pm k).length + (remPrefix xs pm k).length = k := by
  induction k with
  | zero => simp [selPrefix, remPrefix, maskPopcount]
  | succ m ih =>
    have ⟨hs, hsum⟩ := ih (by omega)
    rw [selPrefix_succ xs pm m (by omega), remPrefix_succ xs pm m (by omega)]
    unfold maskPopcount at hs ⊢
    rw [List.range_succ, List.filter_append, List.length_append]
    have hlt : (pm / 2 ^ m) % 2 < 2 := Nat.mod_lt _ (by decide)
    by_cases h1 : (pm / 2 ^ m) % 2 = 1
    · simp [h1, hs]; omega
    · have h0 : (pm / 2 ^ m) % 2 = 0 := by omega
      simp [h0, hs]; omega

private theorem maskPopcount_mono (pm a b : Nat) (hab : a ≤ b) :
    maskPopcount pm a ≤ maskPopcount pm b := by
  induction hab with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    unfold maskPopcount at ih ⊢
    rw [List.range_succ, List.filter_append, List.length_append]; omega

private theorem rem_len_mono (xs : List Nat) (pm a b : Nat) (hab : a ≤ b) (hb : b ≤ xs.length) :
    (remPrefix xs pm a).length ≤ (remPrefix xs pm b).length := by
  induction hab with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    rename_i m _
    have h1 := ih (by omega)
    rw [remPrefix_succ xs pm m (by omega)]
    by_cases h0 : (pm / 2 ^ m) % 2 = 0 <;> simp [h0] <;> omega

private theorem partitionByMask_mem_nodup (xs : List Nat) (pm : Nat) (hnd : xs.Nodup) :
    let (sel, rem) := BlincsSpec.partitionByMask xs pm
    (sel ++ rem).Nodup ∧ ∀ c, c ∈ sel ++ rem ↔ c ∈ xs := by
  have haux : ∀ (k : Nat) (hk : k ≤ xs.length),
      (selPrefix xs pm k ++ remPrefix xs pm k).Nodup ∧
      ∀ c, c ∈ selPrefix xs pm k ++ remPrefix xs pm k ↔ c ∈ xs.take k := by
    intro k
    induction k with
    | zero => intro _; simp [selPrefix, remPrefix]
    | succ m ih =>
      intro hm
      have ⟨hnd_m, hmem_m⟩ := ih (by omega)
      rw [selPrefix_succ xs pm m (by omega), remPrefix_succ xs pm m (by omega),
          take_succ_eq_append xs m (by omega)]
      have hnotmem : xs[m] ∉ xs.take m := by
        intro hmem
        have ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
        rw [List.length_take_of_le (by omega)] at hi
        rw [List.getElem_take] at heq
        have h1 := (List.pairwise_iff_getElem.mp hnd) i m (by omega) (by omega) hi
        exact h1 heq
      have hnotmem_sr : xs[m] ∉ selPrefix xs pm m ++ remPrefix xs pm m := by
        rw [hmem_m]; exact hnotmem
      have hlt : (pm / 2 ^ m) % 2 < 2 := Nat.mod_lt _ (by decide)
      by_cases h1 : (pm / 2 ^ m) % 2 = 1
      · simp only [h1, ↓reduceIte]
        have hnd' : (selPrefix xs pm m ++ [xs[m]] ++ remPrefix xs pm m).Nodup := by
          rw [List.nodup_append] at hnd_m ⊢
          refine ⟨List.nodup_append.mpr ⟨hnd_m.1, List.nodup_singleton _, fun a ha b hb => by
            simp at hb; subst hb; intro heq; subst heq; exact hnotmem_sr (List.mem_append_left _ ha)⟩, hnd_m.2.1, ?_⟩
          intro a ha b hb
          rcases List.mem_append.mp ha with ha1 | ha2
          · exact hnd_m.2.2 a ha1 b hb
          · simp at ha2; subst ha2; intro heq; subst heq; exact hnotmem_sr (List.mem_append_right _ hb)
        refine ⟨hnd', fun c => ?_⟩
        simp only [List.mem_append, List.mem_singleton]
        have hm' := hmem_m c; simp only [List.mem_append] at hm'; tauto
      · have h0 : (pm / 2 ^ m) % 2 = 0 := by omega
        simp only [h0, ↓reduceIte]
        have hnd' : (selPrefix xs pm m ++ (remPrefix xs pm m ++ [xs[m]])).Nodup := by
          rw [← List.append_assoc, List.nodup_append]
          exact ⟨hnd_m, List.nodup_singleton _, fun a ha b hb => by
            simp at hb; subst hb; intro heq; subst heq; exact hnotmem_sr ha⟩
        refine ⟨hnd', fun c => ?_⟩
        simp only [List.mem_append, List.mem_singleton]
        have hm' := hmem_m c; simp only [List.mem_append] at hm'; tauto
  have hfull := haux xs.length (Nat.le_refl _)
  unfold selPrefix remPrefix at hfull
  rw [List.take_length] at hfull
  exact hfull

private theorem rust_buckets_loop0_spec (pm0 : Std.U64) (hpop : maskPopcount pm0.val 64 = 23) :
    coding.wots_mt_buckets_loop0 pm0 (Array.repeat 42#usize 0#u8) 0#usize 0#usize ⦃ a1 =>
      let rem := (BlincsSpec.partitionByMask (List.range 64) pm0.val).2
      rem.length = 41 ∧
      ∀ t (ht : t < 41), (a1.val[t]'(by have h : a1.val.length = 42 := a1.property; omega)).val = rem.getD t 0 ⦄ := by
  unfold coding.wots_mt_buckets_loop0
  have hmax := usize_max_ge
  have hfull_len : (remPrefix (List.range 64) pm0.val 64).length = 41 := by
    have ⟨hs, hsum⟩ := sel_rem_lengths (List.range 64) pm0.val 64 (by simp)
    rw [hpop] at hs; omega
  apply loop.spec_decr_nat
    (inv := fun p => p.2.2.val ≤ 64 ∧
      p.2.1.val = (remPrefix (List.range 64) pm0.val p.2.2.val).length ∧
      ∀ t, t < p.2.1.val → (p.1.val.getD t 0#u8).val = (remPrefix (List.range 64) pm0.val p.2.2.val).getD t 0)
    (measure := fun p => 64 - p.2.2.val)
  · intro ⟨a1, n1, i⟩ ⟨hi, hn1, hinv⟩
    dsimp only at hi hn1 hinv
    unfold coding.wots_mt_buckets_loop0.body
    by_cases hlt : i < 64#usize
    · simp only [hlt, ↓reduceIte]; have hiv : i.val < 64 := hlt
      have hn1_le41 : n1.val ≤ 41 := by
        rw [hn1, ← hfull_len]; exact rem_len_mono (List.range 64) pm0.val i.val 64 hi (by simp)
      step as ⟨i1, _, hi1_bv⟩; step as ⟨i2, _, hi2_bv⟩
      have hi2_val : i2.val = (pm0.val / 2 ^ i.val) % 2 := by
        have h1 := congrArg BitVec.toNat hi1_bv; rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h1
        have h2 := congrArg BitVec.toNat hi2_bv
        rw [BitVec.toNat_and, show (1#u64).bv.toNat = 1 by decide, Nat.and_one_is_mod, h1] at h2; exact h2
      have hkeep_wp : (if i2 = 0#u64 then ok 1#usize else ok 0#usize) ⦃ k => k.val = if (pm0.val / 2 ^ i.val) % 2 = 0 then 1 else 0 ⦄ := by
        by_cases hz : i2 = 0#u64
        · rw [ite_eq_left_iff.mpr (fun h => absurd hz h)]; apply wp_ok
          have h0 : (pm0.val / 2 ^ i.val) % 2 = 0 := by rw [← hi2_val, hz]; rfl
          simp [h0]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hz)]; apply wp_ok
          have hne : (pm0.val / 2 ^ i.val) % 2 ≠ 0 := fun h0 => hz (UScalar.eq_of_val_eq (by rw [hi2_val, h0]; rfl))
          simp [hne]
      step with hkeep_wp as ⟨keep, hkeep⟩
      have hkeep_le : keep.val ≤ 1 := by by_cases h0 : (pm0.val / 2 ^ i.val) % 2 = 0 <;> simp [h0] at hkeep <;> omega
      step as ⟨i3, hi3⟩
      have hi3v : i3.val = i.val := by rw [hi3, UScalar.cast_val_eq]; change i.val % 2 ^ 8 = _; exact Nat.mod_eq_of_lt (by omega)
      step as ⟨a, ha⟩; step as ⟨n11, hn11⟩; step as ⟨i4, hi4⟩
      have ha_len : a.val.length = 42 := a.property
      have ha1_len : a1.val.length = 42 := a1.property
      have hlen64 : (List.range 64).length = 64 := List.length_range
      have hrem_step := remPrefix_succ (List.range 64) pm0.val i.val (by omega)
      have hget_i : (List.range 64)[i.val]'(by simp; omega) = i.val := List.getElem_range (by omega)
      rw [hget_i] at hrem_step
      refine ⟨by omega, ?_, ?_, by omega⟩
      · rw [hi4, hrem_step, hn11, hn1, hkeep]
        by_cases h0 : (pm0.val / 2 ^ i.val) % 2 = 0 <;> simp [h0]
      · intro t ht
        rw [hi4, hrem_step, ha]
        have hset_len : (a1.set n1 i3).val.length = 42 := (a1.set n1 i3).property
        by_cases h0 : (pm0.val / 2 ^ i.val) % 2 = 0
        · simp only [h0, ↓reduceIte] at hkeep ⊢
          rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by simp; omega)]
          by_cases hteq : t = n1.val
          · subst hteq; rw [array_set_get_self, hi3v]
            rw [List.getElem_append_right (by omega)]; simp [hn1]
          · rw [array_set_get_ne _ _ _ _ _ (by omega), List.getElem_append_left (by omega)]
            have hprev := hinv t (by omega)
            rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hprev
            exact hprev
        · simp only [h0, ↓reduceIte] at hkeep ⊢
          rw [List.getD_eq_getElem _ _ (by omega), array_set_get_ne _ _ _ _ _ (by omega)]
          have hprev := hinv t (by omega)
          rw [List.getD_eq_getElem _ _ (by omega)] at hprev
          exact hprev
    · simp only [hlt, ↓reduceIte]; apply wp_ok; dsimp only
      have hi64 : i.val = 64 := by have : ¬ (i.val < 64) := hlt; omega
      have heq_rem : remPrefix (List.range 64) pm0.val 64 = (BlincsSpec.partitionByMask (List.range 64) pm0.val).2 := by
        unfold remPrefix BlincsSpec.partitionByMask; dsimp only
        have ht64 : (List.range 64).take 64 = List.range 64 := by
          have := @List.take_length Nat (List.range 64)
          rwa [List.length_range] at this
        rw [ht64]
      rw [hi64, heq_rem] at hn1 hinv
      refine ⟨by rw [← heq_rem]; exact hfull_len, fun t ht => ?_⟩
      have hlen42 : a1.val.length = 42 := a1.property
      have hprev := hinv t (by rw [hn1, ← heq_rem, hfull_len]; exact ht)
      rw [List.getD_eq_getElem _ _ (by omega)] at hprev
      exact hprev
  · exact ⟨Nat.zero_le _, by simp [remPrefix], fun t ht => by change t < 0 at ht; omega⟩

private theorem rust_buckets_split_step {α : Type} {N_in N_sel N_rem : Std.Usize}
    (pm : Std.U64) (xs : List Nat) (a_in : Array Std.U8 N_in) (a_rem : Array Std.U8 N_rem) (a_sel : Array Std.U8 N_sel)
    (n_in sel_tot rem_tot : Nat)
    (hxs_len : xs.length = n_in) (hin_le : n_in ≤ N_in.val)
    (ha_in : ∀ t (ht : t < n_in), (a_in.val[t]'(by have h : a_in.val.length = N_in.val := a_in.property; omega)).val = xs.getD t 0)
    (hpop : maskPopcount pm.val n_in = sel_tot) (hrem_tot : n_in - sel_tot = rem_tot)
    (hsel_cap : sel_tot < N_sel.val) (hrem_cap : rem_tot < N_rem.val) (hn_lt64 : n_in < 64)
    (p_sel p_rem idx : Std.Usize) (hidx : idx.val < n_in)
    (hp_sel : p_sel.val = (selPrefix xs pm.val idx.val).length)
    (hp_rem : p_rem.val = (remPrefix xs pm.val idx.val).length)
    (hinv_sel : ∀ t, t < p_sel.val → (a_sel.val.getD t 0#u8).val = (selPrefix xs pm.val idx.val).getD t 0)
    (hinv_rem : ∀ t, t < p_rem.val → (a_rem.val.getD t 0#u8).val = (remPrefix xs pm.val idx.val).getD t 0)
    (mk : Array Std.U8 N_sel → Array Std.U8 N_rem → Std.Usize → Std.Usize → Std.Usize → α)
    (P : α → Prop)
    (hP : ∀ a_sel' a_rem' p_sel' p_rem' idx',
      idx'.val = idx.val + 1 →
      p_sel'.val = (selPrefix xs pm.val (idx.val + 1)).length →
      p_rem'.val = (remPrefix xs pm.val (idx.val + 1)).length →
      (∀ t, t < p_sel'.val → (a_sel'.val.getD t 0#u8).val = (selPrefix xs pm.val (idx.val + 1)).getD t 0) →
      (∀ t, t < p_rem'.val → (a_rem'.val.getD t 0#u8).val = (remPrefix xs pm.val (idx.val + 1)).getD t 0) →
      P (mk a_sel' a_rem' p_sel' p_rem' idx')) :
    (do
      let ch ← Array.index_usize a_in idx
      let i ← pm >>> idx
      let i1 ← lift (i &&& 1#u64)
      let bit ← if i1 != 0#u64 then ok 1#usize else ok 0#usize
      let a_sel' ← Array.update a_sel p_sel ch
      let p_sel' ← p_sel + bit
      let a_rem' ← Array.update a_rem p_rem ch
      let i2 ← 1#usize - bit
      let p_rem' ← p_rem + i2
      let idx' ← idx + 1#usize
      ok (mk a_sel' a_rem' p_sel' p_rem' idx')) ⦃ P ⦄ := by
  have hmax := usize_max_ge
  have hps_le : p_sel.val ≤ sel_tot := by
    rw [hp_sel]; have ⟨hs, _⟩ := sel_rem_lengths xs pm.val idx.val (by omega)
    rw [hs, ← hpop]; exact maskPopcount_mono pm.val idx.val n_in (by omega)
  have hpr_le : p_rem.val ≤ rem_tot := by
    rw [hp_rem]
    have h1 := rem_len_mono xs pm.val idx.val n_in (by omega) (by omega)
    have ⟨hs, hsum⟩ := sel_rem_lengths xs pm.val n_in (by omega)
    omega
  have ha_in_len : a_in.val.length = N_in.val := a_in.property
  have ha_sel_len : a_sel.val.length = N_sel.val := a_sel.property
  have ha_rem_len : a_rem.val.length = N_rem.val := a_rem.property
  step as ⟨ch, hch⟩
  step as ⟨i, _, hi_bv⟩; step as ⟨i1, _, hi1_bv⟩
  have hi1_val : i1.val = (pm.val / 2 ^ idx.val) % 2 := by
    have h1 := congrArg BitVec.toNat hi_bv; rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h1
    have h2 := congrArg BitVec.toNat hi1_bv
    rw [BitVec.toNat_and, show (1#u64).bv.toNat = 1 by decide, Nat.and_one_is_mod, h1] at h2; exact h2
  have hbit_wp : (if i1 != 0#u64 then ok 1#usize else ok 0#usize) ⦃ bit => bit.val = if (pm.val / 2 ^ idx.val) % 2 = 1 then 1 else 0 ⦄ := by
    have hlt2 : (pm.val / 2 ^ idx.val) % 2 < 2 := Nat.mod_lt _ (by decide)
    by_cases hnz : (i1 != 0#u64) = true
    · rw [ite_eq_left_iff.mpr (fun h => absurd hnz h)]; apply wp_ok
      have hne : i1 ≠ 0#u64 := by intro heq; simp [heq] at hnz
      have h1 : (pm.val / 2 ^ idx.val) % 2 = 1 := by
        by_contra h0; exact hne (UScalar.eq_of_val_eq (by rw [hi1_val]; change _ = 0; omega))
      simp [h1]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hnz)]; apply wp_ok
      have heq : i1 = 0#u64 := by by_contra hne; simp [bne_iff_ne, hne] at hnz
      have h0 : (pm.val / 2 ^ idx.val) % 2 = 0 := by rw [← hi1_val, heq]; rfl
      simp [h0]
  step with hbit_wp as ⟨bit, hbit⟩
  have hps_lt_cap : p_sel.val < N_sel.val := by omega
  have hpr_lt_cap : p_rem.val < N_rem.val := by omega
  have hbit_le1 : bit.val ≤ 1 := by by_cases h1 : (pm.val / 2 ^ idx.val) % 2 = 1 <;> simp [h1] at hbit <;> omega
  step as ⟨a_sel', ha_sel'⟩; step as ⟨p_sel', hp_sel'⟩
  step as ⟨a_rem', ha_rem'⟩; step as ⟨i2, hi2⟩; step as ⟨p_rem', hp_rem'⟩; step as ⟨idx', hidx'⟩
  have ha_sel'_len : a_sel'.val.length = N_sel.val := a_sel'.property
  have ha_rem'_len : a_rem'.val.length = N_rem.val := a_rem'.property
  have hch_val : ch.val = xs[idx.val]'(by omega) := by
    rw [hch, ha_in idx.val hidx, List.getD_eq_getElem _ _ (by omega)]
  have hsel_s := selPrefix_succ xs pm.val idx.val (by omega)
  have hrem_s := remPrefix_succ xs pm.val idx.val (by omega)
  have hlt2 : (pm.val / 2 ^ idx.val) % 2 < 2 := Nat.mod_lt _ (by decide)
  apply hP a_sel' a_rem' p_sel' p_rem' idx' hidx'
  · rw [hsel_s, hp_sel', hp_sel, hbit]; by_cases h1 : (pm.val / 2 ^ idx.val) % 2 = 1 <;> simp [h1]
  · rw [hrem_s, hp_rem', hi2, hp_rem, hbit]; by_cases h1 : (pm.val / 2 ^ idx.val) % 2 = 1
    · simp [h1]
    · have h0 : (pm.val / 2 ^ idx.val) % 2 = 0 := by omega
      simp [h0]
  · intro t ht; rw [hsel_s, ha_sel']
    have hset_len : (a_sel.set p_sel ch).val.length = N_sel.val := (a_sel.set p_sel ch).property
    by_cases h1 : (pm.val / 2 ^ idx.val) % 2 = 1
    · simp only [h1, ↓reduceIte] at hbit ⊢
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by simp; omega)]
      by_cases hteq : t = p_sel.val
      · subst hteq; rw [array_set_get_self, hch_val, List.getElem_append_right (by omega)]; simp [hp_sel]
      · rw [array_set_get_ne _ _ _ _ _ (by omega), List.getElem_append_left (by omega)]
        have hprev := hinv_sel t (by omega)
        rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hprev
        exact hprev
    · simp only [h1, ↓reduceIte] at hbit ⊢
      rw [List.getD_eq_getElem _ _ (by omega), array_set_get_ne _ _ _ _ _ (by omega)]
      have hprev := hinv_sel t (by omega)
      rw [List.getD_eq_getElem _ _ (by omega)] at hprev; exact hprev
  · intro t ht; rw [hrem_s, ha_rem']
    have hset_len : (a_rem.set p_rem ch).val.length = N_rem.val := (a_rem.set p_rem ch).property
    by_cases h0 : (pm.val / 2 ^ idx.val) % 2 = 0
    · have h1 : (pm.val / 2 ^ idx.val) % 2 ≠ 1 := by omega
      have hbit0 : bit.val = 0 := by rw [hbit, ite_eq_right_iff.mpr (fun h => absurd h h1)]
      simp only [h0, ↓reduceIte]
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by simp; omega)]
      by_cases hteq : t = p_rem.val
      · subst hteq; rw [array_set_get_self, hch_val, List.getElem_append_right (by omega)]; simp [hp_rem]
      · rw [array_set_get_ne _ _ _ _ _ (by omega), List.getElem_append_left (by omega)]
        have hprev := hinv_rem t (by omega)
        rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hprev
        exact hprev
    · have h1 : (pm.val / 2 ^ idx.val) % 2 = 1 := by omega
      have hbit1 : bit.val = 1 := by rw [hbit, ite_eq_left_iff.mpr (fun h => absurd h1 h)]
      simp only [h0, ↓reduceIte]
      rw [List.getD_eq_getElem _ _ (by omega), array_set_get_ne _ _ _ _ _ (by omega)]
      have hprev := hinv_rem t (by omega)
      rw [List.getD_eq_getElem _ _ (by omega)] at hprev; exact hprev

private theorem rust_buckets_loop1_spec (pm1 : Std.U64) (a1_xs : List Nat) (a1 : Array Std.U8 42#usize)
    (hxs : a1_xs.length = 41)
    (ha1 : ∀ t (ht : t < 41), (a1.val[t]'(by have h : a1.val.length = 42 := a1.property; omega)).val = a1_xs.getD t 0)
    (hpop : maskPopcount pm1.val 41 = 14) :
    coding.wots_mt_buckets_loop1 pm1 a1 (Array.repeat 28#usize 0#u8) (Array.repeat 15#usize 0#u8) 0#usize 0#usize 0#usize ⦃ p =>
      let (b1_s, a2_s) := BlincsSpec.partitionByMask a1_xs pm1.val
      b1_s.length = 14 ∧ a2_s.length = 27 ∧
      (∀ t (ht : t < 14), (p.2.val[t]'(by have h : p.2.val.length = 15 := p.2.property; omega)).val = b1_s.getD t 0) ∧
      (∀ t (ht : t < 27), (p.1.val[t]'(by have h : p.1.val.length = 28 := p.1.property; omega)).val = a2_s.getD t 0) ⦄ := by
  unfold coding.wots_mt_buckets_loop1
  have ⟨hs41, hsum41⟩ := sel_rem_lengths a1_xs pm1.val 41 (by omega)
  rw [hpop] at hs41
  apply loop.spec_decr_nat
    (inv := fun p => p.2.2.2.2.val ≤ 41 ∧
      p.2.2.1.val = (selPrefix a1_xs pm1.val p.2.2.2.2.val).length ∧
      p.2.2.2.1.val = (remPrefix a1_xs pm1.val p.2.2.2.2.val).length ∧
      (∀ t, t < p.2.2.1.val → (p.2.1.val.getD t 0#u8).val = (selPrefix a1_xs pm1.val p.2.2.2.2.val).getD t 0) ∧
      (∀ t, t < p.2.2.2.1.val → (p.1.val.getD t 0#u8).val = (remPrefix a1_xs pm1.val p.2.2.2.2.val).getD t 0))
    (measure := fun p => 41 - p.2.2.2.2.val)
  · intro ⟨a2, b1, p1, n2, j⟩ ⟨hj, hp1, hn2, hinv_s, hinv_r⟩
    dsimp only at hj hp1 hn2 hinv_s hinv_r
    unfold coding.wots_mt_buckets_loop1.body
    by_cases hlt : j < 41#usize
    · simp only [hlt, ↓reduceIte]; have hjv : j.val < 41 := hlt
      exact rust_buckets_split_step pm1 a1_xs a1 a2 b1 41 14 27 hxs (by decide) ha1 hpop (by decide) (by decide) (by decide) (by decide)
        p1 n2 j hjv hp1 hn2 hinv_s hinv_r
        (fun b1' a2' p1' n2' j' => ControlFlow.cont (a2', b1', p1', n2', j')) _
        (fun b1' a2' p1' n2' j' hj' hp1' hn2' hs' hr' => by
          dsimp only; rw [hj']
          exact ⟨⟨by omega, hp1', hn2', hs', hr'⟩, by omega⟩)
    · simp only [hlt, ↓reduceIte]; apply wp_ok; dsimp only
      have hj41 : j.val = 41 := by have : ¬ (j.val < 41) := hlt; omega
      have hsel_eq : selPrefix a1_xs pm1.val 41 = (BlincsSpec.partitionByMask a1_xs pm1.val).1 := by
        unfold selPrefix BlincsSpec.partitionByMask; dsimp only; conv_lhs => rw [← hxs, List.take_length]
      have hrem_eq : remPrefix a1_xs pm1.val 41 = (BlincsSpec.partitionByMask a1_xs pm1.val).2 := by
        unfold remPrefix BlincsSpec.partitionByMask; dsimp only; conv_lhs => rw [← hxs, List.take_length]
      rw [hj41] at hp1 hn2 hinv_s hinv_r
      rw [hsel_eq] at hp1 hinv_s; rw [hrem_eq] at hn2 hinv_r
      have hb1_len : b1.val.length = 15 := b1.property
      have ha2_len : a2.val.length = 28 := a2.property
      refine ⟨by rw [← hsel_eq]; exact hs41, by rw [← hrem_eq]; omega, fun t ht => ?_, fun t ht => ?_⟩
      · have h := hinv_s t (by rw [hp1, ← hsel_eq, hs41]; exact ht)
        rw [List.getD_eq_getElem _ _ (by omega)] at h; exact h
      · have h := hinv_r t (by rw [hn2, ← hrem_eq]; omega)
        rw [List.getD_eq_getElem _ _ (by omega)] at h; exact h
  · exact ⟨Nat.zero_le _, by simp [selPrefix], by simp [remPrefix],
      fun t ht => by change t < 0 at ht; omega, fun t ht => by change t < 0 at ht; omega⟩

private theorem rust_buckets_loop2_spec (pm2 : Std.U64) (a2_xs : List Nat) (a2 : Array Std.U8 28#usize)
    (hxs : a2_xs.length = 27)
    (ha2 : ∀ t (ht : t < 27), (a2.val[t]'(by have h : a2.val.length = 28 := a2.property; omega)).val = a2_xs.getD t 0)
    (hpop : maskPopcount pm2.val 27 = 12) :
    coding.wots_mt_buckets_loop2 pm2 a2 (Array.repeat 16#usize 0#u8) (Array.repeat 13#usize 0#u8) 0#usize 0#usize 0#usize ⦃ p =>
      let (b2_s, a3_s) := BlincsSpec.partitionByMask a2_xs pm2.val
      b2_s.length = 12 ∧ a3_s.length = 15 ∧
      (∀ t (ht : t < 12), (p.2.val[t]'(by have h : p.2.val.length = 13 := p.2.property; omega)).val = b2_s.getD t 0) ∧
      (∀ t (ht : t < 15), (p.1.val[t]'(by have h : p.1.val.length = 16 := p.1.property; omega)).val = a3_s.getD t 0) ⦄ := by
  unfold coding.wots_mt_buckets_loop2
  have ⟨hs27, hsum27⟩ := sel_rem_lengths a2_xs pm2.val 27 (by omega)
  rw [hpop] at hs27
  apply loop.spec_decr_nat
    (inv := fun p => p.2.2.2.2.val ≤ 27 ∧
      p.2.2.1.val = (selPrefix a2_xs pm2.val p.2.2.2.2.val).length ∧
      p.2.2.2.1.val = (remPrefix a2_xs pm2.val p.2.2.2.2.val).length ∧
      (∀ t, t < p.2.2.1.val → (p.2.1.val.getD t 0#u8).val = (selPrefix a2_xs pm2.val p.2.2.2.2.val).getD t 0) ∧
      (∀ t, t < p.2.2.2.1.val → (p.1.val.getD t 0#u8).val = (remPrefix a2_xs pm2.val p.2.2.2.2.val).getD t 0))
    (measure := fun p => 27 - p.2.2.2.2.val)
  · intro ⟨a3, b2, p2, n3, k⟩ ⟨hk, hp2, hn3, hinv_s, hinv_r⟩
    dsimp only at hk hp2 hn3 hinv_s hinv_r
    unfold coding.wots_mt_buckets_loop2.body
    by_cases hlt : k < 27#usize
    · simp only [hlt, ↓reduceIte]; have hkv : k.val < 27 := hlt
      exact rust_buckets_split_step pm2 a2_xs a2 a3 b2 27 12 15 hxs (by decide) ha2 hpop (by decide) (by decide) (by decide) (by decide)
        p2 n3 k hkv hp2 hn3 hinv_s hinv_r
        (fun b2' a3' p2' n3' k' => ControlFlow.cont (a3', b2', p2', n3', k')) _
        (fun b2' a3' p2' n3' k' hk' hp2' hn3' hs' hr' => by
          dsimp only; rw [hk']
          exact ⟨⟨by omega, hp2', hn3', hs', hr'⟩, by omega⟩)
    · simp only [hlt, ↓reduceIte]; apply wp_ok; dsimp only
      have hk27 : k.val = 27 := by have : ¬ (k.val < 27) := hlt; omega
      have hsel_eq : selPrefix a2_xs pm2.val 27 = (BlincsSpec.partitionByMask a2_xs pm2.val).1 := by
        unfold selPrefix BlincsSpec.partitionByMask; dsimp only; conv_lhs => rw [← hxs, List.take_length]
      have hrem_eq : remPrefix a2_xs pm2.val 27 = (BlincsSpec.partitionByMask a2_xs pm2.val).2 := by
        unfold remPrefix BlincsSpec.partitionByMask; dsimp only; conv_lhs => rw [← hxs, List.take_length]
      rw [hk27] at hp2 hn3 hinv_s hinv_r
      rw [hsel_eq] at hp2 hinv_s; rw [hrem_eq] at hn3 hinv_r
      have hb2_len : b2.val.length = 13 := b2.property
      have ha3_len : a3.val.length = 16 := a3.property
      refine ⟨by rw [← hsel_eq]; exact hs27, by rw [← hrem_eq]; omega, fun t ht => ?_, fun t ht => ?_⟩
      · have h := hinv_s t (by rw [hp2, ← hsel_eq, hs27]; exact ht)
        rw [List.getD_eq_getElem _ _ (by omega)] at h; exact h
      · have h := hinv_r t (by rw [hn3, ← hrem_eq]; omega)
        rw [List.getD_eq_getElem _ _ (by omega)] at h; exact h
  · exact ⟨Nat.zero_le _, by simp [selPrefix], by simp [remPrefix],
      fun t ht => by change t < 0 at ht; omega, fun t ht => by change t < 0 at ht; omega⟩

private theorem rust_buckets_loop3_spec (pm3 : Std.U64) (a3_xs : List Nat) (a3 : Array Std.U8 16#usize)
    (hxs : a3_xs.length = 15)
    (ha3 : ∀ t (ht : t < 15), (a3.val[t]'(by have h : a3.val.length = 16 := a3.property; omega)).val = a3_xs.getD t 0)
    (hpop : maskPopcount pm3.val 15 = 9) :
    coding.wots_mt_buckets_loop3 pm3 a3 (Array.repeat 10#usize 0#u8) (Array.repeat 7#usize 0#u8) 0#usize 0#usize 0#usize ⦃ p =>
      let (b3_s, b4_s) := BlincsSpec.partitionByMask a3_xs pm3.val
      b3_s.length = 9 ∧ b4_s.length = 6 ∧
      (∀ t (ht : t < 9), (p.1.val[t]'(by have h : p.1.val.length = 10 := p.1.property; omega)).val = b3_s.getD t 0) ∧
      (∀ t (ht : t < 6), (p.2.val[t]'(by have h : p.2.val.length = 7 := p.2.property; omega)).val = b4_s.getD t 0) ⦄ := by
  unfold coding.wots_mt_buckets_loop3
  have ⟨hs15, hsum15⟩ := sel_rem_lengths a3_xs pm3.val 15 (by omega)
  rw [hpop] at hs15
  apply loop.spec_decr_nat
    (inv := fun p => p.2.2.2.2.val ≤ 15 ∧
      p.2.2.1.val = (selPrefix a3_xs pm3.val p.2.2.2.2.val).length ∧
      p.2.2.2.1.val = (remPrefix a3_xs pm3.val p.2.2.2.2.val).length ∧
      (∀ t, t < p.2.2.1.val → (p.1.val.getD t 0#u8).val = (selPrefix a3_xs pm3.val p.2.2.2.2.val).getD t 0) ∧
      (∀ t, t < p.2.2.2.1.val → (p.2.1.val.getD t 0#u8).val = (remPrefix a3_xs pm3.val p.2.2.2.2.val).getD t 0))
    (measure := fun p => 15 - p.2.2.2.2.val)
  · intro ⟨b3, b4, p3, p4, m⟩ ⟨hm, hp3, hp4, hinv_s, hinv_r⟩
    dsimp only at hm hp3 hp4 hinv_s hinv_r
    unfold coding.wots_mt_buckets_loop3.body
    by_cases hlt : m < 15#usize
    · simp only [hlt, ↓reduceIte]; have hmv : m.val < 15 := hlt
      exact rust_buckets_split_step pm3 a3_xs a3 b4 b3 15 9 6 hxs (by decide) ha3 hpop (by decide) (by decide) (by decide) (by decide)
        p3 p4 m hmv hp3 hp4 hinv_s hinv_r
        (fun b3' b4' p3' p4' m' => ControlFlow.cont (b3', b4', p3', p4', m')) _
        (fun b3' b4' p3' p4' m' hm' hp3' hp4' hs' hr' => by
          dsimp only; rw [hm']
          exact ⟨⟨by omega, hp3', hp4', hs', hr'⟩, by omega⟩)
    · simp only [hlt, ↓reduceIte]; apply wp_ok; dsimp only
      have hm15 : m.val = 15 := by have : ¬ (m.val < 15) := hlt; omega
      have hsel_eq : selPrefix a3_xs pm3.val 15 = (BlincsSpec.partitionByMask a3_xs pm3.val).1 := by
        unfold selPrefix BlincsSpec.partitionByMask; dsimp only; conv_lhs => rw [← hxs, List.take_length]
      have hrem_eq : remPrefix a3_xs pm3.val 15 = (BlincsSpec.partitionByMask a3_xs pm3.val).2 := by
        unfold remPrefix BlincsSpec.partitionByMask; dsimp only; conv_lhs => rw [← hxs, List.take_length]
      rw [hm15] at hp3 hp4 hinv_s hinv_r
      rw [hsel_eq] at hp3 hinv_s; rw [hrem_eq] at hp4 hinv_r
      have hb3_len : b3.val.length = 10 := b3.property
      have hb4_len : b4.val.length = 7 := b4.property
      refine ⟨by rw [← hsel_eq]; exact hs15, by rw [← hrem_eq]; omega, fun t ht => ?_, fun t ht => ?_⟩
      · have h := hinv_s t (by rw [hp3, ← hsel_eq, hs15]; exact ht)
        rw [List.getD_eq_getElem _ _ (by omega)] at h; exact h
      · have h := hinv_r t (by rw [hp4, ← hrem_eq]; omega)
        rw [List.getD_eq_getElem _ _ (by omega)] at h; exact h
  · exact ⟨Nat.zero_le _, by simp [selPrefix], by simp [remPrefix],
      fun t ht => by change t < 0 at ht; omega, fun t ht => by change t < 0 at ht; omega⟩

private theorem array_make_map_eq {N : Std.Usize} (xs : List Std.U8) (hlen : xs.length = N.val) (ys : List Nat)
    (hylen : ys.length = N.val) (hget : ∀ k (hk : k < N.val), (xs[k]'(by omega)).val = ys.getD k 0) :
    (Array.make N xs hlen).val.map (fun b => b.val) = ys := by
  have hval : (Array.make N xs hlen).val = xs := by simp [Array.make]
  rw [hval]
  apply List.ext_getElem
  · simp [hlen, hylen]
  · intro k h1 h2
    have hk : k < N.val := by simp [hlen] at h1; exact h1
    simp only [List.getElem_map]
    rw [hget k hk, List.getD_eq_getElem _ _ (by omega)]

private theorem wots_buckets_nodup_lt (pm0 pm1 pm2 pm3 : Nat) :
    let a1_s := (BlincsSpec.partitionByMask (List.range 64) pm0).2
    let b1_s := (BlincsSpec.partitionByMask a1_s pm1).1
    let a2_s := (BlincsSpec.partitionByMask a1_s pm1).2
    let b2_s := (BlincsSpec.partitionByMask a2_s pm2).1
    let a3_s := (BlincsSpec.partitionByMask a2_s pm2).2
    let b3_s := (BlincsSpec.partitionByMask a3_s pm3).1
    let b4_s := (BlincsSpec.partitionByMask a3_s pm3).2
    (b4_s ++ b3_s ++ b2_s ++ b1_s).Nodup ∧ (∀ c ∈ b4_s ++ b3_s ++ b2_s ++ b1_s, c < 64) := by
  dsimp only
  set a1_s := (BlincsSpec.partitionByMask (List.range 64) pm0).2
  set b1_s := (BlincsSpec.partitionByMask a1_s pm1).1
  set a2_s := (BlincsSpec.partitionByMask a1_s pm1).2
  set b2_s := (BlincsSpec.partitionByMask a2_s pm2).1
  set a3_s := (BlincsSpec.partitionByMask a2_s pm2).2
  set b3_s := (BlincsSpec.partitionByMask a3_s pm3).1
  set b4_s := (BlincsSpec.partitionByMask a3_s pm3).2
  have ⟨hnd0, hmem0⟩ := partitionByMask_mem_nodup (List.range 64) pm0 List.nodup_range
  have hnd_a1 : a1_s.Nodup := (List.nodup_append.mp hnd0).2.1
  have ⟨hnd1, hmem1⟩ := partitionByMask_mem_nodup a1_s pm1 hnd_a1
  have hnd_a2 : a2_s.Nodup := (List.nodup_append.mp hnd1).2.1
  have ⟨hnd2, hmem2⟩ := partitionByMask_mem_nodup a2_s pm2 hnd_a2
  have hnd_a3 : a3_s.Nodup := (List.nodup_append.mp hnd2).2.1
  have ⟨hnd3, hmem3⟩ := partitionByMask_mem_nodup a3_s pm3 hnd_a3
  have hmem_a3 : ∀ c, c ∈ b4_s ++ b3_s ↔ c ∈ a3_s := fun c => by
    have h := hmem3 c; simp only [List.mem_append] at h ⊢
    exact ⟨fun hc => h.mp (hc.elim Or.inr Or.inl), fun hc => (h.mpr hc).elim Or.inr Or.inl⟩
  have hmem_a2 : ∀ c, c ∈ b4_s ++ b3_s ++ b2_s ↔ c ∈ a2_s := fun c => by
    have h := hmem2 c; have h3 := hmem_a3 c; simp only [List.mem_append] at h h3 ⊢
    exact ⟨fun hc => h.mp (hc.elim (fun h43 => Or.inr (h3.mp h43)) Or.inl),
           fun hc => (h.mpr hc).elim Or.inr (fun h3' => Or.inl (h3.mpr h3'))⟩
  have hmem_a1 : ∀ c, c ∈ b4_s ++ b3_s ++ b2_s ++ b1_s ↔ c ∈ a1_s := fun c => by
    have h := hmem1 c; have h2 := hmem_a2 c; simp only [List.mem_append] at h h2 ⊢
    exact ⟨fun hc => h.mp (hc.elim (fun h432 => Or.inr (h2.mp h432)) Or.inl),
           fun hc => (h.mpr hc).elim Or.inr (fun h2' => Or.inl (h2.mpr h2'))⟩
  have hnd_43 : (b4_s ++ b3_s).Nodup := by
    have ⟨hs, hr, hd⟩ := List.nodup_append.mp hnd3
    exact List.nodup_append.mpr ⟨hr, hs, fun a ha b hb => Ne.symm (hd b hb a ha)⟩
  have hnd_432 : (b4_s ++ b3_s ++ b2_s).Nodup := by
    have ⟨hs, _, hd⟩ := List.nodup_append.mp hnd2
    exact List.nodup_append.mpr ⟨hnd_43, hs, fun a ha b hb => Ne.symm (hd b hb a ((hmem_a3 a).mp ha))⟩
  have hnd_all : (b4_s ++ b3_s ++ b2_s ++ b1_s).Nodup := by
    have ⟨hs, _, hd⟩ := List.nodup_append.mp hnd1
    exact List.nodup_append.mpr ⟨hnd_432, hs, fun a ha b hb => Ne.symm (hd b hb a ((hmem_a2 a).mp ha))⟩
  have hlt_all : ∀ c ∈ b4_s ++ b3_s ++ b2_s ++ b1_s, c < 64 := fun c hc => by
    have ha1 := (hmem_a1 c).mp hc
    have hr := (hmem0 c).mp (List.mem_append_right _ ha1)
    exact List.mem_range.mp hr
  exact ⟨hnd_all, hlt_all⟩

@[step]
theorem rust_wots_mt_buckets_spec (digest : Array Std.U8 16#usize) :
    coding.wots_mt_buckets digest ⦃ res =>
      let (b4, b3, b2, b1) := res
      let (s4, s3, s2, s1) := BlincsSpec.wotsBucketsSpec (bytesToList digest)
      b4.val.map (fun b => b.val) = s4 ∧
      b3.val.map (fun b => b.val) = s3 ∧
      b2.val.map (fun b => b.val) = s2 ∧
      b1.val.map (fun b => b.val) = s1 ∧
      (s4 ++ s3 ++ s2 ++ s1).Nodup ∧
      (∀ c ∈ s4 ++ s3 ++ s2 ++ s1, c < 64) ⦄ := by
  unfold coding.wots_mt_buckets BlincsSpec.wotsBucketsSpec
  step with rust_wots_mt_unrank_masks_spec digest as ⟨pm0, pm1, pm2, pm3, hpm0, hpm1, hpm2, hpm3, hpop0, hpop1, hpop2, hpop3⟩
  step with rust_buckets_loop0_spec pm0 hpop0 as ⟨a1, ha1_len, ha1_eq⟩
  step with rust_buckets_loop1_spec pm1 (BlincsSpec.partitionByMask (List.range 64) pm0.val).2 a1 ha1_len ha1_eq hpop1
    as ⟨a2, b1, h1⟩
  have hb1_len := h1.1; have ha2_len := h1.2.1; have hb1_eq := h1.2.2.1; have ha2_eq := h1.2.2.2
  step with rust_buckets_loop2_spec pm2 (BlincsSpec.partitionByMask (BlincsSpec.partitionByMask (List.range 64) pm0.val).2 pm1.val).2 a2 ha2_len ha2_eq hpop2
    as ⟨a3, b2, h2⟩
  have hb2_len := h2.1; have ha3_len := h2.2.1; have hb2_eq := h2.2.2.1; have ha3_eq := h2.2.2.2
  step with rust_buckets_loop3_spec pm3 (BlincsSpec.partitionByMask (BlincsSpec.partitionByMask (BlincsSpec.partitionByMask (List.range 64) pm0.val).2 pm1.val).2 pm2.val).2 a3 ha3_len ha3_eq hpop3
    as ⟨b3, b4, h3⟩
  have hb3_len := h3.1; have hb4_len := h3.2.1; have hb3_eq := h3.2.2.1; have hb4_eq := h3.2.2.2
  step as ⟨i0, hi0⟩; step as ⟨i1, hi1⟩; step as ⟨i2, hi2⟩; step as ⟨i3, hi3⟩; step as ⟨i4, hi4⟩; step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩; step as ⟨i7, hi7⟩; step as ⟨i8, hi8⟩; step as ⟨i9, hi9⟩; step as ⟨i10, hi10⟩
  step as ⟨i11, hi11⟩; step as ⟨i12, hi12⟩; step as ⟨i13, hi13⟩; step as ⟨i14, hi14⟩
  step as ⟨i15, hi15⟩; step as ⟨i16, hi16⟩; step as ⟨i17, hi17⟩; step as ⟨i18, hi18⟩; step as ⟨i19, hi19⟩
  step as ⟨i20, hi20⟩; step as ⟨i21, hi21⟩; step as ⟨i22, hi22⟩; step as ⟨i23, hi23⟩; step as ⟨i24, hi24⟩
  step as ⟨i25, hi25⟩; step as ⟨i26, hi26⟩
  step as ⟨i27, hi27⟩; step as ⟨i28, hi28⟩; step as ⟨i29, hi29⟩; step as ⟨i30, hi30⟩; step as ⟨i31, hi31⟩
  step as ⟨i32, hi32⟩; step as ⟨i33, hi33⟩; step as ⟨i34, hi34⟩; step as ⟨i35, hi35⟩; step as ⟨i36, hi36⟩
  step as ⟨i37, hi37⟩; step as ⟨i38, hi38⟩; step as ⟨i39, hi39⟩; step as ⟨i40, hi40⟩
  -- Rewrite spec masks to `pm0.val, pm1.val, pm2.val, pm3.val`
  rw [← hpm0, ← hpm1, ← hpm2, ← hpm3]
  set a1_s := (BlincsSpec.partitionByMask (List.range 64) pm0.val).2
  set b1_s := (BlincsSpec.partitionByMask a1_s pm1.val).1
  set a2_s := (BlincsSpec.partitionByMask a1_s pm1.val).2
  set b2_s := (BlincsSpec.partitionByMask a2_s pm2.val).1
  set a3_s := (BlincsSpec.partitionByMask a2_s pm2.val).2
  set b3_s := (BlincsSpec.partitionByMask a3_s pm3.val).1
  set b4_s := (BlincsSpec.partitionByMask a3_s pm3.val).2
  have hb4_m : (Array.make 6#usize [i0, i1, i2, i3, i4, i5]).val.map (fun b => b.val) = b4_s :=
    array_make_map_eq _ rfl b4_s hb4_len (fun k hk => by
      have hkn : k < 6 := hk
      match k with
      | 0 => rw [hi0]; exact hb4_eq 0 (by decide)
      | 1 => rw [hi1]; exact hb4_eq 1 (by decide)
      | 2 => rw [hi2]; exact hb4_eq 2 (by decide)
      | 3 => rw [hi3]; exact hb4_eq 3 (by decide)
      | 4 => rw [hi4]; exact hb4_eq 4 (by decide)
      | 5 => rw [hi5]; exact hb4_eq 5 (by decide)
      | _ + 6 => omega)
  have hb3_m : (Array.make 9#usize [i6, i7, i8, i9, i10, i11, i12, i13, i14]).val.map (fun b => b.val) = b3_s :=
    array_make_map_eq _ rfl b3_s hb3_len (fun k hk => by
      have hkn : k < 9 := hk
      match k with
      | 0 => rw [hi6]; exact hb3_eq 0 (by decide)
      | 1 => rw [hi7]; exact hb3_eq 1 (by decide)
      | 2 => rw [hi8]; exact hb3_eq 2 (by decide)
      | 3 => rw [hi9]; exact hb3_eq 3 (by decide)
      | 4 => rw [hi10]; exact hb3_eq 4 (by decide)
      | 5 => rw [hi11]; exact hb3_eq 5 (by decide)
      | 6 => rw [hi12]; exact hb3_eq 6 (by decide)
      | 7 => rw [hi13]; exact hb3_eq 7 (by decide)
      | 8 => rw [hi14]; exact hb3_eq 8 (by decide)
      | _ + 9 => omega)
  have hb2_m : (Array.make 12#usize [i15, i16, i17, i18, i19, i20, i21, i22, i23, i24, i25, i26]).val.map (fun b => b.val) = b2_s :=
    array_make_map_eq _ rfl b2_s hb2_len (fun k hk => by
      have hkn : k < 12 := hk
      match k with
      | 0 => rw [hi15]; exact hb2_eq 0 (by decide)
      | 1 => rw [hi16]; exact hb2_eq 1 (by decide)
      | 2 => rw [hi17]; exact hb2_eq 2 (by decide)
      | 3 => rw [hi18]; exact hb2_eq 3 (by decide)
      | 4 => rw [hi19]; exact hb2_eq 4 (by decide)
      | 5 => rw [hi20]; exact hb2_eq 5 (by decide)
      | 6 => rw [hi21]; exact hb2_eq 6 (by decide)
      | 7 => rw [hi22]; exact hb2_eq 7 (by decide)
      | 8 => rw [hi23]; exact hb2_eq 8 (by decide)
      | 9 => rw [hi24]; exact hb2_eq 9 (by decide)
      | 10 => rw [hi25]; exact hb2_eq 10 (by decide)
      | 11 => rw [hi26]; exact hb2_eq 11 (by decide)
      | _ + 12 => omega)
  have hb1_m : (Array.make 14#usize [i27, i28, i29, i30, i31, i32, i33, i34, i35, i36, i37, i38, i39, i40]).val.map (fun b => b.val) = b1_s :=
    array_make_map_eq _ rfl b1_s hb1_len (fun k hk => by
      have hkn : k < 14 := hk
      match k with
      | 0 => rw [hi27]; exact hb1_eq 0 (by decide)
      | 1 => rw [hi28]; exact hb1_eq 1 (by decide)
      | 2 => rw [hi29]; exact hb1_eq 2 (by decide)
      | 3 => rw [hi30]; exact hb1_eq 3 (by decide)
      | 4 => rw [hi31]; exact hb1_eq 4 (by decide)
      | 5 => rw [hi32]; exact hb1_eq 5 (by decide)
      | 6 => rw [hi33]; exact hb1_eq 6 (by decide)
      | 7 => rw [hi34]; exact hb1_eq 7 (by decide)
      | 8 => rw [hi35]; exact hb1_eq 8 (by decide)
      | 9 => rw [hi36]; exact hb1_eq 9 (by decide)
      | 10 => rw [hi37]; exact hb1_eq 10 (by decide)
      | 11 => rw [hi38]; exact hb1_eq 11 (by decide)
      | 12 => rw [hi39]; exact hb1_eq 12 (by decide)
      | 13 => rw [hi40]; exact hb1_eq 13 (by decide)
      | _ + 14 => omega)
  have ⟨hnd_all, hlt_all⟩ := wots_buckets_nodup_lt pm0.val pm1.val pm2.val pm3.val
  exact ⟨hb4_m, hb3_m, hb2_m, hb1_m, hnd_all, hlt_all⟩

end BlincsCodingProof
