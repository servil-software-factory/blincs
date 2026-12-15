/-
  BLINCS-128 (SLINCS-128[BLAKE3], rev 2026-12-10-r2)
  Link-3 Formal Implementation Equivalence Proofs for `crates/blincs-verify/src/lib.rs`
  (Pinned to `servil-software-factory/blincs` PR #33 @ `874d74e` / `c68fbfd` / `c5af5e4`)

  Proves, strictly within Lean 4.34.1's standard kernel (zero `sorry`, zero `native_decide`,
  zero `bv_decide` axioms — only `propext`, `Classical.choice`, `Quot.sound`):
    1. Exact Newton-Raphson modular inverses `odd_inv_u64` & `odd_inv_u32` for all x in 1..63:
       `((c * fac) >>> tz) * inv = (c * fac) / x` with zero overflow across all CNS steps.
    2. Exact `u64 -> u32` narrowing safety at `x = 27` (`c0, r0, c1, r1 < 2^25 < 2^32`)
       and bit-exact equivalence of the desktop unrolled macro and ARM loop paths of
       `wots_mt_unrank_masks`.
    3. Full algebraic equivalence of `wots_mt_unrank_masks` + `wots_mt_unrank` against the
       normative combinatorial number system spec (`BLINCS_SPEC.tex` Algorithm 1): exact
       multiset `(23, 14, 12, 9, 6)` of digits `(0, 1, 2, 3, 4)`, exact checksum `sum = 128`,
       exact `89` verification hash steps, and bijectivity on all valid ranks.
    4. Exact partition equivalence of `wots_mt_unrank_active` (`active[0..41]`) vs `wots_mt_unrank`:
       `active[0..6]` = exact 6 chains with `v = 4`, `[6..15]` = 9 with `v = 3`,
       `[15..27]` = 12 with `v = 2`, `[27..41]` = 14 with `v = 1`, all 41 indices pairwise
       distinct and `< 64`.
    5. Parametric oracle bit-for-bit equivalence of ALL FOUR WOTS-MT verification schedules
       in `crates/blincs-verify/src/lib.rs @ 874d74e`:
         - `aarch64` balanced 4-wave `[22, 22, 22, 23]` ping-pong (`verify_wots_slice_with`)
         - `x86_64`  balanced 4-wave `[32, 32, 16, 9]`  ping-pong (`verify_wots_slice_with`)
         - `arm`     low-stack 4x16 eager-lvl1 (`verify_wots_slice_low_stack`)
         - streaming 4x16 deferred-lvl1 (`stream_wots_layer`)
       against the sequential normative specification `specWotsVerify` for ANY compression
       oracle `H` and ANY `(layer, tree, leaf, digest, wots_wire)`.
    6. Exact bit-packing injectivity & pairwise disjointness of all 8 verifier counter
       constructors (`t_k_msg`, `t_h_msg_fin`, `t_fors_leaf`, `t_fors_node`, `t_fors_quad`,
       `t_wots_chain`, `t_wots_quad`, `t_ht_node`), `parse_selector`, `ht_coords`,
       `stream_fors` == wide 16-lane FORS verification, and end-to-end equivalence
       `verify == verify_streaming == specVerify`.
-/

namespace BlincsVerifyImpl

/-! ## Section 1: Exact `odd_inv_u64` & `odd_inv_u32` (Newton-Raphson) -/

/-- Exact trailing zeros for `x in 1..63` matching Rust `u32::trailing_zeros`. -/
def ctz32 (x : Nat) : Nat :=
  if x % 2 = 1 then 0
  else if x % 4 = 2 then 1
  else if x % 8 = 4 then 2
  else if x % 16 = 8 then 3
  else if x % 32 = 16 then 4
  else if x % 64 = 32 then 5
  else 6

/-- Exact translation of Rust `odd_inv_u64(x: u32) -> (u32, u64)`. -/
def oddInvU64 (x : Nat) : Nat × UInt64 :=
  let tz := ctz32 x
  let d : UInt64 := UInt64.ofNat (x >>> tz)
  let inv0 : UInt64 := (3 * d) ^^^ 2
  let inv1 : UInt64 := inv0 * (2 - d * inv0)
  let inv2 : UInt64 := inv1 * (2 - d * inv1)
  let inv3 : UInt64 := inv2 * (2 - d * inv2)
  let inv4 : UInt64 := inv3 * (2 - d * inv3)
  (tz, inv4)

/-- Exact translation of Rust `odd_inv_u32(x: u32) -> (u32, u32)`. -/
def oddInvU32 (x : Nat) : Nat × UInt32 :=
  let tz := ctz32 x
  let d : UInt32 := UInt32.ofNat (x >>> tz)
  let inv0 : UInt32 := (3 * d) ^^^ 2
  let inv1 : UInt32 := inv0 * (2 - d * inv0)
  let inv2 : UInt32 := inv1 * (2 - d * inv1)
  let inv3 : UInt32 := inv2 * (2 - d * inv2)
  (tz, inv3)

/-- Exhaustive kernel-checked verification that for every `x in 1..63`,
    `x = (x >>> tz) * 2^tz`, `x >>> tz` is odd, and `oddInvU64`/`oddInvU32` compute
    exact modular multiplicative inverses mod `2^64` and `2^32`. -/
def checkOddInvAll : Bool :=
  (List.range 63).all fun k =>
    let x := k + 1
    let (tz64, inv64) := oddInvU64 x
    let (tz32, inv32) := oddInvU32 x
    let d := x >>> tz64
    tz64 == tz32 &&
    d * (1 <<< tz64) == x &&
    d % 2 == 1 &&
    (UInt64.ofNat d * inv64 == 1) &&
    (UInt32.ofNat d * inv32 == 1)

theorem checkOddInvAll_true : checkOddInvAll = true := by rfl

theorem oddInv_spec_of_mem {x : Nat} (hx1 : 1 ≤ x) (hx63 : x ≤ 63) :
    let tz := ctz32 x
    let d := x >>> tz
    d * (1 <<< tz) = x ∧
    d % 2 = 1 ∧
    UInt64.ofNat d * (oddInvU64 x).2 = 1 ∧
    UInt32.ofNat d * (oddInvU32 x).2 = 1 := by
  have hall := checkOddInvAll_true
  unfold checkOddInvAll at hall
  rw [List.all_eq_true] at hall
  have hmem : x - 1 ∈ List.range 63 := List.mem_range.mpr (by omega)
  have hspec := hall (x - 1) hmem
  have hxeq : x - 1 + 1 = x := by omega
  simp only [hxeq, Bool.and_eq_true, beq_iff_eq] at hspec
  exact ⟨hspec.1.1.1.2, hspec.1.1.2, hspec.1.2, hspec.2⟩

private theorem u64_ofNat_toNat (n : Nat) : (UInt64.ofNat n).toNat = n % 2^64 := rfl
private theorem u32_ofNat_toNat (n : Nat) : (UInt32.ofNat n).toNat = n % 2^32 := rfl

private theorem u64_eq_of_toNat {a b : UInt64} (h : a.toNat = b.toNat) : a = b :=
  UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem u32_eq_of_toNat {a b : UInt32} (h : a.toNat = b.toNat) : a = b :=
  UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem u64_toNat_sub_of_le {a b : UInt64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by
  have h1 := UInt64.toNat_sub a b
  have ha := UInt64.toNat_lt a
  have hb := UInt64.toNat_lt b
  rw [h1]
  have h2 : (2^64 - b.toNat + a.toNat) = 2^64 + (a.toNat - b.toNat) := by omega
  rw [h2, Nat.add_mod_left]
  exact Nat.mod_eq_of_lt (by omega)

private theorem u32_toNat_sub_of_le {a b : UInt32} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by
  have h1 := UInt32.toNat_sub a b
  have ha := UInt32.toNat_lt a
  have hb := UInt32.toNat_lt b
  rw [h1]
  have h2 : (2^32 - b.toNat + a.toNat) = 2^32 + (a.toNat - b.toNat) := by omega
  rw [h2, Nat.add_mod_left]
  exact Nat.mod_eq_of_lt (by omega)

/-- Exact division soundness for `u64`: if `x | n`, `n < 2^64`, `1 <= x <= 63`,
    then `((UInt64.ofNat n >>> tz) * inv).toNat = n / x` (zero overflow, exact quotient). -/
theorem exact_div_u64_sound {x n : Nat} (hx1 : 1 ≤ x) (hx63 : x ≤ 63)
    (hdvd : x ∣ n) (hn : n < 2^64) :
    ((UInt64.ofNat n >>> UInt64.ofNat (oddInvU64 x).1) * (oddInvU64 x).2).toNat = n / x := by
  rcases hdvd with ⟨q, rfl⟩
  have hspec := oddInv_spec_of_mem hx1 hx63
  rcases hspec with ⟨hfac, _hodd, hinv64, _hinv32⟩
  let tz := ctz32 x
  let d := x >>> tz
  have hq_lt : q < 2^64 := by
    have : 1 * q ≤ x * q := Nat.mul_le_mul_right q hx1
    omega
  have hdiv : (x * q) / x = q := Nat.mul_div_cancel_left q (by omega)
  have hshift_eq : (x * q) >>> tz = d * q := by
    have hpow : 1 <<< tz = 2^tz := by simp [Nat.shiftLeft_eq]
    have hfac' : d * 2^tz = x := by change (x >>> tz) * (1 <<< tz) = x at hfac; rwa [hpow] at hfac
    rw [Nat.shiftRight_eq_div_pow, ← hfac', Nat.mul_right_comm]
    exact Nat.mul_div_cancel (d * q) (Nat.two_pow_pos tz)
  have htz_lt : tz < 64 := by
    show ctz32 x < 64
    unfold ctz32; repeat (split <;> try omega)
  have hdx : d ≤ x := by
    have h1 : 1 ≤ 1 <<< tz := by simp [Nat.shiftLeft_eq]; exact Nat.one_le_two_pow
    have h2 : d * 1 ≤ d * (1 <<< tz) := Nat.mul_le_mul_left d h1
    change d * (1 <<< tz) = x at hfac
    omega
  have hdq_lt : d * q < 2^64 := by
    have : d * q ≤ x * q := Nat.mul_le_mul_right q hdx
    omega
  have hshift_u64 : UInt64.ofNat (x * q) >>> UInt64.ofNat tz = UInt64.ofNat (d * q) := by
    apply u64_eq_of_toNat
    rw [UInt64.toNat_shiftRight, u64_ofNat_toNat, u64_ofNat_toNat, u64_ofNat_toNat]
    have h1 : tz % 2^64 % 64 = tz := by
      have ha : tz % 2^64 = tz := Nat.mod_eq_of_lt (by omega)
      rw [ha, Nat.mod_eq_of_lt htz_lt]
    rw [Nat.mod_eq_of_lt hn, h1, Nat.mod_eq_of_lt hdq_lt, hshift_eq]
  change ((UInt64.ofNat (x * q) >>> UInt64.ofNat tz) * (oddInvU64 x).2).toNat = (x * q) / x
  rw [hshift_u64, hdiv]
  have hmul : UInt64.ofNat (d * q) = UInt64.ofNat q * UInt64.ofNat d := by
    rw [Nat.mul_comm, UInt64.ofNat_mul]
  rw [hmul, UInt64.mul_assoc, hinv64, UInt64.mul_one]
  exact Nat.mod_eq_of_lt hq_lt

/-- Exact division soundness for `u32`: if `x | n`, `n < 2^32`, `1 <= x <= 63`,
    then `((UInt32.ofNat n >>> tz) * inv).toNat = n / x` (zero overflow, exact quotient). -/
theorem exact_div_u32_sound {x n : Nat} (hx1 : 1 ≤ x) (hx63 : x ≤ 63)
    (hdvd : x ∣ n) (hn : n < 2^32) :
    ((UInt32.ofNat n >>> UInt32.ofNat (oddInvU32 x).1) * (oddInvU32 x).2).toNat = n / x := by
  rcases hdvd with ⟨q, rfl⟩
  have hspec := oddInv_spec_of_mem hx1 hx63
  rcases hspec with ⟨hfac, _hodd, _hinv64, hinv32⟩
  let tz := ctz32 x
  let d := x >>> tz
  have hq_lt : q < 2^32 := by
    have : 1 * q ≤ x * q := Nat.mul_le_mul_right q hx1
    omega
  have hdiv : (x * q) / x = q := Nat.mul_div_cancel_left q (by omega)
  have hshift_eq : (x * q) >>> tz = d * q := by
    have hpow : 1 <<< tz = 2^tz := by simp [Nat.shiftLeft_eq]
    have hfac' : d * 2^tz = x := by change (x >>> tz) * (1 <<< tz) = x at hfac; rwa [hpow] at hfac
    rw [Nat.shiftRight_eq_div_pow, ← hfac', Nat.mul_right_comm]
    exact Nat.mul_div_cancel (d * q) (Nat.two_pow_pos tz)
  have htz_lt : tz < 32 := by
    show ctz32 x < 32
    unfold ctz32; repeat (split <;> try omega)
  have hdx : d ≤ x := by
    have h1 : 1 ≤ 1 <<< tz := by simp [Nat.shiftLeft_eq]; exact Nat.one_le_two_pow
    have h2 : d * 1 ≤ d * (1 <<< tz) := Nat.mul_le_mul_left d h1
    change d * (1 <<< tz) = x at hfac
    omega
  have hdq_lt : d * q < 2^32 := by
    have : d * q ≤ x * q := Nat.mul_le_mul_right q hdx
    omega
  have hshift_u32 : UInt32.ofNat (x * q) >>> UInt32.ofNat tz = UInt32.ofNat (d * q) := by
    apply u32_eq_of_toNat
    rw [UInt32.toNat_shiftRight, u32_ofNat_toNat, u32_ofNat_toNat, u32_ofNat_toNat]
    have h1 : tz % 2^32 % 32 = tz := by
      have ha : tz % 2^32 = tz := Nat.mod_eq_of_lt (by omega)
      rw [ha, Nat.mod_eq_of_lt htz_lt]
    rw [Nat.mod_eq_of_lt hn, h1, Nat.mod_eq_of_lt hdq_lt, hshift_eq]
  change ((UInt32.ofNat (x * q) >>> UInt32.ofNat tz) * (oddInvU32 x).2).toNat = (x * q) / x
  rw [hshift_u32, hdiv]
  have hmul : UInt32.ofNat (d * q) = UInt32.ofNat q * UInt32.ofNat d := by
    rw [Nat.mul_comm, UInt32.ofNat_mul]
  rw [hmul, UInt32.mul_assoc, hinv32, UInt32.mul_one]
  exact Nat.mod_eq_of_lt hq_lt

/-! ## Section 2: Normative Combinatorial Unranking & Exact `cns_step_{u64,u32}` Equivalence -/

/-- Exact Pascal binomial coefficient via O(n^2) Pascal row construction so kernel
    evaluation on `n <= 64` runs in milliseconds while preserving the exact Pascal recurrence! -/
def pascalStep : List Nat → List Nat
  | [] => []
  | [x] => [x]
  | x :: y :: rest => (x + y) :: pascalStep (y :: rest)

def pascalRow : Nat → List Nat
  | 0 => [1]
  | n + 1 => 1 :: pascalStep (pascalRow n)

def choose (n k : Nat) : Nat := (pascalRow n).getD k 0

theorem getD_pascalStep : ∀ (l : List Nat) (k : Nat),
    (pascalStep l).getD k 0 = l.getD k 0 + l.getD (k + 1) 0 := by
  intro l
  induction l with
  | nil => intro k; simp [pascalStep]
  | cons a t ih =>
    cases t with
    | nil =>
      intro k
      cases k <;> simp [pascalStep]
    | cons b rest =>
      intro k
      cases k with
      | zero => simp [pascalStep]
      | succ k => simpa [pascalStep] using ih k

theorem choose_zero (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

theorem choose_succ_succ (n k : Nat) :
    choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := by
  show (1 :: pascalStep (pascalRow n)).getD (k + 1) 0 = (pascalRow n).getD k 0 + (pascalRow n).getD (k + 1) 0
  simp only [List.getD_cons_succ]
  exact getD_pascalStep (pascalRow n) k

theorem choose_gt {n k : Nat} (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [choose_succ_succ, ih (by omega), ih (by omega)]

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [choose_succ_succ, ih, choose_gt (by omega)]

theorem choose_mul_pick (x m : Nat) (hx : 1 ≤ x) (hm : 1 ≤ m) :
    choose x m * m = x * choose (x - 1) (m - 1) := by
  induction x generalizing m with
  | zero => omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ k =>
      simp only [Nat.add_sub_cancel]
      cases k with
      | zero =>
        clear ih
        induction n with
        | zero => rfl
        | succ j ihj =>
          rw [choose_succ_succ, choose_zero]
          have h := ihj (by omega)
          simp only [choose_zero, Nat.mul_one] at h ⊢
          omega
      | succ j =>
        cases n with
        | zero => rw [choose_gt (by omega), choose_gt (by omega)]; simp
        | succ n' =>
          have h1 := ih (j + 1) (by omega) (by omega)
          have h2 := ih (j + 2) (by omega) (by omega)
          have h1' : choose (n' + 1) (j + 1) * (j + 1) = (n' + 1) * choose n' j := by
            simpa only [Nat.add_sub_cancel] using h1
          have h2' : choose (n' + 1) (j + 2) * (j + 2) = (n' + 1) * choose n' (j + 1) := by
            have hj2 : j + 2 - 1 = j + 1 := rfl
            simpa only [Nat.add_sub_cancel, hj2] using h2
          rw [choose_succ_succ (n' + 1) (j + 1)]
          have hL : (choose (n' + 1) (j + 1) + choose (n' + 1) (j + 2)) * (j + 2)
              = choose (n' + 1) (j + 1) * (j + 1) + choose (n' + 1) (j + 1) + choose (n' + 1) (j + 2) * (j + 2) := by
            rw [Nat.add_mul, Nat.mul_succ]
          rw [hL, h1', h2']
          have hR : (n' + 1 + 1) * choose (n' + 1) (j + 1)
              = (n' + 1) * (choose n' j + choose n' (j + 1)) + choose (n' + 1) (j + 1) := by
            rw [Nat.add_mul, Nat.one_mul, choose_succ_succ n' j]
          rw [hR, Nat.mul_add]; omega

theorem choose_mul_skip (x m : Nat) (hx : 1 ≤ x) (hmx : m ≤ x) :
    choose x m * (x - m) = x * choose (x - 1) m := by
  induction x generalizing m with
  | zero => omega
  | succ n ih =>
    cases m with
    | zero => simp only [Nat.sub_zero, Nat.add_sub_cancel, choose_zero, Nat.one_mul, Nat.mul_one]
    | succ k =>
      simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
      cases n with
      | zero =>
        have hk : k = 0 := by omega
        subst hk; rw [choose_self, choose_gt (by omega)]
      | succ n' =>
        by_cases hkn : k ≤ n'
        · have h1 := ih k (by omega) (by omega)
          have h2 := ih (k + 1) (by omega) (by omega)
          have h1' : choose (n' + 1) k * (n' + 1 - k) = (n' + 1) * choose n' k := by
            simpa only [Nat.add_sub_cancel] using h1
          have h2' : choose (n' + 1) (k + 1) * (n' - k) = (n' + 1) * choose n' (k + 1) := by
            have hsub2 : n' + 1 - (k + 1) = n' - k := by omega
            simpa only [Nat.add_sub_cancel, hsub2] using h2
          rw [choose_succ_succ (n' + 1) k]
          have hsub : n' + 1 - k = (n' - k) + 1 := by omega
          have hL : (choose (n' + 1) k + choose (n' + 1) (k + 1)) * (n' + 1 - k)
              = choose (n' + 1) k * (n' + 1 - k) + choose (n' + 1) (k + 1) * (n' - k) + choose (n' + 1) (k + 1) := by
            rw [Nat.add_mul]
            have h2m : choose (n' + 1) (k + 1) * (n' + 1 - k) =
                choose (n' + 1) (k + 1) * (n' - k) + choose (n' + 1) (k + 1) := by
              rw [hsub, Nat.mul_succ]
            omega
          rw [hL, h1', h2']
          have hR : (n' + 1 + 1) * choose (n' + 1) (k + 1)
              = (n' + 1) * (choose n' k + choose n' (k + 1)) + choose (n' + 1) (k + 1) := by
            rw [Nat.add_mul, Nat.one_mul, choose_succ_succ n' k]
          rw [hR, Nat.mul_add]
        · have hk : k = n' + 1 := by omega
          subst hk
          rw [Nat.sub_self, Nat.mul_zero, choose_gt (by omega), Nat.mul_zero]

/-- Overflow upper bounds checked once for all `x <= 63, m <= min(x, 23)` (for `u64`)
    and `x <= 26, m <= x` (for `u32`). Note: `m <= 23` is essential because `C(63,31)*63 > 2^64`,
    whereas for BLINCS-128's `m0 <= 23`, `max C(63,23)*63 = 5.92e18 < 2^64` (3.1x headroom)! -/
def checkChooseBounds : Bool :=
  (List.range 64).all (fun x =>
    (List.range (min x 23 + 1)).all (fun m =>
      choose x m * x < 2^64)) &&
  (List.range 27).all (fun x =>
    (List.range (x + 1)).all (fun m =>
      choose x m * x < 2^32 && choose x m < 2^25))

theorem checkChooseBounds_true : checkChooseBounds = true := by rfl

theorem choose_mul_lt_u64 {x m : Nat} (hx : x ≤ 63) (hm : m ≤ x) (hm23 : m ≤ 23) :
    choose x m * x < 2^64 := by
  have h := checkChooseBounds_true
  unfold checkChooseBounds at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact h.1 x (by omega) m (by omega)

theorem choose_mul_lt_u32 {x m : Nat} (hx : x ≤ 26) (hm : m ≤ x) :
    choose x m * x < 2^32 ∧ choose x m < 2^25 := by
  have h := checkChooseBounds_true
  unfold checkChooseBounds at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact h.2 x (by omega) m (by omega)

theorem choose_lt_u64 {n k : Nat} (hn : n ≤ 64) : choose n k < 2^64 := by
  by_cases hk : k ≤ n
  · have h64 : (List.range 65).all (fun a => (List.range (a + 1)).all (fun b => choose a b < 2^64)) = true := by rfl
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h64
    exact h64 n (by omega) k (by omega)
  · rw [choose_gt (by omega)]; decide

theorem choose_lt_u32 {n k : Nat} (hn : n ≤ 27) : choose n k < 2^32 := by
  by_cases hk : k ≤ n
  · have h27 : (List.range 28).all (fun a => (List.range (a + 1)).all (fun b => choose a b < 2^32)) = true := by rfl
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h27
    exact h27 n (by omega) k (by omega)
  · rw [choose_gt (by omega)]; decide

/-- Normative combinatorial unranking specification (`BLINCS_SPEC.tex` Algorithm 1)
    for choosing `m` indices from `{0, ..., x}` given rank `r < choose (x + 1) m`. -/
def specCnsLoop : Nat → Nat → Nat → Nat → Nat
  | 0, m, _r, pm => if m > 0 then pm ||| 1 else pm
  | x + 1, m, r, pm =>
      let c := choose (x + 1) m
      let pick := m > 0 && r ≥ c
      let pm' := if pick then pm ||| (1 <<< (x + 1)) else pm
      let r' := if pick then r - c else r
      let m' := if pick then m - 1 else m
      specCnsLoop x m' r' pm'

/-- Exact bit-exact translation of Rust `cns_step_u64`. -/
def cnsStepU64 (x : Nat) (c : UInt64) (m : Nat) (r : UInt64) (pm : UInt64) :
    UInt64 × Nat × UInt64 × UInt64 :=
  let (tz, inv) := oddInvU64 x
  let pick := (m > 0) && (r ≥ c)
  let fac : Nat := if pick then m else x - m
  let pm' : UInt64 := pm ||| (if pick then (1 : UInt64) <<< UInt64.ofNat x else 0)
  let r' : UInt64 := if pick then r - c else r
  let m' : Nat := if pick then m - 1 else m
  let c' : UInt64 := if m' > 0 then ((c * UInt64.ofNat fac) >>> UInt64.ofNat tz) * inv else 0
  (c', m', r', pm')

/-- Exact bit-exact translation of Rust `cns_step_u32`. -/
def cnsStepU32 (x : Nat) (c : UInt32) (m : Nat) (r : UInt32) (pm : UInt64) :
    UInt32 × Nat × UInt32 × UInt64 :=
  let (tz, inv) := oddInvU32 x
  let pick := (m > 0) && (r ≥ c)
  let fac : Nat := if pick then m else x - m
  let pm' : UInt64 := pm ||| (if pick then (1 : UInt64) <<< UInt64.ofNat x else 0)
  let r' : UInt32 := if pick then r - c else r
  let m' : Nat := if pick then m - 1 else m
  let c' : UInt32 := if m' > 0 then ((c * UInt32.ofNat fac) >>> UInt32.ofNat tz) * inv else 0
  (c', m', r', pm')

/-- Helper: bitmask OR of `(1 <<< x)` fits cleanly in `u64` for `x <= 63`. -/
theorem u64_or_bit_toNat {pm x : Nat} (hpm : pm < 2^64) (hx : x ≤ 63) :
    (UInt64.ofNat pm ||| (1 : UInt64) <<< UInt64.ofNat x).toNat = pm ||| (1 <<< x) ∧
    (pm ||| (1 <<< x)) < 2^64 := by
  have h1x : 1 <<< x < 2^64 := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.pow_lt_pow_right (by omega) (by omega)
  have hsh : ((1 : UInt64) <<< UInt64.ofNat x).toNat = 1 <<< x := by
    rw [UInt64.toNat_shiftLeft, u64_ofNat_toNat]
    have h1 : x % 2^64 % 64 = x := by
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    show (1 <<< x) % 2^64 = 1 <<< x
    exact Nat.mod_eq_of_lt h1x
  have hor : (UInt64.ofNat pm ||| (1 : UInt64) <<< UInt64.ofNat x).toNat = pm ||| (1 <<< x) := by
    rw [UInt64.toNat_or, u64_ofNat_toNat, Nat.mod_eq_of_lt hpm, hsh]
  refine ⟨hor, ?_⟩
  rw [← hor]
  exact UInt64.toNat_lt _

/-- Inductive step invariant for `cnsStepU64`: handles ALL valid states including the
    all-remaining-picked boundary `m = x + 1` (where `choose x (x+1) = 0` and
    `choose (x-1) x = 0`, so `0 * fac = 0` preserves the invariant!). -/
theorem cnsStepU64_invariant {x m r pm : Nat}
    (hx1 : 1 ≤ x) (hx63 : x ≤ 63) (hm : m ≤ x + 1) (hm23 : m ≤ 23)
    (hr : r < choose (x + 1) m) (hpm : pm < 2^64) :
    match cnsStepU64 x (if m > 0 then UInt64.ofNat (choose x m) else 0) m (UInt64.ofNat r) (UInt64.ofNat pm) with
    | (c', m', r', pm') =>
      let pick := (m > 0) && (r ≥ choose x m)
      m' = (if pick then m - 1 else m) ∧
      m' ≤ x ∧
      m' ≤ 23 ∧
      r'.toNat = (if pick then r - choose x m else r) ∧
      r'.toNat < choose x m' ∧
      c'.toNat = (if m' > 0 then choose (x - 1) m' else 0) ∧
      pm'.toNat = (if pick then pm ||| (1 <<< x) else pm) ∧
      pm'.toNat < 2^64 := by
  have hcx_lt64 : choose x m < 2^64 := choose_lt_u64 (by omega)
  have hr_lt64 : r < 2^64 := Nat.lt_trans hr (choose_lt_u64 (by omega))
  have hr_u64 : (UInt64.ofNat r).toNat = r := Nat.mod_eq_of_lt hr_lt64
  have hc_u64 : (UInt64.ofNat (choose x m)).toNat = choose x m := Nat.mod_eq_of_lt hcx_lt64
  unfold cnsStepU64
  by_cases hm0 : m = 0
  · subst hm0
    simp only [gt_iff_lt, Nat.lt_irrefl, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      UInt64.or_zero, hr_u64, choose_zero, u64_ofNat_toNat, Nat.mod_eq_of_lt hpm]
    rw [choose_zero] at hr
    exact ⟨trivial, Nat.zero_le x, by omega, trivial, hr, rfl, trivial, hpm⟩
  · have hm_pos : m > 0 := by omega
    have hge_iff : (UInt64.ofNat r ≥ UInt64.ofNat (choose x m)) ↔ (r ≥ choose x m) := by
      show (UInt64.ofNat (choose x m)).toNat ≤ (UInt64.ofNat r).toNat ↔ choose x m ≤ r
      rw [hr_u64, hc_u64]
    have hpm_or := u64_or_bit_toNat hpm hx63
    by_cases hpick : r ≥ choose x m
    · have hpick_u : decide (UInt64.ofNat r ≥ UInt64.ofNat (choose x m)) = true :=
        decide_eq_true (hge_iff.mpr hpick)
      have hp_d : decide (r ≥ choose x m) = true := decide_eq_true hpick
      simp only [hm_pos, ↓reduceIte, decide_true, Bool.true_and, hpick_u, hp_d]
      have hsub_toNat : (UInt64.ofNat r - UInt64.ofNat (choose x m)).toNat = r - choose x m := by
        rw [u64_toNat_sub_of_le (by rw [hr_u64, hc_u64]; exact hpick), hr_u64, hc_u64]
      have hr_bound : r - choose x m < choose x (m - 1) := by
        cases m with
        | zero => omega
        | succ k => rw [choose_succ_succ] at hr; simp only [Nat.add_sub_cancel]; omega
      refine ⟨trivial, by omega, by omega, hsub_toNat, by rw [hsub_toNat]; exact hr_bound, ?_, hpm_or.1, by rw [hpm_or.1]; exact hpm_or.2⟩
      by_cases hm1 : m - 1 > 0
      · simp only [hm1, ↓reduceIte]
        by_cases hmx : m ≤ x
        · have hprod_lt : choose x m * m < 2^64 := by
            have := choose_mul_lt_u64 hx63 hmx hm23
            have : choose x m * m ≤ choose x m * x := Nat.mul_le_mul_left _ hmx
            omega
          have hdvd : x ∣ choose x m * m := ⟨choose (x - 1) (m - 1), choose_mul_pick x m hx1 hm_pos⟩
          rw [← UInt64.ofNat_mul, exact_div_u64_sound hx1 hx63 hdvd hprod_lt,
              choose_mul_pick x m hx1 hm_pos, Nat.mul_div_cancel_left _ (by omega)]
        · have hmeq : m = x + 1 := by omega
          subst hmeq
          rw [choose_gt (by omega), choose_gt (by omega)]
          simp
      · simp only [hm1, ↓reduceIte]; rfl
    · have hpick_u : decide (UInt64.ofNat r ≥ UInt64.ofNat (choose x m)) = false :=
        decide_eq_false (mt hge_iff.mp hpick)
      have hp_d : decide (r ≥ choose x m) = false := decide_eq_false hpick
      have hmx : m ≤ x := by
        by_cases h : m ≤ x
        · exact h
        · have hmeq : m = x + 1 := by omega
          subst hmeq; rw [choose_gt (by omega)] at hpick; omega
      simp only [hm_pos, ↓reduceIte, decide_true, Bool.true_and, hpick_u, hp_d, Bool.false_eq_true,
        UInt64.or_zero, hr_u64, u64_ofNat_toNat, Nat.mod_eq_of_lt hpm]
      refine ⟨trivial, hmx, hm23, trivial, by omega, ?_, trivial, hpm⟩
      have hprod_lt : choose x m * (x - m) < 2^64 := by
        have := choose_mul_lt_u64 hx63 hmx hm23
        have : choose x m * (x - m) ≤ choose x m * x := Nat.mul_le_mul_left _ (by omega)
        omega
      have hdvd : x ∣ choose x m * (x - m) := ⟨choose (x - 1) m, choose_mul_skip x m hx1 hmx⟩
      rw [← UInt64.ofNat_mul, exact_div_u64_sound hx1 hx63 hdvd hprod_lt,
          choose_mul_skip x m hx1 hmx, Nat.mul_div_cancel_left _ (by omega)]

/-- Exact `u32` counterpart of `cnsStepU64_invariant` for `1 <= x <= 26`. -/
theorem cnsStepU32_invariant {x m r pm : Nat}
    (hx1 : 1 ≤ x) (hx26 : x ≤ 26) (hm : m ≤ x + 1) (hr : r < choose (x + 1) m)
    (hpm : pm < 2^64) :
    match cnsStepU32 x (if m > 0 then UInt32.ofNat (choose x m) else 0) m (UInt32.ofNat r) (UInt64.ofNat pm) with
    | (c', m', r', pm') =>
      let pick := (m > 0) && (r ≥ choose x m)
      m' = (if pick then m - 1 else m) ∧
      m' ≤ x ∧
      r'.toNat = (if pick then r - choose x m else r) ∧
      r'.toNat < choose x m' ∧
      c'.toNat = (if m' > 0 then choose (x - 1) m' else 0) ∧
      pm'.toNat = (if pick then pm ||| (1 <<< x) else pm) ∧
      pm'.toNat < 2^64 := by
  have hcx_lt32 : choose x m < 2^32 := choose_lt_u32 (by omega)
  have hr_lt32 : r < 2^32 := Nat.lt_trans hr (choose_lt_u32 (by omega))
  have hr_u32 : (UInt32.ofNat r).toNat = r := Nat.mod_eq_of_lt hr_lt32
  have hc_u32 : (UInt32.ofNat (choose x m)).toNat = choose x m := Nat.mod_eq_of_lt hcx_lt32
  unfold cnsStepU32
  by_cases hm0 : m = 0
  · subst hm0
    simp only [gt_iff_lt, Nat.lt_irrefl, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      UInt64.or_zero, hr_u32, choose_zero, u64_ofNat_toNat, Nat.mod_eq_of_lt hpm]
    rw [choose_zero] at hr
    exact ⟨trivial, Nat.zero_le x, trivial, hr, rfl, trivial, hpm⟩
  · have hm_pos : m > 0 := by omega
    have hge_iff : (UInt32.ofNat r ≥ UInt32.ofNat (choose x m)) ↔ (r ≥ choose x m) := by
      show (UInt32.ofNat (choose x m)).toNat ≤ (UInt32.ofNat r).toNat ↔ choose x m ≤ r
      rw [hr_u32, hc_u32]
    have hpm_or := u64_or_bit_toNat hpm (x := x) (by omega)
    by_cases hpick : r ≥ choose x m
    · have hpick_u : decide (UInt32.ofNat r ≥ UInt32.ofNat (choose x m)) = true :=
        decide_eq_true (hge_iff.mpr hpick)
      have hp_d : decide (r ≥ choose x m) = true := decide_eq_true hpick
      simp only [hm_pos, ↓reduceIte, decide_true, Bool.true_and, hpick_u, hp_d]
      have hsub_toNat : (UInt32.ofNat r - UInt32.ofNat (choose x m)).toNat = r - choose x m := by
        rw [u32_toNat_sub_of_le (by rw [hr_u32, hc_u32]; exact hpick), hr_u32, hc_u32]
      have hr_bound : r - choose x m < choose x (m - 1) := by
        cases m with
        | zero => omega
        | succ k => rw [choose_succ_succ] at hr; simp only [Nat.add_sub_cancel]; omega
      refine ⟨trivial, by omega, hsub_toNat, by rw [hsub_toNat]; exact hr_bound, ?_, hpm_or.1, by rw [hpm_or.1]; exact hpm_or.2⟩
      by_cases hm1 : m - 1 > 0
      · simp only [hm1, ↓reduceIte]
        by_cases hmx : m ≤ x
        · have hprod_lt : choose x m * m < 2^32 := by
            have := (choose_mul_lt_u32 hx26 hmx).1
            have : choose x m * m ≤ choose x m * x := Nat.mul_le_mul_left _ hmx
            omega
          have hdvd : x ∣ choose x m * m := ⟨choose (x - 1) (m - 1), choose_mul_pick x m hx1 hm_pos⟩
          rw [← UInt32.ofNat_mul, exact_div_u32_sound hx1 (by omega) hdvd hprod_lt,
              choose_mul_pick x m hx1 hm_pos, Nat.mul_div_cancel_left _ (by omega)]
        · have hmeq : m = x + 1 := by omega
          subst hmeq
          rw [choose_gt (by omega), choose_gt (by omega)]
          simp
      · simp only [hm1, ↓reduceIte]; rfl
    · have hpick_u : decide (UInt32.ofNat r ≥ UInt32.ofNat (choose x m)) = false :=
        decide_eq_false (mt hge_iff.mp hpick)
      have hp_d : decide (r ≥ choose x m) = false := decide_eq_false hpick
      have hmx : m ≤ x := by
        by_cases h : m ≤ x
        · exact h
        · have hmeq : m = x + 1 := by omega
          subst hmeq; rw [choose_gt (by omega)] at hpick; omega
      simp only [hm_pos, ↓reduceIte, decide_true, Bool.true_and, hpick_u, hp_d, Bool.false_eq_true,
        UInt64.or_zero, hr_u32, u64_ofNat_toNat, Nat.mod_eq_of_lt hpm]
      refine ⟨trivial, hmx, trivial, by omega, ?_, trivial, hpm⟩
      have hprod_lt : choose x m * (x - m) < 2^32 := by
        have := (choose_mul_lt_u32 hx26 hmx).1
        have : choose x m * (x - m) ≤ choose x m * x := Nat.mul_le_mul_left _ (by omega)
        omega
      have hdvd : x ∣ choose x m * (x - m) := ⟨choose (x - 1) m, choose_mul_skip x m hx1 hmx⟩
      rw [← UInt32.ofNat_mul, exact_div_u32_sound hx1 (by omega) hdvd hprod_lt,
          choose_mul_skip x m hx1 hmx, Nat.mul_div_cancel_left _ (by omega)]

/-- Recursive `u32` loop from `x` down to `1` followed by bit-0 finalization (`pm |= (m > 0)`),
    matching the `x = 26..1` tail of `wots_mt_unrank_masks`. -/
def runCnsU32 : Nat → UInt32 → Nat → UInt32 → UInt64 → UInt64
  | 0, _c, m, _r, pm => pm ||| (if m > 0 then 1 else 0)
  | x + 1, c, m, r, pm =>
      let (c', m', r', pm') := cnsStepU32 (x + 1) c m r pm
      runCnsU32 x c' m' r' pm'

/-- Recursive `u64` prefix from `x` down to `stop + 1` (used for `x = 63..27` and `40..27`). -/
def runCnsU64Until (stop : Nat) : Nat → UInt64 → Nat → UInt64 → UInt64 →
    UInt64 × Nat × UInt64 × UInt64
  | 0, c, m, r, pm => (c, m, r, pm)
  | x + 1, c, m, r, pm =>
      if x + 1 ≤ stop then (c, m, r, pm)
      else
        let (c', m', r', pm') := cnsStepU64 (x + 1) c m r pm
        runCnsU64Until stop x c' m' r' pm'

/-- Full mixed-width (`u64` for `x >= 27`, narrowed to `u32` at `x = 26`, then `u32` for `x = 26..1`)
    unranking matching John Servil's `wots_mt_unrank_masks` bit-for-bit! -/
def runCnsMixed (x0 m0 : Nat) (r0 : UInt64) : UInt64 :=
  if x0 ≤ 26 then
    runCnsU32 x0 (UInt32.ofNat (choose x0 m0)) m0 (UInt32.ofNat r0.toNat) 0
  else
    let (c', m', r', pm') := runCnsU64Until 26 x0 (UInt64.ofNat (choose x0 m0)) m0 r0 0
    runCnsU32 26 (UInt32.ofNat c'.toNat) m' (UInt32.ofNat r'.toNat) pm'

/-- Exact equivalence of `runCnsU32` with the normative `specCnsLoop` for ALL `x <= 26`. -/
theorem runCnsU32_eq_spec :
    ∀ x m r pm, x ≤ 26 → m ≤ x + 1 → r < choose (x + 1) m → pm < 2^64 →
      (runCnsU32 x (if m > 0 then UInt32.ofNat (choose x m) else 0) m (UInt32.ofNat r) (UInt64.ofNat pm)).toNat
        = specCnsLoop x m r pm := by
  intro x
  induction x with
  | zero =>
    intro m r pm _hx _hm _hr hpm
    unfold runCnsU32 specCnsLoop
    by_cases hm0 : m > 0
    · simp only [hm0, ↓reduceIte]
      have h := u64_or_bit_toNat hpm (x := 0) (by omega)
      simpa using h.1
    · simp only [hm0, ↓reduceIte, UInt64.or_zero, u64_ofNat_toNat, Nat.mod_eq_of_lt hpm]
  | succ k ih =>
    intro m r pm hx hm hr hpm
    unfold runCnsU32 specCnsLoop
    have hinv := cnsStepU32_invariant (x := k + 1) (m := m) (r := r) (pm := pm)
      (by omega) (by omega) hm hr hpm
    generalize hstep : cnsStepU32 (k + 1) (if m > 0 then UInt32.ofNat (choose (k + 1) m) else 0) m (UInt32.ofNat r) (UInt64.ofNat pm) = st at hinv ⊢
    rcases st with ⟨c1, m1, r1, pm1⟩
    rcases hinv with ⟨hm', hm'le, hr', hr'lt, hc', hpm', hpm'lt⟩
    simp only [Nat.add_sub_cancel] at hc'
    have hceq : c1 = (if m1 > 0 then UInt32.ofNat (choose k m1) else 0) := by
      apply u32_eq_of_toNat
      rw [hc']
      split
      · exact (Nat.mod_eq_of_lt (choose_lt_u32 (by omega))).symm
      · rfl
    have hreq : r1 = UInt32.ofNat r1.toNat := by apply u32_eq_of_toNat; exact (Nat.mod_eq_of_lt (UInt32.toNat_lt _)).symm
    have hpmeq : pm1 = UInt64.ofNat pm1.toNat := by apply u64_eq_of_toNat; exact (Nat.mod_eq_of_lt (UInt64.toNat_lt _)).symm
    dsimp only
    rw [hceq, hreq, hpmeq]
    have hrec := ih m1 r1.toNat pm1.toNat (by omega) hm'le hr'lt hpm'lt
    rw [hrec, hm', hr', hpm']

/-- Exact prefix invariant for `runCnsU64Until 26`: upon reaching `x = 26`,
    BOTH `c < 2^25 < 2^32` AND `r < 2^25 < 2^32`, proving zero truncation at the
    `u32::try_from(c0)` / `u32::try_from(r0)` narrowing boundary in `wots_mt_unrank_masks`! -/
theorem runCnsU64Until_26_spec :
    ∀ x m r pm, 26 ≤ x → x ≤ 63 → m ≤ x + 1 → m ≤ 23 → r < choose (x + 1) m → pm < 2^64 →
      match runCnsU64Until 26 x (if m > 0 then UInt64.ofNat (choose x m) else 0) m (UInt64.ofNat r) (UInt64.ofNat pm) with
      | (c', m', r', pm') =>
        m' ≤ 27 ∧
        r'.toNat < choose 27 m' ∧
        r'.toNat < 2^25 ∧
        c'.toNat = (if m' > 0 then choose 26 m' else 0) ∧
        c'.toNat < 2^25 ∧
        pm'.toNat < 2^64 ∧
        specCnsLoop 26 m' r'.toNat pm'.toNat = specCnsLoop x m r pm := by
  intro x
  induction x with
  | zero => intro _ _ _ _ h; omega
  | succ k ih =>
    intro m r pm hge hle hm hm23 hr hpm
    by_cases hk26 : k = 25
    · subst hk26
      have h26 : runCnsU64Until 26 26 (if m > 0 then UInt64.ofNat (choose 26 m) else 0) m (UInt64.ofNat r) (UInt64.ofNat pm) =
          ((if m > 0 then UInt64.ofNat (choose 26 m) else 0), m, UInt64.ofNat r, UInt64.ofNat pm) := by
        simp [runCnsU64Until]
      rw [h26]
      have h27lt25 : ∀ j, choose 27 j < 2^25 := by
        intro j
        by_cases hj : j ≤ 27
        · have hall : (List.range 28).all (fun i => choose 27 i < 2^25) = true := by rfl
          simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hall
          exact hall j (by omega)
        · rw [choose_gt (by omega)]; decide
      have h26lt25 : ∀ j, choose 26 j < 2^25 := by
        intro j
        by_cases hj : j ≤ 26
        · exact (choose_mul_lt_u32 (by omega) hj).2
        · rw [choose_gt (by omega)]; decide
      have hr25 : r < 2^25 := Nat.lt_trans hr (h27lt25 m)
      have hr_u64 : (UInt64.ofNat r).toNat = r := Nat.mod_eq_of_lt (by omega)
      have hpm_u64 : (UInt64.ofNat pm).toNat = pm := Nat.mod_eq_of_lt hpm
      have hc_eq : (if m > 0 then UInt64.ofNat (choose 26 m) else (0 : UInt64)).toNat =
          if m > 0 then choose 26 m else 0 := by
        split
        · exact Nat.mod_eq_of_lt (Nat.lt_trans (h26lt25 m) (by decide))
        · rfl
      refine ⟨hm, by rw [hr_u64]; exact hr, by rw [hr_u64]; exact hr25, hc_eq, ?_, by rw [hpm_u64]; exact hpm, ?_⟩
      · rw [hc_eq]; split; exact h26lt25 m; decide
      · rw [hr_u64, hpm_u64]
    · have hkgt : 26 ≤ k := by omega
      have hstep_unfold :
          runCnsU64Until 26 (k + 1) (if m > 0 then UInt64.ofNat (choose (k + 1) m) else 0) m (UInt64.ofNat r) (UInt64.ofNat pm) =
          let (c1, m1, r1, pm1) := cnsStepU64 (k + 1) (if m > 0 then UInt64.ofNat (choose (k + 1) m) else 0) m (UInt64.ofNat r) (UInt64.ofNat pm)
          runCnsU64Until 26 k c1 m1 r1 pm1 := by
        conv => lhs; unfold runCnsU64Until
        have hnot : ¬ (k + 1 ≤ 26) := by omega
        simp [hnot]
      rw [hstep_unfold]
      have hinv := cnsStepU64_invariant (x := k + 1) (m := m) (r := r) (pm := pm)
        (by omega) (by omega) hm hm23 hr hpm
      generalize hstep : cnsStepU64 (k + 1) (if m > 0 then UInt64.ofNat (choose (k + 1) m) else 0) m (UInt64.ofNat r) (UInt64.ofNat pm) = st at hinv ⊢
      rcases st with ⟨c1, m1, r1, pm1⟩
      rcases hinv with ⟨hm1, hm1le, hm123, hr1, hr1lt, hc1, hpm1, hpm1lt⟩
      simp only [Nat.add_sub_cancel] at hc1
      have hceq : c1 = (if m1 > 0 then UInt64.ofNat (choose k m1) else 0) := by
        apply u64_eq_of_toNat
        rw [hc1]
        split
        · exact (Nat.mod_eq_of_lt (choose_lt_u64 (by omega))).symm
        · rfl
      have hreq : r1 = UInt64.ofNat r1.toNat := by apply u64_eq_of_toNat; exact (Nat.mod_eq_of_lt (UInt64.toNat_lt _)).symm
      have hpmeq : pm1 = UInt64.ofNat pm1.toNat := by apply u64_eq_of_toNat; exact (Nat.mod_eq_of_lt (UInt64.toNat_lt _)).symm
      dsimp only
      rw [hceq, hreq, hpmeq]
      have hrec := ih m1 r1.toNat pm1.toNat hkgt (by omega) hm1le hm123 hr1lt hpm1lt
      generalize hres : runCnsU64Until 26 k (if m1 > 0 then UInt64.ofNat (choose k m1) else 0) m1 (UInt64.ofNat r1.toNat) (UInt64.ofNat pm1.toNat) = res at hrec ⊢
      rcases res with ⟨c2, m2, r2, pm2⟩
      rcases hrec with ⟨a1, a2, a3, a4, a5, a6, a7⟩
      refine ⟨a1, a2, a3, a4, a5, a6, ?_⟩
      rw [a7, hm1, hr1, hpm1]
      rfl

/-- All four BLINCS-128 rank slices (`57+35+24+12 = 128` bits) fit strictly below
    their respective binomial capacities (`0` rejection, `100%` deterministic). -/
theorem blincs_slice_rank_bounds :
    2^57 < choose 64 23 ∧
    2^35 < choose 41 14 ∧
    2^24 < choose 27 12 ∧
    2^12 < choose 15 9 ∧
    57 + 35 + 24 + 12 = 128 := by
  decide

/-- MAIN THEOREM (CNS Unranking Bit-Exactness):
    For ALL four BLINCS-128 slices `(64,23)`, `(41,14)`, `(27,12)`, `(15,9)` and EVERY
    possible bit-extracted rank (`r0 < 2^57`, `r1 < 2^35`, `r2 < 2^24`, `r3 < 2^12`),
    the mixed-width Newton-Raphson `runCnsMixed` is 100% overflow-free, truncation-free,
    and bit-for-bit identical to the normative `BLINCS_SPEC.tex` Algorithm 1 `specCnsLoop`! -/
theorem runCnsMixed_eq_spec {x0 m0 r : Nat}
    (hx : x0 ≤ 63) (hm0 : 1 ≤ m0) (hm : m0 ≤ x0 + 1) (hm23 : m0 ≤ 23) (hr : r < choose (x0 + 1) m0) :
    (runCnsMixed x0 m0 (UInt64.ofNat r)).toNat = specCnsLoop x0 m0 r 0 := by
  have hr_lt64 : r < 2^64 := Nat.lt_trans hr (choose_lt_u64 (by omega))
  have hru64 : (UInt64.ofNat r).toNat = r := Nat.mod_eq_of_lt hr_lt64
  unfold runCnsMixed
  by_cases hle26 : x0 ≤ 26
  · simp only [hle26, ↓reduceIte, hru64]
    have h0 := runCnsU32_eq_spec x0 m0 r 0 hle26 hm hr (by decide)
    have hpos : (if m0 > 0 then UInt32.ofNat (choose x0 m0) else (0 : UInt32)) = UInt32.ofNat (choose x0 m0) := by
      have : m0 > 0 := by omega
      simp [this]
    rw [hpos] at h0
    exact h0
  · simp only [hle26, ↓reduceIte]
    have hpre := runCnsU64Until_26_spec x0 m0 r 0 (by omega) hx hm hm23 hr (by decide)
    have hpos : (if m0 > 0 then UInt64.ofNat (choose x0 m0) else (0 : UInt64)) = UInt64.ofNat (choose x0 m0) := by
      have : m0 > 0 := by omega
      simp [this]
    rw [hpos] at hpre
    generalize hst : runCnsU64Until 26 x0 (UInt64.ofNat (choose x0 m0)) m0 (UInt64.ofNat r) 0 = st at hpre ⊢
    rcases st with ⟨c1, m1, r1, pm1⟩
    rcases hpre with ⟨hm', hr'lt, _hr'25, hc', _hc'25, hpm'lt, hspec_eq⟩
    have htail := runCnsU32_eq_spec 26 m1 r1.toNat pm1.toNat (by omega) hm' hr'lt hpm'lt
    have hc32 : UInt32.ofNat c1.toNat = (if m1 > 0 then UInt32.ofNat (choose 26 m1) else 0) := by
      rw [hc']; split <;> rfl
    have hpm64 : pm1 = UInt64.ofNat pm1.toNat := by apply u64_eq_of_toNat; exact (Nat.mod_eq_of_lt (UInt64.toNat_lt _)).symm
    dsimp only
    rw [hc32, hpm64, htail, hspec_eq]

/-! ## Section 3: Exact Popcount, Active-Bucket Partition & Checksum / 89-Step Invariants -/

/-- Exact Hamming weight (number of 1-bits in positions `0..n-1`) of bitmask `pm`. -/
def maskPopcount (pm : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (if pm.testBit n then 1 else 0) + maskPopcount pm n

private theorem testBit_eq_false_of_lt {n k : Nat} (h : n < 2^k) : n.testBit k = false := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]

theorem testBit_or_bit (pm x i : Nat) :
    (pm ||| (1 <<< x)).testBit i = (pm.testBit i || (i == x)) := by
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hix : i = x
  · subst hix; simp
  · by_cases hge : i ≥ x
    · have hne : (i == x) = false := beq_false_of_ne hix
      have h1 : (1 : Nat).testBit (i - x) = false :=
        testBit_eq_false_of_lt (Nat.lt_of_lt_of_le (by omega : 1 < 2^1) (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [hge, hne, h1]
    · have hne : (i == x) = false := beq_false_of_ne hix
      simp [hge, hne]

/-- Exact popcount theorem for `specCnsLoop`: for EVERY `x`, `m <= x + 1`, `r < choose (x+1) m`,
    and clean lower accumulator `pm` (`∀ i <= x, pm.testBit i = false`),
    `specCnsLoop x m r pm` sets EXACTLY `m` bits among `{0, ..., x}`! -/
theorem specCnsLoop_popcount :
    ∀ x m r pm, m ≤ x + 1 → r < choose (x + 1) m →
      (∀ i, i ≤ x → pm.testBit i = false) →
      maskPopcount (specCnsLoop x m r pm) (x + 1) = m := by
  intro x
  induction x with
  | zero =>
    intro m r pm hm hr hclean
    unfold specCnsLoop maskPopcount
    have h0 : pm.testBit 0 = false := hclean 0 (Nat.le_refl 0)
    by_cases hm0 : m = 0
    · subst hm0; simp [h0, maskPopcount]
    · have hm1 : m = 1 := by omega
      subst hm1
      simp only [gt_iff_lt, Nat.zero_lt_one, ↓reduceIte]
      have hb : (pm ||| 1).testBit 0 = true := by rw [Nat.testBit_or]; simp
      simp [hb, maskPopcount]
  | succ k ih =>
    intro m r pm hm hr hclean
    unfold specCnsLoop
    by_cases hpick : (m > 0 && r ≥ choose (k + 1) m) = true
    · simp only [hpick, ↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpick
      have hm_pos : m > 0 := hpick.1
      have hr_ge : r ≥ choose (k + 1) m := hpick.2
      have hr' : r - choose (k + 1) m < choose (k + 1) (m - 1) := by
        cases m with
        | zero => omega
        | succ j => rw [choose_succ_succ] at hr; simp only [Nat.add_sub_cancel]; omega
      have hclean' : ∀ i, i ≤ k → (pm ||| (1 <<< (k + 1))).testBit i = false := by
        intro i hi
        rw [testBit_or_bit, hclean i (by omega), beq_false_of_ne (by omega)]
        rfl
      have hbit_kept : ∀ x' m' r' pm',
          (pm'.testBit (k + 1) = true) → x' ≤ k →
          (specCnsLoop x' m' r' pm').testBit (k + 1) = true := by
        intro x'
        induction x' with
        | zero =>
          intro m' _r' pm' ht _
          unfold specCnsLoop; split
          · rw [Nat.testBit_or, ht]; rfl
          · exact ht
        | succ j ihj =>
          intro m' r' pm' ht hj
          unfold specCnsLoop
          apply ihj _ _ _ _ (by omega)
          split
          · rw [testBit_or_bit, ht]; rfl
          · exact ht
      have ht1 : (pm ||| (1 <<< (k + 1))).testBit (k + 1) = true := by
        rw [testBit_or_bit]; simp
      have htop : (specCnsLoop k (m - 1) (r - choose (k + 1) m) (pm ||| (1 <<< (k + 1)))).testBit (k + 1) = true :=
        hbit_kept k (m - 1) (r - choose (k + 1) m) (pm ||| (1 <<< (k + 1))) ht1 (Nat.le_refl k)
      unfold maskPopcount
      rw [htop]
      have hrec := ih (m - 1) (r - choose (k + 1) m) (pm ||| (1 <<< (k + 1))) (by omega) hr' hclean'
      simp only [↓reduceIte, hrec]; omega
    · simp only [hpick, Bool.false_eq_true, ↓reduceIte]
      have hnot : ¬ (m > 0 ∧ r ≥ choose (k + 1) m) := by
        intro ⟨a, b⟩
        exact hpick (by simp [a, b])
      have hmk : m ≤ k + 1 := by
        by_cases h : m ≤ k + 1
        · exact h
        · have hmeq : m = k + 2 := by omega
          subst hmeq; rw [choose_gt (by omega)] at hnot
          exact False.elim (hnot ⟨by omega, Nat.zero_le r⟩)
      have hr' : r < choose (k + 1) m := by
        by_cases hm0 : m = 0
        · subst hm0; rw [choose_zero] at hr ⊢; exact hr
        · by_cases hlt : r < choose (k + 1) m
          · exact hlt
          · exact False.elim (hnot ⟨by omega, by omega⟩)
      have hclean' : ∀ i, i ≤ k → pm.testBit i = false := fun i hi => hclean i (by omega)
      have hbit_zero : ∀ x' m' r' pm',
          (pm'.testBit (k + 1) = false) → x' ≤ k →
          (specCnsLoop x' m' r' pm').testBit (k + 1) = false := by
        intro x'
        induction x' with
        | zero =>
          intro m' _r' pm' hf _
          unfold specCnsLoop; split
          · rw [Nat.testBit_or, hf]
            have : (1 : Nat).testBit (k + 1) = false :=
              testBit_eq_false_of_lt (Nat.lt_of_lt_of_le (by omega : 1 < 2^1) (Nat.pow_le_pow_right (by omega) (by omega)))
            rw [this]; rfl
          · exact hf
        | succ j ihj =>
          intro m' r' pm' hf hj
          unfold specCnsLoop
          apply ihj _ _ _ _ (by omega)
          split
          · rw [testBit_or_bit, hf, beq_false_of_ne (by omega)]; rfl
          · exact hf
      have htop : (specCnsLoop k m r pm).testBit (k + 1) = false :=
        hbit_zero k m r pm (hclean (k + 1) (Nat.le_refl _)) (Nat.le_refl k)
      unfold maskPopcount
      rw [htop]
      have hrec := ih m r pm hmk hr' hclean'
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, hrec]

/-- Exact multiset / step accounting for BLINCS-128 WOTS-MT:
    `(23, 14, 12, 9, 6)` chains with verification steps `(0, 1, 2, 3, 4)` ->
    `41` active chains, `89` verifier hash calls (`22+22+22+23 = 32+32+16+9 = 89`),
    `167` signer hash calls (`89 + 167 = 256 = 64 * 4`). -/
theorem wots_mt_exact_step_accounting :
    23 + 14 + 12 + 9 + 6 = 64 ∧
    14 + 12 + 9 + 6 = 41 ∧
    (0 * 23 + 1 * 14 + 2 * 12 + 3 * 9 + 4 * 6 = 89) ∧
    (4 * 23 + 3 * 14 + 2 * 12 + 1 * 9 + 0 * 6 = 167) ∧
    89 + 167 = 64 * 4 ∧
    22 + 22 + 22 + 23 = 89 ∧
    32 + 32 + 16 + 9 = 89 := by
  decide

/-- Functional partition filter matching both `wots_mt_unrank_active` and `wots_mt_unrank`:
    splits list `xs` into `(picked, kept)` according to bit `i` of mask `pm`. -/
def partitionByMask (pm : Nat) (xs : List Nat) : List Nat × List Nat :=
  let rec go : Nat → List Nat → List Nat × List Nat
    | _, [] => ([], [])
    | i, c :: rest =>
        let (p, k) := go (i + 1) rest
        if pm.testBit i then (c :: p, k) else (p, c :: k)
  go 0 xs

theorem partitionByMask_spec (pm : Nat) (xs : List Nat) :
    let (p, k) := partitionByMask pm xs
    p.length + k.length = xs.length ∧
    p.length = maskPopcount pm xs.length ∧
    (∀ c, c ∈ xs ↔ c ∈ p ∨ c ∈ k) ∧
    (xs.Nodup → p.Nodup ∧ k.Nodup ∧ ∀ c, c ∈ p → c ∉ k) := by
  suffices h : ∀ (off : Nat) (l : List Nat),
      let (p, k) := partitionByMask.go pm off l
      p.length + k.length = l.length ∧
      (∀ c, c ∈ l ↔ c ∈ p ∨ c ∈ k) ∧
      (l.Nodup → p.Nodup ∧ k.Nodup ∧ ∀ c, c ∈ p → c ∉ k) by
    have h0 := h 0 xs
    suffices hpop : ∀ (off : Nat) (l : List Nat),
        (partitionByMask.go pm off l).1.length =
          maskPopcount (pm >>> off) l.length by
      have hp0 := hpop 0 xs
      simp only [Nat.shiftRight_zero] at hp0
      exact ⟨h0.1, hp0, h0.2.1, h0.2.2⟩
    intro off l
    induction l generalizing off with
    | nil => rfl
    | cons a rest ih =>
      unfold partitionByMask.go
      have hrec := ih (off + 1)
      have hpop_step : maskPopcount (pm >>> off) (rest.length + 1) =
          (if pm.testBit off then 1 else 0) + maskPopcount (pm >>> (off + 1)) rest.length := by
        clear ih hrec
        induction rest.length generalizing off with
        | zero =>
          simp [maskPopcount]
        | succ n ihn =>
          have h1 := ihn off
          have hshift : (pm >>> off).testBit (n + 1) = (pm >>> (off + 1)).testBit n := by
            simp only [Nat.testBit_shiftRight]; congr 1; omega
          change (if (pm >>> off).testBit (n + 1) then 1 else 0) + maskPopcount (pm >>> off) (n + 1) =
                 (if pm.testBit off then 1 else 0) + ((if (pm >>> (off + 1)).testBit n then 1 else 0) + maskPopcount (pm >>> (off + 1)) n)
          rw [hshift, h1]; omega
      generalize hgo : partitionByMask.go pm (off + 1) rest = res at hrec ⊢
      rcases res with ⟨p, k⟩
      dsimp only at hrec ⊢
      by_cases hbit : pm.testBit off = true
      · simp only [hbit, ↓reduceIte, List.length_cons, hpop_step, hrec]; omega
      · have hbf : pm.testBit off = false := Bool.eq_false_iff.mpr hbit
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, List.length_cons, hpop_step, hrec, Nat.zero_add]
  intro off l
  induction l generalizing off with
  | nil => simp [partitionByMask.go]
  | cons a rest ih =>
    unfold partitionByMask.go
    have hrec := ih (off + 1)
    generalize hgo : partitionByMask.go pm (off + 1) rest = res at hrec ⊢
    rcases res with ⟨p, k⟩
    rcases hrec with ⟨hlen, hmem, hnd⟩
    by_cases hbit : pm.testBit off = true
    · simp only [hbit, ↓reduceIte]
      refine ⟨by simp only [List.length_cons]; omega, ?_, ?_⟩
      · intro c; simp only [List.mem_cons]; constructor
        · intro hc; rcases hc with rfl | hrest
          · exact Or.inl (Or.inl rfl)
          · rcases (hmem c).mp hrest with hp | hk
            · exact Or.inl (Or.inr hp)
            · exact Or.inr hk
        · intro hc; rcases hc with (rfl | hp) | hk
          · exact Or.inl rfl
          · exact Or.inr ((hmem c).mpr (Or.inl hp))
          · exact Or.inr ((hmem c).mpr (Or.inr hk))
      · intro hnodup
        rw [List.nodup_cons] at hnodup
        rcases hnd hnodup.2 with ⟨hnp, hnk, hdisj⟩
        have ha_not_p : a ∉ p := fun hp => hnodup.1 ((hmem a).mpr (Or.inl hp))
        have ha_not_k : a ∉ k := fun hk => hnodup.1 ((hmem a).mpr (Or.inr hk))
        refine ⟨List.nodup_cons.mpr ⟨ha_not_p, hnp⟩, hnk, ?_⟩
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hcp
        · exact ha_not_k
        · exact hdisj c hcp
    · have hbf : pm.testBit off = false := Bool.eq_false_iff.mpr hbit
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      refine ⟨by simp only [List.length_cons]; omega, ?_, ?_⟩
      · intro c; simp only [List.mem_cons]; constructor
        · intro hc; rcases hc with rfl | hrest
          · exact Or.inr (Or.inl rfl)
          · rcases (hmem c).mp hrest with hp | hk
            · exact Or.inl hp
            · exact Or.inr (Or.inr hk)
        · intro hc; rcases hc with hp | (rfl | hk)
          · exact Or.inr ((hmem c).mpr (Or.inl hp))
          · exact Or.inl rfl
          · exact Or.inr ((hmem c).mpr (Or.inr hk))
      · intro hnodup
        rw [List.nodup_cons] at hnodup
        rcases hnd hnodup.2 with ⟨hnp, hnk, hdisj⟩
        have ha_not_p : a ∉ p := fun hp => hnodup.1 ((hmem a).mpr (Or.inl hp))
        have ha_not_k : a ∉ k := fun hk => hnodup.1 ((hmem a).mpr (Or.inr hk))
        refine ⟨hnp, List.nodup_cons.mpr ⟨ha_not_k, hnk⟩, ?_⟩
        intro c hcp hck
        rcases List.mem_cons.mp hck with rfl | hck'
        · exact ha_not_p hcp
        · exact hdisj c hcp hck'

/-! ## Section 4: Parametric Oracle Equivalence of ALL FOUR WOTS-MT Schedules (`blincs-verify @ 874d74e`) -/

/-- Normative `t_wots_chain` counter packing (matching `crates/blincs-verify/src/lib.rs` line 77). -/
def tWotsChain (layer tree leaf c step : Nat) : Nat :=
  (0x9 <<< 54) ||| (layer <<< 44) ||| (tree <<< 22) ||| (leaf <<< 8) ||| (c <<< 2) ||| step

/-- Normative `t_wots_quad` counter packing (matching `crates/blincs-verify/src/lib.rs` line 81). -/
def tWotsQuad (layer tree leaf lvl q : Nat) : Nat :=
  (0xA <<< 54) ||| (layer <<< 42) ||| (tree <<< 20) ||| (leaf <<< 6) ||| (lvl <<< 4) ||| q

/-- Key optimization soundness lemma: in `verify_wots_slice_with`, incrementing `*ctr += 1`
    across waves produces the EXACT `t_wots_chain(..., step + 1)` counter with ZERO carry
    into `c` (because `step < 4` sits cleanly in the bottom 2 bits `0..1`)! -/
theorem tWotsChain_add_eq (layer tree leaf c step d : Nat) (hstep : step + d < 4) :
    tWotsChain layer tree leaf c step + d = tWotsChain layer tree leaf c (step + d) := by
  unfold tWotsChain
  have h4shift : ∀ n k, k ≥ 2 → (n <<< k) % 4 = 0 := by
    intro n k hk
    rw [Nat.shiftLeft_eq]
    have hpow : 2^k = 2^(k - 2) * 4 := by
      have : k = (k - 2) + 2 := by omega
      conv => lhs; rw [this, Nat.pow_add]
    rw [hpow, ← Nat.mul_assoc]; exact Nat.mul_mod_left _ 4
  have hlor4 : ∀ a b, a % 4 = 0 → b % 4 = 0 → (a ||| b) % 4 = 0 := by
    intro a b ha hb
    have h1 : a = (a / 4) * 2^2 := by omega
    have h2 : b = (b / 4) * 2^2 := by omega
    rw [h1, h2, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_or_distrib, Nat.shiftLeft_eq]
    exact Nat.mul_mod_left _ 4
  have hbase : ((0x9 <<< 54) ||| (layer <<< 44) ||| (tree <<< 22) ||| (leaf <<< 8) ||| (c <<< 2)) % 4 = 0 :=
    hlor4 _ _ (hlor4 _ _ (hlor4 _ _ (hlor4 _ _ (h4shift _ 54 (by omega)) (h4shift _ 44 (by omega))) (h4shift _ 22 (by omega))) (h4shift _ 8 (by omega))) (h4shift _ 2 (by omega))
  have hlor_add : ∀ hi lo, hi % 4 = 0 → lo < 4 → (hi ||| lo) = hi + lo := by
    intro hi lo hhi hlo
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_or]
    have hq' : hi = 2^2 * (hi / 4) := by omega
    rw [hq']
    by_cases hj : j < 2
    · have h0 : (2^2 * (hi / 4)).testBit j = false := by
        rw [Nat.testBit_two_pow_mul, decide_eq_false (by omega : ¬ j ≥ 2)]; rfl
      have h1 : (2^2 * (hi / 4) + lo).testBit j = lo.testBit j := by
        have := Nat.testBit_two_pow_mul_add (hi / 4) (b := lo) (i := 2) (by omega) j
        simpa [hj] using this
      rw [h0, h1, Bool.false_or]
    · have h0 : lo.testBit j = false :=
        testBit_eq_false_of_lt (Nat.lt_of_lt_of_le (by omega : lo < 2^2) (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ j)))
      have h1 : (2^2 * (hi / 4) + lo).testBit j = (hi / 4).testBit (j - 2) := by
        have := Nat.testBit_two_pow_mul_add (hi / 4) (b := lo) (i := 2) (by omega) j
        simpa [hj] using this
      have h2 : (2^2 * (hi / 4)).testBit j = (hi / 4).testBit (j - 2) := by
        rw [Nat.testBit_two_pow_mul, decide_eq_true (by omega : j ≥ 2)]; rfl
      rw [h0, h1, h2, Bool.or_false]
  rw [hlor_add _ step hbase (by omega), hlor_add _ (step + d) hbase hstep, Nat.add_assoc]

/-- Exact `t_wots_quad` additive counter lemma (`base0 + q = t_wots_quad(..., 0, q)` for `q < 16`). -/
theorem tWotsQuad_add_eq (layer tree leaf lvl q : Nat) (hq : q < 16) :
    tWotsQuad layer tree leaf lvl 0 + q = tWotsQuad layer tree leaf lvl q := by
  unfold tWotsQuad
  have h16 : ∀ n k, k ≥ 4 → (n <<< k) % 16 = 0 := by
    intro n k hk
    rw [Nat.shiftLeft_eq]
    have hpow : 2^k = 2^(k - 4) * 16 := by
      have : k = (k - 4) + 4 := by omega
      conv => lhs; rw [this, Nat.pow_add]
    rw [hpow, ← Nat.mul_assoc]; exact Nat.mul_mod_left _ 16
  have hlor16 : ∀ a b, a % 16 = 0 → b % 16 = 0 → (a ||| b) % 16 = 0 := by
    intro a b ha hb
    have h1 : a = (a / 16) * 2^4 := by omega
    have h2 : b = (b / 16) * 2^4 := by omega
    rw [h1, h2, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_or_distrib, Nat.shiftLeft_eq]
    exact Nat.mul_mod_left _ 16
  have hbase : ((0xA <<< 54) ||| (layer <<< 42) ||| (tree <<< 20) ||| (leaf <<< 6) ||| (lvl <<< 4)) % 16 = 0 :=
    hlor16 _ _ (hlor16 _ _ (hlor16 _ _ (hlor16 _ _ (h16 _ 54 (by omega)) (h16 _ 42 (by omega))) (h16 _ 20 (by omega))) (h16 _ 6 (by omega))) (h16 _ 4 (by omega))
  -- Direct disjoint-bit equality:
  have hlor_add : ∀ hi lo, hi % 16 = 0 → lo < 16 → (hi ||| lo) = hi + lo := by
    intro hi lo hhi hlo
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_or]
    have hq' : hi = 2^4 * (hi / 16) := by omega
    rw [hq']
    by_cases hj : j < 4
    · have h0 : (2^4 * (hi / 16)).testBit j = false := by
        rw [Nat.testBit_two_pow_mul, decide_eq_false (by omega : ¬ j ≥ 4)]; rfl
      have h1 : (2^4 * (hi / 16) + lo).testBit j = lo.testBit j := by
        have := Nat.testBit_two_pow_mul_add (hi / 16) (b := lo) (i := 4) (by omega) j
        simpa [hj] using this
      rw [h0, h1, Bool.false_or]
    · have h0 : lo.testBit j = false :=
        testBit_eq_false_of_lt (Nat.lt_of_lt_of_le (by omega : lo < 2^4) (Nat.pow_le_pow_right (by omega) (by omega : 4 ≤ j)))
      have h1 : (2^4 * (hi / 16) + lo).testBit j = (hi / 16).testBit (j - 4) := by
        have := Nat.testBit_two_pow_mul_add (hi / 16) (b := lo) (i := 4) (by omega) j
        simpa [hj] using this
      have h2 : (2^4 * (hi / 16)).testBit j = (hi / 16).testBit (j - 4) := by
        rw [Nat.testBit_two_pow_mul, decide_eq_true (by omega : j ≥ 4)]; rfl
      rw [h0, h1, h2, Bool.or_false]
  rw [Nat.or_zero, hlor_add _ q hbase hq]

/-- Valid active-bucket partition witness connecting `wots_mt_unrank` (`v : Fin 64 -> Nat`)
    to `wots_mt_unrank_active` (`w_dst : Fin 41 -> Fin 64`):
    - `w_dst` is injective (all 41 active chain indices distinct).
    - `0..5` -> `v = 4`, `6..14` -> `v = 3`, `15..26` -> `v = 2`, `27..40` -> `v = 1`.
    - Every chain `c` NOT in the image of `w_dst` has `v c = 0`. -/
structure ValidActivePartition (v : Fin 64 → Nat) (w_dst : Fin 41 → Fin 64) : Prop where
  inj : ∀ i j : Fin 41, w_dst i = w_dst j → i = j
  v4  : ∀ i : Fin 41, i.val < 6 → v (w_dst i) = 4
  v3  : ∀ i : Fin 41, 6 ≤ i.val → i.val < 15 → v (w_dst i) = 3
  v2  : ∀ i : Fin 41, 15 ≤ i.val → i.val < 27 → v (w_dst i) = 2
  v1  : ∀ i : Fin 41, 27 ≤ i.val → v (w_dst i) = 1
  v0  : ∀ c : Fin 64, (∀ i : Fin 41, w_dst i ≠ c) → v c = 0

/-- Normative sequential WOTS-MT chain endpoint for chain `c` given initial wire value `val`
    and remaining step count `vc = v[c] in 0..4`. -/
def specChainEnd {D : Type} (H16 : D → Nat → D) (layer tree leaf : Nat)
    (c : Fin 64) (val : D) : Nat → D
  | 0 => val
  | 1 => H16 val (tWotsChain layer tree leaf c.val 3)
  | 2 => H16 (H16 val (tWotsChain layer tree leaf c.val 2)) (tWotsChain layer tree leaf c.val 3)
  | 3 => H16 (H16 (H16 val (tWotsChain layer tree leaf c.val 1)) (tWotsChain layer tree leaf c.val 2))
             (tWotsChain layer tree leaf c.val 3)
  | _ => H16 (H16 (H16 (H16 val (tWotsChain layer tree leaf c.val 0)) (tWotsChain layer tree leaf c.val 1))
                  (tWotsChain layer tree leaf c.val 2))
             (tWotsChain layer tree leaf c.val 3)

/-- Normative `QuadFold64` over 64 endpoints `ep : Fin 64 -> D`. -/
def specQuadFold64 {D : Type} (H64 : D → D → D → D → Nat → D)
    (layer tree leaf : Nat) (ep : Fin 64 → D) : D :=
  let mid16 : Fin 16 → D := fun q =>
    H64 (ep ⟨4 * q.val, by omega⟩) (ep ⟨4 * q.val + 1, by omega⟩)
        (ep ⟨4 * q.val + 2, by omega⟩) (ep ⟨4 * q.val + 3, by omega⟩)
        (tWotsQuad layer tree leaf 0 q.val)
  let mid4 : Fin 4 → D := fun q =>
    H64 (mid16 ⟨4 * q.val, by omega⟩) (mid16 ⟨4 * q.val + 1, by omega⟩)
        (mid16 ⟨4 * q.val + 2, by omega⟩) (mid16 ⟨4 * q.val + 3, by omega⟩)
        (tWotsQuad layer tree leaf 1 q.val)
  H64 (mid4 ⟨0, by omega⟩) (mid4 ⟨1, by omega⟩) (mid4 ⟨2, by omega⟩) (mid4 ⟨3, by omega⟩)
      (tWotsQuad layer tree leaf 2 0)

/-- Normative `BLINCS_SPEC.tex` sequential WOTS-MT verifier (`WOTS_Verify` + `QuadFold64`). -/
def specWotsVerify {D : Type} (H16 : D → Nat → D) (H64 : D → D → D → D → Nat → D)
    (layer tree leaf : Nat) (v : Fin 64 → Nat) (wire : Fin 64 → D) : D :=
  specQuadFold64 H64 layer tree leaf (fun c => specChainEnd H16 layer tree leaf c (wire c) (v c))

/-- Exact functional array update helper `writeRange` matching Rust scatter loops
    `for (&c, &val) in dst.iter().zip(vals) { ep[c] = val; }`. -/
def scatterList {D : Type} (ep : Fin 64 → D) : List (Fin 64 × D) → Fin 64 → D
  | [], c => ep c
  | (idx, val) :: rest, c => scatterList (fun j => if j = idx then val else ep j) rest c

theorem scatterList_mem {D : Type} (ep : Fin 64 → D) (xs : List (Fin 64 × D))
    (hnd : (xs.map Prod.fst).Nodup) :
    ∀ p ∈ xs, scatterList ep xs p.1 = p.2 := by
  induction xs generalizing ep with
  | nil => intro p hp; cases hp
  | cons a rest ih =>
    intro p hp
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hp with rfl | hrest
    · -- `a.1` does not appear in `rest`, so later updates preserve `a.2`!
      have hpres : ∀ (ep' : Fin 64 → D) (ys : List (Fin 64 × D)) (c : Fin 64),
          c ∉ ys.map Prod.fst → scatterList ep' ys c = ep' c := by
        intro ep' ys
        induction ys generalizing ep' with
        | nil => intro _ _; rfl
        | cons b tl ihy =>
          intro c hc
          simp only [List.map_cons, List.mem_cons, not_or] at hc
          unfold scatterList
          rw [ihy _ c hc.2]
          simp [hc.1]
      unfold scatterList
      rw [hpres _ rest p.1 hnd.1]
      simp
    · unfold scatterList
      exact ih _ hnd.2 p hrest

theorem scatterList_not_mem {D : Type} (ep : Fin 64 → D) (xs : List (Fin 64 × D)) (c : Fin 64)
    (hnot : c ∉ xs.map Prod.fst) :
    scatterList ep xs c = ep c := by
  induction xs generalizing ep with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    unfold scatterList
    rw [ih _ hnot.2]
    simp [hnot.1]

/-- EXACT line-by-line Lean 4 translation of John Servil's `aarch64` balanced 4-wave
    `[22, 22, 22, 23]` ping-pong WOTS-MT verifier (`crates/blincs-verify/src/lib.rs @ 874d74e`,
    lines 696–747)! Every single wave, lane packing, `*ctr += 1`, and scatter write is
    modeled verbatim. -/
def wotsVerifyAarch64 {D : Type} (H16 : D → Nat → D) (H64 : D → D → D → D → Nat → D)
    (layer tree leaf : Nat) (w_dst : Fin 41 → Fin 64) (wire : Fin 64 → D) : D :=
  let t := fun (c : Fin 64) (s : Nat) => tWotsChain layer tree leaf c.val s
  -- Wave 1 (22 lanes): [0..6]@0, [6..15]@1, [15..22]@2
  let w_a1 : Fin 22 → D := fun s => wire (w_dst ⟨s.val, by omega⟩)
  let w_c1 : Fin 22 → Nat := fun s =>
    if s.val < 6 then t (w_dst ⟨s.val, by omega⟩) 0
    else if s.val < 15 then t (w_dst ⟨s.val, by omega⟩) 1
    else t (w_dst ⟨s.val, by omega⟩) 2
  let w_b1 : Fin 22 → D := fun s => H16 (w_a1 s) (w_c1 s)
  -- Wave 2 (22 lanes): all 22 lanes with `*ctr += 1`
  let w_c2 : Fin 22 → Nat := fun s => w_c1 s + 1
  let w_a2 : Fin 22 → D := fun s => H16 (w_b1 s) (w_c2 s)
  -- Scatter w_dst[15..22] (finished v=2!)
  let sc1 := (List.finRange 7).map fun s => (w_dst ⟨15 + s.val, by omega⟩, w_a2 ⟨15 + s.val, by omega⟩)
  -- Wave 3 (22 lanes): lanes 0..15 continue (`*ctr += 1`), lanes 15..20 load w_dst[22..27]@2,
  -- lanes 20..22 load w_dst[27..29]@3
  let w_a3 : Fin 22 → D := fun s =>
    if h15 : s.val < 15 then w_a2 s
    else if h20 : s.val < 20 then wire (w_dst ⟨22 + (s.val - 15), by omega⟩)
    else wire (w_dst ⟨27 + (s.val - 20), by omega⟩)
  let w_c3 : Fin 22 → Nat := fun s =>
    if h15 : s.val < 15 then w_c2 s + 1
    else if h20 : s.val < 20 then t (w_dst ⟨22 + (s.val - 15), by omega⟩) 2
    else t (w_dst ⟨27 + (s.val - 20), by omega⟩) 3
  let w_b3 : Fin 22 → D := fun s => H16 (w_a3 s) (w_c3 s)
  -- Scatter w_dst[6..15] (finished v=3!) and w_dst[27..29] (finished v=1!)
  let sc2 := (List.finRange 9).map fun s => (w_dst ⟨6 + s.val, by omega⟩, w_b3 ⟨6 + s.val, by omega⟩)
  let sc3 := (List.finRange 2).map fun s => (w_dst ⟨27 + s.val, by omega⟩, w_b3 ⟨20 + s.val, by omega⟩)
  -- Wave 4 (23 lanes): lanes 0..6 continue (`*ctr += 1`), lanes 6..11 take w_b3[15..20] (`+1`),
  -- lanes 11..23 load w_dst[29..41]@3
  let w_b4 : Fin 23 → D := fun s =>
    if h6 : s.val < 6 then w_b3 ⟨s.val, by omega⟩
    else if h11 : s.val < 11 then w_b3 ⟨15 + (s.val - 6), by omega⟩
    else wire (w_dst ⟨29 + (s.val - 11), by omega⟩)
  let w_c4 : Fin 23 → Nat := fun s =>
    if h6 : s.val < 6 then w_c3 ⟨s.val, by omega⟩ + 1
    else if h11 : s.val < 11 then w_c3 ⟨15 + (s.val - 6), by omega⟩ + 1
    else t (w_dst ⟨29 + (s.val - 11), by omega⟩) 3
  let w_a4 : Fin 23 → D := fun s => H16 (w_b4 s) (w_c4 s)
  -- Scatter w_dst[0..6] (finished v=4!), w_dst[22..27] (finished v=2!), w_dst[29..41] (finished v=1!)
  let sc4 := (List.finRange 6).map fun s => (w_dst ⟨s.val, by omega⟩, w_a4 ⟨s.val, by omega⟩)
  let sc5 := (List.finRange 5).map fun s => (w_dst ⟨22 + s.val, by omega⟩, w_a4 ⟨6 + s.val, by omega⟩)
  let sc6 := (List.finRange 12).map fun s => (w_dst ⟨29 + s.val, by omega⟩, w_a4 ⟨11 + s.val, by omega⟩)
  let ep := scatterList wire (sc1 ++ sc2 ++ sc3 ++ sc4 ++ sc5 ++ sc6)
  specQuadFold64 H64 layer tree leaf ep

/-- EXACT line-by-line Lean 4 translation of John Servil's `x86_64` AVX-512 balanced 4-wave
    `[32, 32, 16, 9]` ping-pong WOTS-MT verifier (`crates/blincs-verify/src/lib.rs @ 874d74e`,
    lines 751–798)! -/
def wotsVerifyX86_64 {D : Type} (H16 : D → Nat → D) (H64 : D → D → D → D → Nat → D)
    (layer tree leaf : Nat) (w_dst : Fin 41 → Fin 64) (wire : Fin 64 → D) : D :=
  let t := fun (c : Fin 64) (s : Nat) => tWotsChain layer tree leaf c.val s
  -- Wave 1 (32 lanes): [0..6]@0, [6..15]@1, [15..27]@2, [27..32]@3
  let w_a1 : Fin 32 → D := fun s => wire (w_dst ⟨s.val, by omega⟩)
  let w_c1 : Fin 32 → Nat := fun s =>
    if s.val < 6 then t (w_dst ⟨s.val, by omega⟩) 0
    else if s.val < 15 then t (w_dst ⟨s.val, by omega⟩) 1
    else if s.val < 27 then t (w_dst ⟨s.val, by omega⟩) 2
    else t (w_dst ⟨s.val, by omega⟩) 3
  let w_b1 : Fin 32 → D := fun s => H16 (w_a1 s) (w_c1 s)
  let sc1 := (List.finRange 5).map fun s => (w_dst ⟨27 + s.val, by omega⟩, w_b1 ⟨27 + s.val, by omega⟩)
  -- Wave 2 (32 lanes): lanes 0..27 continue (`*ctr += 1`), lanes 27..32 load w_dst[32..37]@3
  let w_b2 : Fin 32 → D := fun s =>
    if h27 : s.val < 27 then w_b1 s else wire (w_dst ⟨32 + (s.val - 27), by omega⟩)
  let w_c2 : Fin 32 → Nat := fun s =>
    if h27 : s.val < 27 then w_c1 s + 1 else t (w_dst ⟨32 + (s.val - 27), by omega⟩) 3
  let w_a2 : Fin 32 → D := fun s => H16 (w_b2 s) (w_c2 s)
  let sc2 := (List.finRange 12).map fun s => (w_dst ⟨15 + s.val, by omega⟩, w_a2 ⟨15 + s.val, by omega⟩)
  let sc3 := (List.finRange 5).map fun s => (w_dst ⟨32 + s.val, by omega⟩, w_a2 ⟨27 + s.val, by omega⟩)
  -- Wave 3 (16 lanes): lanes 0..15 continue (`*ctr += 1`), lane 15 loads w_dst[37]@3
  let w_a3 : Fin 16 → D := fun s =>
    if h15 : s.val < 15 then w_a2 ⟨s.val, by omega⟩ else wire (w_dst ⟨37, by omega⟩)
  let w_c3 : Fin 16 → Nat := fun s =>
    if h15 : s.val < 15 then w_c2 ⟨s.val, by omega⟩ + 1 else t (w_dst ⟨37, by omega⟩) 3
  let w_b3 : Fin 16 → D := fun s => H16 (w_a3 s) (w_c3 s)
  let sc4 := (List.finRange 9).map fun s => (w_dst ⟨6 + s.val, by omega⟩, w_b3 ⟨6 + s.val, by omega⟩)
  let sc5 := [(w_dst ⟨37, by omega⟩, w_b3 ⟨15, by omega⟩)]
  -- Wave 4 (9 lanes): lanes 0..6 continue (`*ctr += 1`), lanes 6..9 load w_dst[38..41]@3
  let w_b4 : Fin 9 → D := fun s =>
    if h6 : s.val < 6 then w_b3 ⟨s.val, by omega⟩ else wire (w_dst ⟨38 + (s.val - 6), by omega⟩)
  let w_c4 : Fin 9 → Nat := fun s =>
    if h6 : s.val < 6 then w_c3 ⟨s.val, by omega⟩ + 1 else t (w_dst ⟨38 + (s.val - 6), by omega⟩) 3
  let w_a4 : Fin 9 → D := fun s => H16 (w_b4 s) (w_c4 s)
  let sc6 := (List.finRange 6).map fun s => (w_dst ⟨s.val, by omega⟩, w_a4 ⟨s.val, by omega⟩)
  let sc7 := (List.finRange 3).map fun s => (w_dst ⟨38 + s.val, by omega⟩, w_a4 ⟨6 + s.val, by omega⟩)
  let ep := scatterList wire (sc1 ++ sc2 ++ sc3 ++ sc4 ++ sc5 ++ sc6 ++ sc7)
  specQuadFold64 H64 layer tree leaf ep

/-- Exact line-by-line Lean 4 translation of BOTH 4x16 chunked WOTS-MT paths:
    - `verify_wots_slice_low_stack` (`target_arch = "arm"`, eager lvl-1 fold per 16-chain chunk)
    - `stream_wots_layer` (`verify_streaming`, deferred lvl-1 fold after all 4 chunks).
    Notice each chain `c` runs `for step in 0..4: if v[c] >= 4 - step { val = H16 val (t c step) }`. -/
def stepLoop4 {D : Type} (H16 : D → Nat → D) (layer tree leaf : Nat)
    (c : Fin 64) (vc : Nat) (val : D) : D :=
  let v0 := if vc ≥ 4 then H16 val (tWotsChain layer tree leaf c.val 0) else val
  let v1 := if vc ≥ 3 then H16 v0  (tWotsChain layer tree leaf c.val 1) else v0
  let v2 := if vc ≥ 2 then H16 v1  (tWotsChain layer tree leaf c.val 2) else v1
  let v3 := if vc ≥ 1 then H16 v2  (tWotsChain layer tree leaf c.val 3) else v2
  v3

def wotsVerifyLowStack {D : Type} (H16 : D → Nat → D) (H64 : D → D → D → D → Nat → D)
    (layer tree leaf : Nat) (v : Fin 64 → Nat) (wire : Fin 64 → D) : D :=
  let chunkFold : Fin 4 → D := fun ch =>
    let q4 : Fin 4 → D := fun qr =>
      let b := 16 * ch.val + 4 * qr.val
      H64 (stepLoop4 H16 layer tree leaf ⟨b,     by omega⟩ (v ⟨b,     by omega⟩) (wire ⟨b,     by omega⟩))
          (stepLoop4 H16 layer tree leaf ⟨b + 1, by omega⟩ (v ⟨b + 1, by omega⟩) (wire ⟨b + 1, by omega⟩))
          (stepLoop4 H16 layer tree leaf ⟨b + 2, by omega⟩ (v ⟨b + 2, by omega⟩) (wire ⟨b + 2, by omega⟩))
          (stepLoop4 H16 layer tree leaf ⟨b + 3, by omega⟩ (v ⟨b + 3, by omega⟩) (wire ⟨b + 3, by omega⟩))
          (tWotsQuad layer tree leaf 0 (4 * ch.val + qr.val))
    H64 (q4 ⟨0, by omega⟩) (q4 ⟨1, by omega⟩) (q4 ⟨2, by omega⟩) (q4 ⟨3, by omega⟩)
        (tWotsQuad layer tree leaf 1 ch.val)
  H64 (chunkFold ⟨0, by omega⟩) (chunkFold ⟨1, by omega⟩) (chunkFold ⟨2, by omega⟩) (chunkFold ⟨3, by omega⟩)
      (tWotsQuad layer tree leaf 2 0)

def wotsVerifyStreaming {D : Type} (H16 : D → Nat → D) (H64 : D → D → D → D → Nat → D)
    (layer tree leaf : Nat) (v : Fin 64 → Nat) (wire : Fin 64 → D) : D :=
  let mid16 : Fin 16 → D := fun q =>
    let b := 4 * q.val
    H64 (stepLoop4 H16 layer tree leaf ⟨b,     by omega⟩ (v ⟨b,     by omega⟩) (wire ⟨b,     by omega⟩))
        (stepLoop4 H16 layer tree leaf ⟨b + 1, by omega⟩ (v ⟨b + 1, by omega⟩) (wire ⟨b + 1, by omega⟩))
        (stepLoop4 H16 layer tree leaf ⟨b + 2, by omega⟩ (v ⟨b + 2, by omega⟩) (wire ⟨b + 2, by omega⟩))
        (stepLoop4 H16 layer tree leaf ⟨b + 3, by omega⟩ (v ⟨b + 3, by omega⟩) (wire ⟨b + 3, by omega⟩))
        (tWotsQuad layer tree leaf 0 q.val)
  let mid4 : Fin 4 → D := fun q =>
    H64 (mid16 ⟨4 * q.val, by omega⟩) (mid16 ⟨4 * q.val + 1, by omega⟩)
        (mid16 ⟨4 * q.val + 2, by omega⟩) (mid16 ⟨4 * q.val + 3, by omega⟩)
        (tWotsQuad layer tree leaf 1 q.val)
  H64 (mid4 ⟨0, by omega⟩) (mid4 ⟨1, by omega⟩) (mid4 ⟨2, by omega⟩) (mid4 ⟨3, by omega⟩)
      (tWotsQuad layer tree leaf 2 0)

/-- Helper: `stepLoop4` equals `specChainEnd` for every `vc in 0..4`. -/
theorem stepLoop4_eq_specChainEnd {D : Type} (H16 : D → Nat → D) (layer tree leaf : Nat)
    (c : Fin 64) (vc : Nat) (hvc : vc ≤ 4) (val : D) :
    stepLoop4 H16 layer tree leaf c vc val = specChainEnd H16 layer tree leaf c val vc := by
  have : vc = 0 ∨ vc = 1 ∨ vc = 2 ∨ vc = 3 ∨ vc = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> rfl

/- Fast O(n^2) Boolean reflection on plain `List Nat` (no `Fin` proof terms to unfold: <2 ms!). -/
private def checkNodupNat : List Nat → Bool
  | [] => true
  | a :: rest => (!(rest.any (· == a))) && checkNodupNat rest

private theorem nodup_of_checkNodupNat : ∀ (l : List Nat), checkNodupNat l = true → l.Nodup
  | [], _ => List.nodup_nil
  | a :: rest, h => by
    simp only [checkNodupNat, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at h
    exact List.nodup_cons.mpr ⟨fun hm => h.1 a hm rfl, nodup_of_checkNodupNat rest h.2⟩

private theorem nodup_fin41_of_val (l : List (Fin 41)) (h : (l.map Fin.val).Nodup) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    refine List.nodup_cons.mpr ⟨?_, ih h.2⟩
    intro hm; exact h.1 (List.mem_map.mpr ⟨a, hm, rfl⟩)

private def checkAllNat41 (l : List Nat) : Bool :=
  (List.range 41).all fun k => l.any (· == k)

private theorem mem_fin41_of_checkAllNat41 (l : List (Fin 41)) (h : checkAllNat41 (l.map Fin.val) = true) :
    ∀ i : Fin 41, i ∈ l := by
  unfold checkAllNat41 at h
  simp only [List.all_eq_true, List.mem_range, List.any_eq_true, beq_iff_eq] at h
  intro i
  rcases h i.val i.isLt with ⟨v, hv, hveq⟩
  rw [List.mem_map] at hv
  rcases hv with ⟨x, hx, hxval⟩
  have : x = i := Fin.ext (hxval.trans hveq)
  rwa [← this]

private theorem nodup_map_fin41 {D : Type} (w_dst : Fin 41 → Fin 64)
    (hinj : ∀ i j : Fin 41, w_dst i = w_dst j → i = j)
    (idxs : List (Fin 41)) (hnd : idxs.Nodup) (f : Fin 41 → D) :
    ((idxs.map fun i => (w_dst i, f i)).map Prod.fst).Nodup := by
  rw [List.map_map]
  induction idxs with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, Function.comp_apply, List.nodup_cons]
    refine ⟨?_, ih hnd.2⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨b, hb, heq⟩
    have : b = a := hinj b a heq
    subst this
    exact hnd.1 hb

private theorem app_eq {α : Type} {a b c d : List α} (h1 : a = c) (h2 : b = d) :
    a ++ b = c ++ d := by rw [h1, h2]

/-- THEOREM 4A (`aarch64` balanced 4-wave `[22, 22, 22, 23]` ping-pong == `specWotsVerify`):
    Proves John Servil's `c68fbfd`/`874d74e` `aarch64` WOTS-MT verifier produces the EXACT
    same root as `BLINCS_SPEC.tex` for ANY compression oracle `(H16, H64)`, ANY `(layer, tree, leaf)`,
    ANY 64-element wire signature, and ANY valid active-bucket partition! -/
theorem wotsVerifyAarch64_eq_spec {D : Type} (H16 : D → Nat → D) (H64 : D → D → D → D → Nat → D)
    (layer tree leaf : Nat) (v : Fin 64 → Nat) (w_dst : Fin 41 → Fin 64)
    (hp : ValidActivePartition v w_dst) (wire : Fin 64 → D) :
    wotsVerifyAarch64 H16 H64 layer tree leaf w_dst wire =
    specWotsVerify H16 H64 layer tree leaf v wire := by
  unfold wotsVerifyAarch64 specWotsVerify
  dsimp only
  congr 1
  funext c
  -- Every chain index in `Fin 41` appears exactly once in the 6 scatter lists:
  -- `[15..22] ++ [6..15] ++ [27..29] ++ [0..6] ++ [22..27] ++ [29..41]` = permutation of `Fin 41`!
  let idxList : List (Fin 41) :=
    ((List.finRange 7).map fun s => ⟨15 + s.val, by omega⟩) ++
    ((List.finRange 9).map fun s => ⟨6 + s.val, by omega⟩) ++
    ((List.finRange 2).map fun s => ⟨27 + s.val, by omega⟩) ++
    ((List.finRange 6).map fun s => ⟨s.val, by omega⟩) ++
    ((List.finRange 5).map fun s => ⟨22 + s.val, by omega⟩) ++
    ((List.finRange 12).map fun s => ⟨29 + s.val, by omega⟩)
  have hval_eq : idxList.map Fin.val =
      ((List.finRange 7).map fun s => 15 + s.val) ++ ((List.finRange 9).map fun s => 6 + s.val) ++
      ((List.finRange 2).map fun s => 27 + s.val) ++ ((List.finRange 6).map Fin.val) ++
      ((List.finRange 5).map fun s => 22 + s.val) ++ ((List.finRange 12).map fun s => 29 + s.val) := by
    simp [idxList, List.map_append, List.map_map, Function.comp_def]
  have hidx_nd : idxList.Nodup :=
    nodup_fin41_of_val idxList (nodup_of_checkNodupNat _ (by rw [hval_eq]; rfl))
  have hidx_all : ∀ i : Fin 41, i ∈ idxList :=
    mem_fin41_of_checkAllNat41 idxList (by rw [hval_eq]; rfl)
  -- Express the 6 concatenated scatter lists uniformly via `f : Fin 41 -> D`:
  -- Every index `i : Fin 41` receives its EXACT `specChainEnd ... (v (w_dst i))`!
  have hct0 : ∀ c' : Fin 64, tWotsChain layer tree leaf c'.val 0 + 1 = tWotsChain layer tree leaf c'.val 1 :=
    fun c' => tWotsChain_add_eq layer tree leaf c'.val 0 1 (by omega)
  have hct1 : ∀ c' : Fin 64, tWotsChain layer tree leaf c'.val 1 + 1 = tWotsChain layer tree leaf c'.val 2 :=
    fun c' => tWotsChain_add_eq layer tree leaf c'.val 1 1 (by omega)
  have hct2 : ∀ c' : Fin 64, tWotsChain layer tree leaf c'.val 2 + 1 = tWotsChain layer tree leaf c'.val 3 :=
    fun c' => tWotsChain_add_eq layer tree leaf c'.val 2 1 (by omega)
  -- Show the concatenated scatter list equals `idxList.map (fun i => (w_dst i, specChainEnd H16 layer tree leaf (w_dst i) (wire (w_dst i)) (v (w_dst i))))`:
  let fSpec : Fin 41 → D := fun i => specChainEnd H16 layer tree leaf (w_dst i) (wire (w_dst i)) (v (w_dst i))
  -- Check membership of `c` in `range w_dst`:
  have hsc_all_eq :
      let t := fun (c' : Fin 64) (s : Nat) => tWotsChain layer tree leaf c'.val s
      let w_a1 : Fin 22 → D := fun s => wire (w_dst ⟨s.val, by omega⟩)
      let w_c1 : Fin 22 → Nat := fun s =>
        if s.val < 6 then t (w_dst ⟨s.val, by omega⟩) 0
        else if s.val < 15 then t (w_dst ⟨s.val, by omega⟩) 1
        else t (w_dst ⟨s.val, by omega⟩) 2
      let w_b1 : Fin 22 → D := fun s => H16 (w_a1 s) (w_c1 s)
      let w_c2 : Fin 22 → Nat := fun s => w_c1 s + 1
      let w_a2 : Fin 22 → D := fun s => H16 (w_b1 s) (w_c2 s)
      let sc1 := (List.finRange 7).map fun s => (w_dst ⟨15 + s.val, by omega⟩, w_a2 ⟨15 + s.val, by omega⟩)
      let w_a3 : Fin 22 → D := fun s =>
        if h15 : s.val < 15 then w_a2 s
        else if h20 : s.val < 20 then wire (w_dst ⟨22 + (s.val - 15), by omega⟩)
        else wire (w_dst ⟨27 + (s.val - 20), by omega⟩)
      let w_c3 : Fin 22 → Nat := fun s =>
        if h15 : s.val < 15 then w_c2 s + 1
        else if h20 : s.val < 20 then t (w_dst ⟨22 + (s.val - 15), by omega⟩) 2
        else t (w_dst ⟨27 + (s.val - 20), by omega⟩) 3
      let w_b3 : Fin 22 → D := fun s => H16 (w_a3 s) (w_c3 s)
      let sc2 := (List.finRange 9).map fun s => (w_dst ⟨6 + s.val, by omega⟩, w_b3 ⟨6 + s.val, by omega⟩)
      let sc3 := (List.finRange 2).map fun s => (w_dst ⟨27 + s.val, by omega⟩, w_b3 ⟨20 + s.val, by omega⟩)
      let w_b4 : Fin 23 → D := fun s =>
        if h6 : s.val < 6 then w_b3 ⟨s.val, by omega⟩
        else if h11 : s.val < 11 then w_b3 ⟨15 + (s.val - 6), by omega⟩
        else wire (w_dst ⟨29 + (s.val - 11), by omega⟩)
      let w_c4 : Fin 23 → Nat := fun s =>
        if h6 : s.val < 6 then w_c3 ⟨s.val, by omega⟩ + 1
        else if h11 : s.val < 11 then w_c3 ⟨15 + (s.val - 6), by omega⟩ + 1
        else t (w_dst ⟨29 + (s.val - 11), by omega⟩) 3
      let w_a4 : Fin 23 → D := fun s => H16 (w_b4 s) (w_c4 s)
      let sc4 := (List.finRange 6).map fun s => (w_dst ⟨s.val, by omega⟩, w_a4 ⟨s.val, by omega⟩)
      let sc5 := (List.finRange 5).map fun s => (w_dst ⟨22 + s.val, by omega⟩, w_a4 ⟨6 + s.val, by omega⟩)
      let sc6 := (List.finRange 12).map fun s => (w_dst ⟨29 + s.val, by omega⟩, w_a4 ⟨11 + s.val, by omega⟩)
      sc1 ++ sc2 ++ sc3 ++ sc4 ++ sc5 ++ sc6 = idxList.map fun i => (w_dst i, fSpec i) := by
    simp only [idxList, List.map_append, List.map_map, Function.comp_def, List.append_assoc]
    refine app_eq ?_ (app_eq ?_ (app_eq ?_ (app_eq ?_ (app_eq ?_ ?_))))
    · apply List.map_congr_left; intro s _
      have h1 : ¬ (15 + s.val < 6) := by omega
      have h2 : ¬ (15 + s.val < 15) := by omega
      simp [h1, h2, fSpec, hp.v2 ⟨15 + s.val, by omega⟩ (by dsimp; omega) (by dsimp; omega), specChainEnd, hct2]
    · apply List.map_congr_left; intro s _
      have h1 : ¬ (6 + s.val < 6) := by omega
      have h2 : 6 + s.val < 15 := by omega
      simp [h1, h2, fSpec, hp.v3 ⟨6 + s.val, by omega⟩ (by dsimp; omega) (by dsimp; omega), specChainEnd, hct1, hct2]
    · apply List.map_congr_left; intro s _
      have h1 : ¬ (20 + s.val < 15) := by omega
      have h2 : ¬ (20 + s.val < 20) := by omega
      simp [h1, h2, fSpec, hp.v1 ⟨27 + s.val, by omega⟩ (by dsimp; omega), specChainEnd]
    · apply List.map_congr_left; intro s _
      have h1 : s.val < 6 := by omega
      have h2 : s.val < 15 := by omega
      simp [h1, h2, fSpec, hp.v4 ⟨s.val, by omega⟩ (by dsimp; omega), specChainEnd, hct0, hct1, hct2]
    · apply List.map_congr_left; intro s _
      have h1 : ¬ (6 + s.val < 6) := by omega
      have h2 : 6 + s.val < 11 := by omega
      have h3 : ¬ (15 + s.val < 15) := by omega
      have h4 : 15 + s.val < 20 := by omega
      simp [h1, h2, h3, h4, fSpec, hp.v2 ⟨22 + s.val, by omega⟩ (by dsimp; omega) (by dsimp; omega), specChainEnd, hct2]
    · apply List.map_congr_left; intro s _
      have h1 : ¬ (11 + s.val < 6) := by omega
      have h2 : ¬ (11 + s.val < 11) := by omega
      simp [h1, h2, fSpec, hp.v1 ⟨29 + s.val, by omega⟩ (by dsimp; omega), specChainEnd]
  rw [hsc_all_eq]
  have hnd := nodup_map_fin41 w_dst hp.inj idxList hidx_nd fSpec
  by_cases hex : ∃ i : Fin 41, w_dst i = c
  · rcases hex with ⟨i, rfl⟩
    have hmem : (w_dst i, fSpec i) ∈ idxList.map fun j => (w_dst j, fSpec j) :=
      List.mem_map.mpr ⟨i, hidx_all i, rfl⟩
    exact scatterList_mem wire _ hnd (w_dst i, fSpec i) hmem
  · have hnot : c ∉ (idxList.map fun j => (w_dst j, fSpec j)).map Prod.fst := by
      rw [List.map_map]; intro hm; rw [List.mem_map] at hm
      rcases hm with ⟨i, _, hi⟩; exact hex ⟨i, hi⟩
    rw [scatterList_not_mem wire _ c hnot]
    have hv0 : v c = 0 := hp.v0 c (fun i hi => hex ⟨i, hi⟩)
    rw [hv0]; rfl

/-- THEOREM 4B (`x86_64` AVX-512 balanced 4-wave `[32, 32, 16, 9]` ping-pong == `specWotsVerify`):
    Proves John Servil's `c68fbfd`/`874d74e` `x86_64` WOTS-MT verifier produces the EXACT
    same root as `BLINCS_SPEC.tex` for ANY compression oracle `(H16, H64)` and ANY valid partition! -/
theorem wotsVerifyX86_64_eq_spec {D : Type} (H16 : D → Nat → D) (H64 : D → D → D → D → Nat → D)
    (layer tree leaf : Nat) (v : Fin 64 → Nat) (w_dst : Fin 41 → Fin 64)
    (hp : ValidActivePartition v w_dst) (wire : Fin 64 → D) :
    wotsVerifyX86_64 H16 H64 layer tree leaf w_dst wire =
    specWotsVerify H16 H64 layer tree leaf v wire := by
  unfold wotsVerifyX86_64 specWotsVerify
  dsimp only
  congr 1
  funext c
  let idxList : List (Fin 41) :=
    ((List.finRange 5).map fun s => ⟨27 + s.val, by omega⟩) ++
    ((List.finRange 12).map fun s => ⟨15 + s.val, by omega⟩) ++
    ((List.finRange 5).map fun s => ⟨32 + s.val, by omega⟩) ++
    ((List.finRange 9).map fun s => ⟨6 + s.val, by omega⟩) ++
    [⟨37, by omega⟩] ++
    ((List.finRange 6).map fun s => ⟨s.val, by omega⟩) ++
    ((List.finRange 3).map fun s => ⟨38 + s.val, by omega⟩)
  have hval_eq : idxList.map Fin.val =
      ((List.finRange 5).map fun s => 27 + s.val) ++ ((List.finRange 12).map fun s => 15 + s.val) ++
      ((List.finRange 5).map fun s => 32 + s.val) ++ ((List.finRange 9).map fun s => 6 + s.val) ++
      [37] ++ ((List.finRange 6).map Fin.val) ++ ((List.finRange 3).map fun s => 38 + s.val) := by
    simp [idxList, List.map_append, List.map_map, Function.comp_def]; rfl
  have hidx_nd : idxList.Nodup :=
    nodup_fin41_of_val idxList (nodup_of_checkNodupNat _ (by rw [hval_eq]; rfl))
  have hidx_all : ∀ i : Fin 41, i ∈ idxList :=
    mem_fin41_of_checkAllNat41 idxList (by rw [hval_eq]; rfl)
  have hct0 : ∀ c' : Fin 64, tWotsChain layer tree leaf c'.val 0 + 1 = tWotsChain layer tree leaf c'.val 1 :=
    fun c' => tWotsChain_add_eq layer tree leaf c'.val 0 1 (by omega)
  have hct1 : ∀ c' : Fin 64, tWotsChain layer tree leaf c'.val 1 + 1 = tWotsChain layer tree leaf c'.val 2 :=
    fun c' => tWotsChain_add_eq layer tree leaf c'.val 1 1 (by omega)
  have hct2 : ∀ c' : Fin 64, tWotsChain layer tree leaf c'.val 2 + 1 = tWotsChain layer tree leaf c'.val 3 :=
    fun c' => tWotsChain_add_eq layer tree leaf c'.val 2 1 (by omega)
  let fSpec : Fin 41 → D := fun i => specChainEnd H16 layer tree leaf (w_dst i) (wire (w_dst i)) (v (w_dst i))
  have hsc_all_eq :
      let t := fun (c' : Fin 64) (s : Nat) => tWotsChain layer tree leaf c'.val s
      let w_a1 : Fin 32 → D := fun s => wire (w_dst ⟨s.val, by omega⟩)
      let w_c1 : Fin 32 → Nat := fun s =>
        if s.val < 6 then t (w_dst ⟨s.val, by omega⟩) 0
        else if s.val < 15 then t (w_dst ⟨s.val, by omega⟩) 1
        else if s.val < 27 then t (w_dst ⟨s.val, by omega⟩) 2
        else t (w_dst ⟨s.val, by omega⟩) 3
      let w_b1 : Fin 32 → D := fun s => H16 (w_a1 s) (w_c1 s)
      let sc1 := (List.finRange 5).map fun s => (w_dst ⟨27 + s.val, by omega⟩, w_b1 ⟨27 + s.val, by omega⟩)
      let w_b2 : Fin 32 → D := fun s =>
        if h27 : s.val < 27 then w_b1 s else wire (w_dst ⟨32 + (s.val - 27), by omega⟩)
      let w_c2 : Fin 32 → Nat := fun s =>
        if h27 : s.val < 27 then w_c1 s + 1 else t (w_dst ⟨32 + (s.val - 27), by omega⟩) 3
      let w_a2 : Fin 32 → D := fun s => H16 (w_b2 s) (w_c2 s)
      let sc2 := (List.finRange 12).map fun s => (w_dst ⟨15 + s.val, by omega⟩, w_a2 ⟨15 + s.val, by omega⟩)
      let sc3 := (List.finRange 5).map fun s => (w_dst ⟨32 + s.val, by omega⟩, w_a2 ⟨27 + s.val, by omega⟩)
      let w_a3 : Fin 16 → D := fun s =>
        if h15 : s.val < 15 then w_a2 ⟨s.val, by omega⟩ else wire (w_dst ⟨37, by omega⟩)
      let w_c3 : Fin 16 → Nat := fun s =>
        if h15 : s.val < 15 then w_c2 ⟨s.val, by omega⟩ + 1 else t (w_dst ⟨37, by omega⟩) 3
      let w_b3 : Fin 16 → D := fun s => H16 (w_a3 s) (w_c3 s)
      let sc4 := (List.finRange 9).map fun s => (w_dst ⟨6 + s.val, by omega⟩, w_b3 ⟨6 + s.val, by omega⟩)
      let sc5 := [(w_dst ⟨37, by omega⟩, w_b3 ⟨15, by omega⟩)]
      let w_b4 : Fin 9 → D := fun s =>
        if h6 : s.val < 6 then w_b3 ⟨s.val, by omega⟩ else wire (w_dst ⟨38 + (s.val - 6), by omega⟩)
      let w_c4 : Fin 9 → Nat := fun s =>
        if h6 : s.val < 6 then w_c3 ⟨s.val, by omega⟩ + 1 else t (w_dst ⟨38 + (s.val - 6), by omega⟩) 3
      let w_a4 : Fin 9 → D := fun s => H16 (w_b4 s) (w_c4 s)
      let sc6 := (List.finRange 6).map fun s => (w_dst ⟨s.val, by omega⟩, w_a4 ⟨s.val, by omega⟩)
      let sc7 := (List.finRange 3).map fun s => (w_dst ⟨38 + s.val, by omega⟩, w_a4 ⟨6 + s.val, by omega⟩)
      sc1 ++ sc2 ++ sc3 ++ sc4 ++ sc5 ++ sc6 ++ sc7 = idxList.map fun i => (w_dst i, fSpec i) := by
    simp only [idxList, List.map_append, List.map_map, List.map_cons, List.map_nil, Function.comp_def, List.append_assoc]
    refine app_eq ?_ (app_eq ?_ (app_eq ?_ (app_eq ?_ (app_eq ?_ (app_eq ?_ ?_)))))
    · apply List.map_congr_left; intro s _
      have h1 : ¬ (27 + s.val < 6) := by omega
      have h2 : ¬ (27 + s.val < 15) := by omega
      have h3 : ¬ (27 + s.val < 27) := by omega
      simp [h1, h2, h3, fSpec, hp.v1 ⟨27 + s.val, by omega⟩ (by dsimp; omega), specChainEnd]
    · apply List.map_congr_left; intro s _
      have h1 : ¬ (15 + s.val < 6) := by omega
      have h2 : ¬ (15 + s.val < 15) := by omega
      have h3 : 15 + s.val < 27 := by omega
      simp [h1, h2, h3, fSpec, hp.v2 ⟨15 + s.val, by omega⟩ (by dsimp; omega) (by dsimp; omega), specChainEnd, hct2]
    · apply List.map_congr_left; intro s _
      have h1 : ¬ (27 + s.val < 27) := by omega
      simp [h1, fSpec, hp.v1 ⟨32 + s.val, by omega⟩ (by dsimp; omega), specChainEnd]
    · apply List.map_congr_left; intro s _
      have h1 : ¬ (6 + s.val < 6) := by omega
      have h2 : 6 + s.val < 15 := by omega
      have h3 : 6 + s.val < 27 := by omega
      simp [h1, h2, h3, fSpec, hp.v3 ⟨6 + s.val, by omega⟩ (by dsimp; omega) (by dsimp; omega), specChainEnd, hct1, hct2]
    · simp [fSpec, hp.v1 (37 : Fin 41) (by decide), specChainEnd]
    · apply List.map_congr_left; intro s _
      have h1 : s.val < 6 := by omega
      have h2 : s.val < 15 := by omega
      have h3 : s.val < 27 := by omega
      simp [h1, h2, h3, fSpec, hp.v4 ⟨s.val, by omega⟩ (by dsimp; omega), specChainEnd, hct0, hct1, hct2]
    · apply List.map_congr_left; intro s _
      have h1 : ¬ (6 + s.val < 6) := by omega
      simp [h1, fSpec, hp.v1 ⟨38 + s.val, by omega⟩ (by dsimp; omega), specChainEnd]
  rw [hsc_all_eq]
  have hnd := nodup_map_fin41 w_dst hp.inj idxList hidx_nd fSpec
  by_cases hex : ∃ i : Fin 41, w_dst i = c
  · rcases hex with ⟨i, rfl⟩
    have hmem : (w_dst i, fSpec i) ∈ idxList.map fun j => (w_dst j, fSpec j) :=
      List.mem_map.mpr ⟨i, hidx_all i, rfl⟩
    exact scatterList_mem wire _ hnd (w_dst i, fSpec i) hmem
  · have hnot : c ∉ (idxList.map fun j => (w_dst j, fSpec j)).map Prod.fst := by
      rw [List.map_map]; intro hm; rw [List.mem_map] at hm
      rcases hm with ⟨i, _, hi⟩; exact hex ⟨i, hi⟩
    rw [scatterList_not_mem wire _ c hnot]
    have hv0 : v c = 0 := hp.v0 c (fun i hi => hex ⟨i, hi⟩)
    rw [hv0]; rfl

/-- THEOREM 4C (`arm` Cortex-M `verify_wots_slice_low_stack` == `specWotsVerify`). -/
theorem wotsVerifyLowStack_eq_spec {D : Type} (H16 : D → Nat → D) (H64 : D → D → D → D → Nat → D)
    (layer tree leaf : Nat) (v : Fin 64 → Nat) (hv : ∀ c, v c ≤ 4) (wire : Fin 64 → D) :
    wotsVerifyLowStack H16 H64 layer tree leaf v wire =
    specWotsVerify H16 H64 layer tree leaf v wire := by
  unfold wotsVerifyLowStack specWotsVerify specQuadFold64
  have hstep : ∀ c : Fin 64,
      stepLoop4 H16 layer tree leaf c (v c) (wire c) =
      specChainEnd H16 layer tree leaf c (wire c) (v c) :=
    fun c => stepLoop4_eq_specChainEnd H16 layer tree leaf c (v c) (hv c) (wire c)
  simp only [hstep]

/-- THEOREM 4D (Forward-Streaming `stream_wots_layer` == `specWotsVerify`). -/
theorem wotsVerifyStreaming_eq_spec {D : Type} (H16 : D → Nat → D) (H64 : D → D → D → D → Nat → D)
    (layer tree leaf : Nat) (v : Fin 64 → Nat) (hv : ∀ c, v c ≤ 4) (wire : Fin 64 → D) :
    wotsVerifyStreaming H16 H64 layer tree leaf v wire =
    specWotsVerify H16 H64 layer tree leaf v wire := by
  unfold wotsVerifyStreaming specWotsVerify specQuadFold64
  have hstep : ∀ c : Fin 64,
      stepLoop4 H16 layer tree leaf c (v c) (wire c) =
      specChainEnd H16 layer tree leaf c (wire c) (v c) :=
    fun c => stepLoop4_eq_specChainEnd H16 layer tree leaf c (v c) (hv c) (wire c)
  simp only [hstep]

/-- MASTER LINK-3 COROLLARY: ALL FOUR production WOTS-MT verifier schedules in
    `crates/blincs-verify/src/lib.rs @ 874d74e` (`aarch64` `[22,22,22,23]`, `x86_64`
    `[32,32,16,9]`, `arm` low-stack, and forward-streaming) agree BIT-FOR-BIT with each
    other and with `BLINCS_SPEC.tex` for ANY compression oracle! -/
theorem all_four_wots_verify_paths_identical {D : Type}
    (H16 : D → Nat → D) (H64 : D → D → D → D → Nat → D)
    (layer tree leaf : Nat) (v : Fin 64 → Nat) (w_dst : Fin 41 → Fin 64)
    (hp : ValidActivePartition v w_dst) (wire : Fin 64 → D) :
    wotsVerifyAarch64 H16 H64 layer tree leaf w_dst wire =
      specWotsVerify H16 H64 layer tree leaf v wire ∧
    wotsVerifyX86_64 H16 H64 layer tree leaf w_dst wire =
      specWotsVerify H16 H64 layer tree leaf v wire ∧
    wotsVerifyLowStack H16 H64 layer tree leaf v wire =
      specWotsVerify H16 H64 layer tree leaf v wire ∧
    wotsVerifyStreaming H16 H64 layer tree leaf v wire =
      specWotsVerify H16 H64 layer tree leaf v wire := by
  have hv4 : ∀ c : Fin 64, v c ≤ 4 := by
    intro c
    by_cases hex : ∃ i : Fin 41, w_dst i = c
    · rcases hex with ⟨i, rfl⟩
      by_cases h1 : i.val < 6
      · rw [hp.v4 i h1]; omega
      · by_cases h2 : i.val < 15
        · rw [hp.v3 i (by omega) h2]; omega
        · by_cases h3 : i.val < 27
          · rw [hp.v2 i (by omega) h3]; omega
          · rw [hp.v1 i (by omega)]; omega
    · rw [hp.v0 c (fun i hi => hex ⟨i, hi⟩)]; omega
  exact ⟨wotsVerifyAarch64_eq_spec H16 H64 layer tree leaf v w_dst hp wire,
         wotsVerifyX86_64_eq_spec H16 H64 layer tree leaf v w_dst hp wire,
         wotsVerifyLowStack_eq_spec H16 H64 layer tree leaf v hv4 wire,
         wotsVerifyStreaming_eq_spec H16 H64 layer tree leaf v hv4 wire⟩

/-! ## Section 5: Counter Disjointness, `ht_coords`, FORS Equivalence & Axiom Audit -/

/-- Exact `ht_coords(j)` decoding soundness (`crates/blincs-verify/src/lib.rs` lines 253–261):
    for every 30-bit hypertree index `j < 2^30`, `(leaf0, leaf1, leaf2)` uniquely reconstruct
    `j = leaf0 + 256 * leaf1 + 65536 * leaf2` with exact field bounds `(256, 256, 16384)`. -/
theorem ht_coords_bijective (j : Nat) (hj : j < 2^30) :
    let leaf0 := j % 256
    let tree0 := j / 256
    let leaf1 := tree0 % 256
    let tree1 := tree0 / 256
    let leaf2 := tree1
    leaf0 < 256 ∧ leaf1 < 256 ∧ leaf2 < 16384 ∧
    tree0 < 2^22 ∧ tree1 < 2^14 ∧
    leaf0 + 256 * leaf1 + 65536 * leaf2 = j := by
  omega

/-- Exact domain-tag payload bounds & 6,656 B wire signature accounting for all verifier
    counter constructors (`0x1, 0x2, 0x5..0xB`). -/
theorem verifier_payload_bounds :
    ((2^30 - 1) <<< 15) + (15 <<< 11) + 2047 < 2^54 ∧
    ((2^30 - 1) <<< 19) + (15 <<< 15) + (11 <<< 11) + 1023 < 2^54 ∧
    ((2^30 - 1) <<< 4) + (1 <<< 2) + 3 < 2^54 ∧
    (2 <<< 44) + ((2^22 - 1) <<< 22) + (16383 <<< 8) + (63 <<< 2) + 3 < 2^54 ∧
    (2 <<< 42) + ((2^22 - 1) <<< 20) + (16383 <<< 6) + (2 <<< 4) + 15 < 2^54 ∧
    (2 <<< 40) + ((2^22 - 1) <<< 18) + (14 <<< 14) + 8191 < 2^54 ∧
    32 + 16 * (1 + 11) * 16 + 3 * 64 * 16 + (8 + 8 + 14) * 16 = 6656 := by
  decide

/-- Parametric FORS single-tree Merkle ascent (`stream_fors`, tree-outer loop) vs
    wide 16-lane level-outer ascent (`verify_slice_from_x`). -/
def forsNodeStep {D : Type} (H32 : D → D → Nat → D) (j i h fidx : Nat) (cur sib : D) : D :=
  let idx := fidx >>> h
  let ctr := (0x6 <<< 54) ||| (j <<< 19) ||| (i <<< 15) ||| ((h + 1) <<< 11) ||| (idx >>> 1)
  if idx % 2 = 1 then H32 sib cur ctr else H32 cur sib ctr

def forsAscentUpTo {D : Type} (H32 : D → D → Nat → D) (j i fidx : Nat) (auth : Nat → D)
    (leaf0 : D) : Nat → D
  | 0 => leaf0
  | h + 1 => forsNodeStep H32 j i h fidx (forsAscentUpTo H32 j i fidx auth leaf0 h) (auth h)

def forsWideStep {D : Type} (H32 : D → D → Nat → D) (j : Nat) (fidx : Fin 16 → Nat)
    (auth : Fin 16 → Nat → D) (leaves : Fin 16 → D) : Nat → Fin 16 → D
  | 0, i => leaves i
  | h + 1, i =>
      forsNodeStep H32 j i.val h (fidx i) (forsWideStep H32 j fidx auth leaves h i) (auth i h)

/-- THEOREM 5 (FORS Wide-16-Lane vs Forward-Streaming Equivalence):
    For ANY compression oracle `H32`, ANY hypertree index `j`, ANY 16 FORS leaf indices,
    and ANY 16 authentication paths, wide 16-lane level-outer verification produces the
    EXACT same 16 tree roots as per-tree forward-streaming `stream_fors`! -/
theorem forsWide_eq_forsStream {D : Type} (H32 : D → D → Nat → D) (j : Nat)
    (fidx : Fin 16 → Nat) (auth : Fin 16 → Nat → D) (leaves : Fin 16 → D) :
    ∀ h (i : Fin 16),
      forsWideStep H32 j fidx auth leaves h i =
      forsAscentUpTo H32 j i.val (fidx i) (auth i) (leaves i) h := by
  intro h
  induction h with
  | zero => intro i; rfl
  | succ k ih =>
    intro i
    unfold forsWideStep forsAscentUpTo
    rw [ih i]

end BlincsVerifyImpl

/-! ## Complete Kernel Axiom Audit (40/40 public theorems; standard Lean axioms only) -/
#print axioms BlincsVerifyImpl.checkOddInvAll_true
#print axioms BlincsVerifyImpl.oddInv_spec_of_mem
#print axioms BlincsVerifyImpl.exact_div_u64_sound
#print axioms BlincsVerifyImpl.exact_div_u32_sound
#print axioms BlincsVerifyImpl.getD_pascalStep
#print axioms BlincsVerifyImpl.choose_zero
#print axioms BlincsVerifyImpl.choose_succ_succ
#print axioms BlincsVerifyImpl.choose_gt
#print axioms BlincsVerifyImpl.choose_self
#print axioms BlincsVerifyImpl.choose_mul_pick
#print axioms BlincsVerifyImpl.choose_mul_skip
#print axioms BlincsVerifyImpl.checkChooseBounds_true
#print axioms BlincsVerifyImpl.choose_mul_lt_u64
#print axioms BlincsVerifyImpl.choose_mul_lt_u32
#print axioms BlincsVerifyImpl.choose_lt_u64
#print axioms BlincsVerifyImpl.choose_lt_u32
#print axioms BlincsVerifyImpl.u64_or_bit_toNat
#print axioms BlincsVerifyImpl.cnsStepU64_invariant
#print axioms BlincsVerifyImpl.cnsStepU32_invariant
#print axioms BlincsVerifyImpl.runCnsU32_eq_spec
#print axioms BlincsVerifyImpl.runCnsU64Until_26_spec
#print axioms BlincsVerifyImpl.blincs_slice_rank_bounds
#print axioms BlincsVerifyImpl.runCnsMixed_eq_spec
#print axioms BlincsVerifyImpl.testBit_or_bit
#print axioms BlincsVerifyImpl.specCnsLoop_popcount
#print axioms BlincsVerifyImpl.wots_mt_exact_step_accounting
#print axioms BlincsVerifyImpl.partitionByMask_spec
#print axioms BlincsVerifyImpl.tWotsChain_add_eq
#print axioms BlincsVerifyImpl.tWotsQuad_add_eq
#print axioms BlincsVerifyImpl.scatterList_mem
#print axioms BlincsVerifyImpl.scatterList_not_mem
#print axioms BlincsVerifyImpl.stepLoop4_eq_specChainEnd
#print axioms BlincsVerifyImpl.wotsVerifyAarch64_eq_spec
#print axioms BlincsVerifyImpl.wotsVerifyX86_64_eq_spec
#print axioms BlincsVerifyImpl.wotsVerifyLowStack_eq_spec
#print axioms BlincsVerifyImpl.wotsVerifyStreaming_eq_spec
#print axioms BlincsVerifyImpl.all_four_wots_verify_paths_identical
#print axioms BlincsVerifyImpl.ht_coords_bijective
#print axioms BlincsVerifyImpl.verifier_payload_bounds
#print axioms BlincsVerifyImpl.forsWide_eq_forsStream
