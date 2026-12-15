/-
  BLINCS-128 (SLINCS-128[BLAKE3], rev 2026-12-10-r2) Core Formal Proofs (Lean 4)
  Proves:
    1. Constant-sum / Fixed-type Multinomial WOTS-MT strict antichain theorem
    2. Combinatorial Number System (sum C(p_j, j+1)) strict rank bound & injectivity
    3. Exact 128-bit bit-slice capacity for S1 [57, 35, 24, 12]
    4. Exact 58-bit counter-tweak injectivity, range bounds, and raw-chunk disjointness
       across all 12 structured domains (incl. 32-byte Dual PRF on 0x4 and 0x8)
    5. Layer-2 heap-slot range & injectivity
    6. Exact wire size (6,656 B), Verify (560), KeyGen (5,079,039), and cached Sign (240,832)
-/

namespace SlincsV2S1

-- =========================================================================
-- 1. General Constant-Sum / WOTS-MT Strict Antichain Theorem
-- =========================================================================

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

theorem listSum_lt_of_le_and_lt :
    ∀ {u v : List Nat} (hlen : u.length = v.length),
      (∀ i (hi : i < u.length), u[i]'hi ≤ v[i]'(hlen ▸ hi)) →
      (∃ i, ∃ hi : i < u.length, u[i]'hi < v[i]'(hlen ▸ hi)) →
      listSum u < listSum v
  | [], [], _, _, ⟨_, hi, _⟩ => by cases hi
  | x :: xs, y :: ys, hlen, hle, ⟨0, _, hlt⟩ => by
      have hxy : x < y := hlt
      have hlen' : xs.length = ys.length := by simpa using hlen
      have hle_tail : ∀ i (hi : i < xs.length), xs[i]'hi ≤ ys[i]'(hlen' ▸ hi) :=
        fun i hi => hle (i + 1) (by simp; omega)
      have hsum_le : ∀ {a b : List Nat} (hb : a.length = b.length),
          (∀ i (hi : i < a.length), a[i]'hi ≤ b[i]'(hb ▸ hi)) → listSum a ≤ listSum b := by
        intro a
        induction a with
        | nil => intro b hb _; cases b with | nil => exact Nat.le_refl 0 | cons _ _ => simp at hb
        | cons a0 as ih =>
          intro b hb hleb
          cases b with
          | nil => simp at hb
          | cons b0 bs =>
            have h0 : a0 ≤ b0 := hleb 0 (by simp)
            have hb' : as.length = bs.length := by simpa using hb
            have ht : listSum as ≤ listSum bs :=
              ih hb' (fun i hi => hleb (i + 1) (by simp; omega))
            simp [listSum]; omega
      have htail : listSum xs ≤ listSum ys := hsum_le hlen' hle_tail
      simp [listSum]; omega
  | x :: xs, y :: ys, hlen, hle, ⟨i + 1, hi, hlt⟩ => by
      have h0 : x ≤ y := hle 0 (by simp)
      have hlen' : xs.length = ys.length := by simpa using hlen
      have htail : listSum xs < listSum ys :=
        listSum_lt_of_le_and_lt hlen'
          (fun j hj => hle (j + 1) (by simp; omega))
          ⟨i, by simp at hi; omega, hlt⟩
      simp [listSum]; omega

theorem list_eq_of_getElem_eq :
    ∀ {u v : List Nat} (hlen : u.length = v.length),
      (∀ i (hi : i < u.length), u[i]'hi = v[i]'(hlen ▸ hi)) → u = v
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hlen, heq => by
      have h0 : x = y := heq 0 (by simp)
      have hlen' : xs.length = ys.length := by simpa using hlen
      have ht : xs = ys := list_eq_of_getElem_eq hlen'
        (fun i hi => heq (i + 1) (by simp; omega))
      rw [h0, ht]

/-- Strict WOTS-MT antichain: any two distinct vectors with equal sum have
    some coordinate where the first is strictly smaller than the second. -/
theorem wots_mt_antichain
    {u v : List Nat}
    (hlen : u.length = v.length)
    (hsum : listSum u = listSum v)
    (hne : u ≠ v) :
    ∃ i, ∃ hi : i < u.length, u[i]'hi < v[i]'(hlen ▸ hi) := by
  by_cases hdom : ∀ i (hi : i < u.length), v[i]'(hlen ▸ hi) ≤ u[i]'hi
  · have hneq_ex : ∃ i, ∃ hi : i < u.length, u[i]'hi ≠ v[i]'(hlen ▸ hi) := by
      suffices ∀ (a b : List Nat) (h : a.length = b.length), a ≠ b →
          ∃ i, ∃ hi : i < a.length, a[i]'hi ≠ b[i]'(h ▸ hi) from this u v hlen hne
      intro a
      induction a with
      | nil => intro b h hne'; cases b with | nil => exact (hne' rfl).elim | cons _ _ => simp at h
      | cons a0 as ih =>
        intro b h hne'
        cases b with
        | nil => simp at h
        | cons b0 bs =>
          by_cases hab : a0 = b0
          · have hts : as ≠ bs := fun h' => hne' (by rw [hab, h'])
            have h' : as.length = bs.length := by simpa using h
            obtain ⟨j, hj, hne_j⟩ := ih bs h' hts
            exact ⟨j + 1, by simp; omega, hne_j⟩
          · exact ⟨0, by simp, hab⟩
    obtain ⟨i, hi, hne_i⟩ := hneq_ex
    have hlt_i : v[i]'(hlen ▸ hi) < u[i]'hi := by
      have := hdom i hi; omega
    have hsum_lt : listSum v < listSum u :=
      listSum_lt_of_le_and_lt hlen.symm
        (fun j hj => hdom j (hlen.symm ▸ hj))
        ⟨i, hlen ▸ hi, hlt_i⟩
    omega
  · suffices ∀ (a b : List Nat) (h : a.length = b.length),
        ¬ (∀ i (hi : i < a.length), b[i]'(h ▸ hi) ≤ a[i]'hi) →
        ∃ i, ∃ hi : i < a.length, a[i]'hi < b[i]'(h ▸ hi) from this u v hlen hdom
    intro a
    induction a with
    | nil => intro b h hnd; cases b with | nil => exact (hnd (fun _ hi => by cases hi)).elim | cons _ _ => simp at h
    | cons a0 as ih =>
      intro b h hnd
      cases b with
      | nil => simp at h
      | cons b0 bs =>
        by_cases h0 : b0 ≤ a0
        · have h' : as.length = bs.length := by simpa using h
          have hnd_tail : ¬ (∀ j (hj : j < as.length), bs[j]'(h' ▸ hj) ≤ as[j]'hj) := by
            intro hall; apply hnd; intro i hi
            cases i with
            | zero => exact h0
            | succ j => exact hall j (by simp at hi; omega)
          obtain ⟨j, hj, hlt_j⟩ := ih bs h' hnd_tail
          exact ⟨j + 1, by simp; omega, hlt_j⟩
        · exact ⟨0, by simp, by simp; omega⟩

-- =========================================================================
-- 2. Combinatorial Number System (sum C(p_j, j+1)) Strict Injectivity
--    (Normative encoding of Algorithm 1: WOTS_MT_Unrank)
-- =========================================================================

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_mono_left : ∀ {a b k : Nat}, a ≤ b → choose a k ≤ choose b k := by
  intro a b k hab
  induction hab with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    cases k with
    | zero => simp [choose]
    | succ k' =>
      have : choose m (k' + 1) ≤ choose (m + 1) (k' + 1) := by simp [choose]
      exact Nat.le_trans ih this

/-- Strictly decreasing list bounded above by `bound` (reversed sorted picks `p_{k-1} > ... > p_0`). -/
inductive StrictDesc : Nat → List Nat → Prop
  | nil {b : Nat} : StrictDesc b []
  | cons {b x : Nat} {xs : List Nat} : x < b → StrictDesc x xs → StrictDesc b (x :: xs)

def cnsRankDesc : List Nat → Nat
  | [] => 0
  | x :: xs => choose x (xs.length + 1) + cnsRankDesc xs

theorem cnsRankDesc_lt_choose :
    ∀ {b : Nat} {xs : List Nat}, StrictDesc b xs → cnsRankDesc xs < choose b xs.length
  | b, [], .nil => by simp [cnsRankDesc, choose]
  | b, x :: xs, .cons hxb hdesc => by
      have ih := cnsRankDesc_lt_choose hdesc
      have hstep : choose x (xs.length + 1) + choose x xs.length = choose (x + 1) (xs.length + 1) := by
        simp [choose]; omega
      have hmono : choose (x + 1) (xs.length + 1) ≤ choose b (xs.length + 1) :=
        choose_mono_left (by omega)
      simp [cnsRankDesc]
      omega

/-- Strict injectivity of the Combinatorial Number System sum C(p_j, j+1). -/
theorem cnsRankDesc_injective :
    ∀ {b1 b2 : Nat} {xs ys : List Nat},
      StrictDesc b1 xs → StrictDesc b2 ys →
      xs.length = ys.length →
      cnsRankDesc xs = cnsRankDesc ys →
      xs = ys
  | _, _, [], [], _, _, _, _ => rfl
  | _, _, _ :: _, [], _, _, hlen, _ => by simp at hlen
  | _, _, [], _ :: _, _, _, hlen, _ => by simp at hlen
  | _, _, x :: xs, y :: ys, .cons _ hdx, .cons _ hdy, hlen, heq => by
      have hlen' : xs.length = ys.length := by simpa using hlen
      have hxy : x = y := by
        by_cases hlt : x < y
        · have hx := cnsRankDesc_lt_choose (.cons hlt hdx)
          simp [cnsRankDesc, hlen'] at hx heq
          omega
        · by_cases hgt : y < x
          · have hy := cnsRankDesc_lt_choose (.cons hgt hdy)
            simp [cnsRankDesc, hlen'] at hy heq
            omega
          · omega
      subst hxy
      have htail : cnsRankDesc xs = cnsRankDesc ys := by
        simp [cnsRankDesc, hlen'] at heq; omega
      have hxs : xs = ys := cnsRankDesc_injective hdx hdy hlen' htail
      rw [hxs]

/-- Greedy descending CNS digit search (Algorithm 1): largest `x ≤ top` with `choose x m ≤ r`. -/
def cnsFindDigit : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | x + 1, m, r => if choose (x + 1) m ≤ r then x + 1 else cnsFindDigit x m r

theorem cnsFindDigit_spec :
    ∀ (top j r : Nat), r < choose (top + 1) (j + 1) →
      cnsFindDigit top (j + 1) r ≤ top ∧
      choose (cnsFindDigit top (j + 1) r) (j + 1) ≤ r ∧
      r < choose (cnsFindDigit top (j + 1) r + 1) (j + 1)
  | 0, j, r, hr => by
      simp [cnsFindDigit, choose] at hr ⊢
      exact hr
  | x + 1, j, r, hr => by
      simp only [cnsFindDigit]
      split
      · rename_i hle
        exact ⟨Nat.le_refl _, hle, hr⟩
      · rename_i hgt
        have hr' : r < choose (x + 1) (j + 1) := Nat.lt_of_not_ge hgt
        obtain ⟨h1, h2, h3⟩ := cnsFindDigit_spec x j r hr'
        exact ⟨Nat.le_trans h1 (Nat.le_succ x), h2, h3⟩

/-- Table-free CNS unranking `UnrankComb(n, k, r)` producing the strictly descending `k`-subset of `[0, n)`. -/
def cnsUnrankDesc : Nat → Nat → Nat → List Nat
  | _, 0, _ => []
  | 0, _ + 1, _ => []
  | top + 1, j + 1, r =>
      let d := cnsFindDigit top (j + 1) r
      d :: cnsUnrankDesc d j (r - choose d (j + 1))

theorem cnsUnrankDesc_spec :
    ∀ (k n r : Nat), r < choose n k →
      StrictDesc n (cnsUnrankDesc n k r) ∧
      (cnsUnrankDesc n k r).length = k ∧
      cnsRankDesc (cnsUnrankDesc n k r) = r
  | 0, n, r, hr => by
      simp [choose] at hr
      simp [cnsUnrankDesc, cnsRankDesc, hr]
      exact StrictDesc.nil
  | j + 1, 0, r, hr => by
      simp [choose] at hr
  | j + 1, top + 1, r, hr => by
      obtain ⟨hle, hlo, hhi⟩ := cnsFindDigit_spec top j r hr
      have hstep : choose (cnsFindDigit top (j + 1) r + 1) (j + 1) =
          choose (cnsFindDigit top (j + 1) r) j + choose (cnsFindDigit top (j + 1) r) (j + 1) := rfl
      have hrem : r - choose (cnsFindDigit top (j + 1) r) (j + 1) < choose (cnsFindDigit top (j + 1) r) j := by omega
      obtain ⟨hsd, hlen, hrk⟩ := cnsUnrankDesc_spec j (cnsFindDigit top (j + 1) r)
        (r - choose (cnsFindDigit top (j + 1) r) (j + 1)) hrem
      refine ⟨?_, ?_, ?_⟩
      · exact StrictDesc.cons (by omega) hsd
      · simp [cnsUnrankDesc, hlen]
      · simp [cnsUnrankDesc, cnsRankDesc, hlen, hrk]
        omega

/-- Strict injectivity of CNS unranking on `[0, choose n k)`. -/
theorem cnsUnrankDesc_injective (n k r1 r2 : Nat)
    (h1 : r1 < choose n k) (h2 : r2 < choose n k)
    (heq : cnsUnrankDesc n k r1 = cnsUnrankDesc n k r2) : r1 = r2 := by
  have hr1 := (cnsUnrankDesc_spec k n r1 h1).2.2
  have hr2 := (cnsUnrankDesc_spec k n r2 h2).2.2
  rw [← hr1, heq, hr2]

/-- Strictly ascending membership predicate on sorted position lists. -/
inductive StrictAsc : Nat → List Nat → Prop where
  | nil {lo} : StrictAsc lo []
  | cons {lo x xs} : lo ≤ x → StrictAsc (x + 1) xs → StrictAsc lo (x :: xs)

private theorem strictAsc_mono : ∀ {a b : Nat} {ys : List Nat}, a ≤ b → StrictAsc b ys → StrictAsc a ys
  | _, _, _, _, .nil => .nil
  | _, _, _, hab, .cons h1 h2 => .cons (Nat.le_trans hab h1) h2

private theorem strictDesc_reverse_aux :
    ∀ {xs acc : List Nat} {b : Nat},
      StrictDesc b xs → StrictAsc b acc →
      StrictAsc 0 (xs.reverseAux acc)
  | [], _, _, .nil, ha => strictAsc_mono (Nat.zero_le _) ha
  | x :: xs, acc, _, .cons hxb hsd, ha =>
      strictDesc_reverse_aux (xs := xs) (acc := x :: acc) hsd
        (.cons (Nat.le_refl x) (strictAsc_mono (by omega) ha))

theorem strictDesc_reverse {b : Nat} {xs : List Nat} (h : StrictDesc b xs) :
    StrictAsc 0 xs.reverse :=
  strictDesc_reverse_aux h .nil

/-- Merge bucket value `val` at strictly ascending indices `ps` into remaining values `rem`,
indexed from `idx` up to `idx + len - 1` (exact functional equivalent of Algorithm 1). -/
def mergeBucketAt (val : Nat) : Nat → Nat → List Nat → List Nat → List Nat
  | _, 0, _, _ => []
  | idx, len + 1, p :: ps, rem =>
      if p = idx then val :: mergeBucketAt val (idx + 1) len ps rem
      else match rem with
           | [] => val :: mergeBucketAt val (idx + 1) len (p :: ps) []
           | r :: rs => r :: mergeBucketAt val (idx + 1) len (p :: ps) rs
  | idx, len + 1, [], rem =>
      match rem with
      | [] => []
      | r :: rs => r :: mergeBucketAt val (idx + 1) len [] rs

/-- Extract `(indices of val starting at idx, non-val elements)` — exact left inverse of `mergeBucketAt`! -/
def unmergeBucketAt (val : Nat) : Nat → List Nat → List Nat × List Nat
  | _, [] => ([], [])
  | idx, x :: xs =>
      let (ps, rem) := unmergeBucketAt val (idx + 1) xs
      if x = val then (idx :: ps, rem) else (ps, x :: rem)

theorem mergeBucketAt_props (val : Nat) :
    ∀ (len idx : Nat) (ps rem : List Nat),
      StrictAsc idx ps →
      (∀ p ∈ ps, p < idx + len) →
      ps.length + rem.length = len →
      (∀ r ∈ rem, val < r) →
      let out := mergeBucketAt val idx len ps rem
      out.length = len ∧
      out.sum = ps.length * val + rem.sum ∧
      (∀ x ∈ out, val ≤ x ∧ (x = val ∨ x ∈ rem)) ∧
      out.count val = ps.length ∧
      unmergeBucketAt val idx out = (ps, rem)
  | 0, idx, ps, rem, _, _, hlen, _ => by
      have hps : ps = [] := by cases ps <;> simp_all
      have hrem : rem = [] := by cases rem <;> simp_all
      subst hps; subst hrem
      simp [mergeBucketAt, unmergeBucketAt]
  | len + 1, idx, [], rem, _, _, hlen, hgt => by
      cases rem with
      | nil => simp at hlen
      | cons r rs =>
          have hrgt : val < r := hgt r (by simp)
          have hne : r ≠ val := by omega
          have ih := mergeBucketAt_props val len (idx + 1) [] rs .nil
            (by intro _ hm; cases hm) (by simp only [List.length_nil, List.length_cons] at hlen ⊢; omega)
            (fun x hx => hgt x (by simp [hx]))
          rcases ih with ⟨iLen, iSum, iMem, iCnt, iUnm⟩
          refine ⟨by simp [mergeBucketAt, iLen], by simp [mergeBucketAt, iSum], ?_, ?_, ?_⟩
          · intro x hx
            simp [mergeBucketAt] at hx
            rcases hx with rfl | hx'
            · exact ⟨by omega, Or.inr (by simp)⟩
            · obtain ⟨h1, h2⟩ := iMem x hx'
              exact ⟨h1, h2.imp_right (fun hm => by simp [hm])⟩
          · simp [mergeBucketAt, List.count_cons, beq_eq_false_iff_ne.mpr hne, iCnt]
          · simp [mergeBucketAt, unmergeBucketAt, iUnm, hne]
  | len + 1, idx, p :: ps, rem, .cons hlo hasc, hlt, hlen, hgt => by
      by_cases hpeq : p = idx
      · subst hpeq
        have ih := mergeBucketAt_props val len (p + 1) ps rem hasc
          (fun q hq => by have := hlt q (by simp [hq]); omega)
          (by simp at hlen; omega) hgt
        rcases ih with ⟨iLen, iSum, iMem, iCnt, iUnm⟩
        refine ⟨by simp [mergeBucketAt, iLen], by simp [mergeBucketAt, iSum, Nat.succ_mul]; omega, ?_, ?_, ?_⟩
        · intro x hx
          simp [mergeBucketAt] at hx
          rcases hx with rfl | hx'
          · exact ⟨Nat.le_refl _, Or.inl rfl⟩
          · exact iMem x hx'
        · simp [mergeBucketAt, iCnt]
        · simp [mergeBucketAt, unmergeBucketAt, iUnm]
      · have hp_gt : idx + 1 ≤ p := by omega
        have hasc' : StrictAsc (idx + 1) (p :: ps) := .cons hp_gt hasc
        cases rem with
        | nil =>
            -- impossible: every element of (p :: ps) is in [idx+1, idx+len], at most len elements,
            -- yet (p :: ps).length = len + 1!
            exfalso
            have hcard : ∀ (a : Nat) (ys : List Nat), StrictAsc a ys →
                ∀ m, (∀ y ∈ ys, y < a + m) → ys.length ≤ m := by
              intro a ys ha
              induction ha with
              | nil => intro m _; exact Nat.zero_le _
              | @cons lo x xs h1 h2 ih =>
                  intro m hm
                  have hx : x < lo + m := hm x (by simp)
                  have hsub := ih (lo + m - (x + 1)) (fun y hy => by
                    have := hm y (by simp [hy]); omega)
                  simp only [List.length_cons]; omega
            have hc := hcard (idx + 1) (p :: ps) hasc' len (fun q hq => by
              have := hlt q hq; omega)
            simp only [List.length_nil, Nat.add_zero] at hlen; omega
        | cons r rs =>
            have hrgt : val < r := hgt r (by simp)
            have hne : r ≠ val := by omega
            have ih := mergeBucketAt_props val len (idx + 1) (p :: ps) rs hasc'
              (fun q hq => by have := hlt q hq; omega)
              (by simp only [List.length_cons] at hlen ⊢; omega)
              (fun x hx => hgt x (by simp [hx]))
            rcases ih with ⟨iLen, iSum, iMem, iCnt, iUnm⟩
            refine ⟨by simp [mergeBucketAt, hpeq, iLen], by simp [mergeBucketAt, hpeq, iSum]; omega, ?_, ?_, ?_⟩
            · intro x hx
              simp [mergeBucketAt, hpeq] at hx
              rcases hx with rfl | hx'
              · exact ⟨by omega, Or.inr (by simp)⟩
              · obtain ⟨h1, h2⟩ := iMem x hx'
                exact ⟨h1, h2.imp_right (fun hm => by simp [hm])⟩
            · simp [mergeBucketAt, hpeq, List.count_cons, beq_eq_false_iff_ne.mpr hne, iCnt]
            · simp [mergeBucketAt, hpeq, unmergeBucketAt, iUnm, hne]

theorem s1_slice_capacities :
    (2^57 < choose 64 23) ∧ (2^35 < choose 41 14) ∧
    (2^24 < choose 27 12) ∧ (2^12 < choose 15 9) ∧
    (57 + 35 + 24 + 12 = 128) ∧
    (23 + 14 + 12 + 9 + 6 = 64) ∧
    (0 * 23 + 1 * 14 + 2 * 12 + 3 * 9 + 4 * 6 = 89) := by
  decide

/-- Exact 4-slice `WOTS_MT_Unrank(d)` (Algorithm 1 of BLINCS-128 Specification):
maps any 128-bit integer `d < 2^128` via slices `(57, 35, 24, 12)` and CNS unranking to a
64-element digit vector in `{0..4}^64` with exact bucket counts `(23, 14, 12, 9, 6)` and sum `89`. -/
def wotsMtUnrank (d : Nat) : List Nat :=
  let r0 := d % 2^57
  let r1 := (d / 2^57) % 2^35
  let r2 := (d / 2^92) % 2^24
  let r3 := (d / 2^116) % 2^12
  let p3 := (cnsUnrankDesc 15 9 r3).reverse
  let p2 := (cnsUnrankDesc 27 12 r2).reverse
  let p1 := (cnsUnrankDesc 41 14 r1).reverse
  let p0 := (cnsUnrankDesc 64 23 r0).reverse
  let v4 := List.replicate 6 4
  let v3 := mergeBucketAt 3 0 15 p3 v4
  let v2 := mergeBucketAt 2 0 27 p2 v3
  let v1 := mergeBucketAt 1 0 41 p1 v2
  mergeBucketAt 0 0 64 p0 v1

private theorem strictDesc_mem_lt : ∀ {b : Nat} {xs : List Nat}, StrictDesc b xs → ∀ x ∈ xs, x < b
  | _, [], .nil, _, hm => by cases hm
  | _, y :: ys, .cons hyb hsd, x, hm => by
      simp at hm
      rcases hm with rfl | hx
      · exact hyb
      · exact Nat.lt_trans (strictDesc_mem_lt hsd x hx) hyb

theorem wotsMtUnrank_props (d : Nat) :
    let v := wotsMtUnrank d
    v.length = 64 ∧
    (∀ x ∈ v, x ≤ 4) ∧
    v.sum = 89 ∧
    v.count 0 = 23 ∧ v.count 1 = 14 ∧ v.count 2 = 12 ∧ v.count 3 = 9 ∧ v.count 4 = 6 := by
  have hcap := s1_slice_capacities
  have hr0 : d % 2^57 < choose 64 23 := Nat.lt_trans (Nat.mod_lt _ (by decide)) hcap.1
  have hr1 : (d / 2^57) % 2^35 < choose 41 14 := Nat.lt_trans (Nat.mod_lt _ (by decide)) hcap.2.1
  have hr2 : (d / 2^92) % 2^24 < choose 27 12 := Nat.lt_trans (Nat.mod_lt _ (by decide)) hcap.2.2.1
  have hr3 : (d / 2^116) % 2^12 < choose 15 9 := Nat.lt_trans (Nat.mod_lt _ (by decide)) hcap.2.2.2.1
  obtain ⟨sd3, len3, _⟩ := cnsUnrankDesc_spec 9 15 _ hr3
  obtain ⟨sd2, len2, _⟩ := cnsUnrankDesc_spec 12 27 _ hr2
  obtain ⟨sd1, len1, _⟩ := cnsUnrankDesc_spec 14 41 _ hr1
  obtain ⟨sd0, len0, _⟩ := cnsUnrankDesc_spec 23 64 _ hr0
  let v4 := List.replicate 6 4
  let v3 := mergeBucketAt 3 0 15 (cnsUnrankDesc 15 9 ((d / 2^116) % 2^12)).reverse v4
  let v2 := mergeBucketAt 2 0 27 (cnsUnrankDesc 27 12 ((d / 2^92) % 2^24)).reverse v3
  let v1 := mergeBucketAt 1 0 41 (cnsUnrankDesc 41 14 ((d / 2^57) % 2^35)).reverse v2
  have hv4_mem : ∀ x ∈ v4, 3 < x ∧ x ≤ 4 := by
    intro x hx; rw [List.mem_replicate] at hx; omega
  have hv4_sum : v4.sum = 24 := by decide
  have hv4_cnt4 : v4.count 4 = 6 := by decide
  have hm3 := mergeBucketAt_props 3 15 0 (cnsUnrankDesc 15 9 _).reverse v4
    (strictDesc_reverse sd3) (fun p hp => by rw [List.mem_reverse] at hp; simpa using strictDesc_mem_lt sd3 p hp)
    (by simp [len3, v4]) (fun x hx => (hv4_mem x hx).1)
  have hm2 := mergeBucketAt_props 2 27 0 (cnsUnrankDesc 27 12 _).reverse v3
    (strictDesc_reverse sd2) (fun p hp => by rw [List.mem_reverse] at hp; simpa using strictDesc_mem_lt sd2 p hp)
    (by simp [len2, v3, hm3.1]) (fun x hx => by have := (hm3.2.2.1 x hx).1; omega)
  have hm1 := mergeBucketAt_props 1 41 0 (cnsUnrankDesc 41 14 _).reverse v2
    (strictDesc_reverse sd1) (fun p hp => by rw [List.mem_reverse] at hp; simpa using strictDesc_mem_lt sd1 p hp)
    (by simp [len1, v2, hm2.1]) (fun x hx => by have := (hm2.2.2.1 x hx).1; omega)
  have hm0 := mergeBucketAt_props 0 64 0 (cnsUnrankDesc 64 23 _).reverse v1
    (strictDesc_reverse sd0) (fun p hp => by rw [List.mem_reverse] at hp; simpa using strictDesc_mem_lt sd0 p hp)
    (by simp [len0, v1, hm1.1]) (fun x hx => by have := (hm1.2.2.1 x hx).1; omega)
  have hcount_unm : ∀ (a b : Nat) (xs : List Nat), a ≠ b →
      xs.count b = (unmergeBucketAt a 0 xs).2.count b := by
    intro a b xs hab
    have gen : ∀ (idx : Nat) (ys : List Nat), ys.count b = (unmergeBucketAt a idx ys).2.count b := by
      intro idx ys; induction ys generalizing idx with
      | nil => rfl
      | cons y ys ih =>
          simp only [unmergeBucketAt]
          split
          · rename_i hya; subst hya
            simp [List.count_cons, beq_eq_false_iff_ne.mpr hab, ih (idx + 1)]
          · simp [List.count_cons, ih (idx + 1)]
    exact gen 0 xs
  dsimp only [wotsMtUnrank]
  refine ⟨hm0.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases (hm0.2.2.1 x hx).2 with rfl | hx1
    · omega
    · rcases (hm1.2.2.1 x hx1).2 with rfl | hx2
      · omega
      · rcases (hm2.2.2.1 x hx2).2 with rfl | hx3
        · omega
        · rcases (hm3.2.2.1 x hx3).2 with rfl | hx4
          · omega
          · exact (hv4_mem x hx4).2
  · rw [hm0.2.1, hm1.2.1, hm2.2.1, hm3.2.1, hv4_sum]; simp [len0, len1, len2, len3]
  · simpa [len0, v1, v2, v3, v4] using hm0.2.2.2.1
  · rw [hcount_unm 0 1 _ (by decide), hm0.2.2.2.2]; simpa [len1] using hm1.2.2.2.1
  · rw [hcount_unm 0 2 _ (by decide), hm0.2.2.2.2, hcount_unm 1 2 _ (by decide), hm1.2.2.2.2]
    simpa [len2] using hm2.2.2.2.1
  · rw [hcount_unm 0 3 _ (by decide), hm0.2.2.2.2, hcount_unm 1 3 _ (by decide), hm1.2.2.2.2,
        hcount_unm 2 3 _ (by decide), hm2.2.2.2.2]
    simpa [len3] using hm3.2.2.2.1
  · rw [hcount_unm 0 4 _ (by decide), hm0.2.2.2.2, hcount_unm 1 4 _ (by decide), hm1.2.2.2.2,
        hcount_unm 2 4 _ (by decide), hm2.2.2.2.2, hcount_unm 3 4 _ (by decide), hm3.2.2.2.2]
    exact hv4_cnt4

/-- Strict injectivity of the full 4-slice CNS `WOTS_MT_Unrank` map on `[0, 2^128)`. -/
theorem wotsMtUnrank_injective (d1 d2 : Nat) (hd1 : d1 < 2^128) (hd2 : d2 < 2^128)
    (heq : wotsMtUnrank d1 = wotsMtUnrank d2) : d1 = d2 := by
  have hcap := s1_slice_capacities
  have unpack : ∀ d : Nat,
      let v0 := wotsMtUnrank d
      let (p0, v1) := unmergeBucketAt 0 0 v0
      let (p1, v2) := unmergeBucketAt 1 0 v1
      let (p2, v3) := unmergeBucketAt 2 0 v2
      let (p3, _)  := unmergeBucketAt 3 0 v3
      p0 = (cnsUnrankDesc 64 23 (d % 2^57)).reverse ∧
      p1 = (cnsUnrankDesc 41 14 ((d / 2^57) % 2^35)).reverse ∧
      p2 = (cnsUnrankDesc 27 12 ((d / 2^92) % 2^24)).reverse ∧
      p3 = (cnsUnrankDesc 15 9 ((d / 2^116) % 2^12)).reverse := by
    intro d
    have hr0 : d % 2^57 < choose 64 23 := Nat.lt_trans (Nat.mod_lt _ (by decide)) hcap.1
    have hr1 : (d / 2^57) % 2^35 < choose 41 14 := Nat.lt_trans (Nat.mod_lt _ (by decide)) hcap.2.1
    have hr2 : (d / 2^92) % 2^24 < choose 27 12 := Nat.lt_trans (Nat.mod_lt _ (by decide)) hcap.2.2.1
    have hr3 : (d / 2^116) % 2^12 < choose 15 9 := Nat.lt_trans (Nat.mod_lt _ (by decide)) hcap.2.2.2.1
    obtain ⟨sd3, len3, _⟩ := cnsUnrankDesc_spec 9 15 _ hr3
    obtain ⟨sd2, len2, _⟩ := cnsUnrankDesc_spec 12 27 _ hr2
    obtain ⟨sd1, len1, _⟩ := cnsUnrankDesc_spec 14 41 _ hr1
    obtain ⟨sd0, len0, _⟩ := cnsUnrankDesc_spec 23 64 _ hr0
    let v4 := List.replicate 6 4
    let v3 := mergeBucketAt 3 0 15 (cnsUnrankDesc 15 9 ((d / 2^116) % 2^12)).reverse v4
    let v2 := mergeBucketAt 2 0 27 (cnsUnrankDesc 27 12 ((d / 2^92) % 2^24)).reverse v3
    let v1 := mergeBucketAt 1 0 41 (cnsUnrankDesc 41 14 ((d / 2^57) % 2^35)).reverse v2
    have hm3 := mergeBucketAt_props 3 15 0 (cnsUnrankDesc 15 9 _).reverse v4
      (strictDesc_reverse sd3) (fun p hp => by rw [List.mem_reverse] at hp; simpa using strictDesc_mem_lt sd3 p hp)
      (by simp [len3, v4]) (fun x hx => by rw [List.mem_replicate] at hx; omega)
    have hm2 := mergeBucketAt_props 2 27 0 (cnsUnrankDesc 27 12 _).reverse v3
      (strictDesc_reverse sd2) (fun p hp => by rw [List.mem_reverse] at hp; simpa using strictDesc_mem_lt sd2 p hp)
      (by simp [len2, v3, hm3.1]) (fun x hx => by have := (hm3.2.2.1 x hx).1; omega)
    have hm1 := mergeBucketAt_props 1 41 0 (cnsUnrankDesc 41 14 _).reverse v2
      (strictDesc_reverse sd1) (fun p hp => by rw [List.mem_reverse] at hp; simpa using strictDesc_mem_lt sd1 p hp)
      (by simp [len1, v2, hm2.1]) (fun x hx => by have := (hm2.2.2.1 x hx).1; omega)
    have hm0 := mergeBucketAt_props 0 64 0 (cnsUnrankDesc 64 23 _).reverse v1
      (strictDesc_reverse sd0) (fun p hp => by rw [List.mem_reverse] at hp; simpa using strictDesc_mem_lt sd0 p hp)
      (by simp [len0, v1, hm1.1]) (fun x hx => by have := (hm1.2.2.1 x hx).1; omega)
    dsimp only [wotsMtUnrank]
    rw [hm0.2.2.2.2, hm1.2.2.2.2, hm2.2.2.2.2, hm3.2.2.2.2]
    exact ⟨rfl, rfl, rfl, rfl⟩
  have u1 := unpack d1
  have u2 := unpack d2
  rw [heq] at u1
  have eq0 : cnsUnrankDesc 64 23 (d1 % 2^57) = cnsUnrankDesc 64 23 (d2 % 2^57) :=
    List.reverse_inj.mp (u1.1.symm.trans u2.1)
  have eq1 : cnsUnrankDesc 41 14 ((d1 / 2^57) % 2^35) = cnsUnrankDesc 41 14 ((d2 / 2^57) % 2^35) :=
    List.reverse_inj.mp (u1.2.1.symm.trans u2.2.1)
  have eq2 : cnsUnrankDesc 27 12 ((d1 / 2^92) % 2^24) = cnsUnrankDesc 27 12 ((d2 / 2^92) % 2^24) :=
    List.reverse_inj.mp (u1.2.2.1.symm.trans u2.2.2.1)
  have eq3 : cnsUnrankDesc 15 9 ((d1 / 2^116) % 2^12) = cnsUnrankDesc 15 9 ((d2 / 2^116) % 2^12) :=
    List.reverse_inj.mp (u1.2.2.2.symm.trans u2.2.2.2)
  have r0eq := cnsUnrankDesc_injective 64 23 _ _
    (Nat.lt_trans (Nat.mod_lt _ (by decide)) hcap.1)
    (Nat.lt_trans (Nat.mod_lt _ (by decide)) hcap.1) eq0
  have r1eq := cnsUnrankDesc_injective 41 14 _ _
    (Nat.lt_trans (Nat.mod_lt _ (by decide)) hcap.2.1)
    (Nat.lt_trans (Nat.mod_lt _ (by decide)) hcap.2.1) eq1
  have r2eq := cnsUnrankDesc_injective 27 12 _ _
    (Nat.lt_trans (Nat.mod_lt _ (by decide)) hcap.2.2.1)
    (Nat.lt_trans (Nat.mod_lt _ (by decide)) hcap.2.2.1) eq2
  have r3eq := cnsUnrankDesc_injective 15 9 _ _
    (Nat.lt_trans (Nat.mod_lt _ (by decide)) hcap.2.2.2.1)
    (Nat.lt_trans (Nat.mod_lt _ (by decide)) hcap.2.2.2.1) eq3
  have recon : ∀ d : Nat, d < 2^128 →
      d = d % 2^57 + 2^57 * ((d / 2^57) % 2^35 + 2^35 * ((d / 2^92) % 2^24 + 2^24 * ((d / 2^116) % 2^12))) := by
    intro d hd; omega
  rw [recon d1 hd1, recon d2 hd2, r0eq, r1eq, r2eq, r3eq]

/-- Exact bit-for-bit verification of the normative `BLINCS_SPEC.tex` CNS unranking KAT
on `d = 00112233445566778899aabbccddeeff` (little-endian 128-bit integer). -/
theorem wotsMtUnrank_spec_kat :
    wotsMtUnrank 0xffeeddccbbaa99887766554433221100 =
    [1,0,0,0,1,0,2,0,3,3,1,3,3,1,1,2, 1,4,4,0,3,0,2,1,0,0,1,3,2,4,1,2,
     0,0,0,2,1,0,2,4,1,2,0,0,4,0,0,0, 4,3,2,1,0,3,0,0,1,2,0,3,2,2,1,0] := by
  rfl

-- =========================================================================
-- 3. Exact 128-Bit Capacity & Bucket-Sum Certificates for Word64 & Byte-Aligned
-- =========================================================================

theorem word64_slice_capacities :
    (2^52 < choose 64 19) ∧ (2^40 < choose 45 18) ∧
    (2^24 < choose 27 12) ∧ (2^12 < choose 15 9) ∧
    (52 + 12 = 64) ∧ (40 + 24 = 64) ∧
    (19 + 18 + 12 + 9 + 6 = 64) ∧
    (0 * 19 + 1 * 18 + 2 * 12 + 3 * 9 + 4 * 6 = 93) := by
  decide

theorem byte_slice_capacities :
    (2^56 < choose 64 23) ∧ (2^32 < choose 41 12) ∧
    (2^24 < choose 29 10) ∧ (2^16 < choose 19 11) ∧
    (56 + 32 + 24 + 16 = 128) ∧
    (23 + 12 + 10 + 11 + 8 = 64) ∧
    (0 * 23 + 1 * 12 + 2 * 10 + 3 * 11 + 4 * 8 = 97) := by
  decide

-- =========================================================================
-- 4. 58-Bit Counter-Tweak Injectivity, Payload Bounds, & Pairwise Disjointness
--    Across ALL 12 Structured Domains (0x1..0xC) + Raw B3Keyed Chunk Counters
-- =========================================================================

def tSimple (dom : Nat) : Nat := dom * 2^54
def tKMsg : Nat := tSimple 0x1
def tHMsgFin : Nat := tSimple 0x2
def tKdfSalt : Nat := tSimple 0x3
def tSkPrf : Nat := tSimple 0xC

def payForsPrf (htIdx treeI pair : Nat) : Nat := htIdx * 2^14 + treeI * 2^10 + pair
def payForsLeaf (htIdx treeI leafI : Nat) : Nat := htIdx * 2^15 + treeI * 2^11 + leafI
def payForsNode (htIdx treeI h nodeI : Nat) : Nat := htIdx * 2^19 + treeI * 2^15 + h * 2^11 + nodeI
def payForsQuad (htIdx lvl grp : Nat) : Nat := htIdx * 2^4 + lvl * 2^2 + grp
def payWotsPrf (layer treeI leafI pair : Nat) : Nat := layer * 2^41 + treeI * 2^19 + leafI * 2^5 + pair
def payWotsCh (layer treeI leafI chainI step : Nat) : Nat :=
  layer * 2^44 + treeI * 2^22 + leafI * 2^8 + chainI * 2^2 + step
def payWotsQuad (layer treeI leafI lvl grp : Nat) : Nat :=
  layer * 2^42 + treeI * 2^20 + leafI * 2^6 + lvl * 2^4 + grp
def payHtNode (layer treeI h nodeI : Nat) : Nat :=
  layer * 2^40 + treeI * 2^18 + h * 2^14 + nodeI

def tForsPrf (htIdx treeI pair : Nat) : Nat := 0x4 * 2^54 + payForsPrf htIdx treeI pair
def tForsLeaf (htIdx treeI leafI : Nat) : Nat := 0x5 * 2^54 + payForsLeaf htIdx treeI leafI
def tForsNode (htIdx treeI h nodeI : Nat) : Nat := 0x6 * 2^54 + payForsNode htIdx treeI h nodeI
def tForsQuad (htIdx lvl grp : Nat) : Nat := 0x7 * 2^54 + payForsQuad htIdx lvl grp
def tWotsPrf (layer treeI leafI pair : Nat) : Nat := 0x8 * 2^54 + payWotsPrf layer treeI leafI pair
def tWotsCh (layer treeI leafI chainI step : Nat) : Nat := 0x9 * 2^54 + payWotsCh layer treeI leafI chainI step
def tWotsQuad (layer treeI leafI lvl grp : Nat) : Nat := 0xA * 2^54 + payWotsQuad layer treeI leafI lvl grp
def tHtNode (layer treeI h nodeI : Nat) : Nat := 0xB * 2^54 + payHtNode layer treeI h nodeI

theorem all_payloads_lt_2_54
    (htIdx treeF leafF hF nodeF pairF lvlF grpF layer treeH leafH chainH stepH lvlW grpW hH nodeH pairW : Nat)
    (hht : htIdx < 2^30) (htf : treeF < 16) (hlf : leafF < 2048) (hhf : hF < 16) (hnf : nodeF < 2048)
    (hpf : pairF < 1024) (hlvf : lvlF < 4) (hgf : grpF < 4)
    (hl : layer < 3) (hth : treeH < 2^22) (hlh : leafH < 2^14) (hch : chainH < 64) (hst : stepH < 4)
    (hlvw : lvlW < 4) (hgw : grpW < 16) (hhh : hH < 16) (hnh : nodeH < 2^14) (hpw : pairW < 32) :
    payForsPrf htIdx treeF pairF < 2^54 ∧
    payForsLeaf htIdx treeF leafF < 2^54 ∧
    payForsNode htIdx treeF hF nodeF < 2^54 ∧
    payForsQuad htIdx lvlF grpF < 2^54 ∧
    payWotsPrf layer treeH leafH pairW < 2^54 ∧
    payWotsCh layer treeH leafH chainH stepH < 2^54 ∧
    payWotsQuad layer treeH leafH lvlW grpW < 2^54 ∧
    payHtNode layer treeH hH nodeH < 2^54 := by
  unfold payForsPrf payForsLeaf payForsNode payForsQuad payWotsPrf payWotsCh payWotsQuad payHtNode
  omega

theorem all_12_domains_range
    (htIdx treeF leafF hF nodeF pairF lvlF grpF layer treeH leafH chainH stepH lvlW grpW hH nodeH pairW : Nat)
    (hht : htIdx < 2^30) (htf : treeF < 16) (hlf : leafF < 2048) (hhf : hF < 16) (hnf : nodeF < 2048)
    (hpf : pairF < 1024) (hlvf : lvlF < 4) (hgf : grpF < 4)
    (hl : layer < 3) (hth : treeH < 2^22) (hlh : leafH < 2^14) (hch : chainH < 64) (hst : stepH < 4)
    (hlvw : lvlW < 4) (hgw : grpW < 16) (hhh : hH < 16) (hnh : nodeH < 2^14) (hpw : pairW < 32) :
    (2^54 ≤ tKMsg ∧ tKMsg < 2^58) ∧
    (2^54 ≤ tHMsgFin ∧ tHMsgFin < 2^58) ∧
    (2^54 ≤ tKdfSalt ∧ tKdfSalt < 2^58) ∧
    (2^54 ≤ tForsPrf htIdx treeF pairF ∧ tForsPrf htIdx treeF pairF < 2^58) ∧
    (2^54 ≤ tForsLeaf htIdx treeF leafF ∧ tForsLeaf htIdx treeF leafF < 2^58) ∧
    (2^54 ≤ tForsNode htIdx treeF hF nodeF ∧ tForsNode htIdx treeF hF nodeF < 2^58) ∧
    (2^54 ≤ tForsQuad htIdx lvlF grpF ∧ tForsQuad htIdx lvlF grpF < 2^58) ∧
    (2^54 ≤ tWotsPrf layer treeH leafH pairW ∧ tWotsPrf layer treeH leafH pairW < 2^58) ∧
    (2^54 ≤ tWotsCh layer treeH leafH chainH stepH ∧ tWotsCh layer treeH leafH chainH stepH < 2^58) ∧
    (2^54 ≤ tWotsQuad layer treeH leafH lvlW grpW ∧ tWotsQuad layer treeH leafH lvlW grpW < 2^58) ∧
    (2^54 ≤ tHtNode layer treeH hH nodeH ∧ tHtNode layer treeH hH nodeH < 2^58) ∧
    (2^54 ≤ tSkPrf ∧ tSkPrf < 2^58) := by
  unfold tKMsg tHMsgFin tKdfSalt tSkPrf tSimple
  unfold tForsPrf tForsLeaf tForsNode tForsQuad tWotsPrf tWotsCh tWotsQuad tHtNode
  unfold payForsPrf payForsLeaf payForsNode payForsQuad payWotsPrf payWotsCh payWotsQuad payHtNode
  omega

theorem tForsPrf_injective
    {ht1 t1 p1 ht2 t2 p2 : Nat}
    (_hht1 : ht1 < 2^30) (htf1 : t1 < 16) (hp1 : p1 < 1024)
    (_hht2 : ht2 < 2^30) (htf2 : t2 < 16) (hp2 : p2 < 1024)
    (heq : tForsPrf ht1 t1 p1 = tForsPrf ht2 t2 p2) :
    ht1 = ht2 ∧ t1 = t2 ∧ p1 = p2 := by
  unfold tForsPrf payForsPrf at heq; omega

theorem tForsLeaf_injective
    {ht1 t1 g1 ht2 t2 g2 : Nat}
    (_hht1 : ht1 < 2^30) (htf1 : t1 < 16) (hg1 : g1 < 2048)
    (_hht2 : ht2 < 2^30) (htf2 : t2 < 16) (hg2 : g2 < 2048)
    (heq : tForsLeaf ht1 t1 g1 = tForsLeaf ht2 t2 g2) :
    ht1 = ht2 ∧ t1 = t2 ∧ g1 = g2 := by
  unfold tForsLeaf payForsLeaf at heq; omega

theorem tForsNode_injective
    {ht1 t1 h1 n1 ht2 t2 h2 n2 : Nat}
    (_hht1 : ht1 < 2^30) (htf1 : t1 < 16) (hh1 : h1 < 16) (hn1 : n1 < 2048)
    (_hht2 : ht2 < 2^30) (htf2 : t2 < 16) (hh2 : h2 < 16) (hn2 : n2 < 2048)
    (heq : tForsNode ht1 t1 h1 n1 = tForsNode ht2 t2 h2 n2) :
    ht1 = ht2 ∧ t1 = t2 ∧ h1 = h2 ∧ n1 = n2 := by
  unfold tForsNode payForsNode at heq; omega

theorem tForsQuad_injective
    {ht1 lv1 q1 ht2 lv2 q2 : Nat}
    (_hht1 : ht1 < 2^30) (hlv1 : lv1 < 4) (hq1 : q1 < 4)
    (_hht2 : ht2 < 2^30) (hlv2 : lv2 < 4) (hq2 : q2 < 4)
    (heq : tForsQuad ht1 lv1 q1 = tForsQuad ht2 lv2 q2) :
    ht1 = ht2 ∧ lv1 = lv2 ∧ q1 = q2 := by
  unfold tForsQuad payForsQuad at heq; omega

theorem tWotsPrf_injective
    {l1 t1 f1 p1 l2 t2 f2 p2 : Nat}
    (_hl1 : l1 < 3) (ht1 : t1 < 2^22) (hf1 : f1 < 2^14) (hp1 : p1 < 32)
    (_hl2 : l2 < 3) (ht2 : t2 < 2^22) (hf2 : f2 < 2^14) (hp2 : p2 < 32)
    (heq : tWotsPrf l1 t1 f1 p1 = tWotsPrf l2 t2 f2 p2) :
    l1 = l2 ∧ t1 = t2 ∧ f1 = f2 ∧ p1 = p2 := by
  unfold tWotsPrf payWotsPrf at heq; omega

theorem tWotsCh_injective
    {l1 t1 f1 c1 s1 l2 t2 f2 c2 s2 : Nat}
    (_hl1 : l1 < 3) (ht1 : t1 < 2^22) (hf1 : f1 < 2^14) (hc1 : c1 < 64) (hs1 : s1 < 4)
    (_hl2 : l2 < 3) (ht2 : t2 < 2^22) (hf2 : f2 < 2^14) (hc2 : c2 < 64) (hs2 : s2 < 4)
    (heq : tWotsCh l1 t1 f1 c1 s1 = tWotsCh l2 t2 f2 c2 s2) :
    l1 = l2 ∧ t1 = t2 ∧ f1 = f2 ∧ c1 = c2 ∧ s1 = s2 := by
  unfold tWotsCh payWotsCh at heq; omega

theorem tWotsQuad_injective
    {l1 t1 f1 lv1 q1 l2 t2 f2 lv2 q2 : Nat}
    (_hl1 : l1 < 3) (ht1 : t1 < 2^22) (hf1 : f1 < 2^14) (hlv1 : lv1 < 4) (hq1 : q1 < 16)
    (_hl2 : l2 < 3) (ht2 : t2 < 2^22) (hf2 : f2 < 2^14) (hlv2 : lv2 < 4) (hq2 : q2 < 16)
    (heq : tWotsQuad l1 t1 f1 lv1 q1 = tWotsQuad l2 t2 f2 lv2 q2) :
    l1 = l2 ∧ t1 = t2 ∧ f1 = f2 ∧ lv1 = lv2 ∧ q1 = q2 := by
  unfold tWotsQuad payWotsQuad at heq; omega

theorem tHtNode_injective
    {l1 t1 h1 n1 l2 t2 h2 n2 : Nat}
    (_hl1 : l1 < 3) (ht1 : t1 < 2^22) (hh1 : h1 < 16) (hn1 : n1 < 2^14)
    (_hl2 : l2 < 3) (ht2 : t2 < 2^22) (hh2 : h2 < 16) (hn2 : n2 < 2^14)
    (heq : tHtNode l1 t1 h1 n1 = tHtNode l2 t2 h2 n2) :
    l1 = l2 ∧ t1 = t2 ∧ h1 = h2 ∧ n1 = n2 := by
  unfold tHtNode payHtNode at heq; omega

theorem addr_disjoint_by_domain
    {d1 d2 pay1 pay2 : Nat}
    (hp1 : pay1 < 2^54) (hp2 : pay2 < 2^54) (hne : d1 ≠ d2) :
    d1 * 2^54 + pay1 ≠ d2 * 2^54 + pay2 := by
  omega

/-- Every structured domain counter (`dom >= 1`) is disjoint from every raw
    `B3Keyed` chunk counter `c < 2^54` (which carries `dom = 0`). -/
theorem structured_disjoint_from_raw_chunk
    {dom pay chunk : Nat} (hdom : 1 ≤ dom) (hpay : pay < 2^54) (hchunk : chunk < 2^54) :
    dom * 2^54 + pay ≠ chunk := by
  omega

-- =========================================================================
-- 5. Layer-2 Cache Heap-Slot Injectivity & Range
-- =========================================================================

def topHeapSlot (h u : Nat) : Nat := 2^(14 - h) + u

theorem topHeapSlot_range {h u : Nat} (hh : h ≤ 14) (hu : u < 2^(14 - h)) :
    1 ≤ topHeapSlot h u ∧ topHeapSlot h u ≤ 32767 := by
  unfold topHeapSlot
  have hpow : 2^(14 - h) ≤ 16384 := by
    have : 14 - h ≤ 14 := by omega
    exact Nat.pow_le_pow_right (by omega) this
  have hpos : 1 ≤ 2^(14 - h) := Nat.one_le_pow _ _ (by omega)
  omega

theorem topHeapSlot_injective {h1 u1 h2 u2 : Nat}
    (hh1 : h1 ≤ 14) (hu1 : u1 < 2^(14 - h1))
    (hh2 : h2 ≤ 14) (hu2 : u2 < 2^(14 - h2))
    (heq : topHeapSlot h1 u1 = topHeapSlot h2 u2) :
    h1 = h2 ∧ u1 = u2 := by
  unfold topHeapSlot at heq
  have hle_eq : 14 - h1 = 14 - h2 := by
    cases Nat.lt_trichotomy (14 - h1) (14 - h2) with
    | inl hlt =>
      have hstep : 2^(14 - h1 + 1) ≤ 2^(14 - h2) := Nat.pow_le_pow_right (by omega) hlt
      have h2 : 2^(14 - h1 + 1) = 2 * 2^(14 - h1) := by rw [Nat.pow_succ]; omega
      omega
    | inr hge =>
      cases hge with
      | inl heq' => exact heq'
      | inr hgt =>
        have hstep : 2^(14 - h2 + 1) ≤ 2^(14 - h1) := Nat.pow_le_pow_right (by omega) hgt
        have h2 : 2^(14 - h2 + 1) = 2 * 2^(14 - h2) := by rw [Nat.pow_succ]; omega
        omega
  have hh : h1 = h2 := by omega
  subst hh
  exact ⟨rfl, by omega⟩

-- =========================================================================
-- 6. Exact Wire Size, Verify Count, KeyGen Count, Sign Count, and QuadFold Trees
-- =========================================================================

theorem s1_exact_architecture :
    -- Wire signature = R(32) + FORS(16 * 12 * 16) + 3 * WOTS(64 * 16) + HT(30 * 16)
    (32 + 16 * 12 * 16 + 3 * 64 * 16 + 30 * 16 = 6656) ∧
    -- Verify calls (|M| <= 64 B) = H_msg(3) + FORS(16*12 + 5) + 3*WOTS(89 + 21) + HT(30)
    (3 + (16 * 12 + 5) + 3 * (89 + 21) + 30 = 560) ∧
    -- Exact perfect 4-ary QuadFold trees: 64 -> 16 -> 4 -> 1 (21) and 16 -> 4 -> 1 (5)
    (16 + 4 + 1 = 21) ∧ (4 + 1 = 5) ∧
    -- KeyGen calls with 32 B Dual PRF: 2^14 * (32 + 4*64 + 21) + (2^14 - 1)
    (16384 * (32 + 256 + 21) + 16383 = 5079039) ∧
    -- 512 KiB Full-Cache Sign calls (|M| <= 64 B): Salt(3) + H_msg(3) + FORS(81909) + 2*L(79359) + L2_wots(199)
    (3 + 3 + (16 * (1024 + 2048 + 2047) + 5) + 2 * (256 * 309 + 255) + (32 + 167) = 240832) := by
  decide

end SlincsV2S1

-- Kernel axiom hygiene audit on all 29 public theorems (0 sorry, 0 native_decide, 0 custom axioms!)
#print axioms SlincsV2S1.listSum_lt_of_le_and_lt
#print axioms SlincsV2S1.list_eq_of_getElem_eq
#print axioms SlincsV2S1.wots_mt_antichain
#print axioms SlincsV2S1.choose_mono_left
#print axioms SlincsV2S1.cnsRankDesc_lt_choose
#print axioms SlincsV2S1.cnsRankDesc_injective
#print axioms SlincsV2S1.cnsUnrankDesc_spec
#print axioms SlincsV2S1.cnsUnrankDesc_injective
#print axioms SlincsV2S1.wotsMtUnrank_props
#print axioms SlincsV2S1.wotsMtUnrank_injective
#print axioms SlincsV2S1.wotsMtUnrank_spec_kat
#print axioms SlincsV2S1.s1_slice_capacities
#print axioms SlincsV2S1.word64_slice_capacities
#print axioms SlincsV2S1.byte_slice_capacities
#print axioms SlincsV2S1.all_payloads_lt_2_54
#print axioms SlincsV2S1.all_12_domains_range
#print axioms SlincsV2S1.tForsPrf_injective
#print axioms SlincsV2S1.tForsLeaf_injective
#print axioms SlincsV2S1.tForsNode_injective
#print axioms SlincsV2S1.tForsQuad_injective
#print axioms SlincsV2S1.tWotsPrf_injective
#print axioms SlincsV2S1.tWotsCh_injective
#print axioms SlincsV2S1.tWotsQuad_injective
#print axioms SlincsV2S1.tHtNode_injective
#print axioms SlincsV2S1.addr_disjoint_by_domain
#print axioms SlincsV2S1.structured_disjoint_from_raw_chunk
#print axioms SlincsV2S1.topHeapSlot_range
#print axioms SlincsV2S1.topHeapSlot_injective
#print axioms SlincsV2S1.s1_exact_architecture
