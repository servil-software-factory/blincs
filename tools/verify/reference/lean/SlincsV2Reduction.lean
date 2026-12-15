/-
  SlincsV2.Reduction — Lean 4 Kernel-Verified Appendix A SM-DSPR Proofs &
  Concrete SLINCS-128 Wire-Codec Bijection Proofs
  (zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms).

  Covers:
    [R1] Exact 4-game SM-DSPR identity, tight factor-3 bridge, interactive random-oracle
         transcript lift, and sharp 4-element counterexample (factor 2 strictly fails).
    [R2] Concrete SLINCS-128 48-byte VK & 6,656-byte 5-section wire codec exact length,
         round-trip, injectivity, and right-inverse canonicality (snapping directly into
         `SlincsV2EndToEnd.slincs128_byte_level_mu_suf_cma`).

  Note: All honest-target QuadFold/TriFold/Merkle/WOTS-MT extraction theorems, the genuine
  lazy-vs-full 3-layer [8,8,14] concrete scheme, all 9 constructive reduction wrappers, the
  interactive stateful multi-user MU-SUF-CMA master theorem, and the canonical byte-level
  bridge directly to `slincsVerify` live in `SlincsV2EndToEnd.lean` (mirrored 1-for-1 in
  `slincs_v2_end_to_end.ml`).
-/

namespace SlincsV2.Reduction

/-! ## Section 1: [R1] 4-Game SM-DSPR Exact Identity, Factor-3 Bridge, RO Lift & Sharpness -/

def countList {α : Type} (xs : List α) (P : α → Bool) : Nat :=
  xs.foldl (fun acc x => if P x then acc + 1 else acc) 0

private theorem foldl_count_shift {α : Type} (P : α → Bool) :
    ∀ (xs : List α) (n : Nat),
      xs.foldl (fun acc x => if P x then acc + 1 else acc) n = n + countList xs P
  | [], n => by simp [countList]
  | x :: xs, n => by
      simp only [countList, List.foldl]
      cases P x <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · rw [foldl_count_shift P xs n, foldl_count_shift P xs 0]; omega
      · rw [foldl_count_shift P xs (n + 1), foldl_count_shift P xs 1]; omega

private theorem countList_cons {α : Type} (x : α) (xs : List α) (P : α → Bool) :
    countList (x :: xs) P = (if P x then 1 else 0) + countList xs P := by
  simp only [countList, List.foldl]
  cases P x <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · change countList xs P = 0 + countList xs P; omega
  · rw [foldl_count_shift P xs 1]; rfl

private theorem countList_nil {α : Type} (P : α → Bool) : countList ([] : List α) P = 0 := rfl

/-- Exact 4-game SM-DSPR counting identity over any finite sample list `xs` and deterministic
preimage finder `A`:
  `count(D_A = SP) + count(W2_eq) = count(SP) + count(W3)`. -/
theorem four_game_dspr_exact_identity {α β : Type} [BEq α] [BEq β]
    (xs : List α) (f : α → β) (A : β → α) (sp : α → Bool)
    (huniq : ∀ x, sp x = false → (f (A (f x)) == f x) = true → (A (f x) == x) = true)
    (hself : ∀ x, (A (f x) == x) = true → (f (A (f x)) == f x) = true) :
    countList xs (fun x => (!(A (f x) == x)) == sp x) +
      countList xs (fun x => (A (f x) == x) && sp x) =
    countList xs sp +
      countList xs (fun x => (f (A (f x)) == f x) && !sp x) := by
  induction xs with
  | nil => simp [countList_nil]
  | cons x xs ih =>
      rw [countList_cons, countList_cons, countList_cons, countList_cons]
      cases hsp : sp x
      · cases ha : (A (f x) == x)
        · have hf : (f (A (f x)) == f x) = false := by
            cases hfv : (f (A (f x)) == f x)
            · rfl
            · have := huniq x hsp hfv; rw [ha] at this; exact absurd this (by decide)
          simp [hf]; omega
        · have hf := hself x ha
          simp [hf]; omega
      · cases (A (f x) == x) <;> simp <;> omega

/-- Tight factor-3 Bernstein-Hulsing bridge (`W1 + SP <= 3*W2 + DSPR`, equivalently
`Pr[W1] <= 3*Pr[W2] + (Pr[D_A = SP] - Pr[SP])` under fiber-size hypothesis `hfib`). -/
theorem four_game_bh19_factor3_bound {α β : Type} [BEq α] [BEq β]
    (xs : List α) (f : α → β) (A : β → α) (sp : α → Bool)
    (huniq : ∀ x, sp x = false → (f (A (f x)) == f x) = true → (A (f x) == x) = true)
    (hself : ∀ x, (A (f x) == x) = true → (f (A (f x)) == f x) = true)
    (hfib : countList xs (fun x => (A (f x) == x) && sp x) ≤
              countList xs (fun x => (f (A (f x)) == f x) && !(A (f x) == x))) :
    countList xs (fun x => f (A (f x)) == f x) + countList xs sp ≤
      3 * countList xs (fun x => (f (A (f x)) == f x) && !(A (f x) == x)) +
      countList xs (fun x => (!(A (f x) == x)) == sp x) := by
  have hid := four_game_dspr_exact_identity xs f A sp huniq hself
  have hpart : ∀ (ys : List α),
      countList ys (fun x => f (A (f x)) == f x) =
      countList ys (fun x => (f (A (f x)) == f x) && !(A (f x) == x)) +
      countList ys (fun x => (A (f x) == x) && sp x) +
      countList ys (fun x => (f (A (f x)) == f x) && !sp x) := by
    intro ys
    induction ys with
    | nil => simp [countList_nil]
    | cons x ys ih =>
        rw [countList_cons, countList_cons, countList_cons, countList_cons]
        cases ha : (A (f x) == x)
        · cases hsp : sp x
          · have hf : (f (A (f x)) == f x) = false := by
              cases hfv : (f (A (f x)) == f x)
              · rfl
              · have := huniq x hsp hfv; rw [ha] at this; exact absurd this (by decide)
            simp [hf]; omega
          · cases (f (A (f x)) == f x) <;> simp <;> omega
        · have hf := hself x ha
          cases (sp x) <;> simp [hf] <;> omega
  have hp := hpart xs
  omega

/-- Interactive Random-Oracle Transcript Lift: summing `four_game_dspr_exact_identity` over any
finite list of oracle transcripts `θs` preserves the exact 4-game identity globally. -/
theorem four_game_interactive_random_oracle_lift {Θ α β : Type} [BEq α] [BEq β]
    (θs : List Θ) (xs : List α) (f : Θ → α → β) (A : Θ → β → α) (sp : Θ → α → Bool)
    (huniq : ∀ θ x, sp θ x = false → (f θ (A θ (f θ x)) == f θ x) = true → (A θ (f θ x) == x) = true)
    (hself : ∀ θ x, (A θ (f θ x) == x) = true → (f θ (A θ (f θ x)) == f θ x) = true) :
    (θs.map fun θ => countList xs (fun x => (!(A θ (f θ x) == x)) == sp θ x)).sum +
      (θs.map fun θ => countList xs (fun x => (A θ (f θ x) == x) && sp θ x)).sum =
    (θs.map fun θ => countList xs (sp θ)).sum +
      (θs.map fun θ => countList xs (fun x => (f θ (A θ (f θ x)) == f θ x) && !sp θ x)).sum := by
  induction θs with
  | nil => simp
  | cons θ θs ih =>
      simp only [List.map_cons, List.sum_cons]
      have hθ := four_game_dspr_exact_identity xs (f θ) (A θ) (sp θ) (huniq θ) (hself θ)
      omega

/-- **Mechanized Sharpness Counterexample (Factor 2 Strictly Fails for the Signed Gap):**
On `Ω = Γ = {0, 1, 2, 3}` with two 2-to-1 fibers `f(x) = x / 2`, constant `A ≡ 0`, and `sp ≡ true`:
`Pr[W1] = 1/2`, `Pr[W2] = 1/4`, `Pr[D_A = sp] - Pr[sp] = -1/4`; factor 3 holds with exact equality
(`1/2 = 3*(1/4) + (-1/4)`) while factor 2 strictly fails (`2*(1/4) + (-1/4) = 1/4 < 1/2`). -/
theorem dspr_factor3_sharp_counterexample :
    let xs : List Nat := [0, 1, 2, 3]
    let f : Nat → Nat := fun x => x / 2
    let A : Nat → Nat := fun _ => 0
    let sp : Nat → Bool := fun _ => true
    let w1 := countList xs (fun x => f (A (f x)) == f x)
    let w2 := countList xs (fun x => (f (A (f x)) == f x) && !(A (f x) == x))
    let dspr := countList xs (fun x => (!(A (f x) == x)) == sp x)
    let cSp := countList xs sp
    w1 = 2 ∧ w2 = 1 ∧ dspr = 3 ∧ cSp = 4 ∧
    w1 + cSp = 3 * w2 + dspr ∧
    2 * w2 + dspr < w1 + cSp := by
  decide

/-! ## Section 2: [R2] Concrete SLINCS-128 48 B VK & 6,656 B 5-Section Canonical Wire Codec -/

abbrev Bytes := List UInt8

structure Slincs128VK where
  pkSeed : Bytes
  root   : Bytes
  hP     : pkSeed.length = 32
  hR     : root.length = 16

def encodeVK (vk : Slincs128VK) : Bytes := vk.pkSeed ++ vk.root

def decodeVK (bs : Bytes) : Option Slincs128VK :=
  if h : bs.length = 48 then
    some ⟨bs.take 32, bs.drop 32,
          by simp [List.length_take, h],
          by simp [List.length_drop, h]⟩
  else none

theorem encodeVK_length (vk : Slincs128VK) : (encodeVK vk).length = 48 := by
  simp [encodeVK, vk.hP, vk.hR]

theorem decodeVK_encodeVK (vk : Slincs128VK) : decodeVK (encodeVK vk) = some vk := by
  unfold decodeVK encodeVK
  have hl : (vk.pkSeed ++ vk.root).length = 48 := by simp [vk.hP, vk.hR]
  simp only [hl, ↓reduceDIte, Option.some.injEq]
  cases vk with
  | mk p r hp hr =>
      simp only [Slincs128VK.mk.injEq]
      constructor
      · rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      · rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega)]; simp

theorem encodeVK_decodeVK (bs : Bytes) (vk : Slincs128VK) (h : decodeVK bs = some vk) :
    encodeVK vk = bs := by
  unfold decodeVK at h
  split at h
  · injection h with hEq; subst hEq; simp [encodeVK, List.take_append_drop]
  · cases h

theorem encodeVK_injective (v1 v2 : Slincs128VK) (h : encodeVK v1 = encodeVK v2) : v1 = v2 := by
  have h1 := decodeVK_encodeVK v1
  have h2 := decodeVK_encodeVK v2
  rw [h, h2] at h1
  exact Option.some.inj h1.symm

structure Slincs128Sig where
  rand  : Bytes
  fors  : Bytes
  htL0  : Bytes
  htL1  : Bytes
  htL2  : Bytes
  hRand : rand.length = 32
  hFors : fors.length = 3072
  hL0   : htL0.length = 1152
  hL1   : htL1.length = 1152
  hL2   : htL2.length = 1248

def encodeSig (s : Slincs128Sig) : Bytes :=
  s.rand ++ s.fors ++ s.htL0 ++ s.htL1 ++ s.htL2

def decodeSig (bs : Bytes) : Option Slincs128Sig :=
  if h : bs.length = 6656 then
    let r0 := bs.drop 32
    let r1 := r0.drop 3072
    let r2 := r1.drop 1152
    let r3 := r2.drop 1152
    some ⟨bs.take 32, r0.take 3072, r1.take 1152, r2.take 1152, r3,
          by simp [List.length_take, h],
          by simp [r0, List.length_take, List.length_drop, h],
          by simp [r1, r0, List.length_take, List.length_drop, h],
          by simp [r2, r1, r0, List.length_take, List.length_drop, h],
          by simp [r3, r2, r1, r0, List.length_drop, h]⟩
  else none

theorem encodeSig_length (s : Slincs128Sig) : (encodeSig s).length = 6656 := by
  simp [encodeSig, s.hRand, s.hFors, s.hL0, s.hL1, s.hL2]

private theorem take_append_exact {α : Type} (xs ys : List α) (n : Nat) (h : xs.length = n) :
    (xs ++ ys).take n = xs := by
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

private theorem drop_append_exact {α : Type} (xs ys : List α) (n : Nat) (h : xs.length = n) :
    (xs ++ ys).drop n = ys := by
  rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega)]; simp

theorem decodeSig_encodeSig (s : Slincs128Sig) : decodeSig (encodeSig s) = some s := by
  unfold decodeSig encodeSig
  have hl : (s.rand ++ s.fors ++ s.htL0 ++ s.htL1 ++ s.htL2).length = 6656 := by
    simp [s.hRand, s.hFors, s.hL0, s.hL1, s.hL2]
  simp only [hl, ↓reduceDIte, Option.some.injEq]
  cases s with
  | mk r f l0 l1 l2 hr hf h0 h1 h2 =>
      simp only [Slincs128Sig.mk.injEq, List.append_assoc]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · exact take_append_exact r _ 32 hr
      · rw [drop_append_exact r _ 32 hr]; exact take_append_exact f _ 3072 hf
      · rw [drop_append_exact r _ 32 hr, drop_append_exact f _ 3072 hf]
        exact take_append_exact l0 _ 1152 h0
      · rw [drop_append_exact r _ 32 hr, drop_append_exact f _ 3072 hf, drop_append_exact l0 _ 1152 h0]
        exact take_append_exact l1 _ 1152 h1
      · rw [drop_append_exact r _ 32 hr, drop_append_exact f _ 3072 hf,
            drop_append_exact l0 _ 1152 h0, drop_append_exact l1 _ 1152 h1]

theorem encodeSig_decodeSig (bs : Bytes) (s : Slincs128Sig) (h : decodeSig bs = some s) :
    encodeSig s = bs := by
  unfold decodeSig at h
  split at h
  · injection h with hEq; subst hEq
    simp only [encodeSig, List.append_assoc, List.take_append_drop]
  · cases h

theorem encodeSig_injective (s1 s2 : Slincs128Sig) (h : encodeSig s1 = encodeSig s2) : s1 = s2 := by
  have h1 := decodeSig_encodeSig s1
  have h2 := decodeSig_encodeSig s2
  rw [h, h2] at h1
  exact Option.some.inj h1.symm

end SlincsV2.Reduction

#print axioms SlincsV2.Reduction.four_game_dspr_exact_identity
#print axioms SlincsV2.Reduction.four_game_bh19_factor3_bound
#print axioms SlincsV2.Reduction.four_game_interactive_random_oracle_lift
#print axioms SlincsV2.Reduction.dspr_factor3_sharp_counterexample
#print axioms SlincsV2.Reduction.encodeVK_length
#print axioms SlincsV2.Reduction.decodeVK_encodeVK
#print axioms SlincsV2.Reduction.encodeVK_decodeVK
#print axioms SlincsV2.Reduction.encodeVK_injective
#print axioms SlincsV2.Reduction.encodeSig_length
#print axioms SlincsV2.Reduction.decodeSig_encodeSig
#print axioms SlincsV2.Reduction.encodeSig_decodeSig
#print axioms SlincsV2.Reduction.encodeSig_injective
