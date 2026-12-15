/-
  SlincsV2Prob.lean — finite product games and multinomial negative association.
  The factors here are whole grids; the laws inside them are parameters. This
  module proves the coupled event marginals, instantiates the CNS map, bounds
  seed collisions, extracts typed witnesses, and evaluates structural costs.
  See SlincsV2Log for registration and indexing, SlincsV2MuNa for coverage,
  and the views and sampling modules for independent challenger coins.
-/

import S1_Formal
import SlincsV2Fors
import SlincsV2EndToEnd

namespace SlincsV2Prob

open SlincsV2S1
open SlincsV2.Fors
open SlincsV2EndToEnd

/-! =========================================================================
    PART I (`M25`): Finite Discrete Probability Monad (`FinDist`) & Laws
    ========================================================================= -/

/-- A finite discrete probability distribution represented as a list of `(weight, outcome)` pairs.
Using exact nonnegative integer weights yields division-free exact probability identities
`mass d1 P1 * totalW d2 = mass d2 P2 * totalW d1` across arbitrary finite spaces without Mathlib. -/
abbrev FinDist (α : Type) := List (Nat × α)

def totalW {α : Type} (d : FinDist α) : Nat :=
  d.foldr (fun p acc => p.1 + acc) 0

noncomputable def mass {α : Type} (d : FinDist α) (P : α → Prop) : Nat :=
  letI := Classical.propDecidable
  d.foldr (fun p acc => (if P p.2 then p.1 else 0) + acc) 0

def expNat {α : Type} (d : FinDist α) (f : α → Nat) : Nat :=
  d.foldr (fun p acc => p.1 * f p.2 + acc) 0

def expInt {α : Type} (d : FinDist α) (f : α → Int) : Int :=
  d.foldr (fun p acc => (p.1 : Int) * f p.2 + acc) 0

def dPure {α : Type} (a : α) : FinDist α := [(1, a)]

def dUnif {α : Type} (xs : List α) : FinDist α := xs.map (fun a => (1, a))

def dMap {α β : Type} (d : FinDist α) (f : α → β) : FinDist β :=
  d.map (fun p => (p.1, f p.2))

def dScale {α : Type} (w : Nat) (d : FinDist α) : FinDist α :=
  d.map (fun p => (w * p.1, p.2))

def dBind {α β : Type} (d : FinDist α) (k : α → FinDist β) : FinDist β :=
  d.flatMap (fun p => dScale p.1 (k p.2))

/-- Exact cross-multiplied probability equality `Pr_{d1}[P1] = Pr_{d2}[P2]`. -/
def ProbEq {α β : Type} (d1 : FinDist α) (P1 : α → Prop) (d2 : FinDist β) (P2 : β → Prop) : Prop :=
  mass d1 P1 * totalW d2 = mass d2 P2 * totalW d1

/-- Exact distributional equality of two discrete distributions over the same outcome space. -/
def DistEq {α : Type} (d1 d2 : FinDist α) : Prop :=
  ∀ P : α → Prop, ProbEq d1 P d2 P

-- Basic algebraic laws for `totalW`, `mass`, `expNat`, `expInt`

theorem totalW_nil {α : Type} : totalW ([] : FinDist α) = 0 := rfl
theorem totalW_cons {α : Type} (p : Nat × α) (tl : FinDist α) :
    totalW (p :: tl) = p.1 + totalW tl := rfl

theorem totalW_append {α : Type} (d1 d2 : FinDist α) :
    totalW (d1 ++ d2) = totalW d1 + totalW d2 := by
  induction d1 with
  | nil => simp [totalW]
  | cons p tl ih => simp only [List.cons_append, totalW_cons, ih, Nat.add_assoc]

theorem totalW_scale {α : Type} (w : Nat) (d : FinDist α) :
    totalW (dScale w d) = w * totalW d := by
  induction d with
  | nil => simp [dScale, totalW]
  | cons p tl ih =>
      simp only [dScale, List.map_cons, totalW_cons] at ih ⊢
      rw [ih, Nat.mul_add]

theorem totalW_map {α β : Type} (d : FinDist α) (f : α → β) :
    totalW (dMap d f) = totalW d := by
  induction d with
  | nil => rfl
  | cons p tl ih => simp only [dMap, List.map_cons, totalW_cons] at ih ⊢; rw [ih]

theorem totalW_unif {α : Type} (xs : List α) : totalW (dUnif xs) = xs.length := by
  induction xs with
  | nil => rfl
  | cons a tl ih => simp only [dUnif, List.map_cons, totalW_cons, List.length_cons] at ih ⊢; omega

theorem totalW_pure {α : Type} (a : α) : totalW (dPure a) = 1 := rfl

theorem totalW_bind_const {α β : Type} (d : FinDist α) (k : α → FinDist β) (Z : Nat)
    (hZ : ∀ a, totalW (k a) = Z) :
    totalW (dBind d k) = totalW d * Z := by
  induction d with
  | nil => simp [dBind, totalW]
  | cons p tl ih =>
      simp only [dBind, List.flatMap_cons] at ih ⊢
      rw [totalW_append, totalW_scale, hZ, totalW_cons, ih, Nat.add_mul]

theorem totalW_bind_pos {α β : Type} (d : FinDist α) (k : α → FinDist β)
    (hd : 0 < totalW d) (hk : ∀ a, 0 < totalW (k a)) :
    0 < totalW (dBind d k) := by
  induction d with
  | nil => exact absurd hd (Nat.lt_irrefl 0)
  | cons p tl ih =>
      simp only [dBind, List.flatMap_cons]
      rw [totalW_append, totalW_scale]
      by_cases hp : 0 < p.1
      · exact Nat.lt_of_lt_of_le (Nat.mul_pos hp (hk p.2)) (Nat.le_add_right _ _)
      · have hp0 : p.1 = 0 := by omega
        have htl : 0 < totalW tl := by rw [totalW_cons, hp0, Nat.zero_add] at hd; exact hd
        exact Nat.lt_of_lt_of_le (ih htl) (Nat.le_add_left _ _)

theorem mass_nil {α : Type} (P : α → Prop) : mass ([] : FinDist α) P = 0 := rfl

theorem mass_cons {α : Type} (p : Nat × α) (tl : FinDist α) (P : α → Prop) :
    mass (p :: tl) P = (letI := Classical.propDecidable; (if P p.2 then p.1 else 0) + mass tl P) := rfl

theorem mass_append {α : Type} (d1 d2 : FinDist α) (P : α → Prop) :
    mass (d1 ++ d2) P = mass d1 P + mass d2 P := by
  induction d1 with
  | nil => simp [mass]
  | cons p tl ih =>
      simp only [List.cons_append, mass_cons] at ih ⊢
      rw [ih, Nat.add_assoc]

theorem mass_scale {α : Type} (w : Nat) (d : FinDist α) (P : α → Prop) :
    mass (dScale w d) P = w * mass d P := by
  induction d with
  | nil => simp [dScale, mass]
  | cons p tl ih =>
      simp only [dScale, List.map_cons, mass_cons] at ih ⊢
      rw [ih, Nat.mul_add]
      by_cases hp : P p.2 <;> simp [hp]

theorem mass_map {α β : Type} (d : FinDist α) (f : α → β) (P : β → Prop) :
    mass (dMap d f) P = mass d (fun a => P (f a)) := by
  induction d with
  | nil => rfl
  | cons p tl ih => simp only [dMap, List.map_cons, mass_cons] at ih ⊢; rw [ih]

theorem expNat_nil {α : Type} (f : α → Nat) : expNat ([] : FinDist α) f = 0 := rfl
theorem expNat_cons {α : Type} (p : Nat × α) (tl : FinDist α) (f : α → Nat) :
    expNat (p :: tl) f = p.1 * f p.2 + expNat tl f := rfl

theorem mass_congr {α : Type} (d : FinDist α) (P Q : α → Prop) (h : ∀ a, P a ↔ Q a) :
    mass d P = mass d Q := by
  induction d with
  | nil => rfl
  | cons p tl ih =>
      simp only [mass_cons]
      rw [ih]
      by_cases hp : P p.2
      · have hq : Q p.2 := (h p.2).mp hp; simp [hp, hq]
      · have hq : ¬ Q p.2 := fun h' => hp ((h p.2).mpr h'); simp [hp, hq]

theorem mass_mono {α : Type} (d : FinDist α) (P Q : α → Prop) (h : ∀ a, P a → Q a) :
    mass d P ≤ mass d Q := by
  induction d with
  | nil => exact Nat.le_refl 0
  | cons p tl ih =>
      simp only [mass_cons]
      by_cases hp : P p.2
      · have hq : Q p.2 := h p.2 hp; simp [hp, hq]; omega
      · by_cases hq : Q p.2 <;> simp [hp, hq] <;> omega

theorem mass_le_totalW {α : Type} (d : FinDist α) (P : α → Prop) :
    mass d P ≤ totalW d := by
  induction d with
  | nil => exact Nat.le_refl 0
  | cons p tl ih =>
      simp only [mass_cons, totalW_cons]
      by_cases hp : P p.2 <;> simp [hp] <;> omega

theorem mass_or_le {α : Type} (d : FinDist α) (P Q : α → Prop) :
    mass d (fun a => P a ∨ Q a) ≤ mass d P + mass d Q := by
  induction d with
  | nil => exact Nat.le_refl 0
  | cons p tl ih =>
      simp only [mass_cons]
      by_cases hp : P p.2 <;> by_cases hq : Q p.2 <;> simp [hp, hq] <;> omega

theorem mass_unif_eq_countProp {α : Type} (xs : List α) (P : α → Prop) :
    mass (dUnif xs) P = countProp xs P := by
  induction xs with
  | nil => rfl
  | cons a tl ih =>
      simp only [dUnif, List.map_cons, mass_cons, countProp, List.filter_cons] at ih ⊢
      by_cases hp : P a
      · simp [hp, ih]; omega
      · simp [hp, ih]

theorem mass_bind_const {α β : Type} (d : FinDist α) (d2 : FinDist β) (P : β → Prop) :
    mass (dBind d (fun _ => d2)) P = totalW d * mass d2 P := by
  induction d with
  | nil => simp [dBind, mass, totalW]
  | cons p tl ih =>
      simp only [dBind, List.flatMap_cons] at ih ⊢
      rw [mass_append, mass_scale, ih, totalW_cons, Nat.add_mul]

theorem mass_bind_expNat {α β : Type} (d : FinDist α) (k : α → FinDist β) (P : β → Prop) :
    mass (dBind d k) P = expNat d (fun a => mass (k a) P) := by
  induction d with
  | nil => simp [dBind, mass, expNat]
  | cons p tl ih =>
      simp only [dBind, List.flatMap_cons, expNat, List.foldr_cons] at ih ⊢
      rw [mass_append, mass_scale, ih]

theorem totalW_bind_expNat {α β : Type} (d : FinDist α) (k : α → FinDist β) :
    totalW (dBind d k) = expNat d (fun a => totalW (k a)) := by
  induction d with
  | nil => simp [dBind, totalW, expNat]
  | cons p tl ih =>
      simp only [dBind, List.flatMap_cons, expNat, List.foldr_cons] at ih ⊢
      rw [totalW_append, totalW_scale, ih]

theorem expNat_append {α : Type} (d1 d2 : FinDist α) (f : α → Nat) :
    expNat (d1 ++ d2) f = expNat d1 f + expNat d2 f := by
  induction d1 with
  | nil => simp [expNat]
  | cons p tl ih => simp [expNat, List.foldr_cons] at ih ⊢; omega

theorem expNat_scale {α : Type} (w : Nat) (d : FinDist α) (f : α → Nat) :
    expNat (dScale w d) f = w * expNat d f := by
  induction d with
  | nil => simp [dScale, expNat]
  | cons p tl ih =>
      simp only [dScale, List.map_cons, expNat, List.foldr_cons] at ih ⊢
      rw [ih, Nat.mul_add, Nat.mul_assoc]

theorem expNat_const {α : Type} (d : FinDist α) (c : Nat) :
    expNat d (fun _ => c) = totalW d * c := by
  induction d with
  | nil => simp [expNat, totalW]
  | cons p tl ih =>
      simp only [expNat, List.foldr_cons, totalW_cons] at ih ⊢
      rw [ih, Nat.add_mul]

theorem expNat_add {α : Type} (d : FinDist α) (f g : α → Nat) :
    expNat d (fun a => f a + g a) = expNat d f + expNat d g := by
  induction d with
  | nil => simp [expNat]
  | cons p tl ih =>
      simp only [expNat, List.foldr_cons] at ih ⊢
      rw [ih, Nat.mul_add]; omega

theorem expNat_mul_const_left {α : Type} (d : FinDist α) (c : Nat) (f : α → Nat) :
    expNat d (fun a => c * f a) = c * expNat d f := by
  induction d with
  | nil => simp [expNat]
  | cons p tl ih =>
      simp only [expNat, List.foldr_cons] at ih ⊢
      rw [ih, Nat.mul_add, Nat.mul_left_comm]

theorem expNat_mul_const_right {α : Type} (d : FinDist α) (f : α → Nat) (c : Nat) :
    expNat d (fun a => f a * c) = expNat d f * c := by
  induction d with
  | nil => simp [expNat]
  | cons p tl ih =>
      simp only [expNat, List.foldr_cons] at ih ⊢
      rw [ih, Nat.add_mul, Nat.mul_assoc]

theorem expNat_map {α β : Type} (d : FinDist α) (h : α → β) (f : β → Nat) :
    expNat (dMap d h) f = expNat d (fun a => f (h a)) := by
  induction d with
  | nil => rfl
  | cons p tl ih => simp [dMap, expNat, List.foldr_cons] at ih ⊢; rw [ih]

theorem expNat_bind {α β : Type} (d : FinDist α) (k : α → FinDist β) (f : β → Nat) :
    expNat (dBind d k) f = expNat d (fun a => expNat (k a) f) := by
  induction d with
  | nil => rfl
  | cons p tl ih =>
      change expNat (dScale p.1 (k p.2) ++ dBind tl k) f = p.1 * expNat (k p.2) f + expNat tl (fun a => expNat (k a) f)
      rw [expNat_append, expNat_scale, ih]

theorem expNat_congr {α : Type} (d : FinDist α) (f g : α → Nat) (h : ∀ a, f a = g a) :
    expNat d f = expNat d g := by
  induction d with
  | nil => rfl
  | cons p tl ih => simp only [expNat_cons] at ih ⊢; rw [h, ih]

theorem expNat_mono {α : Type} (d : FinDist α) (f g : α → Nat) (h : ∀ a, f a ≤ g a) :
    expNat d f ≤ expNat d g := by
  induction d with
  | nil => exact Nat.le_refl 0
  | cons p tl ih =>
      simp only [expNat_cons]
      exact Nat.add_le_add (Nat.mul_le_mul_left p.1 (h p.2)) ih

/-- **Exact Fubini / Commutativity of Independent Draws (`M25`):** -/
theorem expNat_comm {α β : Type} (d1 : FinDist α) (d2 : FinDist β) (f : α → β → Nat) :
    expNat d1 (fun a => expNat d2 (fun b => f a b)) =
    expNat d2 (fun b => expNat d1 (fun a => f a b)) := by
  induction d1 with
  | nil =>
      rw [expNat_nil]; symm
      have h0 : expNat d2 (fun b => expNat ([] : FinDist α) (fun a => f a b)) = expNat d2 (fun _ => 0) :=
        expNat_congr d2 _ _ (fun _ => rfl)
      rw [h0, expNat_const, Nat.mul_zero]
  | cons p tl ih =>
      rw [expNat_cons, ih]
      have h1 : expNat d2 (fun b => expNat (p :: tl) (fun a => f a b)) =
          expNat d2 (fun b => p.1 * f p.2 b + expNat tl (fun a => f a b)) :=
        expNat_congr d2 _ _ (fun _ => rfl)
      rw [h1, expNat_add, expNat_mul_const_left]

/-- **Associativity of Probabilistic Programs (`dist_bind_assoc`, `M25`):** -/
theorem dist_bind_assoc {α β γ : Type} (d : FinDist α) (f : α → FinDist β) (g : β → FinDist γ) :
    DistEq (dBind (dBind d f) g) (dBind d (fun a => dBind (f a) g)) := by
  intro P
  unfold ProbEq
  have hm : mass (dBind (dBind d f) g) P = mass (dBind d (fun a => dBind (f a) g)) P := by
    rw [mass_bind_expNat, expNat_bind, mass_bind_expNat]
    exact expNat_congr d _ _ (fun a => (mass_bind_expNat (f a) g P).symm)
  have hw : totalW (dBind (dBind d f) g) = totalW (dBind d (fun a => dBind (f a) g)) := by
    rw [totalW_bind_expNat, expNat_bind, totalW_bind_expNat]
    exact expNat_congr d _ _ (fun a => (totalW_bind_expNat (f a) g).symm)
  rw [hm, hw]

/-- **Commutativity of Independent Draws (`dist_bind_comm`, `M25`):** -/
theorem dist_bind_comm {α β γ : Type} (d1 : FinDist α) (d2 : FinDist β) (k : α → β → FinDist γ) :
    DistEq (dBind d1 (fun a => dBind d2 (fun b => k a b)))
           (dBind d2 (fun b => dBind d1 (fun a => k a b))) := by
  intro P
  unfold ProbEq
  have hm : mass (dBind d1 (fun a => dBind d2 (fun b => k a b))) P =
      mass (dBind d2 (fun b => dBind d1 (fun a => k a b))) P := by
    rw [mass_bind_expNat, mass_bind_expNat]
    rw [expNat_congr d1 _ _ (fun a => mass_bind_expNat d2 (fun b => k a b) P)]
    rw [expNat_congr d2 _ _ (fun b => mass_bind_expNat d1 (fun a => k a b) P)]
    exact expNat_comm d1 d2 (fun a b => mass (k a b) P)
  have hw : totalW (dBind d1 (fun a => dBind d2 (fun b => k a b))) =
      totalW (dBind d2 (fun b => dBind d1 (fun a => k a b))) := by
    rw [totalW_bind_expNat, totalW_bind_expNat]
    rw [expNat_congr d1 _ _ (fun a => totalW_bind_expNat d2 (fun b => k a b))]
    rw [expNat_congr d2 _ _ (fun b => totalW_bind_expNat d1 (fun a => k a b))]
    exact expNat_comm d1 d2 (fun a b => totalW (k a b))
  rw [hm, hw]

/-- **Marginalization of Unused Independent Draws (`dist_bind_unused`, `M25`):** -/
theorem dist_bind_unused {α β : Type} (d1 : FinDist α) (d2 : FinDist β) :
    DistEq (dBind d1 (fun _ => d2)) d2 := by
  intro P
  unfold ProbEq
  rw [mass_bind_const, totalW_bind_const d1 (fun _ => d2) (totalW d2) (fun _ => rfl)]
  rw [Nat.mul_comm (mass d2 P) (totalW d1 * totalW d2), Nat.mul_right_comm]

/-- **Pointwise Event Congruence under `dBind` (`probEq_bind_ignore_second`, `M25`):**
If event `P` depends only on `a` (ignoring `b`), marginalizing out independent `d2` preserves
exact probability. -/
theorem probEq_bind_ignore_second {α β : Type} (d1 : FinDist α) (d2 : FinDist β) (P : α → Prop) :
    ProbEq (dBind d1 (fun a => dMap d2 (fun b => (a, b)))) (fun p => P p.1) d1 P := by
  unfold ProbEq
  have hm : mass (dBind d1 (fun a => dMap d2 (fun b => (a, b)))) (fun p => P p.1) =
      mass d1 P * totalW d2 := by
    rw [mass_bind_expNat]
    have hstep : ∀ a : α, mass (dMap d2 (fun b => (a, b))) (fun p => P p.1) =
        (letI := Classical.propDecidable; if P a then totalW d2 else 0) := by
      intro a
      rw [mass_map]
      by_cases hp : P a
      · simp only [hp, ↓reduceIte]
        induction d2 with
        | nil => rfl
        | cons q tl ih => rw [mass_cons, totalW_cons]; simp only [↓reduceIte]; rw [ih]
      · simp only [hp, ↓reduceIte]
        induction d2 with
        | nil => rfl
        | cons q tl ih => rw [mass_cons]; simp only [↓reduceIte, Nat.zero_add]; exact ih
    rw [expNat_congr d1 _ _ hstep]
    induction d1 with
    | nil => simp [expNat, mass]
    | cons q tl ih =>
        rw [expNat_cons, mass_cons, ih, Nat.add_mul]
        by_cases hp : P q.2 <;> simp [hp]
  have hw : totalW (dBind d1 (fun a => dMap d2 (fun b => (a, b)))) = totalW d1 * totalW d2 :=
    totalW_bind_const d1 _ (totalW d2) (fun _ => totalW_map d2 _)
  rw [hm, hw, Nat.mul_assoc, Nat.mul_comm (totalW d2) (totalW d1), ← Nat.mul_assoc]

/-- Transitivity of exact cross-multiplied probability equality (for positive-weight distributions). -/
theorem probEq_trans {α β γ : Type} {d1 : FinDist α} {d2 : FinDist β} {d3 : FinDist γ}
    {P1 : α → Prop} {P2 : β → Prop} {P3 : γ → Prop}
    (h2 : 0 < totalW d2) (h12 : ProbEq d1 P1 d2 P2) (h23 : ProbEq d2 P2 d3 P3) :
    ProbEq d1 P1 d3 P3 := by
  unfold ProbEq at h12 h23 ⊢
  have hmul : mass d1 P1 * totalW d3 * totalW d2 = mass d3 P3 * totalW d1 * totalW d2 := by
    calc mass d1 P1 * totalW d3 * totalW d2
        = (mass d1 P1 * totalW d2) * totalW d3 := by rw [Nat.mul_right_comm]
      _ = (mass d2 P2 * totalW d1) * totalW d3 := by rw [h12]
      _ = (mass d2 P2 * totalW d3) * totalW d1 := by rw [Nat.mul_right_comm]
      _ = (mass d3 P3 * totalW d2) * totalW d1 := by rw [h23]
      _ = mass d3 P3 * totalW d1 * totalW d2 := by rw [Nat.mul_right_comm]
  exact Nat.eq_of_mul_eq_mul_right h2 hmul

theorem probEq_symm {α β : Type} {d1 : FinDist α} {d2 : FinDist β}
    {P1 : α → Prop} {P2 : β → Prop} (h : ProbEq d1 P1 d2 P2) :
    ProbEq d2 P2 d1 P1 := h.symm

theorem probEq_congr_left {α β : Type} {d1 : FinDist α} {d2 : FinDist β}
    {P1 P1' : α → Prop} {P2 : β → Prop}
    (heq : ∀ a, P1 a ↔ P1' a) (h : ProbEq d1 P1 d2 P2) : ProbEq d1 P1' d2 P2 := by
  unfold ProbEq at h ⊢; rw [← mass_congr d1 P1 P1' heq]; exact h

theorem probEq_map {α β : Type} (d : FinDist α) (f : α → β) (P : β → Prop) :
    ProbEq (dMap d f) P d (fun a => P (f a)) := by
  unfold ProbEq; rw [mass_map, totalW_map]

/-- Exact expansion of a weighted discrete distribution into a finite uniform sample list:
bridges `FinDist` directly to `SlincsV2EndToEnd.countProp` without re-proving pointwise core. -/
def expandDist {α : Type} (d : FinDist α) : List α :=
  d.flatMap (fun p => List.replicate p.1 p.2)

theorem length_expandDist {α : Type} (d : FinDist α) : (expandDist d).length = totalW d := by
  induction d with
  | nil => rfl
  | cons p tl ih =>
      simp only [expandDist, List.flatMap_cons, List.length_append, List.length_replicate, totalW_cons] at ih ⊢
      omega

theorem countProp_append {α : Type} (xs ys : List α) (P : α → Prop) :
    countProp (xs ++ ys) P = countProp xs P + countProp ys P := by
  unfold countProp; rw [List.filter_append, List.length_append]

theorem countProp_replicate {α : Type} (n : Nat) (a : α) (P : α → Prop) :
    countProp (List.replicate n a) P = (letI := Classical.propDecidable; if P a then n else 0) := by
  induction n with
  | zero => by_cases hp : P a <;> simp [countProp, hp]
  | succ k ih =>
      simp only [List.replicate_succ, countProp, List.filter_cons] at ih ⊢
      by_cases hp : P a <;> simp [hp] at ih ⊢ <;> omega

theorem countProp_expandDist {α : Type} (d : FinDist α) (P : α → Prop) :
    countProp (expandDist d) P = mass d P := by
  induction d with
  | nil => rfl
  | cons p tl ih =>
      simp only [expandDist, List.flatMap_cons, mass_cons] at ih ⊢
      rw [countProp_append, countProp_replicate, ih]

/-- Product distribution `d1 × d2`. -/
def dProd {α β : Type} (d1 : FinDist α) (d2 : FinDist β) : FinDist (α × β) :=
  dBind d1 (fun a => dMap d2 (fun b => (a, b)))

theorem totalW_prod {α β : Type} (d1 : FinDist α) (d2 : FinDist β) :
    totalW (dProd d1 d2) = totalW d1 * totalW d2 :=
  totalW_bind_const d1 _ (totalW d2) (fun _ => totalW_map d2 _)

theorem totalW_prod_pos {α β : Type} {d1 : FinDist α} {d2 : FinDist β}
    (h1 : 0 < totalW d1) (h2 : 0 < totalW d2) : 0 < totalW (dProd d1 d2) := by
  rw [totalW_prod]; exact Nat.mul_pos h1 h2

/-- Marginalizing out the first coordinate of an independent product `d1 × d2`. -/
theorem probEq_prod_snd {α β : Type} (d1 : FinDist α) (d2 : FinDist β) (P : β → Prop) :
    ProbEq (dProd d1 d2) (fun p => P p.2) d2 P := by
  unfold dProd ProbEq
  have hm : mass (dBind d1 (fun a => dMap d2 (fun b => (a, b)))) (fun p => P p.2) =
      totalW d1 * mass d2 P := by
    rw [mass_bind_expNat]
    rw [expNat_congr d1 _ (fun _ => mass d2 P) (fun _ => by rw [mass_map])]
    exact expNat_const d1 _
  have hw : totalW (dBind d1 (fun a => dMap d2 (fun b => (a, b)))) = totalW d1 * totalW d2 :=
    totalW_prod d1 d2
  rw [hm, hw, Nat.mul_comm (mass d2 P) (totalW d1 * totalW d2), Nat.mul_right_comm]

/-- Marginalizing out the second coordinate of an independent product `d1 × d2`. -/
theorem probEq_prod_fst {α β : Type} (d1 : FinDist α) (d2 : FinDist β) (P : α → Prop) :
    ProbEq (dProd d1 d2) (fun p => P p.1) d1 P :=
  probEq_bind_ignore_second d1 d2 P

/-- Swapping coordinates in an independent product `d1 × d2` preserves every event probability. -/
theorem probEq_prod_swap {α β : Type} (d1 : FinDist α) (d2 : FinDist β) (P : α → β → Prop) :
    ProbEq (dProd d1 d2) (fun p => P p.1 p.2) (dProd d2 d1) (fun p => P p.2 p.1) := by
  unfold dProd ProbEq
  have hm : mass (dBind d1 (fun a => dMap d2 (fun b => (a, b)))) (fun p => P p.1 p.2) =
      mass (dBind d2 (fun b => dMap d1 (fun a => (b, a)))) (fun p => P p.2 p.1) := by
    rw [mass_bind_expNat, mass_bind_expNat]
    have h1 : ∀ a, mass (dMap d2 (fun b => (a, b))) (fun p => P p.1 p.2) =
        expNat d2 (fun b => letI := Classical.propDecidable; if P a b then 1 else 0) := by
      intro a; rw [mass_map]
      induction d2 with
      | nil => rfl
      | cons q tl ih =>
          rw [mass_cons, expNat_cons, ih]
          by_cases hp : P a q.2 <;> simp [hp]
    have h2 : ∀ b, mass (dMap d1 (fun a => (b, a))) (fun p => P p.2 p.1) =
        expNat d1 (fun a => letI := Classical.propDecidable; if P a b then 1 else 0) := by
      intro b; rw [mass_map]
      induction d1 with
      | nil => rfl
      | cons q tl ih =>
          rw [mass_cons, expNat_cons, ih]
          by_cases hp : P q.2 b <;> simp [hp]
    rw [expNat_congr d1 _ _ h1, expNat_congr d2 _ _ h2]
    exact expNat_comm d1 d2 _
  have hw1 : totalW (dBind d1 (fun a => dMap d2 (fun b => (a, b)))) = totalW d1 * totalW d2 :=
    totalW_prod d1 d2
  have hw2 : totalW (dBind d2 (fun b => dMap d1 (fun a => (b, a)))) = totalW d2 * totalW d1 :=
    totalW_prod d2 d1
  rw [hm, hw1, hw2, Nat.mul_comm (totalW d1) (totalW d2)]

/-- Generalized product marginalization: if `P : α → β → Prop` agrees with `Q : β → Prop` after
projecting through a deterministic function `f : α × β → γ`, or ignores `α`, exact `ProbEq` holds. -/
theorem probEq_bind_congr_const {α β γ : Type} (d : FinDist α)
    (k1 : α → FinDist β) (k2 : α → FinDist γ) (Z1 Z2 : Nat)
    (P1 : β → Prop) (P2 : γ → Prop)
    (hZ1 : ∀ a, totalW (k1 a) = Z1) (hZ2 : ∀ a, totalW (k2 a) = Z2)
    (heq : ∀ a, ProbEq (k1 a) P1 (k2 a) P2) :
    ProbEq (dBind d k1) P1 (dBind d k2) P2 := by
  unfold ProbEq at heq ⊢
  rw [mass_bind_expNat, mass_bind_expNat, totalW_bind_const d k1 Z1 hZ1, totalW_bind_const d k2 Z2 hZ2]
  rw [← Nat.mul_assoc, Nat.mul_right_comm (expNat d (fun a => mass (k1 a) P1)) (totalW d) Z2]
  rw [← Nat.mul_assoc, Nat.mul_right_comm (expNat d (fun a => mass (k2 a) P2)) (totalW d) Z1]
  congr 1
  rw [← expNat_mul_const_right, ← expNat_mul_const_right]
  exact expNat_congr d _ _ (fun a => by have := heq a; rw [hZ1 a, hZ2 a] at this; exact this)

/-- Exact nonnegative rational probability representation `(num, den)` (`den > 0`) for clean
normalized probability inequalities across distinct game distributions. -/
structure ProbQ where
  num : Nat
  den : Nat
  pos : 0 < den

noncomputable def probOf {α : Type} (d : FinDist α) (hpos : 0 < totalW d) (P : α → Prop) : ProbQ :=
  ⟨mass d P, totalW d, hpos⟩

def ProbQ.le (p q : ProbQ) : Prop := p.num * q.den ≤ q.num * p.den
def ProbQ.eq (p q : ProbQ) : Prop := p.num * q.den = q.num * p.den

def ProbQ.add (p q : ProbQ) : ProbQ :=
  ⟨p.num * q.den + q.num * p.den, p.den * q.den, Nat.mul_pos p.pos q.pos⟩

def ProbQ.absDiff (p q : ProbQ) : ProbQ :=
  let a := p.num * q.den; let b := q.num * p.den
  ⟨if a ≥ b then a - b else b - a, p.den * q.den, Nat.mul_pos p.pos q.pos⟩

theorem ProbQ.le_of_eq_left {p p' q : ProbQ} (heq : ProbQ.eq p p') (hle : ProbQ.le p' q) :
    ProbQ.le p q := by
  unfold ProbQ.eq at heq; unfold ProbQ.le at hle ⊢
  have h1 : p.num * q.den * p'.den ≤ q.num * p.den * p'.den := by
    calc p.num * q.den * p'.den = (p.num * p'.den) * q.den := by rw [Nat.mul_right_comm]
      _ = (p'.num * p.den) * q.den := by rw [heq]
      _ = (p'.num * q.den) * p.den := by rw [Nat.mul_right_comm]
      _ ≤ (q.num * p'.den) * p.den := Nat.mul_le_mul_right p.den hle
      _ = q.num * p.den * p'.den := by rw [Nat.mul_right_comm]
  exact Nat.le_of_mul_le_mul_right h1 p'.pos

theorem ProbQ.add_eq_congr {a a' b b' : ProbQ} (ha : ProbQ.eq a a') (hb : ProbQ.eq b b') :
    ProbQ.eq (ProbQ.add a b) (ProbQ.add a' b') := by
  unfold ProbQ.eq at ha hb ⊢; unfold ProbQ.add
  have h1 : (a.num * b.den) * (a'.den * b'.den) = (a'.num * b'.den) * (a.den * b.den) := by
    calc a.num * b.den * (a'.den * b'.den)
        = (a.num * a'.den) * (b.den * b'.den) := by rw [Nat.mul_mul_mul_comm]
      _ = (a'.num * a.den) * (b.den * b'.den) := by rw [ha]
      _ = (a'.num * b'.den) * (a.den * b.den) := by rw [Nat.mul_comm b.den b'.den, Nat.mul_mul_mul_comm]
  have h2 : (b.num * a.den) * (a'.den * b'.den) = (b'.num * a'.den) * (a.den * b.den) := by
    calc b.num * a.den * (a'.den * b'.den)
        = (b.num * b'.den) * (a.den * a'.den) := by rw [Nat.mul_comm a'.den b'.den, Nat.mul_mul_mul_comm]
      _ = (b'.num * b.den) * (a.den * a'.den) := by rw [hb]
      _ = (b'.num * a'.den) * (a.den * b.den) := by rw [Nat.mul_comm a.den a'.den, Nat.mul_mul_mul_comm, Nat.mul_comm b.den a.den]
  rw [Nat.add_mul, Nat.add_mul, h1, h2]

theorem ProbQ.absDiff_eq_congr {a a' b b' : ProbQ} (ha : ProbQ.eq a a') (hb : ProbQ.eq b b') :
    ProbQ.eq (ProbQ.absDiff a b) (ProbQ.absDiff a' b') := by
  unfold ProbQ.eq at ha hb ⊢; unfold ProbQ.absDiff
  have h1 : (a.num * b.den) * (a'.den * b'.den) = (a'.num * b'.den) * (a.den * b.den) := by
    calc a.num * b.den * (a'.den * b'.den)
        = (a.num * a'.den) * (b.den * b'.den) := by rw [Nat.mul_mul_mul_comm]
      _ = (a'.num * a.den) * (b.den * b'.den) := by rw [ha]
      _ = (a'.num * b'.den) * (a.den * b.den) := by rw [Nat.mul_comm b.den b'.den, Nat.mul_mul_mul_comm]
  have h2 : (b.num * a.den) * (a'.den * b'.den) = (b'.num * a'.den) * (a.den * b.den) := by
    calc b.num * a.den * (a'.den * b'.den)
        = (b.num * b'.den) * (a.den * a'.den) := by rw [Nat.mul_comm a'.den b'.den, Nat.mul_mul_mul_comm]
      _ = (b'.num * b.den) * (a.den * a'.den) := by rw [hb]
      _ = (b'.num * a'.den) * (a.den * b.den) := by rw [Nat.mul_comm a.den a'.den, Nat.mul_mul_mul_comm, Nat.mul_comm b.den a.den]
  have hpos1 : 0 < a'.den * b'.den := Nat.mul_pos a'.pos b'.pos
  have hpos2 : 0 < a.den * b.den := Nat.mul_pos a.pos b.pos
  have hcmp : (a.num * b.den ≥ b.num * a.den) ↔ (a'.num * b'.den ≥ b'.num * a'.den) := by
    constructor <;> intro h
    · have : (a.num * b.den) * (a'.den * b'.den) ≥ (b.num * a.den) * (a'.den * b'.den) :=
        Nat.mul_le_mul_right _ h
      rw [h1, h2] at this; exact Nat.le_of_mul_le_mul_right this hpos2
    · have : (a'.num * b'.den) * (a.den * b.den) ≥ (b'.num * a'.den) * (a.den * b.den) :=
        Nat.mul_le_mul_right _ h
      rw [← h1, ← h2] at this; exact Nat.le_of_mul_le_mul_right this hpos1
  by_cases h : a.num * b.den ≥ b.num * a.den
  · have h' : a'.num * b'.den ≥ b'.num * a'.den := hcmp.mp h
    simp only [h, h', ↓reduceIte]
    rw [Nat.sub_mul, Nat.sub_mul, h1, h2]
  · have h' : ¬(a'.num * b'.den ≥ b'.num * a'.den) := fun hc => h (hcmp.mpr hc)
    simp only [h, h', ↓reduceIte]
    rw [Nat.sub_mul, Nat.sub_mul, h1, h2]

theorem ProbQ.le_of_eq_right {p q q' : ProbQ} (heq : ProbQ.eq q q') (hle : ProbQ.le p q) :
    ProbQ.le p q' := by
  unfold ProbQ.eq at heq; unfold ProbQ.le at hle ⊢
  have h1 : p.num * q'.den * q.den ≤ q'.num * p.den * q.den := by
    calc p.num * q'.den * q.den = (p.num * q.den) * q'.den := by rw [Nat.mul_right_comm]
      _ ≤ (q.num * p.den) * q'.den := Nat.mul_le_mul_right q'.den hle
      _ = (q.num * q'.den) * p.den := by rw [Nat.mul_right_comm]
      _ = (q'.num * q.den) * p.den := by rw [heq]
      _ = q'.num * p.den * q.den := by rw [Nat.mul_right_comm]
  exact Nat.le_of_mul_le_mul_right h1 q.pos

theorem ProbQ.add_same_den {a b D : Nat} (hD : 0 < D) :
    ProbQ.eq (ProbQ.add ⟨a, D, hD⟩ ⟨b, D, hD⟩) ⟨a + b, D, hD⟩ := by
  unfold ProbQ.eq ProbQ.add
  simp only [← Nat.add_mul, Nat.mul_assoc]

theorem ProbQ.absDiff_same_den {a b D : Nat} (hD : 0 < D) :
    ProbQ.eq (ProbQ.absDiff ⟨a, D, hD⟩ ⟨b, D, hD⟩)
             ⟨if a ≥ b then a - b else b - a, D, hD⟩ := by
  unfold ProbQ.eq ProbQ.absDiff
  by_cases h : a ≥ b
  · have h' : a * D ≥ b * D := Nat.mul_le_mul_right D h
    simp only [h, h', ↓reduceIte]
    rw [← Nat.sub_mul, Nat.mul_assoc]
  · have h' : ¬(a * D ≥ b * D) := fun hc => h (Nat.le_of_mul_le_mul_right hc hD)
    simp only [h, h', ↓reduceIte]
    rw [← Nat.sub_mul, Nat.mul_assoc]

/-! =========================================================================
    PART II (`M26`–`M27`): Product-distribution event marginals &
    Distributional Game-Hop Equivalence for All 9 Reductions
    ========================================================================= -/

/-- The 10 independent finite coin distributions defining the `SLINCS-128` multi-user experiment. -/
structure MuCoinDists (U : Nat) (N Seed Msg Opt Rand : Type) where
  dSkSeed  : FinDist (Fin U → Seed)
  dP       : FinDist (Fin U → Seed)
  dSkPrf   : FinDist (Fin U → Seed)
  dForsSk  : FinDist (Fin U → Nat → Fin 16 → Nat → N)
  dWotsSk  : FinDist (WotsCoinGrid U N)
  dZ1      : FinDist (WotsCoinGrid U N)
  dZ2      : FinDist (WotsCoinGrid U N)
  dZ3      : FinDist (WotsCoinGrid U N)
  dOpt     : FinDist (Nat → Opt)
  dRandRF  : FinDist (Fin U → Opt → Msg → Rand)
  posSkSeed : 0 < totalW dSkSeed
  posP      : 0 < totalW dP
  posSkPrf  : 0 < totalW dSkPrf
  posForsSk : 0 < totalW dForsSk
  posWotsSk : 0 < totalW dWotsSk
  posZ1     : 0 < totalW dZ1
  posZ2     : 0 < totalW dZ2
  posZ3     : 0 < totalW dZ3
  posOpt    : 0 < totalW dOpt
  posRandRF : 0 < totalW dRandRF

/-- Helper: marginalizing out an unused variable inside a `dBind` whose continuation has constant weight. -/
theorem probEq_dBind_drop {α β : Type} (d1 : FinDist α) (d2 : FinDist β) (P : β → Prop) :
    ProbEq (dBind d1 (fun _ => d2)) P d2 P :=
  dist_bind_unused d1 d2 P

/-- Clean positivity-free version of dropping an unused first factor in `dProd`. -/
theorem probEq_prod_drop_fst {α β : Type} (d1 : FinDist α) (d2 : FinDist β)
    (P : α → β → Prop) (Q : β → Prop) (h : ∀ a b, P a b ↔ Q b) :
    ProbEq (dProd d1 d2) (fun p => P p.1 p.2) d2 Q := by
  unfold ProbEq
  rw [mass_congr (dProd d1 d2) _ (fun p => Q p.2) (fun p => h p.1 p.2)]
  exact probEq_prod_snd d1 d2 Q

theorem probEq_prod_drop_snd {α β : Type} (d1 : FinDist α) (d2 : FinDist β)
    (P : α → β → Prop) (Q : α → Prop) (h : ∀ a b, P a b ↔ Q a) :
    ProbEq (dProd d1 d2) (fun p => P p.1 p.2) d1 Q := by
  unfold ProbEq
  rw [mass_congr (dProd d1 d2) _ (fun p => Q p.1) (fun p => h p.1 p.2)]
  exact probEq_prod_fst d1 d2 Q

/-- Clean helper: lifting `ProbEq` across an outer independent `dProd` on the left (`dA × dB` vs `dA × dC`). -/
theorem probEq_prod_congr_right {α β γ : Type} (dA : FinDist α) (dB : FinDist β) (dC : FinDist γ)
    (P1 : α → β → Prop) (P2 : α → γ → Prop)
    (heq : ∀ a, ProbEq dB (P1 a) dC (P2 a)) :
    ProbEq (dProd dA dB) (fun p => P1 p.1 p.2) (dProd dA dC) (fun p => P2 p.1 p.2) := by
  unfold dProd
  exact probEq_bind_congr_const dA (fun a => dMap dB (fun b => (a, b))) (fun a => dMap dC (fun c => (a, c)))
    (totalW dB) (totalW dC) (fun p => P1 p.1 p.2) (fun p => P2 p.1 p.2)
    (fun _ => totalW_map dB _) (fun _ => totalW_map dC _)
    (fun a => by
      unfold ProbEq at heq ⊢
      rw [mass_map, mass_map, totalW_map, totalW_map]
      exact heq a)

/-- Clean helper: lifting `ProbEq` across an outer independent `dProd` on the right (`dB × dA` vs `dC × dA`). -/
theorem probEq_prod_congr_left {α β γ : Type} (dB : FinDist β) (dC : FinDist γ) (dA : FinDist α)
    (P1 : β → α → Prop) (P2 : γ → α → Prop)
    (heq : ∀ a, ProbEq dB (fun b => P1 b a) dC (fun c => P2 c a)) :
    ProbEq (dProd dB dA) (fun p => P1 p.1 p.2) (dProd dC dA) (fun p => P2 p.1 p.2) := by
  have h1 := probEq_prod_swap dB dA P1
  have h2 := probEq_prod_congr_right dA dB dC (fun a b => P1 b a) (fun a c => P2 c a) heq
  have h3 := probEq_prod_swap dA dC (fun a c => P2 c a)
  unfold ProbEq at h1 h2 h3 ⊢
  rw [totalW_prod dB dA] at h1 ⊢
  rw [totalW_prod dC dA] at h3 ⊢
  rw [totalW_prod dA dB] at h1 h2
  rw [totalW_prod dA dC] at h2 h3
  have hm1 : mass (dProd dB dA) (fun p => P1 p.1 p.2) = mass (dProd dA dB) (fun p => P1 p.2 p.1) := by
    by_cases h0 : totalW dB * totalW dA = 0
    · have ha : totalW dB = 0 ∨ totalW dA = 0 := Nat.mul_eq_zero.mp h0
      have m1 : mass (dProd dB dA) (fun p => P1 p.1 p.2) = 0 := by
        have := mass_le_totalW (dProd dB dA) (fun p => P1 p.1 p.2); rw [totalW_prod] at this; omega
      have m2 : mass (dProd dA dB) (fun p => P1 p.2 p.1) = 0 := by
        have := mass_le_totalW (dProd dA dB) (fun p => P1 p.2 p.1); rw [totalW_prod, Nat.mul_comm] at this; omega
      omega
    · have hpos : 0 < totalW dA * totalW dB := by rw [Nat.mul_comm]; omega
      rw [Nat.mul_comm (totalW dB) (totalW dA)] at h1
      exact Nat.eq_of_mul_eq_mul_right hpos h1
  have hm3 : mass (dProd dA dC) (fun p => P2 p.2 p.1) = mass (dProd dC dA) (fun p => P2 p.1 p.2) := by
    by_cases h0 : totalW dC * totalW dA = 0
    · have m1 : mass (dProd dA dC) (fun p => P2 p.2 p.1) = 0 := by
        have := mass_le_totalW (dProd dA dC) (fun p => P2 p.2 p.1); rw [totalW_prod, Nat.mul_comm] at this; omega
      have m2 : mass (dProd dC dA) (fun p => P2 p.1 p.2) = 0 := by
        have := mass_le_totalW (dProd dC dA) (fun p => P2 p.1 p.2); rw [totalW_prod] at this; omega
      omega
    · have hpos : 0 < totalW dC * totalW dA := by omega
      rw [Nat.mul_comm (totalW dA) (totalW dC)] at h3
      exact Nat.eq_of_mul_eq_mul_right hpos h3
  rw [hm1, ← hm3, Nat.mul_comm (totalW dC) (totalW dA), Nat.mul_comm (totalW dB) (totalW dA)]
  exact h2

/-- Assemble a `MuTape` from its 10 independent coin draws. -/
def mkMuTape {U : Nat} {N Seed Msg Opt Rand : Type}
    (skSeed P skPrfU : Fin U → Seed)
    (forsSk : Fin U → Nat → Fin 16 → Nat → N)
    (wotsSk z1 z2 z3 : WotsCoinGrid U N)
    (opt : Nat → Opt) (randRF : Fin U → Opt → Msg → Rand) : MuTape U N Seed Msg Opt Rand :=
  { skSeed := skSeed, P := P, skPrfU := skPrfU
    uc     := fun u => { forsSk := forsSk u, wotsSk := wotsSk u, z1 := z1 u, z2 := z2 u, z3 := z3 u }
    opt    := opt, randRF := randRF }

/-- **True 10-Factor Independent Product Distribution (`prodTapeDist`):**
Every random component `(skSeed, P, skPrfU, forsSk, wotsSk, z1, z2, z3, opt, randRF)` is sampled
independently from `D`. -/
def prodTapeRaw {U : Nat} {N Seed Msg Opt Rand : Type} (D : MuCoinDists U N Seed Msg Opt Rand) :=
  dProd D.dSkSeed
    (dProd D.dP
      (dProd D.dSkPrf
        (dProd D.dForsSk
          (dProd D.dWotsSk
            (dProd D.dZ1
              (dProd D.dZ2
                (dProd D.dZ3
                  (dProd D.dOpt D.dRandRF))))))))

def unpackRaw {U : Nat} {N Seed Msg Opt Rand : Type}
    (r : (Fin U → Seed) × (Fin U → Seed) × (Fin U → Seed) ×
         (Fin U → Nat → Fin 16 → Nat → N) × WotsCoinGrid U N ×
         WotsCoinGrid U N × WotsCoinGrid U N × WotsCoinGrid U N ×
         (Nat → Opt) × (Fin U → Opt → Msg → Rand)) : MuTape U N Seed Msg Opt Rand :=
  mkMuTape r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2.1 r.2.2.2.2.2.2.1
    r.2.2.2.2.2.2.2.1 r.2.2.2.2.2.2.2.2.1 r.2.2.2.2.2.2.2.2.2

def prodTapeDist {U : Nat} {N Seed Msg Opt Rand : Type} (D : MuCoinDists U N Seed Msg Opt Rand) :
    FinDist (MuTape U N Seed Msg Opt Rand) :=
  dMap (prodTapeRaw D) unpackRaw

theorem totalW_prodTapeDist_pos {U : Nat} {N Seed Msg Opt Rand : Type}
    (D : MuCoinDists U N Seed Msg Opt Rand) : 0 < totalW (prodTapeDist D) := by
  unfold prodTapeDist prodTapeRaw
  rw [totalW_map]
  exact totalW_prod_pos D.posSkSeed (totalW_prod_pos D.posP (totalW_prod_pos D.posSkPrf
    (totalW_prod_pos D.posForsSk (totalW_prod_pos D.posWotsSk (totalW_prod_pos D.posZ1
      (totalW_prod_pos D.posZ2 (totalW_prod_pos D.posZ3 (totalW_prod_pos D.posOpt D.posRandRF))))))))

/-! ### Exact Unused-Coin Non-Interference Lemmas for `G_0`, `G_1`, `G_{2.0}`, `G_{2.1}`, `G_{2.2}` -/

theorem hybridChainVal_t0_eq {N : Type} (step : Nat → N → N) (dc s : Nat) (x0 z1 z2 z3 z1' z2' z3' : N) :
    hybridChainVal step 0 dc s x0 z1 z2 z3 = hybridChainVal step 0 dc s x0 z1' z2' z3' := by
  unfold hybridChainVal; simp

theorem hybridChainVal_t1_eq {N : Type} (step : Nat → N → N) (dc s : Nat) (x0 z1 z2 z3 z2' z3' : N) :
    hybridChainVal step 1 dc s x0 z1 z2 z3 = hybridChainVal step 1 dc s x0 z1 z2' z3' := by
  unfold hybridChainVal; simp

theorem hybridChainVal_t2_eq {N : Type} (step : Nat → N → N) (dc s : Nat) (x0 z1 z2 z3 z3' : N) :
    hybridChainVal step 2 dc s x0 z1 z2 z3 = hybridChainVal step 2 dc s x0 z1 z2 z3' := by
  unfold hybridChainVal; simp

/-- Generic congruence for `buildHtRoot2`, `signHybrid`, `vkHybrid`, `execG2t`, and `BadColForUser`
whenever two `UserCoins` agree on `forsSk` and on `hybridChainVal` at cut `t`. -/
theorem hybrid_exec_congr {U : Nat} {N Seed Msg Opt Rand : Type} [DecidableEq N]
    (Pi : SlincsPrim N Seed Msg Opt Rand) (P : Fin U → Seed)
    (uc1 uc2 : Fin U → UserCoins N) (randR : Nat → Fin U × Msg → Rand) (t : Nat)
    (A : MuAdv U N Seed Msg Rand)
    (hfors : ∀ u, (uc1 u).forsSk = (uc2 u).forsSk)
    (hch : ∀ u l tr lf c dc s,
      hybridChainVal (Pi.wotsStep (P u) l.val tr lf c.val) t dc s
        ((uc1 u).wotsSk l tr lf c) ((uc1 u).z1 l tr lf c) ((uc1 u).z2 l tr lf c) ((uc1 u).z3 l tr lf c) =
      hybridChainVal (Pi.wotsStep (P u) l.val tr lf c.val) t dc s
        ((uc2 u).wotsSk l tr lf c) ((uc2 u).z1 l tr lf c) ((uc2 u).z2 l tr lf c) ((uc2 u).z3 l tr lf c)) :
    vkHybrid Pi P uc1 t = vkHybrid Pi P uc2 t ∧
    execG2t Pi P uc1 randR t A = execG2t Pi P uc2 randR t A ∧
    (∀ u Q m sig, BadColForUser Pi (P u) (uc1 u) t Q m sig ↔ BadColForUser Pi (P u) (uc2 u) t Q m sig) := by
  have hwend : ∀ u l tr lf mHon c,
      hybridWotsEnd Pi (P u) (uc1 u) t l tr lf mHon c =
      hybridWotsEnd Pi (P u) (uc2 u) t l tr lf mHon c :=
    fun u l tr lf mHon c => hch u l tr lf c (cutPointOf Pi mHon c) 4
  have hwcut : ∀ u l tr lf mHon c,
      hybridWotsCut Pi (P u) (uc1 u) t l tr lf mHon c =
      hybridWotsCut Pi (P u) (uc2 u) t l tr lf mHon c :=
    fun u l tr lf mHon c => hch u l tr lf c (cutPointOf Pi mHon c) (cutPointOf Pi mHon c)
  have hwpk : ∀ u l tr lf mHon,
      hybridWotsPk Pi (P u) (uc1 u) t l tr lf mHon =
      hybridWotsPk Pi (P u) (uc2 u) t l tr lf mHon := by
    intro u l tr lf mHon; unfold hybridWotsPk
    congr 1; apply congrArg List.ofFn; funext c; exact hwend u l tr lf mHon c
  have hflv : ∀ u, forsLeafHashesOf Pi (P u) (uc1 u).forsSk = forsLeafHashesOf Pi (P u) (uc2 u).forsSk :=
    fun u => by rw [hfors u]
  have hr0 : ∀ u tr,
      buildHtRoot0 Pi (P u) (forsLeafHashesOf Pi (P u) (uc1 u).forsSk) (uc1 u) t tr =
      buildHtRoot0 Pi (P u) (forsLeafHashesOf Pi (P u) (uc2 u).forsSk) (uc2 u) t tr := by
    intro u tr; unfold buildHtRoot0; rw [hflv u]
    apply congrFun (congrFun (congrArg (merkleBuild (Pi.htNode (P u) 0 tr)) _) 8) 0
    funext lf; exact hwpk u ⟨0, by decide⟩ tr lf _
  have hr1 : ∀ u tr,
      buildHtRoot1 Pi (P u) (forsLeafHashesOf Pi (P u) (uc1 u).forsSk) (uc1 u) t tr =
      buildHtRoot1 Pi (P u) (forsLeafHashesOf Pi (P u) (uc2 u).forsSk) (uc2 u) t tr := by
    intro u tr; unfold buildHtRoot1
    apply congrFun (congrFun (congrArg (merkleBuild (Pi.htNode (P u) 1 tr)) _) 8) 0
    funext lf; dsimp only; rw [hr0 u]; exact hwpk u ⟨1, by decide⟩ tr lf _
  have hr2 : ∀ u,
      buildHtRoot2 Pi (P u) (forsLeafHashesOf Pi (P u) (uc1 u).forsSk) (uc1 u) t =
      buildHtRoot2 Pi (P u) (forsLeafHashesOf Pi (P u) (uc2 u).forsSk) (uc2 u) t := by
    intro u; unfold buildHtRoot2
    apply congrFun (congrFun (congrArg (merkleBuild (Pi.htNode (P u) 2 0)) _) 14) 0
    funext lf; rw [hr1 u]; exact hwpk u ⟨2, by decide⟩ 0 lf _
  have hvk : vkHybrid Pi P uc1 t = vkHybrid Pi P uc2 t := by
    funext u; unfold vkHybrid; exact Prod.ext rfl (hr2 u)
  have hmsg : ∀ u J l,
      honestTargetMsg Pi (P u) (forsLeafHashesOf Pi (P u) (uc1 u).forsSk) (uc1 u) t J l =
      honestTargetMsg Pi (P u) (forsLeafHashesOf Pi (P u) (uc2 u).forsSk) (uc2 u) t J l := by
    intro u J l; unfold honestTargetMsg
    cases l with | mk lv hlv =>
      match lv with
      | 0 => rw [hflv u]
      | 1 => exact hr0 u _
      | 2 => exact hr1 u _
  have hauth : ∀ u J l,
      buildHtAuth Pi (P u) (forsLeafHashesOf Pi (P u) (uc1 u).forsSk) (uc1 u) t J l =
      buildHtAuth Pi (P u) (forsLeafHashesOf Pi (P u) (uc2 u).forsSk) (uc2 u) t J l := by
    intro u J l; unfold buildHtAuth
    cases l with | mk lv hlv =>
      match lv with
      | 0 =>
          rw [hflv u]; apply congrFun (congrFun (congrArg (merkleAuth _) _) 8) _
          funext lf; exact hwpk u ⟨0, by decide⟩ _ lf _
      | 1 =>
          apply congrFun (congrFun (congrArg (merkleAuth _) _) 8) _
          funext lf; rw [hr0 u]; exact hwpk u ⟨1, by decide⟩ _ lf _
      | 2 =>
          apply congrFun (congrFun (congrArg (merkleAuth _) _) 14) _
          funext lf; rw [hr1 u]; exact hwpk u ⟨2, by decide⟩ 0 lf _
  have hsig : ∀ u r m, signHybrid Pi (P u) (uc1 u) t r m = signHybrid Pi (P u) (uc2 u) t r m := by
    intro u r m; unfold signHybrid
    cases Pi.hMsg (P u) r m with | mk J fidx =>
      dsimp only; congr 1
      · funext i; rw [hfors u]
      · funext i; rw [hflv u]
      · funext l c
        rw [hmsg u J l]
        exact hwcut u l (htTree J l) (htLeaf J l) _ c
      · funext l; exact hauth u J l
  have hex : execG2t Pi P uc1 randR t A = execG2t Pi P uc2 randR t A := by
    unfold execG2t; rw [hvk]
    apply runOracle_congr; intro ⟨s, tr⟩ ⟨u, m⟩
    dsimp only [logOracle]; rw [hsig u (randR s (u, m)) m]
  have hbc : ∀ u Q m sig, BadColForUser Pi (P u) (uc1 u) t Q m sig ↔ BadColForUser Pi (P u) (uc2 u) t Q m sig := by
    intro u Q m sig; unfold BadColForUser
    cases Pi.hMsg (P u) sig.rand m with | mk J fidx =>
      dsimp only
      have hmsg' : ∀ l, honestTargetMsg Pi (P u) (forsLeafHashesOf Pi (P u) (uc1 u).forsSk) (uc1 u) t J l =
          honestTargetMsg Pi (P u) (forsLeafHashesOf Pi (P u) (uc2 u).forsSk) (uc2 u) t J l :=
        fun l => hmsg u J l
      have hauth' : ∀ l, buildHtAuth Pi (P u) (forsLeafHashesOf Pi (P u) (uc1 u).forsSk) (uc1 u) t J l =
          buildHtAuth Pi (P u) (forsLeafHashesOf Pi (P u) (uc2 u).forsSk) (uc2 u) t J l :=
        fun l => hauth u J l
      simp only [hmsg', hauth', hwpk, hwend, hwcut]
      rw [hfors u]
  exact ⟨hvk, hex, hbc⟩

/-! ### Experiments on the required factors of the product -/

/-- Pick one canonical witness from any positive-weight `FinDist` (used solely inside proofs to
instantiate unused dummy fields that never affect the standalone game's execution). -/
noncomputable def witnessOf {α : Type} (d : FinDist α) (h : 0 < totalW d) : α :=
  match d with
  | [] => False.elim (Nat.lt_irrefl 0 h)
  | (_, a) :: _ => a

/-- Standalone `G_0` lazy experiment: samples ONLY `(skSeed, P, opt)`. -/
def distExpG0 {U : Nat} {N Seed Msg Opt Rand : Type} (D : MuCoinDists U N Seed Msg Opt Rand) :=
  dProd D.dSkSeed (dProd D.dP D.dOpt)

def winExpG0 {U : Nat} {N Seed Msg Opt Rand : Type} [DecidableEq N]
    (Pi : SlincsPrim N Seed Msg Opt Rand) (A : MuAdv U N Seed Msg Rand)
    (x : (Fin U → Seed) × (Fin U → Seed) × (Nat → Opt)) : Prop :=
  let skSeed := x.1; let P := x.2.1; let opt := x.2.2
  let vk : Fin U → Seed × N := fun u => (P u, keyGenTopG0 Pi (P u) (Pi.prfWots (skSeed u)))
  let resp : Nat → Fin U × Msg → Sig128 N Rand := fun s qm =>
    signLazyG0 Pi (P qm.1) (Pi.prfFors (skSeed qm.1)) (Pi.prfWots (skSeed qm.1))
      (Pi.prfMsg (Pi.prfSkPrf (skSeed qm.1) (P qm.1)) (opt s) qm.2) qm.2
  MuSufWin Pi vk (runOracle (logOracle resp) (0, []) (A vk))

/-- Standalone `PRF_S` Real experiment: samples ONLY `(skSeed, P, opt)`. -/
def distExpPrfSReal {U : Nat} {N Seed Msg Opt Rand : Type} (D : MuCoinDists U N Seed Msg Opt Rand) :=
  dProd D.dSkSeed (dProd D.dP D.dOpt)

/-- Standalone `PRF_S` Ideal / `PRF_msg` Real experiment: samples ONLY `(P, skPrfU, forsSk, wotsSk, opt)`. -/
def distExpG1 {U : Nat} {N Seed Msg Opt Rand : Type} (D : MuCoinDists U N Seed Msg Opt Rand) :=
  dProd D.dP (dProd D.dSkPrf (dProd D.dForsSk (dProd D.dWotsSk D.dOpt)))

def winExpG1 {U : Nat} {N Seed Msg Opt Rand : Type} [DecidableEq N]
    (Pi : SlincsPrim N Seed Msg Opt Rand) (A : MuAdv U N Seed Msg Rand)
    (x : (Fin U → Seed) × (Fin U → Seed) × (Fin U → Nat → Fin 16 → Nat → N) × WotsCoinGrid U N × (Nat → Opt)) : Prop :=
  let P := x.1; let skPrfU := x.2.1; let forsSk := x.2.2.1; let wotsSk := x.2.2.2.1; let opt := x.2.2.2.2
  let uc : Fin U → UserCoins N := fun u =>
    { forsSk := forsSk u, wotsSk := wotsSk u, z1 := wotsSk u, z2 := wotsSk u, z3 := wotsSk u }
  let vk := vkHybrid Pi P uc 0
  let resp : Nat → Fin U × Msg → Sig128 N Rand := fun s qm =>
    signHybrid Pi (P qm.1) (uc qm.1) 0 (Pi.prfMsg (skPrfU qm.1) (opt s) qm.2) qm.2
  MuSufWin Pi vk (runOracle (logOracle resp) (0, []) (A vk))

/-- Standalone `PRF_msg` Ideal experiment: samples ONLY `(P, forsSk, wotsSk, opt, randRF)`. -/
def distExpPrfMsgIdeal {U : Nat} {N Seed Msg Opt Rand : Type} (D : MuCoinDists U N Seed Msg Opt Rand) :=
  dProd D.dP (dProd D.dForsSk (dProd D.dWotsSk (dProd D.dOpt D.dRandRF)))

def winExpPrfMsgIdeal {U : Nat} {N Seed Msg Opt Rand : Type} [DecidableEq N]
    (Pi : SlincsPrim N Seed Msg Opt Rand) (A : MuAdv U N Seed Msg Rand)
    (x : (Fin U → Seed) × (Fin U → Nat → Fin 16 → Nat → N) × WotsCoinGrid U N × (Nat → Opt) × (Fin U → Opt → Msg → Rand)) : Prop :=
  let P := x.1; let forsSk := x.2.1; let wotsSk := x.2.2.1; let opt := x.2.2.2.1; let randRF := x.2.2.2.2
  let uc : Fin U → UserCoins N := fun u =>
    { forsSk := forsSk u, wotsSk := wotsSk u, z1 := wotsSk u, z2 := wotsSk u, z3 := wotsSk u }
  let randR : Nat → Fin U × Msg → Rand := fun s qm => randRF qm.1 (opt s) qm.2
  MuSufWin Pi (vkHybrid Pi P uc 0) (execG2t Pi P uc randR 0 A)

/-- **Standalone Two-Phase `SM-TCR` Experiment (`distExpSmTcr`):**
List the independent draws in the order `(forsSk, wotsSk, opt, randRF), P`.
The challenger has P before Phase 1; it withholds P until Phase 2. -/
def distExpSmTcr {U : Nat} {N Seed Msg Opt Rand : Type} (D : MuCoinDists U N Seed Msg Opt Rand) :=
  dProd (dProd D.dForsSk (dProd D.dWotsSk (dProd D.dOpt D.dRandRF))) D.dP

def winExpSmTcr {U : Nat} {N Seed Msg Opt Rand : Type} [DecidableEq N]
    (Pi : SlincsPrim N Seed Msg Opt Rand) (A : MuAdv U N Seed Msg Rand)
    (BadSeed : (Fin U → Seed) → Prop)
    (x : ((Fin U → Nat → Fin 16 → Nat → N) × WotsCoinGrid U N × (Nat → Opt) × (Fin U → Opt → Msg → Rand)) × (Fin U → Seed)) : Prop :=
  let forsSk := x.1.1; let wotsSk := x.1.2.1; let opt := x.1.2.2.1; let randRF := x.1.2.2.2; let P := x.2
  let uc : Fin U → UserCoins N := fun u =>
    { forsSk := forsSk u, wotsSk := wotsSk u, z1 := wotsSk u, z2 := wotsSk u, z3 := wotsSk u }
  let p1 := B_tcr_phase1 Pi.defNode (cutPointOf Pi) (realSmTcrOracle Pi P) uc
  let randR : Nat → Fin U × Msg → Rand := fun s qm => randRF qm.1 (opt s) qm.2
  let res := B_tcr_phase2_exec Pi.hMsg A P p1 uc randR
  ¬ BadSeed P ∧ MuBadColAt Pi P uc 0 res

/-- Standalone `SM-UD` Hop 1 (Real vs Ideal), Hop 2 (Real vs Ideal), Hop 3 (Real vs Ideal):
each marginal omits later replacement grids. See SlincsV2Views for resampling. -/
def distExpUd1Real {U : Nat} {N Seed Msg Opt Rand : Type} (D : MuCoinDists U N Seed Msg Opt Rand) :=
  dProd D.dP (dProd D.dForsSk (dProd D.dWotsSk (dProd D.dOpt D.dRandRF)))

def distExpUd1Ideal {U : Nat} {N Seed Msg Opt Rand : Type} (D : MuCoinDists U N Seed Msg Opt Rand) :=
  dProd D.dP (dProd D.dForsSk (dProd D.dWotsSk (dProd D.dZ1 (dProd D.dOpt D.dRandRF))))

def winExpUd1 {U : Nat} {N Seed Msg Opt Rand : Type} [DecidableEq N]
    (Pi : SlincsPrim N Seed Msg Opt Rand) (A : MuAdv U N Seed Msg Rand) (BadSeed : (Fin U → Seed) → Prop)
    (P : Fin U → Seed) (forsSk : Fin U → Nat → Fin 16 → Nat → N) (wotsSk y1 : WotsCoinGrid U N)
    (opt : Nat → Opt) (randRF : Fin U → Opt → Msg → Rand) : Prop :=
  let uc : Fin U → UserCoins N := fun u =>
    { forsSk := forsSk u, wotsSk := wotsSk u, z1 := y1 u, z2 := y1 u, z3 := y1 u }
  let randR : Nat → Fin U × Msg → Rand := fun s qm => randRF qm.1 (opt s) qm.2
  let ex := execG2t Pi P uc randR 1 A
  ¬ BadSeed P ∧ MuSufWin Pi (vkHybrid Pi P uc 1) ex ∧ ¬ MuBadColAt Pi P uc 1 ex

def distExpUd2Real {U : Nat} {N Seed Msg Opt Rand : Type} (D : MuCoinDists U N Seed Msg Opt Rand) :=
  dProd D.dP (dProd D.dForsSk (dProd D.dWotsSk (dProd D.dZ1 (dProd D.dOpt D.dRandRF))))

def distExpUd2Ideal {U : Nat} {N Seed Msg Opt Rand : Type} (D : MuCoinDists U N Seed Msg Opt Rand) :=
  dProd D.dP (dProd D.dForsSk (dProd D.dWotsSk (dProd D.dZ1 (dProd D.dZ2 (dProd D.dOpt D.dRandRF)))))

def winExpUd2 {U : Nat} {N Seed Msg Opt Rand : Type} [DecidableEq N]
    (Pi : SlincsPrim N Seed Msg Opt Rand) (A : MuAdv U N Seed Msg Rand) (BadSeed : (Fin U → Seed) → Prop)
    (P : Fin U → Seed) (forsSk : Fin U → Nat → Fin 16 → Nat → N) (wotsSk z1 y2 : WotsCoinGrid U N)
    (opt : Nat → Opt) (randRF : Fin U → Opt → Msg → Rand) : Prop :=
  let uc : Fin U → UserCoins N := fun u =>
    { forsSk := forsSk u, wotsSk := wotsSk u, z1 := z1 u, z2 := y2 u, z3 := y2 u }
  let randR : Nat → Fin U × Msg → Rand := fun s qm => randRF qm.1 (opt s) qm.2
  let ex := execG2t Pi P uc randR 2 A
  ¬ BadSeed P ∧ MuSufWin Pi (vkHybrid Pi P uc 2) ex ∧ ¬ MuBadColAt Pi P uc 2 ex

def distExpUd3Real {U : Nat} {N Seed Msg Opt Rand : Type} (D : MuCoinDists U N Seed Msg Opt Rand) :=
  dProd D.dP (dProd D.dForsSk (dProd D.dWotsSk (dProd D.dZ1 (dProd D.dZ2 (dProd D.dOpt D.dRandRF)))))

def distExpG3 {U : Nat} {N Seed Msg Opt Rand : Type} (D : MuCoinDists U N Seed Msg Opt Rand) :=
  dProd D.dP (dProd D.dForsSk (dProd D.dWotsSk (dProd D.dZ1 (dProd D.dZ2 (dProd D.dZ3 (dProd D.dOpt D.dRandRF))))))

def winExpUd3 {U : Nat} {N Seed Msg Opt Rand : Type} [DecidableEq N]
    (Pi : SlincsPrim N Seed Msg Opt Rand) (A : MuAdv U N Seed Msg Rand) (BadSeed : (Fin U → Seed) → Prop)
    (P : Fin U → Seed) (forsSk : Fin U → Nat → Fin 16 → Nat → N) (wotsSk z1 z2 y3 : WotsCoinGrid U N)
    (opt : Nat → Opt) (randRF : Fin U → Opt → Msg → Rand) : Prop :=
  let uc : Fin U → UserCoins N := fun u =>
    { forsSk := forsSk u, wotsSk := wotsSk u, z1 := z1 u, z2 := z2 u, z3 := y3 u }
  let randR : Nat → Fin U × Msg → Rand := fun s qm => randRF qm.1 (opt s) qm.2
  let ex := execG2t Pi P uc randR 3 A
  ¬ BadSeed P ∧ MuSufWin Pi (vkHybrid Pi P uc 3) ex ∧ ¬ MuBadColAt Pi P uc 3 ex

/-- Standalone `G_3` final-game predicates (`SM-PRE`, `SM-oPRE`, `1-stage ITSR`) on `distExpG3`
(sampling ONLY `(P, forsSk, wotsSk, z1, z2, z3, opt, randRF)`, NEVER sampling `skSeed` or `skPrfU`). -/
def g3Coins {U : Nat} {N : Type}
    (forsSk : Fin U → Nat → Fin 16 → Nat → N) (wotsSk z1 z2 z3 : WotsCoinGrid U N) : Fin U → UserCoins N :=
  fun u => { forsSk := forsSk u, wotsSk := wotsSk u, z1 := z1 u, z2 := z2 u, z3 := z3 u }

def winExpSmPre {U : Nat} {N Seed Msg Opt Rand : Type}
    (Pi : SlincsPrim N Seed Msg Opt Rand) (A : MuAdv U N Seed Msg Rand) (BadSeed : (Fin U → Seed) → Prop)
    (x : (Fin U → Seed) × (Fin U → Nat → Fin 16 → Nat → N) × WotsCoinGrid U N × WotsCoinGrid U N ×
         WotsCoinGrid U N × WotsCoinGrid U N × (Nat → Opt) × (Fin U → Opt → Msg → Rand)) : Prop :=
  let P := x.1; let uc := g3Coins x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1
  let randR : Nat → Fin U × Msg → Rand := fun s qm => x.2.2.2.2.2.2.2 qm.1 (x.2.2.2.2.2.2.1 s) qm.2
  let res := B_pre_exec Pi P (fun u => (uc u).forsSk) (realSmPreChal Pi P uc) (realSmPreW0Zero Pi P uc) randR A
  GameSmPreWin Pi P uc BadSeed res.2.1 res.2.2.1 res.2.2.2

def winExpSmOpre {U : Nat} {N Seed Msg Opt Rand : Type}
    (Pi : SlincsPrim N Seed Msg Opt Rand) (A : MuAdv U N Seed Msg Rand) (BadSeed : (Fin U → Seed) → Prop)
    (x : (Fin U → Seed) × (Fin U → Nat → Fin 16 → Nat → N) × WotsCoinGrid U N × WotsCoinGrid U N ×
         WotsCoinGrid U N × WotsCoinGrid U N × (Nat → Opt) × (Fin U → Opt → Msg → Rand)) : Prop :=
  let P := x.1; let uc := g3Coins x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1
  let yF := fun u => forsLeafHashesOf Pi (P u) (uc u).forsSk
  let randR : Nat → Fin U × Msg → Rand := fun s qm => x.2.2.2.2.2.2.2 qm.1 (x.2.2.2.2.2.2.1 s) qm.2
  let res := B_opre_run Pi P yF uc (fun u => (uc u).forsSk) randR A
  GameSmOpreWin Pi P yF BadSeed res.1.2 res.2.1 res.2.2.1 res.2.2.2

def winExpItsr {U : Nat} {N Seed Msg Opt Rand : Type}
    (Pi : SlincsPrim N Seed Msg Opt Rand) (A : MuAdv U N Seed Msg Rand)
    (x : (Fin U → Seed) × (Fin U → Nat → Fin 16 → Nat → N) × WotsCoinGrid U N × WotsCoinGrid U N ×
         WotsCoinGrid U N × WotsCoinGrid U N × (Nat → Opt) × (Fin U → Opt → Msg → Rand)) : Prop :=
  let P := x.1; let uc := g3Coins x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1
  let randR : Nat → Fin U × Msg → Rand := fun s qm => x.2.2.2.2.2.2.2 qm.1 (x.2.2.2.2.2.2.1 s) qm.2
  let res := B_itsr_run Pi P uc randR A
  GameItsr1StageWin Pi P res.1.2 res.2.1 res.2.2.2.rand res.2.2.1

/-! ### Exact event probabilities (`M26`: 16 marginals of `prodTapeDist`) -/

/-- Convenience chaining helper for positive-weight `dProd` marginalization steps. -/
theorem probEq_drop_mid {α β γ : Type} (dA : FinDist α) (dB : FinDist β) (dC : FinDist γ)
    (P : α → β → γ → Prop) (Q : α → γ → Prop) (h : ∀ a b c, P a b c ↔ Q a c) :
    ProbEq (dProd dA (dProd dB dC)) (fun x => P x.1 x.2.1 x.2.2)
           (dProd dA dC) (fun x => Q x.1 x.2) :=
  probEq_prod_congr_right dA (dProd dB dC) dC (fun a bc => P a bc.1 bc.2) Q
    (fun a => probEq_prod_drop_fst dB dC (P a) (Q a) (h a))

theorem probEq_drop_last {α β : Type} (dA : FinDist α) (dB : FinDist β)
    (P : α → β → Prop) (Q : α → Prop) (h : ∀ a b, P a b ↔ Q a) :
    ProbEq (dProd dA dB) (fun x => P x.1 x.2) dA Q :=
  probEq_prod_drop_snd dA dB P Q h

/-- Tail products of `prodTapeRaw`. -/
def tail9 {U : Nat} {N Seed Msg Opt Rand : Type} (D : MuCoinDists U N Seed Msg Opt Rand) :=
  dProd D.dP (dProd D.dSkPrf (dProd D.dForsSk (dProd D.dWotsSk
    (dProd D.dZ1 (dProd D.dZ2 (dProd D.dZ3 (dProd D.dOpt D.dRandRF)))))))

def tail8 {U : Nat} {N Seed Msg Opt Rand : Type} (D : MuCoinDists U N Seed Msg Opt Rand) :=
  dProd D.dSkPrf (dProd D.dForsSk (dProd D.dWotsSk
    (dProd D.dZ1 (dProd D.dZ2 (dProd D.dZ3 (dProd D.dOpt D.dRandRF))))))

def tail7 {U : Nat} {N Seed Msg Opt Rand : Type} (D : MuCoinDists U N Seed Msg Opt Rand) :=
  dProd D.dForsSk (dProd D.dWotsSk (dProd D.dZ1 (dProd D.dZ2 (dProd D.dZ3 (dProd D.dOpt D.dRandRF)))))

def tail6 {U : Nat} {N Seed Msg Opt Rand : Type} (D : MuCoinDists U N Seed Msg Opt Rand) :=
  dProd D.dWotsSk (dProd D.dZ1 (dProd D.dZ2 (dProd D.dZ3 (dProd D.dOpt D.dRandRF))))

def tail5 {U : Nat} {N Seed Msg Opt Rand : Type} (D : MuCoinDists U N Seed Msg Opt Rand) :=
  dProd D.dZ1 (dProd D.dZ2 (dProd D.dZ3 (dProd D.dOpt D.dRandRF)))

def tail4 {U : Nat} {N Seed Msg Opt Rand : Type} (D : MuCoinDists U N Seed Msg Opt Rand) :=
  dProd D.dZ2 (dProd D.dZ3 (dProd D.dOpt D.dRandRF))

def tail3 {U : Nat} {N Seed Msg Opt Rand : Type} (D : MuCoinDists U N Seed Msg Opt Rand) :=
  dProd D.dZ3 (dProd D.dOpt D.dRandRF)

def tail2 {U : Nat} {N Seed Msg Opt Rand : Type} (D : MuCoinDists U N Seed Msg Opt Rand) :=
  dProd D.dOpt D.dRandRF

theorem pos_tail2 {U : Nat} {N Seed Msg Opt Rand : Type} (D : MuCoinDists U N Seed Msg Opt Rand) :
    0 < totalW (tail2 D) := totalW_prod_pos D.posOpt D.posRandRF
theorem pos_tail3 {U : Nat} {N Seed Msg Opt Rand : Type} (D : MuCoinDists U N Seed Msg Opt Rand) :
    0 < totalW (tail3 D) := totalW_prod_pos D.posZ3 (pos_tail2 D)
theorem pos_tail4 {U : Nat} {N Seed Msg Opt Rand : Type} (D : MuCoinDists U N Seed Msg Opt Rand) :
    0 < totalW (tail4 D) := totalW_prod_pos D.posZ2 (pos_tail3 D)
theorem pos_tail5 {U : Nat} {N Seed Msg Opt Rand : Type} (D : MuCoinDists U N Seed Msg Opt Rand) :
    0 < totalW (tail5 D) := totalW_prod_pos D.posZ1 (pos_tail4 D)
theorem pos_tail6 {U : Nat} {N Seed Msg Opt Rand : Type} (D : MuCoinDists U N Seed Msg Opt Rand) :
    0 < totalW (tail6 D) := totalW_prod_pos D.posWotsSk (pos_tail5 D)
theorem pos_tail7 {U : Nat} {N Seed Msg Opt Rand : Type} (D : MuCoinDists U N Seed Msg Opt Rand) :
    0 < totalW (tail7 D) := totalW_prod_pos D.posForsSk (pos_tail6 D)
theorem pos_tail8 {U : Nat} {N Seed Msg Opt Rand : Type} (D : MuCoinDists U N Seed Msg Opt Rand) :
    0 < totalW (tail8 D) := totalW_prod_pos D.posSkPrf (pos_tail7 D)
theorem pos_tail9 {U : Nat} {N Seed Msg Opt Rand : Type} (D : MuCoinDists U N Seed Msg Opt Rand) :
    0 < totalW (tail9 D) := totalW_prod_pos D.posP (pos_tail8 D)
theorem pos_prodTapeRaw {U : Nat} {N Seed Msg Opt Rand : Type} (D : MuCoinDists U N Seed Msg Opt Rand) :
    0 < totalW (prodTapeRaw D) := totalW_prod_pos D.posSkSeed (pos_tail9 D)

/-- **#1 (`BadSeed`):** Marginalizing 9 unused draws from `prodTapeDist` leaves `D.dP` alone. -/
theorem expBadSeed_probEq_prod {U : Nat} {N Seed Msg Opt Rand : Type}
    (D : MuCoinDists U N Seed Msg Opt Rand) (BadSeed : (Fin U → Seed) → Prop) :
    ProbEq (prodTapeDist D) (fun tp => BadSeed tp.P) D.dP BadSeed := by
  have h1 := probEq_map (prodTapeRaw D) unpackRaw (fun tp => BadSeed tp.P)
  have h2 := probEq_prod_drop_fst D.dSkSeed (tail9 D) (fun _ r => BadSeed r.1) (fun r => BadSeed r.1) (fun _ _ => Iff.rfl)
  have h3 := probEq_prod_drop_snd D.dP (tail8 D) (fun P _ => BadSeed P) BadSeed (fun _ _ => Iff.rfl)
  exact probEq_trans (pos_tail9 D) (probEq_trans (pos_prodTapeRaw D) h1 h2) h3

/-- **#2 (`G_0` Lazy):** Standalone 3-draw `distExpG0` (`skSeed, P, opt`) has the EXACT same
forgery probability as `prodTapeDist` (`execG0Lazy`). -/
theorem expG0Lazy_probEq_prod {U : Nat} {N Seed Msg Opt Rand : Type} [DecidableEq N]
    (Pi : SlincsPrim N Seed Msg Opt Rand) (D : MuCoinDists U N Seed Msg Opt Rand)
    (A : MuAdv U N Seed Msg Rand) :
    ProbEq (prodTapeDist D)
      (fun tp => MuSufWin Pi (fun u => (tp.P u, keyGenTopG0 Pi (tp.P u) (Pi.prfWots (tp.skSeed u)))) (execG0Lazy Pi tp A))
      (distExpG0 D) (winExpG0 Pi A) := by
  have hmap := probEq_map (prodTapeRaw D) unpackRaw
    (fun tp => MuSufWin Pi (fun u => (tp.P u, keyGenTopG0 Pi (tp.P u) (Pi.prfWots (tp.skSeed u)))) (execG0Lazy Pi tp A))
  have hinner : ∀ skSeed P, ProbEq (tail8 D)
      (fun r => winExpG0 Pi A (skSeed, P, r.2.2.2.2.2.2.1))
      D.dOpt (fun opt => winExpG0 Pi A (skSeed, P, opt)) := by
    intro skSeed P
    have ha := probEq_prod_drop_fst D.dSkPrf (tail7 D) (fun _ r => winExpG0 Pi A (skSeed, P, r.2.2.2.2.2.1)) _ (fun _ _ => Iff.rfl)
    have hb := probEq_prod_drop_fst D.dForsSk (tail6 D) (fun _ r => winExpG0 Pi A (skSeed, P, r.2.2.2.2.1)) _ (fun _ _ => Iff.rfl)
    have hc := probEq_prod_drop_fst D.dWotsSk (tail5 D) (fun _ r => winExpG0 Pi A (skSeed, P, r.2.2.2.1)) _ (fun _ _ => Iff.rfl)
    have hd := probEq_prod_drop_fst D.dZ1 (tail4 D) (fun _ r => winExpG0 Pi A (skSeed, P, r.2.2.1)) _ (fun _ _ => Iff.rfl)
    have he := probEq_prod_drop_fst D.dZ2 (tail3 D) (fun _ r => winExpG0 Pi A (skSeed, P, r.2.1)) _ (fun _ _ => Iff.rfl)
    have hf := probEq_prod_drop_fst D.dZ3 (tail2 D) (fun _ r => winExpG0 Pi A (skSeed, P, r.1)) _ (fun _ _ => Iff.rfl)
    have hg := probEq_prod_drop_snd D.dOpt D.dRandRF (fun opt _ => winExpG0 Pi A (skSeed, P, opt)) _ (fun _ _ => Iff.rfl)
    exact probEq_trans (pos_tail2 D) (probEq_trans (pos_tail3 D) (probEq_trans (pos_tail4 D)
      (probEq_trans (pos_tail5 D) (probEq_trans (pos_tail6 D) (probEq_trans (pos_tail7 D) ha hb) hc) hd) he) hf) hg
  have hlift := probEq_prod_congr_right D.dSkSeed (tail9 D) (dProd D.dP D.dOpt) _ _ (fun skSeed =>
    probEq_prod_congr_right D.dP (tail8 D) D.dOpt _ _ (fun P => hinner skSeed P))
  exact probEq_trans (pos_prodTapeRaw D) hmap hlift

/-- **#3 (`PRF_S` Real):** Standalone `distExpPrfSReal` matches `B_prfS (realPrfSOracle)` on `prodTapeDist`. -/
theorem expPrfSReal_probEq_prod {U : Nat} {N Seed Msg Opt Rand : Type} [DecidableEq N]
    (Pi : SlincsPrim N Seed Msg Opt Rand) (D : MuCoinDists U N Seed Msg Opt Rand)
    (A : MuAdv U N Seed Msg Rand) :
    ProbEq (prodTapeDist D) (fun tp => B_prfS Pi A tp (realPrfSOracle Pi tp))
      (distExpPrfSReal D) (winExpG0 Pi A) :=
  probEq_congr_left (fun tp => (B_prfS_real_iff_G0 Pi A tp).symm) (expG0Lazy_probEq_prod Pi D A)

/-- **#4 (`PRF_S` Ideal / `PRF_msg` Real):** Standalone 5-draw `distExpG1` matches `B_prfS (ideal)`
and `B_prfMsg (real)` on `prodTapeDist` (marginalizing out unused `skSeed, z1, z2, z3, randRF`). -/
theorem expG1_probEq_prod {U : Nat} {N Seed Msg Opt Rand : Type} [DecidableEq N]
    (Pi : SlincsPrim N Seed Msg Opt Rand) (D : MuCoinDists U N Seed Msg Opt Rand)
    (A : MuAdv U N Seed Msg Rand) :
    ProbEq (prodTapeDist D) (fun tp => B_prfS Pi A tp (idealPrfSOracle tp))
      (distExpG1 D) (winExpG1 Pi A) := by
  have hpt : ∀ tp : MuTape U N Seed Msg Opt Rand,
      B_prfS Pi A tp (idealPrfSOracle tp) ↔
      winExpG1 Pi A (tp.P, tp.skPrfU, (fun u => (tp.uc u).forsSk), (fun u => (tp.uc u).wotsSk), tp.opt) := by
    intro tp
    rw [B_prfS_ideal_iff_G1]
    let uc2 : Fin U → UserCoins N := fun u =>
      { forsSk := (tp.uc u).forsSk, wotsSk := (tp.uc u).wotsSk
        z1 := (tp.uc u).wotsSk, z2 := (tp.uc u).wotsSk, z3 := (tp.uc u).wotsSk }
    have hc := hybrid_exec_congr Pi tp.P tp.uc uc2 (realPrfMsgOracle Pi tp) 0 A
      (fun _ => rfl) (fun u l tr lf c dc s => hybridChainVal_t0_eq _ dc s _ _ _ _ _ _ _)
    unfold winExpG1 execG1
    change MuSufWin Pi (vkHybrid Pi tp.P tp.uc 0) (execG2t Pi tp.P tp.uc (realPrfMsgOracle Pi tp) 0 A) ↔
           MuSufWin Pi (vkHybrid Pi tp.P uc2 0) (execG2t Pi tp.P uc2 (realPrfMsgOracle Pi tp) 0 A)
    rw [hc.1, hc.2.1]
  have h0 := probEq_congr_left (fun tp => (hpt tp).symm) (probEq_map (prodTapeRaw D) unpackRaw
    (fun tp => winExpG1 Pi A (tp.P, tp.skPrfU, (fun u => (tp.uc u).forsSk), (fun u => (tp.uc u).wotsSk), tp.opt)))
  have hdrop1 := probEq_prod_drop_fst D.dSkSeed (tail9 D) (fun _ r =>
    winExpG1 Pi A (r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.2.2.2.1)) _ (fun _ _ => Iff.rfl)
  have hinner : ∀ P skPrf forsSk wotsSk, ProbEq (tail5 D)
      (fun r => winExpG1 Pi A (P, skPrf, forsSk, wotsSk, r.2.2.2.1))
      D.dOpt (fun opt => winExpG1 Pi A (P, skPrf, forsSk, wotsSk, opt)) := by
    intro P skPrf forsSk wotsSk
    have h1 := probEq_prod_drop_fst D.dZ1 (tail4 D) (fun _ r => winExpG1 Pi A (P, skPrf, forsSk, wotsSk, r.2.2.1)) _ (fun _ _ => Iff.rfl)
    have h2 := probEq_prod_drop_fst D.dZ2 (tail3 D) (fun _ r => winExpG1 Pi A (P, skPrf, forsSk, wotsSk, r.2.1)) _ (fun _ _ => Iff.rfl)
    have h3 := probEq_prod_drop_fst D.dZ3 (tail2 D) (fun _ r => winExpG1 Pi A (P, skPrf, forsSk, wotsSk, r.1)) _ (fun _ _ => Iff.rfl)
    have h4 := probEq_prod_drop_snd D.dOpt D.dRandRF (fun opt _ => winExpG1 Pi A (P, skPrf, forsSk, wotsSk, opt)) _ (fun _ _ => Iff.rfl)
    exact probEq_trans (pos_tail2 D) (probEq_trans (pos_tail3 D) (probEq_trans (pos_tail4 D) h1 h2) h3) h4
  have hlift := probEq_prod_congr_right D.dP (tail8 D) _ _ _ (fun P =>
    probEq_prod_congr_right D.dSkPrf (tail7 D) _ _ _ (fun skPrf =>
      probEq_prod_congr_right D.dForsSk (tail6 D) _ _ _ (fun forsSk =>
        probEq_prod_congr_right D.dWotsSk (tail5 D) D.dOpt _ _ (fun wotsSk => hinner P skPrf forsSk wotsSk))))
  exact probEq_trans (pos_tail9 D) (probEq_trans (pos_prodTapeRaw D) h0 hdrop1) hlift

/-- Reusable marginalization: drop unused `skSeed` and `skPrf` from `prodTapeDist` down to `distExpG3`. -/
theorem probEq_prod_to_G3 {U : Nat} {N Seed Msg Opt Rand : Type}
    (D : MuCoinDists U N Seed Msg Opt Rand)
    (P : MuTape U N Seed Msg Opt Rand → Prop)
    (Q : (Fin U → Seed) × (Fin U → Nat → Fin 16 → Nat → N) × WotsCoinGrid U N × WotsCoinGrid U N ×
         WotsCoinGrid U N × WotsCoinGrid U N × (Nat → Opt) × (Fin U → Opt → Msg → Rand) → Prop)
    (h : ∀ tp, P tp ↔ Q (tp.P, (fun u => (tp.uc u).forsSk), (fun u => (tp.uc u).wotsSk),
      (fun u => (tp.uc u).z1), (fun u => (tp.uc u).z2), (fun u => (tp.uc u).z3), tp.opt, tp.randRF)) :
    ProbEq (prodTapeDist D) P (distExpG3 D) Q := by
  have h0 := probEq_congr_left (fun tp => (h tp).symm) (probEq_map (prodTapeRaw D) unpackRaw
    (fun tp => Q (tp.P, (fun u => (tp.uc u).forsSk), (fun u => (tp.uc u).wotsSk),
      (fun u => (tp.uc u).z1), (fun u => (tp.uc u).z2), (fun u => (tp.uc u).z3), tp.opt, tp.randRF)))
  have h1 := probEq_prod_drop_fst D.dSkSeed (tail9 D)
    (fun _ r => Q (r.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1, r.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.2))
    _ (fun _ _ => Iff.rfl)
  have h2 := probEq_prod_congr_right D.dP (tail8 D) (tail7 D) _ _ (fun P =>
    probEq_prod_drop_fst D.dSkPrf (tail7 D) (fun _ r => Q (P, r)) (fun r => Q (P, r)) (fun _ _ => Iff.rfl))
  exact probEq_trans (pos_tail9 D) (probEq_trans (pos_prodTapeRaw D) h0 h1) h2

/-- Reusable marginalization: drop `skSeed, skPrf, z3` from `prodTapeDist` down to `distExpUd2Ideal`/`distExpUd3Real`. -/
theorem probEq_prod_to_G22 {U : Nat} {N Seed Msg Opt Rand : Type}
    (D : MuCoinDists U N Seed Msg Opt Rand)
    (P : MuTape U N Seed Msg Opt Rand → Prop)
    (Q : (Fin U → Seed) × (Fin U → Nat → Fin 16 → Nat → N) × WotsCoinGrid U N × WotsCoinGrid U N ×
         WotsCoinGrid U N × (Nat → Opt) × (Fin U → Opt → Msg → Rand) → Prop)
    (h : ∀ tp, P tp ↔ Q (tp.P, (fun u => (tp.uc u).forsSk), (fun u => (tp.uc u).wotsSk),
      (fun u => (tp.uc u).z1), (fun u => (tp.uc u).z2), tp.opt, tp.randRF)) :
    ProbEq (prodTapeDist D) P (distExpUd2Ideal D) Q := by
  have hg3 := probEq_prod_to_G3 D P (fun x => Q (x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2)) h
  have hdrop := probEq_prod_congr_right D.dP (tail7 D) _ _ _ (fun P =>
    probEq_prod_congr_right D.dForsSk (tail6 D) _ _ _ (fun forsSk =>
      probEq_prod_congr_right D.dWotsSk (tail5 D) _ _ _ (fun wotsSk =>
        probEq_prod_congr_right D.dZ1 (tail4 D) _ _ _ (fun z1 =>
          probEq_prod_congr_right D.dZ2 (tail3 D) (tail2 D) _ _ (fun z2 =>
            probEq_prod_drop_fst D.dZ3 (tail2 D) (fun _ r => Q (P, forsSk, wotsSk, z1, z2, r)) _ (fun _ _ => Iff.rfl))))))
  exact probEq_trans (totalW_prod_pos D.posP (pos_tail7 D)) hg3 hdrop

/-- Reusable marginalization: drop `skSeed, skPrf, z2, z3` down to `distExpUd1Ideal`/`distExpUd2Real`. -/
theorem probEq_prod_to_G21 {U : Nat} {N Seed Msg Opt Rand : Type}
    (D : MuCoinDists U N Seed Msg Opt Rand)
    (P : MuTape U N Seed Msg Opt Rand → Prop)
    (Q : (Fin U → Seed) × (Fin U → Nat → Fin 16 → Nat → N) × WotsCoinGrid U N × WotsCoinGrid U N ×
         (Nat → Opt) × (Fin U → Opt → Msg → Rand) → Prop)
    (h : ∀ tp, P tp ↔ Q (tp.P, (fun u => (tp.uc u).forsSk), (fun u => (tp.uc u).wotsSk),
      (fun u => (tp.uc u).z1), tp.opt, tp.randRF)) :
    ProbEq (prodTapeDist D) P (distExpUd1Ideal D) Q := by
  have hg22 := probEq_prod_to_G22 D P (fun x => Q (x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2)) h
  have hpos22 : 0 < totalW (distExpUd2Ideal D) :=
    totalW_prod_pos D.posP (totalW_prod_pos D.posForsSk (totalW_prod_pos D.posWotsSk
      (totalW_prod_pos D.posZ1 (totalW_prod_pos D.posZ2 (pos_tail2 D)))))
  have hdrop := probEq_prod_congr_right D.dP _ _ _ _ (fun P =>
    probEq_prod_congr_right D.dForsSk _ _ _ _ (fun forsSk =>
      probEq_prod_congr_right D.dWotsSk _ _ _ _ (fun wotsSk =>
        probEq_prod_congr_right D.dZ1 (dProd D.dZ2 (tail2 D)) (tail2 D) _ _ (fun z1 =>
          probEq_prod_drop_fst D.dZ2 (tail2 D) (fun _ r => Q (P, forsSk, wotsSk, z1, r)) _ (fun _ _ => Iff.rfl)))))
  exact probEq_trans hpos22 hg22 hdrop

/-- Reusable marginalization: drop `skSeed, skPrf, z1, z2, z3` down to `distExpPrfMsgIdeal`/`distExpUd1Real`. -/
theorem probEq_prod_to_G20 {U : Nat} {N Seed Msg Opt Rand : Type}
    (D : MuCoinDists U N Seed Msg Opt Rand)
    (P : MuTape U N Seed Msg Opt Rand → Prop)
    (Q : (Fin U → Seed) × (Fin U → Nat → Fin 16 → Nat → N) × WotsCoinGrid U N ×
         (Nat → Opt) × (Fin U → Opt → Msg → Rand) → Prop)
    (h : ∀ tp, P tp ↔ Q (tp.P, (fun u => (tp.uc u).forsSk), (fun u => (tp.uc u).wotsSk), tp.opt, tp.randRF)) :
    ProbEq (prodTapeDist D) P (distExpPrfMsgIdeal D) Q := by
  have hg21 := probEq_prod_to_G21 D P (fun x => Q (x.1, x.2.1, x.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2)) h
  have hpos21 : 0 < totalW (distExpUd1Ideal D) :=
    totalW_prod_pos D.posP (totalW_prod_pos D.posForsSk (totalW_prod_pos D.posWotsSk
      (totalW_prod_pos D.posZ1 (pos_tail2 D))))
  have hdrop := probEq_prod_congr_right D.dP _ _ _ _ (fun P =>
    probEq_prod_congr_right D.dForsSk _ _ _ _ (fun forsSk =>
      probEq_prod_congr_right D.dWotsSk (dProd D.dZ1 (tail2 D)) (tail2 D) _ _ (fun wotsSk =>
        probEq_prod_drop_fst D.dZ1 (tail2 D) (fun _ r => Q (P, forsSk, wotsSk, r)) _ (fun _ _ => Iff.rfl))))
  exact probEq_trans hpos21 hg21 hdrop

/-- **#5 (`PRF_msg` Real):** Exact `ProbEq` to `distExpG1`. -/
theorem expPrfMsgReal_probEq_prod {U : Nat} {N Seed Msg Opt Rand : Type} [DecidableEq N]
    (Pi : SlincsPrim N Seed Msg Opt Rand) (D : MuCoinDists U N Seed Msg Opt Rand)
    (A : MuAdv U N Seed Msg Rand) :
    ProbEq (prodTapeDist D) (fun tp => B_prfMsg Pi A tp (realPrfMsgOracle Pi tp))
      (distExpG1 D) (winExpG1 Pi A) :=
  probEq_congr_left (fun tp => by rw [B_prfMsg_real_iff_G1, ← B_prfS_ideal_iff_G1]) (expG1_probEq_prod Pi D A)

/-- **#6 (`PRF_msg` Ideal):** Exact `ProbEq` to 5-draw `distExpPrfMsgIdeal`. -/
theorem expPrfMsgIdeal_probEq_prod {U : Nat} {N Seed Msg Opt Rand : Type} [DecidableEq N]
    (Pi : SlincsPrim N Seed Msg Opt Rand) (D : MuCoinDists U N Seed Msg Opt Rand)
    (A : MuAdv U N Seed Msg Rand) :
    ProbEq (prodTapeDist D) (fun tp => B_prfMsg Pi A tp (idealPrfMsgOracle tp))
      (distExpPrfMsgIdeal D) (winExpPrfMsgIdeal Pi A) := by
  refine probEq_prod_to_G20 D _ _ (fun tp => ?_)
  rw [B_prfMsg_ideal_iff_G2]
  let uc2 : Fin U → UserCoins N := fun u =>
    { forsSk := (tp.uc u).forsSk, wotsSk := (tp.uc u).wotsSk
      z1 := (tp.uc u).wotsSk, z2 := (tp.uc u).wotsSk, z3 := (tp.uc u).wotsSk }
  have hc := hybrid_exec_congr Pi tp.P tp.uc uc2 (idealPrfMsgOracle tp) 0 A
    (fun _ => rfl) (fun u l tr lf c dc s => hybridChainVal_t0_eq _ dc s _ _ _ _ _ _ _)
  unfold winExpPrfMsgIdeal
  change MuSufWin Pi (vkHybrid Pi tp.P tp.uc 0) (execG2t Pi tp.P tp.uc (idealPrfMsgOracle tp) 0 A) ↔
         MuSufWin Pi (vkHybrid Pi tp.P uc2 0) (execG2t Pi tp.P uc2 (idealPrfMsgOracle tp) 0 A)
  rw [hc.1, hc.2.1]

/-- #7. Fubini swap for the independent draws. The order of revelation is
specified separately by the two-phase wrapper. -/
theorem expSmTcr_probEq_prod {U : Nat} {N Seed Msg Opt Rand : Type} [DecidableEq N]
    (Pi : SlincsPrim N Seed Msg Opt Rand) (D : MuCoinDists U N Seed Msg Opt Rand)
    (A : MuAdv U N Seed Msg Rand) (BadSeed : (Fin U → Seed) → Prop) :
    ProbEq (prodTapeDist D) (fun tp => GameSmTcrWin Pi tp A BadSeed)
      (distExpSmTcr D) (winExpSmTcr Pi A BadSeed) := by
  have hg20 : ProbEq (prodTapeDist D) (fun tp => GameSmTcrWin Pi tp A BadSeed)
      (distExpPrfMsgIdeal D) (fun x => winExpSmTcr Pi A BadSeed (x.2, x.1)) := by
    refine probEq_prod_to_G20 D _ _ (fun tp => ?_)
    let uc2 : Fin U → UserCoins N := fun u =>
      { forsSk := (tp.uc u).forsSk, wotsSk := (tp.uc u).wotsSk
        z1 := (tp.uc u).wotsSk, z2 := (tp.uc u).wotsSk, z3 := (tp.uc u).wotsSk }
    have hc := hybrid_exec_congr Pi tp.P tp.uc uc2 (idealPrfMsgOracle tp) 0 A
      (fun _ => rfl) (fun u l tr lf c dc s => hybridChainVal_t0_eq _ dc s _ _ _ _ _ _ _)
    unfold GameSmTcrWin winExpSmTcr
    dsimp only
    rw [B_tcr_phase2_eq_G2 Pi A tp.P tp.uc (idealPrfMsgOracle tp)]
    change (¬ BadSeed tp.P ∧ MuBadColAt Pi tp.P tp.uc 0 (execG2t Pi tp.P tp.uc (idealPrfMsgOracle tp) 0 A)) ↔
           (¬ BadSeed tp.P ∧ MuBadColAt Pi tp.P uc2 0
              (B_tcr_phase2_exec Pi.hMsg A tp.P (B_tcr_phase1 Pi.defNode (cutPointOf Pi) (realSmTcrOracle Pi tp.P) uc2) uc2 (idealPrfMsgOracle tp)))
    rw [B_tcr_phase2_eq_G2 Pi A tp.P uc2 (idealPrfMsgOracle tp)]
    rw [hc.2.1]
    unfold MuBadColAt
    exact and_congr_right (fun _ => hc.2.2 _ _ _ _)
  have hswap := probEq_prod_swap D.dP (dProd D.dForsSk (dProd D.dWotsSk (tail2 D)))
    (fun P r => winExpSmTcr Pi A BadSeed (r, P))
  have hpos20 : 0 < totalW (distExpPrfMsgIdeal D) :=
    totalW_prod_pos D.posP (totalW_prod_pos D.posForsSk (totalW_prod_pos D.posWotsSk (pos_tail2 D)))
  exact probEq_trans hpos20 hg20 hswap

/-- #8–#9. First `SM-UD` hop in the diagonal coupling.
`distExpUd1Real` samples ONLY `(P, forsSk, wotsSk, opt, randRF)` (computing `y1 = wotsStep(0, wotsSk)`),
while `distExpUd1Ideal` samples `y1` independently from `D.dZ1` (never touching `z2, z3, skSeed, skPrfU`). -/
theorem expUd1Real_probEq_prod {U : Nat} {N Seed Msg Opt Rand : Type} [DecidableEq N]
    (Pi : SlincsPrim N Seed Msg Opt Rand) (D : MuCoinDists U N Seed Msg Opt Rand)
    (A : MuAdv U N Seed Msg Rand) (BadSeed : (Fin U → Seed) → Prop) :
    ProbEq (prodTapeDist D) (fun tp => B_ud1 Pi A BadSeed tp (realUd1Chal Pi tp))
      (distExpUd1Real D) (fun x =>
        let y1 : WotsCoinGrid U N := fun u l tr lf c => Pi.wotsStep (x.1 u) l.val tr lf c.val 0 (x.2.2.1 u l tr lf c)
        winExpUd1 Pi A BadSeed x.1 x.2.1 x.2.2.1 y1 x.2.2.2.1 x.2.2.2.2) := by
  refine probEq_prod_to_G20 D _ _ (fun tp => ?_)
  let y1 : WotsCoinGrid U N := realUd1Chal Pi tp
  let uc1 : Fin U → UserCoins N := fun u => { tp.uc u with z1 := y1 u }
  let uc2 : Fin U → UserCoins N := fun u =>
    { forsSk := (tp.uc u).forsSk, wotsSk := (tp.uc u).wotsSk, z1 := y1 u, z2 := y1 u, z3 := y1 u }
  have hc := hybrid_exec_congr Pi tp.P uc1 uc2 (idealPrfMsgOracle tp) 1 A
    (fun _ => rfl) (fun u l tr lf c dc s => hybridChainVal_t1_eq _ dc s _ _ _ _ _ _)
  unfold B_ud1 winExpUd1
  dsimp only
  change (¬ BadSeed tp.P ∧ MuSufWin Pi (vkHybrid Pi tp.P uc1 1) (execG2t Pi tp.P uc1 (idealPrfMsgOracle tp) 1 A) ∧
          ¬ MuBadColAt Pi tp.P uc1 1 (execG2t Pi tp.P uc1 (idealPrfMsgOracle tp) 1 A)) ↔
         (¬ BadSeed tp.P ∧ MuSufWin Pi (vkHybrid Pi tp.P uc2 1) (execG2t Pi tp.P uc2 (idealPrfMsgOracle tp) 1 A) ∧
          ¬ MuBadColAt Pi tp.P uc2 1 (execG2t Pi tp.P uc2 (idealPrfMsgOracle tp) 1 A))
  rw [hc.1, hc.2.1]
  unfold MuBadColAt
  exact and_congr_right (fun _ => and_congr_right (fun _ => not_congr (hc.2.2 _ _ _ _)))

theorem expUd1Ideal_probEq_prod {U : Nat} {N Seed Msg Opt Rand : Type} [DecidableEq N]
    (Pi : SlincsPrim N Seed Msg Opt Rand) (D : MuCoinDists U N Seed Msg Opt Rand)
    (A : MuAdv U N Seed Msg Rand) (BadSeed : (Fin U → Seed) → Prop) :
    ProbEq (prodTapeDist D) (fun tp => B_ud1 Pi A BadSeed tp (idealUd1Chal tp))
      (distExpUd1Ideal D) (fun x =>
        winExpUd1 Pi A BadSeed x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) := by
  refine probEq_prod_to_G21 D _ _ (fun tp => ?_)
  let uc1 : Fin U → UserCoins N := fun u => { tp.uc u with z1 := (tp.uc u).z1 }
  let uc2 : Fin U → UserCoins N := fun u =>
    { forsSk := (tp.uc u).forsSk, wotsSk := (tp.uc u).wotsSk
      z1 := (tp.uc u).z1, z2 := (tp.uc u).z1, z3 := (tp.uc u).z1 }
  have hc := hybrid_exec_congr Pi tp.P uc1 uc2 (idealPrfMsgOracle tp) 1 A
    (fun _ => rfl) (fun u l tr lf c dc s => hybridChainVal_t1_eq _ dc s _ _ _ _ _ _)
  unfold B_ud1 idealUd1Chal winExpUd1
  dsimp only
  change (¬ BadSeed tp.P ∧ MuSufWin Pi (vkHybrid Pi tp.P uc1 1) (execG2t Pi tp.P uc1 (idealPrfMsgOracle tp) 1 A) ∧
          ¬ MuBadColAt Pi tp.P uc1 1 (execG2t Pi tp.P uc1 (idealPrfMsgOracle tp) 1 A)) ↔
         (¬ BadSeed tp.P ∧ MuSufWin Pi (vkHybrid Pi tp.P uc2 1) (execG2t Pi tp.P uc2 (idealPrfMsgOracle tp) 1 A) ∧
          ¬ MuBadColAt Pi tp.P uc2 1 (execG2t Pi tp.P uc2 (idealPrfMsgOracle tp) 1 A))
  rw [hc.1, hc.2.1]
  unfold MuBadColAt
  exact and_congr_right (fun _ => and_congr_right (fun _ => not_congr (hc.2.2 _ _ _ _)))

/-- **#10–#11 (`SM-UD` Hop 2 Real & Ideal):** -/
theorem expUd2Real_probEq_prod {U : Nat} {N Seed Msg Opt Rand : Type} [DecidableEq N]
    (Pi : SlincsPrim N Seed Msg Opt Rand) (D : MuCoinDists U N Seed Msg Opt Rand)
    (A : MuAdv U N Seed Msg Rand) (BadSeed : (Fin U → Seed) → Prop) :
    ProbEq (prodTapeDist D) (fun tp => B_ud2 Pi A BadSeed tp (realUd2Chal Pi tp))
      (distExpUd2Real D) (fun x =>
        let y2 : WotsCoinGrid U N := fun u l tr lf c => Pi.wotsStep (x.1 u) l.val tr lf c.val 1 (x.2.2.2.1 u l tr lf c)
        winExpUd2 Pi A BadSeed x.1 x.2.1 x.2.2.1 x.2.2.2.1 y2 x.2.2.2.2.1 x.2.2.2.2.2) := by
  refine probEq_prod_to_G21 D _ _ (fun tp => ?_)
  let y2 : WotsCoinGrid U N := realUd2Chal Pi tp
  let uc1 : Fin U → UserCoins N := fun u => { tp.uc u with z2 := y2 u }
  let uc2 : Fin U → UserCoins N := fun u =>
    { forsSk := (tp.uc u).forsSk, wotsSk := (tp.uc u).wotsSk, z1 := (tp.uc u).z1, z2 := y2 u, z3 := y2 u }
  have hc := hybrid_exec_congr Pi tp.P uc1 uc2 (idealPrfMsgOracle tp) 2 A
    (fun _ => rfl) (fun u l tr lf c dc s => hybridChainVal_t2_eq _ dc s _ _ _ _ _)
  unfold B_ud2 winExpUd2
  dsimp only
  change (¬ BadSeed tp.P ∧ MuSufWin Pi (vkHybrid Pi tp.P uc1 2) (execG2t Pi tp.P uc1 (idealPrfMsgOracle tp) 2 A) ∧
          ¬ MuBadColAt Pi tp.P uc1 2 (execG2t Pi tp.P uc1 (idealPrfMsgOracle tp) 2 A)) ↔
         (¬ BadSeed tp.P ∧ MuSufWin Pi (vkHybrid Pi tp.P uc2 2) (execG2t Pi tp.P uc2 (idealPrfMsgOracle tp) 2 A) ∧
          ¬ MuBadColAt Pi tp.P uc2 2 (execG2t Pi tp.P uc2 (idealPrfMsgOracle tp) 2 A))
  rw [hc.1, hc.2.1]
  unfold MuBadColAt
  exact and_congr_right (fun _ => and_congr_right (fun _ => not_congr (hc.2.2 _ _ _ _)))

theorem expUd2Ideal_probEq_prod {U : Nat} {N Seed Msg Opt Rand : Type} [DecidableEq N]
    (Pi : SlincsPrim N Seed Msg Opt Rand) (D : MuCoinDists U N Seed Msg Opt Rand)
    (A : MuAdv U N Seed Msg Rand) (BadSeed : (Fin U → Seed) → Prop) :
    ProbEq (prodTapeDist D) (fun tp => B_ud2 Pi A BadSeed tp (idealUd2Chal tp))
      (distExpUd2Ideal D) (fun x =>
        winExpUd2 Pi A BadSeed x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2) := by
  refine probEq_prod_to_G22 D _ _ (fun tp => ?_)
  let uc1 : Fin U → UserCoins N := fun u => { tp.uc u with z2 := (tp.uc u).z2 }
  let uc2 : Fin U → UserCoins N := fun u =>
    { forsSk := (tp.uc u).forsSk, wotsSk := (tp.uc u).wotsSk
      z1 := (tp.uc u).z1, z2 := (tp.uc u).z2, z3 := (tp.uc u).z2 }
  have hc := hybrid_exec_congr Pi tp.P uc1 uc2 (idealPrfMsgOracle tp) 2 A
    (fun _ => rfl) (fun u l tr lf c dc s => hybridChainVal_t2_eq _ dc s _ _ _ _ _)
  unfold B_ud2 idealUd2Chal winExpUd2
  dsimp only
  change (¬ BadSeed tp.P ∧ MuSufWin Pi (vkHybrid Pi tp.P uc1 2) (execG2t Pi tp.P uc1 (idealPrfMsgOracle tp) 2 A) ∧
          ¬ MuBadColAt Pi tp.P uc1 2 (execG2t Pi tp.P uc1 (idealPrfMsgOracle tp) 2 A)) ↔
         (¬ BadSeed tp.P ∧ MuSufWin Pi (vkHybrid Pi tp.P uc2 2) (execG2t Pi tp.P uc2 (idealPrfMsgOracle tp) 2 A) ∧
          ¬ MuBadColAt Pi tp.P uc2 2 (execG2t Pi tp.P uc2 (idealPrfMsgOracle tp) 2 A))
  rw [hc.1, hc.2.1]
  unfold MuBadColAt
  exact and_congr_right (fun _ => and_congr_right (fun _ => not_congr (hc.2.2 _ _ _ _)))

/-- **#12–#13 (`SM-UD` Hop 3 Real & Ideal):** -/
theorem expUd3Real_probEq_prod {U : Nat} {N Seed Msg Opt Rand : Type} [DecidableEq N]
    (Pi : SlincsPrim N Seed Msg Opt Rand) (D : MuCoinDists U N Seed Msg Opt Rand)
    (A : MuAdv U N Seed Msg Rand) (BadSeed : (Fin U → Seed) → Prop) :
    ProbEq (prodTapeDist D) (fun tp => B_ud3 Pi A BadSeed tp (realUd3Chal Pi tp))
      (distExpUd3Real D) (fun x =>
        let y3 : WotsCoinGrid U N := fun u l tr lf c => Pi.wotsStep (x.1 u) l.val tr lf c.val 2 (x.2.2.2.2.1 u l tr lf c)
        winExpUd3 Pi A BadSeed x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 y3 x.2.2.2.2.2.1 x.2.2.2.2.2.2) := by
  refine probEq_prod_to_G22 D _ _ (fun tp => Iff.rfl)

theorem expUd3Ideal_probEq_prod {U : Nat} {N Seed Msg Opt Rand : Type} [DecidableEq N]
    (Pi : SlincsPrim N Seed Msg Opt Rand) (D : MuCoinDists U N Seed Msg Opt Rand)
    (A : MuAdv U N Seed Msg Rand) (BadSeed : (Fin U → Seed) → Prop) :
    ProbEq (prodTapeDist D) (fun tp => B_ud3 Pi A BadSeed tp (idealUd3Chal tp))
      (distExpG3 D) (fun x =>
        winExpUd3 Pi A BadSeed x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2) := by
  refine probEq_prod_to_G3 D _ _ (fun tp => Iff.rfl)

/-- **#14–#16 (Final-Game `SM-PRE`, `SM-oPRE`, `1-Stage ITSR` on `distExpG3`):** -/
theorem expSmPre_probEq_prod {U : Nat} {N Seed Msg Opt Rand : Type}
    (Pi : SlincsPrim N Seed Msg Opt Rand) (D : MuCoinDists U N Seed Msg Opt Rand)
    (A : MuAdv U N Seed Msg Rand) (BadSeed : (Fin U → Seed) → Prop) :
    ProbEq (prodTapeDist D) (fun tp =>
      let res := B_pre_exec Pi tp.P (fun u => (tp.uc u).forsSk) (realSmPreChal Pi tp.P tp.uc)
                   (realSmPreW0Zero Pi tp.P tp.uc) (idealPrfMsgOracle tp) A
      GameSmPreWin Pi tp.P tp.uc BadSeed res.2.1 res.2.2.1 res.2.2.2)
      (distExpG3 D) (winExpSmPre Pi A BadSeed) :=
  probEq_prod_to_G3 D _ _ (fun _ => Iff.rfl)

theorem expSmOpre_probEq_prod {U : Nat} {N Seed Msg Opt Rand : Type}
    (Pi : SlincsPrim N Seed Msg Opt Rand) (D : MuCoinDists U N Seed Msg Opt Rand)
    (A : MuAdv U N Seed Msg Rand) (BadSeed : (Fin U → Seed) → Prop) :
    ProbEq (prodTapeDist D) (fun tp =>
      let yF := fun u => forsLeafHashesOf Pi (tp.P u) (tp.uc u).forsSk
      let res := B_opre_run Pi tp.P yF tp.uc (fun u => (tp.uc u).forsSk) (idealPrfMsgOracle tp) A
      GameSmOpreWin Pi tp.P yF BadSeed res.1.2 res.2.1 res.2.2.1 res.2.2.2)
      (distExpG3 D) (winExpSmOpre Pi A BadSeed) :=
  probEq_prod_to_G3 D _ _ (fun _ => Iff.rfl)

theorem expItsr_probEq_prod {U : Nat} {N Seed Msg Opt Rand : Type}
    (Pi : SlincsPrim N Seed Msg Opt Rand) (D : MuCoinDists U N Seed Msg Opt Rand)
    (A : MuAdv U N Seed Msg Rand) :
    ProbEq (prodTapeDist D) (fun tp =>
      let res := B_itsr_run Pi tp.P tp.uc (idealPrfMsgOracle tp) A
      GameItsr1StageWin Pi tp.P res.1.2 res.2.1 res.2.2.2.rand res.2.2.1)
      (distExpG3 D) (winExpItsr Pi A) :=
  probEq_prod_to_G3 D _ _ (fun _ => Iff.rfl)

/-- **Master Distributional `MU-SUF-CMA` Theorem (`M27`, `slincs128_distributional_mu_suf_cma`):**
Exact rational bound for the lazy game under the product distribution D.
These events use the diagonal UD coupling and an unconditional ITSR term;
the later capped bound separates the private grids and conditions the games. -/
theorem slincs128_distributional_mu_suf_cma {U : Nat} {N Seed Msg Opt Rand : Type} [DecidableEq N]
    (Pi : SlincsPrim N Seed Msg Opt Rand) (D : MuCoinDists U N Seed Msg Opt Rand)
    (BadSeed : (Fin U → Seed) → Prop) (A : MuAdv U N Seed Msg Rand) :
    let pG0 := probOf (distExpG0 D) (totalW_prod_pos D.posSkSeed (totalW_prod_pos D.posP D.posOpt)) (winExpG0 Pi A)
    let pBad := probOf D.dP D.posP BadSeed
    let pPrfS_R := probOf (distExpPrfSReal D) (totalW_prod_pos D.posSkSeed (totalW_prod_pos D.posP D.posOpt)) (winExpG0 Pi A)
    let pPrfS_I := probOf (distExpG1 D) (totalW_prod_pos D.posP (totalW_prod_pos D.posSkPrf (totalW_prod_pos D.posForsSk (totalW_prod_pos D.posWotsSk D.posOpt)))) (winExpG1 Pi A)
    let pPrfM_R := pPrfS_I
    let pPrfM_I := probOf (distExpPrfMsgIdeal D) (totalW_prod_pos D.posP (totalW_prod_pos D.posForsSk (totalW_prod_pos D.posWotsSk (pos_tail2 D)))) (winExpPrfMsgIdeal Pi A)
    let pTcr := probOf (distExpSmTcr D) (totalW_prod_pos (totalW_prod_pos D.posForsSk (totalW_prod_pos D.posWotsSk (pos_tail2 D))) D.posP) (winExpSmTcr Pi A BadSeed)
    let pUd1_R := probOf (distExpUd1Real D) (totalW_prod_pos D.posP (totalW_prod_pos D.posForsSk (totalW_prod_pos D.posWotsSk (pos_tail2 D))))
      (fun x => winExpUd1 Pi A BadSeed x.1 x.2.1 x.2.2.1 (fun u l tr lf c => Pi.wotsStep (x.1 u) l.val tr lf c.val 0 (x.2.2.1 u l tr lf c)) x.2.2.2.1 x.2.2.2.2)
    let pUd1_I := probOf (distExpUd1Ideal D) (totalW_prod_pos D.posP (totalW_prod_pos D.posForsSk (totalW_prod_pos D.posWotsSk (totalW_prod_pos D.posZ1 (pos_tail2 D)))))
      (fun x => winExpUd1 Pi A BadSeed x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
    let pUd2_R := probOf (distExpUd2Real D) (totalW_prod_pos D.posP (totalW_prod_pos D.posForsSk (totalW_prod_pos D.posWotsSk (totalW_prod_pos D.posZ1 (pos_tail2 D)))))
      (fun x => winExpUd2 Pi A BadSeed x.1 x.2.1 x.2.2.1 x.2.2.2.1 (fun u l tr lf c => Pi.wotsStep (x.1 u) l.val tr lf c.val 1 (x.2.2.2.1 u l tr lf c)) x.2.2.2.2.1 x.2.2.2.2.2)
    let pUd2_I := probOf (distExpUd2Ideal D) (totalW_prod_pos D.posP (totalW_prod_pos D.posForsSk (totalW_prod_pos D.posWotsSk (totalW_prod_pos D.posZ1 (totalW_prod_pos D.posZ2 (pos_tail2 D))))))
      (fun x => winExpUd2 Pi A BadSeed x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2)
    let pUd3_R := probOf (distExpUd3Real D) (totalW_prod_pos D.posP (totalW_prod_pos D.posForsSk (totalW_prod_pos D.posWotsSk (totalW_prod_pos D.posZ1 (totalW_prod_pos D.posZ2 (pos_tail2 D))))))
      (fun x => winExpUd3 Pi A BadSeed x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 (fun u l tr lf c => Pi.wotsStep (x.1 u) l.val tr lf c.val 2 (x.2.2.2.2.1 u l tr lf c)) x.2.2.2.2.2.1 x.2.2.2.2.2.2)
    let pUd3_I := probOf (distExpG3 D) (totalW_prod_pos D.posP (pos_tail7 D))
      (fun x => winExpUd3 Pi A BadSeed x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2)
    let pPre  := probOf (distExpG3 D) (totalW_prod_pos D.posP (pos_tail7 D)) (winExpSmPre Pi A BadSeed)
    let pOpre := probOf (distExpG3 D) (totalW_prod_pos D.posP (pos_tail7 D)) (winExpSmOpre Pi A BadSeed)
    let pItsr := probOf (distExpG3 D) (totalW_prod_pos D.posP (pos_tail7 D)) (winExpItsr Pi A)
    ProbQ.le pG0
      (ProbQ.add pBad
        (ProbQ.add (ProbQ.absDiff pPrfS_R pPrfS_I)
          (ProbQ.add (ProbQ.absDiff pPrfM_R pPrfM_I)
            (ProbQ.add pTcr
              (ProbQ.add (ProbQ.absDiff pUd1_R pUd1_I)
                (ProbQ.add (ProbQ.absDiff pUd2_R pUd2_I)
                  (ProbQ.add (ProbQ.absDiff pUd3_R pUd3_I)
                    (ProbQ.add pPre (ProbQ.add pOpre pItsr))))))))) := by
  intro pG0 pBad pPrfS_R pPrfS_I pPrfM_R pPrfM_I pTcr pUd1_R pUd1_I pUd2_R pUd2_I pUd3_R pUd3_I pPre pOpre pItsr
  let d := prodTapeDist D
  have hD : 0 < totalW d := totalW_prodTapeDist_pos D
  let xs := expandDist d
  have hmain := slincs128_end_to_end_mu_suf_cma Pi BadSeed xs A
  simp only [xs, countProp_expandDist, distAdv] at hmain
  have hnatAbs : ∀ a b : Nat, ((a : Int) - (b : Int)).natAbs = if a ≥ b then a - b else b - a := by
    intro a b; by_cases h : a ≥ b <;> simp [h] <;> omega
  have hmain2 : mass d (fun tp => MuSufWin Pi (fun u => (tp.P u, keyGenTopG0 Pi (tp.P u) (Pi.prfWots (tp.skSeed u)))) (execG0Lazy Pi tp A)) ≤
      mass d (fun tp => BadSeed tp.P) +
       ((if mass d (fun tp => B_prfS Pi A tp (realPrfSOracle Pi tp)) ≥ mass d (fun tp => B_prfS Pi A tp (idealPrfSOracle tp))
         then mass d (fun tp => B_prfS Pi A tp (realPrfSOracle Pi tp)) - mass d (fun tp => B_prfS Pi A tp (idealPrfSOracle tp))
         else mass d (fun tp => B_prfS Pi A tp (idealPrfSOracle tp)) - mass d (fun tp => B_prfS Pi A tp (realPrfSOracle Pi tp))) +
        ((if mass d (fun tp => B_prfMsg Pi A tp (realPrfMsgOracle Pi tp)) ≥ mass d (fun tp => B_prfMsg Pi A tp (idealPrfMsgOracle tp))
          then mass d (fun tp => B_prfMsg Pi A tp (realPrfMsgOracle Pi tp)) - mass d (fun tp => B_prfMsg Pi A tp (idealPrfMsgOracle tp))
          else mass d (fun tp => B_prfMsg Pi A tp (idealPrfMsgOracle tp)) - mass d (fun tp => B_prfMsg Pi A tp (realPrfMsgOracle Pi tp))) +
         (mass d (fun tp => GameSmTcrWin Pi tp A BadSeed) +
          ((if mass d (fun tp => B_ud1 Pi A BadSeed tp (realUd1Chal Pi tp)) ≥ mass d (fun tp => B_ud1 Pi A BadSeed tp (idealUd1Chal tp))
            then mass d (fun tp => B_ud1 Pi A BadSeed tp (realUd1Chal Pi tp)) - mass d (fun tp => B_ud1 Pi A BadSeed tp (idealUd1Chal tp))
            else mass d (fun tp => B_ud1 Pi A BadSeed tp (idealUd1Chal tp)) - mass d (fun tp => B_ud1 Pi A BadSeed tp (realUd1Chal Pi tp))) +
           ((if mass d (fun tp => B_ud2 Pi A BadSeed tp (realUd2Chal Pi tp)) ≥ mass d (fun tp => B_ud2 Pi A BadSeed tp (idealUd2Chal tp))
             then mass d (fun tp => B_ud2 Pi A BadSeed tp (realUd2Chal Pi tp)) - mass d (fun tp => B_ud2 Pi A BadSeed tp (idealUd2Chal tp))
             else mass d (fun tp => B_ud2 Pi A BadSeed tp (idealUd2Chal tp)) - mass d (fun tp => B_ud2 Pi A BadSeed tp (realUd2Chal Pi tp))) +
            ((if mass d (fun tp => B_ud3 Pi A BadSeed tp (realUd3Chal Pi tp)) ≥ mass d (fun tp => B_ud3 Pi A BadSeed tp (idealUd3Chal tp))
              then mass d (fun tp => B_ud3 Pi A BadSeed tp (realUd3Chal Pi tp)) - mass d (fun tp => B_ud3 Pi A BadSeed tp (idealUd3Chal tp))
              else mass d (fun tp => B_ud3 Pi A BadSeed tp (idealUd3Chal tp)) - mass d (fun tp => B_ud3 Pi A BadSeed tp (realUd3Chal Pi tp))) +
             (mass d (fun tp => let res := B_pre_exec Pi tp.P (fun u => (tp.uc u).forsSk) (realSmPreChal Pi tp.P tp.uc) (realSmPreW0Zero Pi tp.P tp.uc) (idealPrfMsgOracle tp) A; GameSmPreWin Pi tp.P tp.uc BadSeed res.2.1 res.2.2.1 res.2.2.2) +
              (mass d (fun tp => let yF := fun u => forsLeafHashesOf Pi (tp.P u) (tp.uc u).forsSk; let res := B_opre_run Pi tp.P yF tp.uc (fun u => (tp.uc u).forsSk) (idealPrfMsgOracle tp) A; GameSmOpreWin Pi tp.P yF BadSeed res.1.2 res.2.1 res.2.2.1 res.2.2.2) +
               mass d (fun tp => let res := B_itsr_run Pi tp.P tp.uc (idealPrfMsgOracle tp) A; GameItsr1StageWin Pi tp.P res.1.2 res.2.1 res.2.2.2.rand res.2.2.1))))))))) := by
    simp only [hnatAbs] at hmain
    have hreassoc : ∀ a b c e f g h i j k : Nat,
        a + b + c + e + f + g + h + i + j + k = a + (b + (c + (e + (f + (g + (h + (i + (j + k)))))))) := by omega
    rw [← hreassoc]; exact hmain
  have hle_same : ProbQ.le (probOf d hD (fun tp => MuSufWin Pi (fun u => (tp.P u, keyGenTopG0 Pi (tp.P u) (Pi.prfWots (tp.skSeed u)))) (execG0Lazy Pi tp A)))
      ⟨mass d (fun tp => BadSeed tp.P) +
       ((if mass d (fun tp => B_prfS Pi A tp (realPrfSOracle Pi tp)) ≥ mass d (fun tp => B_prfS Pi A tp (idealPrfSOracle tp))
         then mass d (fun tp => B_prfS Pi A tp (realPrfSOracle Pi tp)) - mass d (fun tp => B_prfS Pi A tp (idealPrfSOracle tp))
         else mass d (fun tp => B_prfS Pi A tp (idealPrfSOracle tp)) - mass d (fun tp => B_prfS Pi A tp (realPrfSOracle Pi tp))) +
        ((if mass d (fun tp => B_prfMsg Pi A tp (realPrfMsgOracle Pi tp)) ≥ mass d (fun tp => B_prfMsg Pi A tp (idealPrfMsgOracle tp))
          then mass d (fun tp => B_prfMsg Pi A tp (realPrfMsgOracle Pi tp)) - mass d (fun tp => B_prfMsg Pi A tp (idealPrfMsgOracle tp))
          else mass d (fun tp => B_prfMsg Pi A tp (idealPrfMsgOracle tp)) - mass d (fun tp => B_prfMsg Pi A tp (realPrfMsgOracle Pi tp))) +
         (mass d (fun tp => GameSmTcrWin Pi tp A BadSeed) +
          ((if mass d (fun tp => B_ud1 Pi A BadSeed tp (realUd1Chal Pi tp)) ≥ mass d (fun tp => B_ud1 Pi A BadSeed tp (idealUd1Chal tp))
            then mass d (fun tp => B_ud1 Pi A BadSeed tp (realUd1Chal Pi tp)) - mass d (fun tp => B_ud1 Pi A BadSeed tp (idealUd1Chal tp))
            else mass d (fun tp => B_ud1 Pi A BadSeed tp (idealUd1Chal tp)) - mass d (fun tp => B_ud1 Pi A BadSeed tp (realUd1Chal Pi tp))) +
           ((if mass d (fun tp => B_ud2 Pi A BadSeed tp (realUd2Chal Pi tp)) ≥ mass d (fun tp => B_ud2 Pi A BadSeed tp (idealUd2Chal tp))
             then mass d (fun tp => B_ud2 Pi A BadSeed tp (realUd2Chal Pi tp)) - mass d (fun tp => B_ud2 Pi A BadSeed tp (idealUd2Chal tp))
             else mass d (fun tp => B_ud2 Pi A BadSeed tp (idealUd2Chal tp)) - mass d (fun tp => B_ud2 Pi A BadSeed tp (realUd2Chal Pi tp))) +
            ((if mass d (fun tp => B_ud3 Pi A BadSeed tp (realUd3Chal Pi tp)) ≥ mass d (fun tp => B_ud3 Pi A BadSeed tp (idealUd3Chal tp))
              then mass d (fun tp => B_ud3 Pi A BadSeed tp (realUd3Chal Pi tp)) - mass d (fun tp => B_ud3 Pi A BadSeed tp (idealUd3Chal tp))
              else mass d (fun tp => B_ud3 Pi A BadSeed tp (idealUd3Chal tp)) - mass d (fun tp => B_ud3 Pi A BadSeed tp (realUd3Chal Pi tp))) +
             (mass d (fun tp => let res := B_pre_exec Pi tp.P (fun u => (tp.uc u).forsSk) (realSmPreChal Pi tp.P tp.uc) (realSmPreW0Zero Pi tp.P tp.uc) (idealPrfMsgOracle tp) A; GameSmPreWin Pi tp.P tp.uc BadSeed res.2.1 res.2.2.1 res.2.2.2) +
              (mass d (fun tp => let yF := fun u => forsLeafHashesOf Pi (tp.P u) (tp.uc u).forsSk; let res := B_opre_run Pi tp.P yF tp.uc (fun u => (tp.uc u).forsSk) (idealPrfMsgOracle tp) A; GameSmOpreWin Pi tp.P yF BadSeed res.1.2 res.2.1 res.2.2.1 res.2.2.2) +
               mass d (fun tp => let res := B_itsr_run Pi tp.P tp.uc (idealPrfMsgOracle tp) A; GameItsr1StageWin Pi tp.P res.1.2 res.2.1 res.2.2.2.rand res.2.2.1))))))))),
       totalW d, hD⟩ := by
    unfold ProbQ.le probOf
    exact Nat.mul_le_mul_right (totalW d) hmain2
  -- Lift each same-denominator term via the 16 `ProbEq` theorems.
  have hEqTrans : ∀ {x y z : ProbQ}, ProbQ.eq x y → ProbQ.eq y z → ProbQ.eq x z := by
    intro x y z hxy hyz; unfold ProbQ.eq at hxy hyz ⊢
    have hm : x.num * z.den * y.den = z.num * x.den * y.den := by
      calc x.num * z.den * y.den = (x.num * y.den) * z.den := by rw [Nat.mul_right_comm]
        _ = (y.num * x.den) * z.den := by rw [hxy]
        _ = (y.num * z.den) * x.den := by rw [Nat.mul_right_comm]
        _ = (z.num * y.den) * x.den := by rw [hyz]
        _ = z.num * x.den * y.den := by rw [Nat.mul_right_comm]
    exact Nat.eq_of_mul_eq_mul_right y.pos hm
  have hQ : ∀ {α β : Type} {d1 : FinDist α} {d2 : FinDist β} {P1 : α → Prop} {P2 : β → Prop}
      (h1 : 0 < totalW d1) (h2 : 0 < totalW d2), ProbEq d1 P1 d2 P2 → ProbQ.eq (probOf d1 h1 P1) (probOf d2 h2 P2) :=
    fun _ _ h => h
  have hposG0  : 0 < totalW (distExpG0 D) := totalW_prod_pos D.posSkSeed (totalW_prod_pos D.posP D.posOpt)
  have hposG1  : 0 < totalW (distExpG1 D) := totalW_prod_pos D.posP (totalW_prod_pos D.posSkPrf (totalW_prod_pos D.posForsSk (totalW_prod_pos D.posWotsSk D.posOpt)))
  have hposG20 : 0 < totalW (distExpPrfMsgIdeal D) := totalW_prod_pos D.posP (totalW_prod_pos D.posForsSk (totalW_prod_pos D.posWotsSk (pos_tail2 D)))
  have hposTcr : 0 < totalW (distExpSmTcr D) := totalW_prod_pos (totalW_prod_pos D.posForsSk (totalW_prod_pos D.posWotsSk (pos_tail2 D))) D.posP
  have hposG21 : 0 < totalW (distExpUd1Ideal D) := totalW_prod_pos D.posP (totalW_prod_pos D.posForsSk (totalW_prod_pos D.posWotsSk (totalW_prod_pos D.posZ1 (pos_tail2 D))))
  have hposG22 : 0 < totalW (distExpUd2Ideal D) := totalW_prod_pos D.posP (totalW_prod_pos D.posForsSk (totalW_prod_pos D.posWotsSk (totalW_prod_pos D.posZ1 (totalW_prod_pos D.posZ2 (pos_tail2 D)))))
  have hposG3  : 0 < totalW (distExpG3 D) := totalW_prod_pos D.posP (pos_tail7 D)
  have hL : ProbQ.eq pG0 (probOf d hD (fun tp => MuSufWin Pi (fun u => (tp.P u, keyGenTopG0 Pi (tp.P u) (Pi.prfWots (tp.skSeed u)))) (execG0Lazy Pi tp A))) :=
    (hQ hD hposG0 (expG0Lazy_probEq_prod Pi D A)).symm
  have hR_pre_opre_itsr := hEqTrans (ProbQ.add_same_den hD).symm
    (ProbQ.add_eq_congr (hQ hD hposG3 (expSmPre_probEq_prod Pi D A BadSeed))
      (hEqTrans (ProbQ.add_same_den hD).symm
        (ProbQ.add_eq_congr (hQ hD hposG3 (expSmOpre_probEq_prod Pi D A BadSeed)) (hQ hD hposG3 (expItsr_probEq_prod Pi D A)))))
  have hR_ud3 := hEqTrans (ProbQ.add_same_den hD).symm
    (ProbQ.add_eq_congr
      (hEqTrans (ProbQ.absDiff_same_den hD).symm (ProbQ.absDiff_eq_congr (hQ hD hposG22 (expUd3Real_probEq_prod Pi D A BadSeed)) (hQ hD hposG3 (expUd3Ideal_probEq_prod Pi D A BadSeed))))
      hR_pre_opre_itsr)
  have hR_ud2 := hEqTrans (ProbQ.add_same_den hD).symm
    (ProbQ.add_eq_congr
      (hEqTrans (ProbQ.absDiff_same_den hD).symm (ProbQ.absDiff_eq_congr (hQ hD hposG21 (expUd2Real_probEq_prod Pi D A BadSeed)) (hQ hD hposG22 (expUd2Ideal_probEq_prod Pi D A BadSeed))))
      hR_ud3)
  have hR_ud1 := hEqTrans (ProbQ.add_same_den hD).symm
    (ProbQ.add_eq_congr
      (hEqTrans (ProbQ.absDiff_same_den hD).symm (ProbQ.absDiff_eq_congr (hQ hD hposG20 (expUd1Real_probEq_prod Pi D A BadSeed)) (hQ hD hposG21 (expUd1Ideal_probEq_prod Pi D A BadSeed))))
      hR_ud2)
  have hR_tcr := hEqTrans (ProbQ.add_same_den hD).symm
    (ProbQ.add_eq_congr (hQ hD hposTcr (expSmTcr_probEq_prod Pi D A BadSeed)) hR_ud1)
  have hR_prfM := hEqTrans (ProbQ.add_same_den hD).symm
    (ProbQ.add_eq_congr
      (hEqTrans (ProbQ.absDiff_same_den hD).symm (ProbQ.absDiff_eq_congr (hQ hD hposG1 (expPrfMsgReal_probEq_prod Pi D A)) (hQ hD hposG20 (expPrfMsgIdeal_probEq_prod Pi D A))))
      hR_tcr)
  have hR_prfS := hEqTrans (ProbQ.add_same_den hD).symm
    (ProbQ.add_eq_congr
      (hEqTrans (ProbQ.absDiff_same_den hD).symm (ProbQ.absDiff_eq_congr (hQ hD hposG0 (expPrfSReal_probEq_prod Pi D A)) (hQ hD hposG1 (expG1_probEq_prod Pi D A))))
      hR_prfM)
  have hR := hEqTrans (ProbQ.add_same_den hD).symm
    (ProbQ.add_eq_congr (hQ hD D.posP (expBadSeed_probEq_prod D BadSeed)) hR_prfS)
  exact ProbQ.le_of_eq_left hL (ProbQ.le_of_eq_right hR hle_same)

/-! =========================================================================
    PART III (`M28`): Elementary Proof of Multinomial Negative Association
    (Joag-Dev & Proschan 1983, `JP83`, eq. `mu_na`) + Exact Binomial MGF +
    FORS cutoff and Markov tail decomposition
    ========================================================================= -/

/-- State vector of bin counts for `B` bins. -/
abbrev BinVec (B : Nat) := Fin B → Nat

def vecZero (B : Nat) : BinVec B := fun _ => 0
def unitVec {B : Nat} (j : Fin B) : BinVec B := fun i => if i = j then 1 else 0
def vecAdd {B : Nat} (x y : BinVec B) : BinVec B := fun i => x i + y i
def vecLe {B : Nat} (x y : BinVec B) : Prop := ∀ i : Fin B, x i ≤ y i

def IsMono {B : Nat} (f : BinVec B → Nat) : Prop :=
  ∀ x y, vecLe x y → f x ≤ f y

def DependsOn {B : Nat} (S : Fin B → Prop) (f : BinVec B → Nat) : Prop :=
  ∀ x y, (∀ i, S i → x i = y i) → f x = f y

def DisjSub {B : Nat} (A C : Fin B → Prop) : Prop :=
  ∀ i, ¬(A i ∧ C i)

/-- **Negative Association (`JP83` Definition 2.1)** on a finite discrete distribution over `BinVec B`:
for every pair of disjoint coordinate sets `A, C` and monotone functions `f, g : BinVec B → Nat`
depending only on `A` and `C` respectively, `E[f(X) g(X)] ≤ E[f(X)] E[g(X)]` (written cross-multiplied
by `totalW d` so all arithmetic is exact in `Nat`). -/
def IsNegAssoc {B : Nat} (d : FinDist (BinVec B)) : Prop :=
  ∀ (A C : Fin B → Prop), DisjSub A C →
  ∀ (f g : BinVec B → Nat), IsMono f → IsMono g → DependsOn A f → DependsOn C g →
    expNat d (fun x => f x * g x) * totalW d ≤ expNat d f * expNat d g

theorem expNat_prod {α β : Type} (d1 : FinDist α) (d2 : FinDist β) (f : α × β → Nat) :
    expNat (dProd d1 d2) f = expNat d1 (fun a => expNat d2 (fun b => f (a, b))) := by
  induction d1 with
  | nil => rfl
  | cons p rest ih =>
    unfold dProd dBind
    change expNat (dScale p.1 (dMap d2 (fun b => (p.2, b))) ++ dProd rest d2) f =
      p.1 * expNat d2 (fun b => f (p.2, b)) + expNat rest (fun a => expNat d2 (fun b => f (a, b)))
    rw [expNat_append, expNat_scale, expNat_map, ih]

theorem totalW_dMap {α β : Type} (d : FinDist α) (f : α → β) : totalW (dMap d f) = totalW d := by
  induction d with
  | nil => rfl
  | cons p rest ih =>
    change p.1 + totalW (dMap rest f) = p.1 + totalW rest
    rw [ih]

/-- **Lemma (`JP83` Zero-One Lemma, `oneBall_negAssoc`):**
A single ball thrown into `B` bins according to ANY categorical distribution `p : FinDist (Fin B)`
is negatively associated. The key identity is `df * dg = 0`. -/
theorem oneBall_negAssoc {B : Nat} (p : FinDist (Fin B)) :
    IsNegAssoc (dMap p unitVec) := by
  intro A C hDisj f g hf hg hA hC
  let f0 := f (vecZero B)
  let g0 := g (vecZero B)
  let df : Fin B → Nat := fun j => f (unitVec j) - f0
  let dg : Fin B → Nat := fun j => g (unitVec j) - g0
  have hf_le : ∀ j, f0 ≤ f (unitVec j) := fun j => hf (vecZero B) (unitVec j) (fun _ => Nat.zero_le _)
  have hg_le : ∀ j, g0 ≤ g (unitVec j) := fun j => hg (vecZero B) (unitVec j) (fun _ => Nat.zero_le _)
  have hf_eq : ∀ j, f (unitVec j) = f0 + df j := fun j => by dsimp only [df]; have := hf_le j; omega
  have hg_eq : ∀ j, g (unitVec j) = g0 + dg j := fun j => by dsimp only [dg]; have := hg_le j; omega
  have hprod0 : ∀ j : Fin B, df j * dg j = 0 := by
    intro j
    by_cases hAj : A j
    · have hCj : ¬ C j := fun h => hDisj j ⟨hAj, h⟩
      have hgj : g (unitVec j) = g0 := hC (unitVec j) (vecZero B) (fun i hCi => by
        have hne : i ≠ j := fun heq => hCj (heq ▸ hCi)
        simp [unitVec, vecZero, hne])
      have hdg0 : dg j = 0 := by dsimp only [dg]; omega
      rw [hdg0, Nat.mul_zero]
    · have hfj : f (unitVec j) = f0 := hA (unitVec j) (vecZero B) (fun i hAi => by
        have hne : i ≠ j := fun heq => hAj (heq ▸ hAi)
        simp [unitVec, vecZero, hne])
      have hdf0 : df j = 0 := by dsimp only [df]; omega
      rw [hdf0, Nat.zero_mul]
  have hfg_eq : ∀ j, f (unitVec j) * g (unitVec j) = f0 * g0 + f0 * dg j + g0 * df j := by
    intro j
    rw [hf_eq j, hg_eq j]
    calc (f0 + df j) * (g0 + dg j)
        = f0 * g0 + f0 * dg j + df j * g0 + df j * dg j := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      _ = f0 * g0 + f0 * dg j + g0 * df j := by
          rw [hprod0 j, Nat.add_zero, Nat.mul_comm (df j) g0]
  rw [totalW_dMap, expNat_map, expNat_map, expNat_map]
  rw [expNat_congr p _ _ hfg_eq, expNat_congr p _ _ hf_eq, expNat_congr p _ _ hg_eq]
  rw [expNat_add, expNat_add, expNat_add, expNat_add]
  rw [expNat_const, expNat_const, expNat_const]
  rw [expNat_mul_const_left, expNat_mul_const_left]
  have halg : ∀ Z Ef Eg : Nat,
      (Z * (f0 * g0) + f0 * Eg + g0 * Ef) * Z ≤ (Z * f0 + Ef) * (Z * g0 + Eg) := by
    intro Z Ef Eg
    have hL : (Z * (f0 * g0) + f0 * Eg + g0 * Ef) * Z =
        Z * Z * f0 * g0 + f0 * Z * Eg + g0 * Z * Ef := by
      rw [Nat.add_mul, Nat.add_mul]
      have h1 : Z * (f0 * g0) * Z = Z * Z * f0 * g0 := by
        rw [Nat.mul_right_comm, ← Nat.mul_assoc]
      have h2 : f0 * Eg * Z = f0 * Z * Eg := by rw [Nat.mul_assoc, Nat.mul_comm Eg Z, ← Nat.mul_assoc]
      have h3 : g0 * Ef * Z = g0 * Z * Ef := by rw [Nat.mul_assoc, Nat.mul_comm Ef Z, ← Nat.mul_assoc]
      rw [h1, h2, h3]
    have hR : (Z * f0 + Ef) * (Z * g0 + Eg) =
        Z * Z * f0 * g0 + f0 * Z * Eg + g0 * Z * Ef + Ef * Eg := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have h1 : Z * f0 * (Z * g0) = Z * Z * f0 * g0 := by
        rw [Nat.mul_mul_mul_comm, ← Nat.mul_assoc]
      have h2 : Z * f0 * Eg = f0 * Z * Eg := by rw [Nat.mul_comm Z f0]
      have h3 : Ef * (Z * g0) = g0 * Z * Ef := by rw [Nat.mul_comm Ef, Nat.mul_comm Z g0]
      rw [h1, h2, h3]; omega
    rw [hL, hR]; exact Nat.le_add_right _ _
  exact halg (totalW p) (expNat p df) (expNat p dg)

/-- Distribution of the coordinatewise sum of two independent random vectors. -/
def dVecAdd {B : Nat} (d1 d2 : FinDist (BinVec B)) : FinDist (BinVec B) :=
  dMap (dProd d1 d2) (fun xy => vecAdd xy.1 xy.2)

/-- **Theorem (`JP83` Property P7, `negAssoc_indep_add`):**
Negative association is closed under independent coordinatewise sums. -/
theorem negAssoc_indep_add {B : Nat} (d1 d2 : FinDist (BinVec B))
    (h1 : IsNegAssoc d1) (h2 : IsNegAssoc d2) :
    IsNegAssoc (dVecAdd d1 d2) := by
  intro A C hDisj f g hf hg hA hC
  unfold dVecAdd
  rw [totalW_dMap, totalW_prod, expNat_map, expNat_map, expNat_map]
  rw [expNat_prod, expNat_prod, expNat_prod]
  let F : BinVec B → Nat := fun x => expNat d2 (fun y => f (vecAdd x y))
  let G : BinVec B → Nat := fun x => expNat d2 (fun y => g (vecAdd x y))
  have hinner : ∀ x : BinVec B,
      expNat d2 (fun y => f (vecAdd x y) * g (vecAdd x y)) * totalW d2 ≤ F x * G x := by
    intro x
    apply h2 A C hDisj (fun y => f (vecAdd x y)) (fun y => g (vecAdd x y))
    · intro y1 y2 hle; exact hf _ _ (fun i => Nat.add_le_add_left (hle i) (x i))
    · intro y1 y2 hle; exact hg _ _ (fun i => Nat.add_le_add_left (hle i) (x i))
    · intro y1 y2 heq; exact hA _ _ (fun i hAi => by simp [vecAdd, heq i hAi])
    · intro y1 y2 heq; exact hC _ _ (fun i hCi => by simp [vecAdd, heq i hCi])
  have hF_mono : IsMono F := fun x1 x2 hle =>
    expNat_mono d2 _ _ (fun y => hf _ _ (fun i => Nat.add_le_add_right (hle i) (y i)))
  have hG_mono : IsMono G := fun x1 x2 hle =>
    expNat_mono d2 _ _ (fun y => hg _ _ (fun i => Nat.add_le_add_right (hle i) (y i)))
  have hF_dep : DependsOn A F := fun x1 x2 heq =>
    expNat_congr d2 _ _ (fun y => hA _ _ (fun i hAi => by simp [vecAdd, heq i hAi]))
  have hG_dep : DependsOn C G := fun x1 x2 heq =>
    expNat_congr d2 _ _ (fun y => hC _ _ (fun i hCi => by simp [vecAdd, heq i hCi]))
  have houter : expNat d1 (fun x => F x * G x) * totalW d1 ≤ expNat d1 F * expNat d1 G :=
    h1 A C hDisj F G hF_mono hG_mono hF_dep hG_dep
  calc expNat d1 (fun x => expNat d2 (fun y => f (vecAdd x y) * g (vecAdd x y))) * (totalW d1 * totalW d2)
      = (expNat d1 (fun x => expNat d2 (fun y => f (vecAdd x y) * g (vecAdd x y))) * totalW d2) * totalW d1 := by
        rw [Nat.mul_comm (totalW d1) (totalW d2), ← Nat.mul_assoc]
    _ = expNat d1 (fun x => expNat d2 (fun y => f (vecAdd x y) * g (vecAdd x y)) * totalW d2) * totalW d1 := by
        rw [← expNat_mul_const_right]
    _ ≤ expNat d1 (fun x => F x * G x) * totalW d1 :=
        Nat.mul_le_mul_right (totalW d1) (expNat_mono d1 _ _ hinner)
    _ ≤ expNat d1 F * expNat d1 G := houter

/-- The exact Multinomial distribution: `q` independent balls thrown according to `p : FinDist (Fin B)`. -/
def multinomialDist {B : Nat} (p : FinDist (Fin B)) : Nat → FinDist (BinVec B)
  | 0 => dPure (vecZero B)
  | q + 1 => dVecAdd (multinomialDist p q) (dMap p unitVec)

theorem totalW_multinomialDist {B : Nat} (p : FinDist (Fin B)) (q : Nat) :
    totalW (multinomialDist p q) = (totalW p) ^ q := by
  induction q with
  | zero => simp [multinomialDist, dPure, totalW]
  | succ q ih =>
    simp [multinomialDist, dVecAdd, totalW_dMap, totalW_prod, ih, Nat.pow_succ]

/-- **Theorem (`JP83` Theorem 2.11, `multinomial_negAssoc`):**
For EVERY bin count `B`, EVERY ball count `q`, and EVERY categorical distribution `p`,
the multinomial occupancy vector `(O_0, ..., O_{B-1})` is negatively associated. -/
theorem multinomial_negAssoc {B : Nat} (p : FinDist (Fin B)) (q : Nat) :
    IsNegAssoc (multinomialDist p q) := by
  induction q with
  | zero =>
    intro A C _ f g _ _ _ _
    simp [multinomialDist, dPure, expNat, totalW]
  | succ q ih =>
    exact negAssoc_indep_add (multinomialDist p q) (dMap p unitVec) ih (oneBall_negAssoc p)

/-- Product of `f 0 * f 1 * ... * f (m - 1)` for `m ≤ B`. -/
def finProd {B : Nat} : (m : Nat) → m ≤ B → (Fin B → Nat) → Nat
  | 0, _, _ => 1
  | m + 1, hm, f => finProd m (Nat.le_of_succ_le hm) f * f ⟨m, hm⟩

/-- **Theorem (`negAssoc_prod_le`, `JP83` Product Expectation Inequality):**
For ANY Negatively Associated distribution `d` and ANY coordinatewise nondecreasing functions
`h : Fin B → Nat → Nat`, `E[∏_{j < m} h_j(O_j)] ≤ ∏_{j < m} E[h_j(O_j)]` (exact in `Nat`). -/
theorem negAssoc_prod_le {B : Nat} (d : FinDist (BinVec B)) (hNA : IsNegAssoc d)
    (h : Fin B → Nat → Nat) (hmono : ∀ j a b, a ≤ b → h j a ≤ h j b) :
    ∀ (m : Nat) (hm : m ≤ B),
      expNat d (fun x => finProd m hm (fun j => h j (x j))) * (totalW d) ^ m ≤
        totalW d * finProd m hm (fun j => expNat d (fun x => h j (x j))) := by
  intro m
  induction m with
  | zero =>
    intro hm
    simp [finProd, expNat_const]
  | succ m ih =>
    intro hm
    have hm' : m ≤ B := Nat.le_of_succ_le hm
    let f : BinVec B → Nat := fun x => finProd m hm' (fun j => h j (x j))
    let g : BinVec B → Nat := fun x => h ⟨m, hm⟩ (x ⟨m, hm⟩)
    have hf_mono : IsMono f := by
      have hgen : ∀ (k : Nat) (hk : k ≤ B), IsMono (fun x => finProd k hk (fun j => h j (x j))) := by
        intro k
        induction k with
        | zero => intro _ _ _ _; exact Nat.le_refl 1
        | succ k ihk =>
          intro hk x y hle
          exact Nat.mul_le_mul (ihk (Nat.le_of_succ_le hk) x y hle) (hmono ⟨k, hk⟩ _ _ (hle ⟨k, hk⟩))
      exact hgen m hm'
    have hf_dep : DependsOn (fun i : Fin B => i.val < m) f := by
      have hgen : ∀ (k : Nat) (hk : k ≤ B), DependsOn (fun i : Fin B => i.val < k) (fun x => finProd k hk (fun j => h j (x j))) := by
        intro k
        induction k with
        | zero => intro _ _ _ _; rfl
        | succ k ihk =>
          intro hk x y heq
          dsimp only [finProd]
          have hsub := ihk (Nat.le_of_succ_le hk) x y (fun i hi => heq i (Nat.lt_succ_of_lt hi))
          dsimp only at hsub
          rw [hsub, heq ⟨k, hk⟩ (Nat.lt_succ_self k)]
      exact hgen m hm'
    have hg_mono : IsMono g := fun x y hle => hmono ⟨m, hm⟩ _ _ (hle ⟨m, hm⟩)
    have hg_dep : DependsOn (fun i : Fin B => i.val = m) g := fun x y heq => by
      dsimp only [g]; rw [heq ⟨m, hm⟩ rfl]
    have hdisj : DisjSub (fun i : Fin B => i.val < m) (fun i : Fin B => i.val = m) :=
      fun i ⟨h1, h2⟩ => by omega
    have hstep := hNA _ _ hdisj f g hf_mono hg_mono hf_dep hg_dep
    have hIH := ih hm'
    dsimp only [finProd]
    rw [Nat.pow_succ]
    calc expNat d (fun x => f x * g x) * ((totalW d) ^ m * totalW d)
        = (expNat d (fun x => f x * g x) * totalW d) * (totalW d) ^ m := by
          rw [Nat.mul_comm ((totalW d) ^ m) (totalW d), ← Nat.mul_assoc]
      _ ≤ (expNat d f * expNat d g) * (totalW d) ^ m := Nat.mul_le_mul_right _ hstep
      _ = (expNat d f * (totalW d) ^ m) * expNat d g := by rw [Nat.mul_right_comm]
      _ ≤ (totalW d * finProd m hm' (fun j => expNat d (fun x => h j (x j)))) * expNat d g :=
          Nat.mul_le_mul_right _ hIH
      _ = totalW d * (finProd m hm' (fun j => expNat d (fun x => h j (x j))) * expNat d g) :=
          Nat.mul_assoc _ _ _

/-- **Exact Coordinate Binomial MGF Identity (`multinomial_coord_mgf_eq`):**
For ANY single bin `j`, `expNat (multinomialDist p q) (fun x => b ^ (x j)) = (b * mass p (· = j) + mass p (· ≠ j)) ^ q`. -/
theorem multinomial_coord_mgf_eq {B : Nat} (p : FinDist (Fin B)) (j : Fin B) (b q : Nat) :
    expNat (multinomialDist p q) (fun x => b ^ (x j)) =
      (b * mass p (fun i => i = j) + mass p (fun i => i ≠ j)) ^ q := by
  have h1 : expNat p (fun i => b ^ (unitVec i j)) =
      b * mass p (fun i => i = j) + mass p (fun i => i ≠ j) := by
    induction p with
    | nil => simp [expNat, mass]
    | cons r rest ih =>
      rw [expNat_cons, mass_cons, mass_cons, ih]
      by_cases hij : r.2 = j
      · have hu : unitVec r.2 j = 1 := by simp [unitVec, hij]
        rw [hu, Nat.pow_one]
        simp only [hij, ne_eq, not_true_eq_false, ↓reduceIte]
        rw [Nat.mul_add, Nat.mul_comm b r.1]; omega
      · have hu : unitVec r.2 j = 0 := by
          have : j ≠ r.2 := fun h => hij h.symm
          simp [unitVec, this]
        rw [hu, Nat.pow_zero, Nat.mul_one]
        simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte]
        rw [Nat.mul_add]; omega
  induction q with
  | zero => simp [multinomialDist, dPure, expNat, vecZero]
  | succ q ih =>
    unfold multinomialDist dVecAdd
    rw [expNat_map, expNat_prod]
    have hsplit : ∀ x : BinVec B,
        expNat (dMap p unitVec) (fun y => b ^ (vecAdd x y j)) =
        b ^ (x j) * (b * mass p (fun i => i = j) + mass p (fun i => i ≠ j)) := by
      intro x
      rw [expNat_map]
      have hc : ∀ i : Fin B, b ^ (vecAdd x (unitVec i) j) = b ^ (x j) * b ^ (unitVec i j) :=
        fun i => by simp [vecAdd, Nat.pow_add]
      rw [expNat_congr p _ _ hc, expNat_mul_const_left, h1]
    rw [expNat_congr (multinomialDist p q) _ _ hsplit, expNat_mul_const_right, ih, Nat.pow_succ]

/-- **Headline `eq:mu_na` Joint Product MGF Bound (`multinomial_joint_mgf_bound`):**
Combining `multinomial_negAssoc`, `negAssoc_prod_le`, and `multinomial_coord_mgf_eq` gives the
a product-of-binomial MGF bound for any `m ≤ B` bins. -/
theorem multinomial_joint_mgf_bound {B : Nat} (p : FinDist (Fin B)) (q b : Nat) (hb : 1 ≤ b)
    (m : Nat) (hm : m ≤ B) :
    expNat (multinomialDist p q) (fun x => finProd m hm (fun j => b ^ (x j))) * ((totalW p) ^ q) ^ m ≤
      (totalW p) ^ q * finProd m hm (fun j => (b * mass p (fun i => i = j) + mass p (fun i => i ≠ j)) ^ q) := by
  have hmono : ∀ (_ : Fin B) (u v : Nat), u ≤ v → b ^ u ≤ b ^ v :=
    fun _ u v huv => Nat.pow_le_pow_right hb huv
  have hna := negAssoc_prod_le (multinomialDist p q) (multinomial_negAssoc p q) (fun _ r => b ^ r) hmono m hm
  rw [totalW_multinomialDist] at hna
  have hprod : finProd m hm (fun j => expNat (multinomialDist p q) (fun x => b ^ (x j))) =
      finProd m hm (fun j => (b * mass p (fun i => i = j) + mass p (fun i => i ≠ j)) ^ q) := by
    clear hna
    induction m with
    | zero => rfl
    | succ k ihk =>
      dsimp only [finProd]
      rw [ihk (Nat.le_of_succ_le hm), multinomial_coord_mgf_eq]
  rw [hprod] at hna
  exact hna

/-- **Exact Cutoff + Tail Decomposition (`fors_cutoff_split`):**
For any monotone bounded payoff `w : Nat → Nat` (`w r ≤ W`), `E[w(R)] ≤ w(c) + W · Pr[R > c]`. -/
theorem fors_cutoff_split {α : Type} (d : FinDist α) (r : α → Nat) (w : Nat → Nat) (c W : Nat)
    (hmono : ∀ u v, u ≤ v → w u ≤ w v) (hcap : ∀ u, w u ≤ W) :
    expNat d (fun a => w (r a)) ≤ w c * totalW d + W * mass d (fun a => c < r a) := by
  induction d with
  | nil => simp [expNat, totalW, mass]
  | cons p rest ih =>
    rw [expNat_cons, totalW_cons, mass_cons]
    by_cases hgt : c < r p.2
    · simp only [hgt, ↓reduceIte]
      have h1 : p.1 * w (r p.2) ≤ p.1 * W := Nat.mul_le_mul_left p.1 (hcap (r p.2))
      have h2 : p.1 * W = W * p.1 := Nat.mul_comm p.1 W
      rw [Nat.mul_add, Nat.mul_add]; omega
    · simp only [hgt, ↓reduceIte, Nat.zero_add]
      have hle : r p.2 ≤ c := Nat.le_of_not_lt hgt
      have h1 : p.1 * w (r p.2) ≤ p.1 * w c := Nat.mul_le_mul_left p.1 (hmono _ _ hle)
      have h2 : p.1 * w c = w c * p.1 := Nat.mul_comm p.1 (w c)
      rw [Nat.mul_add]; omega

/-- **Exact Exponential Markov / Chernoff Tail Bound (`markov_pow_tail`):**
For ANY integer base `b ≥ 1` and threshold `c`, `b^c · mass d (c ≤ r) ≤ expNat d (b ^ r)`. -/
theorem markov_pow_tail {α : Type} (d : FinDist α) (r : α → Nat) (b c : Nat) (hb : 1 ≤ b) :
    b ^ c * mass d (fun a => c ≤ r a) ≤ expNat d (fun a => b ^ (r a)) := by
  induction d with
  | nil => simp [mass, expNat]
  | cons p rest ih =>
    rw [mass_cons, expNat_cons]
    by_cases hge : c ≤ r p.2
    · simp only [hge, ↓reduceIte, Nat.mul_add]
      have hpow : b ^ c ≤ b ^ (r p.2) := Nat.pow_le_pow_right hb hge
      have h1 : b ^ c * p.1 ≤ p.1 * b ^ (r p.2) := by
        rw [Nat.mul_comm (b ^ c) p.1]; exact Nat.mul_le_mul_left p.1 hpow
      omega
    · simp only [hge, ↓reduceIte, Nat.zero_add]; omega

/-- **FORS Single-Tree `k`-fold Survival Product Bound (`multinomial_fors_survival_prod`):**
Because `1_{O_j ≥ c}` is coordinatewise nondecreasing, the joint probability that `m` distinct
trees all exceed cutoff `c` under `multinomialDist p q` is bounded by the product of marginals. -/
theorem multinomial_fors_survival_prod {B : Nat} (p : FinDist (Fin B)) (q c : Nat)
    (m : Nat) (hm : m ≤ B) :
    mass (multinomialDist p q) (fun x => ∀ j : Fin B, j.val < m → c ≤ x j) * ((totalW p) ^ q) ^ m ≤
      (totalW p) ^ q * finProd m hm (fun j => mass (multinomialDist p q) (fun x => c ≤ x j)) := by
  let ind : Fin B → Nat → Nat := fun _ r => if c ≤ r then 1 else 0
  have hmono : ∀ j u v, u ≤ v → ind j u ≤ ind j v := fun _ u v huv => by
    dsimp only [ind]
    by_cases h1 : c ≤ u
    · have h2 : c ≤ v := Nat.le_trans h1 huv
      simp [h1, h2]
    · simp [h1]
  have hna := negAssoc_prod_le (multinomialDist p q) (multinomial_negAssoc p q) ind hmono m hm
  rw [totalW_multinomialDist] at hna
  have hmass_ind : ∀ (d : FinDist (BinVec B)) (P : BinVec B → Prop),
      expNat d (fun x => @ite _ (P x) (Classical.propDecidable (P x)) 1 0) = mass d P := by
    intro d P
    induction d with
    | nil => rfl
    | cons r rest ih =>
      change r.1 * (@ite _ (P r.2) (Classical.propDecidable (P r.2)) 1 0) +
        expNat rest (fun x => @ite _ (P x) (Classical.propDecidable (P x)) 1 0) =
        (@ite _ (P r.2) (Classical.propDecidable (P r.2)) r.1 0) + mass rest P
      rw [ih]
      by_cases hP : P r.2 <;> simp [hP]
  have hprod_ind : ∀ (x : BinVec B) (k : Nat) (hk : k ≤ B),
      finProd k hk (fun j => ind j (x j)) =
      @ite _ (∀ j : Fin B, j.val < k → c ≤ x j) (Classical.propDecidable _) 1 0 := by
    intro x k
    induction k with
    | zero =>
      intro _
      simp only [finProd]
      split
      · rfl
      · rename_i h; exact absurd (fun j hj => absurd hj (Nat.not_lt_zero _)) h
    | succ k ihk =>
      intro hk
      dsimp only [finProd, ind]
      rw [ihk (Nat.le_of_succ_le hk)]
      by_cases h1 : ∀ j : Fin B, j.val < k → c ≤ x j
      · by_cases h2 : c ≤ x ⟨k, hk⟩
        · have hall : ∀ j : Fin B, j.val < k + 1 → c ≤ x j := fun j hj => by
            by_cases hlt : j.val < k
            · exact h1 j hlt
            · have hv : j.val = k := by omega
              have heq : j = ⟨k, hk⟩ := Fin.ext hv
              rw [heq]; exact h2
          simp only [h2, ↓reduceIte, Nat.mul_one]
          split <;> first | rfl | contradiction
        · have hnot : ¬ ∀ j : Fin B, j.val < k + 1 → c ≤ x j := fun hall => h2 (hall ⟨k, hk⟩ (Nat.lt_succ_self k))
          simp only [h2, ↓reduceIte, Nat.mul_zero]
          split <;> first | rfl | contradiction
      · have hnot : ¬ ∀ j : Fin B, j.val < k + 1 → c ≤ x j := fun hall => h1 (fun j hj => hall j (Nat.lt_succ_of_lt hj))
        split
        · contradiction
        · simp
  have hL : expNat (multinomialDist p q) (fun x => finProd m hm (fun j => ind j (x j))) =
      mass (multinomialDist p q) (fun x => ∀ j : Fin B, j.val < m → c ≤ x j) := by
    rw [expNat_congr _ _ _ (fun x => hprod_ind x m hm), hmass_ind]
  have hR : finProd m hm (fun j => expNat (multinomialDist p q) (fun x => ind j (x j))) =
      finProd m hm (fun j => mass (multinomialDist p q) (fun x => c ≤ x j)) := by
    have hgen : ∀ (k : Nat) (hk : k ≤ B),
        finProd k hk (fun j => expNat (multinomialDist p q) (fun x => ind j (x j))) =
        finProd k hk (fun j => mass (multinomialDist p q) (fun x => c ≤ x j)) := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ihk =>
        intro hk
        dsimp only [finProd]
        rw [ihk (Nat.le_of_succ_le hk)]
        have hj : expNat (multinomialDist p q) (fun x => ind ⟨k, hk⟩ (x ⟨k, hk⟩)) =
            mass (multinomialDist p q) (fun x => c ≤ x ⟨k, hk⟩) := by
          rw [← hmass_ind]
          exact expNat_congr _ _ _ (fun x => by dsimp only [ind]; by_cases h : c ≤ x ⟨k, hk⟩ <;> simp [h])
        rw [hj]
    exact hgen m hm
  rw [hL, hR] at hna
  exact hna

/-! =========================================================================
    PART IV (`M29`–`M32`): CNS, seed bounds, collision witnesses and counts
    ========================================================================= -/

/-! ### `M29` (Gap iv): Concrete 4-Slice `WOTS-MT` CNS Instantiation directly
    into `SlincsPrim` + Concrete Byte-Level Distributional Master Theorem -/

/-- Exact little-endian unsigned integer decoding of a byte list. -/
def bytesToNatLE : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * bytesToNatLE bs

theorem bytesToNatLE_lt : ∀ bs : List UInt8, bytesToNatLE bs < 256 ^ bs.length
  | [] => by simp [bytesToNatLE]
  | b :: bs => by
    simp only [bytesToNatLE, List.length_cons, Nat.pow_succ]
    have hb : b.toNat < 256 := b.toBitVec.isLt
    have ih := bytesToNatLE_lt bs
    have h1 : 256 * bytesToNatLE bs + 256 ≤ 256 * 256 ^ bs.length := by
      have : bytesToNatLE bs + 1 ≤ 256 ^ bs.length := ih
      have := Nat.mul_le_mul_left 256 this
      simpa [Nat.mul_add] using this
    rw [Nat.mul_comm (256 ^ bs.length) 256]
    omega

theorem bytesToNatLE_inj : ∀ {xs ys : List UInt8},
    xs.length = ys.length → bytesToNatLE xs = bytesToNatLE ys → xs = ys
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hlen, heq => by
    simp only [bytesToNatLE] at heq
    have hx : x.toNat < 256 := x.toBitVec.isLt
    have hy : y.toNat < 256 := y.toBitVec.isLt
    have hxy_nat : x.toNat = y.toNat := by omega
    have hxy : x = y := UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hxy_nat)
    have htl : bytesToNatLE xs = bytesToNatLE ys := by omega
    have hlen' : xs.length = ys.length := by simp at hlen; omega
    rw [hxy, bytesToNatLE_inj hlen' htl]
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen

/-- Decode a 16-byte (`Bytes 16`) digest to a 128-bit unsigned integer `< 2^128`. -/
def bytes16ToNat (b : Bytes 16) : Nat := bytesToNatLE b.val

theorem bytes16ToNat_lt (b : Bytes 16) : bytes16ToNat b < 2 ^ 128 := by
  have h := bytesToNatLE_lt b.val
  rw [b.property] at h
  have hpow : 256 ^ 16 = 2 ^ 128 := by decide
  rw [hpow] at h
  exact h

theorem bytes16ToNat_inj {a b : Bytes 16} (h : bytes16ToNat a = bytes16ToNat b) : a = b :=
  Subtype.ext (bytesToNatLE_inj (a.property.trans b.property.symm) h)

/-- Concrete 4-slice `WOTS-MT` CNS encoding directly on 16-byte digests (`Bytes 16`)
from `SlincsV2S1.wotsMtUnrank` with no `wotsVer_*` premises. -/
def wotsMtBytes (b : Bytes 16) : List Nat :=
  SlincsV2S1.wotsMtUnrank (bytes16ToNat b)

theorem wotsMtBytes_len (b : Bytes 16) : (wotsMtBytes b).length = 64 :=
  (SlincsV2S1.wotsMtUnrank_props (bytes16ToNat b)).1

theorem wotsMtBytes_lt (b : Bytes 16) (c : Fin 64) :
    (wotsMtBytes b)[c.val]'(by rw [wotsMtBytes_len]; exact c.isLt) < 5 := by
  have hmem : (wotsMtBytes b)[c.val]'(by rw [wotsMtBytes_len]; exact c.isLt) ∈ wotsMtBytes b :=
    List.getElem_mem _
  have hle := (SlincsV2S1.wotsMtUnrank_props (bytes16ToNat b)).2.1 _ hmem
  omega

theorem wotsMtBytes_sum (b : Bytes 16) : (wotsMtBytes b).sum = 89 :=
  (SlincsV2S1.wotsMtUnrank_props (bytes16ToNat b)).2.2.1

theorem wotsMtBytes_inj (a b : Bytes 16) (h : wotsMtBytes a = wotsMtBytes b) : a = b :=
  bytes16ToNat_inj (SlincsV2S1.wotsMtUnrank_injective _ _ (bytes16ToNat_lt a) (bytes16ToNat_lt b) h)

/-- Construct a concrete `SlincsPrim (Bytes 16) (Bytes 32) Msg Opt (Bytes 32)` with `wotsVerSteps`
instantiated directly to the verified 4-slice CNS map `SlincsV2S1.wotsMtUnrank`. -/
def mkConcreteCnsSlincsPrim {Msg Opt : Type}
    (prfSkPrf  : Bytes 32 → Bytes 32 → Bytes 32)
    (prfFors   : Bytes 32 → Nat → Fin 16 → Nat → Bytes 16)
    (prfWots   : Bytes 32 → Fin 3 → Nat → Nat → Fin 64 → Bytes 16)
    (prfMsg    : Bytes 32 → Opt → Msg → Bytes 32)
    (hMsg      : Bytes 32 → Bytes 32 → Msg → Nat × (Fin 16 → Nat))
    (hMsg_J_lt : ∀ P r m, (hMsg P r m).1 < 2 ^ 30)
    (hMsg_f_lt : ∀ P r m (i : Fin 16), (hMsg P r m).2 i < 2 ^ 11)
    (forsLeaf  : Bytes 32 → Nat → Nat → Nat → Bytes 16 → Bytes 16)
    (forsNode  : Bytes 32 → Nat → Nat → Nat → Nat → Bytes 16 → Bytes 16 → Bytes 16)
    (forsQuad  : Bytes 32 → Nat → Nat → Nat → Bytes 16 → Bytes 16 → Bytes 16 → Bytes 16 → Bytes 16)
    (wotsStep  : Bytes 32 → Nat → Nat → Nat → Nat → Nat → Bytes 16 → Bytes 16)
    (wotsQuad  : Bytes 32 → Nat → Nat → Nat → Nat → Nat → Bytes 16 → Bytes 16 → Bytes 16 → Bytes 16 → Bytes 16)
    (htNode    : Bytes 32 → Nat → Nat → Nat → Nat → Bytes 16 → Bytes 16 → Bytes 16) :
    SlincsPrim (Bytes 16) (Bytes 32) Msg Opt (Bytes 32) where
  defNode := bytesZero 16
  prfSkPrf := prfSkPrf
  prfFors := prfFors
  prfWots := prfWots
  prfMsg := prfMsg
  hMsg := hMsg
  hMsg_J_lt := hMsg_J_lt
  hMsg_fidx_lt := hMsg_f_lt
  wotsVerSteps := wotsMtBytes
  wotsVer_len := wotsMtBytes_len
  wotsVer_lt := wotsMtBytes_lt
  wotsVer_sum := wotsMtBytes_sum
  wotsVer_inj := wotsMtBytes_inj
  forsLeaf := forsLeaf
  forsNode := forsNode
  forsQuad := forsQuad
  wotsStep := wotsStep
  wotsQuad := wotsQuad
  htNode := htNode

/-- Standalone byte-level lazy `G_0` winning predicate over the 3-draw `distExpG0`. -/
def winExpG0Bytes {U : Nat} {Msg Opt : Type}
    (Pi : SlincsPrim (Bytes 16) (Bytes 32) Msg Opt (Bytes 32))
    (A_bytes : (Fin U → List UInt8) → OracleStrat (Fin U × Msg) (List UInt8) (Fin U × Msg × List UInt8))
    (x : (Fin U → Bytes 32) × (Fin U → Bytes 32) × (Nat → Opt)) : Prop :=
  let (skSeed, P, opt) := x
  let vkB : Fin U → List UInt8 := fun u =>
    concreteEncVK (P u, keyGenTopG0 Pi (P u) (Pi.prfWots (skSeed u)))
  let signB : Nat → (Fin U × Msg) → List UInt8 := fun s qm =>
    let r := Pi.prfMsg (Pi.prfSkPrf (skSeed qm.1) (P qm.1)) (opt s) qm.2
    concreteEncSig (signLazyG0 Pi (P qm.1) (Pi.prfFors (skSeed qm.1)) (Pi.prfWots (skSeed qm.1)) r qm.2)
  let exB := runOracle (logOracle signB) (0, []) (A_bytes vkB)
  verifyBytes Pi concreteDecVK concreteDecSig (vkB exB.2.1) exB.2.2.1 exB.2.2.2 ∧
  ∀ q ∈ userHistory exB.1.2 exB.2.1, ¬(q.1 = exB.2.2.1 ∧ q.2 = exB.2.2.2)

/-- **Full Byte-Level + Concrete 4-Slice CNS + Distributional `MU-SUF-CMA` Master Theorem (`M29`):**
Combines concrete 48 B VK / 6,656 B Sig byte wire codecs, concrete 4-slice `WOTS-MT` CNS
(`SlincsV2S1.wotsMtUnrank`), and product-sampling event probabilities. -/
theorem slincs128_concrete_cns_byte_dist_mu_suf_cma {U : Nat} {Msg Opt : Type}
    (prfSkPrf  : Bytes 32 → Bytes 32 → Bytes 32)
    (prfFors   : Bytes 32 → Nat → Fin 16 → Nat → Bytes 16)
    (prfWots   : Bytes 32 → Fin 3 → Nat → Nat → Fin 64 → Bytes 16)
    (prfMsg    : Bytes 32 → Opt → Msg → Bytes 32)
    (hMsg      : Bytes 32 → Bytes 32 → Msg → Nat × (Fin 16 → Nat))
    (hMsg_J_lt : ∀ P r m, (hMsg P r m).1 < 2 ^ 30)
    (hMsg_f_lt : ∀ P r m (i : Fin 16), (hMsg P r m).2 i < 2 ^ 11)
    (forsLeaf  : Bytes 32 → Nat → Nat → Nat → Bytes 16 → Bytes 16)
    (forsNode  : Bytes 32 → Nat → Nat → Nat → Nat → Bytes 16 → Bytes 16 → Bytes 16)
    (forsQuad  : Bytes 32 → Nat → Nat → Nat → Bytes 16 → Bytes 16 → Bytes 16 → Bytes 16 → Bytes 16)
    (wotsStep  : Bytes 32 → Nat → Nat → Nat → Nat → Nat → Bytes 16 → Bytes 16)
    (wotsQuad  : Bytes 32 → Nat → Nat → Nat → Nat → Nat → Bytes 16 → Bytes 16 → Bytes 16 → Bytes 16 → Bytes 16)
    (htNode    : Bytes 32 → Nat → Nat → Nat → Nat → Bytes 16 → Bytes 16 → Bytes 16)
    (D : MuCoinDists U (Bytes 16) (Bytes 32) Msg Opt (Bytes 32))
    (BadSeed : (Fin U → Bytes 32) → Prop)
    (A_bytes : (Fin U → List UInt8) → OracleStrat (Fin U × Msg) (List UInt8) (Fin U × Msg × List UInt8)) :
    let Pi := mkConcreteCnsSlincsPrim prfSkPrf prfFors prfWots prfMsg hMsg hMsg_J_lt hMsg_f_lt
      forsLeaf forsNode forsQuad wotsStep wotsQuad htNode
    let defaultSig : Sig128 (Bytes 16) (Bytes 32) :=
      { rand := bytesZero 32, forsSk := fun _ => bytesZero 16, forsAuth := fun _ => [],
        wotsSig := fun _ _ => bytesZero 16, htAuth := fun _ => [] }
    let A_spec : MuAdv U (Bytes 16) (Bytes 32) Msg (Bytes 32) := fun vk =>
      liftByteStrat concreteEncSig concreteDecSig defaultSig (A_bytes (fun u => concreteEncVK (vk u)))
    let pG0Bytes := probOf (distExpG0 D) (totalW_prod_pos D.posSkSeed (totalW_prod_pos D.posP D.posOpt)) (winExpG0Bytes Pi A_bytes)
    let pBad := probOf D.dP D.posP BadSeed
    let pPrfS_R := probOf (distExpPrfSReal D) (totalW_prod_pos D.posSkSeed (totalW_prod_pos D.posP D.posOpt)) (winExpG0 Pi A_spec)
    let pPrfS_I := probOf (distExpG1 D) (totalW_prod_pos D.posP (totalW_prod_pos D.posSkPrf (totalW_prod_pos D.posForsSk (totalW_prod_pos D.posWotsSk D.posOpt)))) (winExpG1 Pi A_spec)
    let pPrfM_R := pPrfS_I
    let pPrfM_I := probOf (distExpPrfMsgIdeal D) (totalW_prod_pos D.posP (totalW_prod_pos D.posForsSk (totalW_prod_pos D.posWotsSk (pos_tail2 D)))) (winExpPrfMsgIdeal Pi A_spec)
    let pTcr := probOf (distExpSmTcr D) (totalW_prod_pos (totalW_prod_pos D.posForsSk (totalW_prod_pos D.posWotsSk (pos_tail2 D))) D.posP) (winExpSmTcr Pi A_spec BadSeed)
    let pUd1_R := probOf (distExpUd1Real D) (totalW_prod_pos D.posP (totalW_prod_pos D.posForsSk (totalW_prod_pos D.posWotsSk (pos_tail2 D))))
      (fun x => winExpUd1 Pi A_spec BadSeed x.1 x.2.1 x.2.2.1 (fun u l tr lf c => Pi.wotsStep (x.1 u) l.val tr lf c.val 0 (x.2.2.1 u l tr lf c)) x.2.2.2.1 x.2.2.2.2)
    let pUd1_I := probOf (distExpUd1Ideal D) (totalW_prod_pos D.posP (totalW_prod_pos D.posForsSk (totalW_prod_pos D.posWotsSk (totalW_prod_pos D.posZ1 (pos_tail2 D)))))
      (fun x => winExpUd1 Pi A_spec BadSeed x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
    let pUd2_R := probOf (distExpUd2Real D) (totalW_prod_pos D.posP (totalW_prod_pos D.posForsSk (totalW_prod_pos D.posWotsSk (totalW_prod_pos D.posZ1 (pos_tail2 D)))))
      (fun x => winExpUd2 Pi A_spec BadSeed x.1 x.2.1 x.2.2.1 x.2.2.2.1 (fun u l tr lf c => Pi.wotsStep (x.1 u) l.val tr lf c.val 1 (x.2.2.2.1 u l tr lf c)) x.2.2.2.2.1 x.2.2.2.2.2)
    let pUd2_I := probOf (distExpUd2Ideal D) (totalW_prod_pos D.posP (totalW_prod_pos D.posForsSk (totalW_prod_pos D.posWotsSk (totalW_prod_pos D.posZ1 (totalW_prod_pos D.posZ2 (pos_tail2 D))))))
      (fun x => winExpUd2 Pi A_spec BadSeed x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2)
    let pUd3_R := probOf (distExpUd3Real D) (totalW_prod_pos D.posP (totalW_prod_pos D.posForsSk (totalW_prod_pos D.posWotsSk (totalW_prod_pos D.posZ1 (totalW_prod_pos D.posZ2 (pos_tail2 D))))))
      (fun x => winExpUd3 Pi A_spec BadSeed x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 (fun u l tr lf c => Pi.wotsStep (x.1 u) l.val tr lf c.val 2 (x.2.2.2.2.1 u l tr lf c)) x.2.2.2.2.2.1 x.2.2.2.2.2.2)
    let pUd3_I := probOf (distExpG3 D) (totalW_prod_pos D.posP (pos_tail7 D))
      (fun x => winExpUd3 Pi A_spec BadSeed x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2)
    let pPre  := probOf (distExpG3 D) (totalW_prod_pos D.posP (pos_tail7 D)) (winExpSmPre Pi A_spec BadSeed)
    let pOpre := probOf (distExpG3 D) (totalW_prod_pos D.posP (pos_tail7 D)) (winExpSmOpre Pi A_spec BadSeed)
    let pItsr := probOf (distExpG3 D) (totalW_prod_pos D.posP (pos_tail7 D)) (winExpItsr Pi A_spec)
    ProbQ.le pG0Bytes
      (ProbQ.add pBad
        (ProbQ.add (ProbQ.absDiff pPrfS_R pPrfS_I)
          (ProbQ.add (ProbQ.absDiff pPrfM_R pPrfM_I)
            (ProbQ.add pTcr
              (ProbQ.add (ProbQ.absDiff pUd1_R pUd1_I)
                (ProbQ.add (ProbQ.absDiff pUd2_R pUd2_I)
                  (ProbQ.add (ProbQ.absDiff pUd3_R pUd3_I)
                    (ProbQ.add pPre (ProbQ.add pOpre pItsr))))))))) := by
  intro Pi defaultSig A_spec pG0Bytes pBad pPrfS_R pPrfS_I pPrfM_R pPrfM_I pTcr pUd1_R pUd1_I pUd2_R pUd2_I pUd3_R pUd3_I pPre pOpre pItsr
  have hmain := slincs128_distributional_mu_suf_cma Pi D BadSeed A_spec
  have hrun_lift := runOracle_liftByteStrat (U := U) (Msg := Msg) concreteEncSig concreteDecSig defaultSig
  have hle_byte : ProbQ.le pG0Bytes
      (probOf (distExpG0 D) (totalW_prod_pos D.posSkSeed (totalW_prod_pos D.posP D.posOpt)) (winExpG0 Pi A_spec)) := by
    unfold ProbQ.le probOf
    apply Nat.mul_le_mul_right
    apply mass_mono
    intro ⟨skSeed, P, opt⟩ ⟨hverB, hfreshB⟩
    let vk : Fin U → Bytes 32 × Bytes 16 := fun u => (P u, keyGenTopG0 Pi (P u) (Pi.prfWots (skSeed u)))
    let resp : Nat → Fin U × Msg → Sig128 (Bytes 16) (Bytes 32) := fun s qm =>
      let r := Pi.prfMsg (Pi.prfSkPrf (skSeed qm.1) (P qm.1)) (opt s) qm.2
      signLazyG0 Pi (P qm.1) (Pi.prfFors (skSeed qm.1)) (Pi.prfWots (skSeed qm.1)) r qm.2
    obtain ⟨htrB, huB, hmB, hsigB⟩ := hrun_lift resp 0 [] (A_bytes (fun u => concreteEncVK (vk u)))
    let exB := runOracle (logOracle (fun k q => concreteEncSig (resp k q))) (0, []) (A_bytes (fun u => concreteEncVK (vk u)))
    let exS := runOracle (logOracle resp) (0, []) (A_spec vk)
    have htrB' : exB.1.2 = exS.1.2.map (fun p => (p.1, concreteEncSig p.2)) := htrB
    have huB'  : exB.2.1 = exS.2.1 := huB
    have hmB'  : exB.2.2.1 = exS.2.2.1 := hmB
    have hsigB' : (concreteDecSig exB.2.2.2).getD defaultSig = exS.2.2.2 := hsigB
    have hfresh_mapped : ∀ q ∈ userHistory exS.1.2 exS.2.1, ¬(q.1 = exS.2.2.1 ∧ concreteEncSig q.2 = exB.2.2.2) := by
      intro q hq ⟨hm, hs⟩
      have hmem : (q.1, concreteEncSig q.2) ∈ userHistory exB.1.2 exB.2.1 := by
        rw [htrB', huB']
        unfold userHistory at hq ⊢
        rw [List.mem_filterMap] at hq ⊢
        rcases hq with ⟨e, he_mem, he_eq⟩
        refine ⟨(e.1, concreteEncSig e.2), List.mem_map_of_mem he_mem, ?_⟩
        by_cases hu : e.1.1 = exS.2.1
        · simp only [hu, ↓reduceIte, Option.some.injEq] at he_eq ⊢; rw [← he_eq]
        · simp only [hu, ↓reduceIte] at he_eq; cases he_eq
      exact hfreshB (q.1, concreteEncSig q.2) hmem ⟨hmB'.symm ▸ hm, hs⟩
    have hverB' : verifyBytes Pi concreteDecVK concreteDecSig (concreteEncVK (vk exS.2.1)) exS.2.2.1 exB.2.2.2 := by
      rw [← huB', ← hmB']; exact hverB
    obtain ⟨sigStar, hdec, hverS, hfreshS⟩ :=
      byte_forgery_implies_spec_forgery Pi concreteEncVK concreteDecVK concreteEncSig concreteDecSig
        concrete_vk_rt concrete_sig_canon vk exS.1.2 exS.2.1 exS.2.2.1 exB.2.2.2 hverB' hfresh_mapped
    have hsig_eq : sigStar = exS.2.2.2 := by rw [← hsigB', hdec]; rfl
    rw [hsig_eq] at hverS hfreshS
    exact ⟨hverS, hfreshS⟩
  have htrans : ∀ {a b c : ProbQ}, ProbQ.le a b → ProbQ.le b c → ProbQ.le a c := by
    intro a b c hab hbc; unfold ProbQ.le at hab hbc ⊢
    have h1 : a.num * c.den * b.den ≤ c.num * a.den * b.den := by
      calc a.num * c.den * b.den = (a.num * b.den) * c.den := by rw [Nat.mul_right_comm]
        _ ≤ (b.num * a.den) * c.den := Nat.mul_le_mul_right c.den hab
        _ = (b.num * c.den) * a.den := by rw [Nat.mul_right_comm]
        _ ≤ (c.num * b.den) * a.den := Nat.mul_le_mul_right a.den hbc
        _ = c.num * a.den * b.den := by rw [Nat.mul_right_comm]
    exact Nat.le_of_mul_le_mul_right h1 b.pos
  exact htrans hle_byte hmain

/-! ### `M30` (Gap ii): Exact Multi-User `BadSeed` Birthday (`C(U,2)/S`) &
    Triple-Collision (`C(U,3)/S^2`) Bounds over True Uniform `Fin U → Fin S` Sampling -/

/-- Exact uniform distribution over `Fin S` (weight 1 on every element). -/
def unifFin : (S : Nat) → FinDist (Fin S)
  | 0 => []
  | S + 1 => (1, ⟨S, Nat.lt_succ_self S⟩) :: dMap (unifFin S) (fun x => ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩)

theorem totalW_unifFin (S : Nat) : totalW (unifFin S) = S := by
  induction S with
  | zero => rfl
  | succ S ih =>
    unfold unifFin
    rw [totalW_cons, totalW_dMap, ih]; omega

theorem mass_unifFin_eq (S : Nat) (x : Fin S) :
    mass (unifFin S) (fun y => y = x) = 1 := by
  induction S with
  | zero => exact Fin.elim0 x
  | succ S ih =>
    unfold unifFin
    rw [mass_cons, mass_map]
    by_cases hx : x.val = S
    · have hxeq : (⟨S, Nat.lt_succ_self S⟩ : Fin (S + 1)) = x := Fin.ext hx.symm
      have hzero : mass (unifFin S) (fun y => (⟨y.val, Nat.lt_succ_of_lt y.isLt⟩ : Fin (S + 1)) = x) = 0 := by
        have hfalse : ∀ y : Fin S, ((⟨y.val, Nat.lt_succ_of_lt y.isLt⟩ : Fin (S + 1)) = x) ↔ False := by
          intro y; constructor
          · intro h; have hv := congrArg Fin.val h; dsimp only at hv; have := y.isLt; omega
          · intro hf; exact False.elim hf
        rw [mass_congr _ _ _ hfalse]
        clear hfalse ih hxeq hx x
        induction (unifFin S) with
        | nil => rfl
        | cons p rest ihr => rw [mass_cons, ihr]; simp
      simp [hxeq, hzero]
    · have hlt : x.val < S := by have := x.isLt; omega
      have hne : (⟨S, Nat.lt_succ_self S⟩ : Fin (S + 1)) ≠ x := fun h => hx (congrArg Fin.val h).symm
      have hiff : ∀ y : Fin S, ((⟨y.val, Nat.lt_succ_of_lt y.isLt⟩ : Fin (S + 1)) = x) ↔ y = ⟨x.val, hlt⟩ := by
        intro y; constructor <;> intro h
        · exact Fin.ext (by have hv := congrArg Fin.val h; simpa using hv)
        · exact Fin.ext (by have hv := congrArg Fin.val h; simpa using hv)
      simp only [hne, ↓reduceIte, Nat.zero_add]
      rw [mass_congr _ _ _ hiff, ih ⟨x.val, hlt⟩]

theorem mass_prod {α β : Type} (d1 : FinDist α) (d2 : FinDist β) (P : α × β → Prop) :
    mass (dProd d1 d2) P = expNat d1 (fun a => mass d2 (fun b => P (a, b))) := by
  induction d1 with
  | nil => rfl
  | cons p rest ih =>
    unfold dProd dBind
    change mass (dScale p.1 (dMap d2 (fun b => (p.2, b))) ++ dProd rest d2) P =
      p.1 * mass d2 (fun b => P (p.2, b)) + expNat rest (fun a => mass d2 (fun b => P (a, b)))
    rw [mass_append, mass_scale, mass_map, ih]

/-- Append one seed `s : Fin S` to a `U`-user seed vector `f : Fin U → Fin S`. -/
def snocSeed {U S : Nat} (f : Fin U → Fin S) (s : Fin S) : Fin (U + 1) → Fin S :=
  fun i => if h : i.val < U then f ⟨i.val, h⟩ else s

/-- Exact uniform i.i.d. `U`-user `PK.seed` distribution over `Fin U → Fin S`. -/
def unifVec (S : Nat) : (U : Nat) → FinDist (Fin U → Fin S)
  | 0 => dPure Fin.elim0
  | U + 1 => dMap (dProd (unifVec S U) (unifFin S)) (fun fs => snocSeed fs.1 fs.2)

theorem totalW_unifVec (S U : Nat) : totalW (unifVec S U) = S ^ U := by
  induction U with
  | zero => simp [unifVec, dPure, totalW]
  | succ U ih =>
    unfold unifVec
    rw [totalW_dMap, totalW_prod, ih, totalW_unifFin, Nat.pow_succ]

/-- `BadSeed_1`: at least one pair of distinct users shares a `PK.seed`. -/
def HasPairCol {U S : Nat} (P : Fin U → Fin S) : Prop :=
  ∃ i j : Fin U, i.val < j.val ∧ P i = P j

/-- `BadSeed_2`: at least three distinct users share the same `PK.seed`. -/
def HasTripleCol {U S : Nat} (P : Fin U → Fin S) : Prop :=
  ∃ i j k : Fin U, i.val < j.val ∧ j.val < k.val ∧ P i = P j ∧ P j = P k

/-- Count of users `< U` whose seed equals `s`. -/
def countEqSeed {S : Nat} : {U : Nat} → (Fin U → Fin S) → Fin S → Nat
  | 0, _, _ => 0
  | U + 1, f, s =>
    countEqSeed (fun i : Fin U => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) s +
    if f ⟨U, Nat.lt_succ_self U⟩ = s then 1 else 0

/-- Exact count of colliding user pairs `i < j < U` with `f i = f j`. -/
def pairColCount {S : Nat} : {U : Nat} → (Fin U → Fin S) → Nat
  | 0, _ => 0
  | U + 1, f =>
    let f' : Fin U → Fin S := fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    pairColCount f' + countEqSeed f' (f ⟨U, Nat.lt_succ_self U⟩)

theorem countEqSeed_snoc {U S : Nat} (f : Fin U → Fin S) (s : Fin S) :
    (fun i : Fin U => snocSeed f s ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = f := by
  funext i; simp [snocSeed, i.isLt]

theorem snocSeed_last {U S : Nat} (f : Fin U → Fin S) (s : Fin S) :
    snocSeed f s ⟨U, Nat.lt_succ_self U⟩ = s := by
  simp [snocSeed]

theorem expNat_unifFin_countEqSeed {U S : Nat} (f : Fin U → Fin S) :
    expNat (unifFin S) (fun s => countEqSeed f s) = U := by
  induction U with
  | zero =>
    change expNat (unifFin S) (fun _ => 0) = 0
    rw [expNat_const, Nat.mul_zero]
  | succ U ih =>
    let f' : Fin U → Fin S := fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    have heq : ∀ s : Fin S, countEqSeed f s = countEqSeed f' s + if f ⟨U, Nat.lt_succ_self U⟩ = s then 1 else 0 :=
      fun _ => rfl
    rw [expNat_congr _ _ _ heq, expNat_add, ih f']
    have h1 : expNat (unifFin S) (fun s => if f ⟨U, Nat.lt_succ_self U⟩ = s then 1 else 0) =
        mass (unifFin S) (fun s => s = f ⟨U, Nat.lt_succ_self U⟩) := by
      have hcon : ∀ (d : FinDist (Fin S)) (a : Fin S),
          expNat d (fun s => if a = s then 1 else 0) = mass d (fun s => s = a) := by
        intro d a
        induction d with
        | nil => rfl
        | cons p rest ihr =>
          rw [expNat_cons, mass_cons, ihr]
          by_cases h : p.2 = a
          · rw [h]; simp
          · have h' : a ≠ p.2 := fun hc => h hc.symm
            simp only [h, h', ↓reduceIte, Nat.mul_zero, Nat.zero_add]
      exact hcon (unifFin S) (f ⟨U, Nat.lt_succ_self U⟩)
    rw [h1, mass_unifFin_eq]

theorem expNat_unifVec_pairColCount (S U : Nat) :
    expNat (unifVec S U) pairColCount * (2 * S) = U * (U - 1) * S ^ U := by
  induction U with
  | zero => simp [unifVec, dPure, expNat, pairColCount]
  | succ U ih =>
    unfold unifVec
    rw [expNat_map, expNat_prod]
    have hstep : ∀ f : Fin U → Fin S,
        expNat (unifFin S) (fun s => pairColCount (snocSeed f s)) = pairColCount f * S + U := by
      intro f
      have hpc : ∀ s : Fin S, pairColCount (snocSeed f s) = pairColCount f + countEqSeed f s := by
        intro s
        change pairColCount (fun i : Fin U => snocSeed f s ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
          countEqSeed (fun i : Fin U => snocSeed f s ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (snocSeed f s ⟨U, Nat.lt_succ_self U⟩) =
          pairColCount f + countEqSeed f s
        rw [countEqSeed_snoc, snocSeed_last]
      rw [expNat_congr _ _ _ hpc, expNat_add, expNat_const, totalW_unifFin,
          Nat.mul_comm S (pairColCount f), expNat_unifFin_countEqSeed]
    rw [expNat_congr _ _ _ hstep, expNat_add, expNat_mul_const_right, expNat_const, totalW_unifVec]
    rw [Nat.add_mul, Nat.mul_right_comm (expNat (unifVec S U) pairColCount) S (2 * S), ih]
    rw [Nat.pow_succ]
    have halg : U * (U - 1) * S ^ U * S + S ^ U * U * (2 * S) = (U + 1) * U * (S ^ U * S) := by
      have h1 : U * (U - 1) * S ^ U * S = U * (U - 1) * (S ^ U * S) := by rw [Nat.mul_assoc]
      have h2 : S ^ U * U * (2 * S) = (2 * U) * (S ^ U * S) := by
        calc S ^ U * U * (2 * S) = (U * 2) * (S ^ U * S) := by
              rw [Nat.mul_comm (S ^ U) U, Nat.mul_mul_mul_comm]
          _ = (2 * U) * (S ^ U * S) := by rw [Nat.mul_comm U 2]
      rw [h1, h2, ← Nat.add_mul]
      congr 1
      cases U with
      | zero => simp
      | succ k => simp [Nat.add_mul, Nat.mul_add]; omega
    exact halg

theorem hasPairCol_imp_pos_pairColCount {U S : Nat} (f : Fin U → Fin S) (h : HasPairCol f) :
    1 ≤ pairColCount f := by
  induction U with
  | zero => rcases h with ⟨i, _⟩; exact Fin.elim0 i
  | succ U ih =>
    rcases h with ⟨i, j, hij, heq⟩
    let f' : Fin U → Fin S := fun k => f ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩
    change 1 ≤ pairColCount f' + countEqSeed f' (f ⟨U, Nat.lt_succ_self U⟩)
    by_cases hj : j.val < U
    · have hi : i.val < U := Nat.lt_trans hij hj
      have h1 : 1 ≤ pairColCount f' := ih f' ⟨⟨i.val, hi⟩, ⟨j.val, hj⟩, hij, heq⟩
      omega
    · have hjU : j = ⟨U, Nat.lt_succ_self U⟩ := Fin.ext (by dsimp only; have := j.isLt; omega)
      have hi : i.val < U := by have := j.isLt; omega
      have hpos : ∀ {M : Nat} (g : Fin M → Fin S) (s : Fin S) (k : Fin M), g k = s → 1 ≤ countEqSeed g s := by
        intro M; induction M with
        | zero => intro _ _ k _; exact Fin.elim0 k
        | succ M ihM =>
          intro g s k hgk
          unfold countEqSeed
          by_cases hk : k.val < M
          · have := ihM (fun r : Fin M => g ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩) s ⟨k.val, hk⟩ hgk
            omega
          · have hkM : k = ⟨M, Nat.lt_succ_self M⟩ := Fin.ext (by dsimp only; have := k.isLt; omega)
            rw [← hkM, hgk]; simp
      have h2 : 1 ≤ countEqSeed f' (f ⟨U, Nat.lt_succ_self U⟩) :=
        hpos f' (f ⟨U, Nat.lt_succ_self U⟩) ⟨i.val, hi⟩ (hjU ▸ heq)
      omega

/-- **Theorem (`M30a`, Exact Multi-User Birthday Bound `Pr[BadSeed_1] ≤ C(U, 2) / S`):**
Uniform independent draws from `Fin S` for the `U` users. -/
theorem badSeed_pair_bound (S U : Nat) :
    2 * S * mass (unifVec S U) HasPairCol ≤ U * (U - 1) * S ^ U := by
  have hle : mass (unifVec S U) HasPairCol ≤ expNat (unifVec S U) pairColCount := by
    have hgen : ∀ (d : FinDist (Fin U → Fin S)),
        mass d HasPairCol ≤ expNat d pairColCount := by
      intro d
      induction d with
      | nil => exact Nat.le_refl 0
      | cons p rest ih =>
        rw [mass_cons, expNat_cons]
        by_cases hp : HasPairCol p.2
        · have h1 := hasPairCol_imp_pos_pairColCount p.2 hp
          have h2 : p.1 ≤ p.1 * pairColCount p.2 := Nat.le_mul_of_pos_right p.1 h1
          simp only [hp, ↓reduceIte]; omega
        · simp only [hp, ↓reduceIte, Nat.zero_add]; omega
    exact hgen (unifVec S U)
  calc 2 * S * mass (unifVec S U) HasPairCol
      = mass (unifVec S U) HasPairCol * (2 * S) := Nat.mul_comm _ _
    _ ≤ expNat (unifVec S U) pairColCount * (2 * S) := Nat.mul_le_mul_right (2 * S) hle
    _ = U * (U - 1) * S ^ U := expNat_unifVec_pairColCount S U

/-- Helper: for any fixed `f`, the number of seeds `s ∈ Fin S` completing a triple collision
`(i < j < U, f i = f j = s)` is bounded by `pairColCount f`. -/
theorem mass_unifFin_triple_hit {U S : Nat} (f : Fin U → Fin S) :
    mass (unifFin S) (fun s => ∃ i j : Fin U, i.val < j.val ∧ f i = f j ∧ f j = s) ≤ pairColCount f := by
  induction U with
  | zero =>
    have hf : ∀ s : Fin S, (∃ i j : Fin 0, i.val < j.val ∧ f i = f j ∧ f j = s) ↔ False :=
      fun _ => ⟨fun ⟨i, _⟩ => Fin.elim0 i, False.elim⟩
    rw [mass_congr _ _ _ hf]
    have h0 : ∀ d : FinDist (Fin S), mass d (fun _ => False) = 0 := by
      intro d; induction d with
      | nil => rfl
      | cons p r ihr => rw [mass_cons, ihr]; simp
    rw [h0]; exact Nat.zero_le _
  | succ U ih =>
    let f' : Fin U → Fin S := fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    have hsub : ∀ s : Fin S,
        (∃ i j : Fin (U + 1), i.val < j.val ∧ f i = f j ∧ f j = s) →
        (∃ i j : Fin U, i.val < j.val ∧ f' i = f' j ∧ f' j = s) ∨
        (1 ≤ countEqSeed f' (f ⟨U, Nat.lt_succ_self U⟩) ∧ s = f ⟨U, Nat.lt_succ_self U⟩) := by
      intro s ⟨i, j, hij, heq1, heq2⟩
      by_cases hj : j.val < U
      · exact Or.inl ⟨⟨i.val, Nat.lt_trans hij hj⟩, ⟨j.val, hj⟩, hij, heq1, heq2⟩
      · have hjU : j = ⟨U, Nat.lt_succ_self U⟩ := Fin.ext (by dsimp only; have := j.isLt; omega)
        have hi : i.val < U := by have := j.isLt; omega
        have hpos : ∀ {M : Nat} (g : Fin M → Fin S) (a : Fin S) (k : Fin M), g k = a → 1 ≤ countEqSeed g a := by
          intro M; induction M with
          | zero => intro _ _ k _; exact Fin.elim0 k
          | succ M ihM =>
            intro g a k hgk; unfold countEqSeed
            by_cases hk : k.val < M
            · have := ihM (fun r : Fin M => g ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩) a ⟨k.val, hk⟩ hgk; omega
            · have hkM : k = ⟨M, Nat.lt_succ_self M⟩ := Fin.ext (by dsimp only; have := k.isLt; omega)
              rw [← hkM, hgk]; simp
        exact Or.inr ⟨hpos f' _ ⟨i.val, hi⟩ (hjU ▸ heq1), (hjU ▸ heq2).symm⟩
    have h1 := mass_mono (unifFin S) _ _ hsub
    have h2 := mass_or_le (unifFin S)
      (fun s => ∃ i j : Fin U, i.val < j.val ∧ f' i = f' j ∧ f' j = s)
      (fun s => 1 ≤ countEqSeed f' (f ⟨U, Nat.lt_succ_self U⟩) ∧ s = f ⟨U, Nat.lt_succ_self U⟩)
    have h3 : mass (unifFin S) (fun s => 1 ≤ countEqSeed f' (f ⟨U, Nat.lt_succ_self U⟩) ∧ s = f ⟨U, Nat.lt_succ_self U⟩) ≤
        countEqSeed f' (f ⟨U, Nat.lt_succ_self U⟩) := by
      by_cases hc : 1 ≤ countEqSeed f' (f ⟨U, Nat.lt_succ_self U⟩)
      · have hle1 : mass (unifFin S) (fun s => 1 ≤ countEqSeed f' (f ⟨U, Nat.lt_succ_self U⟩) ∧ s = f ⟨U, Nat.lt_succ_self U⟩) ≤
            mass (unifFin S) (fun s => s = f ⟨U, Nat.lt_succ_self U⟩) :=
          mass_mono _ _ _ (fun _ h => h.2)
        rw [mass_unifFin_eq] at hle1; omega
      · have hfalse : ∀ s, (1 ≤ countEqSeed f' (f ⟨U, Nat.lt_succ_self U⟩) ∧ s = f ⟨U, Nat.lt_succ_self U⟩) ↔ False :=
          fun _ => ⟨fun h => hc h.1, False.elim⟩
        rw [mass_congr _ _ _ hfalse]
        have h0 : ∀ d : FinDist (Fin S), mass d (fun _ => False) = 0 := by
          intro d; induction d with
          | nil => rfl
          | cons p r ihr => rw [mass_cons, ihr]; simp
        rw [h0]; exact Nat.zero_le _
    have hih := ih f'
    change mass (unifFin S) _ ≤ pairColCount f' + countEqSeed f' (f ⟨U, Nat.lt_succ_self U⟩)
    omega

/-- **Theorem (`M30b`, Exact Multi-User Triple-Collision Bound `Pr[BadSeed_2] ≤ C(U, 3) / S^2`):**
Uniform independent draws from `Fin S` for the `U` users. -/
theorem badSeed_triple_bound (S U : Nat) :
    6 * S * S * mass (unifVec S U) HasTripleCol ≤ U * (U - 1) * (U - 2) * S ^ U := by
  induction U with
  | zero =>
    have hf : ∀ f : Fin 0 → Fin S, HasTripleCol f ↔ False :=
      fun _ => ⟨fun ⟨i, _⟩ => Fin.elim0 i, False.elim⟩
    rw [mass_congr _ _ _ hf]; simp [unifVec, dPure, mass]
  | succ U ih =>
    unfold unifVec
    rw [mass_map, mass_prod]
    let indT : (Fin U → Fin S) → Nat := fun f => @ite _ (HasTripleCol f) (Classical.propDecidable _) S 0
    have hstep : ∀ f : Fin U → Fin S,
        mass (unifFin S) (fun s => HasTripleCol (snocSeed f s)) ≤ indT f + pairColCount f := by
      intro f
      have hsub : ∀ s : Fin S, HasTripleCol (snocSeed f s) →
          HasTripleCol f ∨ (∃ i j : Fin U, i.val < j.val ∧ f i = f j ∧ f j = s) := by
        intro s ⟨i, j, k, hij, hjk, h1, h2⟩
        by_cases hk : k.val < U
        · have hj : j.val < U := Nat.lt_trans hjk hk
          have hi : i.val < U := Nat.lt_trans hij hj
          have e1 : f ⟨i.val, hi⟩ = f ⟨j.val, hj⟩ := by simpa [snocSeed, hi, hj] using h1
          have e2 : f ⟨j.val, hj⟩ = f ⟨k.val, hk⟩ := by simpa [snocSeed, hj, hk] using h2
          exact Or.inl ⟨⟨i.val, hi⟩, ⟨j.val, hj⟩, ⟨k.val, hk⟩, hij, hjk, e1, e2⟩
        · have hkU : k = ⟨U, Nat.lt_succ_self U⟩ := Fin.ext (by dsimp only; have := k.isLt; omega)
          have hj : j.val < U := by have := k.isLt; omega
          have hi : i.val < U := Nat.lt_trans hij hj
          have e1 : f ⟨i.val, hi⟩ = f ⟨j.val, hj⟩ := by simpa [snocSeed, hi, hj] using h1
          have e2 : f ⟨j.val, hj⟩ = s := by rw [hkU, snocSeed_last] at h2; simpa [snocSeed, hj] using h2
          exact Or.inr ⟨⟨i.val, hi⟩, ⟨j.val, hj⟩, hij, e1, e2⟩
      have h1 := mass_mono (unifFin S) _ _ hsub
      have h2 := mass_or_le (unifFin S) (fun _ => HasTripleCol f)
        (fun s => ∃ i j : Fin U, i.val < j.val ∧ f i = f j ∧ f j = s)
      have h3 : mass (unifFin S) (fun _ => HasTripleCol f) = indT f := by
        dsimp only [indT]
        by_cases ht : HasTripleCol f
        · have htr : ∀ _ : Fin S, HasTripleCol f ↔ True := fun _ => ⟨fun _ => trivial, fun _ => ht⟩
          rw [mass_congr _ _ _ htr]
          have hT : ∀ d : FinDist (Fin S), mass d (fun _ => True) = totalW d := by
            intro d; induction d with
            | nil => rfl
            | cons p r ihr => rw [mass_cons, totalW_cons, ihr]; simp
          rw [hT, totalW_unifFin]; split <;> first | rfl | contradiction
        · have hfl : ∀ _ : Fin S, HasTripleCol f ↔ False := fun _ => ⟨ht, False.elim⟩
          rw [mass_congr _ _ _ hfl]
          have hF : ∀ d : FinDist (Fin S), mass d (fun _ => False) = 0 := by
            intro d; induction d with
            | nil => rfl
            | cons p r ihr => rw [mass_cons, ihr]; simp
          rw [hF]; split <;> first | contradiction | rfl
      have h4 := mass_unifFin_triple_hit f
      omega
    have hexp_le : expNat (unifVec S U) (fun f => mass (unifFin S) (fun s => HasTripleCol (snocSeed f s))) ≤
        S * mass (unifVec S U) HasTripleCol + expNat (unifVec S U) pairColCount := by
      have hle1 := expNat_mono (unifVec S U) _ _ hstep
      rw [expNat_add] at hle1
      have hconst : expNat (unifVec S U) indT = S * mass (unifVec S U) HasTripleCol := by
        clear hle1 hstep ih
        induction (unifVec S U) with
        | nil => simp [expNat, mass]
        | cons p rest ihr =>
          rw [expNat_cons, mass_cons, ihr]
          dsimp only [indT]
          by_cases ht : HasTripleCol p.2
          · simp only [ht, ↓reduceIte, Nat.mul_add]
            rw [Nat.mul_comm p.1 S]
          · simp only [ht, ↓reduceIte, Nat.mul_zero, Nat.zero_add]
      rw [hconst] at hle1; exact hle1
    have hmul := Nat.mul_le_mul_left (6 * S * S) hexp_le
    rw [Nat.mul_add] at hmul
    have hterm1 : 6 * S * S * (S * mass (unifVec S U) HasTripleCol) ≤
        U * (U - 1) * (U - 2) * S ^ U * S := by
      have hcomm : 6 * S * S * (S * mass (unifVec S U) HasTripleCol) =
          (6 * S * S * mass (unifVec S U) HasTripleCol) * S := by
        rw [Nat.mul_comm S (mass _ _), ← Nat.mul_assoc]
      rw [hcomm]
      exact Nat.mul_le_mul_right S ih
    have hterm2 : 6 * S * S * expNat (unifVec S U) pairColCount =
        3 * (U * (U - 1)) * S ^ U * S := by
      have h6 : 6 * S * S * expNat (unifVec S U) pairColCount =
          (expNat (unifVec S U) pairColCount * (2 * S)) * (3 * S) := by
        have h1 : 6 * S * S = (2 * S) * (3 * S) := by
          calc 6 * S * S = (2 * 3) * (S * S) := by rw [Nat.mul_assoc]
            _ = (2 * S) * (3 * S) := by rw [Nat.mul_mul_mul_comm]
        rw [h1, Nat.mul_comm (2 * S * (3 * S)), ← Nat.mul_assoc]
      rw [h6, expNat_unifVec_pairColCount]
      calc U * (U - 1) * S ^ U * (3 * S)
          = (U * (U - 1) * 3) * (S ^ U * S) := by rw [Nat.mul_mul_mul_comm]
        _ = 3 * (U * (U - 1)) * (S ^ U * S) := by rw [Nat.mul_comm (U * (U - 1)) 3]
        _ = 3 * (U * (U - 1)) * S ^ U * S := by rw [← Nat.mul_assoc]
    have halg : U * (U - 1) * (U - 2) * S ^ U * S + 3 * (U * (U - 1)) * S ^ U * S =
        (U + 1) * (U + 1 - 1) * (U + 1 - 2) * S ^ (U + 1) := by
      rw [Nat.pow_succ, Nat.mul_assoc (U * (U - 1) * (U - 2)), Nat.mul_assoc (3 * (U * (U - 1))), ← Nat.add_mul]
      congr 1
      cases U with
      | zero => simp
      | succ k =>
        cases k with
        | zero => simp
        | succ m =>
          change (m + 2) * (m + 1) * m + 3 * ((m + 2) * (m + 1)) = (m + 3) * (m + 2) * (m + 1)
          have hf : (m + 2) * (m + 1) * m + 3 * ((m + 2) * (m + 1)) = (m + 2) * (m + 1) * (m + 3) := by
            rw [Nat.mul_comm 3, ← Nat.mul_add]
          rw [hf, Nat.mul_comm ((m + 2) * (m + 1)) (m + 3), ← Nat.mul_assoc]
    calc 6 * S * S * expNat (unifVec S U) (fun f => mass (unifFin S) (fun s => HasTripleCol (snocSeed f s)))
        ≤ 6 * S * S * (S * mass (unifVec S U) HasTripleCol) + 6 * S * S * expNat (unifVec S U) pairColCount := hmul
      _ ≤ U * (U - 1) * (U - 2) * S ^ U * S + 3 * (U * (U - 1)) * S ^ U * S := by
          rw [hterm2]; exact Nat.add_le_add_right hterm1 _
      _ = (U + 1) * (U + 1 - 1) * (U + 1 - 2) * S ^ (U + 1) := halg

/-- Parametric `ProbQ` wrapper for `BadSeed_1` and `BadSeed_2` bounds (avoids unfolding `unifVec` on huge `U, S`). -/
theorem badSeed_probQ_bounds (S U B1 B2 : Nat) (hS : 0 < S) (hB1 : 0 < B1) (hB2 : 0 < B2)
    (h1 : U * (U - 1) * B1 ≤ 2 * S) (h2 : U * (U - 1) * (U - 2) * B2 ≤ 6 * S * S) :
    have hpos : 0 < totalW (unifVec S U) := by rw [totalW_unifVec]; exact Nat.pow_pos hS
    ProbQ.le (probOf (unifVec S U) hpos HasPairCol) ⟨1, B1, hB1⟩ ∧
    ProbQ.le (probOf (unifVec S U) hpos HasTripleCol) ⟨1, B2, hB2⟩ := by
  intro hpos
  constructor
  · unfold ProbQ.le probOf
    dsimp only
    rw [totalW_unifVec, Nat.one_mul]
    have hbp := badSeed_pair_bound S U
    have hmul : 2 * S * (mass (unifVec S U) HasPairCol * B1) ≤ 2 * S * S ^ U := by
      calc 2 * S * (mass (unifVec S U) HasPairCol * B1)
          = (2 * S * mass (unifVec S U) HasPairCol) * B1 := by rw [← Nat.mul_assoc]
        _ ≤ (U * (U - 1) * S ^ U) * B1 := Nat.mul_le_mul_right _ hbp
        _ = (U * (U - 1) * B1) * S ^ U := by rw [Nat.mul_right_comm]
        _ ≤ (2 * S) * S ^ U := Nat.mul_le_mul_right _ h1
    exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos (by decide) hS)
  · unfold ProbQ.le probOf
    dsimp only
    rw [totalW_unifVec, Nat.one_mul]
    have hbt := badSeed_triple_bound S U
    have hmul : 6 * S * S * (mass (unifVec S U) HasTripleCol * B2) ≤ 6 * S * S * S ^ U := by
      calc 6 * S * S * (mass (unifVec S U) HasTripleCol * B2)
          = (6 * S * S * mass (unifVec S U) HasTripleCol) * B2 := by rw [← Nat.mul_assoc]
        _ ≤ (U * (U - 1) * (U - 2) * S ^ U) * B2 := Nat.mul_le_mul_right _ hbt
        _ = (U * (U - 1) * (U - 2) * B2) * S ^ U := by rw [Nat.mul_right_comm]
        _ ≤ (6 * S * S) * S ^ U := Nat.mul_le_mul_right _ h2
    exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos (Nat.mul_pos (by decide) hS) hS)

theorem totalW_unifVec_pos (S U : Nat) (hS : 0 < S) : 0 < totalW (unifVec S U) := by
  rw [totalW_unifVec]; exact Nat.pow_pos hS

set_option exponentiation.threshold 520 in
/-- **Concrete `SLINCS-128` 32-Byte `PK.seed` Multi-User Separation Corollary (`U = 10^15`, `S = 2^256`):**
Uniform pair and triple bounds, using the same margins as the single-user certificates. -/
theorem badSeed_slincs128_1e15_prob :
    let hpos : 0 < totalW (unifVec (2 ^ 256) (10 ^ 15)) :=
      totalW_unifVec_pos (2 ^ 256) (10 ^ 15) (Nat.pow_pos (by decide))
    ProbQ.le (probOf (unifVec (2 ^ 256) (10 ^ 15)) hpos HasPairCol) ⟨1, 2 ^ 157, Nat.pow_pos (by decide)⟩ ∧
    ProbQ.le (probOf (unifVec (2 ^ 256) (10 ^ 15)) hpos HasTripleCol) ⟨1, 2 ^ 365, Nat.pow_pos (by decide)⟩ := by
  have margins := SlincsV2.Fors.pk_seed_mu_separation_and_setup_1e15
  let U := 10 ^ 15
  have hp : U * (U - 1) ≤ U ^ 2 := by
    rw [Nat.pow_two]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have ht : U * (U - 1) * (U - 2) ≤ U ^ 3 := by
    rw [Nat.pow_succ]; exact Nat.mul_le_mul hp (Nat.sub_le _ _)
  exact badSeed_probQ_bounds (2 ^ 256) U (2 ^ 157) (2 ^ 365)
    (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    (Nat.le_trans (Nat.mul_le_mul_right _ hp) (Nat.le_of_lt margins.1))
    (Nat.le_trans (Nat.mul_le_mul_right _ ht) (Nat.le_of_lt margins.2.1))

/-! ### `M31`: typed collision extractor. SlincsV2Log supplies the index. -/

inductive TcrDomTag where
  | forsLeaf | forsNode | forsQuad | wotsStep | wotsQuad | htNode
deriving DecidableEq

/-- Concrete `SM-TCR` collision witness: user index, public domain tag, exact address tweak tuple,
honest Phase-1 logged target input `honInput`, and colliding distinct forged input `forInput`. -/
structure TcrWitness (U : Nat) (N : Type) where
  user     : Fin U
  dom      : TcrDomTag
  tweak    : List Nat
  honInput : List N
  forInput : List N

/-- Exact primitive evaluation of a `TcrDomTag` tweak on an input list. -/
def evalTcrDom {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (P : Seed) (dom : TcrDomTag) (tweak : List Nat) (inp : List N) : Option N :=
  match dom, tweak, inp with
  | .forsLeaf, [J, i, idx], [x] => some (Pi.forsLeaf P J i idx x)
  | .forsNode, [J, i, lvl, pos], [l, r] => some (Pi.forsNode P J i lvl pos l r)
  | .forsQuad, [J, lv, grp], [a, b, c, d] => some (Pi.forsQuad P J lv grp a b c d)
  | .wotsStep, [l, tree, leaf, c, s], [x] => some (Pi.wotsStep P l tree leaf c s x)
  | .wotsQuad, [l, tree, leaf, lv, grp], [a, b, c, d] => some (Pi.wotsQuad P l tree leaf lv grp a b c d)
  | .htNode,   [l, tree, lvl, pos], [a, b] => some (Pi.htNode P l tree lvl pos a b)
  | _, _, _ => none

/-- Validity of an extracted `SM-TCR` witness: distinct inputs with identical primitive output. -/
def TcrWitnessValid {U : Nat} {N Seed Msg Opt Rand : Type}
    (Pi : SlincsPrim N Seed Msg Opt Rand) (P : Fin U → Seed) (w : TcrWitness U N) : Prop :=
  w.forInput ≠ w.honInput ∧
  ∃ y : N,
    evalTcrDom Pi (P w.user) w.dom w.tweak w.honInput = some y ∧
    evalTcrDom Pi (P w.user) w.dom w.tweak w.forInput = some y

/-- Constructive collision extractor for a binary Merkle path (`0x6` or `0xB`). -/
def extractMerkleCol {N : Type} [DecidableEq N] (H : Nat → Nat → N → N → N) :
    Nat → Nat → N → List N → N → List N → Option (Nat × Nat × List N × List N)
  | lvl, idx, c1, s1 :: t1, c2, s2 :: t2 =>
    if idx % 2 = 0 then
      if (c1, s1) ≠ (c2, s2) ∧ H (lvl + 1) (idx / 2) c1 s1 = H (lvl + 1) (idx / 2) c2 s2 then
        some (lvl + 1, idx / 2, [c1, s1], [c2, s2])
      else
        extractMerkleCol H (lvl + 1) (idx / 2) (H (lvl + 1) (idx / 2) c1 s1) t1 (H (lvl + 1) (idx / 2) c2 s2) t2
    else
      if (s1, c1) ≠ (s2, c2) ∧ H (lvl + 1) (idx / 2) s1 c1 = H (lvl + 1) (idx / 2) s2 c2 then
        some (lvl + 1, idx / 2, [s1, c1], [s2, c2])
      else
        extractMerkleCol H (lvl + 1) (idx / 2) (H (lvl + 1) (idx / 2) s1 c1) t1 (H (lvl + 1) (idx / 2) s2 c2) t2
  | _, _, _, _, _, _ => none

theorem extractMerkleCol_sound {N : Type} [DecidableEq N] (H : Nat → Nat → N → N → N) :
    ∀ lvl idx c1 p1 c2 p2,
      merklePathHasCol H lvl idx c1 p1 c2 p2 →
      ∃ lv pos a1 b1 a2 b2,
        extractMerkleCol H lvl idx c1 p1 c2 p2 = some (lv, pos, [a1, b1], [a2, b2]) ∧
        [a2, b2] ≠ [a1, b1] ∧ H lv pos a1 b1 = H lv pos a2 b2
  | _, _, _, [], _, [], h => False.elim h
  | _, _, _, [], _, _ :: _, h => False.elim h
  | _, _, _, _ :: _, _, [], h => False.elim h
  | lvl, idx, c1, s1 :: t1, c2, s2 :: t2, h => by
    unfold extractMerkleCol
    simp only [merklePathHasCol] at h
    by_cases hev : idx % 2 = 0
    · simp only [hev, ↓reduceIte] at h ⊢
      split
      · rename_i hc
        refine ⟨lvl + 1, idx / 2, c1, s1, c2, s2, rfl, ?_, hc.2⟩
        intro heq; apply hc.1
        have h1 : c2 = c1 := by injection heq
        have h2 : s2 = s1 := by injection heq with _ ht; injection ht
        rw [h1, h2]
      · rename_i hc
        rcases h with hl | hr
        · exact absurd hl hc
        · exact extractMerkleCol_sound H (lvl + 1) (idx / 2) _ t1 _ t2 hr
    · simp only [hev, ↓reduceIte] at h ⊢
      split
      · rename_i hc
        refine ⟨lvl + 1, idx / 2, s1, c1, s2, c2, rfl, ?_, hc.2⟩
        intro heq; apply hc.1
        have h1 : s2 = s1 := by injection heq
        have h2 : c2 = c1 := by injection heq with _ ht; injection ht
        rw [h1, h2]
      · rename_i hc
        rcases h with hl | hr
        · exact absurd hl hc
        · exact extractMerkleCol_sound H (lvl + 1) (idx / 2) _ t1 _ t2 hr

/-- Constructive collision extractor for `quadGroup` (`0x7` or `0xA`). -/
def extractQuadGroupCol {N : Type} [DecidableEq N] (H : Nat → Nat → N → N → N → N → N) (lv : Nat) :
    Nat → List N → List N → Option (Nat × List N × List N)
  | grp, a1 :: b1 :: c1 :: d1 :: r1, a2 :: b2 :: c2 :: d2 :: r2 =>
    if (a1, b1, c1, d1) ≠ (a2, b2, c2, d2) ∧ H lv grp a1 b1 c1 d1 = H lv grp a2 b2 c2 d2 then
      some (grp, [a1, b1, c1, d1], [a2, b2, c2, d2])
    else
      extractQuadGroupCol H lv (grp + 1) r1 r2
  | _, _, _ => none

theorem extractQuadGroupCol_sound {N : Type} [DecidableEq N] (H : Nat → Nat → N → N → N → N → N) (lv : Nat) :
    ∀ grp xs ys,
      quadGroupHasCol H lv grp xs ys →
      ∃ g a1 b1 c1 d1 a2 b2 c2 d2,
        extractQuadGroupCol H lv grp xs ys = some (g, [a1, b1, c1, d1], [a2, b2, c2, d2]) ∧
        [a2, b2, c2, d2] ≠ [a1, b1, c1, d1] ∧ H lv g a1 b1 c1 d1 = H lv g a2 b2 c2 d2
  | grp, a1 :: b1 :: c1 :: d1 :: r1, a2 :: b2 :: c2 :: d2 :: r2, h => by
    unfold extractQuadGroupCol
    simp only [quadGroupHasCol] at h
    split
    · rename_i hc
      refine ⟨grp, a1, b1, c1, d1, a2, b2, c2, d2, rfl, ?_, hc.2⟩
      intro heq; apply hc.1
      simp only [List.cons.injEq] at heq
      rw [heq.1, heq.2.1, heq.2.2.1, heq.2.2.2.1]
    · rename_i hc
      rcases h with hl | hr
      · exact absurd hl hc
      · exact extractQuadGroupCol_sound H lv (grp + 1) r1 r2 hr
  | _, [], _, h => False.elim h
  | _, [_], _, h => False.elim h
  | _, [_, _], _, h => False.elim h
  | _, [_, _, _], _, h => False.elim h
  | _, _ :: _ :: _ :: _ :: _, [], h => False.elim h
  | _, _ :: _ :: _ :: _ :: _, [_], h => False.elim h
  | _, _ :: _ :: _ :: _ :: _, [_, _], h => False.elim h
  | _, _ :: _ :: _ :: _ :: _, [_, _, _], h => False.elim h

/-- Constructive collision extractor for `chainSuffix` (`0x9`). -/
def extractChainSuffixCol {N : Type} [DecidableEq N] (step : Nat → N → N) :
    Nat → Nat → N → N → Option (Nat × N × N)
  | _, 0, _, _ => none
  | s, rem + 1, x1, x2 =>
    if x1 ≠ x2 ∧ step s x1 = step s x2 then some (s, x1, x2)
    else extractChainSuffixCol step (s + 1) rem (step s x1) (step s x2)

theorem extractChainSuffixCol_sound {N : Type} [DecidableEq N] (step : Nat → N → N) :
    ∀ s rem x1 x2,
      chainSuffixHasCol step s rem x1 x2 →
      ∃ st a1 a2,
        extractChainSuffixCol step s rem x1 x2 = some (st, a1, a2) ∧
        a2 ≠ a1 ∧ step st a1 = step st a2
  | _, 0, _, _, h => False.elim h
  | s, rem + 1, x1, x2, h => by
    unfold extractChainSuffixCol
    simp only [chainSuffixHasCol] at h
    split
    · rename_i hc
      exact ⟨s, x1, x2, rfl, fun heq => hc.1 heq.symm, hc.2⟩
    · rename_i hc
      rcases h with hl | hr
      · exact absurd hl hc
      · exact extractChainSuffixCol_sound step (s + 1) rem (step s x1) (step s x2) hr

/-- Search `Fin n` for the first `Option α` returning `some`. -/
def firstSomeFin {n : Nat} {α : Type} (f : Fin n → Option α) : Option α :=
  (List.finRange n).findSome? f

theorem firstSomeFin_sound {n : Nat} {α : Type} (f : Fin n → Option α) (P : α → Prop)
    (hs : ∀ i w, f i = some w → P w) (hex : ∃ i w, f i = some w) :
    ∃ w, firstSomeFin f = some w ∧ P w := by
  have hgen : ∀ (l : List (Fin n)), (∃ i ∈ l, ∃ w, f i = some w) →
      ∃ w, l.findSome? f = some w ∧ P w := by
    intro l
    induction l with
    | nil => rintro ⟨_, hm, _⟩; cases hm
    | cons a tl ih =>
      rintro ⟨i, hi, w, hfw⟩
      simp only [List.findSome?_cons]
      cases hfa : f a with
      | some w0 => exact ⟨w0, rfl, hs a w0 hfa⟩
      | none =>
        simp only [List.mem_cons] at hi
        rcases hi with rfl | htl
        · rw [hfa] at hfw; cases hfw
        · exact ih ⟨i, htl, w, hfw⟩
  rcases hex with ⟨i, w, hfw⟩
  exact hgen (List.finRange n) ⟨i, List.mem_finRange i, w, hfw⟩

/-- Helper: combine two `Option` extractors (returns first `some`). -/
def orElseOpt {α : Type} : Option α → Option α → Option α
  | some a, _ => some a
  | none,   b => b

theorem orElseOpt_sound {α : Type} (o1 o2 : Option α) (P : α → Prop)
    (h1 : ∀ w, o1 = some w → P w) (h2 : ∀ w, o2 = some w → P w)
    (hex : (∃ w, o1 = some w) ∨ (∃ w, o2 = some w)) :
    ∃ w, orElseOpt o1 o2 = some w ∧ P w := by
  cases ho1 : o1 with
  | some w => exact ⟨w, rfl, h1 w ho1⟩
  | none =>
    rcases hex with ⟨w, hw⟩ | ⟨w, hw⟩
    · rw [ho1] at hw; cases hw
    · exact ⟨w, hw, h2 w hw⟩

/-- **Constructive Logged-Target `SM-TCR` Index Extractor (`B_tcr_extract_witness`):**
Given user `u*`, honest coins `uc`, transcript `Q`, and forgery `(msg, sig)`, deterministically
scans all 6 public domains (`0x5`, `0x6`, `0x7`, `0xB`, `0xA`, `0x9`) and outputs an explicit
`TcrWitness U N` containing the exact logged honest target `(user, dom, tweak, x_hon)` and
colliding forged input `x_for ≠ x_hon`. -/
def B_tcr_extract_witness {U : Nat} {N Seed Msg Opt Rand : Type} [DecidableEq N]
    (Pi : SlincsPrim N Seed Msg Opt Rand) (P : Fin U → Seed) (uc : Fin U → UserCoins N)
    (t : Nat) (uStar : Fin U) (msg : Msg) (sig : Sig128 N Rand) : Option (TcrWitness U N) :=
  let Pu := P uStar
  let ucu := uc uStar
  let flv := forsLeafHashesOf Pi Pu ucu.forsSk
  let (J, fidx) := Pi.hMsg Pu sig.rand msg
  -- (A) FORS 0x5 leaf collision
  let optA : Option (TcrWitness U N) := firstSomeFin fun i : Fin 16 =>
    let xh := ucu.forsSk J i (fidx i)
    let xf := sig.forsSk i
    if xf ≠ xh ∧ Pi.forsLeaf Pu J i.val (fidx i) xf = flv J i (fidx i) then
      some ⟨uStar, .forsLeaf, [J, i.val, fidx i], [xh], [xf]⟩
    else none
  -- (B) FORS 0x6 Merkle collision
  let optB : Option (TcrWitness U N) := firstSomeFin fun i : Fin 16 =>
    match extractMerkleCol (Pi.forsNode Pu J i.val) 0 (fidx i)
        (flv J i (fidx i)) (buildForsAuthFromLeaves Pi Pu flv J i (fidx i))
        (Pi.forsLeaf Pu J i.val (fidx i) (sig.forsSk i)) (sig.forsAuth i) with
    | some (lv, pos, hon, forg) => some ⟨uStar, .forsNode, [J, i.val, lv, pos], hon, forg⟩
    | none => none
  -- (C) FORS 0x7 QuadFold16 collision
  let qfHon := List.ofFn fun i : Fin 16 => buildForsTreeRootFromLeaves Pi Pu flv J i
  let qfFor := List.ofFn fun i : Fin 16 =>
    merkleEval (Pi.forsNode Pu J i.val) 0 (fidx i) (Pi.forsLeaf Pu J i.val (fidx i) (sig.forsSk i)) (sig.forsAuth i)
  let optC : Option (TcrWitness U N) :=
    orElseOpt
      (match extractQuadGroupCol (Pi.forsQuad Pu J) 0 0 qfHon qfFor with
       | some (g, hon, forg) => some ⟨uStar, .forsQuad, [J, 0, g], hon, forg⟩
       | none => none)
      (match extractQuadGroupCol (Pi.forsQuad Pu J) 1 0
          (quadGroup (Pi.forsQuad Pu J) 0 0 qfHon) (quadGroup (Pi.forsQuad Pu J) 0 0 qfFor) with
       | some (g, hon, forg) => some ⟨uStar, .forsQuad, [J, 1, g], hon, forg⟩
       | none => none)
  -- (D) HT layers l ∈ {0,1,2}: 0xB Merkle, 0xA QuadFold64, 0x9 WOTS suffix
  let optD : Option (TcrWitness U N) := firstSomeFin fun l : Fin 3 =>
    let tree := htTree J l
    let leaf := htLeaf J l
    let mHon := honestTargetMsg Pi Pu flv ucu t J l
    let mF   := forgedLayerMsg Pi Pu J fidx sig l
    let wpkHon := hybridWotsPk Pi Pu ucu t l tree leaf mHon
    let wpkFor := verifyWotsPk Pi Pu l tree leaf mF (sig.wotsSig l)
    let optD1 : Option (TcrWitness U N) :=
      match extractMerkleCol (Pi.htNode Pu l.val tree) 0 leaf
          wpkHon (buildHtAuth Pi Pu flv ucu t J l) wpkFor (sig.htAuth l) with
      | some (lv, pos, hon, forg) => some ⟨uStar, .htNode, [l.val, tree, lv, pos], hon, forg⟩
      | none => none
    let wHon := List.ofFn fun c : Fin 64 => hybridWotsEnd Pi Pu ucu t l tree leaf mHon c
    let wFor := List.ofFn fun c : Fin 64 =>
      chainIter (Pi.wotsStep Pu l.val tree leaf c.val) (cutPointOf Pi mF c) (verStepOf Pi mF c) (sig.wotsSig l c)
    let wHon1 := quadGroup (Pi.wotsQuad Pu l.val tree leaf) 0 0 wHon
    let wFor1 := quadGroup (Pi.wotsQuad Pu l.val tree leaf) 0 0 wFor
    let optD2 : Option (TcrWitness U N) :=
      orElseOpt
        (match extractQuadGroupCol (Pi.wotsQuad Pu l.val tree leaf) 0 0 wHon wFor with
         | some (g, hon, forg) => some ⟨uStar, .wotsQuad, [l.val, tree, leaf, 0, g], hon, forg⟩
         | none => none)
        (orElseOpt
          (match extractQuadGroupCol (Pi.wotsQuad Pu l.val tree leaf) 1 0 wHon1 wFor1 with
           | some (g, hon, forg) => some ⟨uStar, .wotsQuad, [l.val, tree, leaf, 1, g], hon, forg⟩
           | none => none)
          (match extractQuadGroupCol (Pi.wotsQuad Pu l.val tree leaf) 2 0
              (quadGroup (Pi.wotsQuad Pu l.val tree leaf) 1 0 wHon1)
              (quadGroup (Pi.wotsQuad Pu l.val tree leaf) 1 0 wFor1) with
           | some (g, hon, forg) => some ⟨uStar, .wotsQuad, [l.val, tree, leaf, 2, g], hon, forg⟩
           | none => none))
    let optD3 : Option (TcrWitness U N) := firstSomeFin fun c : Fin 64 =>
      let dc := cutPointOf Pi mHon c
      let df := cutPointOf Pi mF c
      if df ≤ dc then
        let xh := hybridWotsCut Pi Pu ucu t l tree leaf mHon c
        let xf := chainIter (Pi.wotsStep Pu l.val tree leaf c.val) df (dc - df) (sig.wotsSig l c)
        match extractChainSuffixCol (Pi.wotsStep Pu l.val tree leaf c.val) dc (4 - dc) xh xf with
        | some (st, a1, a2) => some ⟨uStar, .wotsStep, [l.val, tree, leaf, c.val, st], [a1], [a2]⟩
        | none => none
      else none
    orElseOpt optD1 (orElseOpt optD2 optD3)
  orElseOpt optA (orElseOpt optB (orElseOpt optC optD))

theorem extractMerkleCol_only_valid {N : Type} [DecidableEq N] (H : Nat → Nat → N → N → N) :
    ∀ lvl idx c1 p1 c2 p2 res,
      extractMerkleCol H lvl idx c1 p1 c2 p2 = some res →
      ∃ lv pos a1 b1 a2 b2,
        res = (lv, pos, [a1, b1], [a2, b2]) ∧ [a2, b2] ≠ [a1, b1] ∧ H lv pos a1 b1 = H lv pos a2 b2
  | _, _, _, [], _, _, _, h => by simp [extractMerkleCol] at h
  | _, _, _, _ :: _, _, [], _, h => by simp [extractMerkleCol] at h
  | lvl, idx, c1, s1 :: t1, c2, s2 :: t2, res, h => by
    unfold extractMerkleCol at h
    by_cases hev : idx % 2 = 0
    · simp only [hev, ↓reduceIte] at h
      split at h
      · rename_i hc; injection h with heq; subst heq
        refine ⟨lvl + 1, idx / 2, c1, s1, c2, s2, rfl, ?_, hc.2⟩
        intro hne; apply hc.1
        have h1 : c2 = c1 := by injection hne
        have h2 : s2 = s1 := by injection hne with _ ht; injection ht
        rw [h1, h2]
      · exact extractMerkleCol_only_valid H (lvl + 1) (idx / 2) _ t1 _ t2 res h
    · simp only [hev, ↓reduceIte] at h
      split at h
      · rename_i hc; injection h with heq; subst heq
        refine ⟨lvl + 1, idx / 2, s1, c1, s2, c2, rfl, ?_, hc.2⟩
        intro hne; apply hc.1
        have h1 : s2 = s1 := by injection hne
        have h2 : c2 = c1 := by injection hne with _ ht; injection ht
        rw [h1, h2]
      · exact extractMerkleCol_only_valid H (lvl + 1) (idx / 2) _ t1 _ t2 res h

theorem extractQuadGroupCol_only_valid {N : Type} [DecidableEq N] (H : Nat → Nat → N → N → N → N → N) (lv : Nat) :
    ∀ grp xs ys res,
      extractQuadGroupCol H lv grp xs ys = some res →
      ∃ g a1 b1 c1 d1 a2 b2 c2 d2,
        res = (g, [a1, b1, c1, d1], [a2, b2, c2, d2]) ∧
        [a2, b2, c2, d2] ≠ [a1, b1, c1, d1] ∧ H lv g a1 b1 c1 d1 = H lv g a2 b2 c2 d2
  | grp, a1 :: b1 :: c1 :: d1 :: r1, a2 :: b2 :: c2 :: d2 :: r2, res, h => by
    unfold extractQuadGroupCol at h
    split at h
    · rename_i hc; injection h with heq; subst heq
      refine ⟨grp, a1, b1, c1, d1, a2, b2, c2, d2, rfl, ?_, hc.2⟩
      intro hne; apply hc.1
      simp only [List.cons.injEq] at hne
      rw [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1]
    · exact extractQuadGroupCol_only_valid H lv (grp + 1) r1 r2 res h
  | _, [], _, _, h => by simp [extractQuadGroupCol] at h
  | _, [_], _, _, h => by simp [extractQuadGroupCol] at h
  | _, [_, _], _, _, h => by simp [extractQuadGroupCol] at h
  | _, [_, _, _], _, _, h => by simp [extractQuadGroupCol] at h
  | _, _ :: _ :: _ :: _ :: _, [], _, h => by simp [extractQuadGroupCol] at h
  | _, _ :: _ :: _ :: _ :: _, [_], _, h => by simp [extractQuadGroupCol] at h
  | _, _ :: _ :: _ :: _ :: _, [_, _], _, h => by simp [extractQuadGroupCol] at h
  | _, _ :: _ :: _ :: _ :: _, [_, _, _], _, h => by simp [extractQuadGroupCol] at h

theorem extractChainSuffixCol_only_valid {N : Type} [DecidableEq N] (step : Nat → N → N) :
    ∀ s rem x1 x2 res,
      extractChainSuffixCol step s rem x1 x2 = some res →
      ∃ st a1 a2, res = (st, a1, a2) ∧ a2 ≠ a1 ∧ step st a1 = step st a2
  | _, 0, _, _, _, h => by simp [extractChainSuffixCol] at h
  | s, rem + 1, x1, x2, res, h => by
    unfold extractChainSuffixCol at h
    split at h
    · rename_i hc; injection h with heq; subst heq
      exact ⟨s, x1, x2, rfl, fun heq => hc.1 heq.symm, hc.2⟩
    · exact extractChainSuffixCol_only_valid step (s + 1) rem (step s x1) (step s x2) res h

theorem firstSomeFin_only_valid {n : Nat} {α : Type} (f : Fin n → Option α) (P : α → Prop)
    (hs : ∀ i w, f i = some w → P w) : ∀ w, firstSomeFin f = some w → P w := by
  have hgen : ∀ (l : List (Fin n)) w, l.findSome? f = some w → P w := by
    intro l
    induction l with
    | nil => intro w h; cases h
    | cons a tl ih =>
      intro w h; simp only [List.findSome?_cons] at h
      cases hfa : f a with
      | some w0 => rw [hfa] at h; injection h with hw; subst hw; exact hs a w0 hfa
      | none => rw [hfa] at h; exact ih w h
  exact hgen (List.finRange n)

theorem orElseOpt_only_valid {α : Type} (o1 o2 : Option α) (P : α → Prop)
    (h1 : ∀ w, o1 = some w → P w) (h2 : ∀ w, o2 = some w → P w) :
    ∀ w, orElseOpt o1 o2 = some w → P w := by
  intro w hw
  cases ho1 : o1 with
  | some w0 => rw [ho1] at hw; unfold orElseOpt at hw; injection hw with heq; subst heq; exact h1 w0 ho1
  | none => rw [ho1] at hw; unfold orElseOpt at hw; exact h2 w hw

/-- **Theorem (`M31a`, Constructive Logged-Target Extractor Soundness & Completeness):**
Whenever `BadColForUser` holds for user `uStar`, the computable extractor `B_tcr_extract_witness`
deterministically outputs `some w` with a verified `TcrWitnessValid Pi P w`. -/
theorem B_tcr_extract_sound {U : Nat} {N Seed Msg Opt Rand : Type} [DecidableEq N]
    (Pi : SlincsPrim N Seed Msg Opt Rand) (P : Fin U → Seed) (uc : Fin U → UserCoins N)
    (t : Nat) (Q : List (Msg × Sig128 N Rand)) (uStar : Fin U) (msg : Msg) (sig : Sig128 N Rand)
    (hbad : BadColForUser Pi (P uStar) (uc uStar) t Q msg sig) :
    ∃ w : TcrWitness U N,
      B_tcr_extract_witness Pi P uc t uStar msg sig = some w ∧ TcrWitnessValid Pi P w := by
  let Pu := P uStar; let ucu := uc uStar
  let flv := forsLeafHashesOf Pi Pu ucu.forsSk
  let J := (Pi.hMsg Pu sig.rand msg).1; let fidx := (Pi.hMsg Pu sig.rand msg).2
  have hvalidA : ∀ i : Fin 16, ∀ w,
      (if sig.forsSk i ≠ ucu.forsSk J i (fidx i) ∧ Pi.forsLeaf Pu J i.val (fidx i) (sig.forsSk i) = flv J i (fidx i)
       then some ⟨uStar, .forsLeaf, [J, i.val, fidx i], [ucu.forsSk J i (fidx i)], [sig.forsSk i]⟩ else none) = some w →
      TcrWitnessValid Pi P w := by
    intro i w hw; split at hw
    · rename_i hc; injection hw with heq; subst heq
      exact ⟨fun h => hc.1 (by injection h), flv J i (fidx i), rfl, congrArg some hc.2⟩
    · cases hw
  have hvalidB : ∀ i : Fin 16, ∀ w,
      (match extractMerkleCol (Pi.forsNode Pu J i.val) 0 (fidx i)
          (flv J i (fidx i)) (buildForsAuthFromLeaves Pi Pu flv J i (fidx i))
          (Pi.forsLeaf Pu J i.val (fidx i) (sig.forsSk i)) (sig.forsAuth i) with
       | some (lv, pos, hon, forg) => some ⟨uStar, .forsNode, [J, i.val, lv, pos], hon, forg⟩
       | none => none) = some w → TcrWitnessValid Pi P w := by
    intro i w hw
    cases hm : extractMerkleCol (Pi.forsNode Pu J i.val) 0 (fidx i)
        (flv J i (fidx i)) (buildForsAuthFromLeaves Pi Pu flv J i (fidx i))
        (Pi.forsLeaf Pu J i.val (fidx i) (sig.forsSk i)) (sig.forsAuth i) with
    | none => rw [hm] at hw; cases hw
    | some res =>
      rw [hm] at hw
      obtain ⟨lv, pos, a1, b1, a2, b2, rfl, hne, hcol⟩ := extractMerkleCol_only_valid _ _ _ _ _ _ _ _ hm
      injection hw with heq; subst heq
      exact ⟨hne, Pi.forsNode Pu J i.val lv pos a1 b1, rfl, congrArg some hcol.symm⟩
  have hvalidQ16 : ∀ lv xs ys w,
      (match extractQuadGroupCol (Pi.forsQuad Pu J) lv 0 xs ys with
       | some (g, hon, forg) => some ⟨uStar, .forsQuad, [J, lv, g], hon, forg⟩
       | none => none) = some w → TcrWitnessValid Pi P w := by
    intro lv xs ys w hw
    cases hq : extractQuadGroupCol (Pi.forsQuad Pu J) lv 0 xs ys with
    | none => rw [hq] at hw; cases hw
    | some res =>
      rw [hq] at hw
      obtain ⟨g, a1, b1, c1, d1, a2, b2, c2, d2, rfl, hne, hcol⟩ := extractQuadGroupCol_only_valid _ _ _ _ _ _ hq
      injection hw with heq; subst heq
      exact ⟨hne, Pi.forsQuad Pu J lv g a1 b1 c1 d1, rfl, congrArg some hcol.symm⟩
  have hvalidD : ∀ l : Fin 3, ∀ w,
      let tree := htTree J l; let leaf := htLeaf J l
      let mHon := honestTargetMsg Pi Pu flv ucu t J l; let mF := forgedLayerMsg Pi Pu J fidx sig l
      let wpkHon := hybridWotsPk Pi Pu ucu t l tree leaf mHon; let wpkFor := verifyWotsPk Pi Pu l tree leaf mF (sig.wotsSig l)
      let wHon := List.ofFn fun c : Fin 64 => hybridWotsEnd Pi Pu ucu t l tree leaf mHon c
      let wFor := List.ofFn fun c : Fin 64 => chainIter (Pi.wotsStep Pu l.val tree leaf c.val) (cutPointOf Pi mF c) (verStepOf Pi mF c) (sig.wotsSig l c)
      let wHon1 := quadGroup (Pi.wotsQuad Pu l.val tree leaf) 0 0 wHon
      let wFor1 := quadGroup (Pi.wotsQuad Pu l.val tree leaf) 0 0 wFor
      orElseOpt
        (match extractMerkleCol (Pi.htNode Pu l.val tree) 0 leaf wpkHon (buildHtAuth Pi Pu flv ucu t J l) wpkFor (sig.htAuth l) with
         | some (lv, pos, hon, forg) => some ⟨uStar, .htNode, [l.val, tree, lv, pos], hon, forg⟩ | none => none)
        (orElseOpt
          (orElseOpt
            (match extractQuadGroupCol (Pi.wotsQuad Pu l.val tree leaf) 0 0 wHon wFor with
             | some (g, hon, forg) => some ⟨uStar, .wotsQuad, [l.val, tree, leaf, 0, g], hon, forg⟩ | none => none)
            (orElseOpt
              (match extractQuadGroupCol (Pi.wotsQuad Pu l.val tree leaf) 1 0 wHon1 wFor1 with
               | some (g, hon, forg) => some ⟨uStar, .wotsQuad, [l.val, tree, leaf, 1, g], hon, forg⟩ | none => none)
              (match extractQuadGroupCol (Pi.wotsQuad Pu l.val tree leaf) 2 0
                  (quadGroup (Pi.wotsQuad Pu l.val tree leaf) 1 0 wHon1)
                  (quadGroup (Pi.wotsQuad Pu l.val tree leaf) 1 0 wFor1) with
               | some (g, hon, forg) => some ⟨uStar, .wotsQuad, [l.val, tree, leaf, 2, g], hon, forg⟩ | none => none)))
          (firstSomeFin fun c : Fin 64 =>
            let dc := cutPointOf Pi mHon c; let df := cutPointOf Pi mF c
            if df ≤ dc then
              match extractChainSuffixCol (Pi.wotsStep Pu l.val tree leaf c.val) dc (4 - dc)
                  (hybridWotsCut Pi Pu ucu t l tree leaf mHon c)
                  (chainIter (Pi.wotsStep Pu l.val tree leaf c.val) df (dc - df) (sig.wotsSig l c)) with
              | some (st, a1, a2) => some ⟨uStar, .wotsStep, [l.val, tree, leaf, c.val, st], [a1], [a2]⟩ | none => none
            else none)) = some w → TcrWitnessValid Pi P w := by
    intro l w
    let tree := htTree J l; let leaf := htLeaf J l
    have hD1 : ∀ (c1 c2 : N) (p1 p2 : List N) (w : TcrWitness U N), (match extractMerkleCol (Pi.htNode Pu l.val tree) 0 leaf c1 p1 c2 p2 with
        | some (lv, pos, hon, forg) => some ⟨uStar, .htNode, [l.val, tree, lv, pos], hon, forg⟩ | none => none) = some w → TcrWitnessValid Pi P w := by
      intro c1 c2 p1 p2 w hw; cases hm : extractMerkleCol (Pi.htNode Pu l.val tree) 0 leaf c1 p1 c2 p2 with
      | none => rw [hm] at hw; cases hw
      | some res =>
        rw [hm] at hw; obtain ⟨lv, pos, a1, b1, a2, b2, rfl, hne, hcol⟩ := extractMerkleCol_only_valid _ _ _ _ _ _ _ _ hm
        injection hw with heq; subst heq; exact ⟨hne, Pi.htNode Pu l.val tree lv pos a1 b1, rfl, congrArg some hcol.symm⟩
    have hDQ : ∀ lv (xs ys : List N) (w : TcrWitness U N), (match extractQuadGroupCol (Pi.wotsQuad Pu l.val tree leaf) lv 0 xs ys with
        | some (g, hon, forg) => some ⟨uStar, .wotsQuad, [l.val, tree, leaf, lv, g], hon, forg⟩ | none => none) = some w → TcrWitnessValid Pi P w := by
      intro lv xs ys w hw; cases hq : extractQuadGroupCol (Pi.wotsQuad Pu l.val tree leaf) lv 0 xs ys with
      | none => rw [hq] at hw; cases hw
      | some res =>
        rw [hq] at hw; obtain ⟨g, a1, b1, c1, d1, a2, b2, c2, d2, rfl, hne, hcol⟩ := extractQuadGroupCol_only_valid _ _ _ _ _ _ hq
        injection hw with heq; subst heq; exact ⟨hne, Pi.wotsQuad Pu l.val tree leaf lv g a1 b1 c1 d1, rfl, congrArg some hcol.symm⟩
    have hD3 : ∀ c : Fin 64, ∀ w,
        (if cutPointOf Pi (forgedLayerMsg Pi Pu J fidx sig l) c ≤ cutPointOf Pi (honestTargetMsg Pi Pu flv ucu t J l) c then
           match extractChainSuffixCol (Pi.wotsStep Pu l.val tree leaf c.val)
               (cutPointOf Pi (honestTargetMsg Pi Pu flv ucu t J l) c) (4 - cutPointOf Pi (honestTargetMsg Pi Pu flv ucu t J l) c)
               (hybridWotsCut Pi Pu ucu t l tree leaf (honestTargetMsg Pi Pu flv ucu t J l) c)
               (chainIter (Pi.wotsStep Pu l.val tree leaf c.val) (cutPointOf Pi (forgedLayerMsg Pi Pu J fidx sig l) c)
                 (cutPointOf Pi (honestTargetMsg Pi Pu flv ucu t J l) c - cutPointOf Pi (forgedLayerMsg Pi Pu J fidx sig l) c) (sig.wotsSig l c)) with
           | some (st, a1, a2) => some ⟨uStar, .wotsStep, [l.val, tree, leaf, c.val, st], [a1], [a2]⟩ | none => none
         else none) = some w → TcrWitnessValid Pi P w := by
      intro c w hw; split at hw
      · cases hs : extractChainSuffixCol (Pi.wotsStep Pu l.val tree leaf c.val)
            (cutPointOf Pi (honestTargetMsg Pi Pu flv ucu t J l) c) (4 - cutPointOf Pi (honestTargetMsg Pi Pu flv ucu t J l) c)
            (hybridWotsCut Pi Pu ucu t l tree leaf (honestTargetMsg Pi Pu flv ucu t J l) c)
            (chainIter (Pi.wotsStep Pu l.val tree leaf c.val) (cutPointOf Pi (forgedLayerMsg Pi Pu J fidx sig l) c)
              (cutPointOf Pi (honestTargetMsg Pi Pu flv ucu t J l) c - cutPointOf Pi (forgedLayerMsg Pi Pu J fidx sig l) c) (sig.wotsSig l c)) with
        | none => rw [hs] at hw; cases hw
        | some res =>
          rw [hs] at hw; obtain ⟨st, a1, a2, rfl, hne, hcol⟩ := extractChainSuffixCol_only_valid _ _ _ _ _ _ hs
          injection hw with heq; subst heq
          exact ⟨fun h => hne (by injection h), Pi.wotsStep Pu l.val tree leaf c.val st a1, rfl, congrArg some hcol.symm⟩
      · cases hw
    exact orElseOpt_only_valid _ _ _ (hD1 _ _ _ _) (orElseOpt_only_valid _ _ _
      (orElseOpt_only_valid _ _ _ (hDQ 0 _ _) (orElseOpt_only_valid _ _ _ (hDQ 1 _ _) (hDQ 2 _ _)))
      (firstSomeFin_only_valid _ _ hD3)) w
  unfold B_tcr_extract_witness
  dsimp only
  apply orElseOpt_sound _ _ (TcrWitnessValid Pi P) (firstSomeFin_only_valid _ _ hvalidA)
    (orElseOpt_only_valid _ _ _ (firstSomeFin_only_valid _ _ hvalidB)
      (orElseOpt_only_valid _ _ _ (orElseOpt_only_valid _ _ _ (hvalidQ16 0 _ _) (hvalidQ16 1 _ _))
        (firstSomeFin_only_valid _ _ hvalidD)))
  rcases hbad with ⟨i, _, hne, hcol⟩ | ⟨i, hm⟩ | hq16 | ⟨l, hD⟩
  · left
    have hA_i : (if sig.forsSk i ≠ ucu.forsSk J i (fidx i) ∧ Pi.forsLeaf Pu J i.val (fidx i) (sig.forsSk i) = flv J i (fidx i)
        then some (TcrWitness.mk uStar .forsLeaf [J, i.val, fidx i] [ucu.forsSk J i (fidx i)] [sig.forsSk i]) else none) =
        some (TcrWitness.mk uStar .forsLeaf [J, i.val, fidx i] [ucu.forsSk J i (fidx i)] [sig.forsSk i]) := by
      split
      · rfl
      · rename_i h; exact absurd ⟨hne, hcol⟩ h
    obtain ⟨w, hw, _⟩ := firstSomeFin_sound _ (TcrWitnessValid Pi P) hvalidA ⟨i, _, hA_i⟩
    exact ⟨w, hw⟩
  · right
    obtain ⟨w, hw, _⟩ := orElseOpt_sound _ _ (TcrWitnessValid Pi P) (firstSomeFin_only_valid _ _ hvalidB)
      (orElseOpt_only_valid _ _ _ (orElseOpt_only_valid _ _ _ (hvalidQ16 0 _ _) (hvalidQ16 1 _ _))
        (firstSomeFin_only_valid _ _ hvalidD))
      (Or.inl (by
        obtain ⟨lv, pos, a1, b1, a2, b2, hres, _, _⟩ := extractMerkleCol_sound _ _ _ _ _ _ _ hm
        obtain ⟨w, hw, _⟩ := firstSomeFin_sound _ (TcrWitnessValid Pi P) hvalidB
          ⟨i, ⟨uStar, .forsNode, [J, i.val, lv, pos], [a1, b1], [a2, b2]⟩, by rw [hres]⟩
        exact ⟨w, hw⟩))
    exact ⟨w, hw⟩
  · right
    obtain ⟨w, hw, _⟩ := orElseOpt_sound _ _ (TcrWitnessValid Pi P) (firstSomeFin_only_valid _ _ hvalidB)
      (orElseOpt_only_valid _ _ _ (orElseOpt_only_valid _ _ _ (hvalidQ16 0 _ _) (hvalidQ16 1 _ _))
        (firstSomeFin_only_valid _ _ hvalidD))
      (Or.inr (by
        obtain ⟨w, hw, _⟩ := orElseOpt_sound _ _ (TcrWitnessValid Pi P)
          (orElseOpt_only_valid _ _ _ (hvalidQ16 0 _ _) (hvalidQ16 1 _ _))
          (firstSomeFin_only_valid _ _ hvalidD)
          (Or.inl (by
            rcases hq16 with h0 | h1
            · obtain ⟨g, a1, b1, c1, d1, a2, b2, c2, d2, hres, _, _⟩ := extractQuadGroupCol_sound _ _ _ _ _ h0
              obtain ⟨w, hw, _⟩ := orElseOpt_sound _ _ (TcrWitnessValid Pi P) (hvalidQ16 0 _ _) (hvalidQ16 1 _ _)
                (Or.inl ⟨⟨uStar, .forsQuad, [J, 0, g], [a1, b1, c1, d1], [a2, b2, c2, d2]⟩, by rw [hres]⟩)
              exact ⟨w, hw⟩
            · obtain ⟨g, a1, b1, c1, d1, a2, b2, c2, d2, hres, _, _⟩ := extractQuadGroupCol_sound _ _ _ _ _ h1
              obtain ⟨w, hw, _⟩ := orElseOpt_sound _ _ (TcrWitnessValid Pi P) (hvalidQ16 0 _ _) (hvalidQ16 1 _ _)
                (Or.inr ⟨⟨uStar, .forsQuad, [J, 1, g], [a1, b1, c1, d1], [a2, b2, c2, d2]⟩, by rw [hres]⟩)
              exact ⟨w, hw⟩))
        exact ⟨w, hw⟩))
    exact ⟨w, hw⟩
  · right
    obtain ⟨w, hw, _⟩ := orElseOpt_sound _ _ (TcrWitnessValid Pi P) (firstSomeFin_only_valid _ _ hvalidB)
      (orElseOpt_only_valid _ _ _ (orElseOpt_only_valid _ _ _ (hvalidQ16 0 _ _) (hvalidQ16 1 _ _))
        (firstSomeFin_only_valid _ _ hvalidD))
      (Or.inr (by
        obtain ⟨w, hw, _⟩ := orElseOpt_sound _ _ (TcrWitnessValid Pi P)
          (orElseOpt_only_valid _ _ _ (hvalidQ16 0 _ _) (hvalidQ16 1 _ _))
          (firstSomeFin_only_valid _ _ hvalidD)
          (Or.inr (by
            let tree := htTree J l; let leaf := htLeaf J l
            let mHon := honestTargetMsg Pi Pu flv ucu t J l; let mF := forgedLayerMsg Pi Pu J fidx sig l
            let wpkHon := hybridWotsPk Pi Pu ucu t l tree leaf mHon; let wpkFor := verifyWotsPk Pi Pu l tree leaf mF (sig.wotsSig l)
            let wHon := List.ofFn fun c : Fin 64 => hybridWotsEnd Pi Pu ucu t l tree leaf mHon c
            let wFor := List.ofFn fun c : Fin 64 => chainIter (Pi.wotsStep Pu l.val tree leaf c.val) (cutPointOf Pi mF c) (verStepOf Pi mF c) (sig.wotsSig l c)
            let wHon1 := quadGroup (Pi.wotsQuad Pu l.val tree leaf) 0 0 wHon
            let wFor1 := quadGroup (Pi.wotsQuad Pu l.val tree leaf) 0 0 wFor
            have hexD : ∃ w, (orElseOpt
                (match extractMerkleCol (Pi.htNode Pu l.val tree) 0 leaf wpkHon (buildHtAuth Pi Pu flv ucu t J l) wpkFor (sig.htAuth l) with
                 | some (lv, pos, hon, forg) => some (TcrWitness.mk uStar .htNode [l.val, tree, lv, pos] hon forg) | none => none)
                (orElseOpt
                  (orElseOpt
                    (match extractQuadGroupCol (Pi.wotsQuad Pu l.val tree leaf) 0 0 wHon wFor with
                     | some (g, hon, forg) => some (TcrWitness.mk uStar .wotsQuad [l.val, tree, leaf, 0, g] hon forg) | none => none)
                    (orElseOpt
                      (match extractQuadGroupCol (Pi.wotsQuad Pu l.val tree leaf) 1 0 wHon1 wFor1 with
                       | some (g, hon, forg) => some (TcrWitness.mk uStar .wotsQuad [l.val, tree, leaf, 1, g] hon forg) | none => none)
                      (match extractQuadGroupCol (Pi.wotsQuad Pu l.val tree leaf) 2 0
                          (quadGroup (Pi.wotsQuad Pu l.val tree leaf) 1 0 wHon1)
                          (quadGroup (Pi.wotsQuad Pu l.val tree leaf) 1 0 wFor1) with
                       | some (g, hon, forg) => some (TcrWitness.mk uStar .wotsQuad [l.val, tree, leaf, 2, g] hon forg) | none => none)))
                  (firstSomeFin fun c : Fin 64 =>
                    if cutPointOf Pi mF c ≤ cutPointOf Pi mHon c then
                      match extractChainSuffixCol (Pi.wotsStep Pu l.val tree leaf c.val)
                          (cutPointOf Pi mHon c) (4 - cutPointOf Pi mHon c)
                          (hybridWotsCut Pi Pu ucu t l tree leaf mHon c)
                          (chainIter (Pi.wotsStep Pu l.val tree leaf c.val)
                            (cutPointOf Pi mF c) (cutPointOf Pi mHon c - cutPointOf Pi mF c) (sig.wotsSig l c)) with
                      | some (st, a1, a2) => some (TcrWitness.mk uStar .wotsStep [l.val, tree, leaf, c.val, st] [a1] [a2]) | none => none
                    else none))) = some w := by
              have hOrSome : ∀ (o1 o2 : Option (TcrWitness U N)), (∃ w, o1 = some w) ∨ (∃ w, o2 = some w) → ∃ w, orElseOpt o1 o2 = some w := by
                intro o1 o2 h
                cases o1 with
                | some w => exact ⟨w, rfl⟩
                | none =>
                  rcases h with ⟨w, hw⟩ | ⟨w, hw⟩
                  · cases hw
                  · exact ⟨w, by unfold orElseOpt; exact hw⟩
              rcases hD with hM | hQ | ⟨c, hle, hS⟩
              · obtain ⟨lv, pos, a1, b1, a2, b2, hres, _, _⟩ := extractMerkleCol_sound _ _ _ _ _ _ _ hM
                exact hOrSome _ _ (Or.inl ⟨TcrWitness.mk uStar .htNode [l.val, tree, lv, pos] [a1, b1] [a2, b2], by rw [hres]⟩)
              · apply hOrSome _ _; right; apply hOrSome _ _; left
                rcases hQ with h0 | h1 | h2
                · obtain ⟨g, a1, b1, c1, d1, a2, b2, c2, d2, hres, _, _⟩ := extractQuadGroupCol_sound _ _ _ _ _ h0
                  exact hOrSome _ _ (Or.inl ⟨TcrWitness.mk uStar .wotsQuad [l.val, tree, leaf, 0, g] [a1, b1, c1, d1] [a2, b2, c2, d2], by rw [hres]⟩)
                · obtain ⟨g, a1, b1, c1, d1, a2, b2, c2, d2, hres, _, _⟩ := extractQuadGroupCol_sound _ _ _ _ _ h1
                  exact hOrSome _ _ (Or.inr (hOrSome _ _ (Or.inl ⟨TcrWitness.mk uStar .wotsQuad [l.val, tree, leaf, 1, g] [a1, b1, c1, d1] [a2, b2, c2, d2], by rw [hres]⟩)))
                · obtain ⟨g, a1, b1, c1, d1, a2, b2, c2, d2, hres, _, _⟩ := extractQuadGroupCol_sound _ _ _ _ _ h2
                  exact hOrSome _ _ (Or.inr (hOrSome _ _ (Or.inr ⟨TcrWitness.mk uStar .wotsQuad [l.val, tree, leaf, 2, g] [a1, b1, c1, d1] [a2, b2, c2, d2], by rw [hres]⟩)))
              · apply hOrSome _ _; right; apply hOrSome _ _; right
                obtain ⟨st, a1, a2, hres, _, _⟩ := extractChainSuffixCol_sound _ _ _ _ _ hS
                have hcc : (if cutPointOf Pi mF c ≤ cutPointOf Pi mHon c then
                    match extractChainSuffixCol (Pi.wotsStep Pu l.val tree leaf c.val)
                        (cutPointOf Pi mHon c) (4 - cutPointOf Pi mHon c)
                        (hybridWotsCut Pi Pu ucu t l tree leaf mHon c)
                        (chainIter (Pi.wotsStep Pu l.val tree leaf c.val)
                          (cutPointOf Pi mF c) (cutPointOf Pi mHon c - cutPointOf Pi mF c) (sig.wotsSig l c)) with
                    | some (st, a1, a2) => some (TcrWitness.mk uStar .wotsStep [l.val, tree, leaf, c.val, st] [a1] [a2]) | none => none
                  else none) = some (TcrWitness.mk uStar .wotsStep [l.val, tree, leaf, c.val, st] [a1] [a2]) := by
                  split
                  · rw [hres]
                  · rename_i hn; exact absurd hle hn
                obtain ⟨w, hw, _⟩ := firstSomeFin_sound (fun c : Fin 64 =>
                    if cutPointOf Pi mF c ≤ cutPointOf Pi mHon c then
                      match extractChainSuffixCol (Pi.wotsStep Pu l.val tree leaf c.val)
                          (cutPointOf Pi mHon c) (4 - cutPointOf Pi mHon c)
                          (hybridWotsCut Pi Pu ucu t l tree leaf mHon c)
                          (chainIter (Pi.wotsStep Pu l.val tree leaf c.val)
                            (cutPointOf Pi mF c) (cutPointOf Pi mHon c - cutPointOf Pi mF c) (sig.wotsSig l c)) with
                      | some (st, a1, a2) => some (TcrWitness.mk uStar .wotsStep [l.val, tree, leaf, c.val, st] [a1] [a2]) | none => none
                    else none) (fun _ => True) (fun _ _ _ => trivial) ⟨c, _, hcc⟩
                exact ⟨w, hw⟩
            rcases hexD with ⟨w0, hw0⟩
            obtain ⟨w, hw, _⟩ := firstSomeFin_sound _ (TcrWitnessValid Pi P) hvalidD ⟨l, w0, hw0⟩
            exact ⟨w, hw⟩))
        exact ⟨w, hw⟩))
    exact ⟨w, hw⟩

/-- **Corollary (`M31b`, `GameSmTcrWin_extracts_witness`):**
Every winning execution of the 2-phase blind `SM-TCR` game deterministically extracts a concrete
valid `TcrWitness U N` targeting an honest Phase-1 input. -/
theorem GameSmTcrWin_extracts_witness {U : Nat} {N Seed Msg Opt Rand : Type} [DecidableEq N]
    (Pi : SlincsPrim N Seed Msg Opt Rand) (tp : MuTape U N Seed Msg Opt Rand)
    (A : MuAdv U N Seed Msg Rand) (BadSeed : (Fin U → Seed) → Prop)
    (hwin : GameSmTcrWin Pi tp A BadSeed) :
    let ex := B_tcr_phase2_exec Pi.hMsg A tp.P
      (B_tcr_phase1 Pi.defNode (cutPointOf Pi) (realSmTcrOracle Pi tp.P) tp.uc) tp.uc (idealPrfMsgOracle tp)
    ∃ w : TcrWitness U N,
      B_tcr_extract_witness Pi tp.P tp.uc 0 ex.2.1 ex.2.2.1 ex.2.2.2 = some w ∧
      TcrWitnessValid Pi tp.P w := by
  exact B_tcr_extract_sound Pi tp.P tp.uc 0 _ _ _ _ hwin.2

/-! ### `M32` (Gap iii): Symbolic Structural Derivation of `C_all`, `C_pub`, and
    `KeyGen` Directly from Tree Recursion (All 3 Suites `SLINCS-128`/`144`/`160`) -/

/-- Recursive internal-node count of a height-`h` binary Merkle tree matching `merkleBuild`. -/
def merkleInternalCount : Nat → Nat
  | 0 => 0
  | h + 1 => 2 * merkleInternalCount h + 1

theorem merkleInternalCount_eq (h : Nat) : merkleInternalCount h = 2 ^ h - 1 := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [merkleInternalCount, ih, Nat.pow_succ]
    have hpos : 1 ≤ 2 ^ h := Nat.pow_pos (by decide)
    omega

/-- Recursive 4-ary `QuadFold` call count matching `quadFold16` (`n = 16 -> 5`) and `quadFold64` (`n = 64 -> 21`). -/
def quadFoldCalls : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n ≤ 1 then 0 else (n / 4) + quadFoldCalls fuel (n / 4)

/-- Recursive 3-ary `TriFold` call count matching `triGroup` (`n = 18 -> 9`, `72 -> 36`, `81 -> 40`). -/
def triFoldCalls : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n ≤ 1 then 0 else (n / 3 + if n % 3 = 2 then 1 else 0) + triFoldCalls fuel ((n + 2) / 3)

/-- Parameters for full-tree setup and KeyGen counts. -/
structure SuiteTreeParams where
  h0 : Nat
  h1 : Nat
  h2 : Nat
  k  : Nat
  a  : Nat
  L  : Nat
  w  : Nat
  dualFors : Bool
  dualWots : Bool
  forsFold : Nat
  wotsFold : Nat

def forsTreePubCalls (p : SuiteTreeParams) : Nat :=
  p.k * (2 ^ p.a + merkleInternalCount p.a) + p.forsFold

def forsTreePrfCalls (p : SuiteTreeParams) : Nat :=
  p.k * (if p.dualFors then 2 ^ (p.a - 1) else 2 ^ p.a)

def wotsKeyPubCalls (p : SuiteTreeParams) : Nat :=
  p.L * (p.w - 1) + p.wotsFold

def wotsKeyPrfCalls (p : SuiteTreeParams) : Nat :=
  if p.dualWots then p.L / 2 else p.L

def htLayerPubCalls (p : SuiteTreeParams) (h nTrees : Nat) : Nat :=
  nTrees * (2 ^ h * wotsKeyPubCalls p + merkleInternalCount h)

def htLayerPrfCalls (p : SuiteTreeParams) (h nTrees : Nat) : Nat :=
  nTrees * (2 ^ h * wotsKeyPrfCalls p)

/-- Total public Phase-1 `B_tcr` calls `C_pub` across all `2^{h0+h1+h2}` FORS slots and 3 HT layers. -/
def cPubStructural (p : SuiteTreeParams) : Nat :=
  2 ^ (p.h0 + p.h1 + p.h2) * forsTreePubCalls p +
  htLayerPubCalls p p.h0 (2 ^ (p.h1 + p.h2)) +
  htLayerPubCalls p p.h1 (2 ^ p.h2) +
  htLayerPubCalls p p.h2 1

/-- Total full-tree setup calls `C_all` (incl. `0xC` `SK_PRF` + all FORS/WOTS PRFs + all public hashes). -/
def cAllStructural (p : SuiteTreeParams) : Nat :=
  1 +
  2 ^ (p.h0 + p.h1 + p.h2) * (forsTreePrfCalls p + forsTreePubCalls p) +
  (htLayerPrfCalls p p.h0 (2 ^ (p.h1 + p.h2)) + htLayerPubCalls p p.h0 (2 ^ (p.h1 + p.h2))) +
  (htLayerPrfCalls p p.h1 (2 ^ p.h2) + htLayerPubCalls p p.h1 (2 ^ p.h2)) +
  (htLayerPrfCalls p p.h2 1 + htLayerPubCalls p p.h2 1)

/-- Exact top-layer `KeyGen` call count (single Layer-2 tree of height `h2`, matching `keyGenTopG0`). -/
def keyGenStructural (p : SuiteTreeParams) : Nat :=
  htLayerPrfCalls p p.h2 1 + htLayerPubCalls p p.h2 1

def paramsSlincs128 : SuiteTreeParams :=
  { h0 := 8, h1 := 8, h2 := 14, k := 16, a := 11, L := 64, w := 5,
    dualFors := true, dualWots := true,
    forsFold := quadFoldCalls 5 16, wotsFold := quadFoldCalls 5 64 }

def paramsSlincs144 : SuiteTreeParams :=
  { h0 := 8, h1 := 8, h2 := 14, k := 18, a := 11, L := 72, w := 5,
    dualFors := false, dualWots := false,
    forsFold := triFoldCalls 6 18, wotsFold := triFoldCalls 6 72 }

def paramsSlincs160 : SuiteTreeParams :=
  { h0 := 8, h1 := 8, h2 := 14, k := 18, a := 12, L := 81, w := 5,
    dualFors := false, dualWots := false,
    forsFold := triFoldCalls 6 18, wotsFold := triFoldCalls 6 81 }

set_option exponentiation.threshold 520 in
/-- **Theorem (`M32`, Symbolic Structural `C_all`, `C_pub`, `KeyGen`, and `U = 10^15` Setup Margins):**
Derives the EXACT `SLINCS-128`/`144`/`160` constants symbolically from the recursive tree structure
and connects them to `SlincsV2.Fors.pk_seed_mu_separation_and_setup_1e15`. -/
theorem structural_cAll_and_keygen_exact :
    -- Exact folding call counts from recursion
    quadFoldCalls 5 16 = 5 ∧ quadFoldCalls 5 64 = 21 ∧
    triFoldCalls 6 18 = 9 ∧ triFoldCalls 6 72 = 36 ∧ triFoldCalls 6 81 = 40 ∧
    -- Exact `C_all` full-tree setup counts (all 3 suites)
    cAllStructural paramsSlincs128 = 88283280130048 ∧
    cAllStructural paramsSlincs144 = 119165535059968 ∧
    cAllStructural paramsSlincs160 = 237965610532864 ∧
    -- Exact `C_pub` public-only Phase-1 `B_tcr` call counts
    cPubStructural paramsSlincs128 = 70656599605247 ∧
    cPubStructural paramsSlincs144 = 79505503879167 ∧
    cPubStructural paramsSlincs160 = 158713459179519 ∧
    -- Exact `KeyGen` call counts (all 3 suites)
    keyGenStructural paramsSlincs128 = 5079039 ∧
    keyGenStructural paramsSlincs144 = 6504447 ∧
    keyGenStructural paramsSlincs160 = 7307263 ∧
    -- Direct composition with `U = 10^15` multi-user setup margins
    10 ^ 15 * cAllStructural paramsSlincs128 * 2 ^ 31 < 2 ^ 128 ∧
    10 ^ 15 * cAllStructural paramsSlincs144 * 2 ^ 47 < 2 ^ 144 ∧
    10 ^ 15 * cAllStructural paramsSlincs160 * 2 ^ 62 < 2 ^ 160 := by
  have hbase :
      quadFoldCalls 5 16 = 5 ∧ quadFoldCalls 5 64 = 21 ∧
      triFoldCalls 6 18 = 9 ∧ triFoldCalls 6 72 = 36 ∧ triFoldCalls 6 81 = 40 ∧
      cAllStructural paramsSlincs128 = 88283280130048 ∧
      cAllStructural paramsSlincs144 = 119165535059968 ∧
      cAllStructural paramsSlincs160 = 237965610532864 ∧
      cPubStructural paramsSlincs128 = 70656599605247 ∧
      cPubStructural paramsSlincs144 = 79505503879167 ∧
      cPubStructural paramsSlincs160 = 158713459179519 ∧
      keyGenStructural paramsSlincs128 = 5079039 ∧
      keyGenStructural paramsSlincs144 = 6504447 ∧
      keyGenStructural paramsSlincs160 = 7307263 := by decide
  have h1e15 := SlincsV2.Fors.pk_seed_mu_separation_and_setup_1e15
  rcases hbase with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, ?_, ?_, ?_⟩
  · rw [h6]; exact h1e15.2.2.2.1
  · rw [h7]; exact h1e15.2.2.2.2.1
  · rw [h8]; exact h1e15.2.2.2.2.2

end SlincsV2Prob

-- Kernel dependencies of the selected theorems.
#print axioms SlincsV2Prob.dist_bind_assoc
#print axioms SlincsV2Prob.dist_bind_comm
#print axioms SlincsV2Prob.dist_bind_unused
#print axioms SlincsV2Prob.countProp_expandDist
#print axioms SlincsV2Prob.expBadSeed_probEq_prod
#print axioms SlincsV2Prob.expG0Lazy_probEq_prod
#print axioms SlincsV2Prob.expPrfSReal_probEq_prod
#print axioms SlincsV2Prob.expG1_probEq_prod
#print axioms SlincsV2Prob.expPrfMsgReal_probEq_prod
#print axioms SlincsV2Prob.expPrfMsgIdeal_probEq_prod
#print axioms SlincsV2Prob.expSmTcr_probEq_prod
#print axioms SlincsV2Prob.expUd1Real_probEq_prod
#print axioms SlincsV2Prob.expUd1Ideal_probEq_prod
#print axioms SlincsV2Prob.expUd2Real_probEq_prod
#print axioms SlincsV2Prob.expUd2Ideal_probEq_prod
#print axioms SlincsV2Prob.expUd3Real_probEq_prod
#print axioms SlincsV2Prob.expUd3Ideal_probEq_prod
#print axioms SlincsV2Prob.expSmPre_probEq_prod
#print axioms SlincsV2Prob.expSmOpre_probEq_prod
#print axioms SlincsV2Prob.expItsr_probEq_prod
#print axioms SlincsV2Prob.slincs128_distributional_mu_suf_cma
#print axioms SlincsV2Prob.oneBall_negAssoc
#print axioms SlincsV2Prob.negAssoc_indep_add
#print axioms SlincsV2Prob.multinomial_negAssoc
#print axioms SlincsV2Prob.negAssoc_prod_le
#print axioms SlincsV2Prob.multinomial_coord_mgf_eq
#print axioms SlincsV2Prob.multinomial_joint_mgf_bound
#print axioms SlincsV2Prob.fors_cutoff_split
#print axioms SlincsV2Prob.markov_pow_tail
#print axioms SlincsV2Prob.multinomial_fors_survival_prod
#print axioms SlincsV2Prob.wotsMtBytes_inj
#print axioms SlincsV2Prob.slincs128_concrete_cns_byte_dist_mu_suf_cma
#print axioms SlincsV2Prob.badSeed_pair_bound
#print axioms SlincsV2Prob.badSeed_triple_bound
#print axioms SlincsV2Prob.badSeed_slincs128_1e15_prob
#print axioms SlincsV2Prob.B_tcr_extract_sound
#print axioms SlincsV2Prob.GameSmTcrWin_extracts_witness
#print axioms SlincsV2Prob.merkleInternalCount_eq
#print axioms SlincsV2Prob.structural_cAll_and_keygen_exact
