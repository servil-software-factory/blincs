import SlincsV2Prob

/-!
Finite version of the worst-user calculation (Theorem 2). All probabilities
are kept over common denominators. We use a rational base (R+1)/R and a
free threshold T instead of real exp and log; the real-variable version is
in slincs_v2_mu_na.ml. No independence of openings conditional on occupancy
is needed. The experiment starts with independent multinomial count
vectors; a side distribution may depend arbitrarily on those counts.
-/
namespace SlincsV2Prob

/-- A fresh product on a finite coordinate set. The empty product has one outcome. -/
def iid {α : Type} (d : FinDist α) : (n : Nat) → FinDist (Fin n → α)
  | 0 => dPure Fin.elim0
  | n+1 => dMap (dProd d (iid d n)) fun (a,v) => Fin.cases a v

theorem weight_iid {α : Type} (d : FinDist α) (n : Nat) : totalW (iid d n) = totalW d ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iid,totalW_map,totalW_prod,ih,Nat.pow_succ,Nat.mul_comm]

theorem iid_marginal {α : Type} (d : FinDist α) (f : α → Nat) (n : Nat) (i : Fin n) :
    expNat (iid d n) (fun v => f (v i)) * totalW d = totalW (iid d n) * expNat d f := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [iid,expNat_map,expNat_prod,totalW_map,totalW_prod]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cases_zero,expNat_const,expNat_mul_const_left]
      ac_rfl
    · simp only [Fin.cases_succ,expNat_const]
      rw [Nat.mul_assoc,ih]; ac_rfl

theorem exp_indicator {α : Type} (d : FinDist α) (P : α → Prop) [DecidablePred P] :
    expNat d (fun x => if P x then 1 else 0) = mass d P := by
  induction d with
  | nil => rfl
  | cons p t ih => rw [expNat_cons,mass_cons,ih]; by_cases h : P p.2 <;> simp [h]

theorem mass_rectangle {α β : Type} (d : FinDist α) (e : FinDist β)
    (p : α → Prop) (q : β → Prop) :
    mass (dProd d e) (fun ab => p ab.1 ∧ q ab.2) = mass d p * mass e q := by
  classical
  rw [← exp_indicator, expNat_prod]
  suffices h : ∀ a, expNat e (fun b => if p a ∧ q b then 1 else 0) =
      (if p a then 1 else 0) * mass e q by
    simp only [h,expNat_mul_const_right,exp_indicator]
  intro a
  by_cases hp : p a
  · simp only [hp, true_and, ↓reduceIte, Nat.one_mul,exp_indicator]
  · simp [hp,expNat_const]

theorem uniform_hits {s : Nat} (l : List (Fin s)) :
    mass (unifFin s) (fun j => j ∈ l) ≤ l.length := by
  induction l with
  | nil =>
    simp only [List.not_mem_nil,List.length_nil]
    induction (unifFin s) with
    | nil => exact Nat.le_refl 0
    | cons p t ih => rw [mass_cons]; simp; omega
  | cons a t ih =>
    simp only [List.mem_cons,List.length_cons]
    exact Nat.le_trans (mass_or_le _ (· = a) (fun j => j ∈ t)) (by rw [mass_unifFin_eq]; omega)

/-- Number of fresh k-tuples covered, out of s^k. Each log may repeat indices. -/
noncomputable def covered {s k : Nat} (l : Fin k → List (Fin s)) :=
  mass (iid (unifFin s) k) (fun v => ∀ a, v a ∈ l a)

def cover (s k r : Nat) := min s r ^ k

theorem covered_le {s k r : Nat} (l : Fin k → List (Fin s))
    (hl : ∀ a, (l a).length ≤ r) : covered l ≤ cover s k r := by
  induction k with
  | zero => exact Nat.le_trans (mass_le_totalW _ _) (Nat.le_refl 1)
  | succ k ih =>
    let rest := fun a : Fin k => l a.succ
    have h0 : mass (unifFin s) (fun j => j ∈ l 0) ≤ min s r := by
      rw [Nat.le_min]; constructor
      · simpa only [totalW_unifFin] using mass_le_totalW (unifFin s) (fun j => j ∈ l 0)
      · exact Nat.le_trans (uniform_hits _) (hl 0)
    unfold covered
    rw [iid,mass_map]
    have heq : ∀ z : Fin s × (Fin k → Fin s),
        (∀ a, Fin.cases z.1 z.2 a ∈ l a) ↔ (z.1 ∈ l 0 ∧ ∀ a, z.2 a ∈ rest a) := by
      intro z
      exact ⟨fun h => ⟨h 0, fun a => h a.succ⟩,fun h => Fin.cases h.1 h.2⟩
    rw [mass_congr _ _ _ heq, mass_rectangle _ _ (fun j => j ∈ l 0)
      (fun v : Fin k → Fin s => ∀ a, v a ∈ rest a),cover,Nat.pow_succ,Nat.mul_comm (min s r ^ k)]
    exact Nat.mul_le_mul h0 (ih rest (fun a => hl a.succ))

def slotLaw (b q : Nat) := multinomialDist (unifFin b) q

theorem weight_slotLaw (b q : Nat) : totalW (slotLaw b q) = b ^ q := by
  rw [slotLaw,totalW_multinomialDist,totalW_unifFin]

/-- Exact binomial expectation numerator over b^q, conditioning on the last throw. -/
def binTest (b : Nat) : Nat → (Nat → Nat) → Nat
  | 0, f => f 0
  | q+1, f => binTest b q (fun r => f (r+1) + (b-1) * f r)

theorem uniform_step {b : Nat} (j : Fin b) (r : Nat) (f : Nat → Nat) :
    expNat (unifFin b) (fun i => f (r + unitVec i j)) = f (r+1) + (b-1)*f r := by
  have step (d : FinDist (Fin b)) :
      expNat d (fun i => f (r + unitVec i j)) =
       mass d (· = j) * f (r+1) + (totalW d - mass d (· = j))*f r := by
    induction d with
    | nil => simp [expNat,mass,totalW]
    | cons p t ih =>
      rw [expNat_cons,ih,mass_cons,totalW_cons]
      have hle := mass_le_totalW t (· = j)
      by_cases h : p.2 = j
      · simp only [h,unitVec,↓reduceIte,Nat.add_mul,Nat.add_sub_add_left]; omega
      · have hs : p.1 + totalW t - mass t (· = j) = p.1 + (totalW t - mass t (· = j)) := by omega
        simp only [h, Ne.symm h,unitVec,↓reduceIte,Nat.zero_add,Nat.add_zero,hs,Nat.add_mul]; omega
  rw [step,totalW_unifFin,mass_unifFin_eq,Nat.one_mul]

theorem slot_binomial {b : Nat} (j : Fin b) (q : Nat) (f : Nat → Nat) :
    expNat (slotLaw b q) (fun x => f (x j)) = binTest b q f := by
  induction q generalizing f with
  | zero => simp [slotLaw,multinomialDist,expNat,dPure,binTest,vecZero]
  | succ q ih =>
    change expNat (dVecAdd (slotLaw b q) (dMap (unifFin b) unitVec)) _ = _
    simp only [dVecAdd,expNat_map,expNat_prod,vecAdd,uniform_step,binTest]
    exact ih (fun r => f (r+1)+(b-1)*f r)

section Sums
variable {b : Nat}

def segSum : (n : Nat) → n ≤ b → (Fin b → Nat) → Nat
  | 0, _, _ => 0
  | n+1, hn, f => segSum n (Nat.le_of_succ_le hn) f + f ⟨n, hn⟩

def sumAll (f : Fin b → Nat) := segSum b (Nat.le_refl b) f

theorem sum_dom (i : Fin b) (f : Fin b → Nat) : f i ≤ sumAll f := by
  have gen (m : Nat) (hm : m ≤ b) (hi : i.val < m) : f i ≤ segSum m hm f := by
    induction m with
    | zero => omega
    | succ n ih =>
      rw [segSum]
      by_cases h : i.val < n
      · exact Nat.le_trans (ih (by omega) h) (Nat.le_add_right _ _)
      · have heq : i = ⟨n,hm⟩ := Fin.ext (show i.val = n by omega)
        rw [heq]; exact Nat.le_add_left _ _
  exact gen b (Nat.le_refl b) i.isLt

theorem sum_mono {f g : Fin b → Nat} (hle : ∀ i, f i ≤ g i) : sumAll f ≤ sumAll g := by
  have gen (m : Nat) (hm : m ≤ b) : segSum m hm f ≤ segSum m hm g := by
    induction m with
    | zero => exact Nat.le_refl _
    | succ n ih => exact Nat.add_le_add (ih (by omega)) (hle _)
  exact gen b (Nat.le_refl b)

theorem sum_add (f g : Fin b → Nat) : sumAll (fun i => f i + g i) = sumAll f + sumAll g := by
  have gen (m : Nat) (hm : m ≤ b) : segSum m hm (fun i => f i + g i) = segSum m hm f + segSum m hm g := by
    induction m with
    | zero => rfl
    | succ n ih => simp only [segSum,ih]; omega
  exact gen b (Nat.le_refl b)

theorem sum_exp {α : Type} (d : FinDist α) (f : α → Fin b → Nat) :
    expNat d (fun v => sumAll (f v)) = sumAll (fun j => expNat d (fun v => f v j)) := by
  have gen (m : Nat) (hm : m ≤ b) :
      expNat d (fun v => segSum m hm (f v)) = segSum m hm (fun j => expNat d (fun v => f v j)) := by
    induction m with
    | zero => simp [segSum,expNat_const]
    | succ n ih => simp only [segSum,expNat_add,ih]
  exact gen b (Nat.le_refl b)

theorem sum_const (c : Nat) : sumAll (fun _ : Fin b => c) = b*c := by
  have gen (m : Nat) (hm : m ≤ b) : segSum m hm (fun _ => c) = m*c := by
    induction m with
    | zero => simp [segSum]
    | succ n ih => simp [segSum,ih,Nat.succ_mul]
  exact gen b (Nat.le_refl b)

theorem sum_mul (f : Fin b → Nat) (k : Nat) : sumAll f * k = sumAll (fun j => f j * k) := by
  have gen (m : Nat) (hm : m ≤ b) : segSum m hm f * k = segSum m hm (fun j => f j*k) := by
    induction m with
    | zero => simp [segSum]
    | succ n ih => simp [segSum,ih,Nat.add_mul]
  exact gen b (Nat.le_refl b)

def pay (w : Nat → Nat) (x : BinVec b) := sumAll fun j => w (x j)
def mult (h : Nat → Nat) (x : BinVec b) := finProd b (Nat.le_refl b) fun j => h (x j)

theorem pay_mean (b q : Nat) (w : Nat → Nat) :
    expNat (slotLaw b q) (pay w) = b * binTest b q w := by
  unfold pay
  rw [sum_exp, ← sum_const]; congr 1; funext j; exact slot_binomial j q w

theorem product_mgf (b q : Nat) (h : Nat → Nat) (hh : ∀ r s, r ≤ s → h r ≤ h s) :
    expNat (slotLaw b q) (mult h) * (b^q)^b ≤ b^q * binTest b q h ^ b := by
  have hn := negAssoc_prod_le (slotLaw b q) (multinomial_negAssoc (unifFin b) q)
    (fun _ => h) (fun _ => hh) b (Nat.le_refl b)
  have prod (m : Nat) (hm : m ≤ b) :
      finProd m hm (fun j => expNat (slotLaw b q) (fun x => h (x j))) = binTest b q h ^ m := by
    induction m with
    | zero => rfl
    | succ n ih => rw [finProd,ih,slot_binomial,Nat.pow_succ]
  rw [prod,weight_slotLaw] at hn
  exact hn

theorem iid_sum {α : Type} (d : FinDist α) (f : α → Nat) (u : Nat) :
    expNat (iid d u) (fun us => sumAll (fun i => f (us i))) * totalW d =
    u * (totalW (iid d u) * expNat d f) := by
  rw [sum_exp, sum_mul, ← sum_const]; congr 1; funext i; exact iid_marginal d f u i
end Sums

/-- Count all successful fresh queries (slot, tuple), out of b*s^k. -/
noncomputable def hitCount {b k s : Nat} (l : Fin b → Fin k → List (Fin s)) :=
  mass (dProd (unifFin b) (iid (unifFin s) k)) (fun jv => ∀ a, jv.2 a ∈ l jv.1 a)

theorem sum_uniform (b : Nat) (f : Fin b → Nat) : expNat (unifFin b) f = sumAll f := by
  have gen (n : Nat) (hn : n ≤ b) :
      expNat (unifFin n) (fun i => f ⟨i.val,Nat.lt_of_lt_of_le i.isLt hn⟩) = segSum n hn f := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [unifFin, expNat_cons,expNat_map,segSum]; simp only [Nat.one_mul]
      rw [Nat.add_comm]; exact congrArg (· + f ⟨n,hn⟩) (ih (Nat.le_of_succ_le hn))
  exact gen b (Nat.le_refl b)

theorem hit_le {b k s : Nat} (l : Fin b → Fin k → List (Fin s)) (x : BinVec b)
    (hl : ∀ j a, (l j a).length ≤ x j) : hitCount l ≤ pay (cover s k) x := by
  rw [hitCount,mass_prod,sum_uniform]
  exact sum_mono (fun j => covered_le (l j) (hl j))

/-! Geometric tangent at an arbitrary integer T. This is the division-free
counterpart of applying the supporting line of exp to the maximum. -/
theorem geo_above (R n : Nat) : (R+n) * R^n ≤ R * (R+1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ,Nat.pow_succ,← Nat.mul_assoc R ((R+1)^n)]
    refine Nat.le_trans ?_ (Nat.mul_le_mul_right (R+1) ih)
    rw [← Nat.mul_assoc,Nat.mul_right_comm _ (R^n),Nat.mul_right_comm (R+n) (R^n)]
    apply Nat.mul_le_mul_right
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]; omega

theorem geo_below (R n : Nat) : R * (R+1)^n ≤ n * (R+1)^n + R * R^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have m := Nat.mul_le_mul_right R ih
    rw [Nat.add_mul] at m
    rw [Nat.pow_succ,Nat.pow_succ, Nat.mul_succ ((R+1)^n),Nat.mul_add,
        ← Nat.mul_assoc R ((R+1)^n),← Nat.mul_assoc R (R^n), Nat.succ_mul,
        Nat.mul_add n,← Nat.mul_assoc n, Nat.mul_comm R ((R+1)^n)]
    rw [Nat.mul_comm R ((R+1)^n)] at m
    omega

theorem geo_cross (R T y : Nat) :
    (R+y)*((R+1)^T * R^y) ≤ T*((R+1)^T * R^y) + R*((R+1)^y * R^T) := by
  by_cases ht : T ≤ y
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [show R+(T+n) = T+(R+n) by omega,Nat.add_mul, Nat.pow_add, Nat.pow_add]
    apply Nat.add_le_add_left
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using
      Nat.mul_le_mul_right ((R+1)^T * R^T) (geo_above R n)
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge ht)
    rw [Nat.pow_add,Nat.pow_add,Nat.add_comm R y,Nat.add_mul,Nat.add_mul,Nat.add_assoc]
    apply Nat.add_le_add_left
    have h := Nat.mul_le_mul_right ((R+1)^y * R^y) (geo_below R n)
    rw [Nat.add_mul] at h
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h

def geom (R L v : Nat) := (R+1)^v * R^(L-v)

theorem geom_mono (R L : Nat) {v w : Nat} (h : v ≤ w) (hw : w ≤ L) : geom R L v ≤ geom R L w := by
  have hpow := Nat.pow_le_pow_left (Nat.le_succ R) (w-v)
  unfold geom
  conv => lhs; rw [show L-v = (w-v)+(L-w) by omega,Nat.pow_add]
  conv => rhs; lhs; rw [show w = v+(w-v) by omega,Nat.pow_add]
  rw [Nat.mul_assoc ((R+1)^v) ((R+1)^(w-v))]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow)

theorem geom_prod {b : Nat} (R L : Nat) (f : Fin b → Nat) (hf : ∀ i, f i ≤ L) :
    finProd b (Nat.le_refl b) (fun i => geom R L (f i)) = geom R (b*L) (sumAll f) ∧
    sumAll f ≤ b*L := by
  have gen (m : Nat) (hm : m ≤ b) :
      finProd m hm (fun i => geom R L (f i)) = geom R (m*L) (segSum m hm f) ∧
      segSum m hm f ≤ m*L := by
    induction m with
    | zero => simp [geom,segSum,finProd]
    | succ n ih =>
      obtain ⟨e,h⟩ := ih (by omega)
      have h1 := hf ⟨n,hm⟩
      rw [finProd,segSum,e,Nat.succ_mul]
      refine ⟨?_,Nat.add_le_add h h1⟩
      unfold geom
      rw [Nat.mul_mul_mul_comm,← Nat.pow_add,← Nat.pow_add]
      congr 2; omega
  exact gen b (Nat.le_refl b)

theorem geom_tangent (R T y K : Nat) (hr : R ≤ T) (hy : y ≤ K) :
    (R+1)^T * R^K * y ≤ (T-R) * ((R+1)^T * R^K) + R * R^T * geom R K y := by
  have eq : T = (T-R)+R := by omega
  have h := geo_cross R T y
  rw [Nat.add_mul] at h
  conv at h => rhs; lhs; lhs; rw [eq]
  rw [Nat.add_mul] at h
  have h1 := Nat.mul_le_mul_right (R^(K-y)) (Nat.le_of_add_le_add_left (a := R*((R+1)^T*R^y))
    (show R*((R+1)^T*R^y) + y*((R+1)^T*R^y) ≤ R*((R+1)^T*R^y) +
      ((T-R)*((R+1)^T*R^y) + R*((R+1)^y*R^T)) by omega))
  rw [Nat.add_mul] at h1
  have e : R^K = R^y * R^(K-y) := by rw [← Nat.pow_add, Nat.add_sub_of_le hy]
  unfold geom; rw [e]
  simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h1

def clip (h : Nat → Nat) (c r : Nat) := h (min r c)
def spill (h : Nat → Nat) (c r : Nat) := if c < r then h r else 0

theorem max_pointwise {b k s u : Nat} (R T c : Nat) (hr : R ≤ T)
    (x : Fin u → BinVec b) (i : Fin u) (l : Fin b → Fin k → List (Fin s))
    (hl : ∀ j a, (l j a).length ≤ x i j) :
    let g := cover s k
    let L := g c
    let A := (R+1)^T * R^(b*L)
    let H := fun r => geom R L (clip g c r)
    A * hitCount l ≤ (T-R)*A + R*R^T * sumAll (fun z => mult H (x z)) +
                      A * sumAll (fun z => pay (spill g c) (x z)) := by
  intro g L A H
  have hsplit : hitCount l ≤ pay (clip g c) (x i) + pay (spill g c) (x i) := by
    apply Nat.le_trans (hit_le l (x i) hl)
    unfold pay; rw [← sum_add]
    apply sum_mono; intro j
    by_cases h : c < x i j
    · simp [spill,h,g]
    · simp [clip,spill,h,Nat.min_eq_left (Nat.le_of_not_lt h),g]
  have hc (j : Fin b) : clip g c (x i j) ≤ L := by
    apply Nat.pow_le_pow_left
    omega
  have hp := geom_prod R L (fun j => clip g c (x i j)) hc
  have h1 : A * pay (clip g c) (x i) ≤ (T-R)*A + R*R^T * mult H (x i) := by
    unfold mult H; rw [hp.1]; exact geom_tangent R T _ _ hr hp.2
  have h2 := Nat.mul_le_mul_left A hsplit
  rw [Nat.mul_add] at h2
  exact Nat.le_trans h2 (Nat.add_le_add
    (Nat.le_trans h1 (Nat.add_le_add_left (Nat.mul_le_mul_left _ (sum_dom i (fun z => mult H (x z)))) _))
    (Nat.mul_le_mul_left _ (sum_dom i (fun z => pay (spill g c) (x z)))))

/-- Worst-user coverage. Divide both sides by Z*A*D*D^b*b*s^k, where
Z is the mass of the U-user experiment. The payoff is in units of 1/s^k;
the right side uses only two single-bin Binomial(q,1/b) transforms. The
selector can depend on the entire array, including all users' openings. -/
theorem fors_mu_na_geometric {b k s u : Nat} (q c R T : Nat)
    (hR : 0 < R) (hr : R ≤ T)
    (pick : (Fin u → BinVec b) → Fin u)
    (log : (Fin u → BinVec b) → Fin u → Fin b → Fin k → List (Fin s))
    (hl : ∀ x i j a, (log x i j a).length ≤ x i j) :
    let g := cover s k
    let L := g c
    let A := (R+1)^T * R^(b*L)
    let H := fun r => geom R L (clip g c r)
    let d := iid (slotLaw b q) u
    let D := b^q
    0 < A ∧ A * expNat d (fun x => hitCount (log x (pick x))) * (D*D^b) ≤
      totalW d * ((T-R)*A * (D*D^b) + R*R^T*u*D * binTest b q H ^ b +
                    A*u*(b*binTest b q (spill g c))*D^b) := by
  intro g L A H d D
  refine ⟨Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.pow_pos hR), ?_⟩
  have hm (r v : Nat) (h : r ≤ v) : H r ≤ H v := by
    apply geom_mono <;> apply Nat.pow_le_pow_left <;> omega
  have hn := product_mgf b q H hm
  have he := expNat_mono d _ _ (fun x => max_pointwise R T c hr x (pick x) _ (hl x (pick x)))
  change expNat d (fun x => A * hitCount (log x (pick x))) ≤ expNat d (fun x =>
    (T-R)*A + R*R^T*sumAll (fun i => mult H (x i)) + A*sumAll (fun i => pay (spill g c) (x i))) at he
  rw [expNat_mul_const_left,expNat_add,expNat_add,expNat_const,
      expNat_mul_const_left,expNat_mul_const_left] at he
  have mg := iid_sum (slotLaw b q) (mult H) u
  have tl := iid_sum (slotLaw b q) (pay (spill g c)) u
  rw [weight_slotLaw] at mg tl
  rw [pay_mean] at tl
  refine Nat.le_trans (Nat.mul_le_mul_right _ he) ?_
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_add (totalW d),Nat.mul_add (totalW d)]
  apply Nat.add_le_add
  · apply Nat.add_le_add
    · exact Nat.le_of_eq (by ac_rfl)
    · rw [← Nat.mul_assoc _ D, Nat.mul_assoc (R*R^T),mg]
      have h := Nat.mul_le_mul_left (R*R^T*u*totalW d) hn
      unfold d D at *
      simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h
  · rw [← Nat.mul_assoc _ D, Nat.mul_assoc A,tl]
    exact Nat.le_of_eq (by unfold d; ac_rfl)

/-- A bounded natural-valued payoff attains a maximum even if its
index type is not finite. -/
private theorem maximizer {Y : Type} [Nonempty Y] (f : Y → Nat) (n : Nat) (h : ∀ y, f y ≤ n) :
    ∃ z, ∀ y, f y ≤ f z := by
  induction n with
  | zero => exact ⟨Classical.choice inferInstance,fun y => Nat.le_trans (h y) (Nat.zero_le _)⟩
  | succ n ih =>
    by_cases he : ∃ y, f y = n+1
    · obtain ⟨z,hz⟩ := he; exact ⟨z,fun y => hz.symm ▸ h y⟩
    · exact ih (fun y => Nat.le_of_lt_succ (Nat.lt_of_le_of_ne (h y) (fun e => he ⟨y,e⟩)))

/-- Conditional coins may encode the order of slot draws, the sampled
leaves, early stopping, and the selection of a user. Equal total weight
ensures binding the conditional laws does not reweight the occupancies. -/
theorem fors_mu_na_side {Y : Type} [Nonempty Y] {b k s u : Nat} (q c R T W : Nat)
    (hR : 0 < R) (hr : R ≤ T)
    (side : (Fin u → BinVec b) → FinDist Y) (hw : ∀ x, totalW (side x) = W)
    (pick : (Fin u → BinVec b) → Y → Fin u)
    (log : (Fin u → BinVec b) → Y → Fin u → Fin b → Fin k → List (Fin s))
    (hl : ∀ x y i j a, (log x y i j a).length ≤ x i j) :
    let g := cover s k; let L := g c; let A := (R+1)^T * R^(b*L)
    let H := fun r => geom R L (clip g c r)
    let d := iid (slotLaw b q) u; let D := b^q
    0 < A ∧ A * expNat d (fun x => expNat (side x) (fun y => hitCount (log x y (pick x y)))) * (D*D^b) ≤
      W * (totalW d * ((T-R)*A * (D*D^b) + R*R^T*u*D * binTest b q H ^ b +
                    A*u*(b*binTest b q (spill g c))*D^b)) := by
  intro g L A H d D
  let f := fun x y => hitCount (log x y (pick x y))
  have mx (x : Fin u → BinVec b) := maximizer (f x)
    (totalW (dProd (unifFin b) (iid (unifFin s) k))) (fun _ => mass_le_totalW _ _)
  let z := fun x => Classical.choose (mx x)
  have e (x : Fin u → BinVec b) : expNat (side x) (f x) ≤ W * f x (z x) := by
    rw [← hw x,← expNat_const]; exact expNat_mono _ _ _ (Classical.choose_spec (mx x))
  have h := fors_mu_na_geometric q c R T hR hr (fun x => pick x (z x))
    (fun x => log x (z x)) (fun x => hl x (z x))
  refine ⟨h.1,Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left A (expNat_mono d _ _ e))) ?_⟩
  rw [expNat_mul_const_left,Nat.mul_left_comm A W,Nat.mul_assoc W]
  exact Nat.mul_le_mul_left W h.2
end SlincsV2Prob

#print axioms SlincsV2Prob.iid_marginal
#print axioms SlincsV2Prob.covered_le
#print axioms SlincsV2Prob.hit_le
#print axioms SlincsV2Prob.slot_binomial
#print axioms SlincsV2Prob.product_mgf
#print axioms SlincsV2Prob.geom_tangent
#print axioms SlincsV2Prob.max_pointwise
#print axioms SlincsV2Prob.fors_mu_na_geometric
#print axioms SlincsV2Prob.fors_mu_na_side
