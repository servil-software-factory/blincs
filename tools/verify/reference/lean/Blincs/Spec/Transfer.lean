import SlincsV2Wire

/-! A conditional transport theorem for the *published* r2 byte game.
    No Rust extraction is assumed to exist. Refines is the outstanding contract
    on the deterministic, well-provisioned implementation with explicit coins.
    Observable errors, entropy sources and cost are separate obligations. -/
namespace Review.Transfer
open SlincsV2EndToEnd SlincsV2Prob SlincsV2Prob.Capped SlincsV2Prob.Sample
abbrev Raw := List UInt8
abbrev Query (u : Nat) := Fin u × Msg
abbrev Output (u : Nat) := Fin u × Msg × Raw
abbrev Log (u : Nat) := List (Query u × Raw)
abbrev Result (u : Nat) := (Nat × Log u) × Output u

-- State can include the cache, scratch, counters, etc. The tapes are inputs.
structure API (S : Type) where
  boot : Seed → Seed → Option S
  vk : S → Raw
  issue : S → Seed → Msg → Option (S × Raw)
  accepts : Raw → Msg → Raw → Prop

def pk (P : Prim Msg) (sk p : Seed) : Raw :=
  concreteEncVK (p, keyGenTopG0 P p (P.prfWots sk))

def sig (P : Prim Msg) (sk p o : Seed) (m : Msg) : Raw :=
  let r := P.prfMsg (P.prfSkPrf sk p) o m
  concreteEncSig (signLazyG0 P p (P.prfFors sk) (P.prfWots sk) r m)

def valid (P : Prim Msg) : Raw → Msg → Raw → Prop :=
  verifyBytes P concreteDecVK concreteDecSig

variable {S : Type} {U n per : Nat}

/-- Success obligations, not partial correctness: no `none` on legal
    inputs. Verify is quantified over *all* byte strings. -/
structure Refines (P : Prim Msg) (I : API S) (R : Seed → Seed → S → Prop) : Prop where
  boot : ∀ sk p, ∃ z, I.boot sk p = some z ∧ R sk p z
  vk : ∀ sk p z, R sk p z → I.vk z = pk P sk p
  issue : ∀ sk p z o m, R sk p z → ∃ z', I.issue z o m = some (z', sig P sk p o m) ∧ R sk p z'
  accept : ∀ k m s, I.accepts k m s ↔ valid P k m s

def execute (I : API S) (o : Nat → Seed) : (Fin U → S) → Nat → Log U →
    OracleStrat (Query U) Raw (Output U) → Option (Result U)
  | _, i, h, .done out => some ((i,h),out)
  | bank, i, h, .ask q k =>
    match I.issue (bank q.1) (o i) q.2 with
    | none => none
    | some (z, reply) =>
      execute I o (fun u => if u = q.1 then z else bank u) (i+1) ((q,reply)::h) (k reply)

def fresh (r : Result U) : Prop :=
  ∀ q ∈ userHistory r.1.2 r.2.1, ¬(q.1 = r.2.2.1 ∧ q.2 = r.2.2.2)

def wins (I : API S) : Event U Msg n per := fun (a,t,_) =>
  ∃ b : Fin U → S, (∀ u, I.boot (t.skSeed u) (t.P u) = some (b u)) ∧
    ∃ e, execute I t.opt b 0 [] (a.play (fun u => I.vk (b u))) = some e ∧
      I.accepts (I.vk (b e.2.1)) e.2.2.1 e.2.2.2 ∧ fresh e

variable {P : Prim Msg} {I : API S} {R : Seed → Seed → S → Prop}

theorem trace (r : Refines P I R) (sk p : Fin U → Seed) (o : Nat → Seed)
    (b : Fin U → S) (h : ∀ u, R (sk u) (p u) (b u)) (i : Nat) (l : Log U)
    (a : OracleStrat (Query U) Raw (Output U)) :
    execute I o b i l a = some (runOracle (logOracle (fun j (q : Query U) =>
      sig P (sk q.1) (p q.1) (o j) q.2)) (i,l) a) := by
  induction a generalizing b i l with
  | done _ => rfl
  | ask q k ih =>
    obtain ⟨z,reply,hz⟩ := r.issue _ _ _ (o i) q.2 (h q.1)
    simp only [execute,reply,runOracle,logOracle]
    apply ih
    intro u; by_cases e : u = q.1
    · subst u; simp only [ite_true]; exact hz
    · simp only [ite_eq_right e]; exact h u

theorem wins_iff (r : Refines P I R) (z : Trial U Msg n per) :
    wins I z ↔ byteWin P z := by
  rcases z with ⟨a,t,g⟩
  have make := fun u => r.boot (t.skSeed u) (t.P u)
  let b := fun u => Classical.choose (make u)
  have boot : ∀ u, I.boot (t.skSeed u) (t.P u) = some (b u) :=
    fun u => (Classical.choose_spec (make u)).1
  have inv : ∀ u, R (t.skSeed u) (t.P u) (b u) := fun u => (Classical.choose_spec (make u)).2
  let v := fun u => pk P (t.skSeed u) (t.P u)
  have hv : ∀ u, I.vk (b u) = v u := fun u => r.vk _ _ _ (inv u)
  let e := runOracle (logOracle (fun j (q : Query U) =>
    sig P (t.skSeed q.1) (t.P q.1) (t.opt j) q.2)) (0,[]) (a.play v)
  have ex : execute I t.opt b 0 [] (a.play (fun u => I.vk (b u))) = some e := by
    rw [funext hv]; exact trace r _ _ _ _ inv _ _ _
  change _ ↔ valid P (v e.2.1) e.2.2.1 e.2.2.2 ∧ fresh e
  constructor
  · rintro ⟨b',hb',e',he',ok,fr⟩
    have eq : b' = b := funext fun u => Option.some.inj ((hb' u).symm.trans (boot u))
    subst b'
    have eq' : e' = e := Option.some.inj (he'.symm.trans ex)
    subst e'; rw [hv] at ok
    exact ⟨(r.accept _ _ _).mp ok,fr⟩
  · rintro ⟨ok,fr⟩
    exact ⟨b,boot,e,ex,by rw [hv]; exact (r.accept _ _ _).mpr ok,fr⟩

/-- Exactly the published nine-gap inequality with the implementation event. -/
theorem implementation_bound (H : Short) (D : Seed → Raw → Seed)
    (r : Refines (packed H D) I R) (c : FinDist (Player U Msg n per)) (cap : Cap)
    (hu : U ≤ 10^15) (hc : 0 < totalW c) :
    let d := runs alphabet c; let p := packed H D
    let T := totalW d; let G := mass d (good cap); let B := denominator cap
    0 < G ∧ mass d (wins I) * G * B ≤
      numerator U cap * T * G + prfs p d * G * B + post p d cap * T * B := by
  intro d p T G B
  rw [mass_congr d (wins I) (byteWin p) (wins_iff r)]
  exact slincs128_packed_capped_mu_suf_cma cap H D c hu hc

-- Satisfiability check only: identity adapter, NOT the Rust instantiation.
def reference (P : Prim Msg) : API (Seed × Seed) where
  boot sk p := some (sk,p)
  vk x := pk P x.1 x.2
  issue x o m := some (x,sig P x.1 x.2 o m)
  accepts := valid P

theorem reference_ok (p : Prim Msg) : Refines p (reference p) (fun sk k x => x = (sk,k)) where
  boot s k := ⟨(s,k),rfl,rfl⟩
  vk := by rintro s k _ rfl; rfl
  issue := by rintro s k _ o m rfl; exact ⟨_,rfl,rfl⟩
  accept := by intros; rfl
end Review.Transfer

#print axioms Review.Transfer.trace
#print axioms Review.Transfer.wins_iff
#print axioms Review.Transfer.implementation_bound
#print axioms Review.Transfer.reference_ok
