import Initialize
open Aeneas Aeneas.Std Result rust_startup
open SlincsV2EndToEnd SlincsV2Prob Sample Capped
namespace Source.Startup
open Optimized

/-- For this stronger form one need only supply the computational part of
    the lower-level assumptions. No `ensure` field or recorded platform from
    the parameter `g` is required to be correct. -/
def Computes (g : rust_office.Gears) : Prop := Hardware.Lower {g with ensure := ok ()}

/-- The runtime hands the exact word written by the CAS to subsequent reads.
    This is a single uncontended trace after successful self-test. `wanted`
    is a *candidate* observation: `observed` proves it is uniquely forced. -/
def boot (g : rust_office.Gears) (pid : I32) (hi : U8) (p : Platform) (n : Usize) (wanted : U16) :
    Result rust_office.Gears := do
  @self_test.ensure (cold pid hi p n wanted)
  let a ← @platform.Platform.detect (warm wanted)
  ok {g with ensure := @self_test.ensure (warm wanted), detected := station a}

@[instance_reducible] def after (g : rust_office.Gears) (hi : U8) (p : Platform) : rust_office.Gears :=
  {g with ensure := @self_test.ensure (warm (register hi (code p))), detected := station p}

theorem observed (g : rust_office.Gears) (pid : I32) (hi : U8) (p : Platform) (n : Usize) (x : U16)
    (g' : rust_office.Gears) : boot g pid hi p n x = ok g' ↔ x = register hi (code p) ∧ g' = after g hi p := by
  unfold boot
  rw [start]
  split
  · rename_i h;subst x
    simp only [bind_ok,detect,ok.injEq,true_and]
    exact eq_comm
  · rename_i h;rw [bind_fail];simp [fail_not_ok,Ne.symm h]

/-- Pointwise refinement of both operations that the library wrapper slices
    initially treated as replies, assuming subsequent reads see publication. -/
theorem replies (g : rust_office.Gears) (pid : I32) (hi hi' : U8) (p : Platform) (n : Usize) :
    let r := after g hi p
    @rust_office.platform.Platform.detect r = (do
      let a ← @platform.Platform.detect (warm (register hi' (code p)))
      ok (station a)) ∧
    @rust_office.self_test.ensure r = @self_test.ensure (warm (register hi' (code p))) ∧
    @rust_office.initialize r = @self_test.ensure (cold pid hi p n (register hi (code p))) := by
  intro r
  have ready : @rust_office.self_test.ensure r = ok () := reused hi p
  rw [detect,bind_ok,ready,reused,start,ite_eq_left rfl]
  exact ⟨rfl,rfl,ready⟩

theorem linked {g : rust_office.Gears} (h : Computes g) (hi : U8) (p : Platform) : Hardware.Lower (after g hi p) := by
  unfold after
  rw [reused]
  unfold Computes at h
  exact ⟨h.each,h.cold⟩

theorem activation (g : rust_office.Gears) (pid : I32) (hi : U8) (p : Platform) (n : Usize) :
    (@platform.Platform.detect (cold pid hi p n (register hi (code p))) = fail .panic) ∧
    boot g pid hi p n (register hi (code p)) = ok (after g hi p) ∧
    @rust_office.platform.Platform.detect (after g hi p) = ok (station p) :=
  ⟨premature ..,(observed ..).mpr ⟨rfl,rfl⟩,rfl⟩

/-- Non-vacuity: monitor + deployed methods + the pure lower model, for
    either returned architecture and either observed busy flag. -/
theorem value (p : Platform) (pid : I32) (hi : U8) (busy : Bool) (n : Usize) (b : Hardware.Policy) :
    let g := Hardware.Values.model (station p) busy
    ∃ x g', boot g pid hi p n x = ok g' ∧ Hardware.Lower g' ∧ Hardware.linked g' b = concrete := by
  intro g
  have same : after g hi p = g := by unfold after;rw [reused];rfl
  refine ⟨register hi (code p),g,?_,Hardware.Values.lower (station p) busy,Hardware.model_eq _ _ _⟩
  exact (activation g pid hi p n).2.1.trans (congrArg ok same)

/-- The startup monitor covers the first, uncontended, successful winner and
    subsequent valid reads. Success of run_checks and the atomic observations
    remain external. This is not a once-barrier or scheduler verification. -/
theorem ready_bound {U n per : Nat} {g : rust_office.Gears} (h : Computes g) (pid : I32) (hi : U8)
    (p : Platform) (checked : Usize) (policy : Hardware.Policy) (c : Loans.Client) (h64 : System.Platform.numBits = 64)
    (coins : FinDist (Player U Msg n per)) (cap : Cap) (hu : U ≤ 10^15) (hc : 0 < totalW coins) :
    ∃ x g', boot g pid hi p checked x = ok g' ∧
      let d := runs alphabet coins; let T := totalW d; let G := mass d (good cap);let den := denominator cap
      0 < G ∧ mass d (Loans.forges c (Hardware.linked g' policy) h64 Loans.start) * G * den ≤
        numerator U cap * T * G + prfs Blincs.Spec.P d * G * den + post Blincs.Spec.P d cap * T * den :=
  ⟨_,_,(activation g pid hi p checked).2.1,Hardware.mu_euf (linked h hi p) policy c h64 coins cap hu hc⟩
end Source.Startup
#print axioms Source.Startup.observed
#print axioms Source.Startup.replies
#print axioms Source.Startup.activation
#print axioms Source.Startup.value
#print axioms Source.Startup.ready_bound
