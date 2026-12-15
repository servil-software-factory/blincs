import Residency
open Aeneas Aeneas.Std Result rust_host
open SlincsV2EndToEnd SlincsV2Prob Sample Capped
namespace Source.Optimized.Loans
open Desktop
noncomputable section

inductive Client | root | standalone

def Client.check (c : Client) (e : Services) := match c with
  | .root => @rust_intake.host (board e)
  | .standalone => @rust_intake.standalone (board e)

/-- Real trait decoders in both clients, with a domain guard for lists too long
    even to be represented in the slice semantics. No 48/6656 test in Lean. -/
theorem accepts {e : Services} (c : Client) (h : Matches e) (h64 : System.Platform.numBits = 64)
    (k : List UInt8) (m : Msg) (s : List UInt8) :
    present (c.check e) h64 k m s ↔ Blincs.Game.api.accepts k m s := by
  have eq : present (c.check e) h64 = (rust e fresh h64).accepts := by
    cases c
    · exact (decoders h h64).1
    · exact (decoders h h64).2
  rw [eq]
  exact ((refines h fresh h64).accept k m s).trans (Blincs.Game.refines.accept k m s).symm

variable {U n per : Nat} {e : Services}

/-- The key and imprint tapes have the meaning used by the byte experiment.
    All keys are generated before signing. Both workspaces persist across
    keys and queries; the public key and replies use `as_bytes`. -/
def forges (c : Client) (e : Services) (h64 : System.Platform.numBits = 64) (q : Thread) : Event U Msg n per :=
  fun (a,t,_) =>
    ∃ bank v, populate e U t.skSeed t.P q = some (bank,v) ∧
      ∃ r u, play e h64 bank t.opt v 0 [] (a.play (fun i => published e (bank i))) = some (r,u) ∧
        present (c.check e) h64 (published e (bank r.2.1)) r.2.2.1 r.2.2.2 ∧
        ∀ reply, ((r.2.1,r.2.2.1),reply) ∉ r.1.2

/-- Trial-by-trial equality of fresh-message events at the two actual source
    interfaces. No reduction loss, probability, or randomness law here. -/
theorem game (c : Client) (h : Matches e) (h64 : System.Platform.numBits = 64) (q : Thread) (hq : Live q)
    (z : Trial U Msg n per) : forges c e h64 q z ↔ Blincs.Game.forges z := by
  rcases z with ⟨a,t,g⟩
  obtain ⟨bank,v,r,u,setup,_,keys,trace,_,lean⟩ := transcript h h64 t.skSeed t.P t.opt q hq a.play
  have init : ∀ i, Blincs.Game.api.boot (t.skSeed i) (t.P i) = some (reference t.skSeed t.P i) :=
    fun i => Blincs.keygen_ok _ _
  constructor
  · rintro ⟨b,v',hb,r',u',run,ok,fr⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (hb.symm.trans setup))
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (run.symm.trans trace))
    rw [keys,accepts c h h64] at ok
    exact ⟨_,init,_,lean,ok,fr⟩
  · rintro ⟨b,hb,r',run,ok,fr⟩
    have same : b = reference t.skSeed t.P := funext fun i => Option.some.inj ((hb i).symm.trans (init i))
    subst b
    have outcome := Option.some.inj (run.symm.trans lean)
    subst r'
    exact ⟨_,_,setup,_,_,trace,by rw [keys,accepts c h h64];exact ok,fr⟩

theorem bound (c : Client) (h : Matches e) (h64 : System.Platform.numBits = 64) (q : Thread) (hq : Live q)
    (coins : FinDist (Player U Msg n per)) (cap : Cap) (hu : U ≤ 10^15) (hc : 0 < totalW coins) :
    let d := runs alphabet coins; let T := totalW d; let G := mass d (good cap);let den := denominator cap
    0 < G ∧ mass d (forges c e h64 q) * G * den ≤
      numerator U cap * T * G + prfs Blincs.Spec.P d * G * den + post Blincs.Spec.P d cap * T * den := by
  intro d T G den
  rw [mass_congr d (forges c e h64 q) Blincs.Game.forges (game c h h64 q hq)]
  exact Blincs.Game.euf_bound coins cap hu hc

/-- Deployment budget specialization, not a numerical claim about the gaps.
    `start` comes from the extracted constructors; see `starts`. -/
theorem deployment (c : Client) (h64 : System.Platform.numBits = 64)
    (coins : FinDist (Player U Msg (U * 10^9) (10^9))) (cap : Cap) (hu : U ≤ 10^15) (hc : 0 < totalW coins) :
    let d := runs alphabet coins; let T := totalW d; let G := mass d (good cap);let den := denominator cap
    0 < G ∧ mass d (forges c concrete h64 start) * G * den ≤
      numerator U cap * T * G + prfs Blincs.Spec.P d * G * den + post Blincs.Spec.P d cap * T * den :=
  bound c matchesConcrete h64 start live_start coins cap hu hc
end
end Source.Optimized.Loans
#print axioms Source.Optimized.Loans.game
#print axioms Source.Optimized.Loans.bound
#print axioms Source.Optimized.Loans.deployment
