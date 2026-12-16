import ProfileTrial
import ProfileStartup

/-! Normal returns in the release experiment. As on dev, freshness means
    a fresh *message for this user*, not a fresh (message, signature) pair.
    The reduction terms, distributions and user limits are unchanged. -/
open Aeneas Aeneas.Std Result
open SlincsV2EndToEnd SlincsV2Prob Sample Capped
namespace Source.Profile.Game
open Optimized
open Optimized.Loans (Thread Client Live reference)
noncomputable section

set_option maxRecDepth 20000
set_option maxHeartbeats 800000

def check (c : Client) (e : Services) := match c with
  | .root => @rust_intake.release.host (Intake.install e)
  | .standalone => @rust_intake.release.standalone (Intake.install e)

variable {U n per : Nat} {e : Services}

theorem accepts (c : Client) (h : Matches e) (h64 : System.Platform.numBits = 64)
    (k : List UInt8) (m : Msg) (s : List UInt8) :
    present (check c e) h64 k m s ↔ Blincs.Game.api.accepts k m s := by
  have eq : check c e = c.check e := by
    cases c
    · exact (Intake.methods h).1
    · exact (Intake.methods h).2
  rw [eq,Loans.accepts c h h64]

def forges (c : Client) (e : Services) (h64 : System.Platform.numBits = 64) (q : Thread) :
    Event U Msg n per := fun (a,t,_) =>
  ∃ bank v, Trial.populate e U t.skSeed t.P q = some (bank,v) ∧
    ∃ r u, Trial.play e h64 bank t.opt v 0 [] (a.play (fun i => Trial.published e (bank i))) = some (r,u) ∧
      present (check c e) h64 (Trial.published e (bank r.2.1)) r.2.2.1 r.2.2.2 ∧
      ∀ reply, ((r.2.1,r.2.2.1),reply) ∉ r.1.2

/-- Include actual scratch construction, not an assumed live starting pool. -/
def fresh (c : Client) (e : Services) (h64 : System.Platform.numBits = 64) : Event U Msg n per :=
  fun z => ∃ q, Memory.prepare = ok (Loans.pool q) ∧ forges c e h64 q z

theorem game (c : Client) (h : Matches e) (h64 : System.Platform.numBits = 64)
    (q : Thread) (hq : Live q) (z : Trial U Msg n per) :
    forges c e h64 q z ↔ Blincs.Game.forges z := by
  rcases z with ⟨a,t,g⟩
  obtain ⟨bank,v,r,u,setup,_,keys,trace,_,lean⟩ := Trial.transcript h h64 t.skSeed t.P t.opt q hq a.play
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

theorem same_event (c : Client) (h : Matches e) (h64 : System.Platform.numBits = 64)
    (z : Trial U Msg n per) : fresh c e h64 z ↔ Blincs.Game.forges z := by
  rw [← game c h h64 Loans.start Loans.live_start z]
  constructor
  · rintro ⟨q,init,forged⟩
    have eq := ok_injective (init.symm.trans Memory.start)
    have same : q = Loans.start := congrArg (fun p : rust_farms.Pool => (⟨p.upper,p.forest⟩ : Thread)) eq
    exact same ▸ forged
  · exact fun h => ⟨_,Memory.start,h⟩

/-- No new slack or primitive assumptions relative to the dev theorem. -/
theorem mu_euf {g : rust_office.Gears} (h : Hardware.Lower g) (b : Hardware.Policy) (c : Client)
    (h64 : System.Platform.numBits = 64) (coins : FinDist (Player U Msg n per)) (cap : Cap)
    (hu : U ≤ 10^15) (hc : 0 < totalW coins) :
    let d := runs alphabet coins; let T := totalW d; let G := mass d (good cap); let den := denominator cap
    0 < G ∧ mass d (fresh c (Office.linked g b) h64) * G * den ≤
      numerator U cap * T * G + prfs Blincs.Spec.P d * G * den + post Blincs.Spec.P d cap * T * den := by
  intro d T G den
  rw [mass_congr d _ Blincs.Game.forges (same_event c (Office.law h b) h64)]
  exact Blincs.Game.euf_bound coins cap hu hc

/-- Instantiate the ten external operations with their mathematical
    values, including the uncontended monitored initialization trace.
    This is not a probability estimate or a proof of native instructions. -/
theorem deployment (p : Source.Startup.Platform) (pid : I32) (hi : U8) (busy : Bool) (checked : Usize)
    (b : Hardware.Policy) (c : Client) (h64 : System.Platform.numBits = 64)
    (coins : FinDist (Player U Msg (U * 10^9) (10^9))) (cap : Cap) (hu : U ≤ 10^15) (hc : 0 < totalW coins) :
    let g := Hardware.Values.model (Source.Startup.station p) busy
    ∃ x g', Startup.boot g pid hi p checked x = ok g' ∧
      let d := runs alphabet coins; let T := totalW d; let G := mass d (good cap); let den := denominator cap
      0 < G ∧ mass d (fresh c (Office.linked g' b) h64) * G * den ≤
        numerator U cap * T * G + prfs Blincs.Spec.P d * G * den + post Blincs.Spec.P d cap * T * den := by
  obtain ⟨x,g',boot,lower,_⟩ := Source.Startup.value p pid hi busy checked b
  exact ⟨x,g',by rw [Startup.boot_eq];exact boot,mu_euf lower b c h64 coins cap hu hc⟩

end
end Source.Profile.Game
#print axioms Source.Profile.Game.accepts
#print axioms Source.Profile.Game.game
#print axioms Source.Profile.Game.same_event
#print axioms Source.Profile.Game.mu_euf
#print axioms Source.Profile.Game.deployment
