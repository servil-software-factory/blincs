import HostSign
import Concrete
open Aeneas Aeneas.Std Result rust_host
open SlincsV2EndToEnd SlincsV2Prob Sample Capped
namespace Source.Desktop

noncomputable section

/-- Observe success of an Aeneas computation, without supplying a fallback
    on legal requests. The refinements below require actual `ok` results. -/
def done? {α : Type} (z : Result α) : Option α := by
  classical
  exact if h : ∃ a, z = ok a then some (Classical.choose h) else none

theorem success {α : Type} (a : α) : done? (ok a) = some a := by
  have h : ∃ x, (ok a : Result α) = ok x := ⟨a,rfl⟩
  unfold done?;rw [dite_eq_left h]
  exact congrArg some (by simpa only [Result.ok.injEq] using (Classical.choose_spec h).symm)

/-- The game can supply arbitrary lists. Length checks here (not Rust) bridge
    to the fixed-size arrays of the actual host API. -/
def entry (B : blincs_verify.Engine) (h64 : System.Platform.numBits = 64)
    (k : List UInt8) (m : Msg) (s : List UInt8) : Prop :=
  if hk : k.length = 48 then
    if hs : s.length = 6656 then
      @run B (buffer (n := 48#usize) ⟨k,hk⟩) (mSlice h64 m)
        (buffer (n := 6656#usize) ⟨s,hs⟩) = ok (.Ok ())
    else False
  else False

theorem entry_iff {H : Short} {D : Long} [B : blincs_verify.Engine]
    (lib : Library B H D) (ots : WotsLaw B H D) (h64 : System.Platform.numBits = 64)
    (k : List UInt8) (m : Msg) (s : List UInt8) :
    entry B h64 k m s ↔ Review.Transfer.valid (packed H D) k m s := by
  unfold entry Review.Transfer.valid
  by_cases hk : k.length = 48
  · rw [dite_eq_left hk]
    by_cases hs : s.length = 6656
    · rw [dite_eq_left hs]
      have hv := (verify lib ots (buffer (n := 48#usize) ⟨k,hk⟩) (mSlice h64 m)
        (buffer (n := 6656#usize) ⟨s,hs⟩)).1
      simpa only [bytes_buffer,msg_mSlice] using hv
    · rw [dite_eq_right hs]
      unfold verifyBytes concreteDecSig
      rw [dite_eq_right hs];cases concreteDecVK k <;> simp
  · rw [dite_eq_right hk];unfold verifyBytes concreteDecVK
    rw [dite_eq_right hk]

/-- Actual constructor, not a supplied boot function. The stored key and its
    512 KiB cache survive all calls. The game supplies one draw for imprint. -/
def api (B : blincs_verify.Engine) (w : Workers) (h64 : System.Platform.numBits = 64) :
    Review.Transfer.API Signet where
  boot k p := done? (@Signet.from_seed B w (material k p))
  vk s := match done? (@Signet.id B s) with
    | some id => (bytes id.bytes).val
    | none => []
  issue s o m := (done? (@Signet.imprint B w s (ok (buffer o)) (mSlice h64 m))).map
    fun z => (s,(bytes z).val)
  accepts := entry B h64

variable {H : Short} {D : Long} [B : blincs_verify.Engine] [w : Workers]

/-- Local worker obligations in `Steps` and `WotsLaw` are deliberately visible;
    none of the four clauses of the API simulation is itself a premise. -/
theorem refines (lib : Library B H D) (ots : WotsLaw B H D) (h : Steps w (packed H D))
    (h64 : System.Platform.numBits = 64) :
    Review.Transfer.Refines (packed H D) (api B w h64) (Represents (packed H D)) := by
  refine ⟨?_,?_,?_,entry_iff lib ots h64⟩
  · intro k p
    obtain ⟨s,hs,repr⟩ := boot lib h.build k p
    exact ⟨s,by simp only [api,hs,success],repr⟩
  · intro k p s hs
    obtain ⟨id,eq,wire⟩ := identifier lib s
    simp only [api,eq,success]
    rw [wire,hs.root_eq,hs.pub,hs.secret];rfl
  · intro k p s o m hs
    obtain ⟨sig,eq,wire⟩ := imprint lib ots h s hs.toBound (buffer o) (mSlice h64 m)
    refine ⟨s,?_,hs⟩
    simp only [api,eq,success,Option.map_some,wire,hs.secret,hs.pub,bytes_buffer,msg_mSlice]

/-- Same signer with the four-wave standalone verifier, independently linked. -/
theorem pair {b : Fast.Backend} (lib : Library B H D) (ots : WotsLaw B H D) (h : Steps w (packed H D))
    (fast : Fast.Law b H D) (h64 : System.Platform.numBits = 64) :
    withRustVerifier (api B w h64) (Fast.link b) h64 = api B w h64 := by
  have e : rustAccepts (Fast.link b) h64 = entry B h64 := by
    funext k m s
    exact propext ((rustAccepts_iff (B := Fast.link b) fast.hash fast.derive h64 k m s).trans
      ((refines lib ots h h64).accept k m s).symm)
  unfold withRustVerifier;rw [e];rfl

variable {U n per : Nat}

theorem adaptive (lib : Library B H D) (ots : WotsLaw B H D) (h : Steps w (packed H D))
    (h64 : System.Platform.numBits = 64) (z : Trial U Msg n per) :
    Review.Transfer.wins (api B w h64) z ↔ byteWin (packed H D) z :=
  Review.Transfer.wins_iff (refines lib ots h h64) z

/-- Fresh *message* for this key, not only a fresh pair. -/
def forges (I : Review.Transfer.API Signet) : Event U Msg n per := fun (a,t,_) =>
  ∃ bank : Fin U → Signet, (∀ u, I.boot (t.skSeed u) (t.P u) = some (bank u)) ∧
    ∃ e, Review.Transfer.execute I t.opt bank 0 [] (a.play (fun u => I.vk (bank u))) = some e ∧
      I.accepts (I.vk (bank e.2.1)) e.2.2.1 e.2.2.2 ∧
      ∀ reply, ((e.2.1,e.2.2.1),reply) ∉ e.1.2

omit B w in
theorem sub (I : Review.Transfer.API Signet) (z : Trial U Msg n per) :
    forges I z → Review.Transfer.wins I z := by
  rintro ⟨bank,hb,e,ex,ha,fresh⟩
  refine ⟨bank,hb,e,ex,ha,?_⟩
  rintro ⟨m,s⟩ mem ⟨eq,_⟩
  change m = e.2.2.1 at eq
  subst m
  exact fresh s ((mem_userHistory_iff _ _ _ _).mp mem)

theorem euf_bound (lib : Library B H D) (ots : WotsLaw B H D) (h : Steps w (packed H D))
    (h64 : System.Platform.numBits = 64) (c : FinDist (Player U Msg n per)) (cap : Cap)
    (hu : U ≤ 10^15) (hc : 0 < totalW c) :
    let d := runs alphabet c;let P := packed H D
    let T := totalW d;let G := mass d (good cap);let den := denominator cap
    0 < G ∧ mass d (forges (api B w h64)) * G * den ≤
      numerator U cap * T * G + prfs P d * G * den + post P d cap * T * den := by
  intro d P T G den
  obtain ⟨pos,eq⟩ := Review.Transfer.implementation_bound H D (refines lib ots h h64) c cap hu hc
  have e := mass_mono d (forges (api B w h64)) (Review.Transfer.wins (api B w h64)) (sub _)
  exact ⟨pos,Nat.le_trans (Nat.mul_le_mul_right den (Nat.mul_le_mul_right G e)) eq⟩
end
end Source.Desktop
#print axioms Source.Desktop.refines
#print axioms Source.Desktop.pair
#print axioms Source.Desktop.adaptive
#print axioms Source.Desktop.euf_bound
