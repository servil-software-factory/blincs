import FastBound
import Blincs.Game
open Aeneas Aeneas.Std Result SlincsV2Prob Sample Capped
namespace Source.Fast.Concrete

/-- Both slots here denote the pinned BLAKE3 definition, not independent
    oracles. In particular the counter-zero compatibility is discharged. -/
theorem short (k : Seed) (m : List UInt8) (_ : m.length ≤ 64) :
    Blincs.Spec.hash k m = Blincs.Spec.xof k m 0 := by
  apply Subtype.ext;simp [Blincs.Spec.hash,Blincs.Spec.xof]

abbrev Matches (b : Backend) := Law b Blincs.Spec.xof Blincs.Spec.hash
abbrev model : Backend := valueBackend Blincs.Spec.xof Blincs.Spec.hash

theorem consistent : Matches model := valueLaw _ _ short

variable {b : Backend}

/-- Agreement on arbitrary candidates, including negative cases. The extra
    raw length guard outside Rust is the same one as in Source.verifyRaw. -/
theorem agrees (h : Matches b) (k : List UInt8) (m : S U8) (s : List UInt8) :
    let a := Blincs.verify (Blincs.B3.buffer k) (Blincs.B3.buffer (msg m).val) (Blincs.B3.buffer s)
    (@verifyRaw (link b) k m s = ok (.Ok ()) ↔ a = true) ∧
    (@verifyRaw (link b) k m s = ok (.Err ()) ↔ a = false) := by
  intro a
  have e := check_raw h k m s
  have hv : a = true ↔ Blincs.Spec.valid k (msg m) s := Blincs.Game.refines.accept k (msg m) s
  refine ⟨e.1.trans hv.symm,e.2.1.trans ?_⟩
  change ¬Blincs.Spec.valid k (msg m) s ↔ a = false
  rw [← hv]; cases a <;> simp

/-- Test the actual fast verifier between the two implementations of the
    reduction, not merely the same examples on both sides. -/
theorem fixed (h : Matches b) (k : Public) (m : S U8) (s : Signature) :
    let a := Blincs.verify (Blincs.B3.buffer (bytes k).val) (Blincs.B3.buffer (msg m).val)
      (Blincs.B3.buffer (bytes s).val)
    @Source.run (link b) k m s = ok (if a then .Ok () else .Err ()) := by
  intro a
  have es := Source.Fast.check h k m s
  have hv : a = true ↔ Blincs.Spec.valid (bytes k).val (msg m) (bytes s).val :=
    Blincs.Game.refines.accept _ _ _
  split
  · exact es.1.mpr (hv.mp ‹_›)
  · exact es.2.1.mpr (mt hv.mpr ‹_›)

def mixed (b : Backend) (h64 : System.Platform.numBits = 64) :=
  withRustVerifier Blincs.Game.api (link b) h64

/-- Executable Lean key generation and signing, with the extracted Rust
    verifier substituted, have exactly the reference API in the game. -/
theorem mixed_eq (h : Matches b) (h64 : System.Platform.numBits = 64) :
    mixed b h64 = Blincs.Game.api := by
  have key : rustAccepts (link b) h64 = Blincs.Game.api.accepts := by
    funext k m s
    exact propext ((rustAccepts_iff (B := link b) h.hash h.derive h64 k m s).trans
      (Blincs.Game.refines.accept k m s).symm)
  unfold mixed withRustVerifier
  rw [key]

/-- Explicit fresh-message experiment, without a change to the strategy's
    per-user allowance or any implementation penalty. -/
def forges {U n per : Nat} (I : Review.Transfer.API Blincs.Game.State) : Event U Msg n per :=
  fun (a,t,_) =>
    ∃ z : Fin U → Blincs.Game.State, (∀ u, I.boot (t.skSeed u) (t.P u) = some (z u)) ∧
    ∃ e, Review.Transfer.execute I t.opt z 0 [] (a.play (fun u => I.vk (z u))) = some e ∧
      I.accepts (I.vk (z e.2.1)) e.2.2.1 e.2.2.2 ∧
      ∀ reply, ((e.2.1, e.2.2.1), reply) ∉ e.1.2

theorem euf_bound {U n per : Nat} (h : Matches b) (h64 : System.Platform.numBits = 64)
    (c : FinDist (Player U Msg n per)) (cap : Cap) (hu : U ≤ 10^15) (hc : 0 < totalW c) :
    let d := runs alphabet c
    let T := totalW d; let G := mass d (good cap); let den := denominator cap
    0 < G ∧ mass d (forges (mixed b h64)) * G * den ≤
      numerator U cap * T * G + prfs Blincs.Spec.P d * G * den + post Blincs.Spec.P d cap * T * den := by
  rw [mixed_eq h h64]
  exact Blincs.Game.euf_bound c cap hu hc

end Source.Fast.Concrete
#print axioms Source.Fast.Concrete.short
#print axioms Source.Fast.Concrete.consistent
#print axioms Source.Fast.Concrete.agrees
#print axioms Source.Fast.Concrete.fixed
#print axioms Source.Fast.Concrete.mixed_eq
#print axioms Source.Fast.Concrete.euf_bound
