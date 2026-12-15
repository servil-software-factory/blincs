import ServiceModel
import Memory
open Aeneas Aeneas.Std Result rust_host
open SlincsV2EndToEnd SlincsV2Prob Sample Capped
namespace Source.Optimized
open Desktop

variable {e : Services}

theorem all_material (x : Block64) : ∃ k p, x = material k p := by
  let a := takeBuf x 0 32#usize (by simp)
  let b := takeBuf x 32 32#usize (by simp)
  refine ⟨bytes a,bytes b,?_⟩
  apply Std.Array.ext
  have second : (x.val.drop 32).length ≤ 32 := by simp
  simp only [material,Std.Array.from_val,bytes_val,List.map_append,List.map_map,
    a,b,take_val,valLit,List.drop_zero,List.take_of_length_le second,Function.comp_def,from_to]
  simp

/-- One successful entropy response, no fairness or independence assumption.
    Applies even when the TLS workspace on the signing thread is different
    from the one on the construction thread. -/
theorem calls (h : Matches e) (q r : Memory) (x : Block64) (o : Key) (m : S U8) :
    ∃ (k p : Seed) (s : Signet) (id : SignetId) (y : Signature),
      x = material k p ∧
      @Signet.from_seed (host e.base) (signer e q) x = ok s ∧
      Signet.impl.seed s = ok x ∧ Represents Blincs.Spec.P k p s ∧
      @Signet.id (host e.base) s = ok id ∧ (bytes id.bytes).val = Blincs.Spec.pk k p ∧
      @Signet.imprint (host e.base) (signer e r) s (ok o) m = ok y ∧
      (bytes y).val = Blincs.Spec.sig k p (bytes o) (msg m) ∧
      @SignetId.verify_bytes (host e.base) id m y = ok (.Ok ()) ∧
      @Source.run (Fast.link e.base) id.bytes m y = ok (.Ok ()) := by
  obtain ⟨k,p,rfl⟩ := all_material x
  obtain ⟨s,b,hs⟩ := Desktop.boot (B := host e.base) (w := signer e q) h.lib (h.work q).build k p
  obtain ⟨id,i,ei⟩ := Desktop.identifier (B := host e.base) h.lib s
  obtain ⟨y,sy,ey⟩ := Desktop.imprint (B := host e.base) (w := signer e r) h.lib h.wots (h.work r) s hs.toBound o m
  rw [hs.root_eq,hs.pub,hs.secret] at ei
  rw [hs.pub,hs.secret] at ey
  have accept : Blincs.Spec.valid (bytes id.bytes).val (msg m) (bytes y).val := by
    rw [ei,ey]
    exact (Blincs.Game.refines.accept _ _ _).mp (Blincs.Proof.honest_verify k p (bytes o) (msg m))
  have okHost := (verify h id.bytes m y).1.mpr accept
  simp only [Desktop.run,SignetId.from_bytes,params.ensure_init,blake3_servil_core.initialize,
    h.lib.init,bind_ok,bind_tc_ok,Imprint.from_bytes,SignetId.verify] at okHost
  exact ⟨k,p,s,id,y,rfl,b,by rw [Signet.impl.seed,hs.saved],hs,i,ei,sy,ey,okHost,
    (Fast.check h.verifier id.bytes m y).1.mpr accept⟩

/-- No library premise here: the extracted candidate is interpreted over
    the concrete BLAKE3 value semantics. Not a claim about assembly. -/
theorem end_to_end (x : Block64) (o : Key) (m : S U8) :
    ∃ (s : Signet) (id : SignetId) (y : Signature),
      @Signet.from_seed (host concrete.base) (signer concrete fresh) x = ok s ∧
      Signet.impl.seed s = ok x ∧ @Signet.id (host concrete.base) s = ok id ∧
      @Signet.imprint (host concrete.base) (signer concrete fresh) s (ok o) m = ok y ∧
      Blincs.keygen (some (Blincs.B3.buffer (bytes x).val)) =
        some (Blincs.B3.buffer (bytes x).val,Blincs.B3.buffer (bytes id.bytes).val) ∧
      Blincs.sign (Blincs.B3.buffer (bytes x).val) (Blincs.B3.buffer (bytes id.bytes).val)
        (Blincs.B3.buffer (msg m).val) (some (Blincs.B3.buffer (bytes o).val)) = some (Blincs.B3.buffer (bytes y).val) ∧
      @Desktop.run (host concrete.base) id.bytes m y = ok (.Ok ()) ∧
      @Source.run (Fast.link concrete.base) id.bytes m y = ok (.Ok ()) := by
  obtain ⟨k,p,rfl⟩ := all_material x
  have h := matchesConcrete
  obtain ⟨s,id,y,hs,save,vk,issue,kg,sign,pass1,pass2⟩ := Desktop.interoperability
    (B := host concrete.base) (w := signer concrete fresh) h.lib h.wots (h.work fresh) h.verifier k p (bytes o) m
  have raw : Blincs.B3.buffer (bytes (material k p)).val = Blincs.material k p := by
    simp [material,Blincs.material,Function.comp_def]
  rw [buffer_bytes] at issue
  exact ⟨s,id,y,hs,save,vk,issue,by rw [raw];exact kg,by rw [raw];exact sign,pass1,pass2⟩

/-- Both high-performance Rust entry points agree with the executable Lean
    verifier, with a normal, nonpanicking return on *every* typed candidate. -/
theorem agreement (h : Matches e) (k : Public) (m : S U8) (s : Signature) :
    let a := Blincs.verify (Blincs.B3.buffer (bytes k).val) (Blincs.B3.buffer (msg m).val)
      (Blincs.B3.buffer (bytes s).val)
    @Desktop.run (host e.base) k m s = ok (if a then .Ok () else .Err ()) ∧
    @Source.run (Fast.link e.base) k m s = ok (if a then .Ok () else .Err ()) := by
  intro a
  refine ⟨?_,Fast.Concrete.fixed h.verifier k m s⟩
  have eq : a = true ↔ Blincs.Spec.valid (bytes k).val (msg m) (bytes s).val := Blincs.Game.refines.accept _ _ _
  split
  · exact (verify h k m s).1.mpr (eq.mp ‹_›)
  · exact (verify h k m s).2.1.mpr (mt eq.mpr ‹_›)

theorem adaptive {U : Nat} (h : Matches e) (q : Memory) (h64 : System.Platform.numBits = 64)
    (k p : Fin U → Seed) (o : Nat → Seed) (bank : Fin U → Signet)
    (hb : ∀ i, Represents Blincs.Spec.P (k i) (p i) (bank i))
    (i : Nat) (l : Review.Transfer.Log U)
    (a : OracleStrat (Review.Transfer.Query U) Review.Transfer.Raw (Review.Transfer.Output U)) :
    Review.Transfer.execute (rust e q h64) o bank i l a =
      Review.Transfer.execute Blincs.Game.api o
        (fun u => (Blincs.material (k u) (p u),Blincs.B3.buffer (Blincs.Spec.pk (k u) (p u)))) i l a :=
  Desktop.transcript (B := host e.base) (w := signer e q) h.lib h.wots (h.work q) h64 k p o bank hb i l a

variable {U n per : Nat}

theorem trial (h : Matches e) (q : Memory) (h64 : System.Platform.numBits = 64) (z : Trial U Msg n per) :
    Review.Transfer.wins (rust e q h64) z ↔ Review.Transfer.wins Blincs.Game.api z :=
  (Review.Transfer.wins_iff (refines h q h64) z).trans (Blincs.Game.wins z).symm

/-- Primary deployment event: a fresh *message* under the target key.
    The cap and all nine game advantages are exactly the published ones. -/
theorem euf_bound (h : Matches e) (q : Memory) (h64 : System.Platform.numBits = 64)
    (c : FinDist (Player U Msg n per)) (cap : Cap) (hu : U ≤ 10^15) (hc : 0 < totalW c) :
    let d := runs alphabet c; let T := totalW d; let G := mass d (good cap);let den := denominator cap
    0 < G ∧ mass d (forges (rust e q h64)) * G * den ≤
      numerator U cap * T * G + prfs Blincs.Spec.P d * G * den + post Blincs.Spec.P d cap * T * den :=
  Desktop.euf_bound (B := host e.base) (w := signer e q) h.lib h.wots (h.work q) h64 c cap hu hc

theorem concrete_euf (h64 : System.Platform.numBits = 64) (c : FinDist (Player U Msg n per)) (cap : Cap)
    (hu : U ≤ 10^15) (hc : 0 < totalW c) :
    let d := runs alphabet c; let T := totalW d;let G := mass d (good cap);let den := denominator cap
    0 < G ∧ mass d (forges (rust concrete fresh h64)) * G * den ≤
      numerator U cap * T * G + prfs Blincs.Spec.P d * G * den + post Blincs.Spec.P d cap * T * den :=
  euf_bound matchesConcrete fresh h64 c cap hu hc
end Source.Optimized
#print axioms Source.Optimized.calls
#print axioms Source.Optimized.end_to_end
#print axioms Source.Optimized.agreement
#print axioms Source.Optimized.adaptive
#print axioms Source.Optimized.trial
#print axioms Source.Optimized.euf_bound
#print axioms Source.Optimized.concrete_euf
