import HostGame
open Aeneas Aeneas.Std Result rust_host
open SlincsV2EndToEnd SlincsV2Prob Sample Capped
namespace Source.Desktop

/- Non-vacuity models only. They are not links to production workers. -/
namespace Witness

def cache (P : Prim Msg) (k p : Seed) : Cache :=
  let nodes := List.ofFn fun i : Fin 32768 =>
    let d := Nat.log 2 i.val
    buffer (n := 16#usize) (topNode P k p (14-d) (i.val - 2^d))
  ⟨.from nodes (by
    have h := size32
    rw [UScalarTy.Usize_numBits_eq] at h
    rw [Usize.max_def,Usize.numBits_eq];simp only [nodes,List.length_ofFn];omega)⟩

theorem heap (P : Prim Msg) (k p : Seed) : Heap P k p (cache P k p) := by
  constructor
  · simp only [cache,alloc.vec.Vec.from_val,List.length_ofFn]
  intro h u hh hu
  have hp : 2^(14-h) ≤ 2^14 := Nat.pow_le_pow_right (by decide) (by omega)
  have hl : Nat.log 2 (2^(14-h)+u) = 14-h := by
    rw [Nat.log_eq_iff (Or.inr ⟨by decide, by have := Nat.two_pow_pos (14-h);omega⟩)]
    rw [Nat.pow_succ];omega
  simp only [cache,alloc.vec.Vec.from_val]
  rw [List.getElem?_eq_getElem (by rw [List.length_ofFn];omega)]
  simp only [List.getElem_ofFn,hl,show 14-(14-h) = h by omega,Nat.add_sub_cancel_left]

def forestOut (P : Prim Msg) (k p : Seed) (j : Nat) (ds : Indices) (z : Signature) : Signature :=
  buffer (n := 6656#usize) ⟨(bytes z).val.take 32 ++ records P k p j (fun i => (elt ds i).val) ++
      (bytes z).val.drop 3104, by
    rw [List.length_append,List.length_append,records_len,List.length_take,List.length_drop,(bytes z).property];rfl⟩

def treeOut (P : Prim Msg) (k p : Seed) (j : Nat) (m : Leaf) (z : Signature) : Signature :=
  buffer (n := 6656#usize) ⟨(bytes z).val.take 3104 ++ htBytes P k p j (bytes m),by
    rw [List.length_append,wire_len,List.length_take,(bytes z).property];rfl⟩

@[instance_reducible] def workers (P : Prim Msg) : Workers where
  make sk p := ok (cache P (bytes sk.sk_seed) (bytes p))
  fors sk pk j ds z := ok (buffer (forestPk P (bytes sk.sk_seed) (bytes pk.p) j.val),
    forestOut P (bytes sk.sk_seed) (bytes pk.p) j.val ds z)
  trees sk pk _ c m z := ok (treeOut P (bytes sk.sk_seed) (bytes pk.p) c.j.val m z)

theorem steps (P : Prim Msg) : Steps (workers P) P where
  build sk p := ⟨_,rfl,heap _ _ _⟩
  forest := by
    intro sk pk j ds z hj _ k p
    have hv : (word j : U32).val = j := wval (show j < 2^32 by omega)
    refine ⟨forestOut P k p j ds z,?_,by rw [forestOut,bytes_buffer]⟩
    change ok (buffer (n := 16#usize) (forestPk P k p (word j : U32).val),
      forestOut P k p (word j : U32).val ds z) = _
    rw [hv]
  trees := by
    intro sk pk c j m z k p hj _ _
    have hv : (word j : U32).val = j := wval (show j < 2^32 by omega)
    refine ⟨treeOut P k p j m z,?_,by rw [treeOut,bytes_buffer]⟩
    change ok (treeOut P k p (word j : U32).val m z) = _
    rw [hv]

/-- The *simultaneous* requirements have a model with the concrete BLAKE3
    specification and with the indexed candidate as the WOTS implementation.
    This does not discharge the std table implementation. -/
theorem simultaneous : ∃ B w, Library B Blincs.Spec.xof Blincs.Spec.hash ∧
    WotsLaw B Blincs.Spec.xof Blincs.Spec.hash ∧ Steps w Blincs.Spec.P := by
  have h := Fast.Concrete.consistent
  exact ⟨Fast.link Fast.Concrete.model,workers _,⟨h.hash,fun _ _ => rfl⟩,h.derive,steps _⟩
end Witness

variable [B : blincs_verify.Engine] [w : Workers]

/-- A direct source-to-source byte theorem, including re-checking the signature
    through an *independent* fixed-index Rust verifier with its own backend.
    The draw and the two seeds are shared, not averaged over. -/
theorem interoperability {b : Fast.Backend}
    (lib : Library B Blincs.Spec.xof Blincs.Spec.hash)
    (ots : WotsLaw B Blincs.Spec.xof Blincs.Spec.hash) (steps : Steps w Blincs.Spec.P)
    (fast : Fast.Concrete.Matches b) (k p o : Seed) (m : S U8) :
    ∃ s id sig, Signet.from_seed (material k p) = ok s ∧ Signet.impl.seed s = ok (material k p) ∧
      s.id = ok id ∧ s.imprint (ok (buffer o)) m = ok sig ∧
      Blincs.keygen (some (Blincs.material k p)) = some (Blincs.material k p,Blincs.B3.buffer (bytes id.bytes).val) ∧
      Blincs.sign (Blincs.material k p) (Blincs.B3.buffer (bytes id.bytes).val) (Blincs.B3.buffer (msg m).val)
        (some (Blincs.B3.buffer o.val)) = some (Blincs.B3.buffer (bytes sig).val) ∧
      @run B id.bytes m sig = ok (.Ok ()) ∧ @Source.run (Fast.link b) id.bytes m sig = ok (.Ok ()) := by
  obtain ⟨s,hs,h⟩ := boot lib steps.build k p
  obtain ⟨id,hi,ei⟩ := identifier lib s
  obtain ⟨sig,ho,eo⟩ := imprint lib ots steps s h.toBound (buffer o) m
  rw [h.root_eq,h.pub,h.secret] at ei
  rw [h.pub,h.secret,bytes_buffer] at eo
  change (bytes id.bytes).val = Blincs.Spec.pk k p at ei
  change (bytes sig).val = Blincs.Spec.sig k p o (msg m) at eo
  have yes : Blincs.verify (Blincs.B3.buffer (bytes id.bytes).val) (Blincs.B3.buffer (msg m).val)
      (Blincs.B3.buffer (bytes sig).val) = true := by
    rw [ei,eo];exact Blincs.Proof.honest_verify _ _ _ _
  refine ⟨s,id,sig,hs,?_,hi,ho,?_,?_,?_,?_⟩
  · rw [Signet.impl.seed,h.saved]
  · rw [ei,Blincs.keygen_ok]
  · rw [ei,eo,Blincs.sign_ok]
  · exact (verify lib ots id.bytes m sig).1.mpr ((Blincs.Game.refines.accept _ _ _).mp yes)
  · have e := Fast.Concrete.fixed fast id.bytes m sig
    simpa only [yes,ite_true] using e

/-- Same entire adaptive transcript, for every legal bank/tape, not just a
    bound for the resulting event. The runtime states need not be equal. -/
theorem transcript {U : Nat} (lib : Library B Blincs.Spec.xof Blincs.Spec.hash)
    (ots : WotsLaw B Blincs.Spec.xof Blincs.Spec.hash) (steps : Steps w Blincs.Spec.P)
    (h64 : System.Platform.numBits = 64) (k p : Fin U → Seed) (o : Nat → Seed)
    (s : Fin U → Signet) (hs : ∀ i, Represents Blincs.Spec.P (k i) (p i) (s i))
    (i : Nat) (l : Review.Transfer.Log U)
    (a : OracleStrat (Review.Transfer.Query U) Review.Transfer.Raw (Review.Transfer.Output U)) :
    Review.Transfer.execute (api B w h64) o s i l a =
      Review.Transfer.execute Blincs.Game.api o
        (fun u => (Blincs.material (k u) (p u),Blincs.B3.buffer (Blincs.Spec.pk (k u) (p u)))) i l a := by
  rw [Review.Transfer.trace (refines lib ots steps h64) k p o s hs,
    Review.Transfer.trace Blincs.Game.refines k p o _ (fun _ => rfl)]
  rfl
end Source.Desktop
#print axioms Source.Desktop.Witness.simultaneous
#print axioms Source.Desktop.interoperability
#print axioms Source.Desktop.transcript
