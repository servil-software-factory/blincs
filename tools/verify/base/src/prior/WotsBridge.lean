import SlincsV2Wire
import BlincsVerifyImpl

/-! Connect the four functional schedule models to the actual `packed`
    WOTS verifier in the r2 theorem. The fast schedules require a valid
    active partition. This file does NOT assume those functions are Rust. -/
namespace Review.Wots
open SlincsV2EndToEnd SlincsV2Prob SlincsV2Prob.Capped SlincsV2Prob.Sample BlincsVerifyImpl

private theorem pack (a n b : Nat) (lt : b < 2^n) :
    (a <<< n ||| b) = a * 2^n + b := by
  have q : (a <<< n ||| b) / 2^n = a := by
    rw [Nat.or_div_two_pow,Nat.shiftLeft_eq,Nat.mul_div_cancel _ (by omega : 0 < 2^n),
      Nat.div_eq_of_lt lt,Nat.or_zero]
  have r : (a <<< n ||| b) % 2^n = b := by
    rw [Nat.or_mod_two_pow,Nat.shiftLeft_eq,Nat.mul_mod_left,Nat.mod_eq_of_lt lt,Nat.zero_or]
  have h := Nat.mod_add_div (a <<< n ||| b) (2^n)
  rw [q,r,Nat.mul_comm,Nat.add_comm] at h
  exact h.symm

theorem addrChain (l : Fin 3) (t b : Nat) (ht : t < 2^22) (hb : b < 2^14)
    (c : Fin 64) (s : Nat) (hs : s < 4) : tWotsChain l.val t b c.val s = SlincsV2S1.tWotsCh l.val t b c.val s := by
  simp only [tWotsChain, Nat.or_assoc,SlincsV2S1.tWotsCh,SlincsV2S1.payWotsCh]
  rw [pack _ 2 _ (by omega),pack _ 8 _ (by omega),pack _ 22 _ (by omega),
      pack _ 44 _ (by omega),pack _ 54 _ (by omega)]
  omega

theorem addrQuad (l : Fin 3) (t b : Nat) (ht : t < 2^22) (hb : b < 2^14)
    (v q : Nat) (hv : v < 4) (hq : q < 16) :
    tWotsQuad l.val t b v q = SlincsV2S1.tWotsQuad l.val t b v q := by
  simp only [tWotsQuad, Nat.or_assoc,SlincsV2S1.tWotsQuad,SlincsV2S1.payWotsQuad]
  rw [pack _ 4 _ (by omega),pack _ 6 _ (by omega),pack _ 20 _ (by omega),
      pack _ 42 _ (by omega),pack _ 54 _ (by omega)]
  omega

def lane16 (H : Short) (p : Seed) (a : Node) (ctr : Nat) := (halves (H p a.val ctr)).1
def lane64 (H : Short) (p : Seed) (a b c d : Node) (ctr : Nat) :=
  (halves (H p (a.val ++ b.val ++ c.val ++ d.val) ctr)).1

theorem end_agrees (H : Short) (D : Seed → List UInt8 → Seed) (p : Seed)
    (l : Fin 3) (t b : Nat) (ht : t < 2^22) (hb : b < 2^14) (c : Fin 64) (a : Node)
    (v : Nat) (hv : v ≤ 4) :
    specChainEnd (lane16 H p) l.val t b c a v =
    chainIter ((packed H D).wotsStep p l.val t b c.val) (4-v) v a := by
  have e (s : Nat) (hs : s < 4) (x : Node) :
      lane16 H p x (tWotsChain l.val t b c.val s) = (packed H D).wotsStep p l.val t b c.val s x := by
    rw [addrChain _ _ _ ht hb c s hs]; rfl
  have : v=0 ∨ v=1 ∨ v=2 ∨ v=3 ∨ v=4 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl <;>
    simp only [specChainEnd,e 0 (by decide),e 1 (by decide),e 2 (by decide),e 3 (by decide)] <;> rfl

-- Pure equivalence of the two fold conventions. It never looks at a default.
set_option maxHeartbeats 2000000 in
private theorem quad_template {A : Type} (Q : Nat → Nat → A → A → A → A → A) (d : A) (ep : Fin 64 → A) :
    quadFold64 Q d (List.ofFn ep) =
      let u : Fin 16 → A := fun i => Q 0 i.val
        (ep ⟨4*i.val,by omega⟩) (ep ⟨4*i.val+1,by omega⟩)
        (ep ⟨4*i.val+2,by omega⟩) (ep ⟨4*i.val+3,by omega⟩)
      let v : Fin 4 → A := fun i => Q 1 i.val
        (u ⟨4*i.val,by omega⟩) (u ⟨4*i.val+1,by omega⟩) (u ⟨4*i.val+2,by omega⟩) (u ⟨4*i.val+3,by omega⟩)
      Q 2 0 (v 0) (v 1) (v 2) (v 3) := by
  rfl

theorem fold_agrees (H : Short) (D : Seed → List UInt8 → Seed) (p : Seed)
    (l : Fin 3) (t b : Nat) (ht : t < 2^22) (hb : b < 2^14) (ep : Fin 64 → Node) :
    specQuadFold64 (lane64 H p) l.val t b ep =
    quadFold64 ((packed H D).wotsQuad p l.val t b) (packed H D).defNode (List.ofFn ep) := by
  rw [quad_template]
  simp (disch := decide) only [specQuadFold64,addrQuad l t b ht hb]
  rfl

theorem sequential (H : Short) (D : Seed → List UInt8 → Seed) (p : Seed)
    (l : Fin 3) (t b : Nat) (ht : t < 2^22) (hb : b < 2^14) (m : Node) (wire : Fin 64 → Node) :
    specWotsVerify (lane16 H p) (lane64 H p) l.val t b (verStepOf (packed H D) m) wire =
    verifyWotsPk (packed H D) p l t b m wire := by
  unfold specWotsVerify verifyWotsPk
  rw [fold_agrees H D _ _ _ _ ht hb]
  have he := funext (fun c => end_agrees H D p l t b ht hb c (wire c) _ (verStepOf_le4 (packed H D) m c))
  rw [he]; rfl

theorem all_paths (H : Short) (D : Seed → List UInt8 → Seed) (p : Seed)
    (l : Fin 3) (t b : Nat) (ht : t < 2^22) (hb : b < 2^14) (m : Node) (wire : Fin 64 → Node)
    (dst : Fin 41 → Fin 64) (ok : ValidActivePartition (verStepOf (packed H D) m) dst) :
    let a := lane16 H p; let c := lane64 H p; let v := verStepOf (packed H D) m
    let expected := verifyWotsPk (packed H D) p l t b m wire
    wotsVerifyAarch64 a c l.val t b dst wire = expected ∧
    wotsVerifyX86_64 a c l.val t b dst wire = expected ∧
    wotsVerifyLowStack a c l.val t b v wire = expected ∧
    wotsVerifyStreaming a c l.val t b v wire = expected := by
  have g := all_four_wots_verify_paths_identical (lane16 H p) (lane64 H p) l.val t b _ dst ok wire
  rw [sequential H D p l t b ht hb m wire] at g
  exact g
end Review.Wots

#print axioms Review.Wots.addrChain
#print axioms Review.Wots.addrQuad
#print axioms Review.Wots.end_agrees
#print axioms Review.Wots.fold_agrees
#print axioms Review.Wots.sequential
#print axioms Review.Wots.all_paths
