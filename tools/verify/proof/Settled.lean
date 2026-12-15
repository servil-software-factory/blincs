import Arrange
open Aeneas Aeneas.Std Result BlincsVerifyImpl
open SlincsV2EndToEnd SlincsV2Prob.Sample SlincsV2Prob.Capped
namespace Source.Fast

def four (H : Short) (p : Key) (a b c d : Leaf) := hash H p (Quad.combine a b c d)

theorem byte16 (H : Short) (p : Key) (x : Leaf) (k : Nat) :
    bytes (hash H p x k) = Review.Wots.lane16 H (bytes p) (bytes x) k := by
  rw [hash,bytes_buffer];rfl

theorem byte64 (H : Short) (p : Key) (a b c d : Leaf) (k : Nat) :
    bytes (four H p a b c d k) =
    Review.Wots.lane64 H (bytes p) (bytes a) (bytes b) (bytes c) (bytes d) k := by
  rw [four,hash,bytes_buffer,Quad.together];rfl

theorem convertEnd (H : Short) (p : Key) (l t u : Nat) (c : Fin 64) (x : Leaf) (n : Nat) :
    bytes (specChainEnd (hash H p) l t u c x n) =
      specChainEnd (Review.Wots.lane16 H (bytes p)) l t u c (bytes x) n := by
  match n with
  | 0 => rfl
  | 1 | 2 | 3 | _+4 => simp only [specChainEnd,byte16]

theorem convertWots (H : Short) (p : Key) (l t u : Nat) (v : Fin 64 → Nat) (w : Fin 64 → Leaf) :
    bytes (specWotsVerify (hash H p) (four H p) l t u v w) =
      specWotsVerify (Review.Wots.lane16 H (bytes p)) (Review.Wots.lane64 H (bytes p)) l t u v
        (fun i => bytes (w i)) := by
  simp only [specWotsVerify,specQuadFold64,byte64,convertEnd]

namespace Job
variable (j : Job)

def collect (a b c : Lane) : EP :=
  let ep1 := j.send j.w a 15 15 7
  let ep2 := j.send ep1 b 6 6 9
  let ep3 := j.send ep2 b 27 20 2
  let ep4 := j.send ep3 c 0 0 6
  let ep5 := j.send ep4 c 22 6 5
  j.send ep5 c 29 11 12

theorem segEq {m} (a : Lane) (v : Fin m → Leaf) (hv : Live a v)
    (b o n : Nat) (hb : b+n ≤ 41) (ho : o+n ≤ m) :
    j.segment a b o n = (List.finRange n).map (fun i =>
      (j.idx ⟨b+i.val,by omega⟩,v ⟨o+i.val,by omega⟩)) := by
  apply congrArg (fun f => (List.finRange n).map f)
  funext i
  have h : b+i.val < 41 := by omega
  apply Prod.ext
  · simp [dest,pos,h]
  · exact hv ⟨o+i.val,by omega⟩

/-- Align the three scatter points (six destination segments) and every lane
    of all four batches with the independently defined AArch64 schedule. -/
theorem schedule (H : Short) (p : Key) (a b c : Lane)
    (ha : Live a (j.a2 H p)) (hb : Live b (j.b3 H p)) (hc : Live c (j.a4 H p)) :
    specQuadFold64 (four H p) j.l.val j.t j.u (elt (j.collect a b c)) =
    wotsVerifyAarch64 (hash H p) (four H p) j.l.val j.t j.u j.idx (elt j.w) := by
  have r (xs : Updates) : elt (scatter j.w xs) = scatterList (elt j.w) xs := funext (elt_table _)
  simp only [collect,send,scat_flat,r]
  rw [j.segEq a _ ha 15 15 7 (by decide) (by decide),
      j.segEq b _ hb 6 6 9 (by decide) (by decide),
      j.segEq b _ hb 27 20 2 (by decide) (by decide),
      j.segEq c _ hc 0 0 6 (by decide) (by decide),
      j.segEq c _ hc 22 6 5 (by decide) (by decide),
      j.segEq c _ hc 29 11 12 (by decide) (by decide)]
  simp only [Nat.zero_add]
  rfl

theorem settles (H : Short) (D : Long) (p : Key) (m : Leaf) (a b c : Lane)
    (ha : Live a (j.a2 H p)) (hb : Live b (j.b3 H p)) (hc : Live c (j.a4 H p))
    (hp : ValidActivePartition (verStepOf (packed H D) (bytes m)) j.idx) :
    specQuadFold64 (four H p) j.l.val j.t j.u (elt (j.collect a b c)) =
    buffer (n := 16#usize) (verifyWotsPk (packed H D) (bytes p) j.l j.t j.u (bytes m)
      (fun i => bytes (elt j.w i))) := by
  apply bytes_inj.mp
  rw [j.schedule H p a b c ha hb hc, wotsVerifyAarch64_eq_spec _ _ _ _ _ _ _ hp,
      convertWots, Review.Wots.sequential H D _ _ _ _ j.ht j.hu,bytes_buffer]
end Job
end Source.Fast
#print axioms Source.Fast.Job.schedule
#print axioms Source.Fast.Job.settles
