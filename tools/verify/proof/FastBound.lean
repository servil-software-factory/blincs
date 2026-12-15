import RunFast
open Aeneas Aeneas.Std Result blincs_verify
open SlincsV2EndToEnd SlincsV2Prob SlincsV2Prob.Sample SlincsV2Prob.Capped
namespace Source.Fast

/-- Only functions from blake3-servil-core. In particular there is NO slot
    for WOTS, unranking, signature verification, or any other internal body. -/
structure Backend where
  init : Result Unit
  compress : Key → S U8 → U64 → Result Key
  digest : Key → S U8 → Result Key
  many : {n : Usize} → Key → S (A U8 n) → S U64 → S Leaf → Result (S Leaf)
  ascend : Key → Leaf → S Leaf → U32 → U64 → U64 → Result Leaf
  forest : Key → S Leaf → Usize → Usize → S U32 → Option (S U64) →
    S U64 → U64 → S Leaf → Result (S Leaf)

-- The isolated WOTS slice is evaluated in a context where attempting to
-- delegate to a high-level WOTS oracle would explicitly fail.
@[instance_reducible] def raw (b : Backend) : Engine where
  init := b.init
  compress := b.compress
  hash := b.digest
  many := b.many
  ascend := b.ascend
  forest := b.forest
  wots _ _ _ _ _ _ _ := .fail .panic

def openScratch (s : WotsVerifyScratch) : rust_wave.WotsVerifyScratch :=
  { endpoints := s.endpoints, w_a := s.w_a, w_b := s.w_b, w_ctr := s.w_ctr, mid16 := s.mid16, mid4 := s.mid4 }
def closeScratch (s : rust_wave.WotsVerifyScratch) : WotsVerifyScratch :=
  { endpoints := s.endpoints, w_a := s.w_a, w_b := s.w_b, w_ctr := s.w_ctr, mid16 := s.mid16, mid4 := s.mid4 }

theorem scratch_roundtrip (s : WotsVerifyScratch) : closeScratch (openScratch s) = s := rfl

/-- Full writeback, including all dead lanes of scratch. -/
@[instance_reducible] def link (b : Backend) : Engine := { raw b with
  wots := fun sc p l t u m v => do
    let (x,d) ← @rust_wave.verify_wots_slice_with (raw b) (openScratch sc) p l t u m v
    ok (x,closeScratch d) }

structure Law (b : Backend) (H : Short) (D : Long) : Prop where
  base : HashLaw (raw b) H D
  batch : ManyLaw (raw b) H

variable {b : Backend} {H : Short} {D : Long}

theorem Law.hash (h : Law b H D) : HashLaw (link b) H D where
  init := h.base.init
  block := h.base.block
  message := h.base.message
  short := h.base.short
  many := h.base.many
  ascend := h.base.ascend
  forest := h.base.forest

theorem Law.derive (h : Law b H D) : WotsLaw (link b) H D := by
  intro sc p l t u m v hv ht hu
  obtain ⟨sc',eq⟩ := kernel_ok (B := raw b) h.base h.batch (openScratch sc) p l t u m v hv ht hu
  refine ⟨closeScratch sc',?_⟩
  change (do
    let (x,d) ← @rust_wave.verify_wots_slice_with (raw b) (openScratch sc) p (word l.val) (word t) (word u) m v
    ok (x,closeScratch d)) = _
  rw [eq,bind_tc_ok]

/-- Two-sided equivalence of the actual fixed-size fast-index verifier on all
    keys, messages and signatures, with only the external library contracts. -/
theorem check (h : Law b H D) (k : Public) (m : S U8) (s : Signature) :
    let valid := verifyBytes (packed H D) concreteDecVK concreteDecSig (bytes k).val (msg m) (bytes s).val
    (@run (link b) k m s = ok (.Ok ()) ↔ valid) ∧
    (@run (link b) k m s = ok (.Err ()) ↔ ¬valid) ∧
    (@run (link b) k m s = ok (.Ok ()) ∨ @run (link b) k m s = ok (.Err ())) :=
  Source.verify (B := link b) h.hash h.derive k m s

/-- Extra mathematical decoder for arbitrary byte lists. -/
theorem check_raw (h : Law b H D) (k : List UInt8) (m : S U8) (s : List UInt8) :
    let valid := verifyBytes (packed H D) concreteDecVK concreteDecSig k (msg m) s
    (@verifyRaw (link b) k m s = ok (.Ok ()) ↔ valid) ∧
    (@verifyRaw (link b) k m s = ok (.Err ()) ↔ ¬valid) ∧
    (@verifyRaw (link b) k m s = ok (.Ok ()) ∨ @verifyRaw (link b) k m s = ok (.Err ())) :=
  Source.verifyRaw_iff (B := link b) h.hash h.derive k m s

/-- Hybrid: reference keygen/sign plus the actual fixed-index Rust verifier.
    The inequality is not a statement of numerical hardness of the games. -/
theorem bound {U n per : Nat} (h : Law b H D) (h64 : System.Platform.numBits = 64)
    (c : FinDist (Player U Msg n per)) (cap : Cap)
    (hu : U ≤ 10^15) (hc : 0 < totalW c) :
    let d := runs alphabet c; let p := packed H D
    let T := totalW d; let G := mass d (good cap); let Den := denominator cap
    0 < G ∧ mass d (Review.Transfer.wins (hybridAPI (link b) H D h64)) * G * Den ≤
      numerator U cap * T * G + prfs p d * G * Den + post p d cap * T * Den :=
  hybrid_security_bound (B := link b) h.hash h.derive h64 c cap hu hc

/-- A value model for the six hash operations, proving the requirements are
    consistent for every H,D satisfying the structural short-message identity.
    This is NOT a proof of the assembly or of its dispatch. -/
def valueBackend (H : Short) (D : Long) : Backend where
  init := ok ()
  compress p z t := ok (buffer (n := 32#usize) (H (bytes p) (z.val.map byte) t.val))
  digest p z := ok (buffer (n := 32#usize) (D (bytes p) (z.val.map byte)))
  many p x c _ := ok (.from (rows H p x.val c.val) (by
    rw [rows,List.length_zipWith];exact Nat.le_trans (Nat.min_le_left ..) x.property))
  ascend := (specEngine H D).ascend
  forest := (specEngine H D).forest

theorem valueLaw (H : Short) (D : Long) (h : ∀ p m, m.length ≤ 64 → D p m = H p m 0) :
    Law (valueBackend H D) H D := by
  have g := specEngine_hashLaw H D h
  have mh : ManyLaw (raw (valueBackend H D)) H := by
    intro n p x c d _ _ _ _ _
    exact ⟨_,rfl,Slice.from_val _ _⟩
  refine ⟨⟨rfl,g.block,g.message,h,?_,g.ascend,g.forest⟩,mh⟩
  intro p x c d hc
  exact batch (B := raw (valueBackend H D)) mh p x c d (.inr rfl) (by simp) hc
end Source.Fast
#print axioms Source.Fast.Law.derive
#print axioms Source.Fast.check
#print axioms Source.Fast.check_raw
#print axioms Source.Fast.bound
#print axioms Source.Fast.valueLaw
