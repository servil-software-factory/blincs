import Verifier
import ActiveProof
import Transfer
open Aeneas Aeneas.Std Result blincs_verify
open SlincsV2EndToEnd SlincsV2Prob SlincsV2Prob.Sample SlincsV2Prob.Capped
namespace Source

/-! ## Non-vacuity / Consistency of `HashLaw` and `WotsLaw`

    For EVERY pair of primitives `(H, D)` satisfying the single BLAKE3
    short-message compatibility property `∀ p m, m.length ≤ 64 → D p m = H p m 0`,
    we construct an explicit `Engine` (zero axioms, zero sorries) satisfying
    BOTH `HashLaw` and `WotsLaw`. This rules out any vacuous contradiction in
    the hypotheses of `Source.verify`. -/

private def specMany (H : Short) {n : Usize} (p : Key) (z : S (A U8 n)) (ts : S U64)
    (out : S Leaf) : Result (S Leaf) :=
  if h : n = 64#usize then
    let z' : S (A U8 64#usize) := h ▸ z
    if hlen : z'.val.length = 4 ∧ ts.val.length = 4 ∧ out.val.length = 4 then
      let z4 : Batch Block64 := .from z'.val (by simp [hlen.1])
      let t4 : Batch U64 := .from ts.val (by simp [hlen.2.1])
      ok (lane4 H p z4 t4).to_slice
    else .fail .panic
  else .fail .panic

private def specForest (H : Short) (p : Key) (s : S Leaf) (stride hgt : Usize)
    (xs : S U32) (ts : Option (S U64)) (bs : S U64) (d : U64) (out : S Leaf) :
    Result (S Leaf) :=
  match ts with
  | none => .fail .panic
  | some tslice =>
    if h : stride = 12#usize ∧ hgt = 11#usize ∧ s.val.length = 192 ∧
        xs.val.length = 16 ∧ tslice.val.length = 16 ∧ bs.val.length = 16 ∧ out.val.length = 16 then
      let x16 : Fors.Ind := .from xs.val (by simp [h.2.2.2.1])
      let t16 : Fors.Ctrs := .from tslice.val (by simp [h.2.2.2.2.1])
      let b16 : Fors.Ctrs := .from bs.val (by simp [h.2.2.2.2.2.1])
      ok (forest16 H p s h.2.2.1 x16 t16 b16 d).to_slice
    else .fail .panic

private def specWots (H : Short) (D : Long) (sc : WotsVerifyScratch) (p : Key)
    (l : U8) (t : U32) (u : U16) (m : Leaf) (v : S U8) : Result (Leaf × WotsVerifyScratch) :=
  if h : l.val < 3 ∧ v.val.length = 1024 then
    ok (buffer (n := 16#usize)
      (verifyWotsPk (packed H D) (bytes p) ⟨l.val, h.1⟩ t.val u.val (bytes m) (Layout.row v h.2)), sc)
  else .fail .panic

@[instance_reducible]
def specEngine (H : Short) (D : Long) : Engine where
  init := ok ()
  compress p z t := ok (buffer (n := 32#usize) (H (bytes p) (z.val.map byte) t.val))
  hash p z := ok (buffer (n := 32#usize) (D (bytes p) (z.val.map byte)))
  many := specMany H
  ascend p a s i b d :=
    ok (buffer (n := 16#usize) (rise H (bytes p) d.val b.val i.val (bytes a) (s.val.map bytes)))
  forest := specForest H
  wots := specWots H D

theorem specEngine_hashLaw (H : Short) (D : Long)
    (hshort : ∀ p m, m.length ≤ 64 → D p m = H p m 0) :
    HashLaw (specEngine H D) H D where
  init := rfl
  block _ _ _ _ _ := rfl
  message _ _ _ := rfl
  short := hshort
  many p z ts out _ := by
    have hlen : z.to_slice.val.length = 4 ∧ ts.to_slice.val.length = 4 ∧ out.to_slice.val.length = 4 := by simp
    change specMany H p z.to_slice ts.to_slice out.to_slice = _
    unfold specMany
    rw [dite_eq_left rfl]
    dsimp only
    rw [dite_eq_left hlen]
    have hz : (Std.Array.from z.to_slice.val (by simp) : Batch Block64) = z := by apply Std.Array.ext; simp
    have ht : (Std.Array.from ts.to_slice.val (by simp) : Batch U64) = ts := by apply Std.Array.ext; simp
    rw [hz, ht]
  ascend _ _ _ _ _ _ _ _ := rfl
  forest p s hs xs ts bs d out _ := by
    have hcond : (12#usize : Usize) = 12#usize ∧ (11#usize : Usize) = 11#usize ∧
        s.val.length = 192 ∧ xs.to_slice.val.length = 16 ∧ ts.to_slice.val.length = 16 ∧
        bs.to_slice.val.length = 16 ∧ out.to_slice.val.length = 16 := by simp [hs]
    change specForest H p s 12#usize 11#usize xs.to_slice (some ts.to_slice) bs.to_slice d out.to_slice = _
    unfold specForest
    dsimp only
    rw [dite_eq_left hcond]
    have hx : (Std.Array.from xs.to_slice.val (by simp) : Fors.Ind) = xs := by apply Std.Array.ext; simp
    have ht : (Std.Array.from ts.to_slice.val (by simp) : Fors.Ctrs) = ts := by apply Std.Array.ext; simp
    have hb : (Std.Array.from bs.to_slice.val (by simp) : Fors.Ctrs) = bs := by apply Std.Array.ext; simp
    rw [hx, ht, hb]

theorem specEngine_wotsLaw (H : Short) (D : Long) :
    WotsLaw (specEngine H D) H D := by
  intro sc p l t u m v hv ht hu
  have hl : (word l.val : U8).val = l.val := wval (show l.val < 256 by omega)
  have ht' : (word t : U32).val = t := wval (show t < 2^32 by omega)
  have hu' : (word u : U16).val = u := wval (show u < 2^16 by omega)
  have hcond : (word l.val : U8).val < 3 ∧ v.val.length = 1024 := ⟨by rw [hl]; exact l.isLt, hv⟩
  refine ⟨sc, ?_⟩
  change specWots H D sc p (word l.val) (word t) (word u) m v = _
  unfold specWots
  rw [dite_eq_left hcond]
  simp only [ht', hu']
  have hfin : (⟨(word l.val : U8).val, hcond.1⟩ : Fin 3) = l := Fin.ext hl
  rw [hfin]

/-- Joint non-vacuity / consistency witness for the full boundary contract
    `HashLaw B H D ∧ WotsLaw B H D`. -/
theorem contract_satisfiable (H : Short) (D : Long)
    (hshort : ∀ p m, m.length ≤ 64 → D p m = H p m 0) :
    ∃ B : Engine, HashLaw B H D ∧ WotsLaw B H D :=
  ⟨specEngine H D, specEngine_hashLaw H D hshort, specEngine_wotsLaw H D⟩

end Source

#print axioms Source.specEngine_hashLaw
#print axioms Source.specEngine_wotsLaw
#print axioms Source.contract_satisfiable
