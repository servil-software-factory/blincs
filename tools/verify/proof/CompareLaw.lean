import Compare.Funs
import Octets
open Aeneas Aeneas.Std Result
namespace Source.Digest

theorem inject (a b : List U8) (l : a.length = b.length) (h : le a = le b) : a = b := by
  induction a generalizing b with
  | nil => exact (List.eq_nil_of_length_eq_zero l.symm).symm
  | cons x a ih =>
    cases b with
    | nil => simp at l
    | cons y b =>
      have hx : x.val < 256 := x.hBounds
      have hy : y.val < 256 := y.hBounds
      rw [le_cons,le_cons] at h
      have xeq := UScalar.eq_of_val_eq (show x.val = y.val by omega)
      rw [xeq,ih b (by simpa using l) (by omega)]

theorem read (p : Operand) (i : Nat) (h : i+8 ≤ 32) :
    (load p i h).toNat = le ((p.val.drop i).take 8) := by
  let z : A U8 8#usize := .from ((p.val.drop i).take 8) (by simp;omega)
  change (core.num.U64.from_le_bytes z).val = _
  simp only [fromLE64,z,Std.Array.from_val]

theorem same (p q : Operand) (i : Nat) (h : i+8 ≤ 32) (e : load p i h = load q i h) :
    (p.val.drop i).take 8 = (q.val.drop i).take 8 :=
  inject _ _ (by simp) ((read p i h).symm.trans ((congrArg BitVec.toNat e).trans (read q i h)))

theorem parts (x : Operand) : x.val = (x.val.drop 0).take 8 ++ ((x.val.drop 8).take 8 ++
    ((x.val.drop 16).take 8 ++ (x.val.drop 24).take 8)) := by
  have combine (i : Nat) : (x.val.drop i).take 8 ++ x.val.drop (i+8) = x.val.drop i := by
    rw [← List.drop_drop,List.take_append_drop]
  have last : (x.val.drop 24).take 8 = x.val.drop 24 := List.take_of_length_le (by simp)
  rw [last,combine 16,combine 8,combine 0,List.drop_zero]

/-- The four 64-bit comparisons represented by the extracted integer template
    together check all 32 bytes. No assumption that its value is equality. -/
theorem exact_block (p q : Operand) : eq32 p q = decide (p = q) := by
  apply Bool.eq_iff_iff.mpr
  simp only [eq32,decide_eq_true_eq,BitVec.or_eq_zero_iff,BitVec.xor_eq_zero_iff]
  constructor
  · intro h
    split at h
    · rename_i e
      obtain ⟨⟨h0,h8⟩,h16,h24⟩ := e
      apply Std.Array.ext
      rw [parts p,parts q,same p q 0 _ h0,same p q 8 _ h8,same p q 16 _ h16,same p q 24 _ h24]
    · exact False.elim (h rfl)
  · rintro rfl
    simp

/-- The actual 0.20 caller is now the implementation of the BLINCS adapter. -/
theorem replacement : rust_compare.blake3_servil_core.Hash.Insts.CoreCmpPartialEqArrayU832.eq =
    blincs_verify.blake3_servil_core.Hash.Insts.CoreCmpPartialEqArrayU832.eq := rfl

theorem compared (x y : Key) : blincs_verify.blake3_servil_core.Hash.Insts.CoreCmpPartialEqArrayU832.eq x y =
    ok (decide (x = y)) := by
  rw [← replacement]
  simp only [rust_compare.blake3_servil_core.Hash.Insts.CoreCmpPartialEqArrayU832.eq,
    rust_compare.blake3_servil_core.ct.eq_32,exact_block]
end Source.Digest
#print axioms Source.Digest.exact_block
#print axioms Source.Digest.replacement
#print axioms Source.Digest.compared
