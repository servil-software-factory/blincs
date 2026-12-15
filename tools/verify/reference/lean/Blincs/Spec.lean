import Blincs.API
import Blincs.HashProof
import Blincs.Spec.Transfer

/-! The target of the refinement: the paper's byte game with *both*
primitive parameters instantiated by the pinned BLAKE3 Lean specification.
The long XOF prefix expresses byte seeking mathematically. Only this proof
side uses that prefix or the abstract probability distributions. -/
namespace Blincs
open SlincsV2EndToEnd SlincsV2S1 SlincsV2Prob Sample Capped B3

namespace Spec

private theorem window_length (k b : ByteArray) (t : Nat) :
    ((Blake3.keyed_hash k b (64*t+32)).data.toList.drop (64*t)).length = 32 := by
  unfold Blake3.keyed_hash Blake3.blake3
  rw [output_seek]
  simp [Blake3.bytesLE, List.map_const']

/-- Read 32 bytes at byte seek 64*t. THF node calls only take the low half. -/
def xof (k : Seed) (b : List UInt8) (t : Nat) : Seed :=
  ⟨(Blake3.keyed_hash (buffer k.val) (buffer b) (64*t+32)).data.toList.drop (64*t),
   window_length _ _ _⟩

/-- Ordinary 32-byte keyed BLAKE3, including the full tree mode. -/
def hash (k : Seed) (b : List UInt8) : Seed :=
  ⟨(Blake3.keyed_hash (buffer k.val) (buffer b) 32).data.toList, window_length _ _ 0⟩

def P : Prim Msg := packed xof hash

abbrev pk := Review.Transfer.pk P
abbrev sig := Review.Transfer.sig P
abbrev valid := Review.Transfer.valid P

end Spec

namespace Wire

@[simp] theorem readNode_node (a : Row) : readNode (node a) = a := read_row a
@[simp] theorem readSeed_seed (k : CV) : readSeed (seed k) = k := read_key k
@[simp] theorem node_readNode (x : Node) : node (readNode x) = x := Subtype.ext (rowAt_bytes x.property)
@[simp] theorem seed_readSeed (x : Seed) : seed (readSeed x) = x := Subtype.ext (keyAt_bytes x.property)

theorem node_inj {a b : Row} (h : node a = node b) : a = b := by
  simpa using congrArg readNode h

theorem same_iff (a b : Row) : same a b = true ↔ node a = node b := by
  rw [show node a = node b ↔ a = b from ⟨node_inj, congrArg node⟩]
  cases a; cases b
  simp [same, xorRow, UInt32.or_eq_zero_iff, UInt32.xor_eq_zero_iff, and_assoc]

@[simp] theorem view_readSig (s : Sig) : view (readSig s) = s := by
  cases s; simp [view, readSig, Function.comp_def]

end Wire

namespace Proof
open Blincs.Wire Blincs.Spec

theorem xof_empty (k : CV) (t : Nat) : xof (seed k) [] t = seed (B3.empty k t) := by
  apply Subtype.ext
  have e := short_eq k (buffer []) t (by simp)
  rw [block_empty, buffer_size] at e
  exact e.symm

theorem xof_one (k : CV) (a : Row) (t : Nat) :
    (halves (xof (seed k) a.bytes t)).1 = node (single k a t) := by
  have eq : xof (seed k) a.bytes t = seed (compress k ⟨a,zero,zero,zero⟩ t.toUInt64 16 27) := by
    apply Subtype.ext
    have e := short_eq k (buffer a.bytes) t (by simp)
    rw [block_one, buffer_size, row_len] at e
    exact e.symm
  rw [eq]; rfl

theorem xof_two (k : CV) (a b : Row) (t : Nat) :
    xof (seed k) (a.bytes ++ b.bytes) t = seed (pair k a b t) := by
  apply Subtype.ext
  have e := short_eq k (buffer (a.bytes ++ b.bytes)) t (by simp)
  rw [block_two, buffer_size, List.length_append, row_len, row_len] at e
  exact e.symm

theorem xof_cv (k x : CV) (t : Nat) :
    xof (seed k) (seed x).val t = seed (pair k x.lo x.hi t) := xof_two k x.lo x.hi t

theorem xof_four (k : CV) (a b c d : Row) (t : Nat) :
    (halves (xof (seed k) (a.bytes ++ b.bytes ++ c.bytes ++ d.bytes) t)).1 = node (quad k a b c d t) := by
  have eq : xof (seed k) (a.bytes ++ b.bytes ++ c.bytes ++ d.bytes) t =
      seed (compress k ⟨a,b,c,d⟩ t.toUInt64 64 27) := by
    apply Subtype.ext
    have e := short_eq k (buffer (a.bytes ++ b.bytes ++ c.bytes ++ d.bytes)) t (by simp)
    rw [block_four, buffer_size] at e
    simp only [List.length_append, row_len] at e
    exact e.symm
  rw [eq]; rfl

theorem keyed (k : CV) (xs : List UInt8) :
    Spec.hash (seed k) xs = seed (B3.keyed k (buffer xs)) := by
  apply Subtype.ext
  simp only [Spec.hash, seed]
  exact (keyed_eq k (buffer xs)).symm

theorem salt (sk p o : CV) (m : Msg) :
    seed (Core.salt sk p o (buffer m.val)) = P.prfMsg (P.prfSkPrf (seed sk) (seed p)) (seed o) m := by
  change _ = Spec.hash (xof (xof (seed sk) (seed p).val tSkPrf) (seed o).val tKdfSalt) m.val
  rw [xof_cv, xof_cv, keyed]; rfl

private theorem little (xs : List UInt8) : Core.little xs = bytesToNatLE xs := by
  induction xs <;> simp [Core.little, bytesToNatLE, *]

theorem challenge (p r : CV) (m : Msg) :
    Core.challenge p r (buffer m.val) = P.hMsg (seed p) (seed r) m := by
  let x := bytesToNatLE (xof (seed p) (Spec.hash (xof (seed p) (seed r).val tKMsg) m.val).val tHMsgFin).val
  change _ = (x / 2^176 % 2^30, fun i : Fin 16 => x / 2^(11*i.val) % 2^11)
  unfold Core.challenge x
  rw [xof_cv, keyed, xof_cv]
  simp only [little, seed]

theorem digits (a : Row) (c : Fin 64) : (Core.digits a)[c.val] = verStepOf P (node a) c := by
  simp only [Core.digits, little, Digits.steps, Vector.getElem_mk, List.getElem_toArray,
    Digits.unrank_eq, verStepOf, P, packed, mkConcreteCnsSlincsPrim, wotsMtBytes, bytes16ToNat, node]

theorem starts (sk : CV) (n : Nat) (t : Nat → Nat) (i : Nat) :
    node ((Core.starts sk n t).atIndex i) = lane i (xof (seed sk) [] (t (i/2))) := by
  have e (x : CV) : halves (seed x) = (node x.lo, node x.hi) := halves_join (node x.lo, node x.hi)
  rw [xof_empty, lane, e]
  unfold Core.Batch.atIndex Core.starts
  by_cases h : i/2 < n <;> simp [h, apply_ite node]

end Proof
end Blincs
