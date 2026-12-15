import For
open Aeneas Aeneas.Std Result blincs_verify
open SlincsV2EndToEnd SlincsV2Prob.Sample SlincsV2Prob.Capped
namespace Source

/-! Value contracts of the *untranslated* calls. Only the call shapes reached
    by the target are required; no premise mentions verification/freshness.
    The forest/path contracts are plain consecutive pairs with an additive
    base and stride; the published addressed Merkle trees are NOT assumed. -/
abbrev Long := Seed → List UInt8 → Seed
abbrev Batch (T : Type) := A T 4#usize
abbrev Block64 := A U8 64#usize
abbrev Roots := A Leaf 16#usize

def trunc (H : Short) (p : Seed) (bs : List UInt8) (c : Nat) := (halves (H p bs c)).1

def rise (H : Short) (p : Seed) (delta : Nat) : Nat → Nat → Node → List Node → Node
  | _, _, a, [] => a
  | base, i, a, b::rest =>
    let payload := if i%2 = 0 then a.val ++ b.val else b.val ++ a.val
    rise H p delta (base + delta) (i/2) (trunc H p payload (base + i/2)) rest

def lane4 (H : Short) (p : Key) (blocks : Batch Block64) (c : Batch U64) : Batch Leaf :=
  table fun i => buffer (trunc H (bytes p) (bytes (elt blocks i)).val (elt c i).val)

def forest16 (H : Short) (p : Key) (s : S Leaf) (hs : s.val.length = 192)
    (idx : Fors.Ind) (tc base : Fors.Ctrs) (delta : U64) : Roots :=
  table fun i =>
    let a := s.val[i.val*12]'(by have hi : i.val < 16 := i.isLt; omega)
    let y := trunc H (bytes p) (bytes a).val (elt tc i).val
    buffer (rise H (bytes p) delta.val (elt base i).val (elt idx i).val y (Layout.tail s i hs))

/-- Sufficient room for *every* path counter (and one extra increment). -/
def Room (h i base d : Nat) := 0 < d ∧ i < d ∧ i < 2^h ∧ base + h*d + i < 2^58

/-- Raw interfaces at the linked BLAKE3 boundary, plus the exact relationship
    between whole-message hashing and the short-message branch. -/
structure HashLaw (B : Engine) (H : Short) (D : Long) : Prop where
  init : B.init = ok ()
  block : ∀ (p : Key) (z : S U8) (t : U64), z.val.length ≤ 64 → t.val < 2^58 →
    B.compress p z t = ok (buffer (n := 32#usize) (H (bytes p) (z.val.map byte) t.val))
  message : ∀ (p : Key) (z : S U8), 64 < z.val.length →
    B.hash p z = ok (buffer (n := 32#usize) (D (bytes p) (z.val.map byte)))
  short : ∀ (p : Seed) (m : List UInt8), m.length ≤ 64 → D p m = H p m 0
  many : ∀ (p : Key) (z : Batch Block64) (ts : Batch U64) (out : Batch Leaf),
    (∀ i : Fin 4, (elt ts i).val < 2^58) →
    B.many p z.to_slice ts.to_slice out.to_slice = ok (lane4 H p z ts).to_slice
  ascend : ∀ (p : Key) (a : Leaf) (s : S Leaf) (i : U32) (b d : U64),
    s.val.length ≤ 14 → Room s.val.length i.val b.val d.val →
    B.ascend p a s i b d =
      ok (buffer (n := 16#usize) (rise H (bytes p) d.val b.val i.val (bytes a) (s.val.map bytes)))
  forest : ∀ (p : Key) (s : S Leaf) (hs : s.val.length = 192) (xs : Fors.Ind)
      (ts bs : Fors.Ctrs) (d : U64) (out : Roots),
    (∀ i : Fin 16, (elt ts i).val < 2^58 ∧ Room 11 (elt xs i).val (elt bs i).val d.val) →
    B.forest p s 12#usize 11#usize xs.to_slice (some ts.to_slice) bs.to_slice d out.to_slice =
      ok (forest16 H p s hs xs ts bs d).to_slice

/-- Deliberately separate from HashLaw. The SIMD WOTS routine `verify_wots_slice_with`
    is internal Rust, NOT a hash primitive. Its scratch is threaded, never reset
    by assumption, and no input/output relation is required of scratch itself. -/
def WotsLaw (B : Engine) (H : Short) (D : Long) : Prop :=
  ∀ (sc : WotsVerifyScratch) (p : Key) (l : Fin 3) (t u : Nat)
    (m : Leaf) (v : S U8) (hv : v.val.length = 1024), t < 2^22 → u < 2^14 →
    ∃ sc', B.wots sc p (word l.val) (word t) (word u) m v =
      ok (buffer (n := 16#usize) (verifyWotsPk (packed H D) (bytes p) l t u (bytes m) (Layout.row v hv)), sc')

variable {H : Short} {D : Long} [B : Engine]

theorem low_call (law : HashLaw B H D) (p : Key) (s : S U8) (t : U64)
    (hs : s.val.length ≤ 64) (ht : t.val < 2^58) :
    compress_at_n p s t = ok (buffer (n := 16#usize) (trunc H (bytes p) (s.val.map byte) t.val)) := by
  simp (disch := simp) only [compress_at_n,blake3_servil_core.throughput.TreeHasher.compress_at,
    law.block p s t hs ht,bind_ok,blake3_servil_core.Hash.as_bytes,
    Std.lift,Std.Array.to_slice_mut,uncurry_apply_pair,N,leftA,cp]
  apply congrArg ok
  apply restore
  unfold trunc
  rw [← bytes_buffer (n := 32#usize) (H _ _ _), ← low_eq,buffer_bytes]
  simp [low16]

theorem whole_call (law : HashLaw B H D) (k : Key) (m : S U8) :
    (if m.len ≤ 64#usize then do
        let a ← blake3_servil_core.throughput.TreeHasher.new (.Keyed k)
        let b ← blake3_servil_core.throughput.TreeHasher.on_this_core a
        let c ← blake3_servil_core.throughput.TreeHasher.compress_at b m 0#u64
        blake3_servil_core.Hash.as_bytes c
      else do
        let c ← blake3_servil_core.convenience.hash_with (.Keyed k) m
        blake3_servil_core.Hash.as_bytes c) = ok (buffer (n := 32#usize) (D (bytes k) (msg m).val)) := by
  simp only [UScalar.le_equiv,Slice.len_val,Slice.length,valLit,msg,
    blake3_servil_core.throughput.TreeHasher.new,blake3_servil_core.throughput.TreeHasher.on_this_core,
    blake3_servil_core.throughput.TreeHasher.compress_at,blake3_servil_core.Hash.as_bytes,
    blake3_servil_core.convenience.hash_with,bind_ok]
  split
  · rename_i hs
    rw [law.block _ _ _ hs (by simp),bind_ok,law.short _ _ (by simp [hs])]; rfl
  · rename_i hs
    rw [law.message _ _ (by omega),bind_ok]
end Source

#print axioms Source.low_call
#print axioms Source.whole_call
