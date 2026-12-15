import Span
open Aeneas Aeneas.Std Result rust_farms
open SlincsV2EndToEnd SlincsV2S1 SlincsV2Prob Sample Capped
namespace Source.Desktop.Farm

def grouped (f : Nat → Leaf) (i : Nat) := Source.pair (f (2*i)) (f (2*i+1))

theorem pairwise (n : Nat) (f : Nat → Leaf) :
    ((line (2*n) f).map Std.Array.val).flatten = ((line n (grouped f)).map Std.Array.val).flatten := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm (2*n),line_add,show n+1 = 1+n by omega,line_add]
    have e : (fun i => grouped f (1+i)) = grouped (fun i => f (2+i)) := by
      funext i;unfold grouped;rw [Nat.mul_add,Nat.mul_one,Nat.add_assoc]
    rw [e,List.map_append,List.flatten_append,List.map_append,List.flatten_append,ih]
    congr 1
    simp [line,grouped,Source.pair]

theorem asBlocks {n : Usize} (hn : 0 < n.val) (s : S U8) (l : List (A U8 n))
    (h : s.val = (l.map Std.Array.val).flatten) :
    ∃ t, core.slice.Slice.as_chunks n s = ok (t,Slice.new U8) ∧ t.val = l := by
  have len : s.val.length = l.length * n.val := by rw [h,flat_len]
  have over : l.length < 2^UScalarTy.Usize.numBits := by
    have a := s.property
    rw [← UScalar.max_USize_eq,UScalar.max] at a
    have := Nat.le_mul_of_pos_right l.length hn
    have := size32
    omega
  let a : A (A U8 n) (word l.length) := .from l (wval over).symm
  exact ⟨a.to_slice,rechunk a s hn (by simp [h,a]),by simp [a]⟩

theorem viewPairs (s : S Leaf) (n : Nat) (f : Nat → Leaf) (hn : n ≤ 4096)
    (h : s.val = line (2*n) f) :
    ∃ (b : S U8) (p : S Key), core.slice.SliceArray.as_flattened s = ok b ∧
      core.slice.Slice.as_chunks 32#usize b = ok (p,Slice.new U8) ∧ p.val = line n (grouped f) := by
  have le : (s.val.map Std.Array.val).flatten.length ≤ Usize.max := by
    rw [h,flat_len,line_len,valLit,← UScalar.max_USize_eq,UScalar.max]
    have := size32;omega
  let b := Slice.from _ le
  have eq : b.val = ((line n (grouped f)).map Std.Array.val).flatten := by
    rw [show b.val = _ from Slice.from_val _ le,h,pairwise]
  obtain ⟨p,hp,l⟩ := asBlocks (by simp) b _ eq
  exact ⟨b,p,by rw [core.slice.SliceArray.as_flattened,dite_eq_left le],hp,l⟩

/-- One external primitive: equal-length batches of consecutive 32-byte
    compressions, with truncation. No tree, height or BLINCS addresses here. -/
def Sequential (v : VectorOps) (H : Short) : Prop :=
  ∀ (p : Key) (inp : S Key) (base : U64) (out : S Leaf) (n : Nat) (f : Nat → Key),
    inp.val = line n f → out.val.length = n → 0 < n → n ≤ 4096 → base.val + n ≤ 2^58 →
    ∃ z, v.seq32 p inp base out = ok z ∧ z.val = line n (fun i =>
      buffer (n := 16#usize) (trunc H (bytes p) (bytes (f i)).val (base.val+i)))

theorem sameLen {T U} (x : S T) (y : S U) (l : x.val.length = y.val.length) :
    x.len = y.len := UScalar.eq_of_val_eq (by simp [l])

theorem empty : core.slice.Slice.is_empty (Slice.new U8) = ok true := by simp [core.slice.Slice.is_empty]
theorem yes : massert True = ok () := rfl

theorem fuse {H : Short} [v : VectorOps] (seq : Sequential v H) (p : Key)
    (n : Nat) (hn : 0 < n) (hn' : n ≤ 4096) (c : Nat) (hc : c+n ≤ 2^58)
    (f g : Nat → Node)
    (step : ∀ i, i < n → g i = trunc H (bytes p) ((f (2*i)).val ++ (f (2*i+1)).val) (c+i))
    (s out : S Leaf) (hs : s.val = line (2*n) (fun i => buffer (n := 16#usize) (f i))) (hout : out.val.length = n) :
    ∃ (b : S U8) (pairs : S Key) (z : S Leaf), core.slice.SliceArray.as_flattened s = ok b ∧
      core.slice.Slice.as_chunks 32#usize b = ok (pairs,Slice.new U8) ∧
      engine.HashEngine.compress_many_32_seq ⟨p⟩ pairs (word c) out = ok z ∧
      z.val = line n (fun i => buffer (n := 16#usize) (g i)) := by
  have wc : (word c : U64).val = c := wval (show c < 2^64 by omega)
  obtain ⟨b,a,hb,ha,e⟩ := viewPairs _ _ _ hn' hs
  obtain ⟨z,hz,eq⟩ := seq p a (word c) out n _ e hout hn hn' (by rwa [wc])
  refine ⟨b,a,z,hb,ha,?_,?_⟩
  · have l := sameLen a out (by rw [e,line_len,hout])
    simp only [engine.HashEngine.compress_many_32_seq,l,yes,bind_ok,
      blake3_servil_core.throughput.TreeHasher.compress_many_32_sequential_trunc16,hz]
  · rw [eq,wc];apply line_eq
    intro i hi
    rw [step i hi]
    have be (a b : Node) : (bytes (Source.pair (buffer a) (buffer b))).val = a.val ++ b.val := by
      simp [Source.pair,Function.comp_def]
    rw [grouped,be]

def stage (P : Prim Msg) (k p : Seed) (l : Fin 3) (t h : Nat) :=
  merkleBuild (P.htNode p l.val t) (tileLeaf P k p l t) h

def cells (f : Nat → Node) (i : Nat) : Leaf := buffer (f i)

theorem parents {H : Short} [v : VectorOps] (seq : Sequential v H) (D : Long) (p : Key) (k : Seed)
    (l : Fin 3) (t h a n : Nat) (ht : t < 2^22) (hh : h < 14) (hn : 0 < n) (hn' : n ≤ 4096)
    (ha : a+n ≤ 8192) (s out : S Leaf)
    (hs : s.val = line (2*n) (fun i => cells (stage (packed H D) k (bytes p) l t h) (2*a+i)))
    (hout : out.val.length = n) :
    ∃ b pairs z, core.slice.SliceArray.as_flattened s = ok b ∧
      core.slice.Slice.as_chunks 32#usize b = ok (pairs,Slice.new U8) ∧
      engine.HashEngine.compress_many_32_seq ⟨p⟩ pairs (word (tHtNode l.val t (h+1) a)) out = ok z ∧
      z.val = line n (fun i => cells (stage (packed H D) k (bytes p) l t (h+1)) (a+i)) := by
  apply fuse seq p n hn hn' (tHtNode l.val t (h+1) a) (by unfold tHtNode payHtNode;omega)
    (fun i => stage (packed H D) k (bytes p) l t h (2*a+i))
    (fun i => stage (packed H D) k (bytes p) l t (h+1) (a+i)) _ s out hs hout
  intro i _
  unfold stage
  rw [merkleBuild, Nat.mul_add 2 a i, Nat.add_assoc (2*a) (2*i),
    show tHtNode l.val t (h+1) a+i = tHtNode l.val t (h+1) (a+i) by unfold tHtNode payHtNode;omega]
  rfl
end Source.Desktop.Farm
#print axioms Source.Desktop.Farm.parents
