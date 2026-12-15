import Fused
open Aeneas Aeneas.Std Result blincs_verify
open SlincsV2EndToEnd SlincsV2S1 SlincsV2Prob.Sample SlincsV2Prob.Capped
namespace Source

theorem flat_len {n} (l : List (A U8 n)) :
    (l.map Std.Array.val).flatten.length = l.length * n.val := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.flatten_cons,List.length_append,ih,a.property,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem flat_nth {n} (l : List (A U8 n)) (i : Nat) (h : i < l.length) :
    (((l.map Std.Array.val).flatten).drop (i*n.val)).take n.val = l[i].val := by
  induction l generalizing i with
  | nil => simp at h
  | cons a l ih =>
    rw [List.map_cons,List.flatten_cons]
    cases i with
    | zero =>
      rw [Nat.zero_mul,List.drop_zero,List.getElem_cons_zero,← a.property,List.take_left]
    | succ i =>
      rw [Nat.succ_mul, Nat.add_comm, ← List.drop_drop,
        show (a.val ++ (l.map Std.Array.val).flatten).drop n.val = _ from
          (by rw [← a.property,List.drop_left] :
            (a.val ++ (l.map Std.Array.val).flatten).drop n.val = (l.map Std.Array.val).flatten),
        List.getElem_cons_succ]
      exact ih i (by simpa using h)

/-- When the slice is the concatenation of a fixed number of whole blocks,
    the core model returns exactly those blocks, in order, and no remainder. -/
theorem rechunk {n k} (x : A (A U8 n) k) (s : S U8) (h : 0 < n.val)
    (e : s.val = (x.val.map Std.Array.val).flatten) :
    core.slice.Slice.as_chunks n s = ok (x.to_slice, Slice.new U8) := by
  have len : s.val.length = k.val * n.val := by rw [e,flat_len,x.property]
  have full : s.val.length / n.val = k.val := by rw [len,Nat.mul_div_cancel _ h]
  have rest : Views.tail n s = Slice.new U8 := by
    apply Slice.ext
    rw [Views.tail,Slice.from_val,full,← len,List.drop_length,Slice.new_val]
  have blocks : Views.chunks n s = x.to_slice := by
    apply Slice.ext
    rw [Views.chunks,Slice.from_val,Std.Array.to_slice,Slice.from_val]
    apply List.ext_getElem (by rw [List.length_ofFn,full,x.property])
    intro i _ hi
    apply Std.Array.ext
    simp only [List.getElem_ofFn,Views.block,Std.Array.from_val]
    rw [e,flat_nth x.val i hi]
  simp [core.slice.Slice.as_chunks, Nat.ne_of_gt h, rest,blocks]

local instance : NeZero 4#usize.val := ⟨by simp⟩
local instance : NeZero 16#usize.val := ⟨by simp⟩

theorem four_elts {T : Type} (a : Batch T) :
    a.val = [elt a 0,elt a 1,elt a 2,elt a 3] := by
  exact (tab a).symm

namespace Quad

def combine (a b c d : Leaf) : Block64 := .from (a.val ++ b.val ++ c.val ++ d.val) (by simp)

def group (x : Roots) : Batch Block64 := table fun (i : Fin 4) =>
  combine (elt x ⟨4*i.val,by simp;omega⟩) (elt x ⟨4*i.val+1,by simp;omega⟩)
    (elt x ⟨4*i.val+2,by simp;omega⟩) (elt x ⟨4*i.val+3,by simp;omega⟩)

def last (x : Batch Leaf) : Block64 := combine (elt x 0) (elt x 1) (elt x 2) (elt x 3)

private theorem at4 (x : Batch Leaf) :
    (x.val.map Std.Array.val).flatten = (last x).val := by
  rw [four_elts x]
  simp [last,combine]

private theorem at16 (x : Roots) :
    (x.val.map Std.Array.val).flatten = ((group x).val.map Std.Array.val).flatten := by
  have ex : x.val = [elt x 0,elt x 1,elt x 2,elt x 3,elt x 4,elt x 5,elt x 6,elt x 7,
      elt x 8,elt x 9,elt x 10,elt x 11,elt x 12,elt x 13,elt x 14,elt x 15] := (tab x).symm
  rw [ex,four_elts (group x)]
  simp only [group,elt_table,combine,Std.Array.from_val,List.map_cons,List.map_nil,
    List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc]
  rfl

theorem finish_view (x : Batch Leaf) :
    core.slice.SliceArray.as_flattened x.to_slice = ok (last x).to_slice := by
  have e : (x.to_slice.val.map Std.Array.val).flatten = (last x).to_slice.val := by
    simp [at4]
  have h := (last x).to_slice.property
  unfold core.slice.SliceArray.as_flattened
  simp only [e,h,↓reduceDIte, Slice.val_from]

theorem first_view (x : Roots) : ∃ s : S U8,
    core.slice.SliceArray.as_flattened x.to_slice = ok s ∧
    core.slice.Slice.as_chunks 64#usize s = ok ((group x).to_slice,Slice.new U8) := by
  have small : 256 ≤ Usize.max := by rw [← UScalar.max_USize_eq,UScalar.max]; have := size32; omega
  have bound : (x.to_slice.val.map Std.Array.val).flatten.length ≤ Usize.max := by
    rw [flat_len]; simpa using small
  refine ⟨.from _ bound,?_,?_⟩
  · simp only [core.slice.SliceArray.as_flattened,bound,↓reduceDIte]
  apply rechunk _ _ (by simp)
  rw [Slice.from_val]; simpa using at16 x

/-- The raw base and its checked increments are exactly the four first-level counters. -/
def ctrs (j : Nat) : Batch U64 := table fun i => word (tForsQuad j 0 i.val)

theorem ctrs_val (j : Nat) (hj : j < 2^30) (i : Fin 4) :
    (elt (ctrs j) i).val = tForsQuad j 0 i.val := by
  rw [ctrs, elt_table]; apply wval; have hv : 4#usize.val = 4 := rfl
  change _ < 2^64; unfold tForsQuad payForsQuad; omega

theorem ctr_room (j : Nat) (hj : j < 2^30) (i : Fin 4) : (elt (ctrs j) i).val < 2^58 := by
  rw [ctrs_val _ hj]; have := i.isLt; unfold tForsQuad payForsQuad; omega

theorem ctr_add (j : Nat) (hj : j < 2^30) (d : U64) (hd : d.val < 4) :
    (word (tForsQuad j 0 0) : U64) + d = ok (word (tForsQuad j 0 d.val) : U64) := by
  have e : (word (tForsQuad j 0 0) : U64).val = tForsQuad j 0 0 := by
    apply wval; change _ < 2^64; unfold tForsQuad payForsQuad; omega
  rw [addW _ _ (by rw [e];change _ < 2^64;unfold tForsQuad payForsQuad;omega),e]
  exact congrArg (fun n => ok (word n : U64)) (show tForsQuad j 0 0+d.val = tForsQuad j 0 d.val by
    unfold tForsQuad payForsQuad;omega)

theorem ctr_mk (j : Nat) :
    Std.Array.make 4#usize [word (tForsQuad j 0 0),word (tForsQuad j 0 1),
      word (tForsQuad j 0 2),word (tForsQuad j 0 3)] = ctrs j := by
  apply Std.Array.ext; rw [Std.Array.make_val,four_elts]; simp only [ctrs,elt_table]; rfl
end Quad
end Source

namespace Source.Quad
variable {H : Short} {D : Long}

theorem q0 (j : Nat) (hj : j < 2^30) (v : U8) (hv : v.val < 4) :
    t_fors_quad (word j) v 0#u8 = ok (word (tForsQuad j v.val 0) : U64) := by
  have hj' : (word j : U32).val = j := wval (show j < 2^32 by omega)
  rw [Addresses.shared.2.2.2.2.1, (Addresses.foldF _ _ _ (by rw [hj']; exact hj) hv
    (by simp)).1,hj',valLit]

theorem fold [B : Engine] (law : HashLaw B H D) (p : Key) (j : Nat) (hj : j < 2^30) (x : Roots) :
    fold_fors_quad p (word j) x =
      ok (buffer (n := 16#usize) (trunc H (bytes p)
        (bytes (last (lane4 H p (group x) (ctrs j)))).val (tForsQuad j 1 0))) := by
  obtain ⟨s,hs,he⟩ := first_view x
  have h : (word (tForsQuad j 1 0) : U64).val = tForsQuad j 1 0 := by
    apply wval; change _ < 2^64; unfold tForsQuad payForsQuad; omega
  let out : Batch Leaf := .repeat _ (.repeat _ 0#u8)
  have hh := law.many p (group x) (ctrs j) out (ctr_room j hj)
  have b : core.slice.Slice.is_empty (Slice.new U8) = ok true := by simp [core.slice.Slice.is_empty]
  have a : massert True = ok () := rfl
  unfold out at hh
  simp only [fold_fors_quad,Std.lift,bind_ok,hs,he,uncurry_apply_pair,b,a,q0 j hj 0#u8 (by simp),
    q0 j hj 1#u8 (by simp),valLit,ctr_add j hj 1#u64 (by simp),ctr_add j hj 2#u64 (by simp),
    ctr_add j hj 3#u64 (by simp),ctr_mk,Std.Array.to_slice_mut,
    blake3_servil_core.throughput.TreeHasher.compress_many_at_trunc16,hh]
  rw [restore out _ (lane4 H p (group x) (ctrs j)) (by simp),finish_view,bind_ok,
    low_call law _ _ _ (by simp) (by rw [h];unfold tForsQuad payForsQuad;omega),h]
  simp

def Q0 (Q : Nat → Nat → Node → Node → Node → Node → Node)
    (x : Fin 16 → Node) (i : Fin 4) :=
  Q 0 i.val (x ⟨4*i.val,by omega⟩) (x ⟨4*i.val+1,by omega⟩)
    (x ⟨4*i.val+2,by omega⟩) (x ⟨4*i.val+3,by omega⟩)

theorem template (Q : Nat → Nat → Node → Node → Node → Node → Node)
    (d : Node) (f : Fin 16 → Node) :
    quadFold16 Q d (List.ofFn f) = Q 1 0 (Q0 Q f 0) (Q0 Q f 1) (Q0 Q f 2) (Q0 Q f 3) := by rfl

theorem together (a b c d : Leaf) : (bytes (combine a b c d)).val =
    (bytes a).val ++ (bytes b).val ++ (bytes c).val ++ (bytes d).val := by
  simp [combine]

theorem lanes (H : Short) (D : Long) (p : Key) (j : Nat) (hj : j < 2^30) (x : Roots) (i : Fin 4) :
    bytes (elt (lane4 H p (group x) (ctrs j)) i) =
      Q0 ((packed H D).forsQuad (bytes p) j) (fun i => bytes (elt x i)) i := by
  rw [lane4,elt_table,bytes_buffer,ctrs_val _ hj,group,elt_table,together]; rfl

theorem agrees [B : Engine] (law : HashLaw B H D) (p : Key) (j : Nat) (hj : j < 2^30) (x : Roots) :
    fold_fors_quad p (word j) x = ok (buffer (n := 16#usize)
      (quadFold16 ((packed H D).forsQuad (bytes p) j) (packed H D).defNode
        (List.ofFn fun i : Fin 16 => bytes (elt x i)))) := by
  rw [fold law p j hj x,template,last,together]
  simp only [lanes H D _ _ hj]
  rfl

theorem aggregate [B : Engine] (law : HashLaw B H D) (p x : Key) (s : Signature) :
    fold_fors_quad p (word (Select.slot x)) (Fors.roots H D p x s) = ok (buffer (n := 16#usize)
      (verifyForsPk (packed H D) (bytes p) (Select.slot x) (fun i => Select.digit x i.val) (Layout.view s))) := by
  rw [agrees law p _ (Select.slot_lt x)]
  simp only [Fors.roots,elt_table,bytes_buffer]; rfl
end Source.Quad
#print axioms Source.rechunk
#print axioms Source.Quad.fold
#print axioms Source.Quad.agrees
#print axioms Source.Quad.aggregate
