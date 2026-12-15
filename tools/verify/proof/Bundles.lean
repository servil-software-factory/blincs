import Settled
open Aeneas Aeneas.Std Result blincs_verify
open SlincsV2Prob.Sample SlincsV2Prob.Capped BlincsVerifyImpl
namespace Source.Fast

/-- Convert exactly 1024 Rust bytes into 64 wire leaves. No canonical-input
    hypothesis on the signature data. -/
def wire (v : S U8) (hv : v.val.length = 1024) : EP :=
  .from (Views.chunks 16#usize v).val (by simp [Views.chunks,hv])

theorem readWire (v : S U8) (hv : v.val.length = 1024) :
    core.slice.Slice.as_chunks 16#usize v = ok ((wire v hv).to_slice,Slice.new U8) := by
  have h : Views.tail 16#usize v = Slice.new U8 := by
    apply Slice.ext
    simp only [Views.tail,Slice.from_val,hv,valLit,Slice.new_val]
    exact List.drop_eq_nil_of_le (by omega)
  have g : (wire v hv).to_slice = Views.chunks 16#usize v := by
    apply Slice.ext;simp [wire]
  simp [core.slice.Slice.as_chunks,h,g]

theorem wireEq (v : S U8) (hv : v.val.length = 1024) :
    (fun i : Fin 64 => bytes (elt (wire v hv) i)) = Layout.row v hv := by
  funext i; apply Subtype.ext
  simp only [Layout.row,SlincsV2EndToEnd.sliceBytes,bytes_val,wire,elt,Std.Array.from_val,
    Views.chunks,Slice.from_val,List.getElem_ofFn,Views.block,List.map_take,List.map_drop,valLit]
  rfl

theorem copyWire (d a : EP) :
    core.slice.Slice.copy_from_slice (Std.Array.Insts.CoreMarkerCopy 16#usize core.marker.CopyU8)
      d.to_slice a.to_slice = ok a.to_slice := by
  have e : d.to_slice.len = a.to_slice.len := UScalar.eq_of_val_eq (by simp)
  simp only [core.slice.Slice.copy_from_slice,e,↓reduceIte]

abbrev Blocks := A Block64 16#usize
abbrev Q16 := A U64 16#usize

def blocks (ep : EP) : Blocks :=
  table fun (i : Fin 16) => Quad.combine (elt ep ⟨4*i.val,by simp;omega⟩)
    (elt ep ⟨4*i.val+1,by simp;omega⟩) (elt ep ⟨4*i.val+2,by simp;omega⟩)
    (elt ep ⟨4*i.val+3,by simp;omega⟩)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem rearrange (a : EP) : (a.val.map Std.Array.val).flatten =
    ((blocks a).val.map Std.Array.val).flatten := by
  have ea : a.val = [elt a 0,elt a 1,elt a 2,elt a 3,elt a 4,elt a 5,elt a 6,elt a 7,
    elt a 8,elt a 9,elt a 10,elt a 11,elt a 12,elt a 13,elt a 14,elt a 15,
    elt a 16,elt a 17,elt a 18,elt a 19,elt a 20,elt a 21,elt a 22,elt a 23,
    elt a 24,elt a 25,elt a 26,elt a 27,elt a 28,elt a 29,elt a 30,elt a 31,
    elt a 32,elt a 33,elt a 34,elt a 35,elt a 36,elt a 37,elt a 38,elt a 39,
    elt a 40,elt a 41,elt a 42,elt a 43,elt a 44,elt a 45,elt a 46,elt a 47,
    elt a 48,elt a 49,elt a 50,elt a 51,elt a 52,elt a 53,elt a 54,elt a 55,
    elt a 56,elt a 57,elt a 58,elt a 59,elt a 60,elt a 61,elt a 62,elt a 63] := (tab a).symm
  have eb (x : Blocks) : x.val = [elt x 0,elt x 1,elt x 2,elt x 3,elt x 4,elt x 5,elt x 6,elt x 7,
      elt x 8,elt x 9,elt x 10,elt x 11,elt x 12,elt x 13,elt x 14,elt x 15] := (tab x).symm
  rw [ea,eb]
  simp only [blocks,elt_table,Quad.combine,Std.Array.from_val,List.map_cons,List.map_nil,
    List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc]
  rfl

theorem flat64 (ep : EP) : ∃ s : S U8, core.slice.SliceArray.as_flattened ep.to_slice = ok s ∧
    core.slice.Slice.as_chunks 64#usize s = ok ((blocks ep).to_slice,Slice.new U8) := by
  have bound : (ep.to_slice.val.map Std.Array.val).flatten.length ≤ Usize.max := by
    rw [flat_len,← UScalar.max_USize_eq,UScalar.max]; have := size32
    simp only [Std.Array.val_to_slice,ep.property,valLit];omega
  refine ⟨.from _ bound,?_,?_⟩
  · simp only [core.slice.SliceArray.as_flattened,bound,↓reduceDIte]
  apply rechunk _ _ (by simp)
  rw [Slice.from_val,Std.Array.val_to_slice,rearrange]

namespace Job
variable (j : Job)

def qs16 : Q16 := table fun i => word (j.quad 0 i.val)
def qs4 : Batch U64 := table fun i => word (j.quad 1 i.val)

theorem qs16_at (i : Fin 16) : (elt j.qs16 i).val = j.quad 0 i.val := by
  rw [qs16,elt_table]
  exact wval (by have := j.quadSmall 0 i.val (by decide) i.isLt;change _ < 2^64;omega)

theorem qs4_at (i : Fin 4) : (elt j.qs4 i).val = j.quad 1 i.val := by
  rw [qs4,elt_table]
  exact wval (by have := j.quadSmall 1 i.val (by decide) (by omega);change _ < 2^64;omega)

theorem q16_slice (c : Ctrs) :
    part (j.setQ c 16).to_slice 0 16 = j.qs16.to_slice := by
  apply Slice.ext
  apply List.ext_getElem (by rw [cut_len _ _ (by simp)];simp)
  intro i hi hh
  have he : i < 16 := by simpa using hh
  rw [cut_at,setQ,patch_get _ _ _ _ _ (by simp;omega),ite_eq_left (by omega)]
  simp only [qs16,Std.Array.val_to_slice,table_val,List.getElem_ofFn,Nat.sub_zero]

theorem q4_mk : Std.Array.make 4#usize
    [word (j.quad 1 0),word (j.quad 1 1),word (j.quad 1 2),word (j.quad 1 3)] = j.qs4 := by
  apply Std.Array.ext;rw [Std.Array.make_val,four_elts];simp only [qs4,elt_table];rfl

def mid (H : Short) (p : Key) (a : EP) := matrix H p (blocks a) j.qs16
def top (H : Short) (p : Key) (a : EP) := matrix H p (Quad.group (j.mid H p a)) j.qs4

theorem top_ok (H : Short) (p : Key) (a : EP) :
    hash H p (Quad.last (j.top H p a)) (j.quad 2 0) =
    specQuadFold64 (four H p) j.l.val j.t j.u (elt a) := by
  simp only [Quad.last,top,mid,matrix,Quad.group,blocks,elt_table,qs4_at,qs16_at]
  rfl
end Job
end Source.Fast
#print axioms Source.Fast.wireEq
#print axioms Source.Fast.Job.top_ok
