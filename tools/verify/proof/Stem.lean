import Sprout
import Grow
open Aeneas Aeneas.Std Result ControlFlow rust_farms
open SlincsV2EndToEnd SlincsV2Prob Sample Capped
namespace Source.Desktop.Farm.Plot
open rust_farms.few_time.fors_sign_host.closure.Insts.CoreOpsFunctionFnOnceTupleMut11ForsTreeScratchTuple

theorem addNode (i r : Nat) (hi : i < 16) (hr : r < 12) :
    (word (ptr i r) : Usize) + params.N = ok (word (ptr i r+16) : Usize) := by
  have := ptr_bnd i r hi hr;unfold params.N
  rw [bump _ _ (by rw [valLit];omega),valLit]

theorem addHeight (h : Nat) (hh : h < 11) : 1#usize + (word h : Usize) = ok (word (h+1) : Usize) := by
  rw [addW _ _ (by rw [valLit,wval (small (by omega))];exact small (by omega)),
    valLit,wval (small (by omega)),Nat.add_comm]

theorem offset (i h : Nat) (hi : i < 16) (hh : h < 11) :
    (word (recBase i) : Usize) + (word ((h+1)*16) : Usize) = ok (word (ptr i (h+1)) : Usize) :=
  Top.sizePlus _ _ (by unfold recBase;omega)

theorem fLen : params.FORS_RECORD_LEN = ok 192#usize := by
  rw [show params.FORS_RECORD_LEN = rust_host.params.FORS_RECORD_LEN by rfl'];exact vc_fors_rec

theorem fOff : params.WIRE_FORS_OFF = ok 32#usize := by
  rw [show params.WIRE_FORS_OFF = rust_host.params.WIRE_FORS_OFF by rfl'];exact vc_wire_fors

theorem fSize : params.FORS_T = ok 2048#usize := by
  unfold params.FORS_T params.FORS_A
  rw [shl _ _ (by rw [valLit,UScalarTy.Usize_numBits_eq];rcases System.Platform.numBits_eq with e|e <;> omega),
    valLit,valLit,show (1 <<< 11 : Nat) = 2048 from rfl,sz (i := 2048) (by decide)]

theorem fBase (i : Nat) (hi : i < 16) :
    32#usize + (word (i*192) : Usize) = ok (word (recBase i) : Usize) := by
  rw [addW _ _ (by rw [valLit,wval (small (by omega))];exact small (by omega)),valLit,wval (small (by omega))];rfl

theorem by192 (i : Nat) (hi : i < 16) : (word i : Usize) * 192#usize = ok (word (i*192) : Usize) := by
  rw [times _ _ (by omega) (by rw [valLit];omega),valLit]

/-- This is the branch shared by the two directions of the ping-pong buffer
    at levels one to three. The connection to both branches is checked by Lean. -/
def branch {n m : Usize} {α : Type} [VectorOps] (j : U32) (eng : engine.HashEngine) (i level : U8)
    (auth sib stride np : Usize) (z : Signature) (a : A Leaf n) (b : A Leaf m)
    (ret : Signature → A Leaf m → α) : Result α := do
  let last ← auth + params.N
  let (s,back) ← core.array.Array.index_mut (core.ops.index.IndexMutSlice
    (core.slice.index.SliceIndexRangeUsizeSlice U8)) z ⟨auth,last⟩
  let x ← Std.Array.index_usize a sib
  let v ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s x.to_slice
  let src ← core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice Leaf)) a ⟨stride⟩
  let flat ← core.slice.SliceArray.as_flattened src
  let (pairs,rem) ← core.slice.Slice.as_chunks 32#usize flat
  let emp ← core.slice.Slice.is_empty rem
  massert emp
  let ctr ← params.t_fors_node j i level 0#u16
  let (dst,put) ← core.array.Array.index_mut (core.ops.index.IndexMutSlice
    (core.slice.index.SliceIndexRangeToUsizeSlice Leaf)) b ⟨np⟩
  let parents ← engine.HashEngine.compress_many_32_seq eng pairs ctr dst
  ok (ret (back v) (put parents))

variable (g : Plot) [v : VectorOps]

theorem wind {n m : Usize} (seq : Sequential v g.H) (i h w : Nat) (hi : i < 16) (hh : h < 4)
    (hp : 0 < w) (hn : 2*w ≤ n.val) (hm : w ≤ m.val) (hw : w ≤ 512) (hu : g.d i/2^h < 2*w)
    (base z : Signature) (a : A Leaf n) (b : A Leaf m) (seen : g.Marks base z (low i (h+1)))
    (ha : Run a.val 0 (2*w) (cells (g.tree i h))) :
    ∃ (au : Signature) (dst : A Leaf m), g.Marks base au (low i (h+1+1)) ∧
      Run dst.val 0 w (cells (g.tree i (h+1))) ∧
      ∀ {α : Type} (ret : Signature → A Leaf m → α),
      branch (word g.j) ⟨g.p⟩ (word i) (word (h+1)) (word (ptr i (h+1)))
        (word (Lookup.sib (g.d i/2^h))) (word (2*w)) (word w) z a b ret = ok (ret au dst) := by
  let u := Lookup.sib (g.d i / 2^h)
  have hs : u < 2*w := by unfold u Lookup.sib;split <;> omega
  have get := ha.read u hs (word u) (by rw [Nat.zero_add];exact wval (small (by omega)))
  obtain ⟨s,back,e,cp,writes⟩ := g.stamp z i (h+1) hi (by omega)
  have wo : (word w : Usize).val = w := wval (small (by omega))
  obtain ⟨dst,put,q,ld,write⟩ := front b (word w) (by rwa [wo])
  obtain ⟨flat,pairs,res,hf,hp',hz,ez⟩ := g.combine seq i h w hi (by omega) hp (by omega)
    _ dst (readFront ha) (ld.trans wo)
  let val := cells (g.tree i h) u
  refine ⟨back val.to_slice,put res,seen.add hi (show h+1 < 12 by omega) writes ?_,?_,?_⟩
  · intro a b _ _ hab;unfold low at *;omega
  · rw [write,ez];exact run_set _ _ _ _ (by rw [b.property];omega)
  · intro α ret
    change core.slice.Slice.copy_from_slice core.marker.CopyU8 s val.to_slice = _ at cp
    change Std.Array.index_usize a (word u) = ok val at get
    unfold u at get
    simp only [branch,addNode i (h+1) hi (by omega),e,get,cp,prefixA a _ hn,
      hf,hp',empty,yes,g.ctr i (h+1) hi (by omega),q,hz,bind_ok,uncurry_apply_pair]
    rfl
end Source.Desktop.Farm.Plot
#print axioms Source.Desktop.Farm.Plot.wind
