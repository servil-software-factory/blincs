import SecondPhase
import Handoff
open Aeneas Aeneas.Std Result rust_farms
open SlincsV2EndToEnd SlincsV2Prob Sample Capped
namespace Source.Desktop.Farm
namespace Plot
open rust_farms.few_time.fors_sign_host.closure.Insts.CoreOpsFunctionFnOnceTupleMut11ForsTreeScratchTuple
variable (g : Plot)

def roots : Roots := table fun i => cells (g.tree i.val 11) 0

theorem lastRow (x : Large) (r : g.Rows 11 1 x.val) :
    core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice Leaf))
      x ⟨params.FORS_K⟩ = ok g.roots.to_slice := by
  have e := prefixA x 16 (by simp)
  rw [sz (i := 16) (by decide)] at e
  unfold params.FORS_K;rw [e]
  apply congrArg ok;apply Slice.ext
  rw [part_val,Std.Array.val_to_slice,Std.Array.val_to_slice,List.drop_zero]
  have live : Run x.val 0 16 (fun i => cells (g.tree i 11) 0) := by
    intro i hi
    simpa only [Nat.mul_one,Nat.add_zero,Nat.zero_add] using r i hi 0 (by decide)
  rw [live.first,roots,table_val];rfl

def captured (z : Signature) (r : Roots) : Wood := (g.sk,word g.j,⟨g.p⟩,g.ds,z,⟨g.p⟩,r)

variable [B : blincs_verify.Engine] [v : VectorOps]

/-- The underlying closure is proved for *every* scratch value, including
    all stale secrets and computed nodes in unused buffer cells. -/
theorem callback (bulk : Bulk v g.H) (batch : Zipped B g.H) (z : Signature) (r : Roots) (sc : Scratch) :
    ∃ y d, call_once (g.captured z r) sc = ok (g.captured y r,g.captured z g.roots,d) ∧
      g.Marks z y (high 11 0) := by
  obtain ⟨a,c,first,m0,h0⟩ := g.phase1 bulk z sc
  obtain ⟨y,d,second,m1,h1⟩ := g.phase2 batch z a c m0 h0
  have count : params.FORS_K / few_time.FORS_CHUNK_TREES = ok 4#usize := by
    unfold params.FORS_K few_time.FORS_CHUNK_TREES;exact size_div _ _ _ (by simp) rfl
  refine ⟨y,d,?_,m1⟩
  simp only [call_once,captured,count,first,second,bind_ok,uncurry_apply_pair,Bool.false_eq_true,
    not_false_eq_true,yes,Std.lift,Std.Array.to_slice_mut,g.lastRow d.top_b h1,
    copyCells r.to_slice g.roots.to_slice (by simp),from_self]

omit v in
theorem finalFold (lib : HashLaw B g.H g.D) :
    few_time.fold_fors_quad ⟨g.p⟩ (word g.j) g.roots =
      ok (buffer (n := 16#usize) (forestPk g.P g.k (bytes g.p) g.j)) := by
  have e : few_time.fold_fors_quad ⟨g.p⟩ = rust_host.few_time.fold_fors_quad ⟨g.p⟩ := by rfl'
  rw [e,Desktop.fold lib _ _ g.hj,Quad.agrees lib _ _ g.hj]
  simp only [roots,elt_table,cells,bytes_buffer];rfl

variable [q : Pool]

theorem releaseForest (bulk : Bulk v g.H) (batch : Zipped B g.H) (z : Signature) (r : Roots) :
    ∃ y, few_time.ForsTreeScratch.with
      few_time.fors_sign_host.closure.Insts.CoreOpsFunctionFnOnceTupleMut11ForsTreeScratchTuple
      (g.captured z r) = ok ((),g.captured y r,g.captured z g.roots) ∧ g.Marks z y (high 11 0) := by
  obtain ⟨y,d,eq,oky⟩ := g.callback bulk batch z r q.forest
  refine ⟨y,?_,oky⟩
  change (do
    let x ← call_once (g.captured z r) q.forest
    ok ((),x.1,x.2.1)) = _
  rw [eq,bind_tc_ok]

/-- The public-key root is not an input to the FORS values. -/
theorem issue (lib : HashLaw B g.H g.D) (bulk : Bulk v g.H) (batch : Zipped B g.H) (r : Leaf) (z : Signature) :
    ∃ y, few_time.fors_sign_host g.sk ⟨g.p,r⟩ (word g.j) g.ds z =
      ok (buffer (n := 16#usize) (forestPk g.P g.k (bytes g.p) g.j),y) ∧
      (bytes y).val = (bytes z).val.take 32 ++ records g.P g.k (bytes g.p) g.j (fun i => (elt g.ds i).val) ++
        (bytes z).val.drop 3104 := by
  obtain ⟨y,e,m⟩ := g.releaseForest bulk batch z (Std.Array.repeat 16#usize (Std.Array.repeat 16#usize 0#u8))
  refine ⟨y,?_,m.all⟩
  unfold captured at e
  simp only [few_time.fors_sign_host,params.PublicKey.engine,new,e,bind_ok]
  change (do
    let a ← few_time.fold_fors_quad ⟨g.p⟩ (word g.j) g.roots
    ok (a,y)) = _
  rw [g.finalFold lib,bind_tc_ok]
end Plot

variable {H : Short} {D : Long} [B : blincs_verify.Engine] [v : VectorOps] [t : TileOps] [q : Pool]

/-- FORS has no remaining *internal* assumption, and requires no predicate on
    incoming TLS buffer contents. The allocation/borrow model is explicit. -/
theorem forest (lib : HashLaw B H D) (bulk : Bulk v H) (batch : Zipped B H) :
    EmitsForest (wire B v t q) (packed H D) := by
  intro sk pk j ds z hj hd
  let g : Plot := ⟨H,D,lowerKey sk,pk.p,j,ds,hj,hd⟩
  exact g.issue lib bulk batch pk.root z

theorem stages (lib : HashLaw B H D) (bulk : Bulk v H) (batch : Zipped B H)
    (tiles : Tiles t (packed H D)) (bucket : Bucket v t (packed H D)) (ready : Ready q) :
    Steps (wire B v t q) (packed H D) :=
  ⟨Top.builds B bulk.seq tiles ready,forest lib bulk batch,treesLaw lib (layers bulk.seq tiles) bucket ready⟩
end Source.Desktop.Farm
#print axioms Source.Desktop.Farm.Plot.callback
#print axioms Source.Desktop.Farm.forest
#print axioms Source.Desktop.Farm.stages
