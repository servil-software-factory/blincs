import Seedling
open Aeneas Aeneas.Std Result ControlFlow rust_farms
open SlincsV2EndToEnd SlincsV2Prob Sample Capped
namespace Source.Desktop.Farm.Plot
open rust_farms.few_time.fors_sign_host.closure.Insts.CoreOpsFunctionFnOnceTupleMut11ForsTreeScratchTuple

variable (g : Plot) [v : VectorOps]

theorem quartet (seq : Sequential v g.H) (raw cur : Giant) (start n r : Nat) (hr : r+n = 4) (h : start+4 ≤ 16)
    (hc : g.Four start raw cur) (base z : Signature) (a : Large) (b : Small) (x : RootRow)
    (hz : g.Marks base z (low (start+r) 0)) (hx : g.Started x (start+r)) :
    ∃ z' a' b' x', call_once_loop0_loop0 (Fast.spanR r 4) (word g.j) ⟨g.p⟩ g.ds z raw cur a b x (word start) =
      ok (z',a',b',x') ∧ g.Marks base z' (low (start+4) 0) ∧ g.Started x' (start+4) := by
  induction n generalizing r z a b x with
  | zero =>
    have : r = 4 := by omega
    subst r
    refine ⟨z,a,b,x,?_,hz,hx⟩
    unfold call_once_loop0_loop0;rw [loop.eq_1]
    simp only [call_once_loop0_loop0.body,Fast.stop,bind_ok,uncurry_apply_pair]
  | succ n ih =>
    obtain ⟨w,c,d,y,s,l,t⟩ := g.plant seq raw cur start r (by omega) h hc base z a b x hz hx
    obtain ⟨w',c',d',y',e,l',t'⟩ := ih (r+1) (by omega) w c d y l t
    refine ⟨w',c',d',y',?_,l',t'⟩
    unfold call_once_loop0_loop0;rw [loop.eq_1];simp only [s,bind_ok];exact e

/-- A single fused PRF + LEAF batch, including all four independent reductions
    to height 4 and their writes to the shared cross-tree workspace. -/
theorem chunk (bulk : Bulk v g.H) (i : Nat) (hi : i < 4) (base z : Signature) (sc : Scratch)
    (hz : g.Marks base z (low (i*4) 0)) (hx : g.Started sc.top_a (i*4)) :
    ∃ z' sc', call_once_loop0.body g.sk (word g.j) ⟨g.p⟩ g.ds (Fast.spanR i 4) z sc =
      ok (cont (Fast.spanR (i+1) 4,z',sc')) ∧
      g.Marks base z' (low ((i+1)*4) 0) ∧ g.Started sc'.top_a ((i+1)*4) := by
  obtain ⟨raw,cur,e1,e2,spec⟩ := g.sprout bulk (i*4) (by omega) sc.raw sc.cur
  obtain ⟨w,c,d,y,done,l,t⟩ := g.quartet bulk.seq _ _ (i*4) 4 0 rfl (by omega) spec base z
    sc.next sc.tree_cur sc.top_a hz hx
  have mul : (word i : Usize) * few_time.FORS_CHUNK_TREES = ok (word (i*4) : Usize) := by
    unfold few_time.FORS_CHUNK_TREES;rw [times _ _ (by omega) (by rw [valLit];omega),valLit]
  have start : (⟨0#usize,few_time.FORS_CHUNK_TREES⟩ : Fast.Rng) = Fast.spanR 0 4 := by
    unfold Fast.spanR few_time.FORS_CHUNK_TREES;rw [sz (i := 0) (by decide),sz (i := 4) (by decide)]
  let out : Scratch := { sc with
    raw := sc.raw.from_slice raw, cur := sc.cur.from_slice cur, next := c, tree_cur := d, top_a := y }
  refine ⟨w,out,?_,by rw [Nat.succ_mul];exact l,by rw [Nat.succ_mul];exact t⟩
  unfold out
  simp only [call_once_loop0.body,Fast.next _ _ hi (by decide),mul,try8 (i*4) (by omega),
    core.result.Result.expect,Std.lift,Std.Array.to_slice_mut,e1,g.lf_ctr (i*4) (by omega),e2,
    start,done,bind_ok,uncurry_apply_pair]

theorem runChunks (bulk : Bulk v g.H) (n i : Nat) (hi : i+n = 4) (base z : Signature) (sc : Scratch)
    (hz : g.Marks base z (low (i*4) 0)) (hx : g.Started sc.top_a (i*4)) :
    ∃ z' sc', call_once_loop0 (Fast.spanR i 4) g.sk (word g.j) ⟨g.p⟩ g.ds z sc = ok (z',sc') ∧
      g.Marks base z' (high 4 0) ∧ g.Started sc'.top_a 16 := by
  induction n generalizing i z sc with
  | zero =>
    have : i = 4 := by omega
    subst i
    refine ⟨z,sc,?_,hz.more ?_,hx⟩
    · unfold call_once_loop0;rw [loop.eq_1];simp only [call_once_loop0.body,Fast.stop,bind_ok,uncurry_apply_pair]
    · intro a b _ _ h;unfold high at h;unfold low;omega
  | succ n ih =>
    obtain ⟨w,c,s,l,t⟩ := g.chunk bulk i (by omega) base z sc hz hx
    obtain ⟨w',c',e,l',t'⟩ := ih (i+1) (by omega) w c l t
    refine ⟨w',c',?_,l',t'⟩
    unfold call_once_loop0;rw [loop.eq_1];simp only [s,bind_ok];exact e

/-- Phase 1 of the real FORS signing closure. The upper levels must still
    produce the remaining seven authentication nodes of every record. -/
theorem phase1 (bulk : Bulk v g.H) (base : Signature) (sc : Scratch) :
    ∃ z sc', call_once_loop0 ⟨0#usize,4#usize⟩ g.sk (word g.j) ⟨g.p⟩ g.ds base sc = ok (z,sc') ∧
      g.Marks base z (high 4 0) ∧ g.Started sc'.top_a 16 := by
  have hz : g.Marks base base (low (0*4) 0) := ⟨rfl,rfl,by intro i r _ _ h;unfold low at h;omega⟩
  have e := g.runChunks bulk 4 0 rfl base base sc hz (by intro i hi;omega)
  simpa only [Fast.spanR,sz (i := 0) (by decide),sz (i := 4) (by decide)] using e
end Source.Desktop.Farm.Plot
#print axioms Source.Desktop.Farm.Plot.phase1
