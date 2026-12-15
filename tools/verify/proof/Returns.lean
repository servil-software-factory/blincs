import Loans
open Aeneas Aeneas.Std Result
open SlincsV2EndToEnd SlincsV2Prob Sample Capped
namespace Source.Optimized.Loans
open Desktop Desktop.Farm rust_farms
section
variable [B : blincs_verify.Engine] [v : VectorOps] [t : TileOps]

def trees (q : Thread) (sk : params.SecretKey) (pk : params.PublicKey) (top_cache : one_time.TopCache)
    (coords : params.HtCoords) (val0 : Leaf) (out : Signature) : Result (Signature × Tile) := do
  let pub_bulk ← params.PublicKey.engine pk engine.Dispatch.Bulk
  let pub_oc ← params.PublicKey.engine pk engine.Dispatch.OnCore
  let r ← dynamic (out,sk,pub_bulk,pub_oc,coords.tree,coords.leaf,val0) q.tile
  retain r.2.2 do
    let val2 := r.1.2
    let i ← Std.Array.index_usize coords.leaf 2#usize
    let out1 := r.2.1.1
    let i1 ← params.WIRE_L2_WOTS_OFF
    let i2 ← params.WOTS_LAYER_LEN
    let i3 ← i1 + i2
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice U8)) out1
        { start := i1, «end» := i3 }
    let s1 ← one_time.wots_sign_host_layer sk pub_oc 2#u8 0#u32 i val2 s
    let i4 ← Std.lift (core.convert.num.FromUsizeU16.from i)
    let a ← params.PublicKey.impl.root pk
    let auth_l2 ← one_time.TopCache.auth_verified top_cache pub_oc i4 a
    let out2 := index_mut_back s1
    let i5 ← params.H_L2 * params.N
    let i6 ← params.WIRE_L2_AUTH_OFF
    let i7 ← i6 + i5
    let (s2, index_mut_back1) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice U8)) out2
        { start := i6, «end» := i7 }
    let s3 ← Std.lift (Std.Array.to_slice auth_l2)
    let s4 ← core.slice.SliceArray.as_flattened s3
    let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s2 s4
    ok (index_mut_back1 s5)

theorem project_trees (q : Thread) (sk : params.SecretKey) (pk : params.PublicKey)
    (c : one_time.TopCache) (x : params.HtCoords) (r : Leaf) (z : Signature) :
    erase (trees (v := v) (t := t) (B := B) q sk pk c x r z) =
      @one_time.sign_hypertree_host B v t (pool q) sk pk c x r z := by
  simp only [trees,before,release,one_time.sign_hypertree_host,one_time.WotsTileScratch.with,
    Std.bind_assoc,bind_ok]
  rfl
end

abbrev tilesFor (e : Services) := tiled (host e.base) e.vec

variable {e : Services}

theorem built (h : Matches e) (q : Thread) (hq : Live q) (sk : params.SecretKey) (p : Key) :
    ∃ c w, @fill e.vec (tilesFor e) q sk p = ok (c,w) ∧ Space w ∧
      @one_time.build_top_cache e.vec (tilesFor e) (pool q) sk p = ok c := by
  obtain ⟨x,hx,_⟩ := Top.build (v := e.vec) (t := tilesFor e) (q := pool q) (D := Blincs.Spec.hash)
    h.bulk.seq (Farm.tiles (B := host e.base) (v := e.vec) h.bulk h.large) ⟨hq,hq⟩ sk p
  obtain ⟨w,hw⟩ := restore ((project_fill (v := e.vec) (t := tilesFor e) q sk p).trans hx)
  refine ⟨_,w,hw,?_,hx⟩
  obtain ⟨n,e0,l0⟩ := allocate 32768#usize
  obtain ⟨a,e1,l1⟩ := allocate one_time.HOST_WOTS_TILE
  obtain ⟨b,e2,l2⟩ := allocate 128#usize
  rw [one_time.HOST_WOTS_TILE] at l1
  obtain ⟨_,_,_,w',ec,hr⟩ := upper_preserves h sk p a n b q.tile l1 l0 l2 hq
  dsimp only [Top.pack] at ec
  simp only [fill,new,bind_ok,Top.slots,e0,e1,Top.half,e2,upper,ec] at hw
  rw [← stored hw];exact hr

/-- The shape of every forest workspace is fixed by its Rust type, so there
    is no length precondition on either the input or output `wood`. -/
theorem planted (h : Matches e) (q : Thread) (sk : params.SecretKey) (pk : params.PublicKey)
    (j : Nat) (ds : Indices) (z : Signature) (hj : j < 2^30) (hd : ∀ i : Fin 16, (elt ds i).val < 2048) :
    ∃ a w, @forest e.vec (host e.base) q sk pk (word j) ds z = ok (a,w) ∧
      @few_time.fors_sign_host (host e.base) e.vec (pool q) sk pk (word j) ds z = ok a := by
  let g : Plot := ⟨Blincs.Spec.xof,Blincs.Spec.hash,sk,pk.p,j,ds,hj,hd⟩
  obtain ⟨y,hy,_⟩ := g.issue (B := host e.base) (v := e.vec) (q := pool q) h.lib.toHashLaw h.bulk h.large pk.root z
  obtain ⟨w,hw⟩ := restore ((project_forest (v := e.vec) (B := host e.base) q sk pk (word j) ds z).trans hy)
  exact ⟨_,w,hw,hy⟩

theorem climbed (h : Matches e) (q : Thread) (hq : Live q) (s : rust_host.Signet) (hs : Bound Blincs.Spec.P s)
    (j : Nat) (hj : j < 2^30) (r : Leaf) (z : Signature) :
    ∃ a w, @trees (host e.base) e.vec (tilesFor e) q (lowerKey s.sk) (publicKey s.pk) (fromHeap s.top_cache)
      (fields (coords j)) r z = ok (a,w) ∧ Space w ∧
      (signer e (memory q hq)).trees s.sk s.pk s.top_cache (coords j) r z = ok a := by
  obtain ⟨a,ha,_⟩ := (h.work (memory q hq)).trees s.sk s.pk s.top_cache j r z hj hs.cache hs.root_eq
  obtain ⟨w,hw⟩ := restore ((project_trees (B := host e.base) (v := e.vec) (t := tilesFor e) q
    (lowerKey s.sk) (publicKey s.pk) (fromHeap s.top_cache) (fields (coords j)) r z).trans ha)
  refine ⟨_,w,hw,?_,ha⟩
  obtain ⟨u,c,w',ec,hr⟩ := lower_preserves h q.tile hq z (lowerKey s.sk) s.pk.p j hj r
  dsimp only [packet] at ec
  simp only [trees,params.PublicKey.engine,publicKey,new,fields,coords,bind_ok,ec] at hw
  rw [← stored hw];exact hr
end Source.Optimized.Loans
#print axioms Source.Optimized.Loans.project_trees
#print axioms Source.Optimized.Loans.built
#print axioms Source.Optimized.Loans.planted
#print axioms Source.Optimized.Loans.climbed
