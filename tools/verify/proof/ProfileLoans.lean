import ProfileTrees
import ProfileForest
import Returns

/-! Release instrumentation at the three scoped workspace loans. Each
    runs the real closure. Erasing just the returned scratch recovers the
    release worker, including on absence of a normal return. -/
open Aeneas Aeneas.Std Result rust_farms
namespace Source.Profile.Work
open Optimized
open Optimized.Loans (Thread pool retain erase before)

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Use only the six external methods. In particular, no signing or
    verification code is available through the lower WOTS slot. -/
@[instance_reducible] def tiles (e : Services) := Lanes.install (Fast.raw e.base) e.vec

theorem lanes (e : Services) : Lanes.Sim (Loans.tilesFor e) (tiles e) := by
  have same : Loans.tilesFor e = Desktop.Farm.tiled (Fast.raw e.base) e.vec := by rfl'
  rw [same]
  exact Lanes.link (Fast.raw e.base) e.vec

def make (e : Services) (q : Thread) (sk : params.SecretKey) (p : Key) : Result (one_time.TopCache × Tile) := do
  let pub_bulk ← release.engine.HashEngine.new p engine.Dispatch.Bulk
  let pub_oc ← release.engine.HashEngine.new p engine.Dispatch.OnCore
  let i ← release.params.HOST_TOP_SLOTS
  let nodes ← alloc.vec.from_elem_global (core.clone.CloneArray 16#usize core.clone.CloneU8)
    (Std.Array.repeat 16#usize 0#u8) i
  let leaves ← alloc.vec.from_elem_global (core.clone.CloneArray 16#usize core.clone.CloneU8)
    (Std.Array.repeat 16#usize 0#u8) release.one_time.HOST_WOTS_TILE
  let i1 ← release.one_time.HOST_WOTS_TILE / 2#usize
  let parents ← alloc.vec.from_elem_global (core.clone.CloneArray 16#usize core.clone.CloneU8)
    (Std.Array.repeat 16#usize 0#u8) i1
  let r ← @Top.fill e.vec (tiles e) (sk,pub_bulk,pub_oc,leaves,nodes,parents) q.tile
  retain r.2.2.2 do
    let nodes1 := r.2.1.2.2.2.2.1
    let i2 ← release.params.L2_LEAVES
    let i3 ← i2 / 4#usize
    let next ← alloc.vec.from_elem_global (core.clone.CloneArray 16#usize core.clone.CloneU8)
      (Std.Array.repeat 16#usize 0#u8) i3
    let iter ← core.ops.range.RangeInclusive.new 2#usize release.params.H_L2
    let out ← @release.one_time.build_top_cache_loop e.vec iter pub_bulk pub_oc nodes1 next
    ok { nodes := out }

theorem project_make (e : Services) (q : Thread) (sk p) :
    erase (make e q sk p) = @release.one_time.build_top_cache e.vec (tiles e) (pool q) sk p := by
  simp only [make,before,Loans.release,release.one_time.build_top_cache,one_time.WotsTileScratch.with,
    Std.bind_assoc,bind_ok]
  rfl

theorem make_step (e : Services) (q : Thread) (sk p) :
    Keeps (@Loans.fill e.vec (Loans.tilesFor e) q sk p) (make e q sk p) := by
  simp only [Loans.fill,make,retain,global_simps]
  follow_profile
  · exact Keeps.same _
  · exact Keeps.same _
  · exact Top.capture (v := e.vec) (lanes e) ..
  · exact Top.upper (v := e.vec) ..

def forest (e : Services) (q : Thread) (sk : params.SecretKey) (pk : params.PublicKey) (j : U32)
    (ds : Std.Array U16 16#usize) (z : Signature) : Result ((Leaf × Signature) × few_time.ForsTreeScratch) := do
  let bulk ← release.params.PublicKey.engine pk engine.Dispatch.Bulk
  let oc ← release.params.PublicKey.engine pk engine.Dispatch.OnCore
  let roots := Std.Array.repeat 16#usize (Std.Array.repeat 16#usize 0#u8)
  let r ← @Forest.fill (Fast.raw e.base) e.vec (sk,j,bulk,ds,z,oc,roots) q.wood
  retain r.2.2 do
    let y := r.1.2.2.2.2.1
    let roots1 := r.2.1.2.2.2.2.2.2
    let a ← @release.few_time.fold_fors_quad (Fast.raw e.base) oc j roots1
    ok (a,y)

theorem project_forest (e : Services) (q : Thread) (sk pk j ds z) :
    erase (forest e q sk pk j ds z) =
      @release.few_time.fors_sign_host (Fast.raw e.base) e.vec (pool q) sk pk j ds z := by
  simp only [forest,before,Loans.release,release.few_time.fors_sign_host,few_time.ForsTreeScratch.with,
    Std.bind_assoc,bind_ok]
  rfl

theorem forest_step (e : Services) (q : Thread) (sk pk j ds z) :
    Keeps (@Loans.forest e.vec (host e.base) q sk pk j ds z) (forest e q sk pk j ds z) := by
  have eraseUnused : @Loans.forest e.vec (host e.base) = @Loans.forest e.vec (Fast.raw e.base) := by rfl'
  rw [eraseUnused]
  simp only [Loans.forest,forest,retain]
  follow_profile
  · exact Keeps.same _
  · exact Keeps.same _
  · exact @Forest.capture (Fast.raw e.base) e.vec ..
  · exact @Forest.fold (Fast.raw e.base) ..

def trees (e : Services) (q : Thread) (sk : params.SecretKey) (pk : params.PublicKey)
    (top : one_time.TopCache) (coords : params.HtCoords) (val0 : Leaf) (out : Signature) :
    Result (Signature × Tile) := do
  let bulk ← release.params.PublicKey.engine pk engine.Dispatch.Bulk
  let oc ← release.params.PublicKey.engine pk engine.Dispatch.OnCore
  let r ← @Trees.fill e.vec (tiles e) (out,sk,bulk,oc,coords.tree,coords.leaf,val0) q.tile
  retain r.2.2 do
    let val2 := r.1.2
    let i ← Std.Array.index_usize coords.leaf 2#usize
    let out1 := r.2.1.1
    let i1 ← release.params.WIRE_L2_WOTS_OFF
    let i2 ← release.params.WOTS_LAYER_LEN
    let i3 ← lift (Usize.wrapping_add i1 i2)
    let (s,back) ← core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeUsizeSlice U8)) out1 { start := i1, «end» := i3 }
    let s1 ← @release.one_time.wots_sign_host_layer e.vec (tiles e) sk oc 2#u8 0#u32 i val2 s
    let i4 ← lift (core.convert.num.FromUsizeU16.from i)
    let a ← release.params.PublicKey.impl.root pk
    let auth ← @release.one_time.TopCache.auth_verified (Fast.raw e.base) top oc i4 a
    let out2 := back s1
    let i5 ← lift (Usize.wrapping_mul release.params.H_L2 release.params.N)
    let i6 ← release.params.WIRE_L2_AUTH_OFF
    let i7 ← lift (Usize.wrapping_add i6 i5)
    let (s2,back1) ← core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeUsizeSlice U8)) out2 { start := i6, «end» := i7 }
    let s3 ← lift (Std.Array.to_slice auth)
    let s4 ← core.slice.SliceArray.as_flattened s3
    let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s2 s4
    ok (back1 s5)

theorem project_trees (e : Services) (q : Thread) (sk pk c x r z) :
    erase (trees e q sk pk c x r z) =
      @release.one_time.sign_hypertree_host (Fast.raw e.base) e.vec (tiles e) (pool q) sk pk c x r z := by
  simp only [trees,before,Loans.release,release.one_time.sign_hypertree_host,one_time.WotsTileScratch.with,
    Std.bind_assoc,bind_ok]
  rfl

theorem trees_step (e : Services) (q : Thread) (sk pk c x r z) :
    Keeps (@Loans.trees (host e.base) e.vec (Loans.tilesFor e) q sk pk c x r z) (trees e q sk pk c x r z) := by
  have eraseUnused : @Loans.trees (host e.base) e.vec = @Loans.trees (Fast.raw e.base) e.vec := by rfl'
  rw [eraseUnused]
  simp only [Loans.trees,trees,retain,global_simps]
  follow_profile
  · exact Keeps.same _
  · exact Keeps.same _
  · exact Trees.capture (v := e.vec) (lanes e) ..
  · exact Trees.last (v := e.vec) (lanes e) ..
  · exact Keeps.same _
  · exact @Cache.path (Fast.raw e.base) ..

end Source.Profile.Work
#print axioms Source.Profile.Work.project_make
#print axioms Source.Profile.Work.project_forest
#print axioms Source.Profile.Work.project_trees
#print axioms Source.Profile.Work.make_step
#print axioms Source.Profile.Work.forest_step
#print axioms Source.Profile.Work.trees_step
