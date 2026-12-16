import ProfileLanes
import ProfileCache
import Farms.Funs

/-! Transfer the three captured values and final scratch in the first
    two rows of the top cache, then the entire breadth-first build. -/
open Aeneas Aeneas.Std Result rust_farms
namespace Source.Profile.Top
open one_time.build_top_cache.closure.Insts.CoreOpsFunctionFnOnceTupleMut7WotsTileScratchTuple

set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

private theorem slot (h i) : Keeps (params.top_heap_slot h i) (release.params.top_heap_slot h i) := by
  with_unfolding_all exact Cache.slot h i

theorem node (l t h i) : Keeps (params.t_ht_node l t h i) (release.params.t_ht_node l t h i) := by
  with_unfolding_all exact Host.node l t h i

variable [v : VectorOps]

theorem upper (it p k a b) : Keeps (one_time.build_top_cache_loop it p k a b)
    (release.one_time.build_top_cache_loop it p k a b) := by
  simp only [one_time.build_top_cache_loop,release.one_time.build_top_cache_loop,
    one_time.build_top_cache_loop.body,release.one_time.build_top_cache_loop.body,global_simps]
  follow_profile
  all_goals first
    | with_reducible apply slot
    | with_reducible apply node
    | exact Keeps.same _

variable {d r : TileOps} (tiles : Lanes.Sim d r)
include tiles

private theorem rows (it sk bulk oc a b c sc) :
    Keeps (@call_once_loop v d it sk bulk oc a b c sc)
      (@release.one_time.build_top_cache.closure.Insts.CoreOpsFunctionFnOnceTupleMut7WotsTileScratchTuple.call_once_loop
        v r it sk bulk oc a b c sc) := by
  simp only [call_once_loop,call_once_loop.body,
    release.one_time.build_top_cache.closure.Insts.CoreOpsFunctionFnOnceTupleMut7WotsTileScratchTuple.call_once_loop,
    release.one_time.build_top_cache.closure.Insts.CoreOpsFunctionFnOnceTupleMut7WotsTileScratchTuple.call_once_loop.body,
    global_simps]
  follow_profile
  · exact tiles.tile ..
  · exact slot ..
  · exact node ..
  · exact Keeps.same _
  · exact slot ..

abbrev fill := @release.one_time.build_top_cache.closure.Insts.CoreOpsFunctionFnOnceTupleMut7WotsTileScratchTuple.call_once

theorem capture (c sc) : Keeps (@call_once v d c sc) (@fill v r c sc) := by
  simp only [fill,call_once,
    release.one_time.build_top_cache.closure.Insts.CoreOpsFunctionFnOnceTupleMut7WotsTileScratchTuple.call_once,
    global_simps]
  follow_profile
  exact rows tiles ..

theorem build [q : Pool] (sk p) : Keeps (@one_time.build_top_cache v d q sk p)
    (@release.one_time.build_top_cache v r q sk p) := by
  simp only [one_time.build_top_cache,release.one_time.build_top_cache,one_time.WotsTileScratch.with,global_simps]
  follow_profile
  · exact Keeps.same _
  · exact Keeps.same _
  · exact capture tiles ..
  · exact upper ..

end Source.Profile.Top
#print axioms Source.Profile.Top.capture
#print axioms Source.Profile.Top.build
