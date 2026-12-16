import ProfileTop

/-! The two dynamic subtrees, the top WOTS buckets and the final
    authenticated path in the release-profile hypertree signer. -/
open Aeneas Aeneas.Std Result rust_farms
namespace Source.Profile.Trees
open one_time.sign_hypertree_host.closure.Insts.CoreOpsFunctionFnOnceTupleMut12WotsTileScratchPairArrayU816ArrayU816

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

variable [v : VectorOps]

private theorem lower (it b c l t u out a z stride side) :
    Keeps (one_time.build_dyn_layer_256_loop it b c l t u out a z stride side)
      (release.one_time.build_dyn_layer_256_loop it b c l t u out a z stride side) := by
  simp only [one_time.build_dyn_layer_256_loop,release.one_time.build_dyn_layer_256_loop,
    one_time.build_dyn_layer_256_loop.body,release.one_time.build_dyn_layer_256_loop.body,global_simps]
  follow_profile
  all_goals first | with_reducible apply Top.node | exact Keeps.same _

private theorem buckets (it p buf a ctr pos len out) :
    Keeps (one_time.wots_sign_host_layer_loop1 it p buf a ctr pos len out)
      (release.one_time.wots_sign_host_layer_loop1 it p buf a ctr pos len out) := by
  walk_profile one_time.wots_sign_host_layer_loop1 / release.one_time.wots_sign_host_layer_loop1
  · with_unfolding_all exact Keeps.same _
  · simp only [one_time.wots_sign_host_layer_loop1_loop0,release.one_time.wots_sign_host_layer_loop1_loop0,
      one_time.wots_sign_host_layer_loop1_loop0.body,release.one_time.wots_sign_host_layer_loop1_loop0.body,global_simps]
    follow_profile

variable {d r : TileOps} (tiles : Lanes.Sim d r)
include tiles

theorem layer (sc sk bulk oc l t u m out path) :
    Keeps (@one_time.build_dyn_layer_256 v d sc sk bulk oc l t u m out path)
      (@release.one_time.build_dyn_layer_256 v r sc sk bulk oc l t u m out path) := by
  -- Dev checks `8 * N` before recomputing it for assert_eq!. Release
  -- computes it just once. Discharge the extra overflow check explicitly.
  simp only [one_time.build_dyn_layer_256,release.one_time.build_dyn_layer_256,global_simps,
    size_mul 8#usize 16#usize 128#usize rfl,Std.lift,bind_ok]
  follow_profile
  · exact tiles.tile ..
  · exact lower ..
  · -- The same returned capture cannot be both absent and present.
    exfalso; grind only

abbrev fill := @release.one_time.sign_hypertree_host.closure.Insts.CoreOpsFunctionFnOnceTupleMut12WotsTileScratchPairArrayU816ArrayU816.call_once

theorem capture (c sc) : Keeps (@call_once v d c sc) (@fill v r c sc) := by
  simp only [fill,call_once,
    release.one_time.sign_hypertree_host.closure.Insts.CoreOpsFunctionFnOnceTupleMut12WotsTileScratchPairArrayU816ArrayU816.call_once,
    global_simps]
  follow_profile
  all_goals exact layer tiles ..

theorem last (sk k l t u m buf) :
    Keeps (@one_time.wots_sign_host_layer v d sk k l t u m buf)
      (@release.one_time.wots_sign_host_layer v r sk k l t u m buf) := by
  simp only [one_time.wots_sign_host_layer,release.one_time.wots_sign_host_layer,global_simps]
  follow_profile
  · exact tiles.digits _
  · exact Lanes.range ..
  · simp only [one_time.wots_sign_host_layer_loop0,release.one_time.wots_sign_host_layer_loop0,
      one_time.wots_sign_host_layer_loop0.body,release.one_time.wots_sign_host_layer_loop0.body,global_simps]
    follow_profile
    exact Lanes.chain ..
  · exact buckets ..

theorem sign [b : blincs_verify.Engine] [q : Pool] (sk pk c x m buf) :
    Keeps (@one_time.sign_hypertree_host b v d q sk pk c x m buf)
      (@release.one_time.sign_hypertree_host b v r q sk pk c x m buf) := by
  simp only [one_time.sign_hypertree_host,release.one_time.sign_hypertree_host,one_time.WotsTileScratch.with,
    global_simps]
  follow_profile
  · exact Keeps.same _
  · exact Keeps.same _
  · exact capture tiles ..
  · exact last tiles ..
  · exact Keeps.same _
  · exact Cache.path ..

end Source.Profile.Trees
#print axioms Source.Profile.Trees.layer
#print axioms Source.Profile.Trees.capture
#print axioms Source.Profile.Trees.sign
