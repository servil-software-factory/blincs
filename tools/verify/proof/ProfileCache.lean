import ProfileHost
import Rel.Cache
import Cache.Funs

open Aeneas Aeneas.Std rust_cache
namespace Source.Profile.Cache

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

theorem slot (h u) : Keeps (params.top_heap_slot h u) (release.params.top_heap_slot h u) := by
  simp only [params.top_heap_slot,release.params.top_heap_slot,global_simps]
  follow_profile

private theorem node (c h u) : Keeps (one_time.TopCache.node c h u) (release.one_time.TopCache.node c h u) := by
  unfold one_time.TopCache.node release.one_time.TopCache.node
  follow_profile
  exact slot ..

/-- Preserve all sibling reads and the two checks against the root on
    any successful cache authentication, including iterator writeback. -/
theorem path [lib : blincs_verify.Engine] (c k i r) :
    Keeps (one_time.TopCache.auth_verified c k i r) (release.one_time.TopCache.auth_verified c k i r) := by
  unfold one_time.TopCache.auth_verified release.one_time.TopCache.auth_verified
  follow_profile
  all_goals first
    | with_reducible apply node
    | with_reducible apply Host.node
    | (walk_profile one_time.TopCache.auth_verified_loop / release.one_time.TopCache.auth_verified_loop
       exact node ..)
    | with_unfolding_all exact Keeps.same _

end Source.Profile.Cache
#print axioms Source.Profile.Cache.path
