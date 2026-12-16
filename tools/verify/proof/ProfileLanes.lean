import ProfileDigits
import ProfileRoot
import Rel.Lanes
import Tiling

/-! Release WOTS-MT leaf generation. Neither the old signature buffer
    nor the old scratch contents need any particular value. -/
open Aeneas Aeneas.Std Result rust_lanes
namespace Source.Profile.Lanes
open Desktop.Farm

set_option maxHeartbeats 2800000
set_option maxRecDepth 16000

theorem chain (l t u c s) : Keeps (rust_farms.params.t_wots_chain l t u c s)
    (rust_farms.release.params.t_wots_chain l t u c s) := by
  simp only [rust_farms.params.t_wots_chain,rust_farms.release.params.t_wots_chain,global_simps]
  follow_profile

private theorem prf (l t u c) : Keeps (rust_farms.params.t_wots_prf l t u c)
    (rust_farms.release.params.t_wots_prf l t u c) := by
  simp only [rust_farms.params.t_wots_prf,rust_farms.release.params.t_wots_prf,global_simps]
  follow_profile

theorem range [v : VectorOps] (sk l t u c out) :
    Keeps (rust_farms.params.SecretKey.wots_prf_range sk l t u c out)
      (rust_farms.release.params.SecretKey.wots_prf_range sk l t u c out) := by
  unfold rust_farms.params.SecretKey.wots_prf_range rust_farms.release.params.SecretKey.wots_prf_range
  apply Keeps.step (prf ..)
  intro; with_unfolding_all exact Keeps.same _

private theorem scatter (it buf cut src) :
    Keeps (one_time.active_tile_loop0_loop0 it buf cut src)
      (release.one_time.active_tile_loop0_loop0 it buf cut src) := by
  simp only [one_time.active_tile_loop0_loop0,release.one_time.active_tile_loop0_loop0,
    one_time.active_tile_loop0_loop0.body,release.one_time.active_tile_loop0_loop0.body,global_simps]
  follow_profile

private theorem cut [v : VectorOps] (it p l t buf digits u a b start) :
    Keeps (one_time.active_tile_loop0 it p l t buf digits u a b start)
      (release.one_time.active_tile_loop0 it p l t buf digits u a b start) := by
  simp only [one_time.active_tile_loop0,release.one_time.active_tile_loop0,
    one_time.active_tile_loop0.body,release.one_time.active_tile_loop0.body,global_simps]
  follow_profile
  · exact scatter ..
  · exact chain ..
  all_goals with_unfolding_all exact Keeps.same _

private theorem last (it buf a) : Keeps (one_time.active_tile_loop1 it buf a)
    (release.one_time.active_tile_loop1 it buf a) := by
  simp only [one_time.active_tile_loop1,release.one_time.active_tile_loop1,
    one_time.active_tile_loop1.body,release.one_time.active_tile_loop1.body,global_simps]
  follow_profile

theorem active [v : VectorOps] (sc pub oc l t u n count i m buf) :
    Keeps (one_time.active_tile sc pub oc l t u n count i m buf)
      (release.one_time.active_tile sc pub oc l t u n count i m buf) := by
  simp only [one_time.active_tile,release.one_time.active_tile,global_simps]
  follow_profile
  all_goals first
    | with_reducible apply Digits.digits
    | with_reducible apply chain
    | with_reducible apply cut
    | with_reducible apply last
    | with_unfolding_all exact Keeps.same _

/-- Both capture and no-capture paths. The complete returned tuple
    includes the updated buffers and any captured signature slice. -/
theorem run [lib : blincs_verify.Engine] [v : VectorOps] (sc sk pub oc l t u n cap out) :
    Keeps (one_time.gen_wots_leaves_tile sc sk pub oc l t u n cap out)
      (release.one_time.gen_wots_leaves_tile sc sk pub oc l t u n cap out) := by
  simp only [one_time.gen_wots_leaves_tile,release.one_time.gen_wots_leaves_tile,global_simps]
  follow_profile
  · exact range ..
  · exact chain ..
  · with_unfolding_all exact Keeps.same _
  · exact active ..
  · walk_profile one_time.gen_wots_leaves_tile_loop0 / release.one_time.gen_wots_leaves_tile_loop0
    · exact Root.quad ..
    · walk_profile one_time.gen_wots_leaves_tile_loop0_loop0 / release.one_time.gen_wots_leaves_tile_loop0_loop0
  · with_unfolding_all exact Keeps.same _
  · walk_profile one_time.gen_wots_leaves_tile_loop1 / release.one_time.gen_wots_leaves_tile_loop1
    exact Root.quad ..
  · with_unfolding_all exact Keeps.same _
  · walk_profile one_time.gen_wots_leaves_tile_loop2 / release.one_time.gen_wots_leaves_tile_loop2
    exact Root.quad ..
  · with_unfolding_all exact Keeps.same _

@[instance_reducible] def install (b : blincs_verify.Engine) (v : VectorOps) : rust_farms.TileOps where
  digits := rust_digits.release.coding.wots_mt_unrank
  tile sc sk bulk core l t u count cap out := do
    let (sc',cap',xs) ← @release.one_time.gen_wots_leaves_tile b v (loadTile sc)
      { sk_seed := sk.sk_seed, sk_prf := sk.sk_prf } ⟨bulk.hasher⟩ ⟨core.hasher⟩ l t u count cap out
    ok (saveTile sc',cap',xs)

structure Sim (d r : rust_farms.TileOps) : Prop where
  digits (x) : Keeps (d.digits x) (r.digits x)
  tile (sc sk p k l t u n cap out) : Keeps (d.tile sc sk p k l t u n cap out)
    (r.tile sc sk p k l t u n cap out)

theorem link (b : blincs_verify.Engine) (v : VectorOps) : Sim (tiled b v) (install b v) := by
  constructor
  · exact Digits.digits
  · intro sc sk p k l t u n cap out
    simp +instances only [tiled,install]
    apply Keeps.step (@run b v ..)
    intro; exact Keeps.same _

end Source.Profile.Lanes
#print axioms Source.Profile.Lanes.active
#print axioms Source.Profile.Lanes.run
#print axioms Source.Profile.Lanes.link
