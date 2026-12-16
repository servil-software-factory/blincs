import ProfileBin
import ProfileRoot
import Rel.Rapid
import Connect

/-! Host verification uses a different active chain implementation, with
    the paired Pascal/table code and one shared counter base. -/
open Aeneas Aeneas.Std Result SlincsV2Prob.Capped rust_rapid
namespace Source.Profile.Rapid
open Optimized

set_option maxRecDepth 22000

set_option maxHeartbeats 6500000 in
theorem kernel [b : blincs_verify.Engine] [lut : TableOps] (sc p l t u m v) :
    Keeps (one_time.verify_wots_layer_with sc p l t u m v)
      (release.one_time.verify_wots_layer_with sc p l t u m v) := by
  have many (n h x c o) : Keeps (@engine.HashEngine.compress_many b n h x c o)
      (@release.engine.HashEngine.compress_many b n h x c o) := by with_unfolding_all exact Keeps.same _
  simp only [one_time.verify_wots_layer_with,release.one_time.verify_wots_layer_with,global_simps]
  follow_profile
  all_goals try with_reducible apply many
  · exact Root.chain ..
  · walk_profile one_time.verify_wots_layer_with_loop0 / release.one_time.verify_wots_layer_with_loop0
  · walk_profile one_time.verify_wots_layer_with_loop1 / release.one_time.verify_wots_layer_with_loop1
  · walk_profile one_time.verify_wots_layer_with_loop2 / release.one_time.verify_wots_layer_with_loop2
  · walk_profile one_time.verify_wots_layer_with_loop3 / release.one_time.verify_wots_layer_with_loop3
  · walk_profile one_time.verify_wots_layer_with_loop4 / release.one_time.verify_wots_layer_with_loop4
  · walk_profile one_time.verify_wots_layer_with_loop5 / release.one_time.verify_wots_layer_with_loop5
  · walk_profile one_time.verify_wots_layer_with_loop6 / release.one_time.verify_wots_layer_with_loop6
  · walk_profile one_time.verify_wots_layer_with_loop7 / release.one_time.verify_wots_layer_with_loop7
  · walk_profile one_time.verify_wots_layer_with_loop8 / release.one_time.verify_wots_layer_with_loop8
  · walk_profile one_time.verify_wots_layer_with_loop9 / release.one_time.verify_wots_layer_with_loop9
  · walk_profile one_time.verify_wots_layer_with_loop10 / release.one_time.verify_wots_layer_with_loop10
  · walk_profile one_time.verify_wots_layer_with_loop11 / release.one_time.verify_wots_layer_with_loop11
  · walk_profile one_time.verify_wots_layer_with_loop12 / release.one_time.verify_wots_layer_with_loop12
  · walk_profile one_time.verify_wots_layer_with_loop13 / release.one_time.verify_wots_layer_with_loop13
  · walk_profile one_time.verify_wots_layer_with_loop14 / release.one_time.verify_wots_layer_with_loop14
  · walk_profile one_time.verify_wots_layer_with_loop15 / release.one_time.verify_wots_layer_with_loop15
  · exact Root.quad ..
  · walk_profile one_time.verify_wots_layer_with_loop16 / release.one_time.verify_wots_layer_with_loop16
  · exact Root.quad ..
  · exact Root.quad ..
  · with_unfolding_all exact Keeps.same _

/-- Keep the six fields of the borrowed scratch, including unused lanes.
    The only table argument is the checked, release-profile Rust lookup. -/
@[instance_reducible] def install (b : Fast.Backend) : blincs_verify.Engine := { Fast.raw b with
  wots := fun s p l t u d w => do
    let (value,z) ← @release.one_time.verify_wots_layer_with (Fast.raw b) Bin.lookup
      (load s) ⟨p⟩ l t u d w
    ok (value,store z) }

variable {e : Services} {H : Short} {D : Long}

theorem lib (h : Conforms e H D) : Desktop.Library (install e.base) H D where
  init := h.lib.init
  block := h.lib.block
  message := h.lib.message
  short := h.lib.short
  many := h.lib.many
  ascend := h.lib.ascend
  forest := h.lib.forest
  all := h.hash

theorem wots (h : Conforms e H D) : WotsLaw (install e.base) H D := by
  intro sc p l t u m v len ht hu
  obtain ⟨z,hz⟩ := Fast.desktopKernel (B := Fast.raw e.base) (lut := Bin.lookup)
    h.verifier.base h.verifier.batch Bin.tables (load sc) p l t u m v len ht hu
  have step := (@kernel (Fast.raw e.base) Bin.lookup (load sc) ⟨p⟩ (word l.val) (word t) (word u) m v).ret hz
  refine ⟨store z,?_⟩
  change (do
    let (x,d) ← @release.one_time.verify_wots_layer_with (Fast.raw e.base) Bin.lookup
      (load sc) ⟨p⟩ (word l.val) (word t) (word u) m v
    ok (x,store d)) = _
  rw [step,bind_tc_ok]

end Source.Profile.Rapid
#print axioms Source.Profile.Rapid.kernel
#print axioms Source.Profile.Rapid.wots
