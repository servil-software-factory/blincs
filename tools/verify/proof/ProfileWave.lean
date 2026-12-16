import ProfileActive
import Wave.Funs
import Rel.Wave

/-! All 17 loops of the standalone verifier's WOTS-MT worker, including
    the scratch arrays and the repeated release index calculations. -/
open Aeneas Aeneas.Std rust_wave
namespace Source.Profile.Wave

set_option maxHeartbeats 1100000
set_option maxRecDepth 18000

private theorem chain (l t u c s) : Keeps (t_wots_chain l t u c s) (release.t_wots_chain l t u c s) := by
  simp only [t_wots_chain,release.t_wots_chain,global_simps]
  follow_profile

private theorem quad (l t u h q) : Keeps (t_wots_quad l t u h q) (release.t_wots_quad l t u h q) := by
  simp only [t_wots_quad,release.t_wots_quad,global_simps]
  follow_profile

variable [b : blincs_verify.Engine]

set_option maxHeartbeats 8500000 in
theorem kernel (sc p l t u m v) :
    Keeps (verify_wots_slice_with sc p l t u m v) (release.verify_wots_slice_with sc p l t u m v) := by
  simp only [verify_wots_slice_with,release.verify_wots_slice_with,global_simps]
  follow_profile
  · exact Active.digits _
  · walk_profile verify_wots_slice_with_loop0 / release.verify_wots_slice_with_loop0
    exact chain ..
  · walk_profile verify_wots_slice_with_loop1 / release.verify_wots_slice_with_loop1
    exact chain ..
  · walk_profile verify_wots_slice_with_loop2 / release.verify_wots_slice_with_loop2
    exact chain ..
  · walk_profile verify_wots_slice_with_loop3 / release.verify_wots_slice_with_loop3
  · walk_profile verify_wots_slice_with_loop4 / release.verify_wots_slice_with_loop4
  · walk_profile verify_wots_slice_with_loop5 / release.verify_wots_slice_with_loop5
  · walk_profile verify_wots_slice_with_loop6 / release.verify_wots_slice_with_loop6
    exact chain ..
  · walk_profile verify_wots_slice_with_loop7 / release.verify_wots_slice_with_loop7
    exact chain ..
  · walk_profile verify_wots_slice_with_loop8 / release.verify_wots_slice_with_loop8
  · walk_profile verify_wots_slice_with_loop9 / release.verify_wots_slice_with_loop9
  · walk_profile verify_wots_slice_with_loop10 / release.verify_wots_slice_with_loop10
  · walk_profile verify_wots_slice_with_loop11 / release.verify_wots_slice_with_loop11
  · walk_profile verify_wots_slice_with_loop12 / release.verify_wots_slice_with_loop12
    exact chain ..
  · walk_profile verify_wots_slice_with_loop13 / release.verify_wots_slice_with_loop13
  · walk_profile verify_wots_slice_with_loop14 / release.verify_wots_slice_with_loop14
  · walk_profile verify_wots_slice_with_loop15 / release.verify_wots_slice_with_loop15
  · exact quad ..
  · walk_profile verify_wots_slice_with_loop16 / release.verify_wots_slice_with_loop16
  · exact quad ..
  · exact quad ..
  · with_unfolding_all exact Keeps.same _

end Source.Profile.Wave
#print axioms Source.Profile.Wave.kernel
