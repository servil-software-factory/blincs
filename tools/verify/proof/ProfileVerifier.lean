import ProfileSelector
import BlincsVerify.Funs
import Rel.BlincsVerify

/-! Normal-return preservation at the standalone verifier, including the
    actual selector, ordinal FORS counters, layer offsets and loop states.
    This interface still permits arbitrary WOTS and BLAKE3 services. -/
open Aeneas Aeneas.Std Result blincs_verify
namespace Source.Profile.Verifier

set_option maxHeartbeats 1900000
set_option maxRecDepth 18000

private theorem kmsg : Keeps t_k_msg release.t_k_msg := by
  simp only [t_k_msg,release.t_k_msg,global_simps]
  exact Keeps.shli ..

private theorem fin : Keeps t_h_msg_fin release.t_h_msg_fin := by
  simp only [t_h_msg_fin,release.t_h_msg_fin,global_simps]
  exact Keeps.shli ..

private theorem leaf (j t i) : Keeps (t_fors_leaf j t i) (release.t_fors_leaf j t i) := by
  simp only [t_fors_leaf,release.t_fors_leaf,global_simps]
  follow_profile

private theorem node (j t h i) : Keeps (t_fors_node j t h i) (release.t_fors_node j t h i) := by
  simp only [t_fors_node,release.t_fors_node,global_simps]
  follow_profile

private theorem quad (j l i) : Keeps (t_fors_quad j l i) (release.t_fors_quad j l i) := by
  simp only [t_fors_quad,release.t_fors_quad,global_simps]
  follow_profile

private theorem ht (l t h i) : Keeps (t_ht_node l t h i) (release.t_ht_node l t h i) := by
  simp only [t_ht_node,release.t_ht_node,global_simps]
  follow_profile

private theorem levels (j) : Keeps (ht_coords j) (release.ht_coords j) := by
  simp only [ht_coords,release.ht_coords,global_simps]
  follow_profile

private theorem fors (it j indices leaves nodes) :
    Keeps (verify_slice_from_x_loop0 it j indices leaves nodes)
      (release.verify_slice_from_x_loop0 it j indices leaves nodes) := by
  simp only [verify_slice_from_x_loop0,release.verify_slice_from_x_loop0,
    verify_slice_from_x_loop0.body,release.verify_slice_from_x_loop0.body]
  follow_profile
  · exact leaf ..
  · exact node ..

variable [lib : Engine]

private theorem fold (p j roots) : Keeps (fold_fors_quad p j roots) (release.fold_fors_quad p j roots) := by
  simp only [fold_fors_quad,release.fold_fors_quad,compress_at_n,release.compress_at_n,global_simps]
  follow_profile
  all_goals exact quad ..

private theorem layers (it p sig trees leaves chunks cur sc) :
    Keeps (verify_slice_from_x_loop1 it p sig trees leaves chunks cur sc)
      (release.verify_slice_from_x_loop1 it p sig trees leaves chunks cur sc) := by
  simp only [verify_slice_from_x_loop1,release.verify_slice_from_x_loop1,
    verify_slice_from_x_loop1.body,release.verify_slice_from_x_loop1.body,global_simps]
  follow_profile
  exact ht ..

theorem core (p root x sig) : Keeps (verify_slice_from_x p root x sig)
    (release.verify_slice_from_x p root x sig) := by
  simp only [verify_slice_from_x,release.verify_slice_from_x,global_simps]
  follow_profile
  · exact Select.parse _
  · exact levels _
  · exact fors ..
  · exact fold ..
  · exact Keeps.same _
  · exact layers ..
  · with_unfolding_all exact Keeps.same _

theorem check (id message sig) : Keeps (SignetId.verify id message sig)
    (release.SignetId.verify id message sig) := by
  simp only [SignetId.verify,release.SignetId.verify,global_simps]
  follow_profile
  · with_unfolding_all exact Keeps.same _
  · exact kmsg
  · exact fin
  · exact core ..

end Source.Profile.Verifier
#print axioms Source.Profile.Verifier.core
#print axioms Source.Profile.Verifier.check
