import Preserve
import Masks.Funs
import Rel.Masks

/-! WOTS-MT combinatorial number system. Transfer the whole mask tuple,
    not just its population count. Check the unrolled sequence directly,
    including all 63 inverse constants and each use of a shared inverse. -/
open Aeneas Aeneas.Std blincs_masks
namespace Source.Profile.Masks

set_option maxHeartbeats 1000000
set_option maxRecDepth 44000

private theorem comb (n k) : Keeps (comb_u64 n k) (release.comb_u64 n k) := by
  unfold comb_u64 release.comb_u64
  apply Keeps.branch (Keeps.same _)
  -- The release true arm repeats `n - k` instead of using its temporary.
  apply Keeps.lifted
  · exact Keeps.sub ..
  follow_profile
  simp only [comb_u64_loop,release.comb_u64_loop,comb_u64_loop.body,release.comb_u64_loop.body]
  follow_profile

private theorem odd64 (x) : Keeps (odd_inv_u64 x) (release.odd_inv_u64 x) := by
  unfold odd_inv_u64 release.odd_inv_u64
  follow_profile

private theorem odd32 (x) : Keeps (odd_inv_u32 x) (release.odd_inv_u32 x) := by
  unfold odd_inv_u32 release.odd_inv_u32
  follow_profile

private theorem step64 (x tz inv c m r pm) :
    Keeps (cns_step_u64 x tz inv c m r pm) (release.cns_step_u64 x tz inv c m r pm) := by
  unfold cns_step_u64 release.cns_step_u64
  follow_profile

private theorem step32 (x tz inv c m r pm) :
    Keeps (cns_step_u32 x tz inv c m r pm) (release.cns_step_u32 x tz inv c m r pm) := by
  unfold cns_step_u32 release.cns_step_u32
  follow_profile

set_option maxHeartbeats 4500000 in
theorem masks (x) : Keeps (wots_mt_unrank_masks x) (release.wots_mt_unrank_masks x) := by
  delta wots_mt_unrank_masks release.wots_mt_unrank_masks
  follow_profile
  all_goals first
    | with_reducible apply step64
    | with_reducible apply step32
    | simp only [global_simps]; with_reducible first | apply odd64 | apply odd32 | apply comb

end Source.Profile.Masks
#print axioms Source.Profile.Masks.masks
