import ProfileMasks
import Active.Funs
import Rel.Active

/-! The four active-digit loops, including their output arrays, all
    counts and the final concatenation. -/
open Aeneas Aeneas.Std rust_active
namespace Source.Profile.Active

set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

private theorem first (it p a n) : Keeps (wots_mt_unrank_active_loop0 it p a n)
    (release.wots_mt_unrank_active_loop0 it p a n) := by
  simp only [wots_mt_unrank_active_loop0,release.wots_mt_unrank_active_loop0,
    wots_mt_unrank_active_loop0.body,release.wots_mt_unrank_active_loop0.body]
  follow_profile

private theorem second (it p a b i n) : Keeps (wots_mt_unrank_active_loop1 it p a b i n)
    (release.wots_mt_unrank_active_loop1 it p a b i n) := by
  simp only [wots_mt_unrank_active_loop1,release.wots_mt_unrank_active_loop1,
    wots_mt_unrank_active_loop1.body,release.wots_mt_unrank_active_loop1.body]
  follow_profile

private theorem third (it p a b i n) : Keeps (wots_mt_unrank_active_loop2 it p a b i n)
    (release.wots_mt_unrank_active_loop2 it p a b i n) := by
  simp only [wots_mt_unrank_active_loop2,release.wots_mt_unrank_active_loop2,
    wots_mt_unrank_active_loop2.body,release.wots_mt_unrank_active_loop2.body]
  follow_profile

private theorem fourth (it p a b i n) : Keeps (wots_mt_unrank_active_loop3 it p a b i n)
    (release.wots_mt_unrank_active_loop3 it p a b i n) := by
  simp only [wots_mt_unrank_active_loop3,release.wots_mt_unrank_active_loop3,
    wots_mt_unrank_active_loop3.body,release.wots_mt_unrank_active_loop3.body]
  follow_profile

theorem digits (x) : Keeps (wots_mt_unrank_active x) (release.wots_mt_unrank_active x) := by
  unfold wots_mt_unrank_active release.wots_mt_unrank_active
  follow_profile
  · exact Masks.masks _
  · exact first ..
  · exact second ..
  · exact third ..
  · exact fourth ..

end Source.Profile.Active
#print axioms Source.Profile.Active.digits
