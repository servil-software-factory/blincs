import Preserve
import Rel.Bin
import TableLaw

/-! The host uses speculative paired binomial steps and overlapping
    writes instead of the standalone four-rank walk. Check it separately. -/
open Aeneas Aeneas.Std Result rust_bin
namespace Source.Profile.Bin

set_option maxRecDepth 24000

section
variable [table : rust_bin.Data]

private theorem pair (x m r p) :
    Keeps (coding.step2_binom x m r p) (release.coding.step2_binom x m r p) := by
  unfold coding.step2_binom release.coding.step2_binom
  follow_profile

set_option maxHeartbeats 5500000 in
theorem digits (x) : Keeps (coding.wots_mt_unrank_active x) (release.coding.wots_mt_unrank_active x) := by
  delta coding.wots_mt_unrank_active release.coding.wots_mt_unrank_active
  follow_profile
  all_goals try with_reducible apply pair
  · walk_profile coding.wots_mt_unrank_active_loop0 / release.coding.wots_mt_unrank_active_loop0
  · walk_profile coding.wots_mt_unrank_active_loop1 / release.coding.wots_mt_unrank_active_loop1
  · walk_profile coding.wots_mt_unrank_active_loop2 / release.coding.wots_mt_unrank_active_loop2
  · walk_profile coding.wots_mt_unrank_active_loop3 / release.coding.wots_mt_unrank_active_loop3
end

@[instance_reducible] def lookup : rust_rapid.TableOps where
  active := @release.coding.wots_mt_unrank_active Const.data

/-- Instantiate with the same checked Pascal, tail and scatter tables. -/
theorem tables : Fast.TableLaw lookup := by
  funext x
  obtain ⟨v,run,_⟩ := Source.Active.active_eval x
  rw [run]
  exact (@digits Const.data x).ret ((Const.active x).trans run)

end Source.Profile.Bin
#print axioms Source.Profile.Bin.digits
#print axioms Source.Profile.Bin.tables
