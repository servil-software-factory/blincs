import Preserve
import Selector.Funs
import Rel.Selector

/-! The release selector walk including the borrowed writeback function
    as part of the loop state. No assumption on the input digest. -/
open Aeneas Aeneas.Std selector
namespace Source.Profile.Select

private theorem body (x iter back) :
    Keeps (parse_selector_loop.body x iter back) (release.parse_selector_loop.body x iter back) := by
  unfold parse_selector_loop.body release.parse_selector_loop.body
  have ha : release.FORS_A = FORS_A := by rfl'
  have hb : release.FORS_MASK = FORS_MASK := by rfl'
  simp only [ha,hb]
  follow_profile

private theorem walk (iter back x) :
    Keeps (parse_selector_loop iter back x) (release.parse_selector_loop iter back x) := by
  unfold parse_selector_loop release.parse_selector_loop
  follow_profile
  exact body _ _ _

theorem parse (x) : Keeps (parse_selector x) (release.parse_selector x) := by
  unfold parse_selector release.parse_selector
  have h : release.HYPER_MASK = HYPER_MASK := by rfl'
  simp only [h]
  follow_profile
  exact walk _ _ _

end Source.Profile.Select
#print axioms Source.Profile.Select.parse
