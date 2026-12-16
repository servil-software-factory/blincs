import ProfileMasks
import Rel.Digits
import Equality

/-! The host signer recovers all 64 digits, not just active indices. -/
open Aeneas Aeneas.Std rust_digits
namespace Source.Profile.Digits

set_option maxRecDepth 26000
set_option maxHeartbeats 3200000

private theorem same_bind {α β : Type} {a b : Result α} {f g : α → Result β}
    (head : a = b) (tail : ∀ x, f x = g x) : Std.bind a f = Std.bind b g := by
  rw [head,funext tail]

private theorem window (x : U64) (s t : I32) (eq : s = t) :
    Std.lift (U64.wrapping_shr x (IScalar.hcast .U32 s)) =
      Std.lift (U64.wrapping_shr x (IScalar.hcast .U32 t)) := by rw [eq]

/-- Compare the separately extracted bodies one binding at a time.
    A changed rank window leaves a small arithmetic goal instead of
    reducing a symbolic shift inside the entire 63-round computation. -/
theorem equal : rust_proofmasks.release.coding.wots_mt_unrank_masks =
    blincs_masks.release.wots_mt_unrank_masks := by
  funext x
  delta rust_proofmasks.release.coding.wots_mt_unrank_masks blincs_masks.release.wots_mt_unrank_masks
  repeat' first
    | with_reducible apply same_bind
    | intro v
    | with_reducible apply window
    | with_reducible exact Eq.refl _
    | dsimp only [Std.uncurry]
  all_goals rfl'

theorem mask (x) : Keeps (coding.wots_mt_unrank_masks x) (release.coding.wots_mt_unrank_masks x) := by
  unfold coding.wots_mt_unrank_masks release.coding.wots_mt_unrank_masks
  rw [Desktop.Unrank.masks,equal]
  exact Masks.masks x

theorem digits (x) : Keeps (coding.wots_mt_unrank x) (release.coding.wots_mt_unrank x) := by
  unfold coding.wots_mt_unrank release.coding.wots_mt_unrank
  follow_profile
  · exact mask _
  · walk_profile coding.wots_mt_unrank_loop0 / release.coding.wots_mt_unrank_loop0
  · walk_profile coding.wots_mt_unrank_loop1 / release.coding.wots_mt_unrank_loop1
  · walk_profile coding.wots_mt_unrank_loop2 / release.coding.wots_mt_unrank_loop2
  · walk_profile coding.wots_mt_unrank_loop3 / release.coding.wots_mt_unrank_loop3

end Source.Profile.Digits
#print axioms Source.Profile.Digits.equal
#print axioms Source.Profile.Digits.digits
