import Digits.Funs
import Buckets
namespace Source.Desktop.Unrank
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
/-- The std and standalone CNS masks are separately translated; the kernel
    checks equality of their bodies including every unrolled inverse step. -/
theorem masks : rust_proofmasks.coding.wots_mt_unrank_masks = blincs_masks.wots_mt_unrank_masks := by
  rfl'
end Source.Desktop.Unrank
#print axioms Source.Desktop.Unrank.masks
