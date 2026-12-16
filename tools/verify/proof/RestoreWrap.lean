import RestoreGate
import ProfileCache

/-! Preserve the ordinary compact entry point under release arithmetic.
    The release safety statements themselves will not assume that the
    corresponding dev execution succeeded. -/
open Aeneas Aeneas.Std Result rust_restore
namespace Source.Compact
open Profile

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

theorem slot (h i) : Keeps (params.top_heap_slot h i) (release.params.top_heap_slot h i) := by
  simp only [params.top_heap_slot,release.params.top_heap_slot,global_simps]
  follow_profile

private theorem pack_order (x c s bit) : Keeps (one_time.pack_merkle_pair x c s bit)
    (release.one_time.pack_merkle_pair x c s bit) := by
  simp only [one_time.pack_merkle_pair,release.one_time.pack_merkle_pair,global_simps]
  follow_profile

private theorem select (x) : Keeps (coding.parse_selector x) (release.coding.parse_selector x) := by
  unfold coding.parse_selector release.coding.parse_selector
  apply Keeps.step (Root.parse x)
  intro; exact Keeps.same _

private theorem coords (j) : Keeps (params.HtCoords.from_j j) (release.params.HtCoords.from_j j) := by
  unfold params.HtCoords.from_j release.params.HtCoords.from_j
  apply Keeps.step (Host.coords j)
  intro; exact Keeps.same _

/-- Release recomputes this quotient for the loop, dev reuses the one
    computed for the height-seven check. Discharge both directly. -/
theorem bucket (x : Usize) :
    x >>> 7#usize = ok (word (x.val / 128) : Usize) ∧
    Std.lift (Usize.wrapping_shr x (UScalar.cast .U32 7#usize)) = ok (word (x.val / 128) : Usize) := by
  have h : x >>> 7#usize = ok (word (x.val / 128) : Usize) := by
    rw [shr _ _ (by cases System.Platform.numBits_eq <;> simp [*]),Nat.shiftRight_eq_div_pow]; rfl
  exact ⟨h,(Keeps.shr x 7#usize).ret h⟩

-- Compare the small common callees once. Do not unfold entire hash
-- computations to decide equality of two symbolic call arguments.
private theorem getters : params.PublicKey.engine = release.params.PublicKey.engine ∧
    params.PublicKey.impl.root = release.params.PublicKey.impl.root := by constructor <;> rfl'

variable [lib : blincs_verify.Engine] {F : Type} (d : Reader F)

private theorem upper (offset it read out eng cur i) :
    Keeps (compact.CompactSignet.sign_once_loop d offset it read out eng cur i)
      (release.compact.CompactSignet.sign_once_loop d offset it read out eng cur i) := by
  simp only [compact.CompactSignet.sign_once_loop,release.compact.CompactSignet.sign_once_loop,
    compact.CompactSignet.sign_once_loop.body,release.compact.CompactSignet.sign_once_loop.body,global_simps,
    show engine.HashEngine.compress_at_n = release.engine.HashEngine.compress_at_n by rfl']
  follow_profile
  all_goals first
    | with_reducible apply slot
    | with_reducible apply pack_order
    | with_reducible exact Host.node ..

variable [ops : Workers]

theorem pass (s r x read start) : Keeps (compact.CompactSignet.sign_once d s r x read start)
    (release.compact.CompactSignet.sign_once d s r x read start) := by
  simp only [compact.CompactSignet.sign_once,release.compact.CompactSignet.sign_once,global_simps,bucket,
    bind_ok,getters,show params.ct_eq_16 = release.params.ct_eq_16 by rfl']
  follow_profile
  all_goals first
    | with_reducible apply select
    | with_reducible apply coords
    | with_reducible apply slot
    | with_reducible exact upper ..

theorem preserve (s hedge msg read start) :
    Keeps (compact.CompactSignet.imprint_into d s hedge msg read start)
      (release.compact.CompactSignet.imprint_into d s hedge msg read start) := by
  unfold compact.CompactSignet.imprint_into release.compact.CompactSignet.imprint_into
    compact.CompactSignet.sign_from_r_x release.compact.CompactSignet.sign_from_r_x
  simp only [getters]
  follow_profile
  with_reducible apply pass

end Source.Compact
#print axioms Source.Compact.slot
#print axioms Source.Compact.pass
#print axioms Source.Compact.preserve
