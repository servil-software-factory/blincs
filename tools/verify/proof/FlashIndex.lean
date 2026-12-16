import FlashPath

/-! Split the actual top-layer leaf index into a 128-leaf block and
    local position. The C2 lookup depends on the digest selector, not a
    separately supplied coordinate. -/
open Aeneas Aeneas.Std Result rust_restore SlincsV2EndToEnd
namespace Source.Compact

set_option maxRecDepth 15000

def leaf (x : Key) := htLeaf (Select.slot x) 2

theorem leaf_lt (x : Key) : leaf x < 16384 := (Coord.room _ (Select.slot_lt x) 2).2.1

theorem selector (x : Key) : release.coding.parse_selector x = ok ⟨Select.indices x,word (Select.slot x)⟩ := by
  rw [release.coding.parse_selector,(Profile.Root.parse x).ret (Select.host x),bind_ok]

theorem coordinates (x : Key) :
    release.params.HtCoords.from_j (word (Select.slot x)) =
      ok ⟨word (Select.slot x),Coord.trees (Select.slot x),Coord.leaves (Select.slot x)⟩ := by
  rw [release.params.HtCoords.from_j,
    (Profile.Host.coords _).ret (Desktop.coordinates _ (Select.slot_lt x)),bind_ok]; rfl

theorem target (x : Key) : Std.Array.index_usize (Coord.leaves (Select.slot x)) 2#usize = ok (word (leaf x)) := by
  rw [ix _ _ (by simp)];exact congrArg ok (Coord.li _ 2)

theorem wide (x : Key) : core.convert.num.FromUsizeU16.from (word (leaf x)) = word (leaf x) := by
  apply asWord; rw [core.convert.num.FromUsizeU16.from_val_eq]; apply wval
  change leaf x < 2^16; have := leaf_lt x;omega

theorem sub_leaves : release.params.COMPACT_CACHE_SUB_LEAVES = ok 128#usize := by
  unfold release.params.COMPACT_CACHE_SUB_LEAVES release.params.COMPACT_CACHE_MIN_H
  rw [shl _ _ (by cases System.Platform.numBits_eq <;> simp [*])]
  exact congrArg ok (sz (i := 128) (by decide))

theorem mask : Usize.wrapping_sub 128#usize 1#usize = 127#usize :=
  ok_injective ((Profile.Keeps.sub ..).ret (size_sub _ _ _ (by decide) rfl))

private theorem split_bits {w : Nat} (x m : BitVec w) :
    (x &&& m).toNat + (x &&& ~~~m).toNat = x.toNat := by
  have clear : (x &&& m) &&& (x &&& ~~~m) = 0 := by
    rw [← BitVec.and_assoc,BitVec.and_comm (x &&& m) x,← BitVec.and_assoc,
      BitVec.and_self,BitVec.and_assoc,BitVec.and_not_self]
    exact BitVec.and_zero
  rw [← BitVec.toNat_add_of_and_eq_zero clear,BitVec.add_eq_or_of_and_eq_zero _ _ clear,
    ← BitVec.and_or_distrib_left,BitVec.or_not_self,BitVec.and_allOnes]

theorem split_leaf (x : Key) :
    ((word (leaf x) : Usize) &&& ~~~127#usize) = word (leaf x / 128 * 128) ∧
    ((word (leaf x) : Usize) &&& 127#usize) = word (leaf x % 128) ∧
    release.params.top_heap_slot 7#usize (word (leaf x / 128)) = ok (word (128 + leaf x / 128)) := by
  have bound := leaf_lt x
  let a : Usize := word (leaf x)
  have v : a.val = leaf x := wval (small (by omega))
  have lo : (a &&& 127#usize).val = leaf x % 128 := by
    rw [← v]; exact Nat.and_two_pow_sub_one_eq_mod _ 7
  refine ⟨asWord ?_,asWord lo,?_⟩
  · have sum : (a &&& 127#usize).val + (a &&& ~~~127#usize).val = a.val := split_bits _ _
    change (a &&& ~~~127#usize).val = _
    omega
  · have fit : leaf x / 128 < 2^(14-7) := by omega
    simpa only [sz (i := 7) (by decide),show (2^(14-7) : Nat) = 128 by decide] using
      heap_slot 7 _ (by decide) fit

end Source.Compact
#print axioms Source.Compact.selector
#print axioms Source.Compact.coordinates
#print axioms Source.Compact.split_leaf
