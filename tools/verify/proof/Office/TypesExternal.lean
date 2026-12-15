module
-- Put previously emitted Mode dictionaries first to avoid auto-name collisions.
public import Farms.Types
@[expose] public section
namespace rust_office

/- The keyed cold path only writes into MaybeUninit. The relaxed busy flag
   is an advisory platform selection (a read reply is provided separately).
   No memory ordering, atomicity, Drop, ownership or lifetime claim. -/
abbrev core.mem.maybe_uninit.MaybeUninit (T : Type _) := Option T
abbrev core.sync.atomic.private.Align1 (T : Type _) := T
abbrev core.sync.atomic.Atomic (T : Type _) (_Storage : Type _) := T

structure core.slice.iter.ChunksExactMut (T : Type) where
  buf : Aeneas.Std.Slice T
  width : Nat
  offset : Nat
end rust_office
