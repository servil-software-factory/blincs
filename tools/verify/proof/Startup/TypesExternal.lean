module
public import Office.Types
@[expose] public section
namespace rust_startup
/- One token per static type. The current value and response to any CAS are
   supplied in the observation record, not obtained by re-running the initializer. -/
abbrev core.sync.atomic.private.Align8 (T : Type _) := T
abbrev core.sync.atomic.private.Align2 (T : Type _) := T
abbrev core.sync.atomic.Atomic (T : Type _) (_Storage : Type _) := T
end rust_startup
