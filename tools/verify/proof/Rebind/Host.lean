module
public import Host.FunsExternal
public import Rel.Blincs
@[expose] public section
open Aeneas Aeneas.Std
namespace rust_host.release

/-- Same selector record conversion as the dev adapter, now calling the
    root crate's separately extracted release mutable-iterator slice. -/
def coding.parse_selector (x : blincs_verify.K) : Result coding.Selector := do
  let s ← blincs.release.coding.parse_selector x
  .ok ⟨s.fors_idx,s.j⟩

end rust_host.release
