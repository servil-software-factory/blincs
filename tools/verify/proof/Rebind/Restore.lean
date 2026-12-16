module
public import Restore.FunsExternal
public import Rel.Host
@[expose] public section
open Aeneas Aeneas.Std
namespace rust_restore.release

def coding.parse_selector (x : blincs_verify.K) : Result coding.Selector := do
  let s ← blincs.release.coding.parse_selector x
  .ok ⟨s.fors_idx,s.j⟩

def params.HtCoords.from_j (j : U32) : Result params.HtCoords := do
  let c ← rust_host.release.params.HtCoords.from_j j
  .ok ⟨c.j,c.tree,c.leaf⟩

abbrev params.t_ht_node := rust_host.release.params.t_ht_node

end rust_restore.release
