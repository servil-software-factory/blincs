module
public import Restore.Types
@[expose] public section
open Aeneas Aeneas.Std
namespace rust_restore

/-- The compact FORS and subtree workers, message derivation and the
    verifier reply remain arbitrary. Include the incoming bytes as well
    as the updated array or WOTS slice. The external Flash reader is a
    separate argument to the actual Rust signer, not a worker here. -/
class Workers where
  derive : params.SecretKey → params.PublicKey → blincs_verify.K → Slice U8 →
    Result (blincs_verify.K × blincs_verify.K)
  fors : params.SecretKey → params.PublicKey → U32 → Std.Array U16 16#usize →
    Std.Array U8 6656#usize → Result (blincs_verify.Block × Std.Array U8 6656#usize)
  subtree : (h : Usize) → params.SecretKey → engine.HashEngine → U8 → U32 → Usize → Usize →
    blincs_verify.Block → Slice U8 →
    Result ((blincs_verify.Block × Std.Array blincs_verify.Block h) × Slice U8)
  verify : engine.HashEngine → blincs_verify.Block → blincs_verify.K → Std.Array U8 6656#usize → Result Bool

variable [lib : blincs_verify.Engine] [ops : Workers]
abbrev content.derive_r_x_from_slice := ops.derive
abbrev few_time.fors_sign_compact := ops.fors
abbrev compact.stream_subtree_compact := ops.subtree
abbrev one_time.verify_core := ops.verify

/-- Preserve every field at the boundary with the actual selector and
    hypertree-coordinate slices. The release calls are in Rebind.Restore. -/
def coding.parse_selector (x : blincs_verify.K) : Result coding.Selector := do
  let s ← blincs.coding.parse_selector x
  .ok ⟨s.fors_idx,s.j⟩

def params.HtCoords.from_j (j : U32) : Result params.HtCoords := do
  let c ← rust_host.params.HtCoords.from_j j
  .ok ⟨c.j,c.tree,c.leaf⟩

abbrev params.t_ht_node := rust_host.params.t_ht_node

namespace blake3_servil_core
abbrev «initialize» := lib.init
abbrev Hash.as_bytes := blincs_verify.blake3_servil_core.Hash.as_bytes
abbrev Hash.from_bytes := blincs_verify.blake3_servil_core.Hash.from_bytes
abbrev Hash.Insts.CoreCmpPartialEqArrayU832.eq :=
  blincs_verify.blake3_servil_core.Hash.Insts.CoreCmpPartialEqArrayU832.eq
namespace throughput.TreeHasher
def new (m : Mode) : Result blincs_verify.K :=
  match m with
  | .Keyed k => .ok k
  | _ => .fail .panic
abbrev on_this_core := blincs_verify.blake3_servil_core.throughput.TreeHasher.on_this_core
abbrev compress_at := lib.compress
end throughput.TreeHasher
end blake3_servil_core
end rust_restore
