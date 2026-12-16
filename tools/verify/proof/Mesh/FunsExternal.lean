module
public import Mesh.Types
@[expose] public section
open Aeneas Aeneas.Std
namespace rust_mesh

/-- No higher-level FORS worker. Each service has only the original
    value carriers and scratch, never the signature under construction. -/
class Operations where
  prf : params.SecretKey → U32 → U8 → U16 → Slice blincs_verify.Block → Result (Slice blincs_verify.Block)
  leaf : U32 → U8 → U16 → Result U64
  node : U32 → U8 → U8 → U16 → Result U64
  one : engine.HashEngine → Slice U8 → U64 → Result blincs_verify.Block
  chains : engine.HashEngine → Slice blincs_verify.Block → U64 → U32 → U32 → Slice blincs_verify.Block →
    Result (Slice blincs_verify.Block)
  fold : engine.HashEngine → U32 → Std.Array blincs_verify.Block 16#usize → Result blincs_verify.Block

variable [io : Operations]
abbrev engine.HashEngine.compress_at_n := io.one
abbrev engine.HashEngine.compress_chains_16_strided := io.chains
abbrev params.SecretKey.fors_prf_range := io.prf
abbrev params.t_fors_leaf := io.leaf
abbrev params.t_fors_node := io.node
abbrev few_time.fold_fors_quad := io.fold

def blake3_servil_core.throughput.TreeHasher.new (m : blake3_servil_core.Mode) : Result blincs_verify.K :=
  match m with
  | .Keyed p => .ok p
  | _ => .fail .panic
abbrev blake3_servil_core.throughput.TreeHasher.on_this_core :=
  blincs_verify.blake3_servil_core.throughput.TreeHasher.on_this_core
end rust_mesh
