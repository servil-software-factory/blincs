module
public import Rapid.Types
@[expose] public section
open Aeneas Aeneas.Std
namespace rust_rapid
class TableOps where
  active : blincs_verify.Block → Result (Std.Array U8 41#usize)
variable [lib : blincs_verify.Engine] [lut : TableOps]
abbrev coding.wots_mt_unrank_active := lut.active
abbrev params.t_wots_quad := blincs.params.t_wots_quad
abbrev params.t_wots_chain := blincs.params.t_wots_chain
abbrev engine.HashEngine.compress_many {B : Usize} (eng : engine.HashEngine) :=
  rust_host.engine.HashEngine.compress_many (B := B) ⟨eng.hasher⟩
abbrev engine.HashEngine.compress_at_n (eng : engine.HashEngine) :=
  rust_host.engine.HashEngine.compress_at_n ⟨eng.hasher⟩
end rust_rapid
