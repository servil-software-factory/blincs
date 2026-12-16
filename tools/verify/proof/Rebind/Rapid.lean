module
public import Rapid.FunsExternal
public import Rel.Host
@[expose] public section
open Aeneas Aeneas.Std
namespace rust_rapid.release

abbrev params.t_wots_quad := blincs.release.params.t_wots_quad
abbrev params.t_wots_chain := blincs.release.params.t_wots_chain

variable [lib : blincs_verify.Engine]

abbrev engine.HashEngine.compress_many {B : Usize} (eng : engine.HashEngine) :=
  rust_host.release.engine.HashEngine.compress_many (B := B) ⟨eng.hasher⟩
abbrev engine.HashEngine.compress_at_n (eng : engine.HashEngine) :=
  rust_host.release.engine.HashEngine.compress_at_n ⟨eng.hasher⟩

end rust_rapid.release
