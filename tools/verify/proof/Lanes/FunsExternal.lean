module
public import Lanes.Types
@[expose] public section
open Aeneas Aeneas.Std
namespace rust_lanes
abbrev coding.wots_mt_unrank := rust_digits.coding.wots_mt_unrank
abbrev params.t_wots_quad := blincs.params.t_wots_quad
abbrev params.t_wots_chain := rust_farms.params.t_wots_chain
variable [lib : blincs_verify.Engine] [acc : VectorOps]

abbrev params.SecretKey.wots_prf_range (sk : params.SecretKey) :=
  rust_farms.params.SecretKey.wots_prf_range { sk_seed := sk.sk_seed, sk_prf := sk.sk_prf }

abbrev engine.HashEngine.compress_many {B : Usize} (eng : engine.HashEngine) :=
  rust_farms.engine.HashEngine.compress_many (B := B) ⟨eng.hasher⟩
abbrev engine.HashEngine.compress_chains_16_strided (eng : engine.HashEngine) :=
  rust_farms.engine.HashEngine.compress_chains_16_strided ⟨eng.hasher⟩
end rust_lanes
