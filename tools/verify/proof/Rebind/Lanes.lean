module
public import Lanes.FunsExternal
public import Rel.Digits
public import Rel.Farms
@[expose] public section
open Aeneas Aeneas.Std
namespace rust_lanes.release

abbrev coding.wots_mt_unrank := rust_digits.release.coding.wots_mt_unrank
abbrev params.t_wots_quad := blincs.release.params.t_wots_quad
abbrev params.t_wots_chain := rust_farms.release.params.t_wots_chain

variable [lib : blincs_verify.Engine] [acc : VectorOps]

abbrev params.SecretKey.wots_prf_range (sk : params.SecretKey) :=
  rust_farms.release.params.SecretKey.wots_prf_range { sk_seed := sk.sk_seed, sk_prf := sk.sk_prf }

abbrev engine.HashEngine.compress_many {B : Usize} (eng : engine.HashEngine) :=
  rust_farms.release.engine.HashEngine.compress_many (B := B) ⟨eng.hasher⟩
abbrev engine.HashEngine.compress_chains_16_strided (eng : engine.HashEngine) :=
  rust_farms.release.engine.HashEngine.compress_chains_16_strided ⟨eng.hasher⟩

end rust_lanes.release
