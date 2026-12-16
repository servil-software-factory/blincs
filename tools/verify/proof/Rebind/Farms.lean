module
public import Farms.FunsExternal
public import Rel.Cache
@[expose] public section
open Aeneas Aeneas.Std
namespace rust_farms.release

variable [lib : blincs_verify.Engine]

def one_time.TopCache.auth_verified (c : one_time.TopCache) (eng : engine.HashEngine)
    (i : Usize) (r : blincs_verify.Block) :=
  rust_cache.release.one_time.TopCache.auth_verified ⟨c.nodes⟩ ⟨eng.hasher⟩ i r

end rust_farms.release
