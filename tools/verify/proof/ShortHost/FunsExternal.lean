module
public import ShortHost.Types
@[expose] public section
open Aeneas Aeneas.Std
namespace rust_short_host

abbrev Key := rust_blockgate.Hash
class Calls where
  worker : rust_blockgate.Routes
  salt : params.SecretKey → Key → Result Key
  message : params.PublicKey → Key → Result Key
  final : params.PublicKey → Key → Result Key

variable [ops : Calls]
abbrev params.SecretKey.derive_k_salt := ops.salt
abbrev params.PublicKey.derive_k_msg := ops.message
abbrev params.PublicKey.finalize_h_msg := ops.final

namespace blake3_servil_core
abbrev «initialize» := @rust_blockgate.initialize ops.worker
abbrev Hash.as_bytes := rust_blockgate.Hash.as_bytes
def throughput.TreeHasher.new : Mode → Result throughput.TreeHasher
  | .Keyed p => rust_blockgate.prepare p
  | _ => .fail .panic
abbrev throughput.TreeHasher.on_this_core := rust_blockgate.throughput.TreeHasher.impl.on_this_core
abbrev throughput.TreeHasher.hash := @rust_blockgate.throughput.TreeHasher.hash ops.worker
end blake3_servil_core
end rust_short_host
