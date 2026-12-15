module
public import QuickVerify.Types
@[expose] public section
open Aeneas Aeneas.Std
namespace rust_quick

abbrev Key := rust_blockgate.Hash
abbrev Node := Std.Array U8 16#usize
class Calls where
  worker : rust_blockgate.Routes
  cold : Key → Slice U8 → Result Key
  split : SignetId → Result (Key × Node)
  first : Result U64
  last : Result U64
  finish : rust_blockgate.throughput.TreeHasher → Node → Key → Std.Array U8 6656#usize → Result Bool

variable [ops : Calls]
abbrev SignetId.split := ops.split
abbrev t_k_msg := ops.first
abbrev t_h_msg_fin := ops.last
abbrev verify_slice_from_x := ops.finish

namespace blake3_servil_core
abbrev Hash.as_bytes := rust_blockgate.Hash.as_bytes
def throughput.TreeHasher.new : Mode → Result throughput.TreeHasher
  | .Keyed p => rust_blockgate.prepare p
  | _ => .fail .panic
abbrev throughput.TreeHasher.on_this_core := rust_blockgate.throughput.TreeHasher.impl.on_this_core
abbrev throughput.TreeHasher.compress_at := @rust_blockgate.throughput.TreeHasher.compress_at ops.worker
def convenience.hash_with : Mode → Slice U8 → Result Hash
  | .Keyed p => ops.cold p
  | _ => fun _ => .fail .panic
end blake3_servil_core
end rust_quick
