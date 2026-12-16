module
public import Relay.Types
public import Host.FunsExternal
@[expose] public section
open Aeneas Aeneas.Std
namespace rust_relay

abbrev coding.parse_selector := rust_host.coding.parse_selector
variable [lib : blincs_verify.Engine]
abbrev one_time.verify_wots_layer_with := rust_host.one_time.verify_wots_layer_with

namespace blake3_servil_core
abbrev «initialize» := lib.init
abbrev Hash.as_bytes := blincs_verify.blake3_servil_core.Hash.as_bytes
abbrev Hash.from_bytes := blincs_verify.blake3_servil_core.Hash.from_bytes
abbrev Hash.Insts.CoreCmpPartialEqArrayU832.eq :=
  blincs_verify.blake3_servil_core.Hash.Insts.CoreCmpPartialEqArrayU832.eq

/-- No-default uses `hash_with`, not the std message dispatcher. In the
    hardware composition this service is bound to `Office`'s cold path. -/
def convenience.hash_with (mode : Mode) (m : Slice U8) : Result blincs_verify.K :=
  match mode with
  | .Keyed p => lib.hash p m
  | _ => .fail .panic

namespace throughput.TreeHasher
def new (mode : Mode) : Result blincs_verify.K :=
  match mode with
  | .Keyed p => .ok p
  | _ => .fail .panic
abbrev on_this_core := blincs_verify.blake3_servil_core.throughput.TreeHasher.on_this_core
abbrev compress_at := lib.compress
abbrev compress_many_at_trunc16 {n : Usize} := lib.many (n := n)
abbrev compress_merkle_path_trunc16 := lib.ascend
abbrev compress_merkle_paths_trunc16 := lib.forest
end throughput.TreeHasher
end blake3_servil_core
end rust_relay
