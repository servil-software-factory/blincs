module
public import Wave.Types
public import BlincsVerify.FunsExternal
public import Active.Funs
@[expose] public section
open Aeneas Aeneas.Std

-- Imported slice/flat/Debug links are the same definitions as in the caller.
def U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from (x : Usize) :=
  core.num.tryFromUScalar .U64 x

namespace rust_wave
abbrev wots_mt_unrank_active := rust_active.wots_mt_unrank_active
namespace blake3_servil_core
abbrev Hash.as_bytes := blincs_verify.blake3_servil_core.Hash.as_bytes
namespace throughput.TreeHasher
variable [B : blincs_verify.Engine]
abbrev compress_at := B.compress
abbrev compress_many_at_trunc16 {n : Usize} := B.many (n := n)
end throughput.TreeHasher
end blake3_servil_core
end rust_wave
