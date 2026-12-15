module
public import Bin.Types
public import Wave.FunsExternal
@[expose] public section
open Aeneas Aeneas.Std

def Usize.Insts.CoreConvertTryFromU32TryFromIntError.try_from (x : U32) :=
  core.num.tryFromUScalar .Usize x
def Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from (x : U64) :=
  core.num.tryFromUScalar .Usize x

/-- Value model of `usize::count_ones` on all machine bits. -/
def bitCount (x : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (if x.testBit n then 1 else 0) + bitCount x n

def core.num.Usize.count_ones (x : Usize) : Result U32 :=
  .ok ⟨BitVec.ofNat 32 (bitCount x.val UScalarTy.Usize.numBits)⟩

namespace rust_bin
/-- Charon's separately evaluated constants. No procedure-valued field. -/
class Data where
  binom : Std.Array (Std.Array U64 24#usize) 64#usize
  tails : Std.Array U16 4096#usize
  scatter : Std.Array (Std.Array U8 8#usize) 256#usize
variable [tables : Data]
abbrev coding.BINOM := Result.ok tables.binom
abbrev coding.C15_9 := Result.ok tables.tails
abbrev coding.BYTE_POS := Result.ok tables.scatter
end rust_bin
