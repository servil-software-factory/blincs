import BothTail
open Aeneas Aeneas.Std Result rust_bin
namespace Source.Const
local instance : rust_bin.Data := data
noncomputable section
open R

abbrev K (T : Type) := T → Reply
abbrev Stage (T : Type) := Nat → T → K T → Reply

def down {T} (f : Stage T) (stop : Nat) : Nat → T → K T → Reply
  | 0, a, k => k a
  | n+1, a, k => f (stop+n+1) a (fun b => down f stop n b k)

def one : Stage Reg := fun x s k => do
  let (a,b,c) ← applyPair x s
  k (a,b,c)

def two : Stage (Reg × Reg) := fun x s k => do
  let (a,b,c) ← applyPair x s.1
  let (d,e,g) ← applyPair x s.2
  k ((a,b,c),(d,e,g))

def three : Stage (Reg × Reg × Reg) := fun x s k => do
  let (a,b,c) ← applyPair x s.1
  let (d,e,g) ← applyPair x s.2.1
  let (h,i,j) ← applyPair x s.2.2
  k ((a,b,c),(d,e,g),(h,i,j))

def flush (r3 : Usize) : K (Reg × Reg × Reg) := fun ((m031,_,pm031),(m119,_,pm119),(m212,_,pm212)) => do
  let i28 ← lift (core.convert.num.FromU64Bool.from (m031 > 0#usize))
  let pm032 ← lift (pm031 ||| i28)
  let i29 ← lift (core.convert.num.FromU64Bool.from (m119 > 0#usize))
  let pm120 ← lift (pm119 ||| i29)
  let i30 ← lift (core.convert.num.FromU64Bool.from (m212 > 0#usize))
  let pm213 ← lift (pm212 ||| i30)
  let a2 ← coding.C15_9
  let i31 ← Array.index_usize a2 r3
  let pm3 ← lift (core.convert.num.FromU64U16.from i31)
  unpack pm032 pm120 pm213 pm3

def circuit (s : Reg) (r1 r2 : U64) (r3 : Usize) :=
  down one 20 11 s fun a =>
  down two 13 7 (a,14#usize,r1,0#u64) fun z =>
  down three 0 13 (z.1,z.2,12#usize,r2,0#u64) (flush r3)

def launch (r0 r1 r2 : U64) (r3 : Usize) : Reply := do
  let a ← coding.BINOM
  let a1 ← Array.index_usize a 63#usize
  let c63 ← Array.index_usize a1 23#usize
  let (r01, m0, pm0) ←
    if r0 >= c63
    then
      do
      let r02 ← r0 - c63
      let pm01 ← 1#u64 <<< 63#i32
      ok (r02, 22#usize, pm01)
    else ok (r0, 23#usize, 0#u64)
  circuit (m0,r01,pm0) r1 r2 r3

def splitRanks (lo hi : U64) : Reply := do
  let i16 ← 1#u64 <<< 57#i32
  let i17 ← i16 - 1#u64
  let r0 ← lift (lo &&& i17)
  let i18 ← lo >>> 57#i32
  let i19 ← hi <<< 7#i32
  let i20 ← lift (i18 ||| i19)
  let i21 ← 1#u64 <<< 35#i32
  let i22 ← i21 - 1#u64
  let r1 ← lift (i20 &&& i22)
  let i23 ← hi >>> 28#i32
  let i24 ← 1#u64 <<< 24#i32
  let i25 ← i24 - 1#u64
  let r2 ← lift (i23 &&& i25)
  let i26 ← hi >>> 52#i32
  let i27 ← lift (i26 &&& 4095#u64)
  let r ← Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from i27
  let r3 ←
    core.result.Result.expect core.num.error.TryFromIntError.Insts.CoreFmtDebug
      r (toStr "12-bit rank")
  launch r0 r1 r2 r3

def input (digest16 : Leaf) : Reply := do
  let i ← Array.index_usize digest16 0#usize
  let i1 ← Array.index_usize digest16 1#usize
  let i2 ← Array.index_usize digest16 2#usize
  let i3 ← Array.index_usize digest16 3#usize
  let i4 ← Array.index_usize digest16 4#usize
  let i5 ← Array.index_usize digest16 5#usize
  let i6 ← Array.index_usize digest16 6#usize
  let i7 ← Array.index_usize digest16 7#usize
  let lo ←
    lift (core.num.U64.from_le_bytes
      (Array.make 8#usize [ i, i1, i2, i3, i4, i5, i6, i7 ]))
  let i8 ← Array.index_usize digest16 8#usize
  let i9 ← Array.index_usize digest16 9#usize
  let i10 ← Array.index_usize digest16 10#usize
  let i11 ← Array.index_usize digest16 11#usize
  let i12 ← Array.index_usize digest16 12#usize
  let i13 ← Array.index_usize digest16 13#usize
  let i14 ← Array.index_usize digest16 14#usize
  let i15 ← Array.index_usize digest16 15#usize
  let hi ←
    lift (core.num.U64.from_le_bytes
      (Array.make 8#usize [ i8, i9, i10, i11, i12, i13, i14, i15 ]))
  splitRanks lo hi
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
/-- Includes all 64 paired calls in their original order, the first bit,
    last-bit fixups, the 4096-entry table, the fast scatter and the shared
    tail. No new assumptions or associativity laws. -/
theorem refold : @rust_bin.coding.wots_mt_unrank_active data = input := by rfl'
end Source.Const
#print axioms Source.Const.refold
