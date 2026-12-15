import Octets
import Masks.Funs
open Aeneas Aeneas.Std Result blincs_masks

/- A checked re-folding, not an alternative implementation. `refold` below is
   by *definitional equality* with the Aeneas translation of the actual unrolled
   Rust. No theorem about any CNS steps is needed for that comparison. Using
   continuations keeps every fallible bind in place, including the shared inverse. -/
namespace Source.Cns
abbrev Masks := U64 × U64 × U64 × U64
abbrev State (t : UScalarTy) := UScalar t × U32 × UScalar t × U64
abbrev W := State .U64
abbrev N := State .U32
abbrev K (T : Type) := T → Result Masks
abbrev Stage (T : Type) := Nat → T → K T → Result Masks

noncomputable section

def down {T} (f : Stage T) (stop : Nat) : Nat → T → K T → Result Masks
  | 0, a, k => k a
  | n+1, a, k => f (stop+n+1) a (fun b => down f stop n b k)

def apply64 (x : Nat) (t : U32) (inv : U64) (s : W) :=
  cns_step_u64 (word x) t inv s.1 s.2.1 s.2.2.1 s.2.2.2
def apply32 (x : Nat) (t : U32) (inv : U32) (s : N) :=
  cns_step_u32 (word x) t inv s.1 s.2.1 s.2.2.1 s.2.2.2

def one : Stage W := fun x a k => do
  let (t,inv) ← odd_inv_u64 (word x)
  let (c,m,r,p) ← apply64 x t inv a
  k (c,m,r,p)

def two : Stage (W × W) := fun x z k => do
  let (t,inv) ← odd_inv_u64 (word x)
  let (a,b,c,d) ← apply64 x t inv z.1
  let (e,f,g,h) ← apply64 x t inv z.2
  k ((a,b,c,d),(e,f,g,h))

def three : Stage (N × N × N) := fun x z k => do
  let (t,inv) ← odd_inv_u32 (word x)
  let (a,b,c,d) ← apply32 x t inv z.1
  let (e,f,g,h) ← apply32 x t inv z.2.1
  let (i,j,l,m) ← apply32 x t inv z.2.2
  k ((a,b,c,d),(e,f,g,h),(i,j,l,m))

def four : Stage (N × N × N × N) := fun x z k => do
  let (t,inv) ← odd_inv_u32 (word x)
  let (a,b,c,d) ← apply32 x t inv z.1
  let (e,f,g,h) ← apply32 x t inv z.2.1
  let (i,j,l,m) ← apply32 x t inv z.2.2.1
  let (n,o,p,q) ← apply32 x t inv z.2.2.2
  k ((a,b,c,d),(e,f,g,h),(i,j,l,m),(n,o,p,q))

def finish : K (N × N × N × N) := fun z => do
  let b0 ← lift (core.convert.num.FromU64Bool.from (z.1.2.1 > 0#u32))
  let a ← lift (z.1.2.2.2 ||| b0)
  let b1 ← lift (core.convert.num.FromU64Bool.from (z.2.1.2.1 > 0#u32))
  let b ← lift (z.2.1.2.2.2 ||| b1)
  let b2 ← lift (core.convert.num.FromU64Bool.from (z.2.2.1.2.1 > 0#u32))
  let c ← lift (z.2.2.1.2.2.2 ||| b2)
  let b3 ← lift (core.convert.num.FromU64Bool.from (z.2.2.2.2.1 > 0#u32))
  let d ← lift (z.2.2.2.2.2.2 ||| b3)
  ok (a,b,c,d)

def shrink (a : W) (k : K N) : Result Masks := do
  let r6 ← U32.Insts.CoreConvertTryFromU64TryFromIntError.try_from a.1
  let c ← core.result.Result.expect blincs_masks.core.num.error.TryFromIntError.Insts.CoreFmtDebug
      r6 (toStr "c0 < 2^25")
  let r7 ← U32.Insts.CoreConvertTryFromU64TryFromIntError.try_from a.2.2.1
  let r ← core.result.Result.expect blincs_masks.core.num.error.TryFromIntError.Insts.CoreFmtDebug
      r7 (toStr "r0 < 2^25")
  k (c,a.2.1,r,a.2.2.2)

def circuit (a b : W) (c d : N) :=
  down one 40 23 a fun s =>
  down two 26 14 (s,b) fun t =>
  shrink t.1 fun v => shrink t.2 fun w =>
  down three 14 12 (v,w,c) fun u =>
  down four 0 14 (u.1,u.2.1,u.2.2,d) finish

def seed (lo hi : U64) : Result Masks := do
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
  let i26 ← lift (i23 &&& i25)
  let r ← U32.Insts.CoreConvertTryFromU64TryFromIntError.try_from i26
  let r2 ← core.result.Result.expect blincs_masks.core.num.error.TryFromIntError.Insts.CoreFmtDebug
      r (toStr "24-bit rank")
  let i27 ← hi >>> 52#i32
  let i28 ← 1#u64 <<< 12#i32
  let i29 ← i28 - 1#u64
  let i30 ← lift (i27 &&& i29)
  let r3 ← U32.Insts.CoreConvertTryFromU64TryFromIntError.try_from i30
  let r31 ← core.result.Result.expect blincs_masks.core.num.error.TryFromIntError.Insts.CoreFmtDebug
      r3 (toStr "12-bit rank")
  let c0 ← INIT_C0
  let c1 ← INIT_C1
  let i31 ← INIT_C2
  let r4 ← U32.Insts.CoreConvertTryFromU64TryFromIntError.try_from i31
  let c2 ← core.result.Result.expect blincs_masks.core.num.error.TryFromIntError.Insts.CoreFmtDebug
      r4 (toStr "C(26,12) < 2^24")
  let i32 ← INIT_C3
  let r5 ← U32.Insts.CoreConvertTryFromU64TryFromIntError.try_from i32
  let c3 ← core.result.Result.expect blincs_masks.core.num.error.TryFromIntError.Insts.CoreFmtDebug
      r5 (toStr "C(14,9) < 2^11")
  circuit (c0,23#u32,r0,0#u64) (c1,14#u32,r1,0#u64)
    (c2,12#u32,r2,0#u64) (c3,9#u32,r31,0#u64)

def load (x : Leaf) : Result Masks := do
  let i ← Array.index_usize x 0#usize
  let i1 ← Array.index_usize x 1#usize
  let i2 ← Array.index_usize x 2#usize
  let i3 ← Array.index_usize x 3#usize
  let i4 ← Array.index_usize x 4#usize
  let i5 ← Array.index_usize x 5#usize
  let i6 ← Array.index_usize x 6#usize
  let i7 ← Array.index_usize x 7#usize
  let lo ← lift (core.num.U64.from_le_bytes (Array.make 8#usize [i,i1,i2,i3,i4,i5,i6,i7]))
  let i8 ← Array.index_usize x 8#usize
  let i9 ← Array.index_usize x 9#usize
  let i10 ← Array.index_usize x 10#usize
  let i11 ← Array.index_usize x 11#usize
  let i12 ← Array.index_usize x 12#usize
  let i13 ← Array.index_usize x 13#usize
  let i14 ← Array.index_usize x 14#usize
  let i15 ← Array.index_usize x 15#usize
  let hi ← lift (core.num.U64.from_le_bytes (Array.make 8#usize [i8,i9,i10,i11,i12,i13,i14,i15]))
  seed lo hi
end
set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem refold : wots_mt_unrank_masks = load := by rfl'
end Source.Cns
#print axioms Source.Cns.refold
