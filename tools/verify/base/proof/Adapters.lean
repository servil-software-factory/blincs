module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std

/- Library links, not postulates. Aeneas has the general checked unsigned conversion,
   but not the Rust symbols for these concrete pairs. `expect` discards its Debug
   dictionary; force failure if the otherwise-unused formatter is ever called. -/
def U16.Insts.CoreConvertTryFromU32TryFromIntError.try_from (x : U32) :=
  core.num.tryFromUScalar .U16 x
def U32.Insts.CoreConvertTryFromU64TryFromIntError.try_from (x : U64) :=
  core.num.tryFromUScalar .U32 x
def U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from (x : Usize) :=
  core.num.tryFromUScalar .U8 x
def core.num.error.TryFromIntError.Insts.CoreFmtDebug.fmt
    (_ : core.num.error.TryFromIntError) (_ : core.fmt.Formatter) :
    Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) := .fail .panic

def core.num.U32.trailing_zeros (x : U32) : Result U32 := .ok ⟨x.bv.ctz⟩

/- The generic Iterator in the current Lean library models shared iterators only.
   Specialization to the translator's `&mut T` case includes both borrow returns.
   Use the standard Aeneas IterMut.next, retain its writeback closure, add a checked
   enumerate counter, and project away only the copy (the enumeration index).
   The two crates select this dictionary only for their mutable selector loops. -/
namespace MutEnum
abbrev E := core.iter.adapters.enumerate.Enumerate
structure Dictionary (I : Type u) (T : Type v) where
  next : I → Result (Option T × I × (I → Option T → I))
  enumerate : I → Result (E I × (E I → I))

@[trait_default] def start {I T} (_ : Dictionary I T) (s : I) : Result (E I × (E I → I)) :=
  .ok (⟨s, 0#usize⟩, fun e => e.iter)

def next {I T} (d : Dictionary I T) (s : E I) :
    Result (Option (Usize × T) × E I × (E I → Option (Usize × T) → E I)) := do
  let (o, it, restore) ← d.next s.iter
  let back := fun (e : E I) (v : Option (Usize × T)) =>
    {e with iter := restore e.iter (v.map Prod.snd)}
  match o with
  | none => .ok (none, {s with iter := it}, back)
  | some x =>
    let k ← s.count + 1#usize
    .ok (some (s.count, x), ⟨it, k⟩, back)
end MutEnum
