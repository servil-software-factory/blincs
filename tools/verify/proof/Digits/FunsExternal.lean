module
public import Proofmasks.Funs
public import Digits.Types
@[expose] public section
open Aeneas Aeneas.Std
namespace rust_digits
abbrev coding.wots_mt_unrank_masks := rust_proofmasks.coding.wots_mt_unrank_masks

/- IterMut has a backward function. The final read-only take uses the
   Aeneas shared-iterator instance instead; the take field of this mutable
   dictionary is unused. -/
namespace core.iter
structure traits.iterator.Iterator (I : Type u) (T : Type v) where
  next : I → Result (Option T × I × (I → Option T → I))
  enumerate : I → Result (MutEnum.E I × (MutEnum.E I → I))
  take : I → Usize → Result (core.iter.adapters.take.Take I × (core.iter.adapters.take.Take I → I))
@[trait_default] def traits.iterator.Iterator.enumerate.trait_default {I T}
    (_ : traits.iterator.Iterator I T) (s : I) : Result (MutEnum.E I × (MutEnum.E I → I)) :=
  .ok (⟨s,0#usize⟩,fun e => e.iter)
@[trait_default] def traits.iterator.Iterator.take.trait_default {I T}
    (_ : traits.iterator.Iterator I T) (s : I) (n : Usize) :
    Result (core.iter.adapters.take.Take I × (core.iter.adapters.take.Take I → I)) :=
  .ok (⟨s,n⟩,fun e => e.iter)
abbrev adapters.enumerate.IteratorEnumerate.next {I T} (d : traits.iterator.Iterator I T) :=
  MutEnum.next (I := I) (T := T) ⟨d.next,d.enumerate⟩
end core.iter
end rust_digits
