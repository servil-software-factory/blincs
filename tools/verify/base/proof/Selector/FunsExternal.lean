module
public import Adapters
public import Selector.Types
@[expose] public section
open Aeneas Aeneas.Std
namespace selector.core.iter
structure traits.iterator.Iterator (I : Type u) (T : Type v) where
  next : I → Result (Option T × I × (I → Option T → I))
  enumerate : I → Result (MutEnum.E I × (MutEnum.E I → I))
@[trait_default] def traits.iterator.Iterator.enumerate.trait_default {I T}
    (_ : traits.iterator.Iterator I T) (s : I) : Result (MutEnum.E I × (MutEnum.E I → I)) :=
  .ok (⟨s, 0#usize⟩, fun e => e.iter)
abbrev adapters.enumerate.IteratorEnumerate.next {I T} (d : traits.iterator.Iterator I T) :=
  MutEnum.next (I := I) (T := T) ⟨d.next, d.enumerate⟩
end selector.core.iter
