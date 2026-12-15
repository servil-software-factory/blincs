module
public import Cache.Types
@[expose] public section
open Aeneas Aeneas.Std
namespace rust_cache
/- Same mutable-iterator specialization as the selector, including writeback. -/
namespace core.iter
structure traits.iterator.Iterator (I : Type u) (T : Type v) where
  next : I → Result (Option T × I × (I → Option T → I))
  enumerate : I → Result (MutEnum.E I × (MutEnum.E I → I))
@[trait_default] def traits.iterator.Iterator.enumerate.trait_default {I T}
    (_ : traits.iterator.Iterator I T) (s : I) : Result (MutEnum.E I × (MutEnum.E I → I)) :=
  .ok (⟨s,0#usize⟩,fun e => e.iter)
abbrev adapters.enumerate.IteratorEnumerate.next {I T} (d : traits.iterator.Iterator I T) :=
  MutEnum.next (I := I) (T := T) ⟨d.next,d.enumerate⟩
end core.iter
abbrev params.ct_eq_16 := rust_host.params.ct_eq_16
abbrev params.t_ht_node := rust_host.params.t_ht_node
variable [lib : blincs_verify.Engine]
abbrev blake3_servil_core.throughput.TreeHasher.compress_merkle_path_trunc16 := lib.ascend
end rust_cache
