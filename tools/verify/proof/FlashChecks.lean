import FlashIndex

/-! The top authentication field has 14 nodes. Its lower seven come
    from the selected 128-leaf subtree; the remaining seven come from
    Flash. State which ones are released, even for arbitrary worker replies. -/
open Aeneas Aeneas.Std Result rust_restore
namespace Source.Compact

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

abbrev LowerPath := Std.Array Leaf 7#usize

theorem low_window (out : Signature) (low : LowerPath) :
    ∃ s back flat,
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice U8)) out ⟨6432#usize,6544#usize⟩ = ok (s,back) ∧
      core.slice.SliceArray.as_flattened low.to_slice = ok flat ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 s flat = ok flat ∧
      (back flat).val.take (offset 7) = out.val.take 6432 ++ (low.val.map Std.Array.val).flatten := by
  obtain ⟨s,f,view,len,store⟩ := write out 6432#usize 6544#usize (by decide) (by decide)
  have n : (low.to_slice.val.map Std.Array.val).flatten.length = 112 := by rw [flat_len];simp
  have bound : (low.to_slice.val.map Std.Array.val).flatten.length ≤ Usize.max := by
    have := size32; rw [UScalarTy.Usize_numBits_eq] at this
    rw [n,Usize.max_def,Usize.numBits_eq];omega
  let flat := Slice.from _ bound
  have bytes : flat.val = (low.val.map Std.Array.val).flatten := by simp [flat]
  have l : flat.val.length = 112 := by rw [bytes,flat_len];simp
  refine ⟨s,f,flat,view,?_,cp _ _ (by rw [len,l];rfl),?_⟩
  · rw [core.slice.SliceArray.as_flattened,dite_eq_left bound]
  · rw [store,valLit,Desktop.Farm.placed _ _ _ (by rw [l,out.property];decide),bytes]
    apply List.take_left'
    rw [List.length_append,List.length_take,← bytes,l,out.property];rfl

theorem upper_start :
    release.params.WIRE_L2_AUTH_OFF = ok 6432#usize ∧
    Usize.wrapping_mul 7#usize 16#usize = 112#usize ∧
    Usize.wrapping_add 6432#usize 112#usize = 6544#usize ∧
    (⟨7#usize,14#usize⟩ : Fast.Rng) = Fast.spanR 7 14 := by
  refine ⟨?_,ok_injective ((Profile.Keeps.mul ..).ret (size_mul _ _ _ rfl)),
    ok_injective ((Profile.Keeps.add ..).ret (size_add _ _ _ rfl)),?_⟩
  · rw [show release.params.WIRE_L2_AUTH_OFF = rust_host.params.WIRE_L2_AUTH_OFF by rfl']
    exact Desktop.vc_l2_auth
  · rw [Fast.spanR,sz (i := 7) (by decide),sz (i := 14) (by decide)]

theorem quotient (x : Key) :
    Usize.wrapping_shr (word (leaf x)) (UScalar.cast .U32 7#usize) = word (leaf x / 128) := by
  have q := (bucket (word (leaf x))).2
  rw [wval (small (by have := leaf_lt x;omega))] at q
  exact ok_injective q

variable [lib : blincs_verify.Engine] [ops : Workers]

/-- C1, C2 at the selector's block, C3 from that block to the stored
    root, and the entire 224-byte layer-2 authentication field, in order.
    The relation does not certify the lower subtree worker or cache origin. -/
def Auth (s : Handle) (fetch : Usize → Result Leaf) (x : Key) (y : Signature) : Prop :=
  fetch 1#usize = ok s.pk.root ∧
  ∃ (input : Leaf) (wots : S U8) (sub : Leaf) (lo : LowerPath) (written : S U8) (hi : List Leaf),
    ops.subtree 7#usize s.sk ⟨s.pk.p⟩ 2#u8 0#u32 (word (leaf x / 128 * 128))
      (word (leaf x % 128)) input wots = ok ((sub,lo),written) ∧
    fetch (word (128 + leaf x / 128)) = ok sub ∧
    Path fetch s.pk.p 7 (leaf x / 128) sub hi s.pk.root ∧ hi.length = 7 ∧
    y.val.drop 6432 = ((lo.val ++ hi).map Std.Array.val).flatten

theorem checks {F : Type} (d : Reader F) (s : Handle) (r x : Key) (read : F) (start y : Signature)
    (run : release.compact.CompactSignet.sign_once d s r x read start = ok y) :
    Auth s (d.call read) x y := by
  simp only [release.compact.CompactSignet.sign_once,release.params.PublicKey.impl.root,compare16,
    release.params.PublicKey.engine,keyed,selector,coordinates,Std.lift,bind_ok,
    target,wide,sub_leaves,mask,split_leaf x,release.params.COMPACT_CACHE_MIN_H,
    release.params.H_L2,release.params.N,quotient,upper_start] at run
  simp only [Guards.finishes,Prod.exists,uncurry_apply_pair,ok.injEq,decide_eq_true_iff] at run
  obtain ⟨c1,root,_,guard1,run⟩ := run
  have h1 : c1 = s.pk.root := (massert_ok _).mp guard1
  -- Expose the actual replies up to the final subtree call. No conditions
  -- on successful FORS or L0/L1 computations are needed for the guards.
  obtain ⟨_,_,_, _,_, v0,_,_, run⟩ := run                  -- salt, FORS
  obtain ⟨_,_, _,_, _,_, _,_, _,_,_, v1,_,_,_, run⟩ := run -- L0 subtree
  obtain ⟨_,_, _,_,_, _,_, _,_, run⟩ := run               -- L0 path
  obtain ⟨_,_, _,_, _,_, _,_,_, input,_,_,_, run⟩ := run  -- L1 subtree
  obtain ⟨_,_, _,_,_, _,_, _,_, run⟩ := run               -- L1 path
  obtain ⟨_,_, wots,back,_, sub,lo,written,call,run⟩ := run
  obtain ⟨c2,hit,_,guard2,run⟩ := run
  have h2 : sub = c2 := (massert_ok _).mp guard2
  obtain ⟨a,f,flat,view,flatten,copy,writes⟩ := low_window (back written) lo
  obtain ⟨a',g,hg,_,hf,_,hc,_,c3,steps,_,guard3,rfl⟩ := run
  have h3 : c3 = s.pk.root := (massert_ok _).mp guard3
  rw [view] at hg; cases ok_injective hg
  rw [flatten] at hf; cases ok_injective hf
  rw [copy] at hc; cases ok_injective hc
  rw [h3] at steps
  have idx : leaf x / 128 < 2^7 := by have := leaf_lt x;omega
  obtain ⟨hi,trail,wire⟩ := path 7 7 _ rfl idx steps
  refine ⟨by rw [root,h1],input,wots,sub,lo,written,hi,call,by rw [hit,← h2],trail,trail.length,?_⟩
  rw [wire,writes,List.map_append,List.flatten_append,List.append_assoc,
    List.drop_left' (by rw [List.length_take,(back written).property];rfl)]

end Source.Compact
#print axioms Source.Compact.low_window
#print axioms Source.Compact.checks
