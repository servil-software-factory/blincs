import RestoreWrap
import Cached
import Span

/-! The seven upper siblings of the compact layer-2 authentication path.
    Work with actual slot numbers and byte offsets, not an oracle for a
    completed path. A hash service can fail or compute a wrong digest. -/
open Aeneas Aeneas.Std Result ControlFlow rust_restore SlincsV2S1
namespace Source.Compact
open Desktop.Lookup

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

theorem heap_slot (h i : Nat) (hh : h ≤ 14) (hi : i < 2^(14-h)) :
    release.params.top_heap_slot (word h) (word i) = ok (word (2^(14-h) + i)) := by
  apply (slot _ _).ret
  have same : params.top_heap_slot = rust_cache.params.top_heap_slot := by rfl'
  rw [same]; exact top_heap_slot_ok h i hh hi

/-- Order depends on the child index *before* shifting it to the parent. -/
def children (i : Nat) (cur sib : Leaf) := if i % 2 = 0 then pair cur sib else pair sib cur

private theorem order (i : Nat) (hi : i < 2^14) (cur other : Leaf) (tmp : Key) :
    release.one_time.pack_merkle_pair tmp cur other ((word i : Usize) &&& 1#usize) =
      ok (children i cur other) := by
  have eq : release.one_time.pack_merkle_pair = blincs.release.one_time.pack_merkle_pair := by rfl'
  have bit : ((word i : Usize) &&& 1#usize).val = i % 2 := by
    have h : ((word i : Usize) &&& 1#usize).val = (word i : Usize).val % 2 :=
      Nat.and_two_pow_sub_one_eq_mod _ 1
    rw [h,wval (small (by omega))]
  rw [eq,Profile.Root.pair_host,bit,Nat.mod_mod]; rfl

private theorem address (h i : Nat) (hh : h ≤ 14) (hi : i < 2^14) :
    release.params.t_ht_node 2#u8 0#u32 (word h) (word i) = ok (word (tHtNode 2 0 h i)) := by
  apply (Profile.Host.node ..).ret
  rw [Desktop.t_ht_node_eq]
  have h8 : (word h : U8).val = h := wval (by change h < 2^8; omega)
  have i16 : (word i : U16).val = i := wval (by change i < 2^16; omega)
  have ok := (Addresses.ht 2#u8 0#u32 (word h) (word i) (by simp) (by simp)
    (by rw [h8]; omega) (by rwa [i16])).1
  rw [h8,i16,valLit,valLit] at ok
  exact ok

def offset (h : Nat) := 6432 + h * 16

private theorem plus {x y : Usize} {n : Nat} (h : x.val + y.val = n) (fit : n < 2^32) :
    x.wrapping_add y = word n := by
  have e := (Profile.Keeps.add x y).ret (addW x y (small (h.symm ▸ fit)))
  rw [h] at e; exact ok_injective e

private theorem times (h : Nat) (fit : h ≤ 14) :
    Usize.wrapping_mul (word h) 16#usize = word (h*16) := by
  have a : (word h : Usize).val = h := wval (small (by omega))
  have e := (Profile.Keeps.mul (word h) 16#usize).ret
    (mulW _ _ (small (by rw [a,valLit];omega)))
  rw [a,valLit] at e; exact ok_injective e

private theorem edge (h : Nat) (fit : h ≤ 14) :
    Usize.wrapping_add 6432#usize (word (h*16)) = word (offset h) :=
  plus (by rw [valLit,wval (small (by omega))];rfl) (by unfold offset;omega)

/-- The sibling written at height h occupies precisely the next 16
    bytes. No assumption about stale contents of the output array. -/
theorem window (out : Signature) (h : Nat) (hh : h < 14) :
    ∃ s back,
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice U8)) out ⟨word (offset h),word (offset (h+1))⟩ = ok (s,back) ∧
      s.val.length = 16 ∧ ∀ a : Leaf,
        (back a.to_slice).val.take (offset (h+1)) = out.val.take (offset h) ++ a.val := by
  have a : (word (offset h) : Usize).val = offset h := wval (small (by unfold offset;omega))
  have b : (word (offset (h+1)) : Usize).val = offset (h+1) := wval (small (by unfold offset;omega))
  have inc : offset (h+1) = offset h + 16 := by unfold offset;omega
  have ample : offset h + 16 ≤ out.val.length := by rw [out.property,valLit];unfold offset;omega
  obtain ⟨s,f,view,len,store⟩ := write out (word (offset h)) (word (offset (h+1)))
    (by rw [a,b,inc];omega) (by rw [b,inc,valLit];unfold offset;omega)
  refine ⟨s,f,view,by rw [len,a,b,inc];omega,?_⟩
  intro other
  have l : other.val.length = 16 := other.property
  rw [store,a,Std.Array.val_to_slice,Desktop.Farm.placed _ _ _ (by omega),inc]
  apply List.take_left'
  rw [List.length_append,List.length_take,l];omega

variable [lib : blincs_verify.Engine]

theorem compress (p : Key) (s : S U8) (t : U64) :
    release.engine.HashEngine.compress_at_n ⟨p⟩ s t = Std.bind (lib.compress p s t) (fun x => ok (low16 x)) := by
  have carry (x : Key) : (Std.Array.repeat 16#usize 0#u8).from_slice (part x.to_slice 0 16) = low16 x := by
    apply restore; simp [low16]
  simp (disch := simp) only [release.engine.HashEngine.compress_at_n,release.engine.HashEngine.compress_at,
    blake3_servil_core.throughput.TreeHasher.compress_at,blake3_servil_core.Hash.as_bytes,
    blincs_verify.blake3_servil_core.Hash.as_bytes,Std.bind_assoc,Std.lift,bind_ok,
    Std.Array.to_slice_mut,uncurry_apply_pair,release.params.N,leftA,cp,valLit,carry]

/-- The argument to the cache reader, order of the two children, tweak,
    and destination are all fixed *before* interpreting the worker replies. -/
theorem step (p : Key) (out : Signature) (cur : Leaf)
    (h i : Nat) (hh : h < 14) (hi : i < 2^(14-h)) :
    ∃ put : Leaf → Signature,
      (∀ a, (put a).val.take (offset (h+1)) = out.val.take (offset h) ++ a.val) ∧
      ∀ {F : Type} (d : Reader F) (read : F),
        release.compact.CompactSignet.sign_once_loop.body d 6432#usize read ⟨p⟩
        (Fast.spanR h 14) out cur (word i) = (do
          let a ← d.call read (word (2^(14-h) + sib i))
          let digest ← lib.compress p (children i cur a).to_slice (word (tHtNode 2 0 (h+1) (i/2)))
          ok (cont (Fast.spanR (h+1) 14,put a,low16 digest,word (i/2)))) := by
  have hi14 : i < 2^14 := lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) (by omega))
  have hs : sib i < 2^(14-h) := by
    rw [show 14-h = 13-h+1 by omega] at hi ⊢; exact sib_lt hi
  have height : Usize.wrapping_add (word h) 1#usize = word (h+1) :=
    plus (by rw [valLit,wval (small (by omega))]) (by omega)
  have halve : Usize.wrapping_shr (word i) (IScalar.hcast .U32 1#i32) = word (i/2) := by
    have shift : (word i : Usize) >>> 1#i32 = ok (word (i/2) : Usize) := by
      rw [shri _ _ (by decide) (by cases System.Platform.numBits_eq <;> simp [*]),
        wval (small (by omega)),Nat.shiftRight_eq_div_pow]; rfl
    exact ok_injective ((Profile.Keeps.shri ..).ret shift)
  have level : core.num.tryFromUScalar .U8 (word (h+1) : Usize) = ok (.Ok (word (h+1))) := by
    have l := wval (t := .Usize) (n := h+1) (small (by omega))
    rw [narrow _ (by rw [l];change h+1 < 2^8;omega),l]
  have parent : core.num.tryFromUScalar .U16 (word (i/2) : Usize) = ok (.Ok (word (i/2))) := by
    have l := wval (t := .Usize) (n := i/2) (small (by omega))
    rw [narrow _ (by rw [l];change i/2 < 2^16;omega),l]
  obtain ⟨s,f,view,len,put⟩ := window out h hh
  refine ⟨fun a => f a.to_slice,put,?_⟩
  intro F d read
  have copy (a : Leaf) := cp s a.to_slice (by simp [len])
  simp only [release.compact.CompactSignet.sign_once_loop.body,Fast.next _ _ hh (by decide),
    bind_ok,uncurry_apply_pair,Std.lift,sibling i (by omega),heap_slot h _ hh.le hs,
    release.params.N,times h hh.le,height,times (h+1) hh,edge h hh.le,edge (h+1) hh,view,
    copy,order i hi14,halve,U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from,
    U16.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from,level,parent,core.result.Result.expect,
    address (h+1) (i/2) hh (by omega),compress,Std.bind_assoc]

end Source.Compact
#print axioms Source.Compact.heap_slot
#print axioms Source.Compact.window
#print axioms Source.Compact.compress
#print axioms Source.Compact.step
