import KeyReturn
import Group

/-! AArch64 blake3-servil-core 0.20 combines the two-chunk result locally.
    Adapt the mixed mutable/shared iterator argument from BLAKE3's `Encode`
    proof to `hasher::le_bytes`. Re-decoding all 32 bytes must recover the
    eight input words. No output-format assumption at the NEON boundary. -/
open Aeneas Aeneas.Std Result ControlFlow rust_office
namespace Source.Hardware.Encoding

abbrev Zip := core.iter.adapters.zip.Zip (core.slice.iter.ChunksExactMut U8) (core.slice.iter.Iter U32)
private def it (out : S U8) (w : Words) (i : Nat) : Zip := ⟨⟨out,4,4*i⟩,⟨w.to_slice,i⟩⟩
private def put (i : Nat) (v : U32) (z : Zip) : Zip :=
  { z with fst := { z.fst with buf := z.fst.buf.setSlice! (4*i) (core.num.U32.to_le_bytes v).val } }

private theorem step (out : S U8) (w : Words) (i : Nat) (hi : i < w.val.length)
    (space : 4*i+4 ≤ out.val.length) (back : Zip → Zip) :
    hasher.le_bytes_loop.body (it out w i) back =
      ok (cont (it out w (i+1),fun z => back (put i w.val[i] z))) := by
  have hw : i < w.to_slice.len.val := by simpa using hi
  let a := (core.num.U32.to_le_bytes (w.to_slice[i]'hw)).to_slice
  have eq : (rust_office.window out (4*i) 4).len = a.len := by
    apply UScalar.eq_of_val_eq
    simp [a,rust_office.window]; omega
  have cp : core.slice.Slice.copy_from_slice core.marker.CopyU8 (rust_office.window out (4*i) 4) a = ok a := by
    simp only [core.slice.Slice.copy_from_slice,eq,↓reduceIte]
  simp only [hasher.le_bytes_loop.body,it,
    rust_office.core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
    core.slice.iter.ChunksExactMut.Insts.CoreIterTraitsIteratorIteratorMutASlice.next,
    space,↓reduceIte,core.slice.iter.IteratorSliceIter.next,hw,↓reduceDIte,bind_ok,
    uncurry_apply_pair,Std.lift,Option.map_some]
  unfold a at cp
  erw [cp,bind_ok,Slice.getElem_Nat_eq w.to_slice i hw]
  simp only [put,Nat.mul_succ,Std.Array.val_to_slice]

private theorem last (out : S U8) (w : Words) (h : out.val.length = 32) (back : Zip → Zip) :
    hasher.le_bytes_loop.body (it out w 8) back = ok (done (back (it out w 8))) := by
  have no : ¬ 4*8+4 ≤ out.val.length := by omega
  simp only [hasher.le_bytes_loop.body,it,
    rust_office.core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
    core.slice.iter.ChunksExactMut.Insts.CoreIterTraitsIteratorIteratorMutASlice.next,
    no,↓reduceIte,bind_ok,uncurry_apply_pair]

private theorem write (s : S U8) (i : Nat) (x : Four) (h : i+4 ≤ s.val.length) :
    (s.setSlice! i x.val).val.drop i = x.val ++ s.val.drop (i+4) := by
  rw [Slice.setSlice!_val,List.setSlice!,x.property,valLit,Nat.min_eq_left (by omega),
      List.take_of_length_le (show x.val.length ≤ 4 by simp),List.append_assoc,
      List.drop_left' (by rw [List.length_take]; omega)]

private theorem suffix (out : S U8) (w : Words) (len : out.val.length = 32)
    (r i : Nat) (h : i+r = 8) (back : Zip → Zip) :
    ∃ z, hasher.le_bytes_loop (it out w i) back = ok (back z) ∧
      z.fst.buf.val.length = 32 ∧ z.fst.buf.val.drop (4*i) =
        (((w.val.drop i).map core.num.U32.to_le_bytes).map Std.Array.val).flatten := by
  induction r generalizing i back with
  | zero =>
    have : i = 8 := by omega
    subst i
    refine ⟨it out w 8,?_,len,?_⟩
    · unfold hasher.le_bytes_loop; rw [loop.eq_1]; simp only [last _ _ len,bind_ok]
    · simp [it,List.drop_eq_nil_of_le (show out.val.length ≤ 4*8 by omega)]
  | succ r ih =>
    have hi : i < w.val.length := by simp; omega
    obtain ⟨z,run,l,post⟩ := ih (i+1) (by omega) (fun e => back (put i w.val[i] e))
    refine ⟨put i w.val[i] z,?_,?_,?_⟩
    · unfold hasher.le_bytes_loop
      rw [loop.eq_1]; simp only [step out w i hi (by omega),bind_ok]; exact run
    · simp [put,l]
    · rw [Nat.mul_succ] at post
      simp only [put,write z.fst.buf (4*i) (core.num.U32.to_le_bytes w.val[i]) (by omega),post,
        List.drop_eq_getElem_cons hi,List.map_cons,List.flatten_cons]

private theorem read_write (x : U32) : core.num.U32.from_le_bytes (core.num.U32.to_le_bytes x) = x := by
  apply UScalar.eq_of_val_eq
  unfold core.num.U32.from_le_bytes UScalar.val
  rw [BitVec.toNat_cast]
  have e : (core.num.U32.to_le_bytes x).val.map U8.bv = x.bv.toLEBytes := by
    simp [core.num.U32.to_le_bytes,Function.comp_def]
  rw [e,BitVec.fromLEBytes_toLEBytes (by decide),BitVec.toNat_cast]

private theorem recover (w : Words) (k : Key)
    (h : k.val = ((w.val.map core.num.U32.to_le_bytes).map Std.Array.val).flatten) : cv k = w := by
  apply arr_eq
  intro i
  have hi : i.val < (w.val.map core.num.U32.to_le_bytes).length := by
    rw [List.length_map,w.property]; exact i.isLt
  apply UScalar.eq_of_val_eq
  have nth := flat_nth (w.val.map core.num.U32.to_le_bytes) i.val hi
  simp only [valLit] at nth
  rw [cv_le,h,nth,List.getElem_map,← fromLE32,read_write]
  rfl

theorem le_bytes (w : Words) : hasher.le_bytes w = ok (key w) := by
  let init := Std.Array.repeat 32#usize 0#u8
  obtain ⟨z,run,l,post⟩ := suffix init.to_slice w (by simp) 8 0 rfl id
  have inv : cv (init.from_slice z.fst.buf) = w := by
    apply recover
    rw [Std.Array.from_slice_val _ _ l]; simpa only [Nat.mul_zero,List.drop_zero] using post
  have result : key w = init.from_slice z.fst.buf := by rw [← inv,key_cv]
  change hasher.le_bytes_loop ⟨⟨init.to_slice,4,0⟩,⟨w.to_slice,0⟩⟩ (fun z => z) = ok z at run
  simp only [hasher.le_bytes,Std.lift,Std.Array.to_slice_mut,core.slice.Slice.chunks_exact_mut,
    valLit,show ¬(4:Nat) = 0 by decide,↓reduceIte,bind_ok,uncurry_apply_pair,
    rust_office.core.iter.traits.iterator.Iterator.zip.trait_default,
    SharedArray.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  unfold init at run
  erw [run,bind_ok,result]

def joined (l r : Key) : Block64 := .from (l.val ++ r.val) (by simp)

/-- The extracted two-chunk parent uses the left CV first, a full block,
    counter zero and the caller's flags. Only the NEON compression is external. -/
theorem parent (g : Gears) (w : Words) (f : U8) (l r : Key) :
    @throughput.aarch64_parent_compress g w f l r =
      (do let v ← g.parent w (joined l r) 64#u8 0#u64 f; ok (key v)) := by
  have flat : core.slice.SliceArray.as_flattened (Std.Array.make 2#usize [l,r]).to_slice =
      ok (joined l r).to_slice := by
    have e : ((Std.Array.make 2#usize [l,r]).to_slice.val.map Std.Array.val).flatten =
        (joined l r).to_slice.val := by simp [joined]
    simp only [core.slice.SliceArray.as_flattened,e,(joined l r).to_slice.property,↓reduceDIte,
      Slice.val_from]
  have coerce (b : Block64) : core.array.TryFromSharedArraySlice.try_from 64#usize b.to_slice =
      ok (.Ok b) := by
    have len : b.to_slice.len = 64#usize := UScalar.eq_of_val_eq (by simp)
    rw [core.array.TryFromSharedArraySlice.try_from,dite_eq_left len]
    simp
  have width : U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from BLOCK_LEN =
      ok (.Ok 64#u8) := by
    unfold U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from BLOCK_LEN
    rw [narrow _ (by decide)]; rfl'
  simp only [throughput.aarch64_parent_compress,Std.lift,bind_ok,flat,coerce,width,
    core.result.Result.unwrap,neon_hybrid.compress_in_place_unrolled,le_bytes]

end Source.Hardware.Encoding
#print axioms Source.Hardware.Encoding.le_bytes
#print axioms Source.Hardware.Encoding.parent
