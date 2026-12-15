import Window
open Aeneas Aeneas.Std Result ControlFlow BlincsVerifyImpl rust_bin.coding
namespace Source.Const

theorem from64 (n : Nat) (h : n < 256) :
    Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from (word n) = ok (.Ok (word n)) := by
  have e := wval (t := .U64) (n := n) (by change _ < 2^64;omega)
  rw [Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from,
    narrow _ (by rw [e];apply small;omega),e]

theorem from32 (n : Nat) (h : n ≤ 8) :
    Usize.Insts.CoreConvertTryFromU32TryFromIntError.try_from (word n) = ok (.Ok (word n)) := by
  have e := wval (t := .U32) (n := n) (by change _ < 2^32;omega)
  rw [Usize.Insts.CoreConvertTryFromU32TryFromIntError.try_from,
    narrow _ (by rw [e];apply small;omega),e]

theorem repeated (k : Nat) (hk : k < 8) :
    (word (k*8) : U64) * 72340172838076673#u64 = ok (word (k*8*72340172838076673) : U64) := by
  have e := wval (t := .U64) (n := k*8) (by change _ < 2^64;omega)
  rw [mulW _ _ (by rw [e,valLit];change _ < 2^64;omega),e,valLit]

theorem packedWord (b k : Nat) (hb : b < 256) (hk : k < 8) :
    (core.num.U64.from_le_bytes (row8 b)) + (word (k*8*72340172838076673) : U64) =
      ok (word (block b k) : U64) := by
  have h : block b k < 2^64 := (eight ⟨b,hb⟩ ⟨k,hk⟩).1
  have e := wval (t := .U64) (n := k*8*72340172838076673) (by change _ < 2^64;omega)
  rw [addW _ _ (by rw [e];exact h),e];rfl

/-- The store always writes eight bytes even when the mask selects none.
    Old contents in the overlap after the live prefix do not matter. -/
theorem deposit (m k : Nat) (hm : m < 2^64) (hk : k < 8) (hp : maskPopcount m 64 = 23)
    (a : A49) (ha : a.val.take (survivors m k).length = (survivors m k).map word) :
    let n := (survivors m k).length;let b := chunk m k;let src := (written b k).to_slice
    ∃ (s : S U8) (f : S U8 → A49), core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice U8)) a ⟨word n,word (n+8)⟩ = ok (s,f) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 s src = ok src ∧
      (f src).val.take (survivors m (k+1)).length = (survivors m (k+1)).map word := by
  intro n b src
  have room : n ≤ 41 := space m k hp hk
  obtain ⟨s,f,e,l,w⟩ := Desktop.Farm.rangeWrite a n 8 (by rw [valLit];omega)
  have eq : src.val.take (listed b).length = placed b k := by
    unfold src;rw [Std.Array.val_to_slice];exact (eight ⟨b,smallByte m k⟩ ⟨k,hk⟩).2
  have len : src.val.length = 8 := by simp [src]
  have x := cnt b
  refine ⟨s,f,e,cp _ _ (l.trans len.symm),?_⟩
  rw [w,Desktop.Farm.placed _ _ _ (by rw [a.property,valLit];omega),nextChunk m k hm hk,
    List.length_append,List.length_map,List.map_append]
  have l0 : (a.val.take n).length = n := by rw [List.length_take,a.property,valLit];omega
  have l1 : (a.val.take n ++ src.val).length = n+8 := by rw [List.length_append,l0,len]
  have stop : n+(listed b).length ≤ (a.val.take n ++ src.val).length := by omega
  rw [List.take_append_of_le_length stop,List.take_add,List.take_left' l0,List.drop_left' l0,
    eq,ha,List.map_map];rfl

theorem store (m k : Nat) (hm : m < 2^64) (hk : k < 8) (hp : maskPopcount m 64 = 23)
    (a : A49) (ha : a.val.take (survivors m k).length = (survivors m k).map word) :
    ∃ a', @wots_mt_unrank_active_loop0.body data (~~~ (word m : U64)) (Fast.spanR k 8) a
        (word (survivors m k).length) = ok (cont (Fast.spanR (k+1) 8,a',word (survivors m (k+1)).length)) ∧
      a'.val.take (survivors m (k+1)).length = (survivors m (k+1)).map word := by
  let b := chunk m k;let n := (survivors m k).length
  have hb : b < 256 := smallByte m k
  have hn : n ≤ 41 := space m k hp hk
  obtain ⟨s,f,e,copy,done⟩ := deposit m k hm hk hp a ha
  have ub := cnt b
  have mul : (word k : Usize) * 8#usize = ok (word (k*8) : Usize) := by
    rw [Desktop.Farm.times _ _ (by omega) (by rw [valLit];omega),valLit]
  have inc : (word n : Usize) + 8#usize = ok (word (n+8) : Usize) := by
    rw [Desktop.Farm.bump _ _ (by rw [valLit];omega),valLit]
  have slide : (word n : Usize) + (word (listed b).length : Usize) =
      ok (word (survivors m (k+1)).length : Usize) := by
    rw [Desktop.Farm.Top.sizePlus _ _ (by omega),nextChunk m k hm hk,List.length_append,List.length_map]
  obtain ⟨z,shift,low⟩ := selectByte m k hk
  refine ⟨_,?_,done⟩
  dsimp only [written] at copy ⊢
  dsimp only [b,n] at inc hb ub slide
  simp only [wots_mt_unrank_active_loop0.body,Fast.next k 8 hk (by decide),mul,shift,low,from64 _ hb,
    core.result.Result.expect,Desktop.Farm.try64 (k*8) (by omega),repeated k hk,BYTE_POS,get8 _ hb,
    packedWord _ _ hb hk,inc,e,copy,count _ hb,from32 _ ub,slide,Std.lift,bind_ok,uncurry_apply_pair]
end Source.Const
#print axioms Source.Const.store
