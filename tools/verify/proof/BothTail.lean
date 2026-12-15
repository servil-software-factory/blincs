import TwoBits
open Aeneas Aeneas.Std Result
open Source.Fast
namespace Source.Const
noncomputable section
abbrev Reply := Result Dst
open rust_active in
def shared (pm1 pm2 pm3 : U64) (n1 : Usize) (src : S U8) : Reply := do
  let a2 := Array.repeat 28#usize 0#u8
  let a3 := Array.repeat 16#usize 0#u8
  let b1 := Array.repeat 15#usize 0#u8
  let b2 := Array.repeat 13#usize 0#u8
  let b3 := Array.repeat 10#usize 0#u8
  let b4 := Array.repeat 7#usize 0#u8
  let s ← lift src
  let i ← core.slice.Slice.iter s
  let e ←
    core.iter.traits.iterator.Iterator.enumerate.trait_default
      (core.iter.traits.iterator.IteratorSliceIter Std.U8) i
  let iter ←
    core.iter.traits.iterator.Iterator.take.trait_default
      (core.iter.traits.iterator.IteratorEnumerate
      (core.iter.traits.iterator.IteratorSliceIter Std.U8)) e 41#usize
  let (a21, b11, p1) ←
    wots_mt_unrank_active_loop1 iter pm1 a2 b1 0#usize 0#usize
  let s1 ← lift (Array.to_slice a21)
  let i1 ← core.slice.Slice.iter s1
  let e1 ←
    core.iter.traits.iterator.Iterator.enumerate.trait_default
      (core.iter.traits.iterator.IteratorSliceIter Std.U8) i1
  let iter1 ←
    core.iter.traits.iterator.Iterator.take.trait_default
      (core.iter.traits.iterator.IteratorEnumerate
      (core.iter.traits.iterator.IteratorSliceIter Std.U8)) e1 27#usize
  let (a31, b21, p2) ←
    wots_mt_unrank_active_loop2 iter1 pm2 a3 b2 0#usize 0#usize
  let s2 ← lift (Array.to_slice a31)
  let i2 ← core.slice.Slice.iter s2
  let e2 ←
    core.iter.traits.iterator.Iterator.enumerate.trait_default
      (core.iter.traits.iterator.IteratorSliceIter Std.U8) i2
  let iter2 ←
    core.iter.traits.iterator.Iterator.take.trait_default
      (core.iter.traits.iterator.IteratorEnumerate
      (core.iter.traits.iterator.IteratorSliceIter Std.U8)) e2 15#usize
  let (b31, b41, p3, p4) ←
    wots_mt_unrank_active_loop3 iter2 pm3 b3 b4 0#usize 0#usize
  massert (n1 = 41#usize)
  massert (p1 = 14#usize)
  massert (p2 = 12#usize)
  massert (p3 = 9#usize)
  massert (p4 = 6#usize)
  let active := Array.repeat 41#usize 0#u8
  let (s3, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) active
      { start := 0#usize, «end» := 6#usize }
  let s4 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) b41
      { «end» := 6#usize }
  let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
  let active1 := index_mut_back s5
  let (s6, index_mut_back1) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) active1
      { start := 6#usize, «end» := 15#usize }
  let s7 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) b31
      { «end» := 9#usize }
  let s8 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s6 s7
  let active2 := index_mut_back1 s8
  let (s9, index_mut_back2) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) active2
      { start := 15#usize, «end» := 27#usize }
  let s10 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) b21
      { «end» := 12#usize }
  let s11 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s9 s10
  let active3 := index_mut_back2 s11
  let (s12, index_mut_back3) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) active3
      { start := 27#usize, «end» := 41#usize }
  let s13 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) b11
      { «end» := 14#usize }
  let s14 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s12 s13
  ok (index_mut_back3 s14)

open rust_active in
def standard (digest16 : Leaf) : Reply := do
  let (pm0, pm1, pm2, pm3) ← wots_mt_unrank_masks digest16
  let a1 := Array.repeat 42#usize 0#u8
  let (a11, n1) ←
    wots_mt_unrank_active_loop0 { start := 0#usize, «end» := 64#usize } pm0
      a1 0#usize
  shared pm1 pm2 pm3 n1 a11.to_slice

theorem standalone : rust_active.wots_mt_unrank_active = standard := by rfl'

local instance : rust_bin.Data := data
open rust_bin in
def unpack (pm032 pm120 pm213 pm3 : U64) : Reply := do
  let a11 := Array.repeat 49#usize 0#u8
  let inv0 ← lift (~~~ pm032)
  let (a12, n1) ←
    coding.wots_mt_unrank_active_loop0 { start := 0#usize, «end» := 8#usize }
      a11 0#usize inv0
  shared pm120 pm213 pm3 n1 a12.to_slice
end
end Source.Const
#print axioms Source.Const.standalone
