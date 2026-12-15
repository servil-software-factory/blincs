import Bundles
open Aeneas Aeneas.Std Result ControlFlow
open Source Source.Fast
noncomputable section
namespace rust_wave
variable [library : blincs_verify.Engine]
abbrev Reply := Result (Leaf × WotsVerifyScratch)

def introR (sc : WotsVerifyScratch) (digest : Leaf) (wots_wire : S U8)
    (k : S Leaf → Dst → EP → Reply) : Reply := do
  let (wots_chunks, rem) ← core.slice.Slice.as_chunks 16#usize wots_wire
  let b ← core.slice.Slice.is_empty rem
  massert b
  let i := Slice.len wots_chunks
  massert (i = WOTS_LEN)
  let w_dst ← wots_mt_unrank_active digest
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut sc.endpoints)
  let s1 ←
    core.slice.Slice.copy_from_slice (Array.Insts.CoreMarkerCopy 16#usize
      core.marker.CopyU8) s wots_chunks
  let a := to_slice_mut_back s1
  k wots_chunks w_dst a

def wave1 (sc : WotsVerifyScratch) (pub_th : Key) (layer : U8) (tree : U32) (leaf : U16) (wots_chunks : S Leaf) (w_dst : Dst)
    (k : Lane → Ctrs → Lane → Reply) : Reply := do
  let (a1, a2) ←
    verify_wots_slice_with_loop0 { start := 0#usize, «end» := 6#usize }
      sc.w_a sc.w_ctr layer tree leaf wots_chunks w_dst
  let (a3, a4) ←
    verify_wots_slice_with_loop1 { start := 0#usize, «end» := 9#usize } a1 a2
      layer tree leaf wots_chunks w_dst
  let (a5, a6) ←
    verify_wots_slice_with_loop2 { start := 0#usize, «end» := 7#usize } a3 a4
      layer tree leaf wots_chunks w_dst
  let s2 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice (Array Std.U8 16#usize)))
      a5 { «end» := 22#usize }
  let s3 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64)) a6
      { «end» := 22#usize }
  let (s4, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice (Array Std.U8 16#usize)))
      sc.w_b { «end» := 22#usize }
  let s5 ←
    blake3_servil_core.throughput.TreeHasher.compress_many_at_trunc16 pub_th s2
      s3 s4
  let a7 := index_mut_back s5
  k a5 a6 a7

def wave2 (pub_th : Key) (w_dst : Dst) (a : EP) (a5 : Lane) (a6 : Ctrs) (a7 : Lane)
    (k : Ctrs → Lane → EP → Reply) : Reply := do
  let a8 ←
    verify_wots_slice_with_loop3 { start := 0#usize, «end» := 22#usize } a6
  let s6 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice (Array Std.U8 16#usize)))
      a7 { «end» := 22#usize }
  let s7 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64)) a8
      { «end» := 22#usize }
  let (s8, index_mut_back1) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice (Array Std.U8 16#usize)))
      a5 { «end» := 22#usize }
  let s9 ←
    blake3_servil_core.throughput.TreeHasher.compress_many_at_trunc16 pub_th s6
      s7 s8
  let a9 := index_mut_back1 s9
  let a10 ←
    verify_wots_slice_with_loop4 { start := 0#usize, «end» := 7#usize } a a9
      w_dst
  k a8 a9 a10

def wave3 (pub_th : Key) (layer : U8) (tree : U32) (leaf : U16) (wots_chunks : S Leaf) (w_dst : Dst) (a7 : Lane) (a8 : Ctrs) (a9 : Lane) (a10 : EP)
    (k : Lane → Ctrs → Lane → EP → Reply) : Reply := do
  let a11 ←
    verify_wots_slice_with_loop5 { start := 0#usize, «end» := 15#usize } a8
  let (a12, a13) ←
    verify_wots_slice_with_loop6 { start := 0#usize, «end» := 5#usize } a9
      a11 layer tree leaf wots_chunks w_dst
  let (a14, a15) ←
    verify_wots_slice_with_loop7 { start := 0#usize, «end» := 2#usize } a12
      a13 layer tree leaf wots_chunks w_dst
  let s10 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice (Array Std.U8 16#usize)))
      a14 { «end» := 22#usize }
  let s11 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64)) a15
      { «end» := 22#usize }
  let (s12, index_mut_back2) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice (Array Std.U8 16#usize)))
      a7 { «end» := 22#usize }
  let s13 ←
    blake3_servil_core.throughput.TreeHasher.compress_many_at_trunc16 pub_th
      s10 s11 s12
  let a16 := index_mut_back2 s13
  let a17 ←
    verify_wots_slice_with_loop8 { start := 0#usize, «end» := 9#usize } a10
      a16 w_dst
  let a18 ←
    verify_wots_slice_with_loop9 { start := 0#usize, «end» := 2#usize } a17
      a16 w_dst
  k a14 a15 a16 a18

def wave4 (pub_th : Key) (layer : U8) (tree : U32) (leaf : U16) (wots_chunks : S Leaf) (w_dst : Dst) (a14 : Lane) (a15 : Ctrs) (a16 : Lane) (a18 : EP)
    (k : Lane → Ctrs → Lane → EP → Reply) : Reply := do
  let a19 ←
    verify_wots_slice_with_loop10 { start := 0#usize, «end» := 6#usize } a15
  let (a20, a21) ←
    verify_wots_slice_with_loop11 { start := 0#usize, «end» := 5#usize } a16
      a19
  let (a22, a23) ←
    verify_wots_slice_with_loop12 { start := 0#usize, «end» := 12#usize } a20
      a21 layer tree leaf wots_chunks w_dst
  let s14 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice (Array Std.U8 16#usize)))
      a22 { «end» := 23#usize }
  let s15 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64)) a23
      { «end» := 23#usize }
  let (s16, index_mut_back3) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice (Array Std.U8 16#usize)))
      a14 { «end» := 23#usize }
  let s17 ←
    blake3_servil_core.throughput.TreeHasher.compress_many_at_trunc16 pub_th
      s14 s15 s16
  let a24 := index_mut_back3 s17
  let a25 ←
    verify_wots_slice_with_loop13 { start := 0#usize, «end» := 6#usize } a18
      a24 w_dst
  let a26 ←
    verify_wots_slice_with_loop14 { start := 0#usize, «end» := 5#usize } a25
      a24 w_dst
  let a27 ←
    verify_wots_slice_with_loop15 { start := 0#usize, «end» := 12#usize } a26
      a24 w_dst
  k a22 a23 a24 a27

def finishR (sc : WotsVerifyScratch) (pub_th : Key) (layer : U8) (tree : U32) (leaf : U16) (a22 : Lane) (a23 : Ctrs) (a24 : Lane) (a27 : EP) : Reply := do
  let base0 ← t_wots_quad layer tree leaf 0#u8 0#u8
  let a28 ←
    verify_wots_slice_with_loop16 { start := 0#usize, «end» := 16#usize } a23
      base0
  let s18 ← lift (Array.to_slice a27)
  let s19 ← core.slice.SliceArray.as_flattened s18
  let (blk0, rem0) ← core.slice.Slice.as_chunks 64#usize s19
  let b1 ← core.slice.Slice.is_empty rem0
  massert b1
  let s20 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64)) a28
      { «end» := 16#usize }
  let (s21, to_slice_mut_back1) ← lift (Array.to_slice_mut sc.mid16)
  let s22 ←
    blake3_servil_core.throughput.TreeHasher.compress_many_at_trunc16 pub_th
      blk0 s20 s21
  let base1 ← t_wots_quad layer tree leaf 1#u8 0#u8
  let i1 ← base1 + 1#u64
  let i2 ← base1 + 2#u64
  let i3 ← base1 + 3#u64
  let a29 := to_slice_mut_back1 s22
  let s23 ← lift (Array.to_slice a29)
  let s24 ← core.slice.SliceArray.as_flattened s23
  let (blk4, rem1) ← core.slice.Slice.as_chunks 64#usize s24
  let b2 ← core.slice.Slice.is_empty rem1
  massert b2
  let s25 ← lift (Array.to_slice (Array.make 4#usize [ base1, i1, i2, i3 ]))
  let (s26, to_slice_mut_back2) ← lift (Array.to_slice_mut sc.mid4)
  let s27 ←
    blake3_servil_core.throughput.TreeHasher.compress_many_at_trunc16 pub_th
      blk4 s25 s26
  let a30 := to_slice_mut_back2 s27
  let s28 ← lift (Array.to_slice a30)
  let s29 ← core.slice.SliceArray.as_flattened s28
  let i4 ← t_wots_quad layer tree leaf 2#u8 0#u8
  let a31 ← compress_at_n pub_th s29 i4
  ok (a31,
    {
      endpoints := a27,
      w_a := a24,
      w_b := a22,
      w_ctr := a28,
      mid16 := a29,
      mid4 := a30
    })

/-- Re-association into six contiguous fragments does not change ANY
    operation or borrow return of the extracted function. -/
theorem stitched (sc : WotsVerifyScratch) (p : Key) (l : U8) (t : U32) (u : U16)
    (m : Leaf) (v : S U8) :
    verify_wots_slice_with sc p l t u m v =
      introR sc m v fun w d ep =>
      wave1 sc p l t u w d fun a5 a6 a7 =>
      wave2 p d ep a5 a6 a7 fun a8 a9 a10 =>
      wave3 p l t u w d a7 a8 a9 a10 fun a14 a15 a16 a18 =>
      wave4 p l t u w d a14 a15 a16 a18 (finishR sc p l t u) := by rfl
end rust_wave
#print axioms rust_wave.stitched
