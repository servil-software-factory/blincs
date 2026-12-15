import Quads
open Aeneas Aeneas.Std Result ControlFlow
open Source Source.Desktop.Farm
noncomputable section
namespace rust_lanes
variable [lib : blincs_verify.Engine] [acc : VectorOps]
abbrev Reply := Result (Scratch × rust_farms.Grab × S Leaf)

def endsR (sc : Scratch) (sk : params.SecretKey) (pub_bulk pub_oc : engine.HashEngine)
    (layer : U8) (tree : U32) (leaf_start : U16) (count : Usize) (capture : rust_farms.Grab)
    (leaves_out : S Leaf) (k : Usize → Scratch → rust_farms.Grab → Reply) : Reply := do
  massert (count <= one_time.HOST_WOTS_TILE)
  let i := Slice.len leaves_out
  massert (i = count)
  let n_chains ← count * params.WOTS_LEN
  let (s, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
      (Array Std.U8 16#usize)) sc.raw { «end» := n_chains }
  let s1 ← params.SecretKey.wots_prf_range sk layer tree leaf_start 0#u8 s
  let (sc1, back) ←
    match capture with
    | none =>
      do
      let v := index_mut_back s1
      let s2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
          (Array Std.U8 16#usize)) v { «end» := n_chains }
      let i1 ← params.t_wots_chain layer tree leaf_start 0#u8 0#u8
      let i2 ← lift (core.convert.num.FromU32U8.from params.WOTS_STEPS)
      let (s3, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
          (Array Std.U8 16#usize)) sc.cur { «end» := n_chains }
      let s4 ←
        engine.HashEngine.compress_chains_16_strided pub_bulk s2 i1 4#u32 i2 s3
      let v1 := index_mut_back1 s4
      ok ({ sc with raw := v, cur := v1 }, none)
    | some t =>
      do
      let (rel, digest, sig_out) := t
      let v := index_mut_back s1
      let (sc2, sig_out1) ←
        one_time.active_tile { sc with raw := v } pub_bulk pub_oc layer tree
          leaf_start count n_chains rel digest sig_out
      ok (sc2, some (rel, digest, sig_out1))
  k n_chains sc1 back

def finishR (pub_bulk : engine.HashEngine) (layer : U8) (tree : U32) (leaf_start : U16)
    (count : Usize) (leaves_out : S Leaf) (n_chains : Usize) (sc1 : Scratch) (back : rust_farms.Grab) : Reply := do
  let n0 ← count * 16#usize
  let sc2 ←
    one_time.gen_wots_leaves_tile_loop0 { start := 0#usize, «end» := count }
      sc1 layer tree leaf_start
  let s2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice (Array
      Std.U8 16#usize)) sc2.cur { «end» := n_chains }
  let s3 ← core.slice.SliceArray.as_flattened s2
  let (blk0, rem0) ← core.slice.Slice.as_chunks 64#usize s3
  let b ← core.slice.Slice.is_empty rem0
  massert b
  let s4 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64)
      sc2.ctrs { «end» := n0 }
  let (s5, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
      (Array Std.U8 16#usize)) sc2.mid0 { «end» := n0 }
  let s6 ← engine.HashEngine.compress_many pub_bulk blk0 s4 s5
  let n1 ← count * 4#usize
  let v := index_mut_back1 s6
  let v1 ←
    one_time.gen_wots_leaves_tile_loop1 { start := 0#usize, «end» := count }
      sc2.ctrs layer tree leaf_start
  let s7 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice (Array
      Std.U8 16#usize)) v { «end» := n0 }
  let s8 ← core.slice.SliceArray.as_flattened s7
  let (blk1, rem1) ← core.slice.Slice.as_chunks 64#usize s8
  let b1 ← core.slice.Slice.is_empty rem1
  massert b1
  let s9 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64)
      v1 { «end» := n1 }
  let (s10, index_mut_back2) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
      (Array Std.U8 16#usize)) sc2.mid1 { «end» := n1 }
  let s11 ← engine.HashEngine.compress_many pub_bulk blk1 s9 s10
  let v2 := index_mut_back2 s11
  let v3 ←
    one_time.gen_wots_leaves_tile_loop2 { start := 0#usize, «end» := count }
      v1 layer tree leaf_start
  let s12 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice (Array
      Std.U8 16#usize)) v2 { «end» := n1 }
  let s13 ← core.slice.SliceArray.as_flattened s12
  let (blk2, rem2) ← core.slice.Slice.as_chunks 64#usize s13
  let b2 ← core.slice.Slice.is_empty rem2
  massert b2
  let s14 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64)
      v3 { «end» := count }
  let leaves_out1 ←
    engine.HashEngine.compress_many pub_bulk blk2 s14 leaves_out
  ok ({ sc2 with mid0 := v, mid1 := v2, ctrs := v3 }, back, leaves_out1)

theorem assembled (sc : Scratch) (sk : params.SecretKey) (p q : engine.HashEngine) (l : U8)
    (t : U32) (u : U16) (n : Usize) (x : rust_farms.Grab) (s : S Leaf) :
    one_time.gen_wots_leaves_tile sc sk p q l t u n x s =
    endsR sc sk p q l t u n x s (finishR p l t u n s) := by rfl
end rust_lanes
#print axioms rust_lanes.assembled
