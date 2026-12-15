import Store
open Aeneas Aeneas.Std Result ControlFlow rust_farms
open SlincsV2EndToEnd SlincsV2Prob Sample Capped
namespace Source.Desktop.Farm.Top
open rust_farms.one_time.build_top_cache.closure.Insts.CoreOpsFunctionFnOnceTupleMut7WotsTileScratchTuple

/-- The low two rows grow together; heap enumeration is not bottom-up. -/
structure Sown (P : Prim Msg) (k p : Seed) (i : Nat) (x : Bank) : Prop where
  size : x.val.length = 32768
  leaves : Run x.val 16384 (i*256) (cells (topNode P k p 0))
  parents : Run x.val 8192 (i*128) (cells (topNode P k p 1))

theorem grow {x y z : Bank} {P : Prim Msg} {k p : Seed} {i : Nat}
    (a : Sown P k p i x) (hi : i < 64)
    (e : y.val = x.val.setSlice! (16384+i*256) (line 256 (fun u => cells (topNode P k p 0) (i*256+u))))
    (d : z.val = y.val.setSlice! (8192+i*128) (line 128 (fun u => cells (topNode P k p 1) (i*128+u)))) :
    Sown P k p (i+1) z := by
  have l := a.size
  have yl : y.val.length = 32768 := by rw [e,List.length_setSlice!,l]
  have low : Run y.val 16384 ((i+1)*256) (cells (topNode P k p 0)) := by
    rw [e,Nat.succ_mul]
    exact Run.join (a.leaves.keep _ _ (by rw [line_len];omega) (by omega)) (run_set _ _ _ _ (by omega))
  have high : Run y.val 8192 (i*128) (cells (topNode P k p 1)) := by
    rw [e];exact a.parents.keep _ _ (by rw [line_len];omega) (by omega)
  constructor
  · rw [d,List.length_setSlice!,yl]
  · rw [d];exact low.keep _ _ (by rw [line_len];omega) (by rw [line_len];omega)
  · rw [d,Nat.succ_mul]
    exact Run.join (high.keep _ _ (by rw [line_len];omega) (by omega)) (run_set _ _ _ _ (by omega))

theorem half : one_time.HOST_WOTS_TILE / 2#usize = ok 128#usize := by
  unfold one_time.HOST_WOTS_TILE;exact size_div _ _ _ (by simp) rfl

theorem writeAt (x : Bank) (y : S Leaf) (off n : Nat) (hx : off+n ≤ x.val.length)
    (len : y.val.length = n) :
    ∃ (s : S Leaf) (f : S Leaf → Bank),
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Leaf) x
        ⟨word off,word (off+n)⟩ = ok (s,f) ∧
      core.slice.Slice.copy_from_slice (Std.Array.Insts.CoreMarkerCopy 16#usize core.marker.CopyU8) s y = ok y ∧
      (f y).val = x.val.setSlice! off y.val := by
  obtain ⟨s,f,e,l,h⟩ := vOpen _ _ _ hx
  exact ⟨s,f,e,copyCells s y (l.trans len.symm),h y⟩

variable {H : Short} {D : Long} [v : VectorOps] [t : TileOps]

theorem plant (seq : Sequential v H) (tiles : Tiles t (packed H D))
    (sk : params.SecretKey) (p : Key) (i : Nat) (hi : i < 64)
    (a x b : Bank) (sc : Tile) (ha : a.val.length = 256) (hb : b.val.length = 128)
    (ready : Space sc) (st : Sown (packed H D) (bytes sk.sk_seed) (bytes p) i x) :
    ∃ a' x' b' sc', call_once_loop.body sk ⟨p⟩ ⟨p⟩ (Fast.spanR i 64) a x b sc =
      ok (cont (Fast.spanR (i+1) 64,a',x',b',sc')) ∧
      a'.val.length = 256 ∧ b'.val.length = 128 ∧ Space sc' ∧
      Sown (packed H D) (bytes sk.sk_seed) (bytes p) (i+1) x' := by
  obtain ⟨sc',z,hz,r',ez⟩ := tiles.upper sc sk p (i*256) a.slice ready (by omega) ha
  have lz : z.val.length = 256 := by rw [ez,line_len]
  have first : z.val = line (2*128) (fun u => cells
      (stage (packed H D) (bytes sk.sk_seed) (bytes p) 2 0 0) (2*(i*128)+u)) := by
    rw [ez,show 2*(i*128) = i*256 by omega];rfl
  obtain ⟨flat,pairs,z',hf,hp,hz',ez'⟩ := parents seq D p (bytes sk.sk_seed) 2 0 0 (i*128) 128
    (by decide) (by decide) (by decide) (by decide) (by omega) z b.slice first hb
  have lz' : z'.val.length = 128 := by rw [ez',line_len]
  obtain ⟨s,f,e,copy,ey⟩ := writeAt x z (16384+i*256) 256 (by rw [st.size];omega) lz
  obtain ⟨s',g,e',copy',ey'⟩ := writeAt (f z) z' (8192+i*128) 128
    (by rw [ey,List.length_setSlice!,st.size];omega) lz'
  refine ⟨⟨z⟩,g z',⟨z'⟩,sc',?_,lz,lz',r',grow (y := f z) st hi (by rw [ey,ez];rfl) (by rw [ey',ez'];rfl)⟩
  have m0 : (word i : Usize) * one_time.HOST_WOTS_TILE = ok (word (i*256) : Usize) := by
    unfold one_time.HOST_WOTS_TILE;rw [times _ _ (by omega) (by rw [valLit];omega),valLit]
  have m1 : (word i : Usize) * 128#usize = ok (word (i*128) : Usize) := by
    rw [times _ _ (by omega) (by rw [valLit];omega),valLit]
  have a0 : (word (16384+i*256) : Usize) + one_time.HOST_WOTS_TILE = ok (word (16384+i*256+256) : Usize) := by
    unfold one_time.HOST_WOTS_TILE;rw [bump _ _ (by rw [valLit];omega),valLit]
  have a1 : (word (8192+i*128) : Usize) + 128#usize = ok (word (8192+i*128+128) : Usize) := by
    rw [bump _ _ (by rw [valLit];omega),valLit]
  have c0 := slot 0 (i*256) (by decide) (by change _ < 16384;omega)
  have c1 := slot 1 (i*128) (by decide) (by change _ < 8192;omega)
  rw [sz (i := 0) (by decide),show (2^(14-0) : Nat) = 16384 by rfl] at c0
  rw [sz (i := 1) (by decide),show (2^(14-1) : Nat) = 8192 by rfl] at c1
  have ctr : params.t_ht_node 2#u8 0#u32 1#u8 (word (i*128)) = ok (word (SlincsV2S1.tHtNode 2 0 1 (i*128))) :=
    htaddr 2 0 1 _ (by decide) (by decide) (by omega)
  have tile : one_time.HOST_WOTS_TILE = 256#usize := by unfold one_time.HOST_WOTS_TILE;rfl
  rw [← tile] at hz
  change engine.HashEngine.compress_many_32_seq ⟨p⟩ pairs (word (SlincsV2S1.tHtNode 2 0 1 (i*128))) b.slice = _ at hz'
  simp only [call_once_loop.body,Fast.next i 64 hi (by decide),m0,half,m1,a0,a1,c0,c1,
    bind_ok,uncurry_apply_pair,try16 (i*256) (by omega),try16 (i*128) (by omega),
    core.result.Result.expect,Std.lift,alloc.vec.Vec.deref_mut,one_time.gen_wots_leaves_tile,hz,
    unwrap,e,copy,hf,hp,empty,yes,ctr,hz',wide (i*128) (by omega),e',copy']
end Source.Desktop.Farm.Top
#print axioms Source.Desktop.Farm.Top.plant
