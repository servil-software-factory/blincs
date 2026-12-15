import Tiling
open Aeneas Aeneas.Std Result rust_lanes
open SlincsV2EndToEnd SlincsV2Prob Sample Capped
namespace Source.Desktop.Farm.Chunk
variable (g : Chunk)

/-- A partial write-back for the contiguous prefix of complete endpoints. -/
structure Through (s : Scratch) (n : Nat) : Prop extends g.Begun s where
  pre : Run s.cur.val 0 n (cells g.endpt)

variable {g} {s : Scratch} {n : Nat}

theorem Through.write {b : Bank} (h : g.Through s n) (m : Nat) (hm : n+m ≤ 16384)
    (eq : b.val = s.cur.val.setSlice! n (line m (fun i => cells g.endpt (n+i)))) :
    g.Through {s with cur := b} (n+m) := by
  have len : s.cur.val.length = 16384 := h.room.cur
  refine ⟨⟨⟨h.room.raw,?_,h.room.m0,h.room.m1,h.room.ctr⟩,h.raw⟩,?_⟩
  · change b.val.length = _;rw [eq,List.length_setSlice!,len]
  · change Run b.val _ _ _;rw [eq]
    have l := h.pre.keep n (line m (fun i => cells g.endpt (n+i))) (by rw [line_len];omega) (by omega)
    exact l.join (by rw [Nat.zero_add];exact run_set _ _ _ _ (by omega))

theorem Through.finish (h : g.Through s n) (eq : n = 16384) : g.Ended s := by
  subst n; exact ⟨h.room,h.pre.exact h.room.cur⟩

theorem Begun.slice (h : g.Begun s) (i n : Nat) (hi : i+n ≤ 16384) :
    (s.raw.val.drop i).take n = line n (fun j => cells g.raw (i+j)) := by
  have r := (full 16384 (cells g.raw)).part i n hi
  rw [Nat.zero_add] at r;rw [h.raw];exact r.extract

variable (g) [v : VectorOps]

/-- These two expressions are the guarded computations in the extracted
    function, unfolded only at the final connection point. -/
def before (s : Scratch) (i : Usize) : Result Scratch :=
  if i > 0#usize then do
    let n ← i * params.WOTS_LEN
    let a ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Leaf) s.raw ⟨n⟩
    let c ← params.t_wots_chain (word g.l.val) (word g.t) (word g.start) 0#u8 0#u8
    let d ← lift (core.convert.num.FromU32U8.from params.WOTS_STEPS)
    let (b,f) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice Leaf) s.cur ⟨n⟩
    let z ← engine.HashEngine.compress_chains_16_strided ⟨g.p⟩ a c 4#u32 d b
    ok {s with cur := f z}
  else ok s

def after (s : Scratch) (i : Usize) (w : S U8) : Result (Scratch × S U8) :=
  if i < 256#usize then do
    let n ← i * params.WOTS_LEN
    let r ← U16.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from i
    let t ← core.result.Result.expect core.num.error.TryFromIntError.Insts.CoreFmtDebug r
      (toStr "rel + 1 <= 256")
    let leaf ← (word g.start : U16) + t
    let a ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Leaf) s.raw ⟨n,16384#usize⟩
    let c ← params.t_wots_chain (word g.l.val) (word g.t) leaf 0#u8 0#u8
    let d ← lift (core.convert.num.FromU32U8.from params.WOTS_STEPS)
    let (b,f) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Leaf) s.cur ⟨n,16384#usize⟩
    let z ← engine.HashEngine.compress_chains_16_strided ⟨g.p⟩ a c 4#u32 d b
    ok ({s with cur := f z},w)
  else ok (s,w)

theorem left (law : Strided v g.H) (s : Scratch) (h : g.Begun s) (i : Nat) (hi : i ≤ 256) :
    ∃ y, g.before s (word i) = ok y ∧ g.Through y (i*64) := by
  have wi : (word i : Usize).val = i := wval (small (by omega))
  by_cases yes : 0 < i
  · have a0 : s.raw.val.length = 16384 := h.room.raw
    have c0 : s.cur.val.length = 16384 := h.room.cur
    obtain ⟨a,r,ra⟩ := vTake s.raw (i*64) (by omega)
    obtain ⟨b,f,e,l,w⟩ := vFront s.cur (i*64) (by omega)
    obtain ⟨z,hz,vz⟩ := g.complete law 0 (i*64) (by decide) (by omega) (by omega) a b
      (by rw [ra];simpa only [Nat.zero_mul,List.drop_zero] using h.slice 0 (i*64) (by omega)) l
    have u : g.Through s 0 := ⟨h,Run.zero _ _ _⟩
    refine ⟨{s with cur := f z},?_,?_⟩
    · have cond : (word i : Usize) > 0#usize := by rw [gt_iff_lt,UScalar.lt_equiv,valLit,wi];exact yes
      simp only [before,cond,↓reduceIte,scale i hi,r,g.chainBase,Std.lift,four,e,hz,bind_ok,uncurry_apply_pair]
    · have res := u.write (b := f z) (i*64) (by omega) (by rw [w,vz])
      rw [Nat.zero_add] at res;exact res
  · have : i = 0 := by omega
    subst i;refine ⟨s,?_,h,Run.zero _ _ _⟩
    rw [before,ite_eq_right (by rw [gt_iff_lt,UScalar.lt_equiv,valLit,wi];omega)]

theorem right (law : Strided v g.H) (s : Scratch) (i : Nat) (hi : i ≤ 256) (w : S U8)
    (h : g.Through s (i*64)) : ∃ y, g.after s (word i) w = ok (y,w) ∧ g.Ended y := by
  have wi : (word i : Usize).val = i := wval (small (by omega))
  by_cases lt : i < 256
  · let n := 16384-i*64
    have endEq : i*64+n = 16384 := by omega
    have a0 : s.raw.val.length = 16384 := h.room.raw
    have c0 : s.cur.val.length = 16384 := h.room.cur
    obtain ⟨a,r,ra⟩ := vRead s.raw (i*64) n (by omega)
    obtain ⟨b,f,e,l,wb⟩ := vOpen s.cur (i*64) n (by omega)
    obtain ⟨z,hz,vz⟩ := g.complete law i n lt (by omega) endEq.le a b (ra.trans (h.slice _ _ endEq.le)) l
    have res := h.write (b := f z) n endEq.le (by rw [wb,vz])
    refine ⟨_,?_,res.finish endEq⟩
    rw [endEq,sz (i := 16384) (by decide)] at r e
    have cond : (word i : Usize) < 256#usize := by rw [UScalar.lt_equiv,valLit,wi];exact lt
    simp only [after,cond,↓reduceIte,scale i hi,try16 i (by omega),core.result.Result.expect,g.addOffset i lt,
      r,g.chain0 i lt,Std.lift,four,e,hz,bind_ok,uncurry_apply_pair]
  · refine ⟨s,?_,h.finish (by omega)⟩
    rw [after,ite_eq_right (by rw [UScalar.lt_equiv,valLit,wi];omega)]
end Source.Desktop.Farm.Chunk
#print axioms Source.Desktop.Farm.Chunk.left
#print axioms Source.Desktop.Farm.Chunk.right
