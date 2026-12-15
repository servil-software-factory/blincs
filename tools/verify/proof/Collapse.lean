import TileParts
open Aeneas Aeneas.Std Result rust_lanes
open SlincsV2EndToEnd SlincsV2Prob Sample Capped
namespace Source.Desktop.Farm.Chunk

variable (g : Chunk) [B : blincs_verify.Engine]

/-- Each of the three 4:1 SIMD compressions is smaller than the previous,
    but operates on the same 256 trees in exactly the same order. -/
theorem quad_call (zip : Zipped B g.H) (x : Bank) (cs : Counters) (out : S Leaf)
    (h m : Nat) (hh : h < 3) (hm : 0 < m) (hm' : m ≤ 16) (f : Nat → Node)
    (hx : x.val = line (4*(256*m)) (cells f)) (hc : g.Stored h m 256 cs)
    (l : out.val.length = 256*m) :
    ∃ (s : S Leaf) (b : S U8) (a : S Block64) (t : S U64) (z : S Leaf),
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Leaf) x ⟨word (4*(256*m))⟩ = ok s ∧
      core.slice.SliceArray.as_flattened s = ok b ∧
      core.slice.Slice.as_chunks 64#usize b = ok (a,Slice.new U8) ∧
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice U64) cs ⟨word (256*m)⟩ = ok t ∧
      engine.HashEngine.compress_many ⟨g.p⟩ a t out = ok z ∧
      z.val = line (256*m) (cells (g.reduce h m f)) := by
  obtain ⟨s,read,sx⟩ := vTake x (4*(256*m)) (by rw [hx,line_len])
  have live : s.val = line (4*(256*m)) (cells f) := by
    rw [sx,List.take_of_length_le (by rw [hx,line_len]),hx]
  obtain ⟨b,a,flat,chunks,ex⟩ := view4 s _ _ (by omega) live
  obtain ⟨t,ct,tx⟩ := vTake cs (256*m) (by rw [hc.size];omega)
  have tc : t.val = line (256*m) (fun j => word (g.ctrGrid h m j)) := by
    rw [tx,(rows (m := 256) (f := g.ct h) hm hc.has).first];rfl
  have room (i : Nat) (hi : i < 256*m) : g.ctrGrid h m i < 2^58 :=
    g.bound _ h _ ((Nat.div_lt_iff_lt_mul hm).mpr hi) hh (lt_of_lt_of_le (Nat.mod_lt _ hm) hm')
  obtain ⟨z,call,ez⟩ := applyMany zip g.p a t out _ _ _ (.inr rfl) ex tc l (by omega) (by omega) room
  refine ⟨s,b,a,t,z,read,flat,chunks,ct,call,?_⟩
  rw [ez]; apply line_eq;intro j _;simp only [cells,g.quad_value]

omit B in
theorem tailSlots (c : Counters) (len : c.val.length = 4096) (r : Run c.val 0 256 (fun i => g.ct 2 i 0)) :
    g.Stored 2 1 256 c := by
  refine ⟨len,?_⟩
  intro i hi j hj
  have : j = 0 := by omega
  subst j;simpa only [Nat.mul_one,Nat.add_zero,Nat.zero_add] using r i hi

omit B in
theorem replaceAll {x : Bank} {f : S Leaf → Bank} {n : Nat} (len : x.val.length = n)
    (back : ∀ y, (f y).val = x.val.setSlice! 0 y.val) (s : S Leaf) (l : s.val.length = n) :
    (f s).val = s.val := by
  rw [back,placed _ _ _ (by omega),List.take_zero,List.nil_append,List.drop_eq_nil_of_le (by omega),List.append_nil]

theorem finish (zip : Zipped B g.H) (s : Scratch) (hs : g.Ended s) (out : S Leaf)
    (l : out.val.length = 256) (z : rust_farms.Grab) :
    ∃ y result, finishR ⟨g.p⟩ (word g.l.val) (word g.t) (word g.start) 256#usize out 16384#usize s z =
      ok (y,z,result) ∧ Space (saveTile y) ∧
      result.val = line 256 (fun i => cells (tileLeaf g.P g.k (bytes g.p) g.l g.t) (g.start+i)) := by
  have len0 : s.mid0.val.length = 4096 := hs.room.m0
  have len1 : s.mid1.val.length = 1024 := hs.room.m1
  obtain ⟨c0,e0,r0⟩ := g.pass0 s hs.room.ctr
  obtain ⟨c1,e1,r1⟩ := g.pass1 c0 r0.size
  obtain ⟨c2,e2,l2,r⟩ := g.pass2 c1 r1.size
  obtain ⟨a0,f0,v0,k0,w0⟩ := vFront s.mid0 4096 len0.ge
  obtain ⟨a1,f1,v1,k1,w1⟩ := vFront s.mid1 1024 len1.ge
  obtain ⟨u0,b0,d0,t0,y0,i0,j0,p0,m0,call0,q0⟩ := g.quad_call zip s.cur c0 a0 0 16
    (by decide) (by decide) (by decide) g.endpt hs.cur r0 k0
  have full0 := replaceAll len0 w0 y0 (by rw [q0,line_len])
  obtain ⟨u1,b1,d1,t1,y1,i1,j1,p1,m1,call1,q1⟩ := g.quad_call zip (f0 y0) c1 a1 1 4
    (by decide) (by decide) (by decide) g.q16 (by rw [full0,q0];rfl) r1 k1
  have full1 := replaceAll len1 w1 y1 (by rw [q1,line_len])
  obtain ⟨u2,b2,d2,t2,result,i2,j2,p2,m2,call2,q2⟩ := g.quad_call zip (f1 y1) c2 out 2 1
    (by decide) (by decide) (by decide) g.q4 (by rw [full1,q1];rfl) (g.tailSlots c2 l2 r) l
  let y := {s with mid0 := f0 y0,mid1 := f1 y1,ctrs := c2}
  refine ⟨y,result,?_,⟨hs.room.raw,hs.room.cur,?_,?_,l2⟩,?_⟩
  · have mul0 := size_mul 256#usize 16#usize 4096#usize rfl
    have mul1 := size_mul 256#usize 4#usize 1024#usize rfl
    simp only [Nat.reduceMul,sz (i := 16384) (by decide),sz (i := 4096) (by decide),
      sz (i := 1024) (by decide),sz (i := 256) (by decide)] at i0 i1 i2 m0 m1 m2 v0 v1
    simp only [finishR,mul0,mul1,e0,e1,e2,i0,i1,i2,j0,j1,j2,p0,p1,p2,empty,yes,m0,m1,m2,
      v0,v1,call0,call1,call2,bind_ok,uncurry_apply_pair,y]
  · change (f0 y0).val.length = 4096;rw [full0,q0,line_len]
  · change (f1 y1).val.length = 1024;rw [full1,q1,line_len]
  · rw [q2];apply line_eq;intro i hi;exact congrArg (buffer (n := 16#usize)) (g.final i hi)
end Source.Desktop.Farm.Chunk
#print axioms Source.Desktop.Farm.Chunk.finish
