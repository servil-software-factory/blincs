import Swings
open Aeneas Aeneas.Std Result ControlFlow rust_farms
open SlincsV2EndToEnd SlincsV2S1 SlincsV2Prob Sample Capped
namespace Source.Desktop.Farm.Plot
open rust_farms.few_time.fors_sign_host.closure.Insts.CoreOpsFunctionFnOnceTupleMut11ForsTreeScratchTuple

variable (g : Plot)

def Started (a : RootRow) (u : Nat) := ∀ i, i < u → Run a.val (i*128) 128 (cells (g.tree i 4))

theorem save (i : Nat) (hi : i < 16) (x : RootRow) (hx : g.Started x i)
    (b : Small) (r : Run b.val 0 128 (cells (g.tree i 4))) :
    ∃ (s : S Leaf) (put : S Leaf → RootRow) (d : S Leaf),
      core.array.Array.index_mut (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Leaf))
        x ⟨word (i*128),word ((i+1)*128)⟩ = ok (s,put) ∧
      core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice Leaf))
        b ⟨128#usize⟩ = ok d ∧
      core.slice.Slice.copy_from_slice (Std.Array.Insts.CoreMarkerCopy 16#usize core.marker.CopyU8) s d = ok d ∧
      g.Started (put d) (i+1) := by
  obtain ⟨s,f,e,l,hb⟩ := rangeWrite x (i*128) 128 (by rw [valLit];omega)
  have hr := prefixA b 128 (by simp)
  rw [sz (i := 128) (by decide)] at hr
  have len := readFront r
  refine ⟨s,f,_,by rwa [Nat.succ_mul],hr,copyCells _ _ (by rw [l,len,line_len]),?_⟩
  intro a ha
  rw [hb,len]
  by_cases eq : a = i
  · subst a; exact run_set _ _ _ _ (by rw [x.property,valLit];omega)
  · apply (hx a (by omega)).keep _ _ (by rw [line_len,x.property,valLit];omega) (by omega)

theorem plus16 (i : Nat) (hi : i < 16) :
    (word (recBase i) : Usize) + params.N = ok (word (recBase i+16) : Usize) := by
  unfold params.N;rw [bump _ _ (by rw [valLit];unfold recBase;omega),valLit]

theorem plus32 (i : Nat) (hi : i < 16) :
    (word (recBase i) : Usize) + 32#usize = ok (word (recBase i+16+16) : Usize) := by
  rw [bump _ _ (by rw [valLit];unfold recBase;omega),valLit,Nat.add_assoc]

theorem index (i : Nat) (hi : i < 16) : Std.Array.index_usize g.ds (word i) = ok (word (g.d i)) := by
  have h := read_elt g.ds (word i) (Fast.pos 16 i) (by rw [wval (small (by omega))];simp [Fast.pos,hi])
  rw [h,d,wordVal]

theorem times128 (i : Nat) (hi : i ≤ 16) : (word i : Usize) * 128#usize = ok (word (i*128) : Usize) := by
  rw [times _ _ (by omega) (by rw [valLit];omega),valLit]

theorem times2048 (r : Nat) (hr : r < 4) : (word r : Usize) * 2048#usize = ok (word (r*2048) : Usize) := by
  rw [times _ _ (by omega) (by rw [valLit];omega),valLit]

theorem end2048 (r : Nat) (hr : r < 4) :
    (word (r*2048) : Usize) + 2048#usize = ok (word (r*2048+2048) : Usize) := by
  rw [bump _ _ (by rw [valLit];omega),valLit]

variable [v : VectorOps]

theorem plant (seq : Sequential v g.H) (raw cur : Giant) (start r : Nat) (hr : r < 4) (h : start+4 ≤ 16)
    (hc : g.Four start raw cur) (base z : Signature) (a : Large) (b : Small) (x : RootRow)
    (hz : g.Marks base z (low (start+r) 0)) (hx : g.Started x (start+r)) :
    ∃ z' a' b' x', call_once_loop0_loop0.body (word g.j) ⟨g.p⟩ g.ds raw cur (word start)
      (Fast.spanR r 4) z a b x = ok (cont (Fast.spanR (r+1) 4,z',a',b',x')) ∧
    g.Marks base z' (low (start+(r+1)) 0) ∧ g.Started x' (start+(r+1)) := by
  let i := start+r
  have hi : i < 16 := by omega
  have hu := g.target i
  have hs : Lookup.sib (g.d i) < 2048 := Lookup.sib_lt (n := 10) hu
  obtain ⟨s0,f0,e0,c0,y0⟩ := g.stamp z i 0 hi (by decide)
  let u := buffer (n := 16#usize) (g.item i 0)
  let z0 := f0 u.to_slice
  have m0 : g.Marks base z0 (low i 1) := hz.add hi (show 0 < 12 by decide) y0 (by
    intro a b _ _ h;unfold low at *;omega)
  obtain ⟨s1,f1,e1,c1,y1⟩ := g.stamp z0 i 1 hi (by decide)
  let u1 := buffer (n := 16#usize) (g.item i 1)
  let z1 := f1 u1.to_slice
  have m1 : g.Marks base z1 (low i 2) := m0.add hi (show 1 < 12 by decide) y1 (by
    intro a b _ _ h;unfold low at *;omega)
  have seed : Std.Array.index_usize raw (word (r*2048+g.d i)) = ok u :=
    (hc.seeds r hr).read _ hu _ (wval (small (by omega)))
  have leaf : Std.Array.index_usize cur (word (r*2048+Lookup.sib (g.d i))) = ok u1 := by
    simp only [u1,item,Nat.pow_zero,Nat.div_one]
    exact (hc.leaves r hr).read _ hs _ (wval (small (by omega)))
  let sub := part cur.to_slice (r*2048) 2048
  have subEq : sub.val = line (2*1024) (cells (g.tree i 0)) := by
    unfold sub;rw [part_val,Std.Array.val_to_slice];exact (hc.leaves r hr).extract
  obtain ⟨flat,pairs,ps,hf,hp,call,ep⟩ := g.combine seq i 0 1024 hi (by decide) (by decide) (by decide)
    sub a.to_slice subEq (by simp)
  have ap : Run (a.from_slice ps).val 0 1024 (cells (g.tree i 1)) := by
    rw [Std.Array.from_slice_val _ _ (by rw [ep,line_len];rfl),ep];exact full _ _
  obtain ⟨out,a',b',he,me,rows⟩ := g.spin seq i hi base z1 (a.from_slice ps) b m1 ap
  obtain ⟨ss,put,d,eo,ed,ec,done⟩ := g.save i hi x hx b' rows
  refine ⟨out,a',b',put d,?_,me.more (by intro a b _ _ h;unfold low at *;omega),?_⟩
  · have twice : 2#usize * params.N = ok 32#usize := by unfold params.N;exact size_mul _ _ _ rfl
    have div : 2048#usize / 2#usize = ok 1024#usize := size_div _ _ _ (by simp) rfl
    have ctr : params.t_fors_node (word g.j) (word i) 1#u8 0#u16 =
        ok (word (tForsNode g.j i (0+1) 0)) := g.ctr i 1 hi (by decide)
    have add : (word start : Usize) + (word r : Usize) = ok (word i : Usize) := Top.sizePlus _ _ (by omega)
    have rd := rangeRead cur (r*2048) 2048 (by rw [valLit];omega)
    change _ = ok sub at rd
    change core.slice.Slice.copy_from_slice _ s0 u.to_slice = ok u.to_slice at c0
    change core.slice.Slice.copy_from_slice _ s1 u1.to_slice = ok u1.to_slice at c1
    simp only [ptr,Nat.zero_mul,Nat.add_zero,Nat.one_mul] at e0 e1
    unfold z1 at he
    unfold z0 at e1
    simp only [call_once_loop0_loop0.body,Fast.next r 4 hr (by decide),add,try8 i (by omega),
      core.result.Result.expect,g.index i hi,Std.lift,Farm.wide (g.d i) (by omega),fLen,by192 i hi,fOff,
      fBase i hi,fSize,times2048 r hr,plus16 i hi,e0,Top.sizePlus (r*2048) (g.d i) (by omega),seed,c0,
      Lookup.sibling (g.d i) (by omega),twice,plus32 i hi,e1,Top.sizePlus (r*2048) _
        (show r*2048+Lookup.sib (g.d i) < 2^32 by omega),leaf,c1,end2048 r hr,rd,hf,hp,empty,yes,ctr,
      Std.Array.to_slice_mut,call,div,he,not_false_eq_true,Bool.false_eq_true,times128 i (by omega),
      Dyn.inc i (by omega),times128 (i+1) (by omega),eo,ed,ec,bind_ok,uncurry_apply_pair]
  · rw [← Nat.add_assoc];exact done
end Source.Desktop.Farm.Plot
#print axioms Source.Desktop.Farm.Plot.plant
