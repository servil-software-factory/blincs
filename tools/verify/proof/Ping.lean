import Capture
open Aeneas Aeneas.Std Result ControlFlow rust_lanes
open SlincsV2EndToEnd SlincsV2S1 SlincsV2Prob Sample Capped
namespace Source.Desktop.Farm.Chain

def steps (h : Nat) : core.ops.range.Range U8 := ⟨word h,params.WOTS_STEPS⟩

theorem nextStep (h : Nat) (hh : h < 4) :
    core.iter.range.IteratorRange.next core.iter.range.StepU8 (steps h) = ok (some (word h),steps (h+1)) := by
  obtain ⟨⟨o,⟨n,e⟩⟩,call,r⟩ := succeeds (core.iter.range.IteratorRange.next_U8_spec (steps h))
  simp only [WP.uncurry'_pair,steps,params.WOTS_STEPS,valLit,wval (t := .U8) (show h < 256 by omega),hh,↓reduceIte] at r
  rw [call,r.1.1,asWord r.1.2,r.2];rfl'

theorem stopStep : core.iter.range.IteratorRange.next core.iter.range.StepU8 (steps 4) =
    ok (none,steps 4) := by
  obtain ⟨⟨o,⟨n,e⟩⟩,call,r⟩ := succeeds (core.iter.range.IteratorRange.next_U8_spec (steps 4))
  simp only [WP.uncurry'_pair,steps,params.WOTS_STEPS,valLit,wval (t := .U8) (show 4 < 256 by omega),
    Nat.lt_irrefl,↓reduceIte] at r
  rw [call,r.1.1,r.1.2,r.2];rfl'

theorem leftover (h : Nat) (hh : h < 4) : params.WOTS_STEPS - (word h : U8) = ok (word (4-h) : U8) := by
  unfold params.WOTS_STEPS
  have e := wval (t := .U8) (n := h) (by change _ < 256;omega)
  rw [subW _ _ (by rw [valLit,e];omega),valLit,e]

variable (g : Chain)

theorem ctrAt (h : Nat) (hh : h < 4) :
    params.t_wots_chain (word g.l.val) (word g.t) (word g.u) 0#u8 (word h) =
      ok (word (tWotsCh g.l.val g.t g.u 0 h)) := by
  have wl := wval (t := .U8) (n := g.l.val) (by change _ < 256;omega)
  have t := wval (t := .U32) (n := g.t) (by have := g.ht;change _ < 2^32;omega)
  have u := wval (t := .U16) (n := g.u) (by have := g.hu;change _ < 2^16;omega)
  have wh := wval (t := .U8) (n := h) (by change _ < 256;omega)
  rw [show params.t_wots_chain = blincs.params.t_wots_chain by rfl',
    (Addresses.chain _ _ _ _ _ (by rw [wl];exact g.l.isLt) (by rw [t];exact g.ht)
      (by rw [u];exact g.hu) (by simp) (by rwa [wh])).1,wl,t,u,wh,valLit]

variable [v : VectorOps]

theorem cycle (law : Strided v g.H) (h : Nat) (hh : h < 4) (d : Digits) (read : g.Reads d)
    (a b : Band) (s : S U8) (f : g.Filled s (fun i => g.cut i < h))
    (live : Run (if Dyn.even h then a.val else b.val) 0 64 (cells (g.point h))) :
    ∃ s' a' b', one_time.active_tile_loop0.body ⟨g.p⟩ (word g.l.val) (word g.t) d (word g.u)
      (steps h) s a b (Dyn.even h) = ok (cont (steps (h+1),s',a',b',Dyn.even (h+1))) ∧
      g.Filled s' (fun i => g.cut i < h+1) ∧
      Run (if Dyn.even (h+1) then a'.val else b'.val) 0 64 (cells (g.point (h+1))) := by
  have toggle : Dyn.even (h+1) = !Dyn.even h := by rw [← Dyn.toggle h,Bool.not_not]
  rw [toggle]
  cases e : Dyn.even h with
  | true =>
    rw [e,ite_eq_left rfl] at live
    obtain ⟨w,ew,hw⟩ := g.scan h (by omega) d read a live s f
    obtain ⟨z,hz,l⟩ := g.roll law h hh a b live
    refine ⟨w,a,b.from_slice z,?_,hw,l⟩
    simp only [one_time.active_tile_loop0.body,nextStep h hh,leftover h hh,↓reduceIte,
      Std.lift,Std.Array.to_slice_mut,core.slice.Slice.iter,enumerate,ew,g.ctrAt h hh,hz,
      bind_ok,uncurry_apply_pair]
    rfl
  | false =>
    rw [e,ite_eq_right (by decide)] at live
    obtain ⟨w,ew,hw⟩ := g.scan h (by omega) d read b live s f
    obtain ⟨z,hz,l⟩ := g.roll law h hh b a live
    refine ⟨w,a.from_slice z,b,?_,hw,l⟩
    simp only [one_time.active_tile_loop0.body,nextStep h hh,leftover h hh,Bool.false_eq_true,↓reduceIte,
      Std.lift,Std.Array.to_slice_mut,core.slice.Slice.iter,enumerate,ew,g.ctrAt h hh,hz,
      bind_ok,uncurry_apply_pair]
    rfl

theorem capture (law : Strided v g.H) (d : Digits) (read : g.Reads d)
    (a b : Band) (s : S U8) (hs : s.val.length = 1024) (live : Run a.val 0 64 (cells g.init)) :
    ∃ w ep z, one_time.active_tile_loop0 ⟨0#u8,params.WOTS_STEPS⟩ ⟨g.p⟩ (word g.l.val) (word g.t)
      s d (word g.u) a b true = ok (w,ep,true) ∧
      one_time.active_tile_loop1 (iter d 0) w ep = ok z ∧
      z.val.map byte = otsBytes g.P g.k (bytes g.p) g.l g.t g.u (bytes g.m) ∧
      ep.val = line 64 (cells (g.point 4)) := by
  obtain ⟨s1,a1,b1,e1,f1,l1⟩ := g.cycle law 0 (by decide) d read a b s ⟨hs,by intros;omega⟩ live
  obtain ⟨s2,a2,b2,e2,f2,l2⟩ := g.cycle law 1 (by decide) d read a1 b1 s1 f1 l1
  obtain ⟨s3,a3,b3,e3,f3,l3⟩ := g.cycle law 2 (by decide) d read a2 b2 s2 f2 l2
  obtain ⟨s4,a4,b4,e4,f4,l4⟩ := g.cycle law 3 (by decide) d read a3 b3 s3 f3 l3
  change Run a4.val 0 64 (cells (g.point 4)) at l4
  obtain ⟨z,last,full⟩ := g.scan 4 (by decide) d read a4 l4 s4 f4
  refine ⟨s4,a4,z,?_,by rw [sameLast];exact last,full.total (fun i _ => Nat.lt_succ_of_le (g.small i)),l4.exact a4.property⟩
  change one_time.active_tile_loop0 (steps 0) _ _ _ _ _ _ _ _ (Dyn.even 0) = _
  simp only [Nat.reduceAdd] at e1 e2 e3 e4
  unfold one_time.active_tile_loop0
  rw [loop.eq_1];simp only [e1,bind_ok]
  rw [loop.eq_1];simp only [e2,bind_ok]
  rw [loop.eq_1];simp only [e3,bind_ok]
  rw [loop.eq_1];simp only [e4,bind_ok]
  rw [loop.eq_1];simp only [one_time.active_tile_loop0.body,stopStep,bind_ok,uncurry_apply_pair];rfl
end Source.Desktop.Farm.Chain
#print axioms Source.Desktop.Farm.Chain.capture
