import Cross
open Aeneas Aeneas.Std Result ControlFlow rust_farms
open SlincsV2EndToEnd SlincsV2Prob Sample Capped
namespace Source.Desktop.Farm.Plot
open rust_farms.few_time.fors_sign_host.closure.Insts.CoreOpsFunctionFnOnceTupleMut11ForsTreeScratchTuple

variable (g : Plot) [B : blincs_verify.Engine]

theorem waveStep (batch : Zipped B g.H) (h r : Nat) (hh : 4 ≤ h) (endH : h+(r+1) = 11)
    (sc : Scratch) (base z : Signature) (hz : g.Marks base z (high h 0))
    (hr : g.Rows h (2^(r+1)) (fromSide (Dyn.even h) sc)) :
    ∃ y c, call_once_loop1.body (word g.j) ⟨g.p⟩ g.ds ⟨g.p⟩ (Fast.spanR h 11) z sc
      (word (2^(r+1))) (Dyn.even h) =
      ok (cont (Fast.spanR (h+1) 11,y,c,word (2^r),Dyn.even (h+1))) ∧
      g.Marks base y (high (h+1) 0) ∧ g.Rows (h+1) (2^r) (fromSide (Dyn.even (h+1)) c) := by
  let w := 2^r
  have small : w ≤ 64 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : r ≤ 6)
  have pos : 0 < w := Nat.two_pow_pos _
  have twice : 2^(r+1) = 2*w := Nat.pow_succ' ..
  have len : 2*w = 2^(11-h) := by rw [← twice,show 11-h = r+1 by omega]
  have lt : h < 11 := by omega
  have flag : Dyn.even (h+1) = !Dyn.even h := by rw [← Dyn.toggle h,Bool.not_not]
  obtain ⟨cs,hc,ec⟩ := g.counters (h+1) w (by omega) small sc
  let d := {sc with top_ctrs := cs}
  have live : g.Rows h (2*w) (fromSide (Dyn.even h) d) := by rw [← twice]; exact hr
  obtain ⟨y,ey,my⟩ := g.putPaths h (2*w) lt len (by omega) (Dyn.even h) d base z 16 0 rfl live hz
  have mul0 := kMul w (by omega)
  have mul1 := kMul (2*w) (by omega)
  have rd := prefixA cs (16*w) (by rw [valLit];omega)
  have eng : (if (word (16*w) : Usize) >= 128#usize then ok (engine.HashEngine.mk g.p) else ok ⟨g.p⟩) =
      ok ⟨g.p⟩ := by simp
  change _ = ok d at hc
  rw [flag,twice]
  cases lane : Dyn.even h with
  | true =>
    rw [lane] at live ey
    change g.Rows h (2*w) d.top_a.val at live
    change call_once_loop1_loop1 (iter g.ds 0) z d (word (2*w)) (word h) = _ at ey
    obtain ⟨flat,pairs,out,back,res,hf,hp,ho,call,l⟩ := g.wave batch h w lt pos small d.top_a d.top_b cs
      (by rw [valLit];omega) live ec
    refine ⟨y,{d with top_b := back res},?_,my,l⟩
    have src := prefixA d.top_a (16*(2*w)) (by rw [valLit];omega)
    change core.array.Array.index _ d.top_ctrs _ = _ at rd
    simp only [call_once_loop1.body,Fast.next h 11 lt (by decide),divide2 w (by omega),mul0,
      Dyn.inc h (by omega),try8 _ (by omega : h+1 < 256),core.result.Result.expect,hc,eng,Std.lift,
      core.slice.Slice.iter,enumerate,ey,mul1,src,hf,hp,empty,yes,rd,ho,call,bind_ok,uncurry_apply_pair,↓reduceIte]
    rfl
  | false =>
    rw [lane] at live ey
    change g.Rows h (2*w) d.top_b.val at live
    change call_once_loop1_loop2 (iter g.ds 0) z d (word (2*w)) (word h) = _ at ey
    have cap := roomOfRun (x := d.top_b) (rows (n := 2*w) (m := 16) (f := fun i => cells (g.tree i h)) (by omega) live)
    obtain ⟨flat,pairs,out,back,res,hf,hp,ho,call,l⟩ := g.wave batch h w lt pos small d.top_b d.top_a cs
      (by rw [valLit];omega) live ec
    refine ⟨y,{d with top_a := back res},?_,my,l⟩
    have src := prefixA d.top_b (16*(2*w)) cap
    change core.array.Array.index _ d.top_ctrs _ = _ at rd
    simp only [call_once_loop1.body,Fast.next h 11 lt (by decide),divide2 w (by omega),mul0,
      Dyn.inc h (by omega),try8 _ (by omega : h+1 < 256),core.result.Result.expect,hc,eng,Std.lift,
      core.slice.Slice.iter,enumerate,ey,mul1,src,hf,hp,empty,yes,rd,ho,call,bind_ok,uncurry_apply_pair,
      Bool.false_eq_true,↓reduceIte]
    rfl

theorem waves (batch : Zipped B g.H) (r h : Nat) (hh : 4 ≤ h) (last : h+r = 11)
    (sc : Scratch) (base z : Signature) (hz : g.Marks base z (high h 0))
    (hr : g.Rows h (2^r) (fromSide (Dyn.even h) sc)) :
    ∃ y c, call_once_loop1 (Fast.spanR h 11) (word g.j) ⟨g.p⟩ g.ds z ⟨g.p⟩ sc
      (word (2^r)) (Dyn.even h) = ok (y,c,1#usize,false) ∧
      g.Marks base y (high 11 0) ∧ g.Rows 11 1 c.top_b.val := by
  induction r generalizing h sc z with
  | zero =>
    have : h = 11 := by omega
    subst h
    refine ⟨z,sc,?_,hz,hr⟩
    unfold call_once_loop1;rw [loop.eq_1]
    simp only [call_once_loop1.body,Fast.stop,bind_ok,uncurry_apply_pair]
    rw [show (word (2^0) : Usize) = 1#usize from sz (i := 1) (by decide)];rfl
  | succ r ih =>
    obtain ⟨u,s,e,m,front⟩ := g.waveStep batch h r hh last sc base z hz hr
    obtain ⟨y,c,eq,mark,rows⟩ := ih (h+1) (by omega) (by omega) s u m front
    refine ⟨y,c,?_,mark,rows⟩
    unfold call_once_loop1;rw [loop.eq_1];simp only [e,bind_ok];exact eq

theorem phase2 (batch : Zipped B g.H) (base z : Signature) (sc : Scratch)
    (hz : g.Marks base z (high 4 0)) (live : g.Started sc.top_a 16) :
    ∃ y c, call_once_loop1 ⟨4#usize,params.FORS_A⟩ (word g.j) ⟨g.p⟩ g.ds z ⟨g.p⟩ sc 128#usize true =
      ok (y,c,1#usize,false) ∧ g.Marks base y (high 11 0) ∧ g.Rows 11 1 c.top_b.val := by
  have e := g.waves batch 7 4 (by decide) rfl sc base z hz live
  simpa only [Fast.spanR,params.FORS_A,sz (i := 4) (by decide),sz (i := 11) (by decide),
    show (word (2^7) : Usize) = 128#usize from sz (i := 128) (by decide),show Dyn.even 4 = true by rfl] using e
end Source.Desktop.Farm.Plot
#print axioms Source.Desktop.Farm.Plot.phase2
