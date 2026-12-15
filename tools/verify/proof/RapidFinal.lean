import RapidWaves
open Aeneas Aeneas.Std Result rust_rapid BlincsVerifyImpl
open SlincsV2EndToEnd SlincsV2Prob.Sample SlincsV2Prob.Capped
namespace Source.Fast

/-- The std library path uses different calls and materializes the prefix
    counter only once. Its table decoder must be checked independently. -/
def TableLaw (lut : TableOps) : Prop := lut.active = rust_active.wots_mt_unrank_active

variable {H : Short} {D : Long} [B : blincs_verify.Engine]

theorem Job.terminate (j : Job) (base : HashLaw B H D) (law : ManyLaw B H) (p : Key)
    (sc : one_time.WotsVerifyScratch) (b : Lane) (c : Ctrs) (a : Lane) (ep : EP) :
    ∃ sc', finishR sc ⟨p⟩ (word j.l.val) (word j.t) (word j.u) b c a ep =
      ok (specQuadFold64 (four H p) j.l.val j.t j.u (elt ep), sc') := by
  obtain ⟨s,flat,ch⟩ := flat64 ep
  obtain ⟨s',flat',ch'⟩ := Quad.first_view (j.mid H p ep)
  have c0 := batch (B := checked B) (checkedLaw law) p (blocks ep) j.qs16 sc.mid16 (.inr rfl) (by simp)
    (by intro i; rw [j.qs16_at];exact j.quadSmall 0 _ (by decide) i.isLt)
  have c1 := batch (B := checked B) (checkedLaw law) p (Quad.group (j.mid H p ep)) j.qs4 sc.mid4 (.inr rfl) (by simp)
    (by intro i; rw [j.qs4_at];exact j.quadSmall 1 _ (by decide) (by have : i.val < 4 := i.isLt;omega))
  change _ = ok (j.mid H p ep).to_slice at c0
  change _ = ok (j.top H p ep).to_slice at c1
  have u : (word (j.quad 2 0) : U64).val = j.quad 2 0 :=
    wval (by have := j.quadSmall 2 0 (by decide) (by decide);change _ < 2^64;omega)
  have last := Desktop.low base p (Quad.last (j.top H p ep)).to_slice (word (j.quad 2 0))
    (by simp) (by rw [u];apply Job.quadSmall <;> decide)
  rw [u,Std.Array.val_to_slice] at last
  change _ = ok (hash H p (Quad.last (j.top H p ep)) (j.quad 2 0)) at last
  rw [j.top_ok] at last
  have qt : params.t_wots_quad = rust_wave.t_wots_quad := by rfl'
  refine ⟨⟨ep,a,b,j.setQ c 16,j.mid H p ep,j.top H p ep⟩,?_⟩
  simp only [finishR,qt,j.mkQuad 0#u8 (by simp),j.mkQuad 1#u8 (by simp),j.mkQuad 2#u8 (by simp),
    valLit,bind_ok,r0,shared16,set16,Std.lift,flat,ch,uncurry_apply_pair,empty,affirm,
    leftA (j.setQ c 16) 16#usize (by simp),j.q16_slice,Std.Array.to_slice_mut,
    checkedCall,c0,from_self,quad_plus j 1 1#u64 (by decide) (by simp),
    quad_plus j 1 2#u64 (by decide) (by simp),quad_plus j 1 3#u64 (by decide) (by simp),j.q4_mk,
    flat',ch',c1,Quad.finish_view,engine.HashEngine.compress_at_n,last]

variable [lut : TableOps]

omit B in
theorem Job.initial (j : Job) (sc : one_time.WotsVerifyScratch) (m : Leaf) (v : S U8)
    (h : v.val.length = 1024) (he : lut.active m = ok j.a) (k) :
    introR sc (word j.l.val) (word j.t) (word j.u) m v k =
      k (wire v h).to_slice j.a (wire v h) j.base := by
  have e : (wire v h).to_slice.len = params.WOTS_LEN := by
    apply UScalar.eq_of_val_eq;simp [params.WOTS_LEN]
  simp only [introR,readWire v h,bind_ok,uncurry_apply_pair,empty,e,eq_self,affirm,
    coding.wots_mt_unrank_active,he,Std.lift,Std.Array.to_slice_mut,copyWire,from_self,j.baseAddress]

theorem desktopKernel (base : HashLaw B H D) (law : ManyLaw B H) (active : TableLaw lut)
    (sc : one_time.WotsVerifyScratch) (p : Key) (l : Fin 3) (t u : Nat) (m : Leaf) (v : S U8)
    (hv : v.val.length = 1024) (ht : t < 2^22) (hu : u < 2^14) :
    ∃ sc', one_time.verify_wots_layer_with sc ⟨p⟩ (word l.val) (word t) (word u) m v =
      ok (buffer (n := 16#usize) (verifyWotsPk (packed H D) (bytes p) l t u (bytes m) (Layout.row v hv)),sc') := by
  obtain ⟨dst,bounds,ev,hp⟩ := Active.active_valid H D m
  let j : Job := ⟨l,t,u,ht,hu,wire v hv,dst,bounds⟩
  have he : lut.active m = ok j.a := (congrFun active m).trans ev
  obtain ⟨a5,a6,a7,c1,x1,w1⟩ := j.host1 law p sc
  obtain ⟨a8,a9,c2,x2,w2⟩ := j.host2 law p a5 a6 a7 c1 x1
  let ep1 := j.send j.w a9 15 15 7
  obtain ⟨a14,a15,a16,c3,x3,w3⟩ := j.host3 law p a7 a8 a9 ep1 c2 x2
  let ep2 := j.send (j.send ep1 a16 6 6 9) a16 27 20 2
  obtain ⟨a22,a23,a24,x4,w4⟩ := j.host4 law p a14 a15 a16 ep2 c3 x3
  obtain ⟨sc',last⟩ := j.terminate base law p sc a22 a23 a24 (j.collect a9 a16 a24)
  rw [j.settles H D p m a9 a16 a24 x2 x3 x4 hp] at last
  refine ⟨sc',?_⟩
  rw [stitched]
  change introR sc (word j.l.val) (word j.t) (word j.u) m v _ = _
  rw [j.initial sc m v hv he]
  change wave1 sc ⟨p⟩ j.w.to_slice j.a j.base _ = _
  rw [w1]
  dsimp only [j] at w2 w3 w4 last ⊢
  rw [w2,w3,w4,← wireEq v hv]
  exact last
end Source.Fast
#print axioms Source.Fast.Job.terminate
#print axioms Source.Fast.desktopKernel
