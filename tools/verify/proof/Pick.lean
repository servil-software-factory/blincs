import FastArray
open Aeneas Aeneas.Std Result ControlFlow SlincsV2S1 BlincsVerifyImpl
namespace Source.Fast

structure Job where
  l : Fin 3
  t : Nat
  u : Nat
  ht : t < 2^22
  hu : u < 2^14
  w : EP
  a : Dst
  small : ∀ i : Fin 41, (elt a i).val < 64

variable (j : Job)
def Job.idx (i : Fin 41) : Fin 64 := ⟨(elt j.a i).val,j.small i⟩
def Job.dest (k : Nat) : Fin 64 := j.idx (pos 41 k)
def Job.start (k : Nat) : Leaf := elt j.w (j.dest k)
def Job.counter (k step : Nat) : Nat :=
  tWotsChain j.l.val j.t j.u (j.dest k).val step
def Job.quad (v q : Nat) := BlincsVerifyImpl.tWotsQuad j.l.val j.t j.u v q

theorem Job.ctrSmall (k d : Nat) (hd : d < 4) : j.counter k d < 2^58 := by
  rw [Job.counter, Review.Wots.addrChain _ _ _ j.ht j.hu _ _ hd]
  have := j.ht; have := j.hu
  unfold tWotsCh payWotsCh; omega

theorem Job.quadSmall (v q : Nat) (hv : v < 4) (hq : q < 16) : j.quad v q < 2^58 := by
  rw [Job.quad, Review.Wots.addrQuad _ _ _ j.ht j.hu v q hv hq]
  have := j.ht; have := j.hu
  unfold SlincsV2S1.tWotsQuad payWotsQuad; omega

theorem Job.quadAdd (v q : Nat) (hv : v < 4) (hq : q < 16) :
    j.quad v 0 + q = j.quad v q := by
  unfold Job.quad
  rw [Review.Wots.addrQuad _ _ _ j.ht j.hu v q hv hq,
      Review.Wots.addrQuad _ _ _ j.ht j.hu v 0 hv (by decide)]
  unfold SlincsV2S1.tWotsQuad payWotsQuad; omega

theorem Job.chain (k : Nat) (d : U8) (hd : d.val < 4) :
    rust_wave.t_wots_chain (word j.l.val) (word j.t) (word j.u) (get j.a k) d =
      ok (word (j.counter k d.val)) := by
  have el : (word j.l.val : U8).val = j.l.val := wval (by simp;omega)
  have et : (word j.t : U32).val = j.t := wval (by have := j.ht; simp;omega)
  have eu : (word j.u : U16).val = j.u := wval (by have := j.hu; simp;omega)
  have hw := Addresses.chain (word j.l.val) (word j.t) (word j.u) (get j.a k) d
    (by rw [el];exact j.l.isLt) (by rw [et];exact j.ht) (by rw [eu];exact j.hu) (j.small (pos 41 k)) hd
  have eq : rust_wave.t_wots_chain = blincs.params.t_wots_chain := by rfl'
  rw [eq,hw.1,el,et,eu,Job.counter,Review.Wots.addrChain _ _ _ j.ht j.hu _ _ hd]
  rfl

theorem Job.mkQuad (v : U8) (hv : v.val < 4) :
    rust_wave.t_wots_quad (word j.l.val) (word j.t) (word j.u) v 0#u8 = ok (word (j.quad v.val 0)) := by
  have el : (word j.l.val : U8).val = j.l.val := wval (by simp;omega)
  have et : (word j.t : U32).val = j.t := wval (by have := j.ht; simp;omega)
  have eu : (word j.u : U16).val = j.u := wval (by have := j.hu; simp;omega)
  have hw := Addresses.foldW (word j.l.val) (word j.t) (word j.u) v 0#u8
    (by rw [el];exact j.l.isLt) (by rw [et];exact j.ht) (by rw [eu];exact j.hu) hv (by simp)
  have eq : rust_wave.t_wots_quad = blincs.params.t_wots_quad := by rfl'
  rw [eq,hw.1,el,et,eu,Job.quad,Review.Wots.addrQuad _ _ _ j.ht j.hu _ _ hv (by decide)]
  rfl

theorem Job.from8 (k : Nat) :
    (core.convert.num.FromUsizeU8.from (get j.a k)).val = (j.dest k).val := by
  rw [core.convert.num.FromUsizeU8.from_val_eq]; rfl

theorem Job.pick (k : Nat) :
    Slice.index_usize j.w.to_slice (core.convert.num.FromUsizeU8.from (get j.a k)) =
      ok (j.start k) := by
  rw [readS _ _ (by rw [j.from8]; exact (j.dest k).isLt),j.from8]
  unfold get Job.start
  rw [pos_fin]

/-- A straight template for loops whose state is carried beside the range iterator. -/
theorem across {T : Type} (s : Nat → T) (n : Nat) (x : T)
    (body : Rng × T → Result (ControlFlow (Rng × T) T)) (start : s 0 = x)
    (advance : ∀ k, k < n → body (spanR k n,s k) = ok (cont (spanR (k+1) n,s (k+1))))
    (finish : body (spanR n n,s n) = ok (done (s n))) :
    loop body (spanR 0 n,x) = ok (s n) := by
  rw [← start]; exact counted body (fun k => (spanR k n,s k)) n (s n) advance finish

-- Load a contiguous subrange of the active partition into a packet of SIMD lanes.
def Job.load (a : Lane) (c : Ctrs) (b o d n : Nat) : Lane × Ctrs :=
  (patch a o n (fun k => j.start (b+k)), patch c o n (fun k => word (j.counter (b+k) d)))

theorem incLoad (a : Lane) (c : Ctrs) (b o d k : Nat) :
    (put (j.load a c b o d k).1 (o+k) (j.start (b+k)),
     put (j.load a c b o d k).2 (o+k) (word (j.counter (b+k) d))) =
      j.load a c b o d (k+1) := by
  exact Prod.ext (patch_next a o k (fun x => j.start (b+x)))
    (patch_next c o k (fun x => word (j.counter (b+x) d)))

open rust_wave

theorem load1 (a : Lane) (c : Ctrs) :
    verify_wots_slice_with_loop1 (spanR 0 9) a c
      (word j.l.val) (word j.t) (word j.u) j.w.to_slice j.a = ok (j.load a c 6 6 1 9) := by
  unfold verify_wots_slice_with_loop1
  refine across (j.load a c 6 6 1) 9 (a,c) _ (by simp only [Job.load,patch0]) ?_ ?_
  · intro k hk
    simp (disch := (first | omega | (simp <;> omega))) only [verify_wots_slice_with_loop1.body,next k 9 hk (by decide),bind_ok,
      uncurry_apply_pair,plus,valLit,read,lift,j.pick,put_nat,j.chain,incLoad]
  · simp only [verify_wots_slice_with_loop1.body,stop,bind_ok,uncurry_apply_pair]
end Source.Fast
