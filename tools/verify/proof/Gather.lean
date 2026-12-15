import Pick
open Aeneas Aeneas.Std Result ControlFlow rust_wave
namespace Source.Fast
variable (j : Job)

private theorem incZero (a : Lane) (c : Ctrs) (k : Nat) :
    (put (j.load a c 0 0 0 k).1 k (j.start k),
     put (j.load a c 0 0 0 k).2 k (word (j.counter k 0))) = j.load a c 0 0 0 (k+1) := by
  simpa only [Nat.zero_add] using incLoad j a c 0 0 0 k

theorem load0 (a : Lane) (c : Ctrs) :
    verify_wots_slice_with_loop0 (spanR 0 6) a c
      (word j.l.val) (word j.t) (word j.u) j.w.to_slice j.a = ok (j.load a c 0 0 0 6) := by
  unfold verify_wots_slice_with_loop0
  refine across (j.load a c 0 0 0) 6 (a,c) _ (by simp only [Job.load,patch0]) ?_ ?_
  · intro k hk
    simp (disch := (first | omega | (simp <;> omega))) only [verify_wots_slice_with_loop0.body,
      next k 6 hk (by decide),bind_ok,uncurry_apply_pair,valLit,read,lift,j.pick,put_nat,j.chain,incZero]
  · simp only [verify_wots_slice_with_loop0.body,stop,bind_ok,uncurry_apply_pair]

theorem load2 (a : Lane) (c : Ctrs) :
    verify_wots_slice_with_loop2 (spanR 0 7) a c
      (word j.l.val) (word j.t) (word j.u) j.w.to_slice j.a = ok (j.load a c 15 15 2 7) := by
  unfold verify_wots_slice_with_loop2
  refine across (j.load a c 15 15 2) 7 (a,c) _ (by simp only [Job.load,patch0]) ?_ ?_
  · intro k hk
    simp (disch := (first | omega | (simp <;> omega))) only [verify_wots_slice_with_loop2.body,
      next k 7 hk (by decide),bind_ok,uncurry_apply_pair,plus,valLit,read,lift,j.pick,put_nat,j.chain,incLoad]
  · simp only [verify_wots_slice_with_loop2.body,stop,bind_ok,uncurry_apply_pair]

theorem load6 (a : Lane) (c : Ctrs) :
    verify_wots_slice_with_loop6 (spanR 0 5) a c
      (word j.l.val) (word j.t) (word j.u) j.w.to_slice j.a = ok (j.load a c 22 15 2 5) := by
  unfold verify_wots_slice_with_loop6
  refine across (j.load a c 22 15 2) 5 (a,c) _ (by simp only [Job.load,patch0]) ?_ ?_
  · intro k hk
    simp (disch := (first | omega | (simp <;> omega))) only [verify_wots_slice_with_loop6.body,
      next k 5 hk (by decide),bind_ok,uncurry_apply_pair,plus,valLit,read,lift,j.pick,put_nat,j.chain,incLoad]
  · simp only [verify_wots_slice_with_loop6.body,stop,bind_ok,uncurry_apply_pair]

theorem load7 (a : Lane) (c : Ctrs) :
    verify_wots_slice_with_loop7 (spanR 0 2) a c
      (word j.l.val) (word j.t) (word j.u) j.w.to_slice j.a = ok (j.load a c 27 20 3 2) := by
  unfold verify_wots_slice_with_loop7
  refine across (j.load a c 27 20 3) 2 (a,c) _ (by simp only [Job.load,patch0]) ?_ ?_
  · intro k hk
    simp (disch := (first | omega | (simp <;> omega))) only [verify_wots_slice_with_loop7.body,
      next k 2 hk (by decide),bind_ok,uncurry_apply_pair,plus,valLit,read,lift,j.pick,put_nat,j.chain,incLoad]
  · simp only [verify_wots_slice_with_loop7.body,stop,bind_ok,uncurry_apply_pair]

theorem load12 (a : Lane) (c : Ctrs) :
    verify_wots_slice_with_loop12 (spanR 0 12) a c
      (word j.l.val) (word j.t) (word j.u) j.w.to_slice j.a = ok (j.load a c 29 11 3 12) := by
  unfold verify_wots_slice_with_loop12
  refine across (j.load a c 29 11 3) 12 (a,c) _ (by simp only [Job.load,patch0]) ?_ ?_
  · intro k hk
    simp (disch := (first | omega | (simp <;> omega))) only [verify_wots_slice_with_loop12.body,
      next k 12 hk (by decide),bind_ok,uncurry_apply_pair,plus,valLit,read,lift,j.pick,put_nat,j.chain,incLoad]
  · simp only [verify_wots_slice_with_loop12.body,stop,bind_ok,uncurry_apply_pair]

end Source.Fast
