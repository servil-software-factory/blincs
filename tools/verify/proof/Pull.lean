import RapidParts
open Aeneas Aeneas.Std Result ControlFlow rust_rapid
namespace Source.Fast
theorem shared3 : one_time.verify_wots_layer_with_loop3 = rust_wave.verify_wots_slice_with_loop3 := by rfl'
theorem shared4 : one_time.verify_wots_layer_with_loop4 = rust_wave.verify_wots_slice_with_loop4 := by rfl'
theorem shared5 : one_time.verify_wots_layer_with_loop5 = rust_wave.verify_wots_slice_with_loop5 := by rfl'
theorem shared8 : one_time.verify_wots_layer_with_loop8 = rust_wave.verify_wots_slice_with_loop8 := by rfl'
theorem shared9 : one_time.verify_wots_layer_with_loop9 = rust_wave.verify_wots_slice_with_loop9 := by rfl'
theorem shared10 : one_time.verify_wots_layer_with_loop10 = rust_wave.verify_wots_slice_with_loop10 := by rfl'
theorem shared11 : one_time.verify_wots_layer_with_loop11 = rust_wave.verify_wots_slice_with_loop11 := by rfl'
theorem shared13 : one_time.verify_wots_layer_with_loop13 = rust_wave.verify_wots_slice_with_loop13 := by rfl'
theorem shared14 : one_time.verify_wots_layer_with_loop14 = rust_wave.verify_wots_slice_with_loop14 := by rfl'
theorem shared15 : one_time.verify_wots_layer_with_loop15 = rust_wave.verify_wots_slice_with_loop15 := by rfl'
theorem shared16 : one_time.verify_wots_layer_with_loop16 = rust_wave.verify_wots_slice_with_loop16 := by rfl'

variable (j : Job)
private theorem hostZero (a : Lane) (c : Ctrs) (k : Nat) :
    (put (j.load a c 0 0 0 k).1 k (j.start k),
     put (j.load a c 0 0 0 k).2 k (word (j.counter k 0))) = j.load a c 0 0 0 (k+1) := by
  simpa only [Nat.zero_add] using incLoad j a c 0 0 0 k

theorem pull0 (a : Lane) (c : Ctrs) :
    one_time.verify_wots_layer_with_loop0 (spanR 0 6) a c
      j.w.to_slice j.a j.base = ok (j.load a c 0 0 0 6) := by
  unfold one_time.verify_wots_layer_with_loop0
  refine across (j.load a c 0 0 0) 6 (a,c) _ (by simp only [Job.load,patch0]) ?_ ?_
  · intro k hk
    simp (disch := (first | omega | (simp <;> omega))) only [one_time.verify_wots_layer_with_loop0.body,
      next k 6 hk (by decide),bind_ok,uncurry_apply_pair,read,lift,j.pick,put_nat,j.shift,j.pack0,hostZero]
  · simp only [one_time.verify_wots_layer_with_loop0.body,stop,bind_ok,uncurry_apply_pair]

theorem pull2 (a : Lane) (c : Ctrs) :
    one_time.verify_wots_layer_with_loop2 (spanR 0 7) a c
      j.w.to_slice j.a j.base = ok (j.load a c 15 15 2 7) := by
  unfold one_time.verify_wots_layer_with_loop2
  refine across (j.load a c 15 15 2) 7 (a,c) _ (by simp only [Job.load,patch0]) ?_ ?_
  · intro k hk
    simp (disch := (first | omega | (simp <;> omega))) only [one_time.verify_wots_layer_with_loop2.body,
      next k 7 hk (by decide),bind_ok,uncurry_apply_pair,plus,valLit,read,lift,j.pick,put_nat,j.shift,j.pack0,j.packD,incLoad]
  · simp only [one_time.verify_wots_layer_with_loop2.body,stop,bind_ok,uncurry_apply_pair]

theorem pull6 (a : Lane) (c : Ctrs) :
    one_time.verify_wots_layer_with_loop6 (spanR 0 5) a c
      j.w.to_slice j.a j.base = ok (j.load a c 22 15 2 5) := by
  unfold one_time.verify_wots_layer_with_loop6
  refine across (j.load a c 22 15 2) 5 (a,c) _ (by simp only [Job.load,patch0]) ?_ ?_
  · intro k hk
    simp (disch := (first | omega | (simp <;> omega))) only [one_time.verify_wots_layer_with_loop6.body,
      next k 5 hk (by decide),bind_ok,uncurry_apply_pair,plus,valLit,read,lift,j.pick,put_nat,j.shift,j.pack0,j.packD,incLoad]
  · simp only [one_time.verify_wots_layer_with_loop6.body,stop,bind_ok,uncurry_apply_pair]

theorem pull7 (a : Lane) (c : Ctrs) :
    one_time.verify_wots_layer_with_loop7 (spanR 0 2) a c
      j.w.to_slice j.a j.base = ok (j.load a c 27 20 3 2) := by
  unfold one_time.verify_wots_layer_with_loop7
  refine across (j.load a c 27 20 3) 2 (a,c) _ (by simp only [Job.load,patch0]) ?_ ?_
  · intro k hk
    simp (disch := (first | omega | (simp <;> omega))) only [one_time.verify_wots_layer_with_loop7.body,
      next k 2 hk (by decide),bind_ok,uncurry_apply_pair,plus,valLit,read,lift,j.pick,put_nat,j.shift,j.pack0,j.packD,incLoad]
  · simp only [one_time.verify_wots_layer_with_loop7.body,stop,bind_ok,uncurry_apply_pair]

theorem pull12 (a : Lane) (c : Ctrs) :
    one_time.verify_wots_layer_with_loop12 (spanR 0 12) a c
      j.w.to_slice j.a j.base = ok (j.load a c 29 11 3 12) := by
  unfold one_time.verify_wots_layer_with_loop12
  refine across (j.load a c 29 11 3) 12 (a,c) _ (by simp only [Job.load,patch0]) ?_ ?_
  · intro k hk
    simp (disch := (first | omega | (simp <;> omega))) only [one_time.verify_wots_layer_with_loop12.body,
      next k 12 hk (by decide),bind_ok,uncurry_apply_pair,plus,valLit,read,lift,j.pick,put_nat,j.shift,j.pack0,j.packD,incLoad]
  · simp only [one_time.verify_wots_layer_with_loop12.body,stop,bind_ok,uncurry_apply_pair]


theorem pull1 (a : Lane) (c : Ctrs) :
    one_time.verify_wots_layer_with_loop1 (spanR 0 9) a c
      j.w.to_slice j.a j.base = ok (j.load a c 6 6 1 9) := by
  unfold one_time.verify_wots_layer_with_loop1
  refine across (j.load a c 6 6 1) 9 (a,c) _ (by simp only [Job.load,patch0]) ?_ ?_
  · intro k hk
    simp (disch := (first | omega | (simp <;> omega))) only [one_time.verify_wots_layer_with_loop1.body,next k 9 hk (by decide),bind_ok,
      uncurry_apply_pair,plus,valLit,read,lift,j.pick,put_nat,j.shift,j.pack0,j.packD,incLoad]
  · simp only [one_time.verify_wots_layer_with_loop1.body,stop,bind_ok,uncurry_apply_pair]
end Source.Fast
