import Pick
open Aeneas Aeneas.Std Result ControlFlow rust_wave BlincsVerifyImpl
namespace Source.Fast
abbrev Updates := List (Fin 64 × Leaf)

def scatter (a : EP) (xs : Updates) : EP := table (scatterList (elt a) xs)

theorem scat_empty (a : EP) : scatter a [] = a := by
  apply arr_eq;intro i;rw [scatter,elt_table];rfl

theorem scat_flat (a : EP) (xs ys : Updates) :
    scatter (scatter a xs) ys = scatter a (xs ++ ys) := by
  have eq (f : Fin 64 → Leaf) :
      scatterList (scatterList f xs) ys = scatterList f (xs ++ ys) := by
    induction xs generalizing f with
    | nil => rfl
    | cons p ps ih =>
      rcases p with ⟨i,v⟩
      exact ih (fun j => if j=i then v else f j)
  unfold scatter
  rw [show elt (table (n := 64#usize) (scatterList (elt a) xs)) = scatterList (elt a) xs
        from funext (elt_table _),eq]

theorem scat_last (ep : EP) (i : Fin 64) (v : Leaf) :
    put ep i.val v = scatter ep [(i,v)] := by
  apply arr_eq;intro j
  simp only [scatter,put,elt_table,scatterList,Fin.val_inj]

variable (j : Job)
def Job.segment (v : Lane) (b o n : Nat) : Updates :=
  (List.finRange n).map fun i => (j.dest (b+i.val), get v (o+i.val))
def Job.send (ep : EP) (v : Lane) (b o n : Nat) : EP := scatter ep (j.segment v b o n)

theorem incSend (ep : EP) (a : Lane) (b o k : Nat) :
    put (j.send ep a b o k) (j.dest (b+k)).val (get a (o+k)) = j.send ep a b o (k+1) := by
  rw [scat_last,Job.send,scat_flat,Job.send]
  simp only [Job.segment,List.finRange_succ_last,List.map_append,List.map_map,List.map_cons,List.map_nil]
  rfl

theorem toEP (ep : EP) (k : Nat) (v : Leaf) :
    Std.Array.update ep (core.convert.num.FromUsizeU8.from (get j.a k)) v =
    ok (put ep (j.dest k).val v) := by
  rw [put_eq _ _ _ (by rw [j.from8]; exact (j.dest k).isLt), j.from8]

theorem send4 (ep : EP) (a : Lane) :
    verify_wots_slice_with_loop4 (spanR 0 7) ep a j.a = ok (j.send ep a 15 15 7) := by
  unfold verify_wots_slice_with_loop4
  refine across (j.send ep a 15 15) 7 ep _ (scat_empty _) ?_ ?_
  · intro k hk
    simp (disch := (first | omega | (simp <;> omega))) only [verify_wots_slice_with_loop4.body,
      next k 7 hk (by decide),bind_ok,uncurry_apply_pair,plus,valLit,read,lift,toEP,incSend]
  · simp only [verify_wots_slice_with_loop4.body,stop,bind_ok,uncurry_apply_pair]

theorem send8 (ep : EP) (a : Lane) :
    verify_wots_slice_with_loop8 (spanR 0 9) ep a j.a = ok (j.send ep a 6 6 9) := by
  unfold verify_wots_slice_with_loop8
  refine across (j.send ep a 6 6) 9 ep _ (scat_empty _) ?_ ?_
  · intro k hk
    simp (disch := (first | omega | (simp <;> omega))) only [verify_wots_slice_with_loop8.body,
      next k 9 hk (by decide),bind_ok,uncurry_apply_pair,plus,valLit,read,lift,toEP,incSend]
  · simp only [verify_wots_slice_with_loop8.body,stop,bind_ok,uncurry_apply_pair]

theorem send9 (ep : EP) (a : Lane) :
    verify_wots_slice_with_loop9 (spanR 0 2) ep a j.a = ok (j.send ep a 27 20 2) := by
  unfold verify_wots_slice_with_loop9
  refine across (j.send ep a 27 20) 2 ep _ (scat_empty _) ?_ ?_
  · intro k hk
    simp (disch := (first | omega | (simp <;> omega))) only [verify_wots_slice_with_loop9.body,
      next k 2 hk (by decide),bind_ok,uncurry_apply_pair,plus,valLit,read,lift,toEP,incSend]
  · simp only [verify_wots_slice_with_loop9.body,stop,bind_ok,uncurry_apply_pair]

private theorem send_zero (ep : EP) (a : Lane) (k : Nat) :
    put (j.send ep a 0 0 k) (j.dest k).val (get a k) = j.send ep a 0 0 (k+1) := by
  simpa only [Nat.zero_add] using incSend j ep a 0 0 k

theorem send13 (ep : EP) (a : Lane) :
    verify_wots_slice_with_loop13 (spanR 0 6) ep a j.a = ok (j.send ep a 0 0 6) := by
  unfold verify_wots_slice_with_loop13
  refine across (j.send ep a 0 0) 6 ep _ (scat_empty _) ?_ ?_
  · intro k hk
    simp (disch := (first | omega | (simp <;> omega))) only [verify_wots_slice_with_loop13.body,
      next k 6 hk (by decide),bind_ok,uncurry_apply_pair,read,lift,toEP,send_zero]
  · simp only [verify_wots_slice_with_loop13.body,stop,bind_ok,uncurry_apply_pair]

theorem send14 (ep : EP) (a : Lane) :
    verify_wots_slice_with_loop14 (spanR 0 5) ep a j.a = ok (j.send ep a 22 6 5) := by
  unfold verify_wots_slice_with_loop14
  refine across (j.send ep a 22 6) 5 ep _ (scat_empty _) ?_ ?_
  · intro k hk
    simp (disch := (first | omega | (simp <;> omega))) only [verify_wots_slice_with_loop14.body,
      next k 5 hk (by decide),bind_ok,uncurry_apply_pair,plus,valLit,read,lift,toEP,incSend]
  · simp only [verify_wots_slice_with_loop14.body,stop,bind_ok,uncurry_apply_pair]

theorem send15 (ep : EP) (a : Lane) :
    verify_wots_slice_with_loop15 (spanR 0 12) ep a j.a = ok (j.send ep a 29 11 12) := by
  unfold verify_wots_slice_with_loop15
  refine across (j.send ep a 29 11) 12 ep _ (scat_empty _) ?_ ?_
  · intro k hk
    simp (disch := (first | omega | (simp <;> omega))) only [verify_wots_slice_with_loop15.body,
      next k 12 hk (by decide),bind_ok,uncurry_apply_pair,plus,valLit,read,lift,toEP,incSend]
  · simp only [verify_wots_slice_with_loop15.body,stop,bind_ok,uncurry_apply_pair]
end Source.Fast
