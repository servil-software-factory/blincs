import Pick
open Aeneas Aeneas.Std Result ControlFlow rust_wave
namespace Source.Fast

def Bounded (c : Ctrs) (n : Nat) := ∀ i, i < n → (get c i).val < 2^58

def incs (c : Ctrs) (k : Nat) : Ctrs :=
  patch c 0 k fun i => word ((get c i).val + 1)

theorem bump (c : Ctrs) (k : Nat) (hk : k < 23) (h : (get c k).val < 2^58) :
    (do let x ← Std.Array.index_usize (incs c k) (word k)
        let y ← x + 1#u64
        Std.Array.update (incs c k) (word k) y) = ok (incs c (k+1)) := by
  have sz : k < 23#usize.val := hk
  have he : get (incs c k) k = get c k := by rw [incs,patch_get _ _ _ _ _ sz,ite_eq_right (by omega)]
  rw [read _ _ sz,bind_ok,he,addW _ _ (by simp;omega),bind_ok,put_nat _ _ _ sz,valLit]
  apply congrArg ok
  simpa only [incs,Nat.zero_add] using patch_next c 0 k (fun i => (word ((get c i).val + 1) : U64))

theorem inc3 (c : Ctrs) (h : Bounded c 22) :
    verify_wots_slice_with_loop3 (spanR 0 22) c = ok (incs c 22) := by
  unfold verify_wots_slice_with_loop3
  refine across (incs c) 22 c _ (patch0 ..) ?_ ?_
  · intro i hi
    simp only [verify_wots_slice_with_loop3.body,next i 22 hi (by decide),bind_ok,uncurry_apply_pair]
    have e := bump c i (by omega) (h i hi)
    rw [← bind_ok (incs c (i+1)) (fun b => ok (cont (spanR (i+1) 22,b))),← e]
    simp only [Std.bind_assoc]
  · simp only [verify_wots_slice_with_loop3.body,stop,bind_ok,uncurry_apply_pair]

theorem inc5 (c : Ctrs) (h : Bounded c 15) :
    verify_wots_slice_with_loop5 (spanR 0 15) c = ok (incs c 15) := by
  unfold verify_wots_slice_with_loop5
  refine across (incs c) 15 c _ (patch0 ..) ?_ ?_
  · intro i hi
    simp only [verify_wots_slice_with_loop5.body,next i 15 hi (by decide),bind_ok,uncurry_apply_pair]
    have e := bump c i (by omega) (h i hi)
    rw [← bind_ok (incs c (i+1)) (fun b => ok (cont (spanR (i+1) 15,b))),← e]
    simp only [Std.bind_assoc]
  · simp only [verify_wots_slice_with_loop5.body,stop,bind_ok,uncurry_apply_pair]

theorem inc10 (c : Ctrs) (h : Bounded c 6) :
    verify_wots_slice_with_loop10 (spanR 0 6) c = ok (incs c 6) := by
  unfold verify_wots_slice_with_loop10
  refine across (incs c) 6 c _ (patch0 ..) ?_ ?_
  · intro i hi
    simp only [verify_wots_slice_with_loop10.body,next i 6 hi (by decide),bind_ok,uncurry_apply_pair]
    have e := bump c i (by omega) (h i hi)
    rw [← bind_ok (incs c (i+1)) (fun b => ok (cont (spanR (i+1) 6,b))),← e]
    simp only [Std.bind_assoc]
  · simp only [verify_wots_slice_with_loop10.body,stop,bind_ok,uncurry_apply_pair]

/-- The tail copy is in-place. Source and destination spans are disjoint. -/
def move (a : Lane) (c : Ctrs) (k : Nat) : Lane × Ctrs :=
  (patch a 6 k (fun i => get a (15+i)), patch c 6 k (fun i => word ((get c (15+i)).val + 1)))

theorem move11 (a : Lane) (c : Ctrs) (h : Bounded c 22) :
    verify_wots_slice_with_loop11 (spanR 0 5) a c = ok (move a c 5) := by
  unfold verify_wots_slice_with_loop11
  refine across (move a c) 5 (a,c) _ (by simp only [move,patch0]) ?_ ?_
  · intro k hk
    have h1 : get (move a c k).1 (15+k) = get a (15+k) := by
      simp only [move]; rw [patch_get _ _ _ _ _ (by simp;omega),ite_eq_right (by omega)]
    have h2 : get (move a c k).2 (15+k) = get c (15+k) := by
      simp only [move]; rw [patch_get _ _ _ _ _ (by simp;omega),ite_eq_right (by omega)]
    have hl := h (15+k) (by omega)
    simp (disch := (first | omega | (simp <;> omega))) only [verify_wots_slice_with_loop11.body,
      next k 5 hk (by decide),bind_ok,uncurry_apply_pair,plus,valLit,read,h1,h2,put_nat]
    rw [addW _ _ (by simp;omega),bind_ok,valLit]
    exact congrArg (fun b => ok (cont (spanR (k+1) 5,b)))
      (Prod.ext (patch_next a 6 k (fun i => get a (15+i)))
        (patch_next c 6 k (fun i => word ((get c (15+i)).val + 1))))
  · simp only [verify_wots_slice_with_loop11.body,stop,bind_ok,uncurry_apply_pair]

variable (j : Job)
theorem quad_plus (v : Nat) (q : U64) (hv : v < 4) (hq : q.val < 16) :
    (word (j.quad v 0) : U64) + q = ok (word (j.quad v q.val) : U64) := by
  have eq : (word (j.quad v 0) : U64).val = j.quad v 0 :=
    wval (by have := j.quadSmall v 0 hv (by decide); change _ < 2^64; omega)
  have := j.quadSmall v q.val hv hq
  rw [addW _ _ (by rw [eq,j.quadAdd v q.val hv hq];change _ < 2^64;omega),eq,j.quadAdd v q.val hv hq]

def Job.setQ (c : Ctrs) (n : Nat) := patch c 0 n fun i => word (j.quad 0 i)

theorem set16 (c : Ctrs) :
    verify_wots_slice_with_loop16 (spanR 0 16) c (word (j.quad 0 0)) = ok (j.setQ c 16) := by
  unfold verify_wots_slice_with_loop16
  refine across (j.setQ c) 16 c _ (patch0 ..) ?_ ?_
  · intro k hk
    have hc : U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from (word k) = ok (.Ok (word k)) := by
      unfold U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from
      have e : (word k : Usize).val = k := wval (small (by omega))
      rw [narrow _ (by rw [e];change _ < 2^64;omega),e]
    have v : (word k : U64).val = k := wval (by change _ < 2^64;omega)
    have last : put (j.setQ c k) k (word (j.quad 0 k)) = j.setQ c (k+1) := by
      simpa only [Job.setQ,Nat.zero_add] using patch_next c 0 k (fun i => (word (j.quad 0 i) : U64))
    simp only [verify_wots_slice_with_loop16.body,next k 16 hk (by decide),bind_ok,uncurry_apply_pair,
      hc,core.result.Result.expect,quad_plus j 0 (word k) (by decide) (by rwa [v]),v,
      put_nat (j.setQ c k) k (word (j.quad 0 k)) (by simp;omega),last]
  · simp only [verify_wots_slice_with_loop16.body,stop,bind_ok,uncurry_apply_pair]
end Source.Fast
