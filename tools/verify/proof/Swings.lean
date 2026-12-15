import Stem
open Aeneas Aeneas.Std Result ControlFlow rust_farms
open SlincsV2EndToEnd SlincsV2Prob Sample Capped
namespace Source.Desktop.Farm.Plot
open rust_farms.few_time.fors_sign_host.closure.Insts.CoreOpsFunctionFnOnceTupleMut11ForsTreeScratchTuple

theorem roomOfRun {T : Type} {n : Usize} {x : A T n} {k : Nat} {f : Nat → T}
    (h : Run x.val 0 k f) : k ≤ n.val := by
  have e := congrArg List.length h.first
  rw [List.length_take,x.property,line_len] at e;omega

theorem divide2 (w : Nat) (h : w ≤ 1024) :
    (word (2*w) : Usize) / 2#usize = ok (word w : Usize) := by
  rw [divW _ _ (by simp),valLit,wval (small (by omega)),Nat.mul_div_cancel_left _ (by decide)]

variable (g : Plot) [v : VectorOps]

theorem swing (seq : Sequential v g.H) (i h w : Nat) (hi : i < 16) (hh : h < 4)
    (hp : 0 < w) (hw : w ≤ 512) (hu : g.d i/2^h < 2*w)
    (base z : Signature) (a : Large) (b : Small) (flag : Bool) (seen : g.Marks base z (low i (h+1)))
    (ha : Run (if flag then a.val else b.val) 0 (2*w) (cells (g.tree i h))) :
    ∃ z' a' b', call_once_loop0_loop0_loop0.body (word g.j) ⟨g.p⟩ (word i) (word (g.d i)) (word (recBase i))
      (Fast.spanR h 4) z a b (word (2*w)) flag = ok (cont (Fast.spanR (h+1) 4,z',a',b',word w,!flag)) ∧
    g.Marks base z' (low i (h+1+1)) ∧ Run (if flag then b'.val else a'.val) 0 w (cells (g.tree i (h+1))) := by
  have ht := g.target i
  have hs := Nat.div_le_self (g.d i) (2^h)
  cases flag with
  | true =>
    change Run a.val _ _ _ at ha
    obtain ⟨z',b',done,nb,ret⟩ := g.wind seq i h w hi hh hp (roomOfRun ha) (by rw [valLit];omega)
      hw hu base z a b seen ha
    refine ⟨z',a,b',?_,done,nb⟩
    have eq := ret (fun o buf => (o,a,buf))
    unfold branch at eq
    simp only [call_once_loop0_loop0_loop0.body,Fast.next h 4 hh (by decide),divide2 w (by omega),
      Dyn.inc h (by omega),try8 _ (by omega : h+1 < 256),core.result.Result.expect,addHeight h (by omega),
      off16 (h+1) (by omega),offset i h hi (by omega),Dyn.shift (g.d i) h (by omega) (by omega),
      Lookup.sibling _ (by omega : g.d i/2^h < 2^30),Std.lift,bind_ok,uncurry_apply_pair,↓reduceIte]
    rw [eq,bind_ok];rfl
  | false =>
    change Run b.val _ _ _ at ha
    obtain ⟨z',a',done,na,ret⟩ := g.wind seq i h w hi hh hp (roomOfRun ha) (by rw [valLit];omega)
      hw hu base z b a seen ha
    refine ⟨z',a',b,?_,done,na⟩
    have eq := ret (fun o buf => (o,buf,b))
    unfold branch at eq
    simp only [call_once_loop0_loop0_loop0.body,Fast.next h 4 hh (by decide),divide2 w (by omega),
      Dyn.inc h (by omega),try8 _ (by omega : h+1 < 256),core.result.Result.expect,addHeight h (by omega),
      off16 (h+1) (by omega),offset i h hi (by omega),Dyn.shift (g.d i) h (by omega) (by omega),
      Lookup.sibling _ (by omega : g.d i/2^h < 2^30),Std.lift,bind_ok,uncurry_apply_pair,
      Bool.false_eq_true,↓reduceIte]
    rw [eq,bind_ok];rfl

theorem spin (seq : Sequential v g.H) (i : Nat) (hi : i < 16) (base z : Signature) (a : Large) (b : Small)
    (seen : g.Marks base z (low i 2)) (ha : Run a.val 0 1024 (cells (g.tree i 1))) :
    ∃ z' a' b', call_once_loop0_loop0_loop0 ⟨1#usize,4#usize⟩ (word g.j) ⟨g.p⟩ z a b
        (word i) (word (g.d i)) (word (recBase i)) 1024#usize true = ok (z',a',b',128#usize,false) ∧
      g.Marks base z' (low i 5) ∧ Run b'.val 0 128 (cells (g.tree i 4)) := by
  have := g.target i
  obtain ⟨z1,a1,b1,e1,m1,w1⟩ := g.swing seq i 1 512 hi (by decide) (by decide) (by decide) (by omega)
    base z a b true seen ha
  obtain ⟨z2,a2,b2,e2,m2,w2⟩ := g.swing seq i 2 256 hi (by decide) (by decide) (by decide) (by omega)
    base z1 a1 b1 false m1 w1
  obtain ⟨z3,a3,b3,e3,m3,w3⟩ := g.swing seq i 3 128 hi (by decide) (by decide) (by decide) (by omega)
    base z2 a2 b2 true m2 w2
  refine ⟨z3,a3,b3,?_,m3,w3⟩
  have st : (⟨1#usize,4#usize⟩ : Fast.Rng) = Fast.spanR 1 4 := by
    rw [Fast.spanR,sz (i := 1) (by decide),sz (i := 4) (by decide)]
  rw [st]
  simp only [Nat.reduceMul,Nat.reduceAdd,Bool.not_true,Bool.not_false] at e1 e2 e3
  rw [sz (i := 1024) (by decide)] at e1
  rw [sz (i := 128) (by decide)] at e3
  unfold call_once_loop0_loop0_loop0
  rw [loop.eq_1];simp only [e1,bind_ok]
  rw [loop.eq_1];simp only [e2,bind_ok]
  rw [loop.eq_1];simp only [e3,bind_ok]
  rw [loop.eq_1];simp only [call_once_loop0_loop0_loop0.body,Fast.stop,bind_ok,uncurry_apply_pair]
end Source.Desktop.Farm.Plot
#print axioms Source.Desktop.Farm.Plot.spin
