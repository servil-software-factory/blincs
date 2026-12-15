import QuadCtr
open Aeneas Aeneas.Std Result ControlFlow rust_lanes
open SlincsV2EndToEnd SlincsV2S1 SlincsV2Prob Sample Capped
namespace Source.Desktop.Farm.Chunk

/-- One simulation lemma checks all three 256-iteration fixed points. -/
theorem each {σ : Type} (f : Fast.Rng → σ → Result (ControlFlow (Fast.Rng × σ) σ))
    (live : Nat → σ → Prop) (x : σ) (hx : live 0 x)
    (step : ∀ i s, i < 256 → live i s → ∃ y, f (Fast.spanR i 256) s =
      ok (cont (Fast.spanR (i+1) 256,y)) ∧ live (i+1) y)
    (stop : ∀ s, f (Fast.spanR 256 256) s = ok (done s)) :
    ∃ y, loop (fun (r,a) => f r a) (⟨0#usize,256#usize⟩,x) = ok y ∧ live 256 y := by
  suffices ∀ r i, r+i = 256 → ∀ s, live i s →
      ∃ y, loop (fun (r,a) => f r a) (Fast.spanR i 256,s) = ok y ∧ live 256 y by
    simpa only [Fast.spanR,sz (i := 0) (by decide),sz (i := 256) (by decide)] using this 256 0 rfl x hx
  intro r;induction r with
  | zero =>
    intro i hi s hs
    have : i = 256 := by omega
    subst i;refine ⟨s,?_,hs⟩
    rw [loop.eq_1];simp only [stop s,bind_ok]
  | succ r ih =>
    intro i hi s hs
    obtain ⟨z,e,hz⟩ := step i s (by omega) hs
    obtain ⟨y,h,l⟩ := ih (i+1) (by omega) z hz
    refine ⟨y,?_,l⟩
    rw [loop.eq_1];simp only [e,bind_ok];exact h

variable (g : Chunk)

theorem pass0 (s : Scratch) (len : s.ctrs.val.length = 4096) :
    ∃ y, one_time.gen_wots_leaves_tile_loop0 ⟨0#usize,256#usize⟩ s (word g.l.val) (word g.t) (word g.start) =
      ok {s with ctrs := y} ∧ g.Stored 0 16 256 y := by
  let good := fun i (a : Scratch) => a = {s with ctrs := a.ctrs} ∧ g.Stored 0 16 i a.ctrs
  let f := one_time.gen_wots_leaves_tile_loop0.body (word g.l.val) (word g.t) (word g.start)
  have adv (i : Nat) (a : Scratch) (hi : i < 256) (r : good i a) :
      ∃ y, f (Fast.spanR i 256) a = ok (cont (Fast.spanR (i+1) 256,y)) ∧ good (i+1) y := by
    obtain ⟨d,put,e,l,w⟩ := vOpen a.ctrs (i*16) 16 (by rw [r.2.size];omega)
    obtain ⟨v,run,eq⟩ := g.sixteen i hi 16 0 rfl d l (Run.zero _ _ _)
    rw [Fast.spanR,sz (i := 0) (by decide),sz (i := 16) (by decide)] at run
    have ctr : params.t_wots_quad (word g.l.val) (word g.t) (word (g.start+i)) 0#u8 0#u8 =
        ok (g.ct 0 i 0) := g.first_ctr i 0 hi (by decide)
    have mul (j : Nat) (hj : j ≤ 256) :
        (word j : Usize) * 16#usize = ok (word (j*16) : Usize) := by
      rw [times _ _ (by omega) (by rw [valLit];omega),valLit]
    refine ⟨{a with ctrs := put v},?_,?_,r.2.more (by omega) (by rw [w,eq])⟩
    · simp only [f,one_time.gen_wots_leaves_tile_loop0.body,Fast.next i 256 hi (by decide),try16 i (by omega),
        core.result.Result.expect,g.addOffset i hi,ctr,mul i hi.le,Dyn.inc i (by omega),mul (i+1) hi,
        Nat.succ_mul,e,run,bind_ok,uncurry_apply_pair]
    · exact congrArg (fun u : Scratch => {u with ctrs := put v}) r.1
  have done (a : Scratch) : f (Fast.spanR 256 256) a = ok (done a) := by
    simp only [f,one_time.gen_wots_leaves_tile_loop0.body,Fast.stop,bind_ok,uncurry_apply_pair]
  obtain ⟨y,e,eq,r⟩ := each f good s ⟨rfl,len,by intro i h;omega⟩ adv done
  refine ⟨y.ctrs,?_,r⟩;rw [eq] at e;exact e

theorem pass1 (s : Counters) (len : s.val.length = 4096) :
    ∃ y, one_time.gen_wots_leaves_tile_loop1 ⟨0#usize,256#usize⟩ s (word g.l.val) (word g.t) (word g.start) =
      ok y ∧ g.Stored 1 4 256 y := by
  unfold one_time.gen_wots_leaves_tile_loop1
  apply each (one_time.gen_wots_leaves_tile_loop1.body (word g.l.val) (word g.t) (word g.start))
    (g.Stored 1 4) s ⟨len,by intro i h;omega⟩
  · intro i x hi r
    obtain ⟨d,put,e,l,w⟩ := vOpen x (i*4) 4 (by rw [r.size];omega)
    obtain ⟨a,b,c,y,u0,u1,u2,u3,eq⟩ := g.fourSlots i d l
    have ctr : params.t_wots_quad (word g.l.val) (word g.t) (word (g.start+i)) 1#u8 0#u8 =
        ok (g.ct 1 i 0) := g.first_ctr i 1 hi (by decide)
    have mul (j : Nat) (hj : j ≤ 256) :
        (word j : Usize) * 4#usize = ok (word (j*4) : Usize) := by
      rw [times _ _ (by omega) (by rw [valLit];omega),valLit]
    have q1 : g.ct 1 i 0 + 1#u64 = ok (g.ct 1 i 1) := g.add i 1 1 hi (by decide) (by decide)
    have q2 : g.ct 1 i 0 + 2#u64 = ok (g.ct 1 i 2) := g.add i 1 2 hi (by decide) (by decide)
    have q3 : g.ct 1 i 0 + 3#u64 = ok (g.ct 1 i 3) := g.add i 1 3 hi (by decide) (by decide)
    refine ⟨put y,?_,r.more (by omega) (by rw [w,eq])⟩
    simp only [one_time.gen_wots_leaves_tile_loop1.body,Fast.next i 256 hi (by decide),try16 i (by omega),
      core.result.Result.expect,g.addOffset i hi,ctr,mul i hi.le,Dyn.inc i (by omega),mul (i+1) hi,
      Nat.succ_mul,e,u0,q1,u1,q2,u2,q3,u3,bind_ok,uncurry_apply_pair]
  · intro x;simp only [one_time.gen_wots_leaves_tile_loop1.body,Fast.stop,bind_ok,uncurry_apply_pair]

theorem pass2 (s : Counters) (len : s.val.length = 4096) :
    ∃ y, one_time.gen_wots_leaves_tile_loop2 ⟨0#usize,256#usize⟩ s (word g.l.val) (word g.t) (word g.start) =
      ok y ∧ y.val.length = 4096 ∧ Run y.val 0 256 (fun i => g.ct 2 i 0) := by
  unfold one_time.gen_wots_leaves_tile_loop2
  apply each (one_time.gen_wots_leaves_tile_loop2.body (word g.l.val) (word g.t) (word g.start))
    (fun i x => x.val.length = 4096 ∧ Run x.val 0 i (fun i => g.ct 2 i 0)) s ⟨len,Run.zero _ _ _⟩
  · intro i x hi r
    have wi := wval (t := .Usize) (n := i) (small (by omega))
    obtain ⟨⟨old,f⟩,e,_,back⟩ := succeeds (alloc.vec.Vec.index_mut_usize_spec x (word i)
      (by rw [wi];change i < x.val.length;rw [r.1];omega))
    have ctr : params.t_wots_quad (word g.l.val) (word g.t) (word (g.start+i)) 2#u8 0#u8 =
        ok (g.ct 2 i 0) := g.first_ctr i 2 hi (by decide)
    refine ⟨f (g.ct 2 i 0),?_,?_,?_⟩
    · simp only [one_time.gen_wots_leaves_tile_loop2.body,Fast.next i 256 hi (by decide),try16 i (by omega),
        core.result.Result.expect,g.addOffset i hi,ctr,alloc.vec.Vec.index_mut_slice_index,e,
        bind_ok,uncurry_apply_pair]
    · rw [back,alloc.vec.Vec.set_val_eq,List.length_set,r.1]
    · rw [back,alloc.vec.Vec.set_val_eq,wi];exact run_add r.2 (by rw [r.1];omega)
  · intro x;simp only [one_time.gen_wots_leaves_tile_loop2.body,Fast.stop,bind_ok,uncurry_apply_pair]
end Source.Desktop.Farm.Chunk
#print axioms Source.Desktop.Farm.Chunk.pass0
#print axioms Source.Desktop.Farm.Chunk.pass1
#print axioms Source.Desktop.Farm.Chunk.pass2
