import Clients
open Aeneas Aeneas.Std Result
open SlincsV2EndToEnd SlincsV2Prob Sample Capped
namespace Source.Optimized.Loans
open Desktop Desktop.Farm rust_farms

/- A ghost output for each TLS borrow. In contrast to `Memory`, which may
   supply unrelated buffers for three separate loans, there is exactly one
   WOTS tile and one FORS workspace on this thread. They persist across calls.
   These instrumentations are checked against the *full* Rust worker results
   after projection, not just against the specified signature bytes. -/
structure Thread where
  tile : Tile
  wood : few_time.ForsTreeScratch

def Live (q : Thread) : Prop := Space q.tile

@[instance_reducible] def pool (q : Thread) : Pool := { upper := q.tile, lower := q.tile, forest := q.wood }

def memory (q : Thread) (h : Live q) : Memory := ⟨pool q,h,h⟩

noncomputable def start : Thread := ⟨fresh.val.upper,fresh.val.forest⟩

theorem live_start : Live start := fresh.ready.upper

theorem starts : prepare = ok (pool start) := by
  have e := fresh_ok
  have he : ∃ t z, prepare = ok (Pool.mk t t z) := by
    obtain ⟨t,u⟩ : ∃ x, rust_storage.one_time.WotsTileScratch.new = ok x := by
      unfold prepare at e
      cases ht : rust_storage.one_time.WotsTileScratch.new with
      | ret x => exact ⟨x,rfl⟩
      | div => simp only [ht,bind_div,div_not_ok] at e
      | vis eff k => simp only [ht,bind_vis,vis_not_ok] at e
    unfold prepare
    rw [u,bind_ok]
    obtain ⟨r,er⟩ : ∃ r, rust_storage.few_time.ForsTreeScratch.new_boxed = ok r := ⟨_,rfl⟩
    rw [er,bind_ok];exact ⟨_,_,rfl⟩
  obtain ⟨t,z,h⟩ := he
  have a := ok_injective (e.symm.trans h)
  rw [e,start,a];rfl

def erase {A S : Type} (z : Result (A × S)) : Result A := do
  let p ← z
  ok p.1

def retain {A S : Type} (s : S) (z : Result A) : Result (A × S) := do
  let a ← z
  ok (a,s)

theorem release {A S : Type} (s : S) (z : Result A) : erase (retain s z) = z := by
  simp only [erase,retain,Std.bind_assoc,bind_ok,Std.bind_pure]

theorem restore {A S : Type} {r : Result (A × S)} {a : A} (h : erase r = ok a) :
    ∃ s, r = ok (a,s) := by
  cases r with
  | ret p =>
    simp only [erase,bind_ok,ok.injEq] at h
    exact ⟨p.2,by rw [← h]⟩
  | vis eff k => simp only [erase,bind_vis,vis_not_ok] at h
  | div => simp only [erase,bind_div,div_not_ok] at h

theorem stored {A S : Type} {r : Result A} {a : A} {x y : S} (h : retain x r = ok (a,y)) : x = y := by
  cases r <;> simp only [retain,bind_ok,bind_vis,bind_div,vis_not_ok,div_not_ok,
    ok.injEq,Prod.mk.injEq] at h
  exact h.2

/-- Push projection through any effect-free trace prefix. -/
theorem before {A B S : Type} (x : Result A) (k : A → Result (B × S)) :
    erase (Std.bind x k) = Std.bind x (fun a => erase (k a)) := by
  exact Std.bind_assoc ..

variable [v : VectorOps] [t : TileOps]

abbrev upper := @one_time.build_top_cache.closure.Insts.CoreOpsFunctionFnOnceTupleMut7WotsTileScratchTuple.call_once

def fill (q : Thread) (sk : params.SecretKey) (p : Key) : Result (one_time.TopCache × Tile) := do
  let pub_bulk ← engine.HashEngine.new p engine.Dispatch.Bulk
  let pub_oc ← engine.HashEngine.new p engine.Dispatch.OnCore
  let i ← params.HOST_TOP_SLOTS
  let nodes ← alloc.vec.from_elem_global (core.clone.CloneArray 16#usize core.clone.CloneU8)
    (Std.Array.repeat 16#usize 0#u8) i
  let leaves ← alloc.vec.from_elem_global (core.clone.CloneArray 16#usize core.clone.CloneU8)
    (Std.Array.repeat 16#usize 0#u8) one_time.HOST_WOTS_TILE
  let i1 ← one_time.HOST_WOTS_TILE / 2#usize
  let parents ← alloc.vec.from_elem_global (core.clone.CloneArray 16#usize core.clone.CloneU8)
    (Std.Array.repeat 16#usize 0#u8) i1
  let r ← @upper v t (sk,pub_bulk,pub_oc,leaves,nodes,parents) q.tile
  retain r.2.2.2 do
    let nodes1 := r.2.1.2.2.2.2.1
    let i2 ← params.L2_LEAVES
    let i3 ← i2 / 4#usize
    let next_lvl ← alloc.vec.from_elem_global (core.clone.CloneArray 16#usize core.clone.CloneU8)
      (Std.Array.repeat 16#usize 0#u8) i3
    let iter ← core.ops.range.RangeInclusive.new 2#usize params.H_L2
    let nodes2 ← one_time.build_top_cache_loop iter pub_bulk pub_oc nodes1 next_lvl
    ok { nodes := nodes2 }

theorem project_fill (q : Thread) (sk : params.SecretKey) (p : Key) :
    erase (fill (v := v) (t := t) q sk p) = @one_time.build_top_cache v t (pool q) sk p := by
  simp only [fill,before,release,one_time.build_top_cache,one_time.WotsTileScratch.with,
    Std.bind_assoc,bind_ok]
  rfl

variable [B : blincs_verify.Engine]

abbrev sprout := @few_time.fors_sign_host.closure.Insts.CoreOpsFunctionFnOnceTupleMut11ForsTreeScratchTuple.call_once

def forest (q : Thread) (sk : params.SecretKey) (pk : params.PublicKey) (j : U32) (ds : Indices)
    (z : Signature) : Result ((Leaf × Signature) × few_time.ForsTreeScratch) := do
  let pub_bulk ← params.PublicKey.engine pk engine.Dispatch.Bulk
  let pub_oc ← params.PublicKey.engine pk engine.Dispatch.OnCore
  let roots := Std.Array.repeat 16#usize (Std.Array.repeat 16#usize 0#u8)
  let r ← @sprout B v (sk,j,pub_bulk,ds,z,pub_oc,roots) q.wood
  retain r.2.2 do
    let y := r.1.2.2.2.2.1
    let roots1 := r.2.1.2.2.2.2.2.2
    let a ← few_time.fold_fors_quad pub_oc j roots1
    ok (a,y)

omit t in
theorem project_forest (q : Thread) (sk : params.SecretKey) (pk : params.PublicKey) (j : U32) (ds : Indices)
    (z : Signature) : erase (forest (v := v) (B := B) q sk pk j ds z) =
      @few_time.fors_sign_host B v (pool q) sk pk j ds z := by
  simp only [forest,before,release,few_time.fors_sign_host,few_time.ForsTreeScratch.with,
    Std.bind_assoc,bind_ok]
  rfl
end Source.Optimized.Loans
#print axioms Source.Optimized.Loans.starts
#print axioms Source.Optimized.Loans.project_fill
#print axioms Source.Optimized.Loans.project_forest
