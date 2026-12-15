import Raise
open Aeneas Aeneas.Std Result ControlFlow rust_farms
open SlincsV2EndToEnd SlincsV2Prob Sample Capped
namespace Source.Desktop.Farm.Top
variable {H : Short} {D : Long} [v : VectorOps]

theorem up (seq : Sequential v H) (D : Long) (k : Seed) (p : Key) (r h : Nat)
    (lo : 2 ≤ h) (hi : h+r = 15) (x tmp : Bank)
    (l : Levels (packed H D) k (bytes p) h x) (len : tmp.val.length = 4096) :
    ∃ y, one_time.build_top_cache_loop (upto h) ⟨p⟩ ⟨p⟩ x tmp = ok y ∧
      Heap (packed H D) k (bytes p) ⟨y⟩ := by
  induction r generalizing h x tmp with
  | zero =>
    have eq : h = 15 := by omega
    subst h
    refine ⟨x,?_,completed l⟩
    unfold one_time.build_top_cache_loop;rw [loop.eq_1]
    simp only [one_time.build_top_cache_loop.body,exhausted,bind_ok,uncurry_apply_pair]
  | succ r ih =>
    obtain ⟨x1,z,e,l1,lz⟩ := ascend seq D k p h lo (by omega) x tmp l len
    obtain ⟨y,stop,last⟩ := ih (h+1) (by omega) (by omega) x1 z l1 lz
    refine ⟨y,?_,last⟩
    unfold one_time.build_top_cache_loop;rw [loop.eq_1];simp only [e,bind_ok];exact stop

variable [t : TileOps] [q : Pool]

/-- Full default-feature, unedited cache builder. Includes Rust's 64-tile
    fill, the second loop of height 2..=14, and the physical slot map. -/
theorem build (seq : Sequential v H) (tiles : Tiles t (packed H D)) (ready : Ready q)
    (sk : params.SecretKey) (p : Key) :
    ∃ x : Bank, one_time.build_top_cache sk p = ok ⟨x⟩ ∧
      Heap (packed H D) (bytes sk.sk_seed) (bytes p) ⟨x⟩ := by
  obtain ⟨x,hx,lx⟩ := allocate 32768#usize
  obtain ⟨a,ha,la⟩ := allocate one_time.HOST_WOTS_TILE
  obtain ⟨b,hb,lb⟩ := allocate 128#usize
  obtain ⟨tmp,ht,lt⟩ := allocate 4096#usize
  have quarter : 16384#usize / 4#usize = ok 4096#usize := size_div _ _ _ (by simp) rfl
  have start : core.ops.range.RangeInclusive.new 2#usize params.H_L2 = ok (upto 2) := by
    unfold params.H_L2;rw [core.ops.range.RangeInclusive.new,upto,show min 2 14 = 2 by decide,
      sz (i := 2) (by decide)];rfl
  rw [one_time.HOST_WOTS_TILE] at la
  obtain ⟨a',x',b',e,l⟩ := bottom seq tiles ready sk p a x b la lx lb
  obtain ⟨y,hy,oky⟩ := up seq D (bytes sk.sk_seed) p 13 2 (by decide) rfl x' tmp l lt
  refine ⟨y,?_,oky⟩
  dsimp only [pack] at e
  simp only [one_time.build_top_cache,new,slots,hx,ha,half,hb,bind_ok,e,leaf_count,quarter,ht,start]
  change (do
    let z ← one_time.build_top_cache_loop (upto 2) ⟨p⟩ ⟨p⟩ x' tmp
    ok (one_time.TopCache.mk z)) = _
  rw [hy,bind_tc_ok]

/-- Eliminate the worker calling convention at the Signet boundary. -/
theorem builds (B : blincs_verify.Engine) (seq : Sequential v H) (tiles : Tiles t (packed H D)) (ready : Ready q) :
    Builds (wire B v t q) (packed H D) := by
  intro sk p
  obtain ⟨x,e,hx⟩ := build seq tiles ready (lowerKey sk) p
  refine ⟨⟨x⟩,?_,hx⟩
  change (do
    let c ← one_time.build_top_cache (lowerKey sk) p
    ok (rust_host.one_time.TopCache.mk c.nodes)) = _
  rw [e,bind_tc_ok]
end Source.Desktop.Farm.Top
#print axioms Source.Desktop.Farm.Top.build
#print axioms Source.Desktop.Farm.Top.builds
