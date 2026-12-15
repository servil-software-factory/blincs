import Sowing
open Aeneas Aeneas.Std Result ControlFlow rust_farms
open SlincsV2EndToEnd SlincsV2Prob Sample Capped
namespace Source.Desktop.Farm.Top
open rust_farms.one_time.build_top_cache.closure.Insts.CoreOpsFunctionFnOnceTupleMut7WotsTileScratchTuple

/-- Rows 0 through `h-1` are finished, in the actual physical heap. -/
structure Levels (P : Prim Msg) (k p : Seed) (h : Nat) (x : Bank) : Prop where
  size : x.val.length = 32768
  row : ∀ d, d < h → Run x.val (2^(14-d)) (2^(14-d)) (cells (topNode P k p d))

theorem level2 {P : Prim Msg} {k p : Seed} {x : Bank} (s : Sown P k p 64 x) : Levels P k p 2 x := by
  refine ⟨s.size,?_⟩
  intro d lt
  rcases (show d = 0 ∨ d = 1 by omega) with rfl|rfl
  · exact s.leaves
  · exact s.parents

theorem completed {P : Prim Msg} {k p : Seed} {x : Bank} (s : Levels P k p 15 x) : Heap P k p ⟨x⟩ where
  size := s.size
  node h u hh hu := s.row h (by omega) u hu

theorem extend_row {P : Prim Msg} {k p : Seed} {h : Nat} {x y : Bank} (s : Levels P k p h x)
    (h0 : 2 ≤ h) (h1 : h ≤ 14)
    (e : y.val = x.val.setSlice! (2^(14-h)) (line (2^(14-h)) (cells (topNode P k p h)))) :
    Levels P k p (h+1) y := by
  have hn : 2^(14-h) ≤ 4096 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 14-h ≤ 12)
  constructor
  · rw [e,List.length_setSlice!,s.size]
  intro d hd;rw [e]
  by_cases eq : d = h
  · subst d;exact run_set _ _ _ _ (by rw [s.size];omega)
  have lt : 2^(14-h+1) ≤ 2^(14-d) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.pow_succ] at lt
  exact (s.row d (by omega)).keep _ _ (by rw [s.size,line_len];omega) (by rw [line_len];omega)

theorem leaf_count : params.L2_LEAVES = ok 16384#usize := by
  unfold params.L2_LEAVES params.H_L2
  rw [shl _ _ (by rw [valLit,UScalarTy.Usize_numBits_eq];rcases System.Platform.numBits_eq with e|e <;> omega),
      valLit,valLit,show (1 <<< 14 : Nat) = 16384 from rfl,sz (i := 16384) (by decide)]

theorem slots : params.HOST_TOP_SLOTS = ok 32768#usize := by
  unfold params.HOST_TOP_SLOTS
  rw [leaf_count,bind_ok,size_mul _ _ 32768#usize rfl]

theorem count : 16384#usize / one_time.HOST_WOTS_TILE = ok 64#usize := by
  unfold one_time.HOST_WOTS_TILE;exact size_div _ _ _ (by simp) rfl

variable {H : Short} {D : Long} [v : VectorOps] [t : TileOps]

theorem all (seq : Sequential v H) (tiles : Tiles t (packed H D))
    (sk : params.SecretKey) (p : Key) (r i : Nat) (hi : i+r = 64)
    (a x b : Bank) (sc : Tile) (ha : a.val.length = 256) (hb : b.val.length = 128)
    (ready : Space sc) (st : Sown (packed H D) (bytes sk.sk_seed) (bytes p) i x) :
    ∃ a' x' b' sc', call_once_loop (Fast.spanR i 64) sk ⟨p⟩ ⟨p⟩ a x b sc = ok (a',x',b',sc') ∧
    Levels (packed H D) (bytes sk.sk_seed) (bytes p) 2 x' ∧ Space sc' := by
  induction r generalizing i a x b sc with
  | zero =>
    have eq : i = 64 := by omega
    subst i
    refine ⟨a,x,b,sc,?_,level2 st,ready⟩
    unfold call_once_loop;rw [loop.eq_1];simp only [call_once_loop.body,Fast.stop,bind_ok,uncurry_apply_pair]
  | succ r ih =>
    obtain ⟨a1,x1,b1,sc1,step,l1,l2,room,done⟩ := plant seq tiles sk p i (by omega) a x b sc ha hb ready st
    obtain ⟨a',x',b',sc',e,last,h⟩ := ih (i+1) (by omega) a1 x1 b1 sc1 l1 l2 room done
    refine ⟨a',x',b',sc',?_,last,h⟩
    unfold call_once_loop;rw [loop.eq_1];simp only [step,bind_ok];exact e

def pack (sk : params.SecretKey) (p : Key) (a x b : Bank) : Build := (sk,⟨p⟩,⟨p⟩,a,x,b)

theorem bottom [q : Pool] (seq : Sequential v H) (tiles : Tiles t (packed H D)) (ready : Ready q)
    (sk : params.SecretKey) (p : Key) (a x b : Bank) (ha : a.val.length = 256)
    (hx : x.val.length = 32768) (hb : b.val.length = 128) :
    ∃ a' x' b', one_time.WotsTileScratch.with
      one_time.build_top_cache.closure.Insts.CoreOpsFunctionFnOnceTupleMut7WotsTileScratchTuple
      (pack sk p a x b) = ok ((),pack sk p a' x b,pack sk p a x' b,pack sk p a x b') ∧
      Levels (packed H D) (bytes sk.sk_seed) (bytes p) 2 x' := by
  obtain ⟨a',x',b',sc',e,l,_⟩ := all seq tiles sk p 64 0 rfl a x b q.upper ha hb ready.upper
    ⟨hx,Run.zero _ _ _,Run.zero _ _ _⟩
  simp only [Fast.spanR,sz (i := 0) (by decide),sz (i := 64) (by decide)] at e
  have ec : call_once (pack sk p a x b) q.upper =
      ok (pack sk p a' x b,pack sk p a x' b,pack sk p a x b',sc') := by
    simp only [call_once,pack,leaf_count,bind_ok,count,e,uncurry_apply_pair]
  refine ⟨a',x',b',?_,l⟩
  change (do
    let u ← call_once (pack sk p a x b) q.upper
    ok ((),u.1,u.2.1,u.2.2.1)) = _
  rw [ec,bind_tc_ok]
end Source.Desktop.Farm.Top
#print axioms Source.Desktop.Farm.Top.bottom
