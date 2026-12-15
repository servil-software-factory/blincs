import DigitLaw
import Lanes.Funs
open Aeneas Aeneas.Std Result ControlFlow rust_lanes
open SlincsV2EndToEnd SlincsV2S1 SlincsV2Prob Sample Capped
namespace Source.Desktop.Farm.Chain

theorem sameLast (a : Band) (d : Digits) (s : S U8) :
    one_time.active_tile_loop1 (iter d 0) s a = one_time.active_tile_loop0_loop0 (iter d 0) s 0#u8 a := by rfl'

theorem off (i : Nat) (hi : i < 8192) : (word i : Usize) * params.N = ok (word (i*16) : Usize) := by
  rw [show params.N = rust_farms.params.N by rfl'];exact off16 i hi

variable (g : Chain)

def exposed (h n c : Nat) := g.cut c < h ∨ (g.cut c = h ∧ c < n)

theorem matchCut {d : Digits} (r : g.Reads d) (i : Fin 64) (h : Nat) (hh : h ≤ 4) :
    (elt d i = (word (4-h) : U8)) = (g.cut i.val = h) := by
  have e := g.atDigit r i
  apply propext;constructor
  · intro eq;rw [eq,wval (show 4-h < 256 by omega)] at e;omega
  · intro eq;apply asWord;omega

theorem captureOne (h : Nat) (hh : h ≤ 4) (d : Digits) (r : g.Reads d) (a : Band)
    (live : Run a.val 0 64 (cells (g.point h))) (i : Fin 64) (s : S U8) (f : g.Filled s (g.exposed h i.val)) :
    ∃ z, one_time.active_tile_loop0_loop0.body (word (4-h)) a (iter d i.val) s =
      ok (cont (iter d (i.val+1),z)) ∧ g.Filled z (g.exposed h (i.val+1)) := by
  have hi := i.isLt
  by_cases hit : g.cut i.val = h
  · let x := buffer (n := 16#usize) (g.answer i.val)
    have get : Std.Array.index_usize a (word i.val) = ok x := by
      unfold x;rw [answer,hit]
      exact live.read _ hi _ (by rw [Nat.zero_add];exact wval (Source.small (by omega)))
    obtain ⟨dst,back,e,c,w⟩ := sink s f.len i.val hi x
    refine ⟨back x.to_slice,?_,f.next hi w ?_⟩
    · simp only [one_time.active_tile_loop0_loop0.body,advance d i,g.matchCut r i h hh,hit,↓reduceIte,
        off _ (show i.val < 8192 by omega),Dyn.inc i.val (by omega),off _ (show i.val+1 < 8192 by omega),
        e,get,c,Std.lift,bind_ok,uncurry_apply_pair]
    · intro a _ ha;unfold exposed at ha ⊢;omega
  · refine ⟨s,?_,f.into ?_⟩
    · simp only [one_time.active_tile_loop0_loop0.body,advance d i,g.matchCut r i h hh,hit,↓reduceIte,
        bind_ok,uncurry_apply_pair]
    · intro c _ hc
      unfold exposed at hc ⊢
      by_cases eq : c = i.val
      · subst c;omega
      · omega

theorem inspect (h : Nat) (hh : h ≤ 4) (d : Digits) (r : g.Reads d) (a : Band)
    (live : Run a.val 0 64 (cells (g.point h))) (n i : Nat) (hi : i+n = 64)
    (s : S U8) (f : g.Filled s (g.exposed h i)) :
    ∃ z, one_time.active_tile_loop0_loop0 (iter d i) s (word (4-h)) a = ok z ∧
      g.Filled z (fun c => g.cut c < h+1) := by
  induction n generalizing s i with
  | zero =>
    have : i = 64 := by omega
    subst i
    refine ⟨s,?_,f.into ?_⟩
    · have e := end_iter d;rw [valLit] at e
      unfold one_time.active_tile_loop0_loop0;rw [loop.eq_1]
      simp only [one_time.active_tile_loop0_loop0.body,e,bind_ok,uncurry_apply_pair]
    · intro c hc hcut;unfold exposed;omega
  | succ n ih =>
    obtain ⟨y,ey,next⟩ := g.captureOne h hh d r a live ⟨i,by omega⟩ s f
    obtain ⟨z,e,hz⟩ := ih (i+1) (by omega) y next
    refine ⟨z,?_,hz⟩
    unfold one_time.active_tile_loop0_loop0;rw [loop.eq_1];simp only [ey,bind_ok];exact e

theorem scan (h : Nat) (hh : h ≤ 4) (d : Digits) (r : g.Reads d) (a : Band)
    (live : Run a.val 0 64 (cells (g.point h))) (s : S U8) (f : g.Filled s (fun c => g.cut c < h)) :
    ∃ z, one_time.active_tile_loop0_loop0 (iter d 0) s (word (4-h)) a = ok z ∧
      g.Filled z (fun c => g.cut c < h+1) := by
  apply g.inspect h hh d r a live 64 0 rfl s
  exact f.into (by intro i _ e;unfold exposed at e;omega)

/-- One 64-lane wave at step h. It must finish all lanes even if that
    lane's signature element was already written in an earlier wave. -/
theorem roll [v : VectorOps] (law : Strided v g.H) (h : Nat) (hh : h < 4) (a b : Band)
    (ha : Run a.val 0 64 (cells (g.point h))) :
    ∃ z, engine.HashEngine.compress_chains_16_strided ⟨g.p⟩ a.to_slice
      (word (tWotsCh g.l.val g.t g.u 0 h)) 4#u32 1#u32 b.to_slice = ok z ∧
      Run (b.from_slice z).val 0 64 (cells (g.point (h+1))) := by
  have := g.ht;have := g.hu;have := g.l.isLt
  let c := tWotsCh g.l.val g.t g.u 0 h
  obtain ⟨z,call,eq⟩ := applyStride law g.p 64 c 4#u32 1#u32 (g.point h) a.to_slice b.to_slice
    (by rw [Std.Array.val_to_slice,ha.exact a.property]) (by simp) (by decide) (by decide)
    (.inr rfl) (by decide) (by decide) (by rw [valLit,valLit];unfold c tWotsCh payWotsCh;omega)
  refine ⟨z,call,?_⟩
  have steps (i : Nat) : iter16 g.H (bytes g.p) (c+i*4#u32.val) 1#u32.val (g.point h i) = g.point (h+1) i := by
    rw [valLit,show c+i*4 = g.ctr i+h by unfold c ctr tWotsCh payWotsCh;omega]
    unfold point iter16
    rw [chainIter_split _ 0 h 1,Nat.zero_add];rfl
  rw [Std.Array.from_slice_val _ _ (by rw [eq,line_len];rfl),eq,funext steps]
  exact full _ _
end Source.Desktop.Farm.Chain
#print axioms Source.Desktop.Farm.Chain.scan
#print axioms Source.Desktop.Farm.Chain.roll
