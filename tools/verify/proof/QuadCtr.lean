import TileBody
open Aeneas Aeneas.Std Result ControlFlow rust_lanes
open SlincsV2EndToEnd SlincsV2S1 SlincsV2Prob Sample Capped
namespace Source.Desktop.Farm.Chunk
abbrev Counters := V U64

theorem run_add {T} {f : Nat → T} {l : List T} {k : Nat} (a : Run l 0 k f) (h : k < l.length) :
    Run (l.set k (f k)) 0 (k+1) f := by
  intro i hi
  rw [Nat.zero_add,List.getElem?_set]
  by_cases eq : k = i
  · subst i;rw [ite_eq_left rfl,ite_eq_left h]
  · rw [ite_eq_right eq];simpa only [Nat.zero_add] using a i (by omega)

theorem loadU64 {f : Nat → U64} {s : S U64} {k : Nat} (a : Run s.val 0 k f) (h : k < s.val.length)
    (w : Usize) (hw : w.val = k) :
    ∃ y, Slice.update s w (f k) = ok y ∧ y.val.length = s.val.length ∧ Run y.val 0 (k+1) f := by
  refine ⟨s.set w (f k),?_,by simp [Slice.set_val_eq],?_⟩
  · obtain ⟨y,e,eq⟩ := succeeds (Slice.update_spec s w (f k) (by rw [hw];exact h))
    rw [e,eq]
  · rw [Slice.set_val_eq,hw];exact run_add a h

variable (g : Chunk)

def counter (h i q : Nat) := tWotsQuad g.l.val g.t (g.start+i) h q
def ct (h i q : Nat) : U64 := word (g.counter h i q)

theorem bound (i h q : Nat) (hi : i < 256) (hh : h < 3) (hq : q < 16) : g.counter h i q < 2^58 := by
  have := g.l.isLt;have := g.ht;have := g.room
  unfold counter tWotsQuad payWotsQuad;omega

theorem first_ctr (i h : Nat) (hi : i < 256) (hh : h < 3) :
    params.t_wots_quad (word g.l.val) (word g.t) (word (g.start+i)) (word h) 0#u8 = ok (g.ct h i 0) := by
  have l := wval (t := .U8) (n := g.l.val) (by change _ < 256;omega)
  have t := wval (t := .U32) (n := g.t) (by have := g.ht;change _ < 2^32;omega)
  have u := wval (t := .U16) (n := g.start+i) (by have := g.room;change _ < 2^16;omega)
  have v := wval (t := .U8) (n := h) (by change _ < 256;omega)
  rw [params.t_wots_quad,(Addresses.foldW _ _ _ _ _ (by rw [l];exact g.l.isLt) (by rw [t];exact g.ht)
    (by have := g.room;rw [u];omega) (by rw [v];omega) (by simp)).1,l,t,u,v,valLit];rfl

theorem add (i h q : Nat) (hi : i < 256) (hh : h < 3) (hq : q < 16) :
    g.ct h i 0 + (word q : U64) = ok (g.ct h i q) := by
  have := g.bound i h 0 hi hh (by decide)
  have wc := wval (t := .U64) (n := g.counter h i 0) (by change _ < 2^64;omega)
  have wq := wval (t := .U64) (n := q) (by change _ < 2^64;omega)
  unfold ct
  rw [addW _ _ (by rw [wc,wq];change _ < 2^64;omega),wc,wq,
    show g.counter h i 0+q = g.counter h i q by unfold counter tWotsQuad payWotsQuad;omega]

theorem sixteen (i : Nat) (hi : i < 256) (r k : Nat) (hk : k+r = 16) (s : S U64)
    (len : s.val.length = 16) (live : Run s.val 0 k (g.ct 0 i)) :
    ∃ y, one_time.gen_wots_leaves_tile_loop0_loop0 (Fast.spanR k 16) (g.ct 0 i 0) s = ok y ∧
      y.val = line 16 (g.ct 0 i) := by
  induction r generalizing k s with
  | zero =>
    have : k = 16 := by omega
    subst k;refine ⟨s,?_,live.exact len⟩
    unfold one_time.gen_wots_leaves_tile_loop0_loop0;rw [loop.eq_1]
    simp only [one_time.gen_wots_leaves_tile_loop0_loop0.body,Fast.stop,bind_ok,uncurry_apply_pair]
  | succ r ih =>
    have lt : k < 16 := by omega
    obtain ⟨x,put,l,next⟩ := loadU64 live (by omega) (word k) (wval (small (by omega)))
    obtain ⟨y,e,a⟩ := ih (k+1) (by omega) x (l.trans len) next
    have step : one_time.gen_wots_leaves_tile_loop0_loop0.body (g.ct 0 i 0) (Fast.spanR k 16) s =
        ok (cont (Fast.spanR (k+1) 16,x)) := by
      simp only [one_time.gen_wots_leaves_tile_loop0_loop0.body,Fast.next _ _ lt (by decide),
        try64 k (by omega),core.result.Result.expect,g.add i 0 k hi (by decide) lt,put,bind_ok,uncurry_apply_pair]
    refine ⟨y,?_,a⟩
    unfold one_time.gen_wots_leaves_tile_loop0_loop0;rw [loop.eq_1];simp only [step,bind_ok];exact e

theorem fourSlots (i : Nat) (s : S U64) (len : s.val.length = 4) :
    ∃ a b c y, Slice.update s 0#usize (g.ct 1 i 0) = ok a ∧
      Slice.update a 1#usize (g.ct 1 i 1) = ok b ∧
      Slice.update b 2#usize (g.ct 1 i 2) = ok c ∧
      Slice.update c 3#usize (g.ct 1 i 3) = ok y ∧ y.val = line 4 (g.ct 1 i) := by
  obtain ⟨a,e1,l1,r1⟩ := loadU64 (Run.zero s.val 0 (g.ct 1 i)) (by omega) 0#usize rfl
  obtain ⟨b,e2,l2,r2⟩ := loadU64 r1 (by omega) 1#usize rfl
  obtain ⟨c,e3,l3,r3⟩ := loadU64 r2 (by omega) 2#usize rfl
  obtain ⟨y,e4,l4,r4⟩ := loadU64 r3 (by omega) 3#usize rfl
  exact ⟨a,b,c,y,e1,e2,e3,e4,r4.exact (by omega)⟩

structure Stored (h m n : Nat) (v : Counters) : Prop where
  size : v.val.length = 4096
  has : ∀ i, i < n → Run v.val (i*m) m (g.ct h i)

variable {g}

theorem Stored.more {h m i : Nat} {x y : Counters} (s : g.Stored h m i x)
    (hi : i*m+m ≤ 4096) (e : y.val = x.val.setSlice! (i*m) (line m (g.ct h i))) :
    g.Stored h m (i+1) y := by
  refine ⟨by rw [e,List.length_setSlice!,s.size],?_⟩
  intro j hj;rw [e]
  by_cases eq : j = i
  · subst j;exact run_set _ _ _ _ (by rwa [s.size])
  · have le := Nat.mul_le_mul_right m (show j+1 ≤ i by omega)
    rw [Nat.succ_mul] at le
    exact (s.has j (by omega)).keep _ _ (by rwa [s.size,line_len]) (Or.inl le)
end Source.Desktop.Farm.Chunk
#print axioms Source.Desktop.Farm.Chunk.sixteen
