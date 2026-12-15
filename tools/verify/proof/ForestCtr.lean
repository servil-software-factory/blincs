import FirstPhase
open Aeneas Aeneas.Std Result ControlFlow rust_farms
open SlincsV2EndToEnd SlincsV2S1 SlincsV2Prob Sample Capped
namespace Source.Desktop.Farm

theorem try64 (x : Nat) (h : x < 2^32) :
    U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from (word x) = ok (.Ok (word x)) := by
  have e : (word x : Usize).val = x := wval (small h)
  rw [U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from,narrow _ (by rw [e];change _ < 2^64;omega),e]

theorem limitMul (i n : Nat) (hi : i ≤ 16) (hn : n ≤ 4096) : i*n ≤ 65536 := by
  exact Nat.mul_le_mul hi hn

theorem sizeMul (i n : Nat) (hi : i ≤ 16) (hn : n ≤ 4096) :
    (word i : Usize) * (word n : Usize) = ok (word (i*n) : Usize) := by
  have wn := wval (t := .Usize) (n := n) (small (by omega))
  have := limitMul i n hi hn
  rw [times _ _ (by omega) (by rw [wn];omega),wn]

theorem nextCell {T : Type} {cap : Usize} {x : A T cap} {k : Nat} {f : Nat → T}
    (h : Run x.val 0 k f) (hk : k < cap.val) :
    ∃ y, Std.Array.update x (word k) (f k) = ok y ∧ Run y.val 0 (k+1) f := by
  have e : (word k : Usize).val = k := wval (lt_trans hk cap.hBounds)
  let y := Std.Array.from (n := cap) (x.val.set k (f k)) (by simp)
  refine ⟨y,by simp [Std.Array.update,y,e,hk],?_⟩
  intro i hi
  simp only [y,Std.Array.from_val,List.getElem?_set,Nat.zero_add]
  split
  · subst i;rw [ite_eq_left (by rw [x.property];exact hk)]
  · simpa only [Nat.zero_add] using h i (by omega)

namespace Plot
open rust_farms.few_time.fors_sign_host.closure.Insts.CoreOpsFunctionFnOnceTupleMut11ForsTreeScratchTuple
abbrev Ctrs := A U64 1024#usize
variable (g : Plot)

def addr (h n : Nat) := grid n (fun i u => tForsNode g.j i h u)
def words (h n j : Nat) : U64 := word (g.addr h n j)

theorem safeC {h n j : Nat} (hh : h ≤ 11) (hn : 0 < n) (hn' : n ≤ 64) (hj : j < 16*n) :
    g.addr h n j < 2^58 := by
  have a := (Nat.div_lt_iff_lt_mul hn).mpr hj
  have b := Nat.mod_lt j hn
  have := g.hj
  simp only [addr,grid,tForsNode,payForsNode];omega

theorem plusC (h n i u : Nat) (hh : h ≤ 11) (hn : n ≤ 64) (hi : i < 16) (hu : u < n) :
    (word (tForsNode g.j i h 0) : U64) + (word u : U64) = ok (g.words h n (i*n+u)) := by
  have := g.hj
  have b := wval (t := .U64) (n := tForsNode g.j i h 0) (by unfold tForsNode payForsNode;change _ < 2^64;omega)
  have a := wval (t := .U64) (n := u) (by change _ < 2^64;omega)
  rw [addW _ _ (by rw [b,a];unfold tForsNode payForsNode;change _ < 2^64;omega),b,a,words,addr,cell _ _ hu]
  rw [show tForsNode g.j i h 0 + u = tForsNode g.j i h u by unfold tForsNode payForsNode;omega]

theorem segmentC (h n i : Nat) (hh : h ≤ 11) (hn : n ≤ 64) (hi : i < 16)
    (sc : Scratch) (r u : Nat) (hu : u+r = n) (hc : Run sc.top_ctrs.val 0 (i*n+u) (g.words h n)) :
    ∃ cs : Ctrs, call_once_loop1_loop0_loop0 (Fast.spanR u n) sc (word n) (word i) (word (tForsNode g.j i h 0)) =
      ok {sc with top_ctrs := cs} ∧ Run cs.val 0 (i*n+n) (g.words h n) := by
  induction r generalizing u sc with
  | zero =>
    have : u = n := by omega
    subst u
    refine ⟨sc.top_ctrs,?_,hc⟩
    unfold call_once_loop1_loop0_loop0;rw [loop.eq_1]
    simp only [call_once_loop1_loop0_loop0.body,Fast.stop,bind_ok,uncurry_apply_pair]
  | succ r ih =>
    have bound : i*n+u < 16*n := inside hi (by omega)
    obtain ⟨cs,e,d⟩ := nextCell hc (by rw [valLit];omega)
    obtain ⟨y,he,hf⟩ := ih {sc with top_ctrs := cs} (u+1) (by omega) d
    refine ⟨y,?_,hf⟩
    have step : call_once_loop1_loop0_loop0.body (word n) (word i) (word (tForsNode g.j i h 0))
        (Fast.spanR u n) sc = ok (cont (Fast.spanR (u+1) n,{sc with top_ctrs := cs})) := by
      simp only [call_once_loop1_loop0_loop0.body,Fast.next u n (by omega) (by omega),try64 u (by omega),
        core.result.Result.expect,g.plusC h n i u hh hn hi (by omega),sizeMul i n (by omega) (by omega),
        Top.sizePlus (i*n) u (by omega),e,bind_ok,uncurry_apply_pair]
    unfold call_once_loop1_loop0_loop0;rw [loop.eq_1];simp only [step,bind_ok];exact he

theorem allC (h n : Nat) (hh : h ≤ 11) (hn : n ≤ 64)
    (sc : Scratch) (r i : Nat) (hi : i+r = 16) (hc : Run sc.top_ctrs.val 0 (i*n) (g.words h n)) :
    ∃ cs : Ctrs, call_once_loop1_loop0 (Fast.spanR i 16) (word g.j) sc (word n) (word h) =
      ok {sc with top_ctrs := cs} ∧ Run cs.val 0 (16*n) (g.words h n) := by
  induction r generalizing i sc with
  | zero =>
    have : i = 16 := by omega
    subst i
    refine ⟨sc.top_ctrs,?_,hc⟩
    unfold call_once_loop1_loop0;rw [loop.eq_1]
    simp only [call_once_loop1_loop0.body,Fast.stop,bind_ok,uncurry_apply_pair]
  | succ r ih =>
    obtain ⟨cs,e,d⟩ := g.segmentC h n i hh hn (by omega) sc n 0 (by omega) hc
    rw [← Nat.succ_mul] at d
    obtain ⟨y,he,hf⟩ := ih {sc with top_ctrs := cs} (i+1) (by omega) d
    refine ⟨y,?_,hf⟩
    have ilt : i < 16 := by omega
    have step : call_once_loop1_loop0.body (word g.j) (word n) (word h) (Fast.spanR i 16) sc =
        ok (cont (Fast.spanR (i+1) 16,{sc with top_ctrs := cs})) := by
      rw [Fast.spanR,sz (i := 0) (by decide)] at e
      simp only [call_once_loop1_loop0.body,Fast.next _ _ ilt (by decide),try8 i (by omega),
        core.result.Result.expect,g.ctr i h ilt hh,e,bind_ok,uncurry_apply_pair]
    unfold call_once_loop1_loop0;rw [loop.eq_1];simp only [step,bind_ok];exact he

theorem counters (h n : Nat) (hh : h ≤ 11) (hn : n ≤ 64) (sc : Scratch) :
    ∃ cs : Ctrs, call_once_loop1_loop0 ⟨0#usize,params.FORS_K⟩ (word g.j) sc (word n) (word h) =
      ok {sc with top_ctrs := cs} ∧ Run cs.val 0 (16*n) (g.words h n) := by
  have e := g.allC h n hh hn sc 16 0 rfl (by rw [Nat.zero_mul];exact Run.zero _ _ _)
  simpa only [Fast.spanR,params.FORS_K,sz (i := 0) (by decide),sz (i := 16) (by decide)] using e
end Plot
end Source.Desktop.Farm
#print axioms Source.Desktop.Farm.Plot.counters
