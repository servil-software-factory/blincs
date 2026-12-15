import ForestCtr
open Aeneas Aeneas.Std Result ControlFlow rust_farms
open SlincsV2EndToEnd SlincsV2Prob Sample Capped
namespace Source.Desktop.Farm.Plot
open rust_farms.few_time.fors_sign_host.closure.Insts.CoreOpsFunctionFnOnceTupleMut11ForsTreeScratchTuple

variable (g : Plot)

def Rows (h n : Nat) (x : List Leaf) := ∀ i : Nat, i < 16 → Run x (i*n) n (cells (g.tree i h))

def fromSide (flag : Bool) (sc : Scratch) := if flag then sc.top_a.val else sc.top_b.val

def putOne (flag : Bool) := if flag then call_once_loop1_loop1.body else call_once_loop1_loop2.body
def putAll (flag : Bool) := if flag then call_once_loop1_loop1 else call_once_loop1_loop2

theorem put_eq (flag : Bool) (it : Enum U16) (z : Signature) (sc : Scratch) (n h : Usize) :
    putAll flag it z sc n h =
      loop (fun (q : Enum U16 × Signature) => putOne flag sc n h q.1 q.2) (it,z) := by
  cases flag <;> rfl

theorem topStep (h n : Nat) (hh : h < 11) (hn : n = 2^(11-h)) (le : n ≤ 128)
    (flag : Bool) (sc : Scratch) (base z : Signature) (i : Fin 16)
    (spec : g.Rows h n (fromSide flag sc)) (hz : g.Marks base z (high h i.val)) :
    ∃ y, putOne flag sc (word n) (word h) (iter g.ds i.val) z = ok (cont (iter g.ds (i.val+1),y)) ∧
      g.Marks base y (high h (i.val+1)) := by
  have hi := i.isLt
  have hu := g.target i
  have div : g.d i / 2^h < n := by
    rw [hn,Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),← Nat.pow_add,Nat.sub_add_cancel (by omega)]
    exact hu
  have hs : Lookup.sib (g.d i / 2^h) < n := by
    rw [hn,show 11-h = 11-h-1+1 by omega] at div ⊢;exact Lookup.sib_lt div
  have bound : i.val*n + Lookup.sib (g.d i/2^h) < 16*n := inside hi hs
  obtain ⟨s,f,e,c,hey⟩ := g.stamp z i (h+1) hi (by omega)
  let out := buffer (n := 16#usize) (g.item i (h+1))
  have idx : core.convert.num.FromUsizeU16.from (elt g.ds i) = word (g.d i) := by
    rw [d,Fast.pos_fin];apply asWord;simp
  have a := Farm.sizeMul i n (by omega) (by omega)
  have b := Top.sizePlus (i.val*n) (Lookup.sib (g.d i/2^h)) (by omega)
  have d0 := Dyn.shift (g.d i) h (by omega) (by omega)
  have d1 := Lookup.sibling (g.d i/2^h) (by omega)
  refine ⟨f out.to_slice,?_,hz.add hi (show h+1 < 12 by omega) hey ?_⟩
  · have wi : (word (i.val*n+Lookup.sib (g.d i/2^h)) : Usize).val = i.val*n+Lookup.sib (g.d i/2^h) := wval (small (by omega))
    cases flag with
    | false =>
      have row : Run sc.top_b.val (i.val*n) n (cells (g.tree i h)) := spec i hi
      have get := row.read _ hs _ wi
      change Std.Array.index_usize sc.top_b _ = ok out at get
      unfold out at get ⊢
      simp only [putOne,Bool.false_eq_true,↓reduceIte,call_once_loop1_loop2.body,advance g.ds i,Std.lift,
        idx,d0,d1,fLen,by192 i hi,fOff,fBase i hi,addHeight h hh,off16 (h+1) (by omega),offset i h hi hh,
        addNode i (h+1) hi (by omega),e,a,b,get,c,bind_ok,uncurry_apply_pair]
    | true =>
      have row : Run sc.top_a.val (i.val*n) n (cells (g.tree i h)) := spec i hi
      have get := row.read _ hs _ wi
      change Std.Array.index_usize sc.top_a _ = ok out at get
      unfold out at get ⊢
      simp only [putOne,↓reduceIte,call_once_loop1_loop1.body,advance g.ds i,Std.lift,
        idx,d0,d1,fLen,by192 i hi,fOff,fBase i hi,addHeight h hh,off16 (h+1) (by omega),offset i h hi hh,
        addNode i (h+1) hi (by omega),e,a,b,get,c,bind_ok,uncurry_apply_pair]
  · intro x y _ _ key;unfold high at key ⊢;omega

theorem putPaths (h n : Nat) (hh : h < 11) (hn : n = 2^(11-h)) (le : n ≤ 128)
    (flag : Bool) (sc : Scratch) (base z : Signature) (r i : Nat) (hi : i+r = 16)
    (spec : g.Rows h n (fromSide flag sc)) (hz : g.Marks base z (high h i)) :
    ∃ y, putAll flag (iter g.ds i) z sc (word n) (word h) = ok (y,sc) ∧ g.Marks base y (high (h+1) 0) := by
  induction r generalizing z i with
  | zero =>
    have : i = 16 := by omega
    subst i
    refine ⟨z,?_,hz.more ?_⟩
    · rw [put_eq,loop.eq_1]
      have e := end_iter g.ds;rw [valLit] at e
      cases flag <;> simp only [putOne,call_once_loop1_loop1.body,call_once_loop1_loop2.body,
        Bool.false_eq_true,↓reduceIte,e,bind_ok,uncurry_apply_pair]
    · intro a b _ _ h;unfold high at h ⊢;omega
  | succ r ih =>
    obtain ⟨a,e,m⟩ := g.topStep h n hh hn le flag sc base z ⟨i,by omega⟩ spec hz
    obtain ⟨y,he,mm⟩ := ih a (i+1) (by omega) m
    refine ⟨y,?_,mm⟩
    rw [put_eq,loop.eq_1];simp only [e,bind_ok];rw [put_eq] at he;exact he
end Source.Desktop.Farm.Plot
#print axioms Source.Desktop.Farm.Plot.putPaths
