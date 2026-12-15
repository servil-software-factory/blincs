import Cuts
open Aeneas Aeneas.Std Result ControlFlow rust_farms
open SlincsV2EndToEnd SlincsV2S1 SlincsV2Prob Sample Capped
namespace Source.Desktop.Farm

variable {T : Type} {n : Usize}

theorem borrow [NeZero n.val] (a : A T n) (i : Nat) (h : i < n.val) :
    Std.Array.index_mut_usize a (word i) = ok (Fast.get a i,Fast.put a i) := by
  have e : (word i : Usize).val = i := wval (lt_trans h n.hBounds)
  have b : a.set (word i) = Fast.put a i := by
    funext t
    obtain ⟨v,hv,eq⟩ := succeeds (Std.Array.update_spec a (word i) t (by rw [e];simp [h]))
    rw [Fast.put_nat a i t h,Result.ok.injEq] at hv
    exact eq.symm.trans hv.symm
  rw [Std.Array.index_mut_usize,Fast.read a i h,b,bind_tc_ok]

theorem atPut [NeZero n.val] (a : A T n) (i j : Nat) (v : T) (hj : j < n.val) :
    Fast.get (Fast.put a i v) j = if j = i then v else Fast.get a j := by
  rw [Fast.get,Fast.put,elt_table];simp only [Fast.get,Fast.pos,dite_eq_left hj]

namespace Chain
abbrev Numbers := A U64 64#usize
structure Bins where
  data : Batch Band
  count : Batch Usize
  ctrs : Batch Numbers
  dst : Batch Digits

def Bins.len (x : Bins) (b : Nat) := (Fast.get x.count b).val
def Bins.atPos (x : Bins) (b i : Nat) := (Fast.get (Fast.get x.dst b) i).val

abbrev Group (T : Type) := Batch (A T 64#usize)

def stuff (a : Group T) (b k : Nat) (x : T) :=
  Fast.put a b (Fast.put (Fast.get a b) k x)

theorem stuffRead (a : Group T) (b k : Nat) (x : T) (d i : Nat)
    (hd : d < 4) (hi : i < 64) :
    Fast.get (Fast.get (stuff a b k x) d) i =
      if d = b ∧ i = k then x else Fast.get (Fast.get a d) i := by
  rw [stuff,atPut a _ _ _ hd]
  by_cases hb : d = b
  · subst d;rw [ite_eq_left rfl,atPut _ _ _ _ hi];simp
  · simp only [hb,ite_false,false_and]

variable (g : Chain)
def push (x : Bins) (b c : Nat) : Bins where
  data := stuff x.data b (x.len b) (cells g.init c)
  count := Fast.put x.count b (word (x.len b+1))
  ctrs := stuff x.ctrs b (x.len b) (word (g.ctr c))
  dst := stuff x.dst b (x.len b) (word c)

/-- Witness per bucket, not a required bucket permutation. `sound` says
    every live slot records the correct data. `complete` says every nonzero
    cut processed so far has a live slot. Length is bounded by progress. -/
structure Loaded (x : Bins) (n : Nat) : Prop where
  bound : ∀ b, b < 4 → x.len b ≤ n
  sound : ∀ b i, b < 4 → i < x.len b →
    let c := x.atPos b i
    c < n ∧ g.cut c = b+1 ∧ Fast.get (Fast.get x.data b) i = cells g.init c ∧
      Fast.get (Fast.get x.ctrs b) i = word (g.ctr c)
  complete : ∀ c, c < n → 0 < g.cut c → ∃ i, i < x.len (g.cut c-1) ∧ x.atPos (g.cut c-1) i = c

variable {g} {n b : Nat} {x : Bins}

theorem Loaded.skip (r : g.Loaded x n) (hn : g.cut n = 0) : g.Loaded x (n+1) := by
  constructor
  · intro d h;exact le_trans (r.bound d h) (by omega)
  · intro d i hd hi
    have e := r.sound d i hd hi;exact ⟨by omega,e.2⟩
  · intro c hc hp
    have ne : c ≠ n := by intro he;rw [he,hn] at hp;omega
    exact r.complete c (by omega) hp

theorem pushed (g : Chain) (x : Bins) (b n d : Nat) (hd : d < 4) (hn : x.len b < 64) :
    (g.push x b n).len d = if d = b then x.len b+1 else x.len d := by
  simp only [push,Bins.len,atPut x.count _ _ _ hd]
  split <;> try rfl
  exact wval (Source.small (by change x.len b+1 < 2^32;omega))

theorem atPush (g : Chain) (x : Bins) (b n d i : Nat) (hd : d < 4) (hn : n < 64) (hi : i < 64) :
    (g.push x b n).atPos d i = if d = b ∧ i = x.len b then n else x.atPos d i := by
  unfold Bins.atPos
  simp only [push,stuffRead _ _ _ _ _ _ hd hi]
  split <;> try rfl
  exact wval (by change _ < 256;omega)

theorem Loaded.add (r : g.Loaded x n) (hn : n < 64) (hb : b < 4) (cut : g.cut n = b+1) :
    g.Loaded (g.push x b n) (n+1) := by
  have hn' := Nat.lt_of_le_of_lt (r.bound b hb) hn
  constructor
  · intro d hd;rw [pushed _ _ _ _ _ hd hn'];have := r.bound d hd;have := r.bound b hb;split <;> omega
  · intro d i hd hi
    rw [pushed _ _ _ _ _ hd hn'] at hi
    have hi' : i < 64 := by have := r.bound d hd;split at hi <;> omega
    simp only [atPush _ _ _ _ _ _ hd hn hi']
    simp only [push,stuffRead _ _ _ _ _ _ hd hi']
    split
    · rename_i a;obtain ⟨rfl,rfl⟩ := a;exact ⟨by omega,cut,rfl,rfl⟩
    · rename_i ne
      have old : i < x.len d := by
        by_cases de : d = b
        · subst d;rw [ite_eq_left rfl] at hi;omega
        · rwa [ite_eq_right de] at hi
      have ok := r.sound d i hd old
      exact ⟨by omega,ok.2⟩
  · intro c hc hp
    by_cases e : c = n
    · subst c;rw [cut,Nat.add_sub_cancel]
      refine ⟨x.len b,?_,?_⟩
      · rw [pushed _ _ _ _ _ hb hn',ite_eq_left rfl];omega
      · rw [atPush _ _ _ _ _ _ hb hn hn',ite_eq_left ⟨rfl,rfl⟩]
    · obtain ⟨i,hi,eq⟩ := r.complete c (by omega) hp
      have hd : g.cut c-1 < 4 := by have := g.small c;omega
      have hi' := Nat.lt_of_lt_of_le hi (r.bound _ hd)
      refine ⟨i,?_,?_⟩
      · rw [pushed _ _ _ _ _ hd hn'];split <;> rename_i h <;> first | exact hi | rw [h] at hi;omega
      · have ne : ¬(g.cut c-1 = b ∧ i = x.len b) := by
          rintro ⟨e1,e2⟩;rw [e1,e2] at hi;omega
        rw [atPush _ _ _ _ _ _ hd hn (by omega),ite_eq_right ne];exact eq
end Chain
end Source.Desktop.Farm
#print axioms Source.Desktop.Farm.Chain.Loaded.add
