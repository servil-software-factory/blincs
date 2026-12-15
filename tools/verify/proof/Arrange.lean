import Plan
open Aeneas Aeneas.Std
namespace Source.Fast

theorem increases {n : Nat} {c : Ctrs} {f : Fin n → Nat} (h : Counters c f)
    (hs : ∀ i, f i < 2^58) (hn : n ≤ 23) (m : Nat) (i : Fin n) :
    (get (incs c m) i.val).val = if i.val < m then f i + 1 else f i := by
  rw [incs,patch_get _ _ _ _ _ (show i.val < 23 by omega),Nat.sub_zero,Nat.zero_add,h i]
  split_ifs
  · exact wval (by have := hs i; change _ < 2^64;omega)
  · omega
  · omega
  · exact h i

namespace Job
variable (j : Job)

def prepare1 (a : Lane) (c : Ctrs) :=
  let q := j.load a c 0 0 0 6
  let r := j.load q.1 q.2 6 6 1 9
  j.load r.1 r.2 15 15 2 7

theorem prepares1 (a : Lane) (c : Ctrs) :
    Live (j.prepare1 a c).1 j.input1 ∧ Counters (j.prepare1 a c).2 j.key1 := by
  constructor
  · intro i
    have e : i.val < 23#usize.val := (show i.val < 23 by omega)
    simp only [prepare1,load,patch_get _ _ _ _ _ e,Nat.sub_zero,Nat.zero_add,input1]
    split_ifs
    · rw [Nat.add_sub_of_le (show 15 ≤ i.val by omega),j.start_ok _ (by omega)]
    · rw [Nat.add_sub_of_le (show 6 ≤ i.val by omega),j.start_ok _ (by omega)]
    · rw [j.start_ok _ (by omega)]
    · omega
  · intro i
    have e : i.val < 23#usize.val := (show i.val < 23 by omega)
    simp only [prepare1,load,patch_get _ _ _ _ _ e,Nat.sub_zero,Nat.zero_add,key1]
    by_cases g : i.val < 6
    · rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),
        ite_eq_left g,j.ctr_ok _ _ (by omega) (by decide)]
    by_cases h : i.val < 15
    · rw [ite_eq_right (by omega),ite_eq_left (by omega),ite_eq_right g,ite_eq_left h,
        Nat.add_sub_of_le (show 6 ≤ i.val by omega),j.ctr_ok _ _ (by omega) (by decide)]
    · rw [ite_eq_left (by omega),ite_eq_right g,ite_eq_right h,
        Nat.add_sub_of_le (show 15 ≤ i.val by omega),j.ctr_ok _ _ (by omega) (by decide)]

theorem prepares2 {c : Ctrs} (h : Counters c j.key1) : Counters (incs c 22) j.key2 := by
  intro i
  rw [increases h (fun k => lt_trans (by exact Nat.lt_add_of_pos_right (by decide)) (j.size1 k))
    (by decide) _,ite_eq_left i.isLt,key2]

def prepare3 (a : Lane) (c : Ctrs) :=
  let q := j.load a (incs c 15) 22 15 2 5
  j.load q.1 q.2 27 20 3 2

theorem prepares3 {a : Lane} {c : Ctrs} {v : Fin 22 → Leaf}
    (ha : Live a v) (hc : Counters c j.key2) :
    Live (j.prepare3 a c).1 (j.input3 v) ∧ Counters (j.prepare3 a c).2 j.key3 := by
  constructor
  · intro i
    have e : i.val < 23#usize.val := (show i.val < 23 by omega)
    simp only [prepare3,load,patch_get _ _ _ _ _ e,input3]
    split_ifs <;> first | omega | exact ha i | rw [j.start_ok _ (by omega)]
  · intro i
    have e : i.val < 23#usize.val := (show i.val < 23 by omega)
    have h := increases hc (fun k => by have := j.size2 k;omega) (by decide) 15 i
    simp only [prepare3,load,patch_get _ _ _ _ _ e,key3]
    split_ifs <;> first | omega | (rw [h,ite_eq_left (by omega)]) | rw [j.ctr_ok _ _ (by omega) (by decide)]

def prepare4 (a : Lane) (c : Ctrs) :=
  let q := move a (incs c 6) 5
  j.load q.1 q.2 29 11 3 12

theorem prepares4 {a : Lane} {c : Ctrs} {v : Fin 22 → Leaf}
    (ha : Live a v) (hc : Counters c j.key3) :
    Live (j.prepare4 a c).1 (j.input4 v) ∧ Counters (j.prepare4 a c).2 j.key4 := by
  constructor
  · intro i
    have e : i.val < 23#usize.val := i.isLt
    simp only [prepare4,move,load,patch_get _ _ _ _ _ e,input4]
    split_ifs <;> first | omega | exact ha ⟨i.val,by omega⟩ | exact ha ⟨15+(i.val-6),by omega⟩ | rw [j.start_ok _ (by omega)]
  · intro i
    have e : i.val < 23#usize.val := i.isLt
    have hh := increases hc (fun k => by have := j.size3 k;omega) (by decide) 6
    simp only [prepare4,move,load,patch_get _ _ _ _ _ e,key4]
    split_ifs <;> try omega
    · rw [j.ctr_ok _ _ (by omega) (by decide)]
    · let k : Fin 22 := ⟨15+(i.val-6),by omega⟩
      have ek : (get (incs c 6) (15+(i.val-6))).val = j.key3 k :=
        (hh k).trans (ite_eq_right (by dsimp [k];omega))
      have := j.size3 k
      rw [ek,wval (by change _ < 2^64;omega)]
    · exact (hh ⟨i.val,by omega⟩).trans (ite_eq_left (by dsimp;omega))
end Job
end Source.Fast
