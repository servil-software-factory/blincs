import Packet
import Scatter
import Gather
open Aeneas Aeneas.Std Result blincs_verify BlincsVerifyImpl
open SlincsV2Prob.Sample SlincsV2Prob.Capped
namespace Source.Fast

/-- A view of the live lanes only. The 23rd lane is dead in waves 1–3. -/
def Live {n} (x : Lane) (f : Fin n → Leaf) := ∀ i : Fin n, get x i.val = f i
def Counters {n} (x : Ctrs) (f : Fin n → Nat) := ∀ i : Fin n, (get x i.val).val = f i

theorem Counters.bound {n} {x : Ctrs} {f : Fin n → Nat} (h : Counters x f)
    (hf : ∀ i, f i < 2^58) {m} (hm : m ≤ n) : Bounded x m := by
  intro i hi
  let k : Fin n := ⟨i,by omega⟩
  exact (h k).symm ▸ hf k

def runL {n} (H : Short) (p : Key) (x : Fin n → Leaf) (ts : Fin n → Nat) :=
  fun i => hash H p (x i) (ts i)

/-- A continuation-free view of one full call including both borrows and the
    destination writeback. All lengths and counter ranges are checked. -/
theorem call {H : Short} [B : Engine] (law : ManyLaw B H) (p : Key)
    {n} (k : Usize) (hk : k.val = n) (hn : n ≤ 23)
    {x : Lane} {cs : Ctrs} (d : Lane) {f : Fin n → Leaf} {ts : Fin n → Nat}
    (hx : Live x f) (hc : Counters cs ts) (hs : ∀ i, ts i < 2^58) :
    ∃ (s : S Leaf) (back : S Leaf → Lane) (res : S Leaf),
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Leaf)) d ⟨k⟩ = ok (s,back) ∧
    B.many p (part x.to_slice 0 n) (part cs.to_slice 0 n) s = ok res ∧
    Live (back res) (runL H p f ts) := by
  obtain ⟨s,b,r,e,em,h⟩ := packet law p x cs d k (by omega) (hc.bound hs hk.le)
  rw [hk] at em
  refine ⟨s,b,r,e,em,?_⟩
  intro i
  rw [h i.val (by omega),hx i,hc i]; rfl

namespace Job
variable (j : Job)

def atT (i : Fin 41) (d : Nat) := tWotsChain j.l.val j.t j.u (j.idx i).val d
def atW (i : Fin 41) := elt j.w (j.idx i)

theorem room (i : Fin 41) (d : Nat) (hd : d < 4) : j.atT i d + 4 < 2^58 := by
  rw [atT,Review.Wots.addrChain _ _ _ j.ht j.hu _ _ hd]
  have := j.ht; have := j.hu
  unfold SlincsV2S1.tWotsCh SlincsV2S1.payWotsCh; omega

theorem start_ok (i : Nat) (hi : i < 41) : j.start i = j.atW ⟨i,hi⟩ := by
  simp [Job.start, Job.dest, atW, pos, hi]

theorem ctr_ok (i d : Nat) (hi : i < 41) (hd : d < 4) :
    (word (j.counter i d) : U64).val = j.atT ⟨i,hi⟩ d := by
  rw [wval (by have := j.ctrSmall i d hd; change _ < 2^64; omega)]
  simp [counter, dest, atT,pos,hi]

-- Each of the following expressions is also tested against the existing
-- functional four-wave model by definitional equality, in `Settled`.
def input1 (s : Fin 22) := j.atW ⟨s.val,by omega⟩
def key1 (s : Fin 22) :=
  if s.val < 6 then j.atT ⟨s.val,by omega⟩ 0
  else if s.val < 15 then j.atT ⟨s.val,by omega⟩ 1
  else j.atT ⟨s.val,by omega⟩ 2

def key2 (s : Fin 22) := j.key1 s + 1

def input3 (a2 : Fin 22 → Leaf) (s : Fin 22) :=
  if _ : s.val < 15 then a2 s
  else if _ : s.val < 20 then j.atW ⟨22+(s.val-15),by omega⟩
  else j.atW ⟨27+(s.val-20),by omega⟩

def key3 (s : Fin 22) :=
  if _ : s.val < 15 then j.key2 s + 1
  else if _ : s.val < 20 then j.atT ⟨22+(s.val-15),by omega⟩ 2
  else j.atT ⟨27+(s.val-20),by omega⟩ 3

def input4 (b3 : Fin 22 → Leaf) (s : Fin 23) :=
  if _ : s.val < 6 then b3 ⟨s.val,by omega⟩
  else if _ : s.val < 11 then b3 ⟨15+(s.val-6),by omega⟩
  else j.atW ⟨29+(s.val-11),by omega⟩

def key4 (s : Fin 23) :=
  if _ : s.val < 6 then j.key3 ⟨s.val,by omega⟩ + 1
  else if _ : s.val < 11 then j.key3 ⟨15+(s.val-6),by omega⟩ + 1
  else j.atT ⟨29+(s.val-11),by omega⟩ 3

variable (H : Short) (p : Key)
def b1 := runL H p j.input1 j.key1
def a2 := runL H p (j.b1 H p) j.key2
def b3 := runL H p (j.input3 (j.a2 H p)) j.key3
def a4 := runL H p (j.input4 (j.b3 H p)) j.key4

theorem size1 (i : Fin 22) : j.key1 i + 4 < 2^58 := by
  unfold key1;split_ifs <;> apply room <;> decide

theorem size2 (i : Fin 22) : j.key2 i + 3 < 2^58 := by
  unfold key2;have := j.size1 i;omega

theorem size3 (i : Fin 22) : j.key3 i + 2 < 2^58 := by
  unfold key3;split_ifs
  · have := j.size2 i;omega
  all_goals exact lt_of_le_of_lt (Nat.add_le_add_left (by decide : 2 ≤ 4) _) (j.room _ _ (by decide))

theorem size4 (i : Fin 23) : j.key4 i < 2^58 := by
  unfold key4;split_ifs
  · have := j.size3 ⟨i.val,by omega⟩;omega
  · have := j.size3 ⟨15+(i.val-6),by omega⟩;omega
  · have := j.room ⟨29+(i.val-11),by omega⟩ 3 (by decide);omega
end Job
end Source.Fast
