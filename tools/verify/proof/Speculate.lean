import CheckedROM
open Aeneas Aeneas.Std Result BlincsVerifyImpl
namespace Source.Const
local instance : rust_bin.Data := data
abbrev Row := A U64 24#usize
def row (x : Nat) : Row := table fun j => word (bin x j.val)

theorem coeff (x i : Nat) (hx : x < 64) (hi : i < 24) : bin x i = choose x i :=
  pascal ⟨x,hx⟩ ⟨i,hi⟩

theorem fits (x i : Nat) (hx : x < 64) (hi : i < 24) : choose x i < 2^64 := by
  rw [← coeff x i hx hi];exact bin_lt x i

theorem getRow (x : Nat) (hx : x < 64) :
    Std.Array.index_usize data.binom (word x) = ok (row x) := by
  rw [read_elt data.binom (word x) ⟨x,hx⟩ (wval (small (by omega)))]
  change ok (elt (table (n := 64#usize) (fun n => row n.val)) ⟨x,hx⟩) = _
  rw [elt_table]

theorem pickC (x i : Nat) (hx : x < 64) (hi : i < 24) :
    Std.Array.index_usize (row x) (word i) = ok (word (choose x i)) := by
  rw [read_elt (row x) (word i) ⟨i,hi⟩ (wval (small (by omega))),row,elt_table,← coeff x i hx hi]

theorem getTail (r : Nat) (hr : r < 4096) :
    Std.Array.index_usize data.tails (word r) = ok (word (last r)) := by
  rw [read_elt data.tails (word r) ⟨r,hr⟩ (wval (small (by omega)))]
  change ok (elt (table (n := 4096#usize) (fun n => (word (last n.val) : U16))) ⟨r,hr⟩) = _
  rw [elt_table]

theorem widenTail (r : Nat) (hr : r < 4096) :
    core.convert.num.FromU64U16.from (word (last r)) = word (specCnsLoop 14 9 r 0) := by
  apply asWord
  rw [core.convert.num.FromU64U16.from_val_eq,wval (last_lt _)]
  exact direct ⟨r,hr⟩

theorem minus (x : Nat) (lo : 0 < x) (hi : x < 64) :
    (word x : Usize) - 1#usize = ok (word (x-1) : Usize) := by
  have e := wval (t := .Usize) (n := x) (small (by omega))
  rw [subW _ _ (by rw [e,valLit];omega),e,valLit]

theorem sat (i : Nat) (hi : i < 24) :
    core.num.Usize.saturating_sub (word i) 1#usize = word (i-1) := by
  unfold core.num.Usize.saturating_sub UScalar.saturating_sub
  rw [wval (small (by omega)),valLit,Nat.max_eq_right (by omega)];rfl

structure R where
  m : Nat
  r : Nat
  pm : Nat

namespace R
abbrev Reg := Usize × U64 × U64
def words (s : R) : Reg := (word s.m,word s.r,word s.pm)
def valid (s : R) := s.m < 24 ∧ s.r < 2^64 ∧ s.pm < 2^64
def take (s : R) (x : Nat) : Bool := decide (s.m > 0) && decide (s.r ≥ choose x s.m)
def mark (s : R) (x : Nat) := if s.take x then (1 <<< x : Nat) else 0
def go (s : R) (x : Nat) : R :=
  ⟨if s.take x then s.m-1 else s.m,if s.take x then s.r-choose x s.m else s.r,s.pm ||| s.mark x⟩
def result (s : R) (x : Nat) := specCnsLoop x s.m s.r s.pm

variable {s : R} {x : Nat}

theorem unfoldResult (s : R) (x : Nat) : s.result (x+1) = (s.go (x+1)).result x := by
  unfold result
  rw [specCnsLoop]
  simp only [go,mark,take];split <;> simp [*]

theorem markSmall (s : R) (x : Nat) (h : x < 64) : s.mark x < 2^64 := by
  unfold mark;split
  · rw [Nat.shiftLeft_eq,Nat.one_mul];exact Nat.pow_lt_pow_right (by decide) h
  · decide

theorem safe (h : s.valid) (hx : x < 64) : (s.go x).valid := by
  refine ⟨?_,?_,Nat.or_lt_two_pow h.2.2 (s.markSmall x hx)⟩
  · have := h.1;simp only [go];split <;> omega
  · have := h.2.1;simp only [go];split <;> omega

theorem check (h : s.valid) (hx : x < 64) :
    (if (word s.m : Usize) > 0#usize then ok (decide ((word s.r : U64) ≥ word (choose x s.m)))
      else ok false) = ok (s.take x) := by
  simp only [gt_iff_lt,ge_iff_le,UScalar.lt_equiv,UScalar.le_equiv,valLit,
    wval (small (show s.m < 2^32 by have := h.1;omega)),wval (t := .U64) h.2.1,
    wval (t := .U64) (fits x s.m hx h.1),take]
  split <;> simp [*]

theorem rank (h : s.valid) (hx : x < 64) :
    (if s.take x then (word s.r : U64) - (word (choose x s.m) : U64) else ok (word s.r : U64)) =
      ok (word (s.go x).r : U64) := by
  unfold go;dsimp only;split
  · rename_i he
    have le := (of_decide_eq_true (Bool.and_eq_true_iff.mp he).2)
    have w := wval (t := .U64) (fits x s.m hx h.1)
    rw [subW _ _ (by rw [w,wval h.2.1];exact le),w,wval h.2.1]
  · rfl

theorem amount (x : Nat) (h : s.valid) :
    (word s.m : Usize) - core.convert.num.FromUsizeBool.from (s.take x) = ok (word (s.go x).m : Usize) := by
  have := h.1
  simp only [core.convert.num.FromUsizeBool.from,go]
  split
  · rename_i e;exact minus _ (of_decide_eq_true (Bool.and_eq_true_iff.mp e).1) (by omega)
  · have w := wval (t := .Usize) (n := s.m) (small (by omega))
    rw [subW _ _ (by simp),valLit,w,Nat.sub_zero]

theorem mask (s : R) (x : Nat) (hx : x < 64) :
    (core.convert.num.FromU64Bool.from (s.take x) <<< (word x : Usize)) = ok (word (s.mark x) : U64) := by
  have w := wval (t := .Usize) (n := x) (small (by omega))
  rw [shl _ _ (by rw [w];exact hx),w]
  unfold core.convert.num.FromU64Bool.from mark
  split <;> simp only [valLit,Nat.zero_shiftLeft]
end R
end Source.Const
