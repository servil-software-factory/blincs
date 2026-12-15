import Blincs.Funs
import BlincsVerify.Funs
import SlincsV2Wire

/-! Scalar and byte adapters for the Rust-source refinement. Every `ok` equality
    excludes both failure and divergence; in particular the equations for checked
    arithmetic require a bound. `word` is modular, not an assumption about fit. -/
open Aeneas Aeneas.Std Result
namespace Source
abbrev A := Aeneas.Std.Array
abbrev S := Aeneas.Std.Slice
abbrev Key := A U8 32#usize
abbrev Leaf := A U8 16#usize
abbrev Public := A U8 48#usize
abbrev Signature := A U8 6656#usize

def word {t : UScalarTy} (n : Nat) : UScalar t := ⟨.ofNat _ n⟩

theorem valWord {t : UScalarTy} (n : Nat) : (word n : UScalar t).val = n % 2^t.numBits := rfl

theorem wval {t : UScalarTy} {n : Nat} (h : n < 2^t.numBits) :
    (word n : UScalar t).val = n := Nat.mod_eq_of_lt h

theorem wordVal {t : UScalarTy} (x : UScalar t) : word x.val = x :=
  UScalar.eq_of_val_eq (wval x.hBounds)

theorem asWord {t : UScalarTy} {x : UScalar t} {n : Nat} (h : x.val = n) : x = word n := by
  rw [← h, wordVal]

theorem valLit {t : UScalarTy} (n : Nat) h : (@UScalar.ofNat t n h).val = n :=
  UScalar.ofNatCore_val_eq _

theorem size32 : 2^32 ≤ 2^UScalarTy.Usize.numBits := by
  rcases System.Platform.numBits_eq with e | e <;> rw [UScalarTy.Usize_numBits_eq, e]; decide

theorem size64 : 2^UScalarTy.Usize.numBits ≤ 2^64 := by
  rcases System.Platform.numBits_eq with e | e <;> rw [UScalarTy.Usize_numBits_eq, e]; decide

theorem small {n : Nat} (h : n < 2^32) : n < 2^UScalarTy.Usize.numBits := Nat.lt_of_lt_of_le h size32

theorem ubnd (a : Usize) : a.val < 2^64 := Nat.lt_of_lt_of_le a.hBounds size64

theorem succeeds {α : Type} {r : Result α} {p : α → Prop} (h : WP.spec r p) :
    ∃ a, r = .ok a ∧ p a := by
  cases r <;> simp_all only [WP.spec_div, WP.spec_vis, WP.spec_ok, Result.ok.injEq, exists_eq_left']

theorem addW {t : UScalarTy} (x y : UScalar t) (h : x.val + y.val < 2^t.numBits) :
    x + y = ok (word (x.val + y.val) : UScalar t) := by
  obtain ⟨z,e,v⟩ := succeeds (UScalar.add_spec (x := x) (y := y) (by rw [UScalar.max]; omega))
  rw [e, asWord v]

theorem subW {t : UScalarTy} (x y : UScalar t) (h : y.val ≤ x.val) :
    x - y = ok (word (x.val - y.val) : UScalar t) := by
  obtain ⟨z,e,v,_⟩ := succeeds (UScalar.sub_spec (x := x) (y := y) h)
  rw [e, asWord v]

theorem mulW {t : UScalarTy} (x y : UScalar t) (h : x.val * y.val < 2^t.numBits) :
    x * y = ok (word (x.val * y.val) : UScalar t) := by
  obtain ⟨z,e,v⟩ := succeeds (UScalar.mul_spec (x := x) (y := y) (by rw [UScalar.max]; omega))
  rw [e, asWord v]

theorem divW {t : UScalarTy} (x y : UScalar t) (h : y.val ≠ 0) :
    x / y = ok (word (x.val / y.val) : UScalar t) := by
  obtain ⟨z,e,v⟩ := UScalar.div_spec x h
  rw [e, asWord v]

theorem shli {t u} (x : UScalar t) (y : IScalar u) (h : 0 ≤ y.val) (hy : y.val < t.numBits) :
    x <<< y = .ok (word (x.val <<< y.toNat) : UScalar t) := by
  obtain ⟨z,e,v,_⟩ := succeeds (UScalar.ShiftLeft_IScalar_spec x y _ h hy rfl)
  rw [e]; apply congrArg Result.ok; apply UScalar.eq_of_val_eq
  rw [v, UScalar.size, valWord]

theorem shl {t u} (x : UScalar t) (y : UScalar u) (hy : y.val < t.numBits) :
    x <<< y = .ok (word (x.val <<< y.val) : UScalar t) := by
  obtain ⟨z,e,v,_⟩ := succeeds (UScalar.ShiftLeft_spec x y _ hy rfl)
  rw [e]; apply congrArg Result.ok; apply UScalar.eq_of_val_eq
  rw [v, UScalar.size, valWord]

theorem shri {t u} (x : UScalar t) (y : IScalar u) (h : 0 ≤ y.val) (hy : y.val < t.numBits) :
    x >>> y = .ok (word (x.val >>> y.toNat) : UScalar t) := by
  obtain ⟨z,e,v,_⟩ := succeeds (UScalar.ShiftRight_IScalar_spec x y h hy)
  rw [e, asWord v]

theorem shr {t u} (x : UScalar t) (y : UScalar u) (hy : y.val < t.numBits) :
    x >>> y = .ok (word (x.val >>> y.val) : UScalar t) := by
  obtain ⟨z,e,v,_⟩ := succeeds (UScalar.ShiftRight_spec x y hy)
  rw [e, asWord v]

theorem narrow {u t} (x : UScalar u) (h : x.val < 2^t.numBits) :
    core.num.tryFromUScalar t x = .ok (.Ok (word x.val)) := by
  have hm : x.val ≤ UScalar.max t := by rw [UScalar.max]; omega
  simp only [core.num.tryFromUScalar, hm, ↓reduceIte, Result.ok.injEq, core.result.Result.Ok.injEq]
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_eq, wval h]; simp [Nat.mod_eq_of_lt h]

/-- Packed comparison of the raw OR and an additive specification field. -/
theorem pack (a n b : Nat) (lt : b < 2^n) :
    (a <<< n ||| b) = a * 2^n + b := by
  have q : (a <<< n ||| b) / 2^n = a := by
    rw [Nat.or_div_two_pow, Nat.shiftLeft_eq, Nat.mul_div_cancel _ (by omega : 0 < 2^n),
      Nat.div_eq_of_lt lt, Nat.or_zero]
  have r : (a <<< n ||| b) % 2^n = b := by
    rw [Nat.or_mod_two_pow, Nat.shiftLeft_eq, Nat.mul_mod_left, Nat.mod_eq_of_lt lt, Nat.zero_or]
  have e := Nat.mod_add_div (a <<< n ||| b) (2^n)
  rw [q,r,Nat.mul_comm,Nat.add_comm] at e
  exact e.symm

theorem ix {T : Type u} {n : Usize} (a : A T n) (i : Usize) (h : i.val < n.val) :
    Std.Array.index_usize a i = .ok (a.val[i.val]'(by rw [a.property]; exact h)) := by
  simp [Std.Array.index_usize, h]
end Source
