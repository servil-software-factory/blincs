import Refold
import CnsBridge
open Aeneas Aeneas.Std Result ControlFlow blincs_masks BlincsVerifyImpl
namespace Source.Cns

/-- Natural accumulator after `i` iterations of the const fn. -/
def accum (n m : Nat) : Nat → Nat
  | 0 => 1
  | i+1 => accum n m i * (n-m+(i+1)) / (i+1)

def Safe (n m : Nat) : Prop := ∀ i : Fin m,
  accum n m i.val < 2^64 ∧ accum n m i.val * (n-m+(i.val+1)) < 2^64

theorem walk (n m : Nat) (hn : n ≤ 63) (hm : m ≤ n) (okm : Safe n m)
    (fuel i : Nat) (hi : i+fuel = m) :
    comb_u64_loop (word n) (word m) (word (accum n m i)) (word (i+1)) =
    ok (word (accum n m m) : U64) := by
  induction fuel generalizing i with
  | zero =>
    have h : i = m := by omega
    subst i
    unfold comb_u64_loop; rw [loop.eq_1]
    have hx : ¬ (word (m+1) : U32) ≤ word m := by
      rw [UScalar.le_equiv,wval (show _ < 2^32 by omega),wval (show _ < 2^32 by omega)]; omega
    simp only [comb_u64_loop.body,hx,↓reduceIte,bind_ok]
  | succ k ih =>
    have h := okm ⟨i,by omega⟩
    have hi1 : (word (i+1) : U32).val = i+1 := wval (show _ < 2^32 by omega)
    have hn1 : (word n : U32).val = n := wval (show _ < 2^32 by omega)
    have hm1 : (word m : U32).val = m := wval (show _ < 2^32 by omega)
    have hx : (word (i+1) : U32) ≤ word m := by rw [UScalar.le_equiv,hi1,hm1];omega
    have e : comb_u64_loop.body (word n) (word m) (word (accum n m i)) (word (i+1)) =
        ok (cont ((word (accum n m (i+1)) : U64),(word (i+1+1) : U32))) := by
      simp only [comb_u64_loop.body,hx,↓reduceIte,Std.lift,bind_ok]
      rw [subW _ _ (by rw [hm1,hn1]; omega),hn1,hm1,bind_ok]
      have a : (word (n-m) : U32).val = n-m := wval (show _ < 2^32 by omega)
      have b : (word (n-m+(i+1)) : U32).val = n-m+(i+1) := wval (show _ < 2^32 by omega)
      rw [addW _ _ (by rw [a,hi1];change _ < 2^32; omega),a,hi1,bind_ok]
      rw [mulW _ _ (by rw [wval h.1,U32.cast_U64_val_eq,b];exact h.2),
          wval h.1,U32.cast_U64_val_eq,b,bind_ok]
      rw [divW _ _ (by rw [U32.cast_U64_val_eq,hi1];omega),wval h.2,U32.cast_U64_val_eq,hi1,bind_ok]
      rw [addW _ _ (by rw [hi1,valLit];change _ < 2^32;omega),hi1,valLit,bind_ok,accum]
    unfold comb_u64_loop; rw [loop.eq_1]; simp only [e,bind_ok]
    exact ih (i+1) (by omega)

theorem comb (n k : Nat) (hn : n ≤ 63) (hk : k ≤ n) (h : Safe n (min k (n-k))) :
    comb_u64 (word n) (word k) = ok (word (accum n (min k (n-k)) (min k (n-k))) : U64) := by
  have a : (word n : U32).val = n := wval (show _ < 2^32 by omega)
  have b : (word k : U32).val = k := wval (show _ < 2^32 by omega)
  have e : (word (n-k) : U32).val = n-k := wval (show _ < 2^32 by omega)
  have q := walk n (min k (n-k)) hn (by omega) h (min k (n-k)) 0 (by omega)
  simp only [comb_u64,gt_iff_lt,UScalar.lt_equiv,a,b, Nat.not_lt.mpr hk,↓reduceIte]
  rw [subW _ _ (by rw [a,b];omega),bind_ok,a,b]
  simp only [e]
  split
  · rename_i g; rw [Nat.min_eq_right (by omega),bind_ok] at *; exact q
  · rename_i g; rw [Nat.min_eq_left (by omega),bind_ok] at *; exact q

theorem c0 : INIT_C0 = ok (word (choose 63 23) : U64) := by
  unfold INIT_C0
  have eq : choose 63 23 = accum 63 (min 23 (63-23)) (min 23 (63-23)) := by decide +kernel
  rw [eq]
  exact comb 63 23 (by decide) (by decide) (by unfold Safe; decide +kernel)
theorem c1 : INIT_C1 = ok (word (choose 40 14) : U64) := by
  unfold INIT_C1
  have eq : choose 40 14 = accum 40 (min 14 (40-14)) (min 14 (40-14)) := by decide +kernel
  rw [eq]
  exact comb 40 14 (by decide) (by decide) (by unfold Safe; decide +kernel)
theorem c2 : INIT_C2 = ok (word (choose 26 12) : U64) := by
  unfold INIT_C2
  have eq : choose 26 12 = accum 26 (min 12 (26-12)) (min 12 (26-12)) := by decide +kernel
  rw [eq]
  exact comb 26 12 (by decide) (by decide) (by unfold Safe; decide +kernel)
theorem c3 : INIT_C3 = ok (word (choose 14 9) : U64) := by
  unfold INIT_C3
  have eq : choose 14 9 = accum 14 (min 9 (14-9)) (min 9 (14-9)) := by decide +kernel
  rw [eq]
  exact comb 14 9 (by decide) (by decide) (by unfold Safe; decide +kernel)

/-- The bit widths agree exactly. These wrappers do not convert through Int. -/
def u32 (x : UInt32) : U32 := ⟨x.toBitVec⟩
def u64 (x : UInt64) : U64 := ⟨x.toBitVec⟩

theorem tz_le (x : Nat) : ctz32 x ≤ 6 := by unfold ctz32; split_ifs <;> decide

theorem tz (x : Nat) (h1 : 1 ≤ x) (h2 : x ≤ 63) :
    core.num.U32.trailing_zeros (word x) = ok (word (ctz32 x) : U32) := by
  have all : ∀ i : Fin 63,
      (⟨(word (i.val+1) : U32).bv.ctz⟩ : U32) = word (ctz32 (i.val+1)) := by decide +kernel
  have e := all ⟨x-1,by omega⟩
  simp only [Nat.sub_add_cancel h1] at e
  exact congrArg ok e

theorem inv64 (x : Nat) (h1 : 1 ≤ x) (h2 : x ≤ 63) :
    odd_inv_u64 (word x) = ok (word (ctz32 x), u64 (oddInvU64 x).2) := by
  have ht : (word (ctz32 x) : U32).val = ctz32 x := wval (show _ < 2^32 by have := tz_le x; omega)
  have hx : (word x : U32).val = x := wval (show _ < 2^32 by omega)
  have hy := Nat.shiftRight_le x (ctz32 x)
  have hd : UScalar.cast .U64 (word (x >>> ctz32 x) : U32) = word (x >>> ctz32 x) := by
    apply asWord; rw [U32.cast_U64_val_eq,wval (show _ < 2^32 by omega)]
  unfold odd_inv_u64
  rw [tz _ h1 h2, bind_ok,shr _ _ (by rw [ht];change _ < 32;have := tz_le x;omega),hx,ht,bind_ok]
  simp only [hd,Std.lift,bind_ok]; rfl'

theorem inv32 (x : Nat) (h1 : 1 ≤ x) (h2 : x ≤ 63) :
    odd_inv_u32 (word x) = ok (word (ctz32 x), u32 (oddInvU32 x).2) := by
  have ht : (word (ctz32 x) : U32).val = ctz32 x := wval (show _ < 2^32 by have := tz_le x; omega)
  have hx : (word x : U32).val = x := wval (show _ < 2^32 by omega)
  unfold odd_inv_u32
  rw [tz _ h1 h2, bind_ok,shr _ _ (by rw [ht];change _ < 32;have := tz_le x;omega),hx,ht,bind_ok]
  simp only [Std.lift,bind_ok]; rfl'
end Source.Cns
#print axioms Source.Cns.c0
#print axioms Source.Cns.c1
#print axioms Source.Cns.c2
#print axioms Source.Cns.c3
#print axioms Source.Cns.inv64
#print axioms Source.Cns.inv32
