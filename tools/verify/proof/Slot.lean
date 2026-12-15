import HostKey
import Cache.Funs
open Aeneas Aeneas.Std Result ControlFlow rust_cache
namespace Source.Desktop.Lookup

theorem top_heap_slot_ok (h u : Nat) (hh : h ≤ 14) (hu : u < 2^(14 - h)) :
    params.top_heap_slot (word h) (word u) = ok (word (2^(14 - h) + u)) := by
  have wh : (word h : Usize).val = h := wval (small (by omega))
  have hpow : 2^(14 - h) ≤ 2^14 := Nat.pow_le_pow_right (by decide) (by omega)
  have wu : (word u : Usize).val = u := wval (small (by omega))
  have w14 : (params.H_L2 : Usize).val = 14 := by unfold params.H_L2; simp
  have hd : 14 - h < UScalarTy.Usize.numBits := by
    rcases System.Platform.numBits_eq with e | e <;> rw [UScalarTy.Usize_numBits_eq, e] <;> omega
  have wdiff : (word (14 - h) : Usize).val = 14 - h := wval (small (by omega))
  have wpow : (word (1 <<< (14 - h)) : Usize).val = 2^(14 - h) := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]; exact wval (small (by omega))
  unfold params.top_heap_slot
  rw [subW _ _ (by rw [w14, wh]; omega), w14, wh, bind_ok]
  rw [shl _ _ (by rw [wdiff]; exact hd), valLit, wdiff, bind_ok]
  rw [addW _ _ (by rw [wpow, wu]; exact small (by omega)), wpow, wu]

theorem xor_one_eq (x : Nat) : x ^^^ 1 = if x % 2 = 0 then x + 1 else x - 1 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_xor]
  cases i with
  | zero =>
    simp only [Nat.testBit_zero, show (1 : Nat) % 2 = 1 from rfl, decide_true]
    split <;> rename_i h
    · have h1 : (x + 1) % 2 = 1 := by omega
      simp [h, h1]
    · have h1 : x % 2 = 1 := by omega
      have h0 : (x - 1) % 2 = 0 := by omega
      simp [h1, h0]
  | succ i =>
    have h1 : (1 : Nat).testBit (i + 1) = false := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have : 2^(i + 1) ≥ 2 := Nat.le_self_pow (by omega) 2
      have : 1 / 2^(i + 1) = 0 := Nat.div_eq_of_lt (by omega)
      simp [this]
    rw [h1, Bool.xor_false]
    split <;> rename_i h
    · have hd : (x + 1) / 2^(i + 1) = x / 2^(i + 1) := by
        have h2 : 2^(i + 1) = 2 * 2^i := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [h2, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
        congr 1; omega
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hd]
    · have hd : (x - 1) / 2^(i + 1) = x / 2^(i + 1) := by
        have h2 : 2^(i + 1) = 2 * 2^i := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [h2, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
        congr 1; omega
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hd]

end Source.Desktop.Lookup
