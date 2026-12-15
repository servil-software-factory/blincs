import Ranks
open Aeneas Aeneas.Std Result BlincsVerifyImpl
namespace Source.Const
theorem and_mask_pow (x : U64) (k : Nat) (hk : k < 64) :
    (x &&& (word (2^k - 1) : U64)) = word (x.val % 2^k) := by
  apply UScalar.eq_of_val_eq
  have hlt : 2^k - 1 < 2^64 := by
    have := Nat.pow_lt_pow_right (a := 2) (by decide) hk; omega
  have hmod : x.val % 2^k < 2^64 :=
    Nat.lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero (by positivity)))
      (Nat.pow_lt_pow_right (by decide) hk)
  rw [wval hmod]
  change x.val &&& (word (2^k - 1) : U64).val = x.val % 2^k
  rw [wval hlt, Nat.and_two_pow_sub_one_eq_mod]

theorem split_ok (lo hi : U64) :
    let d := lo.val + 2^64 * hi.val
    splitRanks lo hi = unpack (word (specCnsLoop 63 23 (d % 2^57) 0))
      (word (specCnsLoop 40 14 (d / 2^57 % 2^35) 0))
      (word (specCnsLoop 26 12 (d / 2^92 % 2^24) 0))
      (word (specCnsLoop 14 9 (d / 2^116 % 2^12) 0)) := by
  intro d
  have hlo : lo.val < 2^64 := lo.hBounds
  have hhi : hi.val < 2^64 := hi.hBounds
  have s57 : (1#u64 <<< 57#i32) = ok (word (2^57) : U64) := by rfl'
  have m57 : (word (2^57) : U64) - 1#u64 = ok (word (2^57 - 1) : U64) := by rfl'
  have s35 : (1#u64 <<< 35#i32) = ok (word (2^35) : U64) := by rfl'
  have m35 : (word (2^35) : U64) - 1#u64 = ok (word (2^35 - 1) : U64) := by rfl'
  have s24 : (1#u64 <<< 24#i32) = ok (word (2^24) : U64) := by rfl'
  have m24 : (word (2^24) : U64) - 1#u64 = ok (word (2^24 - 1) : U64) := by rfl'
  have hr0_eq : lo.val % 2^57 = d % 2^57 := by
    have : 2^64 = 2^57 * 2^7 := by decide
    dsimp only [d]; rw [this, Nat.mul_assoc, Nat.add_mul_mod_self_left]
  have h_lo57 : lo >>> 57#i32 = ok (word (lo.val / 2^57) : U64) := by
    rw [shri _ _ (by decide) (by decide)]; simp [Nat.shiftRight_eq_div_pow]
  have h_hi7 : hi <<< 7#i32 = ok (word (hi.val * 2^7) : U64) := by
    rw [shli _ _ (by decide) (by decide)]; simp [Nat.shiftLeft_eq]
  have h_or1 : ((word (lo.val / 2^57) : U64) ||| (word (hi.val * 2^7) : U64)).val % 2^35 =
      d / 2^57 % 2^35 := by
    have hq : lo.val / 2^57 < 2^7 := by omega
    have hhi_mod : (hi.val * 2^7) % 2^64 = (hi.val % 2^57) * 2^7 := by
      have : 2^64 = 2^57 * 2^7 := by decide
      rw [this, Nat.mul_mod_mul_right]
    change ((word (lo.val / 2^57) : U64).val ||| (word (hi.val * 2^7) : U64).val) % 2^35 = _
    rw [wval (show lo.val / 2^57 < 2^64 by omega), valWord]
    change (lo.val / 2^57 ||| hi.val * 2^7 % 2^64) % 2^35 = _
    rw [hhi_mod, Nat.or_comm, ← Nat.shiftLeft_eq,
        pack (hi.val % 2^57) 7 (lo.val / 2^57) hq]
    have hd57 : d / 2^57 = lo.val / 2^57 + hi.val * 2^7 := by
      dsimp only [d]; have : 2^64 = 2^57 * 2^7 := by decide
      rw [this, Nat.mul_assoc, Nat.mul_comm (2^57), Nat.add_mul_div_right _ _ (by decide), Nat.mul_comm]
    rw [hd57, Nat.add_comm (lo.val / 2^57)]
    have hmod35 : (hi.val * 2^7) % 2^35 = ((hi.val % 2^57) * 2^7) % 2^35 := by
      have : hi.val * 2^7 = (hi.val % 2^57) * 2^7 + 2^35 * (2^29 * (hi.val / 2^57)) := by omega
      rw [this, Nat.add_mul_mod_self_left]
    rw [Nat.add_mod, ← hmod35, ← Nat.add_mod]
  have h_hi28 : hi >>> 28#i32 = ok (word (hi.val / 2^28) : U64) := by
    rw [shri _ _ (by decide) (by decide)]; simp [Nat.shiftRight_eq_div_pow]
  have hr2_eq : hi.val / 2^28 % 2^24 = d / 2^92 % 2^24 := by
    have hd92 : d / 2^92 = hi.val / 2^28 := by
      dsimp only [d]
      rw [show (2^92 : Nat) = 2^64 * 2^28 by decide, ← Nat.div_div_eq_div_mul,
          Nat.mul_comm (2^64), Nat.add_mul_div_right _ _ (by decide),
          Nat.div_eq_of_lt hlo, Nat.zero_add]
    rw [hd92]
  have h_hi52 : hi >>> 52#i32 = ok (word (hi.val / 2^52) : U64) := by
    rw [shri _ _ (by decide) (by decide)]; simp [Nat.shiftRight_eq_div_pow]
  have hr3_eq : hi.val / 2^52 % 2^12 = d / 2^116 % 2^12 := by
    have hd116 : d / 2^116 = hi.val / 2^52 := by
      dsimp only [d]
      rw [show (2^116 : Nat) = 2^64 * 2^52 by decide, ← Nat.div_div_eq_div_mul,
          Nat.mul_comm (2^64), Nat.add_mul_div_right _ _ (by decide),
          Nat.div_eq_of_lt hlo, Nat.zero_add]
    rw [hd116]
  have hhi28_w : (word (hi.val / 2^28) : U64).val = hi.val / 2^28 := wval (show hi.val / 2^28 < 2^64 by omega)
  have hhi52_w : (word (hi.val / 2^52) : U64).val = hi.val / 2^52 := wval (show hi.val / 2^52 < 2^64 by omega)
  have hr3_w : (word (d / 2^116 % 2^12) : U64).val = d / 2^116 % 2^12 := wval (show d / 2^116 % 2^12 < 2^64 by omega)
  have mask (x : U64) : (x &&& 4095#u64) = word (x.val % 2^12) := and_mask_pow x 12 (by decide)
  unfold splitRanks
  simp only [s57,m57,s35,m35,s24,m24,h_lo57,h_hi7,h_hi28,h_hi52,bind_ok,Std.lift,
    and_mask_pow _ 57 (by decide),and_mask_pow _ 35 (by decide),and_mask_pow _ 24 (by decide),
    mask,hr0_eq,h_or1,hhi28_w,hr2_eq,hhi52_w,hr3_eq]
  rw [Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from,
      narrow _ (by rw [hr3_w];exact small (by omega)),bind_ok,core.result.Result.expect,bind_ok,hr3_w]
  exact launch_ok _ _ _ _ (by omega) (by omega) (by omega) (by omega)

theorem input_ok (x : Leaf) :
    let d := SlincsV2Prob.bytes16ToNat (bytes x)
    input x = unpack (word (specCnsLoop 63 23 (d % 2^57) 0))
      (word (specCnsLoop 40 14 (d / 2^57 % 2^35) 0))
      (word (specCnsLoop 26 12 (d / 2^92 % 2^24) 0))
      (word (specCnsLoop 14 9 (d / 2^116 % 2^12) 0)) := by
  intro d
  unfold input
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hlist⟩ :
      ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15,
        x.val = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] := by
    have hx : x.val.length = 16 := x.property
    match h : x.val, hx with
    | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15], _ =>
      exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, rfl⟩
  simp (disch := simp) only [ix, hlist, valLit, bind_ok, Std.lift,
    List.getElem_cons_zero, List.getElem_cons_succ]
  rw [split_ok]
  have hd : (core.num.U64.from_le_bytes (Std.Array.make 8#usize [b0, b1, b2, b3, b4, b5, b6, b7])).val +
      2^64 * (core.num.U64.from_le_bytes (Std.Array.make 8#usize [b8, b9, b10, b11, b12, b13, b14, b15])).val = d := by
    rw [fromLE64, fromLE64]
    have hsplit : [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] =
        [b0, b1, b2, b3, b4, b5, b6, b7] ++ [b8, b9, b10, b11, b12, b13, b14, b15] := rfl
    have hle : d = le x.val := rfl
    rw [hle, hlist, hsplit, le_app]
    rfl
  rw [hd]

end Source.Const
#print axioms Source.Const.input_ok
