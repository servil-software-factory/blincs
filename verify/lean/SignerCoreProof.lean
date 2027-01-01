/-
  SignerCoreProof.lean — Standard-axiom (`[propext, Classical.choice, Quot.sound]`) Lean 4.36.0
  proofs of all core `#![no_std]` BLINCS signer building blocks (parameterized over any `SignBackendSound B`):
    - Buffer & byte helpers (`write_node16`, `pack_pair16`, `ct_eq_bytes`)
    - Pure binary Merkle stack arithmetic (`merkle_stack_carry`, `merkle_visited_bound`)
    - Key derivation (`SecretKey::derive_with`), `HPRF` (`derive_salt_slice_with`),
      `H_MSG` (`prepare_sign_slice_with`)
    - WOTS-MT (`wots_pk_single_with`, `wots_sign_capture_with`)
    - FORS (`merkle_push_fors`, `fors_sign_compact_with`)
-/
import Aeneas
import BlincsSpec
import SignerSpec
import BlincsFlagshipVerify
import BlincsSignerVerify
import BackendContract
import ShapeAndTweaksProof
import CodingProof
import EndToEndFlagshipProof
import SignerBridge
import SignerBackendProof

open Aeneas Aeneas.Std Result ControlFlow Error
open BlincsSpec BlincsSignerSpec BlincsFlagshipProof BlincsSignerBridge BlincsSignerBackendProof

namespace BlincsSignerProof

/-! ### 1. Basic Helpers (`write_node16`, `pack_pair16`, `ct_eq_bytes`) -/

theorem slice_take16_eq_bytesToList {s : Slice Std.U8} {off : Nat} {node : Array Std.U8 16#usize}
    (hbound : off + 16 ≤ s.val.length)
    (heq : ∀ k (hk : k < 16), s.val[off + k]'(by omega) = node.val[k]'(by have := node.property; scalar_tac)) :
    ((sliceToList s).drop off).take 16 = bytesToList node := by
  have hn16 : node.val.length = 16 := node.property
  apply List.ext_getElem
  · simp [sliceToList, bytesToList, hn16]; omega
  · intro k h1 h2
    have hk : k < 16 := by simp [bytesToList, hn16] at h2; exact h2
    simp only [sliceToList, bytesToList, List.getElem_take, List.getElem_drop, List.getElem_map]
    rw [heq k hk]

theorem rust_write_node16_spec (out : Slice Std.U8) (off : Std.Usize) (node : Array Std.U8 16#usize)
    (hbound : off.val + 16 ≤ out.val.length) :
    blincs.params.write_node16 out off node ⦃ out1 =>
      ∃ (hlen : out1.val.length = out.val.length),
      (∀ k (hk : k < 16),
        out1.val[off.val + k]'(by omega) = node.val[k]'(by have := node.property; scalar_tac)) ∧
      (∀ idx (hidx : idx < out.val.length),
        (idx < off.val ∨ off.val + 16 ≤ idx) →
        out1.val[idx]'(by omega) = out.val[idx]'hidx) ⦄ := by
  unfold blincs.params.write_node16 blincs.params.write_node16_loop
  have hN : blincs.blincs_verify.shape.N = 16#usize := by unfold blincs.blincs_verify.shape.N; rfl
  have hmax := usize_max_ge
  apply loop.spec_decr_nat
    (inv := fun q => ∃ (hi : q.2.val ≤ 16) (hlen : q.1.val.length = out.val.length),
      (∀ k (hk : k < q.2.val),
        q.1.val[off.val + k]'(by omega) = node.val[k]'(by have := node.property; scalar_tac)) ∧
      (∀ idx (hidx : idx < out.val.length),
        (idx < off.val ∨ off.val + q.2.val ≤ idx) →
        q.1.val[idx]'(by omega) = out.val[idx]'hidx))
    (measure := fun q => 16 - q.2.val)
  · intro ⟨cur, i⟩ ⟨hi, hlen, hwr, hframe⟩
    dsimp only at hi hlen hwr hframe
    unfold blincs.params.write_node16_loop.body
    rw [hN]
    by_cases hlt : i < 16#usize
    · simp only [hlt, ↓reduceIte]; have hiv : i.val < 16 := hlt
      have hlen_max : out.val.length ≤ Usize.max := out.property
      step as ⟨b, hb⟩
      step as ⟨idx, hidx⟩
      step as ⟨cur1, hcur1⟩
      step as ⟨i1, hi1⟩
      subst hcur1
      have hlen1 : (cur.set idx b).val.length = out.val.length := by simp [Slice.set_val_eq, hlen]
      refine ⟨⟨by omega, hlen1, ?_, ?_⟩, by omega⟩
      · intro k hk
        by_cases hki : k = i.val
        · subst hki; simp only [Slice.set_val_eq, show idx.val = off.val + i.val by omega, List.getElem_set_self, hb]
        · simp only [Slice.set_val_eq, List.getElem_set_ne (by omega : idx.val ≠ off.val + k)]
          exact hwr k (by omega)
      · intro j hj hout
        simp only [Slice.set_val_eq, List.getElem_set_ne (by omega : idx.val ≠ j)]
        exact hframe j hj (by omega)
    · simp only [hlt, ↓reduceIte]; apply wp_ok
      have heq : i.val = 16 := by scalar_tac
      exact ⟨hlen, fun k hk => hwr k (by omega), fun j hj hout => hframe j hj (by omega)⟩
  · exact ⟨by scalar_tac, rfl, fun _ hk => by scalar_tac, fun j hj _ => rfl⟩

theorem rust_pack_pair16_spec (a b : Array Std.U8 16#usize) :
    blincs.params.pack_pair16 a b ⦃ out => bytesToList out = bytesToList a ++ bytesToList b ⦄ := by
  unfold blincs.params.pack_pair16
  have ha : a.val.length = 16 := a.property
  have hb : b.val.length = 16 := b.property
  step*
  apply List.ext_getElem
  · simp [bytesToList, ha, hb]
  · intro k h1 h2
    have hk : k < 32 := by simp [bytesToList] at h1; exact h1
    simp only [bytesToList, Array.make, List.getElem_map]
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
      k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨
      k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨
      k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [List.getElem_append_left, List.getElem_append_right, ha,
        i_post, i1_post, i2_post, i3_post, i4_post, i5_post, i6_post, i7_post,
        i8_post, i9_post, i10_post, i11_post, i12_post, i13_post, i14_post, i15_post,
        i16_post, i17_post, i18_post, i19_post, i20_post, i21_post, i22_post, i23_post,
        i24_post, i25_post, i26_post, i27_post, i28_post, i29_post, i30_post, i31_post]

/-- Exact constant-time byte-slice equality specification (`blincs::params::ct_eq_bytes`). -/
theorem rust_ct_eq_bytes_spec (a b : Slice Std.U8) :
    blincs.params.ct_eq_bytes a b ⦃ res => res = decide (sliceToList a = sliceToList b) ⦄ := by
  unfold blincs.params.ct_eq_bytes
  by_cases heq_len : a.val.length = b.val.length
  · have hsl : Slice.len a = Slice.len b := UScalar.eq_of_val_eq heq_len
    simp only [hsl, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hloop : blincs.params.ct_eq_bytes_loop a b 0#u8 0#usize ⦃ diff =>
        (diff = 0#u8) ↔ sliceToList a = sliceToList b ⦄ := by
      unfold blincs.params.ct_eq_bytes_loop
      apply loop.spec_decr_nat
        (inv := fun q => ∃ (hi : q.2.val ≤ a.val.length),
          (q.1 = 0#u8 ↔ ∀ k (hk : k < q.2.val),
            a.val[k]'(by omega) = b.val[k]'(by omega)))
        (measure := fun q => a.val.length - q.2.val)
      · intro ⟨diff, i⟩ ⟨hi, hiff⟩
        dsimp only at hi hiff
        unfold blincs.params.ct_eq_bytes_loop.body
        by_cases hlt : i < Slice.len a
        · simp only [hlt, ↓reduceIte]
          have hiv : i.val < a.val.length := hlt
          have hlen_max : a.val.length ≤ Usize.max := a.property
          step as ⟨x, hx⟩; step as ⟨y, hy⟩
          step as ⟨xy, _, hxy_bv⟩; step as ⟨d1, _, hd1_bv⟩; step as ⟨i1, hi1⟩
          refine ⟨⟨by omega, ?_⟩, by omega⟩
          have hd1_zero : d1 = 0#u8 ↔ diff = 0#u8 ∧ x = y := by
            constructor
            · intro hz
              have hbv : (diff.bv : BitVec 8) ||| ((x.bv : BitVec 8) ^^^ (y.bv : BitVec 8)) = 0#8 :=
                calc (diff.bv : BitVec 8) ||| ((x.bv : BitVec 8) ^^^ (y.bv : BitVec 8))
                    = (diff.bv : BitVec 8) ||| (xy.bv : BitVec 8) := congrArg ((diff.bv : BitVec 8) ||| ·) hxy_bv.symm
                  _ = (d1.bv : BitVec 8) := hd1_bv.symm
                  _ = (0#u8).bv := congrArg UScalar.bv hz
              have hd0 : (diff.bv : BitVec 8) = 0#8 := by bv_decide
              have hxy0 : (x.bv : BitVec 8) = (y.bv : BitVec 8) := by bv_decide
              exact ⟨UScalar.eq_of_val_eq (congrArg BitVec.toNat hd0),
                     UScalar.eq_of_val_eq (congrArg BitVec.toNat hxy0)⟩
            · intro ⟨hd0, hxy0⟩
              have h1 : (diff.bv : BitVec 8) = 0#8 := congrArg UScalar.bv hd0
              have h2 : (x.bv : BitVec 8) = (y.bv : BitVec 8) := congrArg UScalar.bv hxy0
              have hbv : (d1.bv : BitVec 8) = 0#8 := by
                have h3 : (d1.bv : BitVec 8) = (diff.bv : BitVec 8) ||| ((x.bv : BitVec 8) ^^^ (y.bv : BitVec 8)) :=
                  calc (d1.bv : BitVec 8)
                      = (diff.bv : BitVec 8) ||| (xy.bv : BitVec 8) := hd1_bv
                    _ = (diff.bv : BitVec 8) ||| ((x.bv : BitVec 8) ^^^ (y.bv : BitVec 8)) :=
                        congrArg ((diff.bv : BitVec 8) ||| ·) hxy_bv
                rw [h3, h1, h2]; bv_decide
              exact UScalar.eq_of_val_eq (congrArg BitVec.toNat hbv)
          rw [hd1_zero, hiff]
          constructor
          · intro ⟨hprev, hcur⟩ k hk
            by_cases hki : k = i.val
            · subst hki; rw [← hx, ← hy, hcur]
            · exact hprev k (by omega)
          · intro hall
            exact ⟨fun k hk => hall k (by omega), by rw [hx, hy]; exact hall i.val (by omega)⟩
        · simp only [hlt, ↓reduceIte]; apply wp_ok; dsimp only
          have hieq : i.val = a.val.length := by
            have : ¬ i.val < a.val.length := hlt; omega
          rw [hiff]
          constructor
          · intro hall
            apply List.ext_getElem
            · simp [sliceToList, heq_len]
            · intro k hk1 hk2
              have hk : k < a.val.length := by simp [sliceToList] at hk1; exact hk1
              simp only [sliceToList, List.getElem_map]
              exact congrArg u8ToUInt8 (hall k (by omega))
          · intro heq k hk
            have hk1 : k < (sliceToList a).length := by simp [sliceToList]; omega
            have hk2 : k < (sliceToList b).length := by simp [sliceToList]; omega
            have h1 := congrArg (fun l => l[k]?) heq
            rw [List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2, Option.some.injEq] at h1
            simp only [sliceToList, List.getElem_map] at h1
            exact UScalar.eq_of_val_eq (congrArg UInt8.toNat h1)
      · exact ⟨by scalar_tac, ⟨fun _ _ hk => by scalar_tac, fun _ => rfl⟩⟩
    step with hloop as ⟨diff, hdiff⟩
    have hbb : blincs.core.hint.black_box diff ⦃ d => d = diff ⦄ := by
      unfold blincs.core.hint.black_box; apply wp_ok; rfl
    step with hbb as ⟨diff1, hdiff1⟩
    subst hdiff1
    by_cases heq : sliceToList a = sliceToList b
    · simp [heq, hdiff.mpr heq]
    · have hne : diff1 ≠ 0#u8 := fun hz => heq (hdiff.mp hz)
      simp [heq, hne]
  · have hne_sl : Slice.len a ≠ Slice.len b := fun h => heq_len (congrArg UScalar.val h)
    simp only [bne_iff_ne, ne_eq, hne_sl, not_false_eq_true, ↓reduceIte]
    apply wp_ok
    have hne : sliceToList a ≠ sliceToList b := by
      intro heq; apply heq_len
      have := congrArg List.length heq; simp [sliceToList] at this; exact this
    simp [hne]

/-! ### 2. Pure Binary Merkle Stack Arithmetic -/

/-- Exact binary-representation stack invariant after pushing leaves `0 .. n-1` into
    an `H`-level streaming Merkle stack (`slots : Array (Array U8 16) H`). -/
def MerkleStackInv (leafFn : Nat → List UInt8)
    (nodeHash : Nat → Nat → List UInt8 → List UInt8 → List UInt8)
    (H : Std.Usize) (n : Nat) (slots : Array (Array Std.U8 16#usize) H) : Prop :=
  ∀ h (hh : h < H.val), (n / 2 ^ h) % 2 = 1 →
    bytesToList (slots.val[h]'(by rw [slots.property]; exact hh)) =
      merkleNode leafFn nodeHash h (n / 2 ^ h - 1)

theorem merkle_carry_succ_div (idx h : Nat) (hlow : idx % 2 ^ h = 2 ^ h - 1) :
    (idx + 1) / 2 ^ h = idx / 2 ^ h + 1 ∧ (idx + 1) % 2 ^ h = 0 := by
  have hpos : 0 < 2 ^ h := Nat.pow_pos (by decide)
  have hdecomp : idx = (idx / 2 ^ h) * 2 ^ h + (2 ^ h - 1) := by
    have := Nat.div_add_mod idx (2 ^ h); rw [Nat.mul_comm, hlow] at this; omega
  have hsucc : idx + 1 = (idx / 2 ^ h + 1) * 2 ^ h := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  constructor
  · rw [hsucc, Nat.mul_div_cancel _ hpos]
  · rw [hsucc, Nat.mul_mod_left]

theorem merkle_no_carry_hi (idx h k : Nat) (hlow : idx % 2 ^ h = 2 ^ h - 1)
    (heven : (idx / 2 ^ h) % 2 = 0) (hgt : h < k) :
    (idx + 1) / 2 ^ k = idx / 2 ^ k := by
  have hpos : 0 < 2 ^ h := Nat.pow_pos (by decide)
  have hpow : 2 ^ k = 2 ^ h * 2 ^ (k - h) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
  have h2 : 2 ^ (k - h) = 2 * 2 ^ (k - h - 1) := by
    rw [← Nat.pow_succ', show (k - h - 1).succ = k - h by omega]
  rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  have hsucc := (merkle_carry_succ_div idx h hlow).1
  rw [hsucc, h2, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  have : (idx / 2 ^ h + 1) / 2 = idx / 2 ^ h / 2 := by omega
  rw [this]

theorem merkle_carry_step_mod (idx h : Nat) (hlow : idx % 2 ^ h = 2 ^ h - 1)
    (hodd : (idx / 2 ^ h) % 2 = 1) :
    idx % 2 ^ (h + 1) = 2 ^ (h + 1) - 1 := by
  have hpos : 0 < 2 ^ h := Nat.pow_pos (by decide)
  have h1 : idx = (idx / 2 ^ h) * 2 ^ h + (2 ^ h - 1) := by
    have := Nat.div_add_mod idx (2 ^ h); rw [Nat.mul_comm, hlow] at this; omega
  have h2 : idx / 2 ^ h = 2 * (idx / 2 ^ h / 2) + 1 := by omega
  have hmul : (2 * (idx / 2 ^ h / 2) + 1) * 2 ^ h = (idx / 2 ^ h / 2) * (2 ^ h * 2) + 2 ^ h := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm 2, Nat.mul_assoc, Nat.mul_comm 2]
  have h3 : idx = (idx / 2 ^ h / 2) * 2 ^ (h + 1) + (2 ^ (h + 1) - 1) := by
    rw [Nat.pow_succ]; rw [h2, hmul] at h1; omega
  have hlt : 2 ^ (h + 1) - 1 < 2 ^ (h + 1) := by
    have : 0 < 2 ^ (h + 1) := Nat.pow_pos (by decide); omega
  rw [h3, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt]

theorem merkle_visited_step (idx h u : Nat) (hlow : idx % 2 ^ h = 2 ^ h - 1) :
    (u + 1) * 2 ^ h ≤ idx + 1 ↔ (u + 1) * 2 ^ h ≤ idx ∨ u = idx / 2 ^ h := by
  have hpos : 0 < 2 ^ h := Nat.pow_pos (by decide)
  have h1 : idx = (idx / 2 ^ h) * 2 ^ h + (2 ^ h - 1) := by
    have := Nat.div_add_mod idx (2 ^ h); rw [Nat.mul_comm, hlow] at this; omega
  have h2 : idx + 1 = (idx / 2 ^ h + 1) * 2 ^ h := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  constructor
  · intro hle
    by_cases heq : u = idx / 2 ^ h
    · exact Or.inr heq
    · left
      have hlt : u + 1 ≤ idx / 2 ^ h := by
        have : (u + 1) * 2 ^ h ≤ (idx / 2 ^ h + 1) * 2 ^ h := by omega
        have := Nat.le_of_mul_le_mul_right this hpos
        omega
      have : (u + 1) * 2 ^ h ≤ (idx / 2 ^ h) * 2 ^ h := Nat.mul_le_mul_right _ hlt
      omega
  · rintro (h | rfl)
    · omega
    · omega

theorem merkle_not_visited_gt (idx h k u : Nat) (hlow : idx % 2 ^ h = 2 ^ h - 1)
    (heven : (idx / 2 ^ h) % 2 = 0) (hgt : h < k) (hle : (u + 1) * 2 ^ k ≤ idx + 1) :
    (u + 1) * 2 ^ k ≤ idx := by
  have hposk : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have hdiv : u + 1 ≤ (idx + 1) / 2 ^ k := by
    exact (Nat.le_div_iff_mul_le hposk).mpr hle
  rw [merkle_no_carry_hi idx h k hlow heven hgt] at hdiv
  exact (Nat.le_div_iff_mul_le hposk).mp hdiv

/-! ### 3. Key Derivation, `HPRF` Salt Derivation, & `prepare_sign_slice_with` -/

def embeddedShapeVal : blincs.blincs_verify.shape.Shape :=
  { raw := Array.make 4#usize [37#u8, 13#u8, 0#u8, 8#u8]
    d := 2#u8
    heights := Array.make 4#usize [9#u8, 13#u8, 0#u8, 0#u8]
    total_height := 22#u8 }

theorem embedded_shape_toFlag :
    toFlagShape embeddedShapeVal =
    { raw := Array.make 4#usize [37#u8, 13#u8, 0#u8, 8#u8]
      d := 2#u8
      heights := Array.make 4#usize [9#u8, 13#u8, 0#u8, 0#u8]
      total_height := 22#u8 } := rfl

theorem embedded_shape_spec :
    BlincsShapeProof.shapeToSpec (toFlagShape embeddedShapeVal) = compactShapeSpec := by
  rw [embedded_shape_toFlag]; decide

private theorem u64ToUInt64_eq_ofNat (w : Std.U64) : u64ToUInt64 w = UInt64.ofNat w.val := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change w.bv.toNat = w.bv.toNat % 2 ^ 64
  exact (Nat.mod_eq_of_lt w.bv.isLt).symm

theorem embedded_shape_valid :
    BlincsShapeProof.ShapeValid (toFlagShape embeddedShapeVal) := by
  rw [embedded_shape_toFlag]
  unfold BlincsShapeProof.ShapeValid
  refine ⟨by decide, by decide, by decide, by decide, ?_, by decide⟩
  intro i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> decide +revert

theorem rust_shape_embedded_spec :
    blincs.blincs_verify.shape.Shape.EMBEDDED ⦃ s => s = embeddedShapeVal ⦄ := by
  unfold blincs.blincs_verify.shape.Shape.EMBEDDED
    blincs.blincs_verify.shape.Shape.pack_const
    blincs.blincs_verify.shape.Shape.new
    blincs.blincs_verify.shape.Shape.validate_parts
    blincs.blincs_verify.shape.MAX_HT_LAYERS
  have hmax := usize_max_ge
  simp only [Std.lift, bind_ok]
  have hempty : core.slice.Slice.is_empty (Array.make 2#usize [9#u8, 13#u8]).to_slice ⦃ b => b = false ⦄ := by
    unfold core.slice.Slice.is_empty; apply wp_ok; simp
  step with hempty as ⟨b_emp, hb_emp⟩
  subst hb_emp
  have hn4 : ¬ (Slice.len (Array.make 2#usize [9#u8, 13#u8]).to_slice > 4#usize) := by
    intro hgt; have : (4#usize).val < 2 := by simp at hgt
    have : (4#usize).val = 4 := rfl; omega
  simp only [Bool.false_eq_true, hn4, ↓reduceIte]
  have hnew_loop :
      blincs.blincs_verify.shape.Shape.new_loop
        (Array.make 2#usize [9#u8, 13#u8]).to_slice (Array.repeat 4#usize 0#u8) 0#usize ⦃ ha =>
          ha = Array.make 4#usize [9#u8, 13#u8, 0#u8, 0#u8] ⦄ := by
    unfold blincs.blincs_verify.shape.Shape.new_loop blincs.blincs_verify.shape.Shape.new_loop.body
    rw [loop]; dsimp only
    have h02 : (0#usize) < Slice.len (Array.make 2#usize [9#u8, 13#u8]).to_slice := by
      change 0 < 2; decide
    simp only [h02, ↓reduceIte]
    step as ⟨x0, hx0⟩; step as ⟨a0, ha0⟩; step as ⟨i1, hi1⟩
    have hi1_eq : i1 = 1#usize := UScalar.eq_of_val_eq (by change i1.val = 1; omega)
    subst hi1_eq
    rw [loop]; dsimp only
    have h12 : (1#usize) < Slice.len (Array.make 2#usize [9#u8, 13#u8]).to_slice := by
      change 1 < 2; decide
    simp only [h12, ↓reduceIte]
    step as ⟨x1, hx1⟩; step as ⟨a1, ha1⟩; step as ⟨i2, hi2⟩
    have hi2_eq : i2 = 2#usize := UScalar.eq_of_val_eq (by change i2.val = 2; omega)
    subst hi2_eq
    rw [loop]; dsimp only
    have hn22 : ¬ ((2#usize) < Slice.len (Array.make 2#usize [9#u8, 13#u8]).to_slice) := by
      change ¬ (2 < 2); decide
    simp only [hn22, bind_ok, ↓reduceIte]; apply wp_ok
    have hx0' : x0 = 9#u8 := by rw [hx0]; rfl
    have hx1' : x1 = 13#u8 := by rw [hx1]; rfl
    apply (Array.eq_iff a1 (Array.make 4#usize [9#u8, 13#u8, 0#u8, 0#u8])).mpr
    rw [ha1, Array.set_val_eq, ha0, Array.set_val_eq, hx0', hx1']
    simp [Array.repeat_val, Array.make]
  step with hnew_loop as ⟨h_arr1, hh_arr1⟩
  subst hh_arr1
  step as ⟨u0, hu0⟩; step as ⟨h3, hh3⟩; step as ⟨u1, hu1⟩; step as ⟨h2, hh2⟩
  step as ⟨u2, hu2⟩; step as ⟨h1, hh1⟩; step as ⟨u3, hu3⟩; step as ⟨h0, hh0⟩
  step as ⟨u4, hu4⟩; step as ⟨dm1, hdm1⟩
  have hv_eq : (((((u0 ||| u1) ||| u2) ||| u3) ||| u4) ||| UScalar.cast .U32 dm1) = 0x08000D25#u32 := by
    have : u0 = 0x08000000#u32 := UScalar.eq_of_val_eq (by
      have h : u0.val = (1 <<< 27) % U32.size := hu0
      rw [Nat.shiftLeft_eq, show U32.size = 2 ^ 32 by simp [U32.size, U32.numBits]] at h
      change u0.val = 0x08000000; omega)
    have : u1 = 0#u32 := UScalar.eq_of_val_eq (by
      have hh3' : h3 = 0#u8 := by rw [hh3]; rfl
      subst hh3'; have h : u1.val = (0 <<< 20) % U32.size := hu1
      rw [Nat.shiftLeft_eq, Nat.zero_mul, Nat.zero_mod] at h; exact h)
    have : u2 = 0#u32 := UScalar.eq_of_val_eq (by
      have hh2' : h2 = 0#u8 := by rw [hh2]; rfl
      subst hh2'; have h : u2.val = (0 <<< 14) % U32.size := hu2
      rw [Nat.shiftLeft_eq, Nat.zero_mul, Nat.zero_mod] at h; exact h)
    have : u3 = 0x0D00#u32 := UScalar.eq_of_val_eq (by
      have hh1' : h1 = 13#u8 := by rw [hh1]; rfl
      subst hh1'
      have h : u3.val = (13 <<< 8) % U32.size := hu3
      rw [Nat.shiftLeft_eq, show U32.size = 2 ^ 32 by simp [U32.size, U32.numBits]] at h
      change u3.val = 0x0D00; omega)
    have : u4 = 0x24#u32 := UScalar.eq_of_val_eq (by
      have hh0' : h0 = 9#u8 := by rw [hh0]; rfl
      subst hh0'
      have h : u4.val = (9 <<< 2) % U32.size := hu4
      rw [Nat.shiftLeft_eq, show U32.size = 2 ^ 32 by simp [U32.size, U32.numBits]] at h
      change u4.val = 0x24; omega)
    have : dm1 = 1#u8 := UScalar.eq_of_val_eq (by
      have hd2 : (UScalar.cast .U8 (Slice.len (Array.make 2#usize [9#u8, 13#u8]).to_slice)).val = 2 := by
        rw [UScalar.cast_val_eq]; simp
      change dm1.val = 1; omega)
    subst_vars; decide
  rw [hv_eq]
  have hle_bytes : core.num.U32.to_le_bytes 0x08000D25#u32 = Array.make 4#usize [37#u8, 13#u8, 0#u8, 8#u8] := by
    apply (Array.eq_iff _ _).mpr
    simp only [core.num.U32.to_le_bytes, Array.make, Array.from_val]
    rw [BitVec.toLEBytes, BitVec.toLEBytes, BitVec.toLEBytes, BitVec.toLEBytes, BitVec.toLEBytes]
    decide
  rw [hle_bytes]
  have hd2 : UScalar.cast .U8 (Slice.len (Array.make 2#usize [9#u8, 13#u8]).to_slice) = 2#u8 :=
    UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; simp)
  rw [hd2]
  have hcast2 : (UScalar.cast .Usize 2#u8).val = 2 := by
    rw [UScalar.cast_val_eq]
    have hlt2 : (2#u8).val < 2 ^ UScalarTy.Usize.numBits := by
      cases System.Platform.numBits_eq with
      | inl h32 => simp [UScalarTy.numBits, h32]
      | inr h64 => simp [UScalarTy.numBits, h64]
    exact Nat.mod_eq_of_lt hlt2
  have hvloop :
      blincs.blincs_verify.shape.Shape.validate_parts_loop
        (Array.make 4#usize [37#u8, 13#u8, 0#u8, 8#u8]) 2#u8
        (Array.make 4#usize [9#u8, 13#u8, 0#u8, 0#u8]) 0#u16 0#usize ⦃ r =>
          r = core.result.Result.Ok embeddedShapeVal ⦄ := by
    unfold blincs.blincs_verify.shape.Shape.validate_parts_loop
      blincs.blincs_verify.shape.Shape.validate_parts_loop.body
      blincs.blincs_verify.shape.MAX_HT_LAYERS
      blincs.blincs_verify.shape.MAX_LAYER_HEIGHT
      blincs.blincs_verify.shape.MIN_TOTAL_HEIGHT
      blincs.blincs_verify.shape.MAX_TOTAL_HEIGHT
    -- i = 0
    rw [loop]; dsimp only
    have h04 : (0#usize) < 4#usize := by change 0 < 4; decide
    have h02u : (0#usize) < UScalar.cast .Usize 2#u8 := by
      change (0#usize).val < (UScalar.cast .Usize 2#u8).val; rw [hcast2]; decide
    simp only [h04, h02u, Std.lift, bind_ok, ↓reduceIte]
    step as ⟨v0, hv0⟩
    have hv0_eq : v0 = 9#u8 := by rw [hv0]; rfl
    subst hv0_eq; simp only [show ¬ (9#u8 = 0#u8) by decide, show ¬ (9#u8 > 40#u8) by decide, ↓reduceIte]
    step as ⟨tot1, htot1⟩; step as ⟨j1, hj1⟩
    have htot1_eq : tot1 = 9#u16 := UScalar.eq_of_val_eq (by change tot1.val = 9; scalar_tac)
    have hj1_eq : j1 = 1#usize := UScalar.eq_of_val_eq (by change j1.val = 1; omega)
    subst htot1_eq hj1_eq
    -- i = 1
    rw [loop]; dsimp only
    have h14 : (1#usize) < 4#usize := by change 1 < 4; decide
    have h12u : (1#usize) < UScalar.cast .Usize 2#u8 := by
      change (1#usize).val < (UScalar.cast .Usize 2#u8).val; rw [hcast2]; decide
    simp only [h14, h12u, ↓reduceIte]
    step as ⟨v1, hv1⟩
    have hv1_eq : v1 = 13#u8 := by rw [hv1]; rfl
    subst hv1_eq; simp only [show ¬ (13#u8 = 0#u8) by decide, show ¬ (13#u8 > 40#u8) by decide, ↓reduceIte]
    step as ⟨tot2, htot2⟩; step as ⟨j2, hj2⟩
    have htot2_eq : tot2 = 22#u16 := UScalar.eq_of_val_eq (by change tot2.val = 22; scalar_tac)
    have hj2_eq : j2 = 2#usize := UScalar.eq_of_val_eq (by change j2.val = 2; omega)
    subst htot2_eq hj2_eq
    -- i = 2
    rw [loop]; dsimp only
    have h24 : (2#usize) < 4#usize := by change 2 < 4; decide
    have hn22u : ¬ ((2#usize) < UScalar.cast .Usize 2#u8) := by
      change ¬ ((2#usize).val < (UScalar.cast .Usize 2#u8).val); rw [hcast2]; decide
    simp only [h24, hn22u, ↓reduceIte]
    step as ⟨v2, hv2⟩
    have hv2_eq : v2 = 0#u8 := by rw [hv2]; rfl
    subst hv2_eq; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    step as ⟨j3, hj3⟩
    have hj3_eq : j3 = 3#usize := UScalar.eq_of_val_eq (by change j3.val = 3; omega)
    subst hj3_eq
    -- i = 3
    rw [loop]; dsimp only
    have h34 : (3#usize) < 4#usize := by change 3 < 4; decide
    have hn32u : ¬ ((3#usize) < UScalar.cast .Usize 2#u8) := by
      change ¬ ((3#usize).val < (UScalar.cast .Usize 2#u8).val); rw [hcast2]; decide
    simp only [h34, hn32u, ↓reduceIte]
    step as ⟨v3, hv3⟩
    have hv3_eq : v3 = 0#u8 := by rw [hv3]; rfl
    subst hv3_eq; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    step as ⟨j4, hj4⟩
    have hj4_eq : j4 = 4#usize := UScalar.eq_of_val_eq (by change j4.val = 4; omega)
    subst hj4_eq
    -- i = 4 (done)
    rw [loop]; dsimp only
    have hn44 : ¬ ((4#usize) < 4#usize) := by change ¬ (4 < 4); decide
    simp only [hn44, bind_ok, ↓reduceIte,
      show ¬ (22#u16 < UScalar.cast .U16 8#u8) by decide,
      show ¬ (22#u16 > UScalar.cast .U16 46#u8) by decide]
    apply wp_ok; rfl
  step with hvloop as ⟨res, hres⟩
  subst hres; apply wp_ok; rfl

theorem t_kdf_val (dom : Std.U8) (tag : Std.U64) (hdom : dom.val < 16) (htag : tag.val < 2 ^ 47) :
    blincs.blincs_verify.shape.t_kdf dom tag ⦃ out =>
      u64ToUInt64 out = UInt64.ofNat (tKdf dom.val tag.val) ⦄ := by
  rw [t_kdf_bridge]
  have h := BlincsShapeProof.rust_shape_t_kdf_spec dom tag hdom htag
  exact WP.spec_mono h (fun out hout => hout.1)

theorem rust_t_fors_prf_spec (j : Std.U64) (tree : Std.U8) (pair : Std.U16)
    (hj : j.val < 2 ^ 46) (ht : tree.val < 11) (hp : pair.val < 2048) :
    blincs.blincs_verify.shape.t_fors_prf j tree pair ⦃ r =>
      u64ToUInt64 r = UInt64.ofNat (tForsPrf j.val tree.val pair.val) ∧
      r.val = tForsPrf j.val tree.val pair.val ⦄ := by
  rw [t_fors_prf_bridge]
  unfold blincs_verify.shape.t_fors_prf tForsPrf
  exact BlincsShapeProof.rust_shape_t_fors_spec 1#u8 j tree pair (by decide) hj (by omega) (by omega)

theorem rust_t_fors_node_spec (j : Std.U64) (tree : Std.U8) (h : Std.U8) (u : Std.U16)
    (hj : j.val < 2 ^ 46) (ht : tree.val < 11) (hh1 : 1 ≤ h.val) (hh2 : h.val ≤ 12)
    (hu : u.val < 2 ^ (12 - h.val)) :
    blincs.blincs_verify.shape.t_fors_node j tree h u ⦃ r =>
      u64ToUInt64 r = UInt64.ofNat (tForsNode j.val tree.val h.val u.val) ∧
      r.val = tForsNode j.val tree.val h.val u.val ⦄ := by
  rw [t_fors_node_bridge]
  unfold blincs_verify.shape.t_fors_node tForsNode
  have hA : blincs_verify.shape.FORS_A = 12#usize := by unfold blincs_verify.shape.FORS_A; rfl
  rw [hA]
  step as ⟨i, hi⟩
  have hiv : i.val = 12 := by scalar_tac
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2, hi2_bv⟩
  have hi2v : i2.val = 2 ^ (12 - h.val) := by
    have hsh : i2.val = (1 <<< i1.val) % U16.size := hi2
    rw [Nat.shiftLeft_eq, Nat.one_mul] at hsh
    have h11 : i1.val = 12 - h.val := by omega
    have hpow_lt : 2 ^ i1.val < U16.size := by
      have h16 : U16.size = 2 ^ 16 := by simp [U16.size, U16.numBits]
      rw [h16]; exact Nat.pow_lt_pow_right (by decide) (by omega)
    rw [hsh, Nat.mod_eq_of_lt hpow_lt, h11]
  have hi3_lt : i2.val + u.val < 4096 := by
    have hpow2 : 2 ^ (12 - h.val) + 2 ^ (12 - h.val) ≤ 4096 := by
      have : 2 ^ (12 - h.val) + 2 ^ (12 - h.val) = 2 ^ (12 - h.val + 1) := by rw [Nat.pow_succ]; omega
      rw [this]; exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega : 12 - h.val + 1 ≤ 12)) (by decide)
    omega
  step as ⟨i3, hi3⟩
  have hspec := BlincsShapeProof.rust_shape_t_fors_spec 3#u8 j tree i3 (by decide) hj (by omega) (by omega)
  exact WP.spec_mono hspec (fun r hr => by rw [hi3, hi2v] at hr; exact hr)

private theorem bv64_or_mul_add (a b : BitVec 64) (q k : Nat) (ha : a.toNat = q * 2 ^ k)
    (hb : b.toNat < 2 ^ k) (hsum : a.toNat + b.toNat < 2 ^ 64) :
    (a ||| b).toNat = a.toNat + b.toNat := by
  have hbv_and : (a &&& b) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i _
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases hlt : i < k
    · have ha0 : a.getLsbD i = false := by
        change a.toNat.testBit i = false
        rw [ha, Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hpow : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
        have h2 : 2 ^ (k - i) = 2 * 2 ^ (k - i - 1) := by rw [← Nat.pow_succ', show (k - i - 1).succ = k - i by omega]
        rw [hpow, ← Nat.mul_assoc, Nat.mul_right_comm q (2 ^ i) (2 ^ (k - i)),
            Nat.mul_div_cancel _ (Nat.pow_pos (by decide)), h2, Nat.mul_comm 2, Nat.and_comm, Nat.and_one_is_mod]
        simp [Nat.mul_mod]
      rw [ha0]; rfl
    · have hb0 : b.getLsbD i = false := by
        change b.toNat.testBit i = false
        exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [hb0]; simp
  have hbv_or : (a ||| b) = a + b := (BitVec.add_eq_or_of_and_eq_zero a b hbv_and).symm
  rw [hbv_or, BitVec.toNat_add]
  exact Nat.mod_eq_of_lt hsum

theorem rust_t_wots_prf_spec (layer : Std.U8) (pos : Std.U64) (pair : Std.U8)
    (hl : layer.val < 4) (hp : pos.val < 2 ^ 46) (hpr : pair.val < 32) :
    blincs.blincs_verify.shape.t_wots_prf layer pos pair ⦃ r =>
      u64ToUInt64 r = UInt64.ofNat (tWotsPrf layer.val pos.val pair.val) ∧
      r.val = tWotsPrf layer.val pos.val pair.val ⦄ := by
  rw [t_wots_prf_bridge]
  unfold blincs_verify.shape.t_wots_prf tWotsPrf
  have hU64 : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
  have hM40 : blincs_verify.shape.M40 ⦃ m => m.val = 2 ^ 40 - 1 ⦄ := by
    unfold blincs_verify.shape.M40
    step as ⟨a, ha⟩; step as ⟨b, hb⟩
    have hav : a.val = 2 ^ 40 := by
      have h : a.val = (1 <<< 40) % U64.size := ha
      rw [Nat.shiftLeft_eq, Nat.one_mul, hU64, Nat.mod_eq_of_lt (by decide)] at h; exact h
    omega
  have hhi6 : blincs_verify.shape.hi6 pos ⦃ r => r.val = hi6 pos.val ⦄ := by
    unfold blincs_verify.shape.hi6 hi6
    step as ⟨i, hi⟩
    have hiv : i.val = pos.val / 2 ^ 40 := by
      have h : i.val = pos.val >>> 40 := hi; rw [Nat.shiftRight_eq_div_pow] at h; exact h
    step as ⟨i1, hi1⟩
    have hsh : i1.val = (i.val <<< 58) % U64.size := hi1
    rw [Nat.shiftLeft_eq] at hsh
    have hlt64 : i.val * 2 ^ 58 < U64.size := by
      have : i.val < 64 := by rw [hiv]; omega
      omega
    rw [hsh, Nat.mod_eq_of_lt hlt64, hiv]
  step with hhi6 as ⟨i, hi⟩
  step as ⟨i1, hi1⟩; step as ⟨i2, hi2, hi2_bv⟩
  step as ⟨i3, hi3⟩; step as ⟨i4, hi4, hi4_bv⟩
  step as ⟨i5, hi5⟩; step as ⟨i6, hi6v⟩; step as ⟨i7, hi7, hi7_bv⟩
  step with hM40 as ⟨m40, hm40⟩
  step as ⟨i9, hi9, hi9_bv⟩; step as ⟨i10, hi10⟩; step as ⟨i11, hi11, hi11_bv⟩
  step as ⟨i12, hi12⟩
  have hq_lt : pos.val / 2 ^ 40 < 64 := by omega
  have hv1 : i1.val = 2 ^ 54 := by
    have h : i1.val = (1 <<< 54) % U64.size := hi1
    rw [Nat.shiftLeft_eq, Nat.one_mul, hU64, Nat.mod_eq_of_lt (by decide)] at h; exact h
  have hv2 : i2.val = hi6 pos.val + 2 ^ 54 := by
    have h1 := congrArg BitVec.toNat hi2_bv
    change i2.val = (i.bv ||| i1.bv).toNat at h1
    rw [h1, bv64_or_mul_add i.bv i1.bv (pos.val / 2 ^ 40) 58 hi (by change i1.val < _; omega) (by change i.val + i1.val < _; unfold hi6 at hi; omega)]
    change i.val + i1.val = _; omega
  have hv3 : i3.val = 2 ^ 51 := by
    have h : i3.val = (1 <<< 51) % U64.size := hi3
    rw [Nat.shiftLeft_eq, Nat.one_mul, hU64, Nat.mod_eq_of_lt (by decide)] at h; exact h
  have hv4 : i4.val = hi6 pos.val + 2 ^ 54 + 1 * 2 ^ 51 := by
    have h1 := congrArg BitVec.toNat hi4_bv
    change i4.val = (i2.bv ||| i3.bv).toNat at h1
    rw [h1, bv64_or_mul_add i2.bv i3.bv (pos.val / 2 ^ 40 * 16 + 1) 54 (by change i2.val = _; rw [hv2]; unfold hi6; omega) (by change i3.val < _; omega) (by change i2.val + i3.val < _; rw [hv2, hv3]; unfold hi6; omega)]
    change i2.val + i3.val = _; omega
  have hv6 : i6.val = layer.val * 2 ^ 49 := by
    have h5 : i5.val = layer.val := by scalar_tac
    have h : i6.val = (i5.val <<< 49) % U64.size := hi6v; rw [Nat.shiftLeft_eq] at h
    have : i5.val * 2 ^ 49 < U64.size := by omega
    rw [h, Nat.mod_eq_of_lt this, h5]
  have hv7 : i7.val = hi6 pos.val + 2 ^ 54 + 1 * 2 ^ 51 + layer.val * 2 ^ 49 := by
    have h1 := congrArg BitVec.toNat hi7_bv
    change i7.val = (i4.bv ||| i6.bv).toNat at h1
    rw [h1, bv64_or_mul_add i4.bv i6.bv (pos.val / 2 ^ 40 * 128 + 9) 51 (by change i4.val = _; rw [hv4]; unfold hi6; omega) (by change i6.val < _; omega) (by change i4.val + i6.val < _; rw [hv4, hv6]; unfold hi6; omega)]
    change i4.val + i6.val = _; omega
  have hv9 : i9.val = lo40 pos.val := by
    have h1 := congrArg BitVec.toNat hi9_bv
    rw [BitVec.toNat_and] at h1
    change i9.val = pos.val &&& m40.val at h1
    rw [hm40, Nat.and_two_pow_sub_one_eq_mod] at h1; exact h1
  have hv10 : i10.val = lo40 pos.val * 2 ^ 5 := by
    have h : i10.val = (i9.val <<< 5) % U64.size := hi10; rw [Nat.shiftLeft_eq] at h
    have hlo : lo40 pos.val < 2 ^ 40 := Nat.mod_lt _ (by decide)
    have : i9.val * 2 ^ 5 < U64.size := by omega
    rw [h, Nat.mod_eq_of_lt this, hv9]
  have hv11 : i11.val = hi6 pos.val + 2 ^ 54 + 1 * 2 ^ 51 + layer.val * 2 ^ 49 + lo40 pos.val * 2 ^ 5 := by
    have h1 := congrArg BitVec.toNat hi11_bv
    change i11.val = (i7.bv ||| i10.bv).toNat at h1
    have hlo : lo40 pos.val < 2 ^ 40 := Nat.mod_lt _ (by decide)
    rw [h1, bv64_or_mul_add i7.bv i10.bv ((pos.val / 2 ^ 40 * 128 + 9) * 4 + layer.val) 49 (by change i7.val = _; rw [hv7]; unfold hi6; omega) (by change i10.val < _; omega) (by change i7.val + i10.val < _; rw [hv7, hv10]; unfold hi6; omega)]
    change i7.val + i10.val = _; omega
  have hv12 : i12.val = pair.val := by scalar_tac
  have hlo : lo40 pos.val < 2 ^ 40 := Nat.mod_lt _ (by decide)
  have hres : (i11 ||| i12).val = hi6 pos.val + 2 ^ 54 + 1 * 2 ^ 51 + layer.val * 2 ^ 49 + lo40 pos.val * 2 ^ 5 + pair.val := by
    change (i11.bv ||| i12.bv).toNat = _
    rw [bv64_or_mul_add i11.bv i12.bv (((pos.val / 2 ^ 40 * 128 + 9) * 4 + layer.val) * 2 ^ 44 + lo40 pos.val) 5 (by change i11.val = _; rw [hv11]; unfold hi6; omega) (by change i12.val < _; omega) (by change i11.val + i12.val < _; rw [hv11, hv12]; unfold hi6; omega)]
    change i11.val + i12.val = _; omega
  exact ⟨by rw [u64ToUInt64_eq_ofNat, hres], hres⟩

/-- Exact soundness of `blincs::params::pack_core_secret`: packs `shape.raw || entropy`
    into a 36-byte Core Secret without panicking. -/
theorem rust_pack_core_secret_spec (sh : blincs.blincs_verify.shape.Shape)
    (entropy : Array Std.U8 32#usize) :
    blincs.params.pack_core_secret sh entropy ⦃ cs =>
      bytesToList cs = bytesToList sh.raw ++ bytesToList entropy ⦄ := by
  unfold blincs.params.pack_core_secret blincs.blincs_verify.shape.Shape.to_bytes
  have hmax := usize_max_ge
  have hENT : blincs.params.ENTROPY_LEN = 32#usize := by unfold blincs.params.ENTROPY_LEN; rfl
  simp only [bind_ok]
  step as ⟨b0, hb0⟩; step as ⟨o1, ho1⟩
  step as ⟨b1, hb1⟩; step as ⟨o2, ho2⟩
  step as ⟨b2, hb2⟩; step as ⟨o3, ho3⟩
  step as ⟨b3, hb3⟩; step as ⟨o4, ho4⟩
  have ho4_sh : ∀ k (hk : k < 4),
      o4.val[k]'(by have := o4.property; scalar_tac) = sh.raw.val[k]'(by have := sh.raw.property; scalar_tac) := by
    intro k hk
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;>
      simp [ho4, ho3, ho2, ho1, hb0, hb1, hb2, hb3, Array.set_val_eq]
  have hloop :
      blincs.params.pack_core_secret_loop entropy o4 0#usize ⦃ cs =>
        (∀ k (hk : k < 4), cs.val[k]'(by have := cs.property; scalar_tac) = sh.raw.val[k]'(by have := sh.raw.property; scalar_tac)) ∧
        (∀ k (hk : k < 32), cs.val[4 + k]'(by have := cs.property; scalar_tac) = entropy.val[k]'(by have := entropy.property; scalar_tac)) ⦄ := by
    unfold blincs.params.pack_core_secret_loop
    apply loop.spec_decr_nat
      (inv := fun q => ∃ (hi : q.2.val ≤ 32),
        (∀ k (hk : k < 4), q.1.val[k]'(by have := q.1.property; scalar_tac) = sh.raw.val[k]'(by have := sh.raw.property; scalar_tac)) ∧
        (∀ k (hk : k < q.2.val), q.1.val[4 + k]'(by have := q.1.property; scalar_tac) = entropy.val[k]'(by have := entropy.property; scalar_tac)))
      (measure := fun q => 32 - q.2.val)
    · intro ⟨cur, i⟩ ⟨hi, hsh, hent⟩
      dsimp only at hi hsh hent
      unfold blincs.params.pack_core_secret_loop.body
      rw [hENT]
      by_cases hlt : i < 32#usize
      · simp only [hlt, ↓reduceIte]; have hiv : i.val < 32 := hlt; step*
        refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
        · intro k hk
          rw [a_post]; simp only [Array.set_val_eq, List.getElem_set_ne (by omega : i2.val ≠ k)]
          exact hsh k hk
        · intro k hk
          by_cases hki : k = i.val
          · subst hki; rw [a_post]; simp [Array.set_val_eq, show i2.val = 4 + i.val by omega, i1_post]
          · rw [a_post]; simp only [Array.set_val_eq, List.getElem_set_ne (by omega : i2.val ≠ 4 + k)]
            exact hent k (by omega)
      · simp only [hlt, ↓reduceIte]; apply wp_ok
        have heq : i.val = 32 := by scalar_tac
        exact ⟨hsh, fun k hk => hent k (by omega)⟩
    · exact ⟨by scalar_tac, ho4_sh, fun _ hk => by scalar_tac⟩
  step with hloop as ⟨cs, hcs_sh, hcs_ent⟩
  have hr4 : sh.raw.val.length = 4 := sh.raw.property
  have he32 : entropy.val.length = 32 := entropy.property
  have h36 : cs.val.length = 36 := cs.property
  apply List.ext_getElem
  · simp [bytesToList, hr4, he32, h36]
  · intro k h1 h2
    have hk : k < 36 := by simp [bytesToList, h36] at h1; exact h1
    simp only [bytesToList, List.getElem_map]
    by_cases hlt : k < 4
    · rw [List.getElem_append_left (by simp [hr4]; exact hlt), List.getElem_map]
      exact congrArg u8ToUInt8 (hcs_sh k hlt)
    · rw [List.getElem_append_right (by simp [hr4]; omega), List.getElem_map]
      have hidx : 4 + (k - 4) = k := by omega
      have := hcs_ent (k - 4) (by omega)
      simp only [hidx] at this
      simpa [hr4] using congrArg u8ToUInt8 this

private theorem shapeFromBytes_raw_eq (raw : List UInt8) (sp : ShapeSpec)
    (h : shapeFromBytes raw = some sp) : sp.raw = raw := by
  unfold shapeFromBytes at h
  by_cases h0 : raw.length ≠ 4
  · rw [ite_eq_left h0] at h; cases h
  · rw [ite_eq_right h0] at h; dsimp only at h
    by_cases h1 : ((loadLE32 raw 0).toNat >>> 27) &&& 31 ≠ 1
    · rw [ite_eq_left h1] at h; cases h
    · rw [ite_eq_right h1] at h
      by_cases h2 : ((loadLE32 raw 0).toNat >>> 26) &&& 1 ≠ 0
      · rw [ite_eq_left h2] at h; cases h
      · rw [ite_eq_right h2] at h
        generalize hb1 : (! _) = b1 at h
        cases b1
        · rw [ite_eq_right (by decide)] at h
          generalize hb2 : (_ || _) = b2 at h
          cases b2
          · rw [ite_eq_right (by decide)] at h; cases h; rfl
          · rw [ite_eq_left rfl] at h; cases h
        · rw [ite_eq_left rfl] at h; cases h

/-- Exact soundness of `blincs::params::SecretKey::from_parts_with`:
    packs `core_secret = shape.raw || entropy` and derives `(P, sk_tree, sk_prf)` via the
    two-step isolated `master` KDF (`0xE:5 -> 0xE:4/1/0`). -/
theorem rust_secret_key_from_parts_with_spec {T : Type _}
    (S : blincs.backend.SignBackend T) (hS : SignBackendSound S)
    (shape : blincs.blincs_verify.shape.Shape) (entropy : Array Std.U8 32#usize) :
    blincs.params.SecretKey.from_parts_with S shape entropy ⦃ sk =>
      bytesToList sk.core_secret = bytesToList shape.raw ++ bytesToList entropy ∧
      sk.shape = shape ∧
      bytesToList sk.p = derivePSpec (bytesToList entropy) (bytesToList shape.raw) ∧
      bytesToList sk.sk_tree = deriveSkTreeSpec (bytesToList entropy) (bytesToList shape.raw) ∧
      bytesToList sk.sk_prf = deriveSkPrfSpec (bytesToList entropy) (bytesToList shape.raw) ⦄ := by
  unfold blincs.params.SecretKey.from_parts_with
    blincs.blincs_verify.shape.Shape.to_bytes
    blincs.blincs_verify.shape.T_MASTER
    blincs.blincs_verify.shape.T_PK_SEED
    blincs.blincs_verify.shape.T_SK_TREE
    blincs.blincs_verify.shape.T_SK_PRF
  simp only [bind_ok]
  step with rust_pack_core_secret_spec shape entropy as ⟨core_secret, hcs⟩
  step with t_kdf_val 14#u8 5#u64 (by decide) (by decide) as ⟨tm, htm⟩
  step with hS.thash32_in4_spec entropy shape.raw tm as ⟨master, hmaster⟩
  step with t_kdf_val 14#u8 4#u64 (by decide) (by decide) as ⟨tpk, htpk⟩
  step with hS.thash32_in0_spec master tpk as ⟨p, hp⟩
  step with t_kdf_val 14#u8 1#u64 (by decide) (by decide) as ⟨tst, htst⟩
  step with hS.thash32_in0_spec master tst as ⟨sk_tree, hsk_tree⟩
  step with t_kdf_val 14#u8 0#u64 (by decide) (by decide) as ⟨tsp, htsp⟩
  step with hS.thash32_in0_spec master tsp as ⟨sk_prf, hsk_prf⟩
  have hm_eq : bytesToList master = deriveMasterSpec (bytesToList entropy) (bytesToList shape.raw) := by
    rw [hmaster, htm]; rfl
  refine ⟨hcs, ?_, ?_, ?_⟩
  · rw [hp, hm_eq, htpk]; rfl
  · rw [hsk_tree, hm_eq, htst]; rfl
  · rw [hsk_prf, hm_eq, htsp]; rfl

/-- Exact soundness & completeness of `blincs::params::SecretKey::derive_with`:
    validates `shape4 = core_secret[0..4]` against `BlincsSpec.shapeFromBytes`, and when valid
    derives `(P, sk_tree, sk_prf)` via the two-step isolated `master` KDF (`0xE:5 -> 0xE:4/1/0`). -/
theorem rust_secret_key_derive_with_spec {T : Type _}
    (S : blincs.backend.SignBackend T) (hS : SignBackendSound S)
    (core_secret : Array Std.U8 36#usize) :
    blincs.params.SecretKey.derive_with S core_secret ⦃ res =>
      (∀ sk, res = core.result.Result.Ok sk →
        sk.core_secret = core_secret ∧
        BlincsShapeProof.ShapeValid (toFlagShape sk.shape) ∧
        shapeFromBytes ((bytesToList core_secret).take 4) = some (BlincsShapeProof.shapeToSpec (toFlagShape sk.shape)) ∧
        bytesToList sk.shape.raw = (bytesToList core_secret).take 4 ∧
        bytesToList sk.p = derivePSpec ((bytesToList core_secret).drop 4) ((bytesToList core_secret).take 4) ∧
        bytesToList sk.sk_tree = deriveSkTreeSpec ((bytesToList core_secret).drop 4) ((bytesToList core_secret).take 4) ∧
        bytesToList sk.sk_prf = deriveSkPrfSpec ((bytesToList core_secret).drop 4) ((bytesToList core_secret).take 4)) ∧
      (∀ e, res = core.result.Result.Err e →
        (∃ is_e, e = blincs.params.InvalidCoreSecret.InvalidShape is_e) ∧
        shapeFromBytes ((bytesToList core_secret).take 4) = none) ⦄ := by
  unfold blincs.params.SecretKey.derive_with
  have hmax := usize_max_ge
  have hENT : blincs.params.ENTROPY_LEN = 32#usize := by unfold blincs.params.ENTROPY_LEN; rfl
  step as ⟨b0, hb0⟩; step as ⟨b1, hb1⟩; step as ⟨b2, hb2⟩; step as ⟨b3, hb3⟩
  let s4arr : Array Std.U8 4#usize := Array.make 4#usize [b0, b1, b2, b3]
  have hs4_eq : bytesToList s4arr = (bytesToList core_secret).take 4 := by
    have h36 : core_secret.val.length = 36 := core_secret.property
    apply List.ext_getElem
    · simp [s4arr, bytesToList, h36]
    · intro k h1 h2
      have hk : k < 4 := by simp [s4arr, bytesToList] at h1; exact h1
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;>
        simp [s4arr, bytesToList, hb0, hb1, hb2, hb3]
  rw [shape_from_bytes_bridge]
  have hfb : blincs_verify.shape.Shape.from_bytes s4arr ⦃ r =>
      (∀ s, r = core.result.Result.Ok s →
        BlincsShapeProof.ShapeValid s ∧
        shapeFromBytes (bytesToList s4arr) = some (BlincsShapeProof.shapeToSpec s) ∧
        bytesToList s.raw = bytesToList s4arr) ∧
      (∀ e, r = core.result.Result.Err e → shapeFromBytes (bytesToList s4arr) = none) ⦄ := by
    have hspec := BlincsShapeProof.rust_shape_from_bytes_spec s4arr
    refine WP.spec_mono hspec (fun r hr => ?_)
    constructor
    · intro s hs; subst hs
      rcases hr with ⟨hvalid, hok⟩
      have hspec_eq : shapeFromBytes (bytesToList s4arr) = some (BlincsShapeProof.shapeToSpec s) := by
        simpa using hok
      have hraw_eq : bytesToList s.raw = bytesToList s4arr :=
        shapeFromBytes_raw_eq _ _ hspec_eq
      exact ⟨hvalid, hspec_eq, hraw_eq⟩
    · intro e he; subst he; exact hr
  step with hfb as ⟨rflag, hrok, hrerr⟩
  cases rflag with
  | Err e =>
    simp only [mapFlagShapeRes]
    apply wp_ok
    exact ⟨(fun _ h => by cases h), (fun e' he' => ⟨⟨fromFlagInvalidShape e, by cases he'; rfl⟩, by rw [← hs4_eq]; exact hrerr e rfl⟩)⟩
  | Ok sflag =>
    simp only [mapFlagShapeRes]
    rcases hrok sflag rfl with ⟨hvalid, hsfb, hsraw⟩
    have hloop :
        blincs.params.SecretKey.derive_with_loop core_secret (Array.repeat 32#usize 0#u8) 0#usize ⦃ ent =>
          bytesToList ent = (bytesToList core_secret).drop 4 ⦄ := by
      unfold blincs.params.SecretKey.derive_with_loop
      apply loop.spec_decr_nat
        (inv := fun q => ∃ (hi : q.2.val ≤ 32),
          ∀ k (hk : k < q.2.val),
            q.1.val[k]'(by have := q.1.property; scalar_tac) =
            core_secret.val[4 + k]'(by have := core_secret.property; scalar_tac))
        (measure := fun q => 32 - q.2.val)
      · intro ⟨arr, i⟩ ⟨hi, hinv⟩
        dsimp only at hi hinv
        unfold blincs.params.SecretKey.derive_with_loop.body
        rw [hENT]
        by_cases hlt : i < 32#usize
        · simp only [hlt, ↓reduceIte]; have hiv : i.val < 32 := hlt; step*
          refine ⟨⟨by omega, ?_⟩, by omega⟩
          intro k hk
          by_cases hki : k = i.val
          · subst hki; rw [a_post]; simp [Array.set_val_eq, i2_post, show i1.val = 4 + i.val by omega]
          · rw [a_post]; simp only [Array.set_val_eq, List.getElem_set_ne (Ne.symm hki)]; exact hinv k (by omega)
        · simp only [hlt, ↓reduceIte]; apply wp_ok
          have heq : i.val = 32 := by scalar_tac
          have h36 : core_secret.val.length = 36 := core_secret.property
          have h32 : arr.val.length = 32 := arr.property
          apply List.ext_getElem
          · simp [bytesToList, h36, h32]
          · intro k h1 h2
            have hk : k < 32 := by simp [bytesToList, h32] at h1; exact h1
            simp only [bytesToList, List.getElem_drop, List.getElem_map]
            exact congrArg u8ToUInt8 (hinv k (by omega))
      · exact ⟨by scalar_tac, fun _ hk => by scalar_tac⟩
    step with hloop as ⟨ent, hent⟩
    step with rust_secret_key_from_parts_with_spec S hS (fromFlagShape sflag) ent as ⟨sk1, hcs1, hsh1, hp1, hst1, hsp1⟩
    refine ⟨?_, fun _ h => by cases h⟩
    intro sk hsk
    injection hsk with hsk_eq; subst hsk_eq
    have htf : toFlagShape (fromFlagShape sflag) = sflag := by cases sflag; rfl
    have hraw_fs : bytesToList (fromFlagShape sflag).raw = (bytesToList core_secret).take 4 := by
      change bytesToList sflag.raw = _; rw [hsraw, hs4_eq]
    have hcs_eq : sk1.core_secret = core_secret := by
      have hbl : bytesToList sk1.core_secret = bytesToList core_secret := by
        rw [hcs1, hraw_fs, hent, List.take_append_drop]
      apply (Array.eq_iff _ _).mpr
      apply List.ext_getElem
      · rw [sk1.core_secret.property, core_secret.property]
      · intro k hk1 hk2
        have h1 := congrArg (fun l => l[k]?) hbl
        have hkl1 : k < (bytesToList sk1.core_secret).length := by simpa [bytesToList] using hk1
        have hkl2 : k < (bytesToList core_secret).length := by simpa [bytesToList] using hk2
        rw [List.getElem?_eq_getElem hkl1, List.getElem?_eq_getElem hkl2, Option.some.injEq] at h1
        simp only [bytesToList, List.getElem_map] at h1
        exact UScalar.eq_of_val_eq (congrArg UInt8.toNat h1)
    refine ⟨hcs_eq, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hsh1, htf]; exact hvalid
    · rw [hsh1, htf, ← hs4_eq]; exact hsfb
    · rw [hsh1]; exact hraw_fs
    · rw [hp1, hent, hraw_fs]
    · rw [hst1, hent, hraw_fs]
    · rw [hsp1, hent, hraw_fs]

theorem rust_derive_k_in_with_spec {T : Type _}
    (S : blincs.backend.SignBackend T) (hS : SignBackendSound S)
    (sk : blincs.params.SecretKey) (opt_rand : Array Std.U8 32#usize) :
    blincs.params.SecretKey.derive_k_in_with S sk opt_rand ⦃ k_in =>
      bytesToList k_in = thash32 (bytesToList sk.sk_prf) (bytesToList opt_rand) 32 (UInt64.ofNat (tKdf 0x3 0)) ⦄ := by
  unfold blincs.params.SecretKey.derive_k_in_with blincs.blincs_verify.shape.T_H_SALT_IN
  step with t_kdf_val 3#u8 0#u64 (by decide) (by decide) as ⟨tin, htin⟩
  step with hS.thash32_in32_spec sk.sk_prf opt_rand tin as ⟨k_in, hk_in⟩
  rw [hk_in, htin]

theorem rust_finalize_salt_with_spec {T : Type _}
    (S : blincs.backend.SignBackend T) (hS : SignBackendSound S)
    (sk : blincs.params.SecretKey) (d_salt opt_rand : Array Std.U8 32#usize) :
    blincs.params.SecretKey.finalize_salt_with S sk d_salt opt_rand ⦃ r =>
      bytesToList r =
        thash32 (bytesToList sk.sk_prf) (bytesToList d_salt ++ bytesToList opt_rand) 64 (UInt64.ofNat (tKdf 0x2 0)) ⦄ := by
  unfold blincs.params.SecretKey.finalize_salt_with blincs.blincs_verify.shape.T_H_SALT_OUT
  have hmax := usize_max_ge
  have hloop :
      blincs.params.SecretKey.finalize_salt_with_loop d_salt opt_rand (Array.repeat 64#usize 0#u8) 0#usize ⦃ blk =>
        bytesToList blk = bytesToList d_salt ++ bytesToList opt_rand ⦄ := by
    unfold blincs.params.SecretKey.finalize_salt_with_loop
    apply loop.spec_decr_nat
      (inv := fun q => ∃ (hi : q.2.val ≤ 32),
        (∀ k (hk : k < q.2.val), q.1.val[k]'(by have := q.1.property; scalar_tac) = d_salt.val[k]'(by have := d_salt.property; scalar_tac)) ∧
        (∀ k (hk : k < q.2.val), q.1.val[32 + k]'(by have := q.1.property; scalar_tac) = opt_rand.val[k]'(by have := opt_rand.property; scalar_tac)))
      (measure := fun q => 32 - q.2.val)
    · intro ⟨blk, i⟩ ⟨hi, hlo, hhi⟩
      dsimp only at hi hlo hhi
      unfold blincs.params.SecretKey.finalize_salt_with_loop.body
      by_cases hlt : i < 32#usize
      · simp only [hlt, ↓reduceIte]; have hiv : i.val < 32 := hlt; step*
        refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
        · intro k hk
          rw [a_post]; simp only [Array.set_val_eq, List.getElem_set_ne (by omega : i3.val ≠ k)]
          by_cases hki : k = i.val
          · subst hki; rw [blk641_post]; simp [Array.set_val_eq, i1_post]
          · rw [blk641_post]; simp only [Array.set_val_eq, List.getElem_set_ne (Ne.symm hki)]; exact hlo k (by omega)
        · intro k hk
          by_cases hki : k = i.val
          · subst hki; rw [a_post]; simp only [Array.set_val_eq, show i3.val = 32 + i.val by omega, List.getElem_set_self, i2_post]
          · rw [a_post]; simp only [Array.set_val_eq, List.getElem_set_ne (by omega : i3.val ≠ 32 + k)]
            rw [blk641_post]; simp only [Array.set_val_eq, List.getElem_set_ne (by omega : i.val ≠ 32 + k)]
            exact hhi k (by omega)
      · simp only [hlt, ↓reduceIte]; apply wp_ok
        have heq : i.val = 32 := by scalar_tac
        have h64 : blk.val.length = 64 := blk.property
        have hds : d_salt.val.length = 32 := d_salt.property
        have hor : opt_rand.val.length = 32 := opt_rand.property
        apply List.ext_getElem
        · simp [bytesToList, h64, hds, hor]
        · intro k h1 h2
          have hk : k < 64 := by simp [bytesToList, h64] at h1; exact h1
          simp only [bytesToList, List.getElem_map]
          by_cases hlt32 : k < 32
          · rw [List.getElem_append_left (by simp [hds]; exact hlt32), List.getElem_map, hlo k (by omega)]
          · rw [List.getElem_append_right (by simp [hds]; omega), List.getElem_map]
            have h32 : 32 + (k - 32) = k := by omega
            have hsub := hhi (k - 32) (by omega)
            simp only [h32] at hsub
            rw [hsub]; simp [hds]
    · exact ⟨by scalar_tac, fun _ hk => by scalar_tac, fun _ hk => by scalar_tac⟩
  step with hloop as ⟨blk641, hblk⟩
  step with t_kdf_val 2#u8 0#u64 (by decide) (by decide) as ⟨tout, htout⟩
  change (toFlagBackend S.blincs_verifybackendVerifyBackendInst).thash32_in64 sk.sk_prf blk641 tout ⦃ _ ⦄
  step with hS.verify_sound.thash32_in64_spec sk.sk_prf blk641 tout as ⟨r, hr⟩
  rw [hr, hblk, htout]

theorem rust_derive_salt_slice_with_spec {T : Type _}
    (S : blincs.backend.SignBackend T) (hS : SignBackendSound S)
    (sk : blincs.params.SecretKey) (opt_rand : Array Std.U8 32#usize)
    (ctx msg : Slice Std.U8) (hctx : ctx.val.length ≤ 255)
    (hmsg : 10 + ctx.val.length + msg.val.length ≤ 1024 * (2 ^ 54 - 1))
    (hmsg_u : 10 + ctx.val.length + msg.val.length ≤ Usize.max) :
    blincs.params.SecretKey.derive_salt_slice_with S sk opt_rand ctx msg ⦃ r =>
      bytesToList r = hprfSpec (bytesToList sk.sk_prf) (bytesToList opt_rand) (sliceToList ctx) (sliceToList msg) ⦄ := by
  unfold blincs.params.SecretKey.derive_salt_slice_with blincs.blincs_verify.shape.MAX_CTX_LEN
  have hle : Slice.len ctx <= 255#usize := by
    have : (Slice.len ctx).val = ctx.val.length := rfl; scalar_tac
  simp only [hle, massert, ↓reduceIte]
  step with rust_derive_k_in_with_spec S hS sk opt_rand as ⟨k_in, hk_in⟩
  step with hS.hash_d_salt_framed_spec k_in ctx msg hctx hmsg hmsg_u as ⟨d_salt, hd_salt⟩
  step with rust_finalize_salt_with_spec S hS sk d_salt opt_rand as ⟨r, hr⟩
  rw [hr, hd_salt, hk_in]; rfl

theorem rust_prepare_sign_slice_with_spec {T : Type _}
    (S : blincs.backend.SignBackend T) (hS : SignBackendSound S)
    (sk : blincs.params.SecretKey) (vk : Array Std.U8 24#usize)
    (opt_rand : Array Std.U8 32#usize) (ctx msg : Slice Std.U8)
    (hctx : ctx.val.length ≤ 255)
    (hmsg : 10 + ctx.val.length + msg.val.length ≤ 1024 * (2 ^ 54 - 1))
    (hmsg_u : 10 + ctx.val.length + msg.val.length ≤ Usize.max) :
    blincs.content.prepare_sign_slice_with S sk vk opt_rand ctx msg ⦃ res =>
      let rSpec := hprfSpec (bytesToList sk.sk_prf) (bytesToList opt_rand) (sliceToList ctx) (sliceToList msg)
      let kMsg := deriveKMsgSpec (bytesToList sk.p) (bytesToList vk) rSpec (bytesToList sk.shape.raw)
      let dMsg := blake3Keyed kMsg (ctxFrame (sliceToList ctx) (sliceToList msg))
      let xSpec := deriveXSpec (bytesToList sk.p) dMsg rSpec
      bytesToList res.1 = rSpec ∧ bytesToList res.2.1 = dMsg ∧ bytesToList res.2.2 = xSpec ⦄ := by
  unfold blincs.content.prepare_sign_slice_with
    blincs.blincs_verify.shape.MAX_CTX_LEN
    blincs.params.SecretKey.public_seed
    blincs.params.SecretKey.impl.shape
  have hle : Slice.len ctx <= 255#usize := by
    have : (Slice.len ctx).val = ctx.val.length := rfl; scalar_tac
  simp only [hle, massert, ↓reduceIte]
  step with rust_derive_salt_slice_with_spec S hS sk opt_rand ctx msg hctx hmsg hmsg_u as ⟨r, hr⟩
  rw [derive_k_msg_with_bridge, hash_d_msg_framed_with_bridge, derive_x_with_bridge]
  step with BlincsEndToEndProof.rust_derive_k_msg_with_spec (toFlagBackend S.blincs_verifybackendVerifyBackendInst) hS.verify_sound
    sk.p vk r (toFlagShape sk.shape) as ⟨k_msg, hk_msg⟩
  have hd_spec : blincs_verify.verified_path.hash_d_msg_framed_with (toFlagBackend S.blincs_verifybackendVerifyBackendInst) k_msg ctx msg ⦃ dm =>
      bytesToList dm = blake3Keyed (bytesToList k_msg) (ctxFrame (sliceToList ctx) (sliceToList msg)) ⦄ := by
    unfold blincs_verify.verified_path.hash_d_msg_framed_with
    exact hS.verify_sound.hash_d_msg_framed_spec k_msg ctx msg hctx (by omega)
  step with hd_spec as ⟨d_msg, hd_msg⟩
  step with BlincsEndToEndProof.rust_derive_x_with_spec (toFlagBackend S.blincs_verifybackendVerifyBackendInst) hS.verify_sound
    sk.p d_msg r as ⟨x, hx⟩
  refine ⟨hr, ?_, ?_⟩
  · rw [hd_msg, hk_msg, hr]; rfl
  · rw [hx, hd_msg, hk_msg, hr]; rfl

/-! ### 4. WOTS-MT Public Key & Signing (`wots_pk_single_with`, `wots_sign_capture_with`) -/

private theorem t_wots_prf_add (l pos c : Nat) :
    tWotsPrf l pos 0 + c = tWotsPrf l pos c := by
  unfold tWotsPrf; omega

private theorem t_wots_chain_add (l pos c s : Nat) :
    tWotsChain l pos 0 s + 4 * c = tWotsChain l pos c s := by
  unfold tWotsChain; omega

private theorem t_wots_chain_add_step (l pos c s : Nat) :
    tWotsChain l pos 0 0 + 4 * c + s = tWotsChain l pos c s := by
  unfold tWotsChain; omega

theorem rust_wots_prf_64_with_spec {T : Type _}
    (S : blincs.backend.SignBackend T) (hS : SignBackendSound S)
    (sk : blincs.params.SecretKey) (layer : Std.U8) (pos : Std.U64)
    (hl : layer.val < 4) (hpos : pos.val < 2 ^ 46) :
    blincs.params.SecretKey.wots_prf_64_with S sk layer pos ⦃ raw =>
      ∀ c (hc : c < 64),
        bytesToList (raw.val[c]'(by rw [raw.property]; exact hc)) =
          wotsStartSpec (bytesToList sk.sk_tree) layer.val pos.val c ⦄ := by
  unfold blincs.params.SecretKey.wots_prf_64_with
  step with rust_t_wots_prf_spec layer pos 0#u8 hl hpos (by decide) as ⟨base, _, hbase⟩
  have hlt : base.val + 31 < 2 ^ 64 := by
    have htag := (tWotsPrf_tag layer.val pos.val 31 hl hpos (by decide)).1
    have hadd := t_wots_prf_add layer.val pos.val 31
    omega
  exact WP.spec_mono (hS.wots_prf_64_spec sk.sk_tree base hlt) (fun raw hraw c hc => by
    rw [hraw c hc, hbase, t_wots_prf_add]; rfl)

theorem rust_wots_pk_single_with_spec {T : Type _}
    (S : blincs.backend.SignBackend T) (hS : SignBackendSound S)
    (sk : blincs.params.SecretKey) (layer : Std.U8) (pos : Std.U64)
    (hl : layer.val < 4) (hpos : pos.val < 2 ^ 46) :
    blincs.one_time.wots_pk_single_with S sk layer pos ⦃ pk =>
      bytesToList pk = wotsPkSpec (bytesToList sk.sk_tree) (bytesToList sk.p) layer.val pos.val ⦄ := by
  unfold blincs.one_time.wots_pk_single_with blincs.params.SecretKey.public_seed
  step with rust_wots_prf_64_with_spec S hS sk layer pos hl hpos as ⟨raw, hraw⟩
  rw [t_wots_chain_bridge]
  step with BlincsShapeProof.rust_shape_t_wots_chain_spec layer pos 0#u8 0#u8 hl hpos (by decide) (by decide) as ⟨base, _, hbase⟩
  have hlt : base.val + 255 < 2 ^ 64 := by
    have htag := (tWotsChain_tag layer.val pos.val 63 3 hl hpos (by decide) (by decide)).1
    have hadd := t_wots_chain_add_step layer.val pos.val 63 3
    omega
  step with hS.wots_chains_64_step4_spec sk.p raw base hlt as ⟨ends, hends⟩
  rw [quadfold64_with_bridge]
  step with BlincsEndToEndProof.rust_quadfold64_with_spec (toFlagBackend S.blincs_verifybackendVerifyBackendInst) hS.verify_sound
    sk.p layer pos hl hpos ends as ⟨pk, hpk⟩
  rw [hpk]
  unfold wotsPkSpec
  apply quadFold64Spec_congr
  intro c hc
  simp only [hc, ↓reduceDIte]
  have h1 := hends c hc
  rw [h1, hraw c hc, hbase,
      show tWotsChain layer.val pos.val 0 0 + 4 * c = tWotsChain layer.val pos.val c 0 by unfold tWotsChain; omega,
      show tWotsChain layer.val pos.val c 0 + 1 = tWotsChain layer.val pos.val c 1 by unfold tWotsChain; omega,
      show tWotsChain layer.val pos.val c 0 + 2 = tWotsChain layer.val pos.val c 2 by unfold tWotsChain; omega,
      show tWotsChain layer.val pos.val c 0 + 3 = tWotsChain layer.val pos.val c 3 by unfold tWotsChain; omega]
  rfl

private theorem scatter_bucket_loop_spec {N : Std.Usize}
    (b : Array Std.U8 N) (val : Std.U8) (digits : Array Std.U8 64#usize)
    (hN_max : N.val ≤ Usize.max)
    (hb_lt : ∀ c ∈ b.val.map (fun x => x.val), c < 64) :
    (loop (fun (q : Array Std.U8 64#usize × Std.Usize) =>
      if q.2 < N then do
        let ch ← Array.index_usize b q.2
        let cu ← lift (UScalar.cast .Usize ch)
        let a ← Array.update q.1 cu val
        let k1 ← q.2 + 1#usize
        ok (cont (a, k1))
      else ok (done q.1)) (digits, 0#usize)) ⦃ out =>
      ∀ c (hc : c < 64),
        (out.val[c]'(by rw [out.property]; exact hc)).val =
          if c ∈ b.val.map (fun x => x.val) then val.val
          else (digits.val[c]'(by rw [digits.property]; exact hc)).val ⦄ := by
  have hmax := usize_max_ge
  apply loop.spec_decr_nat
    (inv := fun q => ∃ (hk : q.2.val ≤ N.val),
      ∀ c (hc : c < 64),
        (q.1.val[c]'(by have := q.1.property; scalar_tac)).val =
          if c ∈ (b.val.take q.2.val).map (fun x => x.val) then val.val
          else (digits.val[c]'(by rw [digits.property]; exact hc)).val)
    (measure := fun q => N.val - q.2.val)
  · intro ⟨cur, k⟩ ⟨hk, hinv⟩
    dsimp only at hk hinv
    by_cases hlt : k < N
    · simp only [hlt, ↓reduceIte]
      have hkv : k.val < N.val := hlt
      have hkv_b : k.val < b.val.length := by rw [b.property]; exact hkv
      step as ⟨ch, hch⟩
      have hch_mem : ch.val ∈ b.val.map (fun x => x.val) := by
        rw [hch]; exact List.mem_map_of_mem (List.getElem_mem hkv_b)
      have hch_lt : ch.val < 64 := hb_lt ch.val hch_mem
      step as ⟨cu, hcu⟩
      have hcu_v : cu.val = ch.val := by rw [hcu]; scalar_tac
      have hcu_lt64 : cu.val < 64 := by omega
      step as ⟨a, ha⟩
      step as ⟨k1, hk1⟩
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      intro c hc
      have htake : (b.val.take k1.val).map (fun x => x.val) =
          (b.val.take k.val).map (fun x => x.val) ++ [ch.val] := by
        rw [hk1, List.take_succ_eq_append_getElem hkv_b, List.map_append, List.map_singleton, hch]
      rw [htake]
      by_cases hcc : c = cu.val
      · subst hcc; rw [ha]
        simp only [Array.set_val_eq, List.getElem_set_self, hcu_v, List.mem_append, List.mem_singleton, or_true, ↓reduceIte]
      · rw [ha]; simp only [Array.set_val_eq, List.getElem_set_ne (Ne.symm hcc), hinv c hc]
        have hne_ch : c ≠ ch.val := by omega
        simp only [List.mem_append, List.mem_singleton, hne_ch, or_false]
    · simp only [hlt, ↓reduceIte]; apply wp_ok
      have hkN : k.val = N.val := by have : ¬ (k.val < N.val) := hlt; omega
      have htk : b.val.take k.val = b.val := by rw [hkN, ← b.property]; exact List.take_length
      intro c hc; rw [hinv c hc, htk]
  · refine ⟨Nat.zero_le _, fun c hc => ?_⟩
    have h0z : (0#usize).val = 0 := rfl
    simp [h0z]

theorem rust_wots_mt_unrank_spec (digest : Array Std.U8 16#usize) :
    blincs_verify.coding.wots_mt_unrank digest ⦃ v =>
      ∀ c (hc : c < 64), (v.val[c]'(by rw [v.property]; exact hc)).val = wotsDigitsSpec (bytesToList digest) c ⦄ := by
  unfold blincs_verify.coding.wots_mt_unrank
    blincs_verify.coding.wots_mt_unrank_loop0 blincs_verify.coding.wots_mt_unrank_loop0.body
    blincs_verify.coding.wots_mt_unrank_loop1 blincs_verify.coding.wots_mt_unrank_loop1.body
    blincs_verify.coding.wots_mt_unrank_loop2 blincs_verify.coding.wots_mt_unrank_loop2.body
    blincs_verify.coding.wots_mt_unrank_loop3 blincs_verify.coding.wots_mt_unrank_loop3.body
  have hmax := usize_max_ge
  step with BlincsCodingProof.rust_wots_mt_buckets_spec digest as ⟨b4, b3, b2, b1, hres⟩
  rcases hsb : wotsBucketsSpec (bytesToList digest) with ⟨s4, s3, s2, s1⟩
  rw [hsb] at hres
  rcases hres with ⟨hb4, hb3, hb2, hb1, _, hlt_all⟩
  have hb1_lt : ∀ c ∈ b1.val.map (fun x => x.val), c < 64 := fun c hc => by
    apply hlt_all c; rw [hb1] at hc; simp [hc]
  have hb2_lt : ∀ c ∈ b2.val.map (fun x => x.val), c < 64 := fun c hc => by
    apply hlt_all c; rw [hb2] at hc; simp [hc]
  have hb3_lt : ∀ c ∈ b3.val.map (fun x => x.val), c < 64 := fun c hc => by
    apply hlt_all c; rw [hb3] at hc; simp [hc]
  have hb4_lt : ∀ c ∈ b4.val.map (fun x => x.val), c < 64 := fun c hc => by
    apply hlt_all c; rw [hb4] at hc; simp [hc]
  step with scatter_bucket_loop_spec b1 1#u8 (Array.repeat 64#usize 0#u8)
    (by have : (14#usize).val = 14 := rfl; omega) hb1_lt as ⟨d1, hd1⟩
  step with scatter_bucket_loop_spec b2 2#u8 d1
    (by have : (12#usize).val = 12 := rfl; omega) hb2_lt as ⟨d2, hd2⟩
  step with scatter_bucket_loop_spec b3 3#u8 d2
    (by have : (9#usize).val = 9 := rfl; omega) hb3_lt as ⟨d3, hd3⟩
  refine WP.spec_mono (scatter_bucket_loop_spec b4 4#u8 d3
    (by have : (6#usize).val = 6 := rfl; omega) hb4_lt) (fun d4 hd4 c hc => ?_)
  have hrep0 : ((Array.repeat 64#usize 0#u8).val[c]'(by simp; exact hc)).val = 0 := by
    change ((List.replicate 64 0#u8)[c]'(by simp; exact hc)).val = 0
    rw [List.getElem_replicate]; rfl
  rw [hd4 c hc, hd3 c hc, hd2 c hc, hd1 c hc, hrep0, hb4, hb3, hb2, hb1]
  unfold wotsDigitsSpec
  rw [hsb]
  rfl

set_option maxHeartbeats 800000 in
theorem rust_wots_sign_capture_with_spec {T : Type _}
    (S : blincs.backend.SignBackend T) (hS : SignBackendSound S)
    (sk : blincs.params.SecretKey) (layer : Std.U8) (pos : Std.U64)
    (digest : Array Std.U8 16#usize) (out : Slice Std.U8) (out_off : Std.Usize)
    (hl : layer.val < 4) (hpos : pos.val < 2 ^ 46)
    (hbound : out_off.val + 1024 ≤ out.val.length) :
    blincs.one_time.wots_sign_capture_with S sk layer pos digest out out_off ⦃ res =>
      ∃ (hlen : res.2.val.length = out.val.length),
      bytesToList res.1 = wotsPkSpec (bytesToList sk.sk_tree) (bytesToList sk.p) layer.val pos.val ∧
      (∀ c (_hc : c < 64),
        ((sliceToList res.2).drop (out_off.val + c * 16)).take 16 =
          wotsSignElemSpec (bytesToList sk.sk_tree) (bytesToList sk.p) layer.val pos.val (bytesToList digest) c) ∧
      (∀ idx (hidx : idx < out.val.length),
        (idx < out_off.val ∨ out_off.val + 1024 ≤ idx) →
        res.2.val[idx]'(by omega) = out.val[idx]'hidx) ⦄ := by
  unfold blincs.one_time.wots_sign_capture_with blincs.params.SecretKey.public_seed
  rw [wots_mt_unrank_bridge]
  step with rust_wots_mt_unrank_spec digest as ⟨v, hv⟩
  step with rust_wots_prf_64_with_spec S hS sk layer pos hl hpos as ⟨cur0, hcur0⟩
  have hW : blincs.blincs_verify.shape.WOTS_LEN = 64#usize := by unfold blincs.blincs_verify.shape.WOTS_LEN; rfl
  have hN : blincs.blincs_verify.shape.N = 16#usize := by unfold blincs.blincs_verify.shape.N; rfl
  have hS4 : blincs.blincs_verify.shape.WOTS_STEPS = 4#u8 := by unfold blincs.blincs_verify.shape.WOTS_STEPS; rfl
  have hmax := usize_max_ge
  have hlen_max : out.val.length ≤ Usize.max := out.property
  -- Capture step 0 (`v[c] == 4`, i.e., `4 - v[c] == 0`):
  have hloop0 :
      blincs.one_time.wots_sign_capture_with_loop0 out out_off v cur0 0#usize ⦃ out1 =>
        ∃ (hlen : out1.val.length = out.val.length),
        (∀ c (hc : c < 64), wotsDigitsSpec (bytesToList digest) c = 4 →
          ((sliceToList out1).drop (out_off.val + c * 16)).take 16 =
            wotsSignElemSpec (bytesToList sk.sk_tree) (bytesToList sk.p) layer.val pos.val (bytesToList digest) c) ∧
        (∀ idx (hidx : idx < out.val.length),
          (idx < out_off.val ∨ out_off.val + 1024 ≤ idx) →
          out1.val[idx]'(by omega) = out.val[idx]'hidx) ⦄ := by
    unfold blincs.one_time.wots_sign_capture_with_loop0
    apply loop.spec_decr_nat
      (inv := fun q => ∃ (hc : q.2.val ≤ 64) (hlen : q.1.val.length = out.val.length),
        (∀ c (hcv : c < q.2.val), wotsDigitsSpec (bytesToList digest) c = 4 →
          ((sliceToList q.1).drop (out_off.val + c * 16)).take 16 =
            wotsSignElemSpec (bytesToList sk.sk_tree) (bytesToList sk.p) layer.val pos.val (bytesToList digest) c) ∧
        (∀ idx (hidx : idx < out.val.length),
          (idx < out_off.val ∨ out_off.val + 1024 ≤ idx) →
          q.1.val[idx]'(by omega) = out.val[idx]'hidx))
      (measure := fun q => 64 - q.2.val)
    · intro ⟨buf, c0⟩ ⟨hc0, hlen, hcap, hfr⟩
      dsimp only at hc0 hlen hcap hfr
      unfold blincs.one_time.wots_sign_capture_with_loop0.body
      rw [hW]
      by_cases hlt : c0 < 64#usize
      · simp only [hlt, ↓reduceIte]; have hcv : c0.val < 64 := hlt
        step as ⟨vc, hvc⟩
        have hvc_eq : vc.val = wotsDigitsSpec (bytesToList digest) c0.val := by rw [hvc]; exact hv c0.val hcv
        by_cases h4 : vc = 4#u8
        · simp only [h4, ↓reduceIte, hN]
          step as ⟨off1, hoff1⟩
          step as ⟨off2, hoff2⟩
          step as ⟨node, hnode⟩
          step with rust_write_node16_spec buf off2 node (by omega) as ⟨buf1, hlen1, hwr1, hfr1⟩
          step as ⟨c1, hc1⟩
          refine ⟨⟨by omega, by omega, ?_, ?_⟩, by omega⟩
          · intro c _hc hv4
            by_cases hcc : c = c0.val
            · subst hcc
              have htake := slice_take16_eq_bytesToList (s := buf1) (off := off2.val) (node := node) (by omega) hwr1
              rw [show off2.val = out_off.val + c0.val * 16 by omega] at htake
              rw [htake, hnode, hcur0 c0.val hcv]
              unfold wotsSignElemSpec; rw [hv4]; rfl
            · have hsame : ((sliceToList buf1).drop (out_off.val + c * 16)).take 16 =
                  ((sliceToList buf).drop (out_off.val + c * 16)).take 16 := by
                apply List.ext_getElem
                · simp [sliceToList, hlen1, hlen]
                · intro k h1 h2
                  have hk : k < 16 := by simp [sliceToList, hlen1] at h1; omega
                  simp only [sliceToList, List.getElem_take, List.getElem_drop, List.getElem_map]
                  rw [hfr1 (out_off.val + c * 16 + k) (by omega) (by by_cases hlt' : c < c0.val <;> omega)]
              rw [hsame]; exact hcap c (by omega) hv4
          · intro idx hidx hout
            rw [hfr1 idx (by omega) (by omega)]; exact hfr idx hidx hout
        · simp only [h4, ↓reduceIte]
          step as ⟨c1, hc1⟩
          refine ⟨⟨by omega, hlen, ?_, hfr⟩, by omega⟩
          intro c hc hv4
          have hne : c ≠ c0.val := by
            intro heq; subst heq; apply h4; apply UScalar.eq_of_val_eq; change vc.val = 4; omega
          exact hcap c (by omega) hv4
      · simp only [hlt, ↓reduceIte]; apply wp_ok
        have heq : c0.val = 64 := by scalar_tac
        exact ⟨hlen, fun c hc hv4 => hcap c (by omega) hv4, hfr⟩
    · exact ⟨by scalar_tac, rfl, fun _ hc _ => by scalar_tac, fun _ _ _ => rfl⟩
  step with hloop0 as ⟨out1, hlen1, hcap0, hfr0⟩
  -- Steps `step = 0, 1, 2, 3` (`done_steps = step + 1 = 1, 2, 3, 4`):
  have hloop1 :
      blincs.one_time.wots_sign_capture_with_loop1 S sk layer pos out1 out_off v cur0 0#u8 ⦃ res =>
        ∃ (hlen : res.1.val.length = out.val.length),
        (∀ c (hc : c < 64),
          bytesToList (res.2.val[c]'(by rw [res.2.property]; exact hc)) =
            wotsChainWalk (bytesToList sk.p) layer.val pos.val c
              (wotsStartSpec (bytesToList sk.sk_tree) layer.val pos.val c) 0 4) ∧
        (∀ c (hc : c < 64),
          ((sliceToList res.1).drop (out_off.val + c * 16)).take 16 =
            wotsSignElemSpec (bytesToList sk.sk_tree) (bytesToList sk.p) layer.val pos.val (bytesToList digest) c) ∧
        (∀ idx (hidx : idx < out.val.length),
          (idx < out_off.val ∨ out_off.val + 1024 ≤ idx) →
          res.1.val[idx]'(by omega) = out.val[idx]'hidx) ⦄ := by
    unfold blincs.one_time.wots_sign_capture_with_loop1
    apply loop.spec_decr_nat
      (inv := fun q => ∃ (hs : q.2.2.val ≤ 4) (hlen : q.1.val.length = out.val.length),
        (∀ c (hc : c < 64),
          bytesToList (q.2.1.val[c]'(by have := q.2.1.property; scalar_tac)) =
            wotsChainWalk (bytesToList sk.p) layer.val pos.val c
              (wotsStartSpec (bytesToList sk.sk_tree) layer.val pos.val c) 0 q.2.2.val) ∧
        (∀ c (hc : c < 64), 4 - wotsDigitsSpec (bytesToList digest) c ≤ q.2.2.val →
          ((sliceToList q.1).drop (out_off.val + c * 16)).take 16 =
            wotsSignElemSpec (bytesToList sk.sk_tree) (bytesToList sk.p) layer.val pos.val (bytesToList digest) c) ∧
        (∀ idx (hidx : idx < out.val.length),
          (idx < out_off.val ∨ out_off.val + 1024 ≤ idx) →
          q.1.val[idx]'(by omega) = out.val[idx]'hidx))
      (measure := fun q => 4 - q.2.2.val)
    · intro ⟨buf, cur, st⟩ ⟨hs, hlen, hcur, hcap, hfr⟩
      dsimp only at hs hlen hcur hcap hfr
      unfold blincs.one_time.wots_sign_capture_with_loop1.body blincs.params.SecretKey.public_seed
      rw [hS4]
      by_cases hlt : st < 4#u8
      · simp only [hlt, ↓reduceIte]; have hstv : st.val < 4 := hlt
        rw [t_wots_chain_bridge]
        step with BlincsShapeProof.rust_shape_t_wots_chain_spec layer pos 0#u8 st hl hpos (by decide) hstv as ⟨base, _, hbase⟩
        have hlt_ctr : base.val + 252 < 2 ^ 64 := by
          have htag := (tWotsChain_tag layer.val pos.val 63 st.val hl hpos (by decide) hstv).1
          have hadd := t_wots_chain_add layer.val pos.val 63 st.val
          omega
        step with hS.wots_chains_64_step1_spec sk.p cur base hlt_ctr as ⟨cur1, hcur1⟩
        have hcur1_walk : ∀ c (hc : c < 64),
            bytesToList (cur1.val[c]'(by have := cur1.property; scalar_tac)) =
              wotsChainWalk (bytesToList sk.p) layer.val pos.val c
                (wotsStartSpec (bytesToList sk.sk_tree) layer.val pos.val c) 0 (st.val + 1) := by
          intro c hc
          have hstep1 := hcur1 c hc
          rw [hcur c hc, hbase, t_wots_chain_add] at hstep1
          have hadd := wotsChainWalk_add (bytesToList sk.p) layer.val pos.val c
            (wotsStartSpec (bytesToList sk.sk_tree) layer.val pos.val c) 0 st.val 1
          rw [Nat.zero_add] at hadd
          rw [← hadd]; exact hstep1
        step as ⟨ds, hds⟩
        -- Inner capture loop for `4 - v[c] == ds`:
        have hinner :
            blincs.one_time.wots_sign_capture_with_loop1_loop0 buf out_off v cur1 ds 0#usize ⦃ buf1 =>
              ∃ (hlenb : buf1.val.length = out.val.length),
              (∀ c (hc : c < 64), 4 - wotsDigitsSpec (bytesToList digest) c ≤ ds.val →
                ((sliceToList buf1).drop (out_off.val + c * 16)).take 16 =
                  wotsSignElemSpec (bytesToList sk.sk_tree) (bytesToList sk.p) layer.val pos.val (bytesToList digest) c) ∧
              (∀ idx (hidx : idx < out.val.length),
                (idx < out_off.val ∨ out_off.val + 1024 ≤ idx) →
                buf1.val[idx]'(by omega) = out.val[idx]'hidx) ⦄ := by
          unfold blincs.one_time.wots_sign_capture_with_loop1_loop0
          apply loop.spec_decr_nat
            (inv := fun r => ∃ (hc : r.2.val ≤ 64) (hlenr : r.1.val.length = out.val.length),
              (∀ c (hcv : c < 64),
                (4 - wotsDigitsSpec (bytesToList digest) c ≤ st.val ∨
                 (c < r.2.val ∧ 4 - wotsDigitsSpec (bytesToList digest) c = ds.val)) →
                ((sliceToList r.1).drop (out_off.val + c * 16)).take 16 =
                  wotsSignElemSpec (bytesToList sk.sk_tree) (bytesToList sk.p) layer.val pos.val (bytesToList digest) c) ∧
              (∀ idx (hidx : idx < out.val.length),
                (idx < out_off.val ∨ out_off.val + 1024 ≤ idx) →
                r.1.val[idx]'(by omega) = out.val[idx]'hidx))
            (measure := fun r => 64 - r.2.val)
          · intro ⟨b, c⟩ ⟨hc, hlenb, hcapb, hfrb⟩
            dsimp only at hc hlenb hcapb hfrb
            unfold blincs.one_time.wots_sign_capture_with_loop1_loop0.body
            rw [hW]
            by_cases hltc : c < 64#usize
            · simp only [hltc, ↓reduceIte]; have hcv : c.val < 64 := hltc
              step as ⟨vc, hvc⟩
              have hvc_eq : vc.val = wotsDigitsSpec (bytesToList digest) c.val := by rw [hvc]; exact hv c.val hcv
              have hvc_le : vc.val ≤ 4 := by rw [hvc_eq]; exact wotsDigitsSpec_le_four _ _
              step as ⟨diff, hdiff⟩
              by_cases hmatch : diff = ds
              · simp only [hmatch, ↓reduceIte, hN]
                step as ⟨off1, hoff1⟩
                step as ⟨off2, hoff2⟩
                step as ⟨node, hnode⟩
                step with rust_write_node16_spec b off2 node (by omega) as ⟨b1, hlenb1, hwr1, hfr1⟩
                step as ⟨c1, hc1⟩
                refine ⟨⟨by omega, by omega, ?_, ?_⟩, by omega⟩
                · intro k hk hcond
                  by_cases hkc : k = c.val
                  · subst hkc
                    have htake := slice_take16_eq_bytesToList (s := b1) (off := off2.val) (node := node) (by omega) hwr1
                    rw [show off2.val = out_off.val + c.val * 16 by omega] at htake
                    rw [htake, hnode, hcur1_walk c.val hcv]
                    unfold wotsSignElemSpec
                    have heqd : 4 - wotsDigitsSpec (bytesToList digest) c.val = st.val + 1 := by
                      have : diff.val = ds.val := congrArg UScalar.val hmatch
                      omega
                    rw [heqd]
                  · have hsame : ((sliceToList b1).drop (out_off.val + k * 16)).take 16 =
                        ((sliceToList b).drop (out_off.val + k * 16)).take 16 := by
                      apply List.ext_getElem
                      · simp [sliceToList, hlenb1, hlenb]
                      · intro j hj1 hj2
                        have hj : j < 16 := by simp [sliceToList, hlenb1] at hj1; omega
                        simp only [sliceToList, List.getElem_take, List.getElem_drop, List.getElem_map]
                        rw [hfr1 (out_off.val + k * 16 + j) (by omega) (by by_cases hlt' : k < c.val <;> omega)]
                    rw [hsame]; apply hcapb k hk
                    rcases hcond with h1 | ⟨h2, h3⟩
                    · exact Or.inl h1
                    · exact Or.inr ⟨by omega, h3⟩
                · intro idx hidx hout; rw [hfr1 idx (by omega) (by omega)]; exact hfrb idx hidx hout
              · simp only [hmatch, ↓reduceIte]
                step as ⟨c1, hc1⟩
                refine ⟨⟨by omega, hlenb, ?_, hfrb⟩, by omega⟩
                intro k hk hcond
                apply hcapb k hk
                rcases hcond with h1 | ⟨h2, h3⟩
                · exact Or.inl h1
                · have hne : k ≠ c.val := by
                    intro heq; subst heq; apply hmatch; apply UScalar.eq_of_val_eq; omega
                  exact Or.inr ⟨by omega, h3⟩
            · simp only [hltc, ↓reduceIte]; apply wp_ok
              have heqc : c.val = 64 := by scalar_tac
              refine ⟨hlenb, ?_, hfrb⟩
              intro k hk hle
              apply hcapb k hk
              by_cases hst : 4 - wotsDigitsSpec (bytesToList digest) k ≤ st.val
              · exact Or.inl hst
              · exact Or.inr ⟨by omega, by omega⟩
          · exact ⟨by scalar_tac, hlen, fun c hc h => by
              rcases h with h1 | ⟨h2, _⟩
              · exact hcap c hc h1
              · scalar_tac, hfr⟩
        step with hinner as ⟨buf1, hlenb1, hcapb1, hfrb1⟩
        step as ⟨st1, hst1⟩
        refine ⟨⟨by omega, hlenb1, ?_, ?_, hfrb1⟩, by omega⟩
        · intro c hc; rw [hst1]; exact hcur1_walk c hc
        · intro c hc hle; exact hcapb1 c hc (by omega)
      · simp only [hlt, ↓reduceIte]; apply wp_ok
        have heq : st.val = 4 := by scalar_tac
        refine ⟨hlen, fun c hc => by rw [← heq]; exact hcur c hc, ?_, hfr⟩
        intro c hc
        have := wotsDigitsSpec_le_four (bytesToList digest) c
        exact hcap c hc (by omega)
    · refine ⟨by scalar_tac, hlen1, fun c hc => by simp [wotsChainWalk, hcur0 c hc], ?_, hfr0⟩
      intro c hc h0
      dsimp only at h0
      have hvle := wotsDigitsSpec_le_four (bytesToList digest) c
      have h0z : (0#u8).val = 0 := rfl
      exact hcap0 c hc (by omega)
  step with hloop1 as ⟨out2, cur1, hlen2, hcur1, hcap2, hfr2⟩
  rw [quadfold64_with_bridge]
  step with BlincsEndToEndProof.rust_quadfold64_with_spec (toFlagBackend S.blincs_verifybackendVerifyBackendInst) hS.verify_sound
    sk.p layer pos hl hpos cur1 as ⟨pk, hpk⟩
  refine ⟨hlen2, ?_, hcap2, hfr2⟩
  rw [hpk]; unfold wotsPkSpec
  apply quadFold64Spec_congr
  intro c hc; simp only [hc, ↓reduceDIte]; exact hcur1 c hc

/-! ### 5. FORS `F2(11 x 2^12)` Streaming Merkle Push & Compact Signer -/

theorem rust_merkle_push_fors_spec {T : Type _}
    (S : blincs.backend.SignBackend T) (hS : SignBackendSound S)
    (skTree : List UInt8) (p : Array Std.U8 32#usize) (j : Std.U64)
    (tree_idx target leaf : Std.Usize) (node_in : Array Std.U8 16#usize)
    (slots : Array (Array Std.U8 16#usize) 12#usize) (root : Array Std.U8 16#usize)
    (out : Slice Std.U8) (out_off : Std.Usize)
    (hj : j.val < 2 ^ 46) (htree : tree_idx.val < 11) (_htgt : target.val < 4096)
    (hleaf : leaf.val < 4096) (hbound : out_off.val + 2288 ≤ out.val.length)
    (hnode : bytesToList node_in = forsLeafSpec skTree (bytesToList p) j.val tree_idx.val leaf.val)
    (hslots : MerkleStackInv (forsLeafSpec skTree (bytesToList p) j.val tree_idx.val)
      (forsNodeHash (bytesToList p) j.val tree_idx.val) 12#usize leaf.val slots)
    (hauth_pre : ∀ h (hh : h < 12),
      (((target.val / 2 ^ h) ^^^ 1) + 1) * 2 ^ h ≤ leaf.val →
      ((sliceToList out).drop (out_off.val + ((h + 1) * 11 + tree_idx.val) * 16)).take 16 =
        forsTreeNodeSpec skTree (bytesToList p) j.val tree_idx.val h ((target.val / 2 ^ h) ^^^ 1)) :
    blincs.few_time.merkle_push_fors S p j tree_idx target leaf node_in slots root out out_off ⦃ res =>
      ∃ (hlen : res.2.2.val.length = out.val.length),
      MerkleStackInv (forsLeafSpec skTree (bytesToList p) j.val tree_idx.val)
        (forsNodeHash (bytesToList p) j.val tree_idx.val) 12#usize (leaf.val + 1) res.1 ∧
      (leaf.val = 4095 → bytesToList res.2.1 = forsTreeNodeSpec skTree (bytesToList p) j.val tree_idx.val 12 0) ∧
      (∀ h (hh : h < 12),
        (((target.val / 2 ^ h) ^^^ 1) + 1) * 2 ^ h ≤ leaf.val + 1 →
        ((sliceToList res.2.2).drop (out_off.val + ((h + 1) * 11 + tree_idx.val) * 16)).take 16 =
          forsTreeNodeSpec skTree (bytesToList p) j.val tree_idx.val h ((target.val / 2 ^ h) ^^^ 1)) ∧
      (∀ idx (hidx : idx < out.val.length),
        (∀ h, h < 12 → idx < out_off.val + ((h + 1) * 11 + tree_idx.val) * 16 ∨
                       out_off.val + ((h + 1) * 11 + tree_idx.val) * 16 + 16 ≤ idx) →
        res.2.2.val[idx]'(by omega) = out.val[idx]'hidx) ⦄ := by
  unfold blincs.few_time.merkle_push_fors blincs.few_time.merkle_push_fors_loop
  have hA : blincs.blincs_verify.shape.FORS_A = 12#usize := by unfold blincs.blincs_verify.shape.FORS_A; rfl
  have hK : blincs.blincs_verify.shape.FORS_K = 11#usize := by unfold blincs.blincs_verify.shape.FORS_K; rfl
  have hN : blincs.blincs_verify.shape.N = 16#usize := by unfold blincs.blincs_verify.shape.N; rfl
  have hmax := usize_max_ge
  have hlen_max : out.val.length ≤ Usize.max := out.property
  let lf := forsLeafSpec skTree (bytesToList p) j.val tree_idx.val
  let nh := forsNodeHash (bytesToList p) j.val tree_idx.val
  apply loop.spec_decr_nat
    (inv := fun q =>
      let sl := q.1; let rt := q.2.1; let buf := q.2.2.1
      let nd := q.2.2.2.1; let u := q.2.2.2.2.1; let h := q.2.2.2.2.2.1; let dn := q.2.2.2.2.2.2
      ∃ (hh : h.val ≤ 12) (hlen : buf.val.length = out.val.length),
        (∀ idx (hidx : idx < out.val.length),
          (∀ k, k < 12 → idx < out_off.val + ((k + 1) * 11 + tree_idx.val) * 16 ∨
                         out_off.val + ((k + 1) * 11 + tree_idx.val) * 16 + 16 ≤ idx) →
          buf.val[idx]'(by omega) = out.val[idx]'hidx) ∧
        (if dn then
          MerkleStackInv lf nh 12#usize (leaf.val + 1) sl ∧
          leaf.val < 4095 ∧
          (∀ k (hk : k < 12),
            (((target.val / 2 ^ k) ^^^ 1) + 1) * 2 ^ k ≤ leaf.val + 1 →
            ((sliceToList buf).drop (out_off.val + ((k + 1) * 11 + tree_idx.val) * 16)).take 16 =
              merkleNode lf nh k ((target.val / 2 ^ k) ^^^ 1))
        else
          u.val = leaf.val / 2 ^ h.val ∧
          leaf.val % 2 ^ h.val = 2 ^ h.val - 1 ∧
          bytesToList nd = merkleNode lf nh h.val u.val ∧
          (h.val = 12 → bytesToList rt = merkleNode lf nh 12 0) ∧
          (∀ k (hk : h.val ≤ k) (hk12 : k < 12), (leaf.val / 2 ^ k) % 2 = 1 →
            bytesToList (sl.val[k]'(by have := sl.property; scalar_tac)) = merkleNode lf nh k (leaf.val / 2 ^ k - 1)) ∧
          (∀ k (hk : k < 12),
            (if k < h.val then (((target.val / 2 ^ k) ^^^ 1) + 1) * 2 ^ k ≤ leaf.val + 1
             else (((target.val / 2 ^ k) ^^^ 1) + 1) * 2 ^ k ≤ leaf.val) →
            ((sliceToList buf).drop (out_off.val + ((k + 1) * 11 + tree_idx.val) * 16)).take 16 =
              merkleNode lf nh k ((target.val / 2 ^ k) ^^^ 1))))
    (measure := fun q => if q.2.2.2.2.2.2 then 0 else 13 - q.2.2.2.2.2.1.val)
  · intro ⟨sl, rt, buf, nd, u, h, dn⟩ ⟨hh, hlen, hfr, hstate⟩
    dsimp only at hh hlen hfr hstate
    unfold blincs.few_time.merkle_push_fors_loop.body
    rw [hA]
    by_cases hlt : h < 12#usize
    · simp only [hlt, ↓reduceIte]; have hhv : h.val < 12 := hlt
      cases dn with
      | true =>
        simp only [↓reduceIte] at hstate ⊢
        rcases hstate with ⟨hsl, hlt4095, hauth⟩
        apply wp_ok
        exact ⟨hlen, hsl, fun heq => by omega, hauth, hfr⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hstate ⊢
        rcases hstate with ⟨hu, hlow, hnd, _, hsl_hi, hauth⟩
        have hu_lt : u.val < 2 ^ (12 - h.val) := by
          have hpow : 2 ^ h.val * 2 ^ (12 - h.val) = 4096 := by
            rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
          rw [hu]; exact Nat.div_lt_of_lt_mul (by omega)
        -- Compute sibling index `(target >>> h) ^^^ 1`
        have hh_lt_bits : h.val < System.Platform.numBits := by
          have : 32 ≤ System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
          omega
        step as ⟨sh, hsh⟩
        have hsh_val : sh.val = target.val / 2 ^ h.val := by
          have : sh.val = target.val >>> h.val := hsh
          rw [Nat.shiftRight_eq_div_pow] at this; exact this
        step as ⟨sib_u, hsib_u, hsib_bv⟩
        have hsib_val : sib_u.val = (target.val / 2 ^ h.val) ^^^ 1 := by
          have h1 := congrArg BitVec.toNat hsib_bv
          rw [BitVec.toNat_xor] at h1
          change sib_u.val = sh.val ^^^ 1 at h1
          rw [h1, hsh_val]
        -- Optionally write auth sibling at height `h`
        have hout1_spec :
            (if u = sib_u then do
              let i2 ← blincs.blincs_verify.shape.FORS_K * blincs.blincs_verify.shape.N
              let i3 ← out_off + i2
              let i4 ← h * blincs.blincs_verify.shape.FORS_K
              let i5 ← i4 + tree_idx
              let i6 ← i5 * blincs.blincs_verify.shape.N
              let auth_off ← i3 + i6
              blincs.params.write_node16 buf auth_off nd
             else ok buf) ⦃ buf1 =>
              ∃ (hlen1 : buf1.val.length = out.val.length),
              (∀ idx (hidx : idx < out.val.length),
                (∀ k, k < 12 → idx < out_off.val + ((k + 1) * 11 + tree_idx.val) * 16 ∨
                               out_off.val + ((k + 1) * 11 + tree_idx.val) * 16 + 16 ≤ idx) →
                buf1.val[idx]'(by omega) = out.val[idx]'hidx) ∧
              (∀ k (hk : k < 12),
                (if k ≤ h.val then (((target.val / 2 ^ k) ^^^ 1) + 1) * 2 ^ k ≤ leaf.val + 1
                 else (((target.val / 2 ^ k) ^^^ 1) + 1) * 2 ^ k ≤ leaf.val) →
                ((sliceToList buf1).drop (out_off.val + ((k + 1) * 11 + tree_idx.val) * 16)).take 16 =
                  merkleNode lf nh k ((target.val / 2 ^ k) ^^^ 1)) ⦄ := by
          by_cases hmatch : u = sib_u
          · simp only [hmatch, ↓reduceIte, hK, hN]
            step as ⟨i2, hi2⟩; step as ⟨i3, hi3⟩; step as ⟨i4, hi4⟩
            step as ⟨i5, hi5⟩; step as ⟨i6, hi6⟩; step as ⟨aoff, haoff⟩
            have haoff_eq : aoff.val = out_off.val + ((h.val + 1) * 11 + tree_idx.val) * 16 := by
              have hi2v : i2.val = 176 := by omega
              have hi3v : i3.val = out_off.val + 176 := by omega
              have hi4v : i4.val = h.val * 11 := by omega
              have hi5v : i5.val = h.val * 11 + tree_idx.val := by omega
              have hi6v : i6.val = (h.val * 11 + tree_idx.val) * 16 := by omega
              omega
            step with rust_write_node16_spec buf aoff nd (by omega) as ⟨buf1, hlen1, hwr1, hfr1⟩
            refine ⟨by omega, ?_, ?_⟩
            · intro idx hidx hall
              have hne := hall h.val hhv
              rw [hfr1 idx (by omega) (by omega)]; exact hfr idx hidx hall
            · intro k hk hcond
              by_cases hkh : k = h.val
              · subst hkh
                have htake := slice_take16_eq_bytesToList (s := buf1) (off := aoff.val) (node := nd) (by omega) hwr1
                rw [haoff_eq] at htake
                rw [htake, hnd]
                have hueq : u.val = (target.val / 2 ^ h.val) ^^^ 1 := by
                  rw [congrArg UScalar.val hmatch, hsib_val]
                rw [hueq]
              · have hdisj : out_off.val + ((k + 1) * 11 + tree_idx.val) * 16 + 16 ≤ aoff.val ∨
                    aoff.val + 16 ≤ out_off.val + ((k + 1) * 11 + tree_idx.val) * 16 := by
                  rw [haoff_eq]
                  by_cases hlt' : k < h.val
                  · left; omega
                  · right; omega
                have hsame : ((sliceToList buf1).drop (out_off.val + ((k + 1) * 11 + tree_idx.val) * 16)).take 16 =
                    ((sliceToList buf).drop (out_off.val + ((k + 1) * 11 + tree_idx.val) * 16)).take 16 := by
                  apply List.ext_getElem
                  · simp [sliceToList, hlen1, hlen]
                  · intro j hj1 hj2
                    have hj : j < 16 := by simp [sliceToList, hlen1] at hj1; omega
                    simp only [sliceToList, List.getElem_take, List.getElem_drop, List.getElem_map]
                    rw [hfr1 (out_off.val + ((k + 1) * 11 + tree_idx.val) * 16 + j) (by omega) (by omega)]
                rw [hsame]; apply hauth k hk
                by_cases hlt' : k < h.val
                · simp only [hlt', ↓reduceIte]
                  simp only [show k ≤ h.val by omega, ↓reduceIte] at hcond; exact hcond
                · simp only [hlt', ↓reduceIte]
                  simp only [show ¬ (k ≤ h.val) by omega, ↓reduceIte] at hcond; exact hcond
          · simp only [hmatch, ↓reduceIte]; apply wp_ok
            refine ⟨hlen, hfr, ?_⟩
            intro k hk hcond
            apply hauth k hk
            by_cases hkh : k = h.val
            · subst hkh
              simp only [show ¬ (h.val < h.val) by omega, ↓reduceIte]
              simp only [le_refl, ↓reduceIte] at hcond
              have hne : (target.val / 2 ^ h.val) ^^^ 1 ≠ leaf.val / 2 ^ h.val := by
                intro heq; apply hmatch; apply UScalar.eq_of_val_eq; omega
              exact ((merkle_visited_step leaf.val h.val ((target.val / 2 ^ h.val) ^^^ 1) hlow).mp hcond).resolve_right hne
            · by_cases hlt' : k < h.val
              · simp only [hlt', ↓reduceIte]
                simp only [show k ≤ h.val by omega, ↓reduceIte] at hcond; exact hcond
              · simp only [hlt', ↓reduceIte]
                simp only [show ¬ (k ≤ h.val) by omega, ↓reduceIte] at hcond; exact hcond
        step with hout1_spec as ⟨buf1, hlen1, hfr1, hauth1⟩
        -- Branch on parity `u &&& 1`
        step as ⟨par, hpar, hpar_bv⟩
        have hpar_val : par.val = u.val % 2 := by
          have h1 := congrArg BitVec.toNat hpar_bv
          rw [BitVec.toNat_and] at h1
          change par.val = u.val &&& 1 at h1
          rw [h1, Nat.and_one_is_mod]
        by_cases heven : par = 0#usize
        · simp only [heven, ↓reduceIte]
          have hu_even : (leaf.val / 2 ^ h.val) % 2 = 0 := by
            have : par.val = 0 := congrArg UScalar.val heven; omega
          step as ⟨sl1, hsl1⟩
          refine ⟨⟨by omega, hlen1, hfr1, ?_⟩, by simp; omega⟩
          simp only [↓reduceIte]
          refine ⟨?_, ?_, ?_⟩
          · intro k hk hodd
            by_cases hkh : k = h.val
            · subst hkh
              rw [hsl1]; simp only [Array.set_val_eq, List.getElem_set_self, hnd]
              have hsucc := (merkle_carry_succ_div leaf.val h.val hlow).1
              rw [hsucc, show leaf.val / 2 ^ h.val + 1 - 1 = u.val by omega]
            · rw [hsl1]; simp only [Array.set_val_eq, List.getElem_set_ne (by omega : h.val ≠ k)]
              by_cases hlt' : k < h.val
              · exfalso
                have hmod0 := (merkle_carry_succ_div leaf.val h.val hlow).2
                have hpow : 2 ^ h.val = 2 ^ k * 2 ^ (h.val - k) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
                have h2 : 2 ^ (h.val - k) = 2 * 2 ^ (h.val - k - 1) := by
                  rw [← Nat.pow_succ', show (h.val - k - 1).succ = h.val - k by omega]
                have hdvd : (2 ^ k * 2) ∣ (leaf.val + 1) := by
                  have hdv : 2 ^ h.val ∣ (leaf.val + 1) := Nat.dvd_of_mod_eq_zero hmod0
                  rw [hpow, h2, ← Nat.mul_assoc] at hdv
                  exact Nat.dvd_trans (Nat.dvd_mul_right _ _) hdv
                rcases hdvd with ⟨q, hq⟩
                have hposk : 0 < 2 ^ k := Nat.pow_pos (by decide)
                have hdiv2 : (leaf.val + 1) / 2 ^ k = 2 * q := by
                  rw [hq, Nat.mul_assoc, Nat.mul_div_cancel_left _ hposk]
                omega
              · have hsame := merkle_no_carry_hi leaf.val h.val k hlow hu_even (by omega)
                rw [hsame] at hodd ⊢
                exact hsl_hi k (by omega) hk hodd
          · by_contra hge
            have heq4095 : leaf.val = 4095 := by omega
            have h4095_odd : (4095 / 2 ^ h.val) % 2 = 1 := by
              have hcases : h.val = 0 ∨ h.val = 1 ∨ h.val = 2 ∨ h.val = 3 ∨ h.val = 4 ∨ h.val = 5 ∨
                h.val = 6 ∨ h.val = 7 ∨ h.val = 8 ∨ h.val = 9 ∨ h.val = 10 ∨ h.val = 11 := by omega
              rcases hcases with h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> decide
            rw [heq4095] at hu_even; omega
          · intro k hk hle
            apply hauth1 k hk
            by_cases hlek : k ≤ h.val
            · simp only [hlek, ↓reduceIte]; exact hle
            · simp only [hlek, ↓reduceIte]
              exact merkle_not_visited_gt leaf.val h.val k ((target.val / 2 ^ k) ^^^ 1) hlow hu_even (by omega) hle
        · simp only [heven, ↓reduceIte]
          have hu_odd : (leaf.val / 2 ^ h.val) % 2 = 1 := by
            have : par.val ≠ 0 := fun h0 => heven (UScalar.eq_of_val_eq h0); omega
          step as ⟨left_nd, hleft_nd⟩
          have hleft_spec : bytesToList left_nd = merkleNode lf nh h.val (u.val - 1) := by
            rw [hleft_nd, hu]; exact hsl_hi h.val (le_refl _) hhv hu_odd
          step with rust_pack_pair16_spec left_nd nd as ⟨pair, hpair⟩
          step as ⟨pu, hpu⟩
          have hpu_val : pu.val = u.val / 2 := by
            have : pu.val = u.val >>> 1 := hpu
            rw [Nat.shiftRight_eq_div_pow] at this; simpa using this
          step as ⟨ph, hph⟩
          step as ⟨tr8, htr8⟩
          step as ⟨ph8, hph8⟩
          step as ⟨pu16, hpu16⟩
          have htr8_v : tr8.val = tree_idx.val := by scalar_tac
          have hph8_v : ph8.val = h.val + 1 := by scalar_tac
          have hpu16_v : pu16.val = pu.val := by
            have : pu.val < 2 ^ 16 := by
              have : 2 ^ (12 - h.val) ≤ 4096 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 12 - h.val ≤ 12)
              omega
            scalar_tac
          have hpu_bound : pu16.val < 2 ^ (12 - ph8.val) := by
            rw [hpu16_v, hpu_val, hph8_v]
            have : 2 ^ (12 - h.val) = 2 * 2 ^ (12 - (h.val + 1)) := by
              rw [← Nat.pow_succ', show (12 - (h.val + 1)).succ = 12 - h.val by omega]
            omega
          step with rust_t_fors_node_spec j tr8 ph8 pu16 hj (by omega) (by omega) (by omega) hpu_bound as ⟨ctr, _, hctr⟩
          have hth32 : S.blincs_verifybackendVerifyBackendInst.thash16_in32 p pair ctr ⦃ nd1 =>
              bytesToList nd1 = thash16 (bytesToList p) (bytesToList pair) 32 (u64ToUInt64 ctr) ⦄ :=
            hS.verify_sound.thash16_in32_spec p pair ctr
          step with hth32 as ⟨nd1, hnd1⟩
          have hnd1_spec : bytesToList nd1 = merkleNode lf nh (h.val + 1) pu.val := by
            have hctr_u : u64ToUInt64 ctr = UInt64.ofNat (tForsNode j.val tree_idx.val (h.val + 1) pu.val) := by
              rw [u64ToUInt64_eq_ofNat, hctr, htr8_v, hph8_v, hpu16_v]
            rw [hnd1, hpair, hleft_spec, hnd, hctr_u]
            change thash16 (bytesToList p) (merkleNode lf nh h.val (u.val - 1) ++ merkleNode lf nh h.val u.val) 32
              (UInt64.ofNat (tForsNode j.val tree_idx.val (h.val + 1) pu.val)) =
              merkleNode lf nh (h.val + 1) pu.val
            rw [show u.val - 1 = 2 * pu.val by omega, show u.val = 2 * pu.val + 1 by omega]
            rfl
          have hlow1 : leaf.val % 2 ^ (h.val + 1) = 2 ^ (h.val + 1) - 1 :=
            merkle_carry_step_mod leaf.val h.val hlow hu_odd
          have hpu_div : pu.val = leaf.val / 2 ^ (h.val + 1) := by
            rw [hpu_val, hu, Nat.div_div_eq_div_mul, ← Nat.pow_succ]
          by_cases htop : ph = 12#usize
          · simp only [htop, ↓reduceIte]; apply wp_ok; dsimp only
            have hh11 : h.val = 11 := by have : ph.val = 12 := congrArg UScalar.val htop; omega
            have h12 : (12#usize).val = 12 := rfl
            have hpu0 : pu.val = 0 := by rw [hpu_div, hh11]; exact Nat.div_eq_of_lt hleaf
            refine ⟨⟨by omega, hlen1, hfr1, ?_⟩, by simp; omega⟩
            simp only [Bool.false_eq_true, ↓reduceIte]
            refine ⟨by rw [h12, show 12 = h.val + 1 by omega]; exact hpu_div,
              by rw [h12, show 12 = h.val + 1 by omega]; exact hlow1,
              by rw [h12, show 12 = h.val + 1 by omega]; exact hnd1_spec,
              fun _ => by rw [hnd1_spec, hh11, hpu0], fun k hk1 hk2 => by omega, ?_⟩
            intro k hk hcond
            apply hauth1 k hk
            simp only [show k ≤ h.val by omega, ↓reduceIte]
            simp only [show k < (12#usize).val by omega, ↓reduceIte] at hcond; exact hcond
          · simp only [htop, ↓reduceIte]; apply wp_ok; dsimp only
            have hh_lt11 : ph.val < 12 := by
              have : ph.val ≠ 12 := fun hc => htop (UScalar.eq_of_val_eq hc); omega
            refine ⟨⟨by omega, hlen1, hfr1, ?_⟩, by simp; omega⟩
            simp only [Bool.false_eq_true, ↓reduceIte]
            refine ⟨by rw [hph]; exact hpu_div, by rw [hph]; exact hlow1, by rw [hph]; exact hnd1_spec,
              fun hc => by omega, fun k hk1 hk2 => hsl_hi k (by omega) hk2, ?_⟩
            intro k hk hcond
            apply hauth1 k hk
            by_cases hlek : k ≤ h.val
            · simp only [hlek, ↓reduceIte]; simp only [show k < ph.val by omega, ↓reduceIte] at hcond; exact hcond
            · simp only [hlek, ↓reduceIte]; simp only [show ¬ (k < ph.val) by omega, ↓reduceIte] at hcond; exact hcond
    · simp only [hlt, ↓reduceIte]; apply wp_ok
      have hh12 : h.val = 12 := by scalar_tac
      cases dn with
      | true =>
        simp only [↓reduceIte] at hstate
        rcases hstate with ⟨hsl, hlt4095, hauth⟩
        exact ⟨hlen, hsl, fun heq => by omega, hauth, hfr⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hstate
        rcases hstate with ⟨hu, hlow, hnd, hrt, _, hauth⟩
        have h4095 : leaf.val = 4095 := by rw [hh12] at hlow; omega
        refine ⟨hlen, ?_, fun _ => hrt hh12, ?_, hfr⟩
        · intro k hk hodd
          exfalso
          rw [h4095] at hodd
          have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨
            k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 := by scalar_tac
          rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp at hodd
        · intro k hk hle
          apply hauth k hk
          simp only [show k < h.val by omega, ↓reduceIte]; exact hle
  · refine ⟨by scalar_tac, rfl, fun _ _ _ => rfl, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨by simp, by simp [Nat.mod_one], hnode, fun hc => by scalar_tac,
      fun k _ hk => hslots k hk, fun k hk hle => by
        simp only [show ¬ (k < (0#usize).val) by scalar_tac, ↓reduceIte] at hle
        exact hauth_pre k hk hle⟩

private theorem t_fors_prf_add (j tree p k : Nat) :
    tForsPrf j tree p + k = tForsPrf j tree (p + k) := by
  unfold tForsPrf tFors; omega

private theorem t_fors_leaf_add (j tree l k : Nat) :
    tForsLeaf j tree l + k = tForsLeaf j tree (l + k) := by
  unfold tForsLeaf tFors; omega

private theorem nat_xor_one_lt_pow {a m : Nat} (hm : 1 ≤ m) (ha : a < 2 ^ m) : (a ^^^ 1) < 2 ^ m := by
  by_cases he : a % 2 = 0
  · rw [nat_xor_one_even a he]
    have h2 : 2 ∣ 2 ^ m := by
      have : 2 ^ m = 2 * 2 ^ (m - 1) := by rw [← Nat.pow_succ', show (m - 1).succ = m by omega]
      omega
    omega
  · rw [nat_xor_one_odd a (by omega)]; omega

theorem rust_fors_sign_compact_with_spec {T : Type _}
    (S : blincs.backend.SignBackend T) (hS : SignBackendSound S)
    (sk : blincs.params.SecretKey) (j : Std.U64) (fors_idx : Array Std.U16 11#usize)
    (out : Slice Std.U8) (out_off : Std.Usize)
    (hj : j.val < 2 ^ 46)
    (hidx_lt : ∀ i (hi : i < 11), (fors_idx.val[i]'(by rw [fors_idx.property]; exact hi)).val < 4096)
    (hbound : out_off.val + 2288 ≤ out.val.length) :
    blincs.few_time.fors_sign_compact_with S sk j fors_idx out out_off ⦃ res =>
      ∃ (hlen : res.2.val.length = out.val.length),
      bytesToList res.1 = forsRootSpec (bytesToList sk.sk_tree) (bytesToList sk.p) j.val ∧
      (∀ i (hi : i < 11),
        ((sliceToList res.2).drop (out_off.val + i * 16)).take 16 =
          forsSecretSpec (bytesToList sk.sk_tree) j.val i (fors_idx.val[i]'(by rw [fors_idx.property]; exact hi)).val) ∧
      (∀ i h (hi : i < 11) (_hh : h < 12),
        ((sliceToList res.2).drop (out_off.val + ((h + 1) * 11 + i) * 16)).take 16 =
          forsTreeNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) j.val i h
            (((fors_idx.val[i]'(by rw [fors_idx.property]; exact hi)).val / 2 ^ h) ^^^ 1)) ∧
      (∀ idx (hidx : idx < out.val.length),
        (idx < out_off.val ∨ out_off.val + 2288 ≤ idx) →
        res.2.val[idx]'(by omega) = out.val[idx]'hidx) ⦄ := by
  unfold blincs.few_time.fors_sign_compact_with blincs.params.SecretKey.public_seed
  have hK : blincs.blincs_verify.shape.FORS_K = 11#usize := by unfold blincs.blincs_verify.shape.FORS_K; rfl
  have hN : blincs.blincs_verify.shape.N = 16#usize := by unfold blincs.blincs_verify.shape.N; rfl
  have hFT : blincs.blincs_verify.shape.FORS_T ⦃ v => v.val = 4096 ⦄ := by
    unfold blincs.blincs_verify.shape.FORS_T blincs.blincs_verify.shape.FORS_A
    have hmax := usize_max_ge
    have h12 : 12 < System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
    step as ⟨v, hv, _⟩
    have hsh : v.val = (1 <<< 12) % Usize.size := hv
    rw [Nat.shiftLeft_eq] at hsh
    have : 1 * 2 ^ 12 < Usize.size := by scalar_tac
    rw [hsh, Nat.mod_eq_of_lt this]; decide
  have hmax := usize_max_ge
  have hlen_max : out.val.length ≤ Usize.max := out.property
  -- Outer loop over trees `i = 0..10`:
  have hloop0 :
      blincs.few_time.fors_sign_compact_with_loop0 S sk j fors_idx out out_off
        (Array.repeat 11#usize (Array.repeat 16#usize 0#u8)) sk.p 0#usize ⦃ res =>
          ∃ (hlen : res.1.val.length = out.val.length),
          (∀ i (hi : i < 11),
            bytesToList (res.2.val[i]'(by rw [res.2.property]; exact hi)) =
              forsTreeNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) j.val i 12 0) ∧
          (∀ i (hi : i < 11),
            ((sliceToList res.1).drop (out_off.val + i * 16)).take 16 =
              forsSecretSpec (bytesToList sk.sk_tree) j.val i (fors_idx.val[i]'(by rw [fors_idx.property]; exact hi)).val) ∧
          (∀ i h (hi : i < 11) (hh : h < 12),
            ((sliceToList res.1).drop (out_off.val + ((h + 1) * 11 + i) * 16)).take 16 =
              forsTreeNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) j.val i h
                (((fors_idx.val[i]'(by rw [fors_idx.property]; exact hi)).val / 2 ^ h) ^^^ 1)) ∧
          (∀ idx (hidx : idx < out.val.length),
            (idx < out_off.val ∨ out_off.val + 2288 ≤ idx) →
            res.1.val[idx]'(by omega) = out.val[idx]'hidx) ⦄ := by
    unfold blincs.few_time.fors_sign_compact_with_loop0
    apply loop.spec_decr_nat
      (inv := fun s => ∃ (hi : s.2.2.val ≤ 11) (hlen : s.1.val.length = out.val.length),
        (∀ t (ht : t < s.2.2.val),
          bytesToList (s.2.1.val[t]'(by have := s.2.1.property; scalar_tac)) =
            forsTreeNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) j.val t 12 0) ∧
        (∀ t (ht : t < s.2.2.val),
          ((sliceToList s.1).drop (out_off.val + t * 16)).take 16 =
            forsSecretSpec (bytesToList sk.sk_tree) j.val t (fors_idx.val[t]'(by have := fors_idx.property; scalar_tac)).val) ∧
        (∀ t h (ht : t < s.2.2.val) (hh : h < 12),
          ((sliceToList s.1).drop (out_off.val + ((h + 1) * 11 + t) * 16)).take 16 =
            forsTreeNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) j.val t h
              (((fors_idx.val[t]'(by have := fors_idx.property; scalar_tac)).val / 2 ^ h) ^^^ 1)) ∧
        (∀ idx (hidx : idx < out.val.length),
          (idx < out_off.val ∨ out_off.val + 2288 ≤ idx) →
          s.1.val[idx]'(by omega) = out.val[idx]'hidx))
      (measure := fun s => 11 - s.2.2.val)
    · intro ⟨buf, roots, i⟩ ⟨hi, hlen, hroots, hsec, hauth, hfr⟩
      dsimp only at hi hlen hroots hsec hauth hfr
      unfold blincs.few_time.fors_sign_compact_with_loop0.body
      rw [hK]
      by_cases hlt : i < 11#usize
      · simp only [hlt, ↓reduceIte]; have hiv : i.val < 11 := hlt
        step as ⟨i_u8, hi_u8⟩
        step as ⟨tgt16, htgt16⟩
        step as ⟨target, htarget⟩
        have hiu8_v : i_u8.val = i.val := by scalar_tac
        have htgt_v : target.val = (fors_idx.val[i.val]'(by rw [fors_idx.property]; exact hiv)).val := by
          have : target.val = tgt16.val := by scalar_tac
          rw [this, htgt16]
        have htgt_lt : target.val < 4096 := by rw [htgt_v]; exact hidx_lt i.val hiv
        -- Middle loop over quads `q = 0..1023` (4096 leaves):
        have hloop1 :
            blincs.few_time.fors_sign_compact_with_loop0_loop0 S sk j buf out_off sk.p i i_u8 target
              (Array.repeat 12#usize (Array.repeat 16#usize 0#u8)) (Array.repeat 16#usize 0#u8) 0#usize ⦃ r1 =>
                ∃ (hlen1 : r1.1.val.length = out.val.length),
                bytesToList r1.2 = forsTreeNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) j.val i.val 12 0 ∧
                ((sliceToList r1.1).drop (out_off.val + i.val * 16)).take 16 =
                  forsSecretSpec (bytesToList sk.sk_tree) j.val i.val target.val ∧
                (∀ h (hh : h < 12),
                  ((sliceToList r1.1).drop (out_off.val + ((h + 1) * 11 + i.val) * 16)).take 16 =
                    forsTreeNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) j.val i.val h ((target.val / 2 ^ h) ^^^ 1)) ∧
                (∀ idx (hidx : idx < out.val.length),
                  (idx < out_off.val + i.val * 16 ∨ out_off.val + i.val * 16 + 16 ≤ idx) →
                  (∀ h, h < 12 → idx < out_off.val + ((h + 1) * 11 + i.val) * 16 ∨
                                 out_off.val + ((h + 1) * 11 + i.val) * 16 + 16 ≤ idx) →
                  r1.1.val[idx]'(by omega) = buf.val[idx]'(by omega)) ⦄ := by
          unfold blincs.few_time.fors_sign_compact_with_loop0_loop0
          apply loop.spec_decr_nat
            (inv := fun s1 => ∃ (hq : s1.2.2.2.val ≤ 4096 ∧ s1.2.2.2.val % 4 = 0) (hlen1 : s1.1.val.length = out.val.length),
              MerkleStackInv (forsLeafSpec (bytesToList sk.sk_tree) (bytesToList sk.p) j.val i.val)
                (forsNodeHash (bytesToList sk.p) j.val i.val) 12#usize s1.2.2.2.val s1.2.1 ∧
              (s1.2.2.2.val = 4096 → bytesToList s1.2.2.1 = forsTreeNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) j.val i.val 12 0) ∧
              (target.val < s1.2.2.2.val →
                ((sliceToList s1.1).drop (out_off.val + i.val * 16)).take 16 =
                  forsSecretSpec (bytesToList sk.sk_tree) j.val i.val target.val) ∧
              (∀ h (hh : h < 12),
                (((target.val / 2 ^ h) ^^^ 1) + 1) * 2 ^ h ≤ s1.2.2.2.val →
                ((sliceToList s1.1).drop (out_off.val + ((h + 1) * 11 + i.val) * 16)).take 16 =
                  forsTreeNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) j.val i.val h ((target.val / 2 ^ h) ^^^ 1)) ∧
              (∀ idx (hidx : idx < out.val.length),
                (idx < out_off.val + i.val * 16 ∨ out_off.val + i.val * 16 + 16 ≤ idx) →
                (∀ h, h < 12 → idx < out_off.val + ((h + 1) * 11 + i.val) * 16 ∨
                               out_off.val + ((h + 1) * 11 + i.val) * 16 + 16 ≤ idx) →
                s1.1.val[idx]'(by omega) = buf.val[idx]'(by omega)))
            (measure := fun s1 => 4096 - s1.2.2.2.val)
          · intro ⟨b1, sl, tr, base_leaf⟩ ⟨⟨hq_le, hq_mod⟩, hlen1, hsl, htr, hsec1, hauth1, hfr1⟩
            dsimp only at hq_le hq_mod hlen1 hsl htr hsec1 hauth1 hfr1
            unfold blincs.few_time.fors_sign_compact_with_loop0_loop0.body
            step with hFT as ⟨ftv, hftv⟩
            by_cases hltq : base_leaf < ftv
            · simp only [hltq, Std.lift, bind_ok, ↓reduceIte]
              have hbl_lt : base_leaf.val < 4096 := by have : base_leaf.val < ftv.val := hltq; omega
              have h1_bits : 1 < System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
              step as ⟨pair_idx, hpair_idx, _⟩
              let pair16 : Std.U16 := UScalar.cast .U16 pair_idx
              have hpidx_v : pair_idx.val = base_leaf.val / 2 := by
                have hsh : pair_idx.val = base_leaf.val >>> 1 := hpair_idx
                rw [Nat.shiftRight_eq_div_pow] at hsh; simpa using hsh
              have hp16_v : pair16.val = base_leaf.val / 2 := by
                have : pair16.val = pair_idx.val := by simp [pair16]; scalar_tac
                omega
              -- `fors_prf_4_with`:
              have hprf4 : blincs.params.SecretKey.fors_prf_4_with S sk j i_u8 pair16 ⦃ raw41 =>
                  ∀ lane (hl : lane < 4),
                    bytesToList (raw41.val[lane]'(by rw [raw41.property]; exact hl)) =
                      forsSecretSpec (bytesToList sk.sk_tree) j.val i.val (base_leaf.val + lane) ⦄ := by
                unfold blincs.params.SecretKey.fors_prf_4_with
                step with rust_t_fors_prf_spec j i_u8 pair16 hj (by omega) (by omega) as ⟨pctr, _, hpctr⟩
                have hplt : pctr.val + 1 < 2 ^ 64 := by
                  have h1 := (tForsPrf_tag j.val i.val (pair16.val + 1) hj hiv (by omega)).1
                  have h2 := t_fors_prf_add j.val i.val pair16.val 1
                  have hp_eq : (UScalar.cast .U16 pair_idx).val = pair16.val := rfl
                  rw [hpctr, hiu8_v, hp_eq]; omega
                exact WP.spec_mono (hS.fors_prf_4_spec sk.sk_tree pctr hplt) (fun raw41 hraw41 lane hl => by
                  have hp_eq : (UScalar.cast .U16 pair_idx).val = pair16.val := rfl
                  rw [hraw41 lane hl, hpctr, hiu8_v, hp_eq, t_fors_prf_add]
                  unfold forsSecretSpec
                  have hm : (base_leaf.val + lane) % 2 = lane % 2 := by omega
                  have hd : (base_leaf.val + lane) / 2 = pair16.val + lane / 2 := by omega
                  rw [hm, hd])
              step with hprf4 as ⟨raw41, hraw41⟩
              let bl16 : Std.U16 := UScalar.cast .U16 base_leaf
              have hbl16_v : bl16.val = base_leaf.val := by simp [bl16]; scalar_tac
              rw [t_fors_leaf_bridge]
              step with BlincsShapeProof.rust_shape_t_fors_leaf_spec j i_u8 bl16 hj (by omega) (by omega) as ⟨lctr, _, hlctr⟩
              have hllt : lctr.val + 3 < 2 ^ 64 := by
                have h1 := (tForsLeaf_tag j.val i.val (base_leaf.val + 3) hj hiv (by omega)).1
                have h2 := t_fors_leaf_add j.val i.val base_leaf.val 3
                have hbl_eq : (UScalar.cast .U16 base_leaf).val = bl16.val := rfl
                rw [hlctr, hiu8_v, hbl_eq, hbl16_v]; omega
              step with hS.fors_leaves_4_spec sk.p raw41 lctr hllt as ⟨leaf4, hleaf4⟩
              have hleaf4_spec : ∀ lane (hl : lane < 4),
                  bytesToList (leaf4.val[lane]'(by rw [leaf4.property]; exact hl)) =
                    forsLeafSpec (bytesToList sk.sk_tree) (bytesToList sk.p) j.val i.val (base_leaf.val + lane) := by
                intro lane hl
                have hbl_eq : (UScalar.cast .U16 base_leaf).val = bl16.val := rfl
                rw [hleaf4 lane hl, hraw41 lane hl, hlctr, hiu8_v, hbl_eq, hbl16_v, t_fors_leaf_add]; rfl
              -- Inner lane loop `lane = 0..3`:
              have hloop2 :
                  blincs.few_time.fors_sign_compact_with_loop0_loop0_loop0 S j b1 out_off sk.p i target
                    sl tr base_leaf raw41 leaf4 0#usize ⦃ r2 =>
                      ∃ (hlen2 : r2.1.val.length = out.val.length),
                      MerkleStackInv (forsLeafSpec (bytesToList sk.sk_tree) (bytesToList sk.p) j.val i.val)
                        (forsNodeHash (bytesToList sk.p) j.val i.val) 12#usize (base_leaf.val + 4) r2.2.1 ∧
                      (base_leaf.val + 4 = 4096 → bytesToList r2.2.2 = forsTreeNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) j.val i.val 12 0) ∧
                      (target.val < base_leaf.val + 4 →
                        ((sliceToList r2.1).drop (out_off.val + i.val * 16)).take 16 =
                          forsSecretSpec (bytesToList sk.sk_tree) j.val i.val target.val) ∧
                      (∀ h (hh : h < 12),
                        (((target.val / 2 ^ h) ^^^ 1) + 1) * 2 ^ h ≤ base_leaf.val + 4 →
                        ((sliceToList r2.1).drop (out_off.val + ((h + 1) * 11 + i.val) * 16)).take 16 =
                          forsTreeNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) j.val i.val h ((target.val / 2 ^ h) ^^^ 1)) ∧
                      (∀ idx (hidx : idx < out.val.length),
                        (idx < out_off.val + i.val * 16 ∨ out_off.val + i.val * 16 + 16 ≤ idx) →
                        (∀ h, h < 12 → idx < out_off.val + ((h + 1) * 11 + i.val) * 16 ∨
                                       out_off.val + ((h + 1) * 11 + i.val) * 16 + 16 ≤ idx) →
                        r2.1.val[idx]'(by omega) = buf.val[idx]'(by omega)) ⦄ := by
                unfold blincs.few_time.fors_sign_compact_with_loop0_loop0_loop0
                apply loop.spec_decr_nat
                  (inv := fun s2 => ∃ (hl : s2.2.2.2.val ≤ 4) (hlen2 : s2.1.val.length = out.val.length),
                    MerkleStackInv (forsLeafSpec (bytesToList sk.sk_tree) (bytesToList sk.p) j.val i.val)
                      (forsNodeHash (bytesToList sk.p) j.val i.val) 12#usize (base_leaf.val + s2.2.2.2.val) s2.2.1 ∧
                    (base_leaf.val + s2.2.2.2.val = 4096 → bytesToList s2.2.2.1 = forsTreeNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) j.val i.val 12 0) ∧
                    (target.val < base_leaf.val + s2.2.2.2.val →
                      ((sliceToList s2.1).drop (out_off.val + i.val * 16)).take 16 =
                        forsSecretSpec (bytesToList sk.sk_tree) j.val i.val target.val) ∧
                    (∀ h (hh : h < 12),
                      (((target.val / 2 ^ h) ^^^ 1) + 1) * 2 ^ h ≤ base_leaf.val + s2.2.2.2.val →
                      ((sliceToList s2.1).drop (out_off.val + ((h + 1) * 11 + i.val) * 16)).take 16 =
                        forsTreeNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) j.val i.val h ((target.val / 2 ^ h) ^^^ 1)) ∧
                    (∀ idx (hidx : idx < out.val.length),
                      (idx < out_off.val + i.val * 16 ∨ out_off.val + i.val * 16 + 16 ≤ idx) →
                      (∀ h, h < 12 → idx < out_off.val + ((h + 1) * 11 + i.val) * 16 ∨
                                     out_off.val + ((h + 1) * 11 + i.val) * 16 + 16 ≤ idx) →
                      s2.1.val[idx]'(by omega) = buf.val[idx]'(by omega)))
                  (measure := fun s2 => 4 - s2.2.2.2.val)
                · intro ⟨b2, sl2, tr2, lane⟩ ⟨hl, hlen2, hsl2, htr2, hsec2, hauth2, hfr2⟩
                  dsimp only at hl hlen2 hsl2 htr2 hsec2 hauth2 hfr2
                  unfold blincs.few_time.fors_sign_compact_with_loop0_loop0_loop0.body
                  by_cases hltl : lane < 4#usize
                  · simp only [hltl, ↓reduceIte]; have hlv : lane.val < 4 := hltl
                    step as ⟨lf_idx, hlf_idx⟩
                    have hlf_v : lf_idx.val = base_leaf.val + lane.val := by omega
                    -- Optional secret write if `leaf == target`:
                    have hb2'_spec :
                        (if lf_idx = target then do
                          let i1 ← i * blincs.blincs_verify.shape.N
                          let i2 ← out_off + i1
                          let a ← Array.index_usize raw41 lane
                          blincs.params.write_node16 b2 i2 a
                         else ok b2) ⦃ b2' =>
                          ∃ (hlen' : b2'.val.length = out.val.length),
                          (target.val < lf_idx.val + 1 →
                            ((sliceToList b2').drop (out_off.val + i.val * 16)).take 16 =
                              forsSecretSpec (bytesToList sk.sk_tree) j.val i.val target.val) ∧
                          (∀ h (hh : h < 12),
                            (((target.val / 2 ^ h) ^^^ 1) + 1) * 2 ^ h ≤ lf_idx.val →
                            ((sliceToList b2').drop (out_off.val + ((h + 1) * 11 + i.val) * 16)).take 16 =
                              forsTreeNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) j.val i.val h ((target.val / 2 ^ h) ^^^ 1)) ∧
                          (∀ idx (hidx : idx < out.val.length),
                            (idx < out_off.val + i.val * 16 ∨ out_off.val + i.val * 16 + 16 ≤ idx) →
                            (∀ h, h < 12 → idx < out_off.val + ((h + 1) * 11 + i.val) * 16 ∨
                                           out_off.val + ((h + 1) * 11 + i.val) * 16 + 16 ≤ idx) →
                            b2'.val[idx]'(by omega) = buf.val[idx]'(by omega)) ⦄ := by
                      by_cases hmt : lf_idx = target
                      · simp only [hmt, ↓reduceIte, hN]
                        step as ⟨o1, ho1⟩; step as ⟨o2, ho2⟩; step as ⟨secnd, hsecnd⟩
                        have ho2_v : o2.val = out_off.val + i.val * 16 := by scalar_tac
                        step with rust_write_node16_spec b2 o2 secnd (by omega) as ⟨b2', hlen', hwr', hfr'⟩
                        refine ⟨by omega, ?_, ?_, ?_⟩
                        · intro _
                          have ht := slice_take16_eq_bytesToList (s := b2') (off := o2.val) (node := secnd) (by omega) hwr'
                          rw [ho2_v] at ht; rw [ht, hsecnd, hraw41 lane.val hlv]
                          have : target.val = base_leaf.val + lane.val := by rw [← congrArg UScalar.val hmt, hlf_v]
                          rw [this]
                        · intro h hh hle
                          have hsame : ((sliceToList b2').drop (out_off.val + ((h + 1) * 11 + i.val) * 16)).take 16 =
                              ((sliceToList b2).drop (out_off.val + ((h + 1) * 11 + i.val) * 16)).take 16 := by
                            apply List.ext_getElem
                            · simp [sliceToList, hlen', hlen2]
                            · intro k hk1 hk2
                              have hk : k < 16 := by simp [sliceToList, hlen'] at hk1; omega
                              simp only [sliceToList, List.getElem_take, List.getElem_drop, List.getElem_map]
                              rw [hfr' (out_off.val + ((h + 1) * 11 + i.val) * 16 + k) (by omega) (Or.inr (by omega))]
                          rw [hsame]; exact hauth2 h hh (by rw [← hlf_v, congrArg UScalar.val hmt]; exact hle)
                        · intro idx hidx hcond1 hcond2
                          rw [hfr' idx (by omega) (by omega)]; exact hfr2 idx hidx hcond1 hcond2
                      · simp only [hmt, ↓reduceIte]; apply wp_ok
                        refine ⟨hlen2, ?_, fun h hh hle => hauth2 h hh (by omega), hfr2⟩
                        intro hlt'
                        have hne : target.val ≠ lf_idx.val := fun heq => hmt (UScalar.eq_of_val_eq heq.symm)
                        exact hsec2 (by omega)
                    step with hb2'_spec as ⟨b2', hlen', hsec', hauth', hfr'⟩
                    step as ⟨lnd, hlnd⟩
                    have hlnd_s : bytesToList lnd = forsLeafSpec (bytesToList sk.sk_tree) (bytesToList sk.p) j.val i.val lf_idx.val := by
                      rw [hlnd, hleaf4_spec lane.val hlv, hlf_v]
                    step with rust_merkle_push_fors_spec S hS (bytesToList sk.sk_tree) sk.p j i target lf_idx lnd sl2 tr2 b2' out_off
                      hj hiv htgt_lt (by omega) (by omega) hlnd_s (by rw [hlf_v]; exact hsl2) hauth' as ⟨sl3, tr3, b3, hlen3, hsl3, htr3, hauth3, hfr3⟩
                    step as ⟨lane1, hlane1⟩
                    refine ⟨⟨by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩, by omega⟩
                    · rw [show base_leaf.val + lane1.val = lf_idx.val + 1 by omega]; exact hsl3
                    · intro h4096; exact htr3 (by omega)
                    · intro htlt
                      have hsame : ((sliceToList b3).drop (out_off.val + i.val * 16)).take 16 =
                          ((sliceToList b2').drop (out_off.val + i.val * 16)).take 16 := by
                        apply List.ext_getElem
                        · simp [sliceToList, hlen3, hlen']
                        · intro k hk1 hk2
                          have hk : k < 16 := by simp [sliceToList, hlen3] at hk1; omega
                          simp only [sliceToList, List.getElem_take, List.getElem_drop, List.getElem_map]
                          rw [hfr3 (out_off.val + i.val * 16 + k) (by omega) (fun h hh => Or.inl (by omega))]
                      rw [hsame]; exact hsec' (by omega)
                    · intro h hh hle; exact hauth3 h hh (by omega)
                    · intro idx hidx hcond1 hcond2
                      rw [hfr3 idx (by omega) hcond2]; exact hfr' idx hidx hcond1 hcond2
                  · simp only [hltl, ↓reduceIte]; apply wp_ok
                    have hl4 : lane.val = 4 := by scalar_tac
                    rw [hl4] at hsl2 htr2 hsec2 hauth2
                    exact ⟨hlen2, hsl2, htr2, hsec2, hauth2, hfr2⟩
                · refine ⟨by scalar_tac, hlen1, ?_, ?_, ?_, ?_, hfr1⟩
                  · simpa using hsl
                  · intro hc; dsimp only at hc; have h0z : (0#usize).val = 0 := rfl; omega
                  · intro hc; dsimp only at hc; have h0z : (0#usize).val = 0 := rfl; exact hsec1 (by omega)
                  · intro h hh hle; dsimp only at hle; have h0z : (0#usize).val = 0 := rfl; exact hauth1 h hh (by omega)
              step with hloop2 as ⟨b3, sl3, tr3, hlen3, hsl3, htr3, hsec3, hauth3, hfr3⟩
              step as ⟨start1, hstart1⟩
              have h4u : (4#usize).val = 4 := rfl
              refine ⟨⟨⟨by omega, by omega⟩, hlen3, ?_, ?_, ?_, ?_, hfr3⟩, by omega⟩
              · rw [show start1.val = base_leaf.val + 4 by omega]; exact hsl3
              · intro h4096; exact htr3 (by omega)
              · intro htlt; exact hsec3 (by omega)
              · intro h hh hle; exact hauth3 h hh (by omega)
            · simp only [hltq, ↓reduceIte]; apply wp_ok
              have hq4096 : base_leaf.val = 4096 := by have : ¬ (base_leaf.val < ftv.val) := hltq; omega
              refine ⟨hlen1, htr hq4096, hsec1 (by omega), ?_, hfr1⟩
              intro h hh
              apply hauth1 h hh
              have hpow : 2 ^ h * 2 ^ (12 - h) = 4096 := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
              have hdiv : target.val / 2 ^ h < 2 ^ (12 - h) := Nat.div_lt_of_lt_mul (by omega)
              have hxor := nat_xor_one_lt_pow (by omega : 1 ≤ 12 - h) hdiv
              have hmul : (((target.val / 2 ^ h) ^^^ 1) + 1) * 2 ^ h ≤ 2 ^ (12 - h) * 2 ^ h :=
                Nat.mul_le_mul_right _ (by omega)
              rw [Nat.mul_comm (2 ^ (12 - h))] at hmul; omega
          · refine ⟨⟨by scalar_tac, by dsimp only; have : (0#usize).val = 0 := rfl; omega⟩, hlen, fun _ _ hodd => by simp at hodd, fun hc => by scalar_tac,
              fun hc => by scalar_tac, fun h _ hle => by
                have hpos : 0 < 2 ^ h := Nat.pow_pos (by decide)
                have : 1 * 2 ^ h ≤ (((target.val / 2 ^ h) ^^^ 1) + 1) * 2 ^ h := Nat.mul_le_mul_right _ (by omega)
                scalar_tac, fun _ _ _ _ => rfl⟩
        step with hloop1 as ⟨buf1, tree_root1, hlen1, htr1, hsec_i, hauth_i, hfr_i⟩
        step as ⟨roots1, hroots1⟩
        step as ⟨i1, hi1⟩
        refine ⟨⟨by omega, hlen1, ?_, ?_, ?_, ?_⟩, by omega⟩
        · intro t ht
          by_cases hti : t = i.val
          · subst hti; rw [hroots1]; simp [Array.set_val_eq, htr1]
          · rw [hroots1]; simp only [Array.set_val_eq, List.getElem_set_ne (Ne.symm hti)]; exact hroots t (by omega)
        · intro t ht
          by_cases hti : t = i.val
          · subst hti; rw [← htgt_v]; exact hsec_i
          · have hsame : ((sliceToList buf1).drop (out_off.val + t * 16)).take 16 =
                ((sliceToList buf).drop (out_off.val + t * 16)).take 16 := by
              apply List.ext_getElem
              · simp [sliceToList, hlen1, hlen]
              · intro k hk1 hk2
                have hk : k < 16 := by simp [sliceToList, hlen1] at hk1; omega
                simp only [sliceToList, List.getElem_take, List.getElem_drop, List.getElem_map]
                rw [hfr_i (out_off.val + t * 16 + k) (by omega) (by by_cases hlt' : t < i.val <;> omega) (fun h hh => Or.inl (by omega))]
            rw [hsame]; exact hsec t (by omega)
        · intro t h ht hh
          by_cases hti : t = i.val
          · subst hti; rw [← htgt_v]; exact hauth_i h hh
          · have hsame : ((sliceToList buf1).drop (out_off.val + ((h + 1) * 11 + t) * 16)).take 16 =
                ((sliceToList buf).drop (out_off.val + ((h + 1) * 11 + t) * 16)).take 16 := by
              apply List.ext_getElem
              · simp [sliceToList, hlen1, hlen]
              · intro k hk1 hk2
                have hk : k < 16 := by simp [sliceToList, hlen1] at hk1; omega
                simp only [sliceToList, List.getElem_take, List.getElem_drop, List.getElem_map]
                rw [hfr_i (out_off.val + ((h + 1) * 11 + t) * 16 + k) (by omega) (Or.inr (by omega)) (fun h' hh' => by
                  by_cases hhe : h' = h
                  · subst hhe; by_cases hlt' : t < i.val <;> omega
                  · by_cases hlt' : h < h'
                    · left; have : (h + 1) * 11 + t + 1 ≤ (h' + 1) * 11 + i.val := by omega
                      omega
                    · right; have : (h' + 1) * 11 + i.val + 1 ≤ (h + 1) * 11 + t := by omega
                      omega)]
            rw [hsame]; exact hauth t h (by omega) hh
        · intro idx hidx hout
          rw [hfr_i idx hidx (by omega) (fun h hh => by omega)]; exact hfr idx hidx hout
      · simp only [hlt, ↓reduceIte]; apply wp_ok
        have heq : i.val = 11 := by scalar_tac
        exact ⟨hlen, fun t ht => hroots t (by omega), fun t ht => hsec t (by omega),
          fun t h ht hh => hauth t h (by omega) hh, hfr⟩
    · exact ⟨by scalar_tac, rfl, fun _ ht => by scalar_tac, fun _ ht => by scalar_tac,
        fun _ _ ht _ => by scalar_tac, fun _ _ _ => rfl⟩
  step with hloop0 as ⟨out1, roots1, hlen1, hroots1, hsec1, hauth1, hfr1⟩
  rw [fold11_with_bridge]
  step with BlincsEndToEndProof.rust_fold11_with_spec (toFlagBackend S.blincs_verifybackendVerifyBackendInst) hS.verify_sound
    sk.p j hj roots1 as ⟨froot, hfroot⟩
  refine ⟨hlen1, ?_, hsec1, hauth1, hfr1⟩
  rw [hfroot]; unfold forsRootSpec fold11Spec
  dsimp only
  simp only [show (0 : Nat) < 11 by decide, show (1 : Nat) < 11 by decide, show (2 : Nat) < 11 by decide,
    show (3 : Nat) < 11 by decide, show (4 : Nat) < 11 by decide, show (5 : Nat) < 11 by decide,
    show (6 : Nat) < 11 by decide, show (7 : Nat) < 11 by decide, show (8 : Nat) < 11 by decide,
    show (9 : Nat) < 11 by decide, show (10 : Nat) < 11 by decide, ↓reduceDIte]
  rw [hroots1 0 (by decide), hroots1 1 (by decide), hroots1 2 (by decide), hroots1 3 (by decide),
      hroots1 4 (by decide), hroots1 5 (by decide), hroots1 6 (by decide), hroots1 7 (by decide),
      hroots1 8 (by decide), hroots1 9 (by decide), hroots1 10 (by decide)]

end BlincsSignerProof
