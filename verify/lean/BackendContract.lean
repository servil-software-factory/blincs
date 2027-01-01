/-
  BackendContract.lean — Parametric Cryptographic Backend Contract (`VerifyBackendSound`)
  + Constructive Non-Vacuity Witness (`verify_backend_sound_inhabited`)
  + Framed Message Hash Wrapper (`rust_hash_d_msg_framed_with_spec`).
-/
import Aeneas
import BlincsFlagshipVerify
import BlincsSpec

open Aeneas Aeneas.Std Result
open blincs_verify

namespace BlincsFlagshipProof

/-! ### 0. Scalar, Array & Slice Bridge Helpers -/

def u8ToUInt8 (b : Std.U8) : UInt8 := ⟨b.bv⟩
def u32ToUInt32 (w : Std.U32) : UInt32 := ⟨w.bv⟩
def u64ToUInt64 (w : Std.U64) : UInt64 := ⟨w.bv⟩

def bytesToList {n : Std.Usize} (a : Array Std.U8 n) : List UInt8 :=
  a.val.map u8ToUInt8

def sliceToList (s : Slice Std.U8) : List UInt8 :=
  s.val.map u8ToUInt8

def wordsToList {n : Std.Usize} (a : Array Std.U32 n) : List UInt32 :=
  a.val.map u32ToUInt32

theorem usize_ge_32 : 32 ≤ System.Platform.numBits := by
  rcases System.Platform.numBits_eq with h | h <;> simp [h]

theorem usize_max_ge : 2 ^ 32 - 1 ≤ Usize.max := by
  have h := Usize.cMax_bound.2
  rcases System.Platform.numBits_eq with hbits | hbits <;> rw [hbits] at h <;> omega

theorem u64_max_eq : U64.max = 2 ^ 64 - 1 := by
  simp [U64.max, U64.numBits]

theorem wp_ok {α : Type} (x : α) (P : α → Prop) (h : P x) : ok x ⦃ P ⦄ := by
  simp only [Std.WP.spec_ok]; exact h

theorem bytesToList_length {n : Std.Usize} (a : Array Std.U8 n) :
    (bytesToList a).length = n.val := by
  unfold bytesToList; rw [List.length_map, a.property]

theorem bytesToList_len {n : Std.Usize} (m : Nat) (a : Array Std.U8 n) (hm : n.val = m := by rfl) :
    (bytesToList a).length = m :=
  (bytesToList_length a).trans hm

@[simp] theorem bytesToList_len4  (a : Array Std.U8 4#usize)  : (bytesToList a).length = 4  := bytesToList_length a
@[simp] theorem bytesToList_len12 (a : Array Std.U8 12#usize) : (bytesToList a).length = 12 := bytesToList_length a
@[simp] theorem bytesToList_len16 (a : Array Std.U8 16#usize) : (bytesToList a).length = 16 := bytesToList_length a
@[simp] theorem bytesToList_len24 (a : Array Std.U8 24#usize) : (bytesToList a).length = 24 := bytesToList_length a
@[simp] theorem bytesToList_len32 (a : Array Std.U8 32#usize) : (bytesToList a).length = 32 := bytesToList_length a
@[simp] theorem bytesToList_len48 (a : Array Std.U8 48#usize) : (bytesToList a).length = 48 := bytesToList_length a
@[simp] theorem bytesToList_len60 (a : Array Std.U8 60#usize) : (bytesToList a).length = 60 := bytesToList_length a
@[simp] theorem bytesToList_len64 (a : Array Std.U8 64#usize) : (bytesToList a).length = 64 := bytesToList_length a

theorem mul_pow2_lt (a k m n : Nat) (h1 : a < 2 ^ m) (h2 : m + k ≤ n) : a * 2 ^ k < 2 ^ n :=
  Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos k))
    (by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) h2)

theorem cast_u64_val {t : UScalarTy} (x : UScalar t) (h : x.val < 2 ^ 64) :
    (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  change x.val % 2 ^ 64 = x.val
  exact Nat.mod_eq_of_lt h

theorem cast_usize_val {t : UScalarTy} (x : UScalar t) (h : x.val < 2 ^ 32) :
    (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]
  have hge : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits :=
    Nat.pow_le_pow_right (by decide) usize_ge_32
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h hge)

theorem sliceToList_length (s : Slice Std.U8) :
    (sliceToList s).length = s.val.length := by
  unfold sliceToList; exact List.length_map _

theorem wordsToList_length {n : Std.Usize} (a : Array Std.U32 n) :
    (wordsToList a).length = n.val := by
  unfold wordsToList; rw [List.length_map, a.property]

theorem bytesToList_ext {n : Std.Usize} (m : Nat) {a : Array Std.U8 n} {l : List UInt8}
    (hm : n.val = m := by rfl)
    (hlen : l.length = m)
    (helem : ∀ i (hi : i < m), u8ToUInt8 (a.val[i]'(by have hp : a.val.length = n.val := a.property; omega)) = l[i]'(by omega)) :
    bytesToList a = l := by
  apply List.ext_getElem
  · rw [bytesToList_length, hm, hlen]
  · intro i h1 h2
    have hi : i < m := by rw [bytesToList_length, hm] at h1; exact h1
    have hmap : (bytesToList a)[i]'h1 = u8ToUInt8 (a.val[i]'(by have hp : a.val.length = n.val := a.property; omega)) := by
      unfold bytesToList; exact List.getElem_map _
    rw [hmap]; exact helem i hi

theorem wordsToList_ext {n : Std.Usize} (m : Nat) {a : Array Std.U32 n} {l : List UInt32}
    (hm : n.val = m := by rfl)
    (hlen : l.length = m)
    (helem : ∀ i (hi : i < m), u32ToUInt32 (a.val[i]'(by have hp : a.val.length = n.val := a.property; omega)) = l[i]'(by omega)) :
    wordsToList a = l := by
  apply List.ext_getElem
  · rw [wordsToList_length, hm, hlen]
  · intro i h1 h2
    have hi : i < m := by rw [wordsToList_length, hm] at h1; exact h1
    have hmap : (wordsToList a)[i]'h1 = u32ToUInt32 (a.val[i]'(by have hp : a.val.length = n.val := a.property; omega)) := by
      unfold wordsToList; exact List.getElem_map _
    rw [hmap]; exact helem i hi

theorem array_set_get_self {α : Type} {n : Std.Usize} (a : Array α n) (i : Std.Usize) (v : α)
    (hi : i.val < (a.set i v).val.length) :
    (a.set i v).val[i.val]'hi = v := by
  have hval : (a.set i v).val = a.val.set i.val v := by simp
  simp only [hval, List.getElem_set_self]

theorem array_set_get_ne {α : Type} {n : Std.Usize} (a : Array α n) (i : Std.Usize) (v : α)
    (k : Nat) (hk : k < (a.set i v).val.length) (hne : i.val ≠ k) :
    (a.set i v).val[k]'hk = a.val[k]'(by simpa [Array.property] using hk) := by
  have hval : (a.set i v).val = a.val.set i.val v := by simp
  simp only [hval, List.getElem_set_ne hne]

theorem wordsToList_get {n : Std.Usize} (a : Array Std.U32 n) (i : Nat) (hi : i < a.val.length) :
    u32ToUInt32 a.val[i] = (wordsToList a).getD i 0 := by
  unfold wordsToList
  have hlt : i < (a.val.map u32ToUInt32).length := by rw [List.length_map]; exact hi
  rw [List.getD_eq_getElem _ _ hlt, List.getElem_map]

theorem bytesToList_get {n : Std.Usize} (a : Array Std.U8 n) (i : Nat) (hi : i < a.val.length) :
    u8ToUInt8 a.val[i] = (bytesToList a).getD i 0 := by
  unfold bytesToList
  have hlt : i < (a.val.map u8ToUInt8).length := by rw [List.length_map]; exact hi
  rw [List.getD_eq_getElem _ _ hlt, List.getElem_map]

theorem sliceToList_get (s : Slice Std.U8) (i : Nat) (hi : i < s.val.length) :
    u8ToUInt8 s.val[i] = (sliceToList s).getD i 0 := by
  unfold sliceToList
  have hlt : i < (s.val.map u8ToUInt8).length := by rw [List.length_map]; exact hi
  rw [List.getD_eq_getElem _ _ hlt, List.getElem_map]

theorem u32_of_bv_eq {x : Std.U32} {y : UInt32} (h : x.bv = y.toBitVec) : u32ToUInt32 x = y :=
  UInt32.eq_of_toBitVec_eq h

theorem u32_add_bridge (x y : Std.U32) :
    u32ToUInt32 (core.num.U32.wrapping_add x y) = u32ToUInt32 x + u32ToUInt32 y := by
  cases x; cases y; rfl

theorem u32_from_le_bytes_bridge (b0 b1 b2 b3 : Std.U8) :
    u32ToUInt32 (core.num.U32.from_le_bytes (Array.make 4#usize [b0, b1, b2, b3])) =
      (u8ToUInt8 b0).toUInt32 ||| ((u8ToUInt8 b1).toUInt32 <<< 8) |||
      ((u8ToUInt8 b2).toUInt32 <<< 16) ||| ((u8ToUInt8 b3).toUInt32 <<< 24) := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro idx hidx
  have hlt32 : idx < 32 := hidx
  change ((BitVec.fromLEBytes [b0.bv, b1.bv, b2.bv, b3.bv]).cast (show 8 * [b0.bv, b1.bv, b2.bv, b3.bv].length = 32 by rfl)).getLsbD idx = _
  simp only [BitVec.fromLEBytes, BitVec.getLsbD_cast, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_zero, UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft,
    UInt8.toBitVec_toUInt32, u8ToUInt8, List.length_cons, List.length_nil]
  have h8 : (UInt32.toBitVec 8 % 32).toNat = 8 := by decide
  have h16 : (UInt32.toBitVec 16 % 32).toNat = 16 := by decide
  have h24 : (UInt32.toBitVec 24 % 32).toNat = 24 := by decide
  have hsh : ∀ (x : BitVec 32) (s : BitVec 32), (x <<< s).getLsbD idx = (decide (s.toNat ≤ idx) && x.getLsbD (idx - s.toNat)) := by
    intro x s
    change (x <<< s.toNat).getLsbD idx = _
    rw [BitVec.getLsbD_shiftLeft]
    by_cases hc : idx < s.toNat
    · have hge : ¬ (s.toNat ≤ idx) := by omega
      simp [hlt32, hc, hge]
    · have hge : s.toNat ≤ idx := by omega
      simp [hlt32, hc, hge]
  rw [hsh _ (UInt32.toBitVec 8 % 32), hsh _ (UInt32.toBitVec 16 % 32), hsh _ (UInt32.toBitVec 24 % 32),
      h8, h16, h24]
  simp only [BitVec.getLsbD_setWidth]
  by_cases h0 : idx < 8
  · have h1 : ¬ (8 ≤ idx) := by omega
    have h2 : ¬ (16 ≤ idx) := by omega
    have h3 : ¬ (24 ≤ idx) := by omega
    simp [h0, h1, h2, h3, hlt32]
  · by_cases h1 : idx < 16
    · have hge8 : 8 ≤ idx := by omega
      have hsub8 : idx - 8 < 8 := by omega
      have hsub24 : idx - 8 < 24 := by omega
      have hsub32 : idx - 8 < 32 := by omega
      have h2 : ¬ (16 ≤ idx) := by omega
      have h3 : ¬ (24 ≤ idx) := by omega
      simp [h0, hge8, hsub8, hsub24, hsub32, h2, h3, hlt32]
    · by_cases h2 : idx < 24
      · have hge8 : 8 ≤ idx := by omega
        have hge16 : 16 ≤ idx := by omega
        have hsub8_ge : ¬ (idx - 8 < 8) := by omega
        have hsub8_24 : idx - 8 < 24 := by omega
        have hsub8_32 : idx - 8 < 32 := by omega
        have hsub : idx - 8 - 8 = idx - 16 := by omega
        have hsub16_8 : idx - 16 < 8 := by omega
        have hsub16_16 : idx - 16 < 16 := by omega
        have hsub16_24 : idx - 16 < 24 := by omega
        have hsub16_32 : idx - 16 < 32 := by omega
        have h3 : ¬ (24 ≤ idx) := by omega
        simp [h0, hge8, hge16, hsub8_ge, hsub8_24, hsub8_32, hsub, hsub16_8, hsub16_16, hsub16_24, hsub16_32, h3, hlt32,
          BitVec.getLsbD_of_ge _ _ (by omega : 8 ≤ idx - 8)]
      · have hge8 : 8 ≤ idx := by omega
        have hge16 : 16 ≤ idx := by omega
        have hge24 : 24 ≤ idx := by omega
        have hsub8_ge : ¬ (idx - 8 < 8) := by omega
        have hsub8_24 : idx - 8 < 24 := by omega
        have hsub8_32 : idx - 8 < 32 := by omega
        have hsub16_ge : ¬ (idx - 8 - 8 < 8) := by omega
        have hsub16_16 : idx - 8 - 8 < 16 := by omega
        have hsub16_24 : idx - 8 - 8 < 24 := by omega
        have hsub : idx - 8 - 8 - 8 = idx - 24 := by omega
        have hsub24_8 : idx - 24 < 8 := by omega
        have hsub24_16 : idx - 24 < 16 := by omega
        have hsub24_32 : idx - 24 < 32 := by omega
        simp [h0, hlt32, hge8, hge16, hge24, hsub8_ge, hsub8_24, hsub8_32,
          hsub16_ge, hsub16_16, hsub16_24, hsub, hsub24_8, hsub24_16, hsub24_32,
          BitVec.getLsbD_of_ge _ _ (by omega : 8 ≤ idx - 8),
          BitVec.getLsbD_of_ge _ _ (by omega : 8 ≤ idx - 8 - 8),
          BitVec.getLsbD_of_ge _ _ (by omega : 8 ≤ idx - 16)]

theorem u32_to_le_bytes_bridge (w : Std.U32) :
    bytesToList (core.num.U32.to_le_bytes w) = BlincsSpec.storeLE32 (u32ToUInt32 w) := by
  cases w with | mk bv =>
  unfold bytesToList
  have hval : (core.num.U32.to_le_bytes (UScalar.mk bv)).val =
      List.map (@UScalar.mk UScalarTy.U8) bv.toLEBytes := by
    simp [core.num.U32.to_le_bytes]
  rw [hval, List.map_map]
  have hbytes : bv.toLEBytes =
      [bv.setWidth 8, (bv >>> 8).setWidth 8, (bv >>> 16).setWidth 8, (bv >>> 24).setWidth 8] := by
    apply List.ext_getElem
    · simp [BitVec.toLEBytes_length]
    · intro k hk1 _
      have hk4 : k < 4 := by simpa [BitVec.toLEBytes_length] using hk1
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      have htb := BitVec.toLEBytes_getElem!_testBit bv k j hj
      have hget : bv.toLEBytes[k]! = bv.toLEBytes[k]'hk1 := by
        simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hk1]
      rw [hget] at htb
      have hjl : (bv.toLEBytes[k]'hk1).getLsbD j = (bv.toLEBytes[k]'hk1).testBit j := rfl
      rw [hjl, htb]
      have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hk_cases with rfl | rfl | rfl | rfl
      · simp only [Nat.mul_zero, Nat.zero_add, BitVec.getElem!_eq_testBit_toNat, List.getElem_cons_zero,
          BitVec.getLsbD_eq_getElem, BitVec.getElem_eq_testBit_toNat, BitVec.toNat_setWidth, hj]
        rw [Nat.testBit_mod_two_pow]; simp [hj]
      · simp only [Nat.mul_one, BitVec.getElem!_eq_testBit_toNat, List.getElem_cons_succ, List.getElem_cons_zero,
          BitVec.getLsbD_eq_getElem, BitVec.getElem_eq_testBit_toNat, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, hj]
        rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]; simp [hj]
      · simp only [BitVec.getElem!_eq_testBit_toNat, List.getElem_cons_succ, List.getElem_cons_zero,
          BitVec.getLsbD_eq_getElem, BitVec.getElem_eq_testBit_toNat, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, hj]
        rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]; simp [hj]
      · simp only [BitVec.getElem!_eq_testBit_toNat, List.getElem_cons_succ, List.getElem_cons_zero,
          BitVec.getLsbD_eq_getElem, BitVec.getElem_eq_testBit_toNat, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, hj]
        rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]; simp [hj]
  rw [hbytes]
  simp only [List.map_cons, List.map_nil, Function.comp_apply, u8ToUInt8, u32ToUInt32, BlincsSpec.storeLE32]
  refine List.cons.injEq .. |>.mpr ⟨?_, List.cons.injEq .. |>.mpr ⟨?_, List.cons.injEq .. |>.mpr ⟨?_, List.cons.injEq .. |>.mpr ⟨?_, rfl⟩⟩⟩⟩
  all_goals (apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, UInt32.toUInt8])

theorem u64_ofNat_eq {x : Std.U64} {n : Nat} (h : x.val = n) :
    u64ToUInt64 x = UInt64.ofNat n := by
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change x.val = n % 2 ^ 64
  rw [h, Nat.mod_eq_of_lt (h ▸ x.hBounds)]

theorem u32_ofNat_eq {x : Std.U32} {n : Nat} (h : x.val = n) :
    u32ToUInt32 x = UInt32.ofNat n := by
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change x.val = n % 2 ^ 32
  rw [h, Nat.mod_eq_of_lt (h ▸ x.hBounds)]

/-! ### 1. Parametric Cryptographic Backend Contract (`VerifyBackendSound`) -/

/-- Exact cryptographic soundness contract for ANY implementation `B` of `VerifyBackend`.
    - Proved consistent and inhabited inside Lean (`verify_backend_sound_inhabited`).
    - Discharged directly for the live-extracted `Blake3ServilBackend`
      (`crates/blincs-verify/src/backend.rs`) in `ServilVerifyProof.lean`
      (`rust_servil_verify_backend_sound`) against the 12-hook `blake3-servil-core 0.21.0`
      functional contract `Blake3CoreVerifySound` (see `verify/README.md`). -/
structure VerifyBackendSound {T : Type _} (B : backend.VerifyBackend T) : Prop where
  thash16_in16_spec :
    ∀ (k : Array Std.U8 32#usize) (inp : Array Std.U8 16#usize) (ctr : Std.U64),
      B.thash16_in16 k inp ctr ⦃ out =>
        bytesToList out = BlincsSpec.thash16 (bytesToList k) (bytesToList inp) 16 (u64ToUInt64 ctr) ⦄
  thash16_in32_spec :
    ∀ (k : Array Std.U8 32#usize) (inp : Array Std.U8 32#usize) (ctr : Std.U64),
      B.thash16_in32 k inp ctr ⦃ out =>
        bytesToList out = BlincsSpec.thash16 (bytesToList k) (bytesToList inp) 32 (u64ToUInt64 ctr) ⦄
  thash16_in48_spec :
    ∀ (k : Array Std.U8 32#usize) (inp : Array Std.U8 48#usize) (ctr : Std.U64),
      B.thash16_in48 k inp ctr ⦃ out =>
        bytesToList out = BlincsSpec.thash16 (bytesToList k) (bytesToList inp) 48 (u64ToUInt64 ctr) ⦄
  thash16_in64_spec :
    ∀ (k : Array Std.U8 32#usize) (inp : Array Std.U8 64#usize) (ctr : Std.U64),
      B.thash16_in64 k inp ctr ⦃ out =>
        bytesToList out = BlincsSpec.thash16 (bytesToList k) (bytesToList inp) 64 (u64ToUInt64 ctr) ⦄
  thash32_in60_spec :
    ∀ (k : Array Std.U8 32#usize) (inp : Array Std.U8 60#usize) (ctr : Std.U64),
      B.thash32_in60 k inp ctr ⦃ out =>
        bytesToList out = BlincsSpec.thash32 (bytesToList k) (bytesToList inp) 60 (u64ToUInt64 ctr) ⦄
  thash32_in64_spec :
    ∀ (k : Array Std.U8 32#usize) (inp : Array Std.U8 64#usize) (ctr : Std.U64),
      B.thash32_in64 k inp ctr ⦃ out =>
        bytesToList out = BlincsSpec.thash32 (bytesToList k) (bytesToList inp) 64 (u64ToUInt64 ctr) ⦄
  vk_commit_24_spec :
    ∀ (p : Array Std.U8 32#usize) (root : Array Std.U8 16#usize) (s4 : Array Std.U8 4#usize),
      B.vk_commit_24 p root s4 ⦃ out =>
        bytesToList out = BlincsSpec.vkCommit24 (bytesToList p) (bytesToList root) (bytesToList s4) ⦄
  ct_eq_24_spec :
    ∀ (a b : Array Std.U8 24#usize),
      B.ct_eq_24 a b ⦃ eq => eq = (bytesToList a == bytesToList b) ⦄
  thash16_in16_x11_spec :
    ∀ (k : Array Std.U8 32#usize) (inps : Array (Array Std.U8 16#usize) 11#usize) (ctrs : Array Std.U64 11#usize),
      B.thash16_in16_x11 k inps ctrs ⦃ out =>
        ∀ i (hi : i < 11),
          bytesToList (out.val[i]'(by have h : out.val.length = 11 := out.property; omega)) =
            BlincsSpec.thash16 (bytesToList k)
              (bytesToList (inps.val[i]'(by have h : inps.val.length = 11 := inps.property; omega)))
              16 (u64ToUInt64 (ctrs.val[i]'(by have h : ctrs.val.length = 11 := ctrs.property; omega))) ⦄
  thash16_in32_x11_spec :
    ∀ (k : Array Std.U8 32#usize) (inps : Array (Array Std.U8 32#usize) 11#usize) (ctrs : Array Std.U64 11#usize),
      B.thash16_in32_x11 k inps ctrs ⦃ out =>
        ∀ i (hi : i < 11),
          bytesToList (out.val[i]'(by have h : out.val.length = 11 := out.property; omega)) =
            BlincsSpec.thash16 (bytesToList k)
              (bytesToList (inps.val[i]'(by have h : inps.val.length = 11 := inps.property; omega)))
              32 (u64ToUInt64 (ctrs.val[i]'(by have h : ctrs.val.length = 11 := ctrs.property; omega))) ⦄
  thash16_in16_x22_spec :
    ∀ (k : Array Std.U8 32#usize) (inps : Array (Array Std.U8 16#usize) 22#usize) (ctrs : Array Std.U64 22#usize),
      B.thash16_in16_x22 k inps ctrs ⦃ out =>
        ∀ i (hi : i < 22),
          bytesToList (out.val[i]'(by have h : out.val.length = 22 := out.property; omega)) =
            BlincsSpec.thash16 (bytesToList k)
              (bytesToList (inps.val[i]'(by have h : inps.val.length = 22 := inps.property; omega)))
              16 (u64ToUInt64 (ctrs.val[i]'(by have h : ctrs.val.length = 22 := ctrs.property; omega))) ⦄
  thash16_in16_x23_spec :
    ∀ (k : Array Std.U8 32#usize) (inps : Array (Array Std.U8 16#usize) 23#usize) (ctrs : Array Std.U64 23#usize),
      B.thash16_in16_x23 k inps ctrs ⦃ out =>
        ∀ i (hi : i < 23),
          bytesToList (out.val[i]'(by have h : out.val.length = 23 := out.property; omega)) =
            BlincsSpec.thash16 (bytesToList k)
              (bytesToList (inps.val[i]'(by have h : inps.val.length = 23 := inps.property; omega)))
              16 (u64ToUInt64 (ctrs.val[i]'(by have h : ctrs.val.length = 23 := ctrs.property; omega))) ⦄
  thash16_quad64_x16_spec :
    ∀ (k : Array Std.U8 32#usize) (ends : Array (Array Std.U8 16#usize) 64#usize) (ctrs : Array Std.U64 16#usize),
      B.thash16_quad64_x16 k ends ctrs ⦃ out =>
        ∀ q (hq : q < 16),
          bytesToList (out.val[q]'(by have h : out.val.length = 16 := out.property; omega)) =
            BlincsSpec.thash16 (bytesToList k)
              (bytesToList (ends.val[4 * q]'(by have h : ends.val.length = 64 := ends.property; omega)) ++
               bytesToList (ends.val[4 * q + 1]'(by have h : ends.val.length = 64 := ends.property; omega)) ++
               bytesToList (ends.val[4 * q + 2]'(by have h : ends.val.length = 64 := ends.property; omega)) ++
               bytesToList (ends.val[4 * q + 3]'(by have h : ends.val.length = 64 := ends.property; omega)))
              64 (u64ToUInt64 (ctrs.val[q]'(by have h : ctrs.val.length = 16 := ctrs.property; omega))) ⦄
  thash16_quad16_x4_spec :
    ∀ (k : Array Std.U8 32#usize) (mid : Array (Array Std.U8 16#usize) 16#usize) (ctrs : Array Std.U64 4#usize),
      B.thash16_quad16_x4 k mid ctrs ⦃ out =>
        ∀ r (hr : r < 4),
          bytesToList (out.val[r]'(by have h : out.val.length = 4 := out.property; omega)) =
            BlincsSpec.thash16 (bytesToList k)
              (bytesToList (mid.val[4 * r]'(by have h : mid.val.length = 16 := mid.property; omega)) ++
               bytesToList (mid.val[4 * r + 1]'(by have h : mid.val.length = 16 := mid.property; omega)) ++
               bytesToList (mid.val[4 * r + 2]'(by have h : mid.val.length = 16 := mid.property; omega)) ++
               bytesToList (mid.val[4 * r + 3]'(by have h : mid.val.length = 16 := mid.property; omega)))
              64 (u64ToUInt64 (ctrs.val[r]'(by have h : ctrs.val.length = 4 := ctrs.property; omega))) ⦄
  hash_d_msg_framed_spec :
    ∀ (k_msg : Array Std.U8 32#usize) (ctx msg : Slice Std.U8),
      ctx.val.length ≤ 255 →
      2 + ctx.val.length + msg.val.length ≤ Usize.max →
      B.hash_d_msg_framed k_msg ctx msg ⦃ out =>
        bytesToList out = BlincsSpec.blake3Keyed (bytesToList k_msg)
          (BlincsSpec.ctxFrame (sliceToList ctx) (sliceToList msg)) ⦄

/-- Wrapper lemma for `verified_path.hash_d_msg_framed_with`. -/
theorem rust_hash_d_msg_framed_with_spec {T : Type _}
    (B : backend.VerifyBackend T) (hB : VerifyBackendSound B)
    (k_msg : Array Std.U8 32#usize) (ctx msg : Slice Std.U8)
    (hctx : ctx.val.length ≤ 255)
    (htot : 2 + ctx.val.length + msg.val.length ≤ Usize.max) :
    verified_path.hash_d_msg_framed_with B k_msg ctx msg ⦃ out =>
      bytesToList out = BlincsSpec.blake3Keyed (bytesToList k_msg)
        (BlincsSpec.ctxFrame (sliceToList ctx) (sliceToList msg)) ⦄ := by
  unfold verified_path.hash_d_msg_framed_with
  exact hB.hash_d_msg_framed_spec k_msg ctx msg hctx htot

/-! ### 2. Constructive Non-Vacuity Witness (`VerifyBackendSound` is Satisfiable) -/

def uint8ToU8 (b : UInt8) : Std.U8 := ⟨b.toBitVec⟩

theorem u8ToUInt8_uint8ToU8 (b : UInt8) : u8ToUInt8 (uint8ToU8 b) = b := by
  cases b; rfl

def listToByteArray (n : Std.Usize) (xs : List UInt8) (hlen : xs.length = n.val) :
    Array Std.U8 n :=
  Array.make n (xs.map uint8ToU8) (by rw [List.length_map, hlen])

theorem bytesToList_listToByteArray (n : Std.Usize) (xs : List UInt8) (hlen : xs.length = n.val) :
    bytesToList (listToByteArray n xs hlen) = xs := by
  unfold bytesToList listToByteArray
  have hval : (Array.make n (xs.map uint8ToU8) (by rw [List.length_map, hlen])).val = xs.map uint8ToU8 := by
    simp
  rw [hval, List.map_map]
  have hcomp : (u8ToUInt8 ∘ uint8ToU8) = id := funext u8ToUInt8_uint8ToU8
  rw [hcomp, List.map_id]

theorem blake3CompressCV_length (cv : List UInt32) (blk : List UInt8) (blen : UInt32)
    (ctr : UInt64) (flags : UInt32) :
    (BlincsSpec.blake3CompressCV cv blk blen ctr flags).length = 8 := by
  unfold BlincsSpec.blake3CompressCV; simp

theorem wordsToBytes_length (ws : List UInt32) :
    (BlincsSpec.wordsToBytes ws).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    unfold BlincsSpec.wordsToBytes at ih ⊢
    simp only [BlincsSpec.storeLE32, List.flatMap_cons, List.length_append,
      List.length_cons, List.length_nil]
    omega

theorem thash32_length (k inp : List UInt8) (inLen : UInt32) (ctr : UInt64) :
    (BlincsSpec.thash32 k inp inLen ctr).length = 32 := by
  unfold BlincsSpec.thash32
  rw [wordsToBytes_length, blake3CompressCV_length]

theorem thash16_length (k inp : List UInt8) (inLen : UInt32) (ctr : UInt64) :
    (BlincsSpec.thash16 k inp inLen ctr).length = 16 := by
  unfold BlincsSpec.thash16
  rw [List.length_take, thash32_length]; decide

private theorem vkCommit24_length (p root s4 : List UInt8) :
    (BlincsSpec.vkCommit24 p root s4).length = 24 := by
  unfold BlincsSpec.vkCommit24
  rw [List.length_take, wordsToBytes_length, blake3CompressCV_length]; decide

private theorem blake3ChunkBlocks_length (cv : List UInt32) (chunk : List UInt8) (ctr : UInt64)
    (baseFlags endExtra : UInt32) (isFirst : Bool) :
    (BlincsSpec.blake3ChunkBlocks cv chunk ctr baseFlags endExtra isFirst).length = 8 := by
  unfold BlincsSpec.blake3ChunkBlocks
  split
  · exact blake3CompressCV_length _ _ _ _ _
  · exact blake3ChunkBlocks_length _ _ _ _ _ _
termination_by chunk.length
decreasing_by simp only [List.length_drop]; omega

private theorem blake3TreeCV_length (kw : List UInt32) (chunks : List (List UInt8))
    (startCtr : Nat) (baseFlags : UInt32) (isRoot : Bool) :
    (BlincsSpec.blake3TreeCV kw chunks startCtr baseFlags isRoot).length = 32 := by
  unfold BlincsSpec.blake3TreeCV
  split
  · unfold BlincsSpec.blake3ChunkCV
    rw [wordsToBytes_length, blake3ChunkBlocks_length]
  · unfold BlincsSpec.blake3ParentCV
    rw [wordsToBytes_length, blake3CompressCV_length]

theorem blake3Keyed_length (key msg : List UInt8) :
    (BlincsSpec.blake3Keyed key msg).length = 32 := by
  unfold BlincsSpec.blake3Keyed
  exact blake3TreeCV_length _ _ _ _ _

private def mkSpecArray {α : Type _} (n : Std.Usize) (f : Fin n.val → α) : Array α n :=
  Array.make n ((List.finRange n.val).map f) (by rw [List.length_map, List.length_finRange])

private theorem mkSpecArray_getElem {α : Type _} (n : Std.Usize) (f : Fin n.val → α)
    (i : Nat) (hi : i < (mkSpecArray n f).val.length) :
    (mkSpecArray n f).val[i]'hi = f ⟨i, by simpa [mkSpecArray] using hi⟩ := by
  simp [mkSpecArray]

/-- Constructive proof that `VerifyBackendSound` is consistent and inhabited on
    `backend.Blake3ServilBackend` (strictly standard axioms). -/
theorem verify_backend_sound_inhabited :
    ∃ (B : backend.VerifyBackend backend.Blake3ServilBackend),
      VerifyBackendSound B := by
  let B : backend.VerifyBackend backend.Blake3ServilBackend := {
    thash16_in16 := fun k inp ctr =>
      ok (listToByteArray 16#usize (BlincsSpec.thash16 (bytesToList k) (bytesToList inp) 16 (u64ToUInt64 ctr))
        (thash16_length _ _ _ _))
    thash16_in32 := fun k inp ctr =>
      ok (listToByteArray 16#usize (BlincsSpec.thash16 (bytesToList k) (bytesToList inp) 32 (u64ToUInt64 ctr))
        (thash16_length _ _ _ _))
    thash16_in48 := fun k inp ctr =>
      ok (listToByteArray 16#usize (BlincsSpec.thash16 (bytesToList k) (bytesToList inp) 48 (u64ToUInt64 ctr))
        (thash16_length _ _ _ _))
    thash16_in64 := fun k inp ctr =>
      ok (listToByteArray 16#usize (BlincsSpec.thash16 (bytesToList k) (bytesToList inp) 64 (u64ToUInt64 ctr))
        (thash16_length _ _ _ _))
    thash32_in60 := fun k inp ctr =>
      ok (listToByteArray 32#usize (BlincsSpec.thash32 (bytesToList k) (bytesToList inp) 60 (u64ToUInt64 ctr))
        (thash32_length _ _ _ _))
    thash32_in64 := fun k inp ctr =>
      ok (listToByteArray 32#usize (BlincsSpec.thash32 (bytesToList k) (bytesToList inp) 64 (u64ToUInt64 ctr))
        (thash32_length _ _ _ _))
    vk_commit_24 := fun p root s4 =>
      ok (listToByteArray 24#usize (BlincsSpec.vkCommit24 (bytesToList p) (bytesToList root) (bytesToList s4))
        (vkCommit24_length _ _ _))
    ct_eq_24 := fun a b => ok (bytesToList a == bytesToList b)
    thash16_in16_x11 := fun k inps ctrs =>
      ok (mkSpecArray 11#usize fun i =>
        listToByteArray 16#usize
          (BlincsSpec.thash16 (bytesToList k)
            (bytesToList (inps.val[i.val]'(by rw [inps.property]; exact i.isLt))) 16
            (u64ToUInt64 (ctrs.val[i.val]'(by rw [ctrs.property]; exact i.isLt))))
          (thash16_length _ _ _ _))
    thash16_in32_x11 := fun k inps ctrs =>
      ok (mkSpecArray 11#usize fun i =>
        listToByteArray 16#usize
          (BlincsSpec.thash16 (bytesToList k)
            (bytesToList (inps.val[i.val]'(by rw [inps.property]; exact i.isLt))) 32
            (u64ToUInt64 (ctrs.val[i.val]'(by rw [ctrs.property]; exact i.isLt))))
          (thash16_length _ _ _ _))
    thash16_in16_x22 := fun k inps ctrs =>
      ok (mkSpecArray 22#usize fun i =>
        listToByteArray 16#usize
          (BlincsSpec.thash16 (bytesToList k)
            (bytesToList (inps.val[i.val]'(by rw [inps.property]; exact i.isLt))) 16
            (u64ToUInt64 (ctrs.val[i.val]'(by rw [ctrs.property]; exact i.isLt))))
          (thash16_length _ _ _ _))
    thash16_in16_x23 := fun k inps ctrs =>
      ok (mkSpecArray 23#usize fun i =>
        listToByteArray 16#usize
          (BlincsSpec.thash16 (bytesToList k)
            (bytesToList (inps.val[i.val]'(by rw [inps.property]; exact i.isLt))) 16
            (u64ToUInt64 (ctrs.val[i.val]'(by rw [ctrs.property]; exact i.isLt))))
          (thash16_length _ _ _ _))
    thash16_quad64_x16 := fun k ends ctrs =>
      ok (mkSpecArray 16#usize fun q =>
        listToByteArray 16#usize
          (BlincsSpec.thash16 (bytesToList k)
            (bytesToList (ends.val[4 * q.val]'(by have h1 : ends.val.length = 64 := ends.property; have h2 : q.val < 16 := q.isLt; omega)) ++
             bytesToList (ends.val[4 * q.val + 1]'(by have h1 : ends.val.length = 64 := ends.property; have h2 : q.val < 16 := q.isLt; omega)) ++
             bytesToList (ends.val[4 * q.val + 2]'(by have h1 : ends.val.length = 64 := ends.property; have h2 : q.val < 16 := q.isLt; omega)) ++
             bytesToList (ends.val[4 * q.val + 3]'(by have h1 : ends.val.length = 64 := ends.property; have h2 : q.val < 16 := q.isLt; omega)))
            64 (u64ToUInt64 (ctrs.val[q.val]'(by rw [ctrs.property]; exact q.isLt))))
          (thash16_length _ _ _ _))
    thash16_quad16_x4 := fun k mid ctrs =>
      ok (mkSpecArray 4#usize fun r =>
        listToByteArray 16#usize
          (BlincsSpec.thash16 (bytesToList k)
            (bytesToList (mid.val[4 * r.val]'(by have h1 : mid.val.length = 16 := mid.property; have h2 : r.val < 4 := r.isLt; omega)) ++
             bytesToList (mid.val[4 * r.val + 1]'(by have h1 : mid.val.length = 16 := mid.property; have h2 : r.val < 4 := r.isLt; omega)) ++
             bytesToList (mid.val[4 * r.val + 2]'(by have h1 : mid.val.length = 16 := mid.property; have h2 : r.val < 4 := r.isLt; omega)) ++
             bytesToList (mid.val[4 * r.val + 3]'(by have h1 : mid.val.length = 16 := mid.property; have h2 : r.val < 4 := r.isLt; omega)))
            64 (u64ToUInt64 (ctrs.val[r.val]'(by rw [ctrs.property]; exact r.isLt))))
          (thash16_length _ _ _ _))
    hash_d_msg_framed := fun k_msg ctx msg =>
      ok (listToByteArray 32#usize
        (BlincsSpec.blake3Keyed (bytesToList k_msg) (BlincsSpec.ctxFrame (sliceToList ctx) (sliceToList msg)))
        (blake3Keyed_length _ _))
  }
  refine ⟨B, ?_⟩
  constructor
  · intro _ _ _; apply wp_ok; exact bytesToList_listToByteArray _ _ _
  · intro _ _ _; apply wp_ok; exact bytesToList_listToByteArray _ _ _
  · intro _ _ _; apply wp_ok; exact bytesToList_listToByteArray _ _ _
  · intro _ _ _; apply wp_ok; exact bytesToList_listToByteArray _ _ _
  · intro _ _ _; apply wp_ok; exact bytesToList_listToByteArray _ _ _
  · intro _ _ _; apply wp_ok; exact bytesToList_listToByteArray _ _ _
  · intro _ _ _; apply wp_ok; exact bytesToList_listToByteArray _ _ _
  · intro _ _; apply wp_ok; rfl
  · intro _ _ _; apply wp_ok; intro i hi; rw [mkSpecArray_getElem]; exact bytesToList_listToByteArray _ _ _
  · intro _ _ _; apply wp_ok; intro i hi; rw [mkSpecArray_getElem]; exact bytesToList_listToByteArray _ _ _
  · intro _ _ _; apply wp_ok; intro i hi; rw [mkSpecArray_getElem]; exact bytesToList_listToByteArray _ _ _
  · intro _ _ _; apply wp_ok; intro i hi; rw [mkSpecArray_getElem]; exact bytesToList_listToByteArray _ _ _
  · intro _ _ _; apply wp_ok; intro q hq; rw [mkSpecArray_getElem]; exact bytesToList_listToByteArray _ _ _
  · intro _ _ _; apply wp_ok; intro r hr; rw [mkSpecArray_getElem]; exact bytesToList_listToByteArray _ _ _
  · intro _ _ _ _ _; apply wp_ok; exact bytesToList_listToByteArray _ _ _

end BlincsFlagshipProof
