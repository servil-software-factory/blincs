import Aeneas
import BlincsSpec
import BlincsFlagshipVerify
import BlincsSignerVerify
import SignerSpec
import SignerBridge
import SignerBackendProof
import ServilSignerProof
import SignerCoreProof
import EndToEndFlagshipProof
import StreamingVerifierProof

/-!
# End-to-End Formal Verification of the `#![no_std]` `CompactSigningKey` Signer

Proves complete functional correctness, C1/C2 integrity checks, non-panic, and
parametric end-to-end Rust signer -> Rust verifier (one-shot `VerifyingKey::verify`
and streaming `Verifier::verify`) round-trip completeness (conditional on the backend
soundness contracts, with constructive non-vacuity witnesses inside Lean) over the live
Charon+Aeneas extraction (`BlincsSignerVerify.lean` + `BlincsFlagshipVerify.lean`).
-/

set_option linter.concreteInstances false

namespace BlincsSignerProof

open Aeneas
open Aeneas.Std
open Aeneas.Std.WP
open Result (ok fail)
open BlincsSpec
open BlincsServilSignerProof
open BlincsSignerSpec
open BlincsFlagshipProof
open BlincsSignerBridge
open BlincsSignerBackendProof

/-! ### 1. Compact Volatile `[10, 10, 14]` Constants, `heap_slot`, and `CompactKeyValid` -/

private theorem usize_numBits_ge32 : 32 ≤ System.Platform.numBits := by
  cases System.Platform.numBits_eq <;> omega

private theorem u64ToUInt64_eq_ofNat (w : Std.U64) : u64ToUInt64 w = UInt64.ofNat w.val := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change w.bv.toNat = w.bv.toNat % 2 ^ 64
  exact (Nat.mod_eq_of_lt w.bv.isLt).symm

private theorem nat_xor_one_lt_pow {k x : Nat} (hk : 1 ≤ k) (hx : x < 2 ^ k) : x ^^^ 1 < 2 ^ k := by
  have heven : 2 ^ k % 2 = 0 := by
    have : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← Nat.pow_succ', show (k - 1).succ = k by omega]
    omega
  by_cases h : x % 2 = 0
  · rw [nat_xor_one_even x h]; omega
  · have h1 : x % 2 = 1 := by omega
    rw [nat_xor_one_odd x h1]; omega

private theorem wp_exists_ok {α : Type _} {m : Result α} {p : α → Prop} (h : m ⦃ p ⦄) :
    ∃ x, m = ok x ∧ p x := by
  cases m with
  | ret x => exact ⟨x, rfl, (WP.spec_ok x).mp h⟩
  | vis e k => exact False.elim ((WP.spec_vis e k).mp h)
  | div => exact False.elim (WP.spec_div.mp h)

private theorem ucast_u8_val {t : UScalarTy} (x : UScalar t) (hx : x.val < 256) :
    (UScalar.cast .U8 x).val = x.val := by
  change (BitVec.setWidth 8 x.bv).toNat = x.val
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt hx

private theorem ucast_usize_val {t : UScalarTy} (x : UScalar t) (hx : x.val < 2 ^ 32) :
    (UScalar.cast .Usize x).val = x.val := by
  have hnb := usize_numBits_ge32
  change (BitVec.setWidth UScalarTy.Usize.numBits x.bv).toNat = x.val
  rw [BitVec.toNat_setWidth]
  have hpow : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by decide : 0 < 2) hnb
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le hx hpow)

private theorem ucast_u64_val {t : UScalarTy} (x : UScalar t) (hx : x.val < 2 ^ 64) :
    (UScalar.cast .U64 x).val = x.val := by
  change (BitVec.setWidth 64 x.bv).toNat = x.val
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt hx

private theorem array_index_usize_eq {α : Type _} {n : Std.Usize} (a : Array α n) (i : Std.Usize)
    (hi : i.val < a.val.length) :
    Array.index_usize a i = ok (a.val[i.val]'hi) := by
  have hspec : Array.index_usize a i ⦃ v => v = a.val[i.val]'hi ⦄ := by
    step as ⟨v, hv⟩; exact hv
  rcases wp_exists_ok hspec with ⟨v, hv_eq, hv⟩
  rw [hv_eq, hv]

theorem emb_h0_spec : blincs.params.EMB_H0 ⦃ v => v.val = 9 ⦄ := by
  unfold blincs.params.EMB_H0 blincs.blincs_verify.shape.Shape.height
  have hmax := usize_max_ge
  step with rust_shape_embedded_spec as ⟨emb_s, hemb_s⟩
  subst hemb_s; unfold embeddedShapeVal; dsimp only
  step as ⟨d_u, hd_u⟩
  have hlt : 0#usize < d_u := by rw [hd_u]; scalar_tac
  simp only [hlt, ↓reduceIte]
  step as ⟨h, hh⟩
  have h9 : h.val = 9 := by rw [hh]; rfl
  scalar_tac

theorem emb_h1_spec : blincs.params.EMB_H1 ⦃ v => v.val = 13 ⦄ := by
  unfold blincs.params.EMB_H1 blincs.blincs_verify.shape.Shape.height
  have hmax := usize_max_ge
  step with rust_shape_embedded_spec as ⟨emb_s, hemb_s⟩
  subst hemb_s; unfold embeddedShapeVal; dsimp only
  step as ⟨d_u, hd_u⟩
  have hlt : 1#usize < d_u := by rw [hd_u]; scalar_tac
  simp only [hlt, ↓reduceIte]
  step as ⟨h, hh⟩
  have h13 : h.val = 13 := by rw [hh]; rfl
  scalar_tac

theorem compact_cache_roots_spec : blincs.params.COMPACT_CACHE_ROOTS ⦃ v => v.val = 128 ⦄ := by
  unfold blincs.params.COMPACT_CACHE_ROOTS blincs.params.COMPACT_CACHE_MIN_H blincs.params.MIN_CACHE_CUT_H
  have hnb := usize_numBits_ge32
  have hmax := usize_max_ge
  step with emb_h1_spec as ⟨h1, hh1⟩
  step as ⟨i1, hi1⟩
  step as ⟨v, hv, _⟩
  have hsh : v.val = (1 <<< i1.val) % Usize.size := hv
  rw [Nat.shiftLeft_eq, Nat.one_mul, show i1.val = 7 by omega] at hsh
  have hlt : 2 ^ 7 < Usize.size := by scalar_tac
  rw [hsh, Nat.mod_eq_of_lt hlt]; decide

theorem compact_cache_sub_leaves_spec : blincs.params.COMPACT_CACHE_SUB_LEAVES ⦃ v => v.val = 64 ⦄ := by
  unfold blincs.params.COMPACT_CACHE_SUB_LEAVES blincs.params.COMPACT_CACHE_MIN_H blincs.params.MIN_CACHE_CUT_H
  have hnb := usize_numBits_ge32
  have hmax := usize_max_ge
  step as ⟨v, hv, _⟩
  have hsh : v.val = (1 <<< 6) % Usize.size := hv
  rw [Nat.shiftLeft_eq, Nat.one_mul] at hsh
  have hlt : 2 ^ 6 < Usize.size := by scalar_tac
  rw [hsh, Nat.mod_eq_of_lt hlt]; decide

theorem rust_shape_is_embedded_spec (sh : blincs.blincs_verify.shape.Shape) :
    blincs.compact.shape_is_embedded sh ⦃ b =>
      b = true ↔ bytesToList sh.raw = compactShape4 ⦄ := by
  unfold blincs.compact.shape_is_embedded blincs.blincs_verify.shape.Shape.to_bytes
  step with rust_shape_embedded_spec as ⟨emb_s, hemb_s⟩
  subst hemb_s
  step as ⟨a0, ha0⟩; step as ⟨b0, hb0⟩
  have hb0v : b0 = 37#u8 := by rw [hb0]; rfl
  by_cases h0 : a0 = b0
  · simp only [h0, ↓reduceIte]
    step as ⟨a1, ha1⟩; step as ⟨b1, hb1⟩
    have hb1v : b1 = 13#u8 := by rw [hb1]; rfl
    by_cases h1 : a1 = b1
    · simp only [h1, ↓reduceIte]
      step as ⟨a2, ha2⟩; step as ⟨b2, hb2⟩
      have hb2v : b2 = 0#u8 := by rw [hb2]; rfl
      by_cases h2 : a2 = b2
      · simp only [h2, ↓reduceIte]
        step as ⟨a3, ha3⟩; step as ⟨b3, hb3⟩
        have hb3v : b3 = 8#u8 := by rw [hb3]; rfl
        by_cases h3 : a3 = b3
        · simp only [decide_eq_true_iff, h3, true_iff]
          apply List.ext_getElem
          · simp [bytesToList, sh.raw.property, compactShape4]
          · intro k hk1 hk2
            have hk : k < 4 := by simp [bytesToList, sh.raw.property] at hk1; exact hk1
            have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
            rcases this with rfl | rfl | rfl | rfl <;>
              simp [bytesToList, compactShape4, ← ha0, ← ha1, ← ha2, ← ha3, h0, h1, h2, h3, hb0v, hb1v, hb2v, hb3v] <;> decide
        · simp only [decide_eq_true_iff]; constructor
          · intro heq; exact False.elim (h3 heq)
          · intro heq
            have hget := congrArg (fun l => l[3]?) heq
            have hl : 3 < (bytesToList sh.raw).length := by simp [bytesToList, sh.raw.property]
            rw [List.getElem?_eq_getElem hl] at hget
            simp only [bytesToList, List.getElem_map, compactShape4] at hget
            have : a3.val = 8 := by rw [ha3]; exact congrArg UInt8.toNat (Option.some.inj hget)
            exact False.elim (h3 (UScalar.eq_of_val_eq (by rw [hb3v]; exact this)))
      · simp only [h2, ↓reduceIte]; apply wp_ok; simp only [Bool.false_eq_true, false_iff]
        intro heq
        have hget := congrArg (fun l => l[2]?) heq
        have hl : 2 < (bytesToList sh.raw).length := by simp [bytesToList, sh.raw.property]
        rw [List.getElem?_eq_getElem hl] at hget
        simp only [bytesToList, List.getElem_map, compactShape4] at hget
        have : a2.val = 0 := by rw [ha2]; exact congrArg UInt8.toNat (Option.some.inj hget)
        exact h2 (UScalar.eq_of_val_eq (by rw [hb2v]; exact this))
    · simp only [h1, ↓reduceIte]; apply wp_ok; simp only [Bool.false_eq_true, false_iff]
      intro heq
      have hget := congrArg (fun l => l[1]?) heq
      have hl : 1 < (bytesToList sh.raw).length := by simp [bytesToList, sh.raw.property]
      rw [List.getElem?_eq_getElem hl] at hget
      simp only [bytesToList, List.getElem_map, compactShape4] at hget
      have : a1.val = 13 := by rw [ha1]; exact congrArg UInt8.toNat (Option.some.inj hget)
      exact h1 (UScalar.eq_of_val_eq (by rw [hb1v]; exact this))
  · simp only [h0, ↓reduceIte]; apply wp_ok; simp only [Bool.false_eq_true, false_iff]
    intro heq
    have hget := congrArg (fun l => l[0]?) heq
    have hl : 0 < (bytesToList sh.raw).length := by simp [bytesToList, sh.raw.property]
    rw [List.getElem?_eq_getElem hl] at hget
    simp only [bytesToList, List.getElem_map, compactShape4] at hget
    have : a0.val = 37 := by rw [ha0]; exact congrArg UInt8.toNat (Option.some.inj hget)
    exact h0 (UScalar.eq_of_val_eq (by rw [hb0v]; exact this))

theorem fors_section_len_spec : blincs.blincs_verify.shape.FORS_SECTION_LEN ⦃ v => v.val = 2288 ⦄ := by
  unfold blincs.blincs_verify.shape.FORS_SECTION_LEN
    blincs.blincs_verify.shape.FORS_A blincs.blincs_verify.shape.FORS_K blincs.blincs_verify.shape.N
  have hmax := usize_max_ge
  step as ⟨i, hi⟩; step as ⟨i1, hi1⟩; step as ⟨v, hv⟩
  omega

theorem wots_layer_len_spec : blincs.blincs_verify.shape.WOTS_LAYER_LEN ⦃ v => v.val = 1024 ⦄ := by
  unfold blincs.blincs_verify.shape.WOTS_LAYER_LEN
    blincs.blincs_verify.shape.WOTS_LEN blincs.blincs_verify.shape.N
  have hmax := usize_max_ge
  step as ⟨v, hv⟩; omega

theorem rust_heap_slot_spec (hl h u : Std.Usize)
    (hh : h.val ≤ hl.val) (hd : hl.val - h.val ≤ 14) (hu : u.val < 2 ^ (hl.val - h.val)) :
    blincs.params.heap_slot hl h u ⦃ s => s.val = 2 ^ (hl.val - h.val) + u.val ⦄ := by
  unfold blincs.params.heap_slot
  have hnb := usize_numBits_ge32
  have hmax := usize_max_ge
  step as ⟨d, hd_eq⟩
  step as ⟨p, hp, _⟩
  have hpv : p.val = 2 ^ (hl.val - h.val) := by
    have hsh : p.val = (1 <<< d.val) % Usize.size := hp
    rw [Nat.shiftLeft_eq, Nat.one_mul, hd_eq] at hsh
    have hle : 2 ^ (hl.val - h.val) ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide : 0 < 2) hd
    have hlt : 2 ^ (hl.val - h.val) < Usize.size := by scalar_tac
    rw [hsh, Nat.mod_eq_of_lt hlt]
  have hsum : p.val + u.val ≤ Usize.max := by
    have hle : 2 ^ (hl.val - h.val) ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide : 0 < 2) hd
    omega
  step as ⟨s, hs⟩
  omega

private theorem array_repeat_getElem {α : Type _} {n : Std.Usize} (a : α) (i : Nat) (hi : i < n.val) :
    (Array.repeat n a).val[i]'(by rw [(Array.repeat n a).property]; exact hi) = a := by
  simp [Array.repeat]

/-- Well-formedness invariant for an Official Embedded `[9, 13]` `CompactSigningKey`
    derived from 32-byte raw secret `entropy` (36-byte Core Secret `compactShape4 || entropy`). -/
def CompactKeyValid (entropy : List UInt8) (csk : blincs.compact.CompactSigningKey) : Prop :=
  let P := derivePSpec entropy compactShape4
  let skTree := deriveSkTreeSpec entropy compactShape4
  let skPrf := deriveSkPrfSpec entropy compactShape4
  bytesToList csk.sk.core_secret = compactShape4 ++ entropy ∧
  csk.sk.shape = embeddedShapeVal ∧
  bytesToList csk.sk.p = P ∧
  bytesToList csk.sk.sk_tree = skTree ∧
  bytesToList csk.sk.sk_prf = skPrf ∧
  bytesToList csk.vk = compactVkSpec entropy ∧
  bytesToList (csk.cache.val[0]'(by rw [csk.cache.property]; decide)) = List.replicate 16 0 ∧
  (∀ h u (hh1 : 6 ≤ h) (hh2 : h ≤ 13) (hu : u < 2 ^ (13 - h)),
    bytesToList (csk.cache.val[2 ^ (13 - h) + u]'(by
      have hp : csk.cache.val.length = 256 := csk.cache.property
      have hpow : 2 ^ (13 - h) ≤ 128 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 13 - h ≤ 7)
      omega)) =
      htNodeSpec skTree P 1 0 13 h u)

def subLeafFn (skTree P : List UInt8) (layer tree full_hl sub_h sub_idx leaf : Nat) : List UInt8 :=
  wotsPkSpec skTree P layer (tree * 2 ^ full_hl + sub_idx * 2 ^ sub_h + leaf)

def subNodeHash (P : List UInt8) (layer tree full_hl sub_h sub_idx h u : Nat)
    (l r : List UInt8) : List UInt8 :=
  thash16 P (l ++ r) 32 (UInt64.ofNat (tHtNode layer tree full_hl h (sub_idx * 2 ^ (sub_h - h) + u)))

theorem merkleNode_sub_eq_htNodeSpec (skTree P : List UInt8) (layer tree full_hl sub_h sub_idx : Nat) :
    ∀ h (_hh : h ≤ sub_h) u,
      merkleNode (subLeafFn skTree P layer tree full_hl sub_h sub_idx)
        (subNodeHash P layer tree full_hl sub_h sub_idx) h u =
      htNodeSpec skTree P layer tree full_hl h (sub_idx * 2 ^ (sub_h - h) + u) := by
  intro h
  induction h with
  | zero =>
    intro _hh u
    simp only [merkleNode, subLeafFn, htNodeSpec, Nat.sub_zero, Nat.add_assoc]
  | succ m ih =>
    intro hh u
    have hpow : 2 ^ (sub_h - m) = 2 * 2 ^ (sub_h - (m + 1)) := by
      rw [← Nat.pow_succ', show (sub_h - (m + 1)).succ = sub_h - m by omega]
    have h2l : sub_idx * 2 ^ (sub_h - m) + 2 * u = 2 * (sub_idx * 2 ^ (sub_h - (m + 1)) + u) := by
      rw [hpow, ← Nat.mul_assoc, Nat.mul_comm sub_idx 2, Nat.mul_assoc, Nat.mul_add]
    have h2r : sub_idx * 2 ^ (sub_h - m) + (2 * u + 1) = 2 * (sub_idx * 2 ^ (sub_h - (m + 1)) + u) + 1 := by
      rw [hpow, ← Nat.mul_assoc, Nat.mul_comm sub_idx 2, Nat.mul_assoc, Nat.mul_add]; omega
    change subNodeHash P layer tree full_hl sub_h sub_idx (m + 1) u
      (merkleNode (subLeafFn skTree P layer tree full_hl sub_h sub_idx)
        (subNodeHash P layer tree full_hl sub_h sub_idx) m (2 * u))
      (merkleNode (subLeafFn skTree P layer tree full_hl sub_h sub_idx)
        (subNodeHash P layer tree full_hl sub_h sub_idx) m (2 * u + 1)) =
      htNodeSpec skTree P layer tree full_hl (m + 1) (sub_idx * 2 ^ (sub_h - (m + 1)) + u)
    rw [ih (by omega) (2 * u), ih (by omega) (2 * u + 1), h2l, h2r]
    rfl

/-! ### 2. `fill_upper_cache_with`, `merkle_push_subroot`, and `CompactSigningKey` Constructors -/

private theorem heap_slot_injective (h1 u1 h2 u2 : Nat)
    (hh1 : h1 ≤ 13) (hh2 : h2 ≤ 13) (hu1 : u1 < 2 ^ (13 - h1)) (hu2 : u2 < 2 ^ (13 - h2))
    (heq : 2 ^ (13 - h1) + u1 = 2 ^ (13 - h2) + u2) : h1 = h2 ∧ u1 = u2 := by
  by_cases hlt : 13 - h1 < 13 - h2
  · exfalso
    have hpow : 2 ^ (13 - h1) + 2 ^ (13 - h1) ≤ 2 ^ (13 - h2) := by
      have : 2 ^ (13 - h1) + 2 ^ (13 - h1) = 2 ^ ((13 - h1) + 1) := by rw [Nat.pow_succ]; omega
      rw [this]; exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    omega
  · by_cases hgt : 13 - h2 < 13 - h1
    · exfalso
      have hpow : 2 ^ (13 - h2) + 2 ^ (13 - h2) ≤ 2 ^ (13 - h1) := by
        have : 2 ^ (13 - h2) + 2 ^ (13 - h2) = 2 ^ ((13 - h2) + 1) := by rw [Nat.pow_succ]; omega
        rw [this]; exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      omega
    · have : h1 = h2 := by omega
      subst this; exact ⟨rfl, by omega⟩

/-- Generic upper-heap Merkle node rebuilt bottom-up above `h = 6` (`k = h - 6 ∈ 0..=7`)
    from an arbitrary `128`-root frontier `baseFn : Nat → List UInt8`. -/
def upperMerkleNode (P : List UInt8) (baseFn : Nat → List UInt8) : Nat → Nat → List UInt8
  | 0, u => baseFn u
  | k + 1, u =>
    thash16 P
      (upperMerkleNode P baseFn k (2 * u) ++ upperMerkleNode P baseFn k (2 * u + 1))
      32 (UInt64.ofNat (tHtNode 1 0 13 (6 + k + 1) u))

theorem upperMerkleNode_htNodeSpec (skTree P : List UInt8) :
    ∀ k (_hk : k ≤ 7) u (_hu : u < 2 ^ (7 - k)),
      upperMerkleNode P (htNodeSpec skTree P 1 0 13 6) k u =
        htNodeSpec skTree P 1 0 13 (6 + k) u := by
  intro k
  induction k with
  | zero => intro _ u _; rfl
  | succ m ih =>
    intro hm u hu
    have hpow : 2 ^ (7 - m) = 2 * 2 ^ (7 - (m + 1)) := by
      rw [← Nat.pow_succ', show (7 - (m + 1)).succ = 7 - m by omega]
    unfold upperMerkleNode
    rw [ih (by omega) (2 * u) (by omega), ih (by omega) (2 * u + 1) (by omega)]
    rfl

/-- Exact specification of `blincs::compact::fill_upper_cache_with`, shared by BOTH fresh
    keygen (`from_derived_with`) AND verified cache reload (`from_core_secret_and_cache_with`). -/
theorem rust_fill_upper_cache_with_spec {T : Type _}
    (S : blincs.backend.SignBackend T) (hS : SignBackendSound S)
    (p : Array Std.U8 32#usize) (cache : Array (Array Std.U8 16#usize) 256#usize)
    (baseFn : Nat → List UInt8)
    (hca0 : bytesToList (cache.val[0]'(by rw [cache.property]; decide)) = List.replicate 16 0)
    (hbase : ∀ slot (hs : slot < 128),
      bytesToList (cache.val[128 + slot]'(by have h256 : (256#usize).val = 256 := rfl; rw [cache.property]; omega)) = baseFn slot) :
    blincs.compact.fill_upper_cache_with S p cache ⦃ ca2 =>
      bytesToList (ca2.val[0]'(by rw [ca2.property]; decide)) = List.replicate 16 0 ∧
      ∀ h u (hh1 : 6 ≤ h) (hh2 : h ≤ 13) (hu : u < 2 ^ (13 - h)),
        bytesToList (ca2.val[2 ^ (13 - h) + u]'(by
          have hp : ca2.val.length = 256 := ca2.property
          have : 2 ^ (13 - h) ≤ 128 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 13 - h ≤ 7)
          omega)) = upperMerkleNode (bytesToList p) baseFn (h - 6) u ⦄ := by
  unfold blincs.compact.fill_upper_cache_with
    blincs.params.COMPACT_CACHE_MIN_H blincs.params.MIN_CACHE_CUT_H
  have hmax := usize_max_ge
  have hnb := usize_numBits_ge32
  step as ⟨hstart, hhstart⟩
  unfold blincs.compact.fill_upper_cache_with_loop0
  apply loop.spec_decr_nat
    (inv := fun s => ∃ (hh1 : 7 ≤ s.2.val) (hh2 : s.2.val ≤ 14),
      bytesToList (s.1.val[0]'(by rw [s.1.property]; decide)) = List.replicate 16 0 ∧
      ∀ h' u' (hlo : 6 ≤ h') (hhi : h' < s.2.val) (hu' : u' < 2 ^ (13 - h')),
        bytesToList (s.1.val[2 ^ (13 - h') + u']'(by
          have hp : s.1.val.length = 256 := s.1.property
          have : 2 ^ (13 - h') ≤ 128 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 13 - h' ≤ 7)
          omega)) = upperMerkleNode (bytesToList p) baseFn (h' - 6) u')
    (measure := fun s => 14 - s.2.val)
  · intro ⟨ca, h⟩ ⟨hh1, hh2, hc0, hinv⟩
    dsimp only at hh1 hh2 hc0 hinv
    unfold blincs.compact.fill_upper_cache_with_loop0.body
    step with emb_h1_spec as ⟨vh1, hvh1⟩
    by_cases hle : h <= vh1
    · simp only [hle, ↓reduceIte]; have hhv : h.val ≤ 13 := by have : h.val ≤ vh1.val := hle; omega
      step as ⟨sh, hsh⟩
      step as ⟨cnt, hcnt, _⟩
      have hcnt_v : cnt.val = 2 ^ (13 - h.val) := by
        have h1 : cnt.val = (1 <<< sh.val) % Usize.size := hcnt
        rw [Nat.shiftLeft_eq, Nat.one_mul, show sh.val = 13 - h.val by omega] at h1
        have hle64 : 2 ^ (13 - h.val) ≤ 64 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 13 - h.val ≤ 6)
        have hlt : 2 ^ (13 - h.val) < Usize.size := by scalar_tac
        rw [h1, Nat.mod_eq_of_lt hlt]
      have hinner :
          blincs.compact.fill_upper_cache_with_loop0_loop0 S vh1 p ca h cnt 0#usize ⦃ ca_u =>
            bytesToList (ca_u.val[0]'(by rw [ca_u.property]; decide)) = List.replicate 16 0 ∧
            (∀ u' (hu' : u' < 2 ^ (13 - h.val)),
              bytesToList (ca_u.val[2 ^ (13 - h.val) + u']'(by
                have hp : ca_u.val.length = 256 := ca_u.property
                have : 2 ^ (13 - h.val) ≤ 64 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 13 - h.val ≤ 6)
                omega)) = upperMerkleNode (bytesToList p) baseFn (h.val - 6) u') ∧
            (∀ h' u' (hlo : 6 ≤ h') (hhi : h' < h.val) (hu' : u' < 2 ^ (13 - h')),
              bytesToList (ca_u.val[2 ^ (13 - h') + u']'(by
                have hp : ca_u.val.length = 256 := ca_u.property
                have : 2 ^ (13 - h') ≤ 128 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 13 - h' ≤ 7)
                omega)) = upperMerkleNode (bytesToList p) baseFn (h' - 6) u') ⦄ := by
        unfold blincs.compact.fill_upper_cache_with_loop0_loop0
        apply loop.spec_decr_nat
          (inv := fun s1 => ∃ (hu : s1.2.val ≤ 2 ^ (13 - h.val)),
            bytesToList (s1.1.val[0]'(by rw [s1.1.property]; decide)) = List.replicate 16 0 ∧
            (∀ u' (hu' : u' < s1.2.val),
              bytesToList (s1.1.val[2 ^ (13 - h.val) + u']'(by
                have hp : s1.1.val.length = 256 := s1.1.property
                have : 2 ^ (13 - h.val) ≤ 64 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 13 - h.val ≤ 6)
                omega)) = upperMerkleNode (bytesToList p) baseFn (h.val - 6) u') ∧
            (∀ h' u' (hlo : 6 ≤ h') (hhi : h' < h.val) (hu' : u' < 2 ^ (13 - h')),
              bytesToList (s1.1.val[2 ^ (13 - h') + u']'(by
                have hp : s1.1.val.length = 256 := s1.1.property
                have : 2 ^ (13 - h') ≤ 128 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 13 - h' ≤ 7)
                omega)) = upperMerkleNode (bytesToList p) baseFn (h' - 6) u'))
          (measure := fun s1 => 2 ^ (13 - h.val) - s1.2.val)
        · intro ⟨cu, u⟩ ⟨hu, hcu0, hcu_cur, hcu_prev⟩
          dsimp only at hu hcu0 hcu_cur hcu_prev
          unfold blincs.compact.fill_upper_cache_with_loop0_loop0.body
          by_cases hltu : u < cnt
          · simp only [hltu, ↓reduceIte]; have huv : u.val < 2 ^ (13 - h.val) := by have : u.val < cnt.val := hltu; omega
            have hpow64 : 2 ^ (13 - h.val) ≤ 64 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 13 - h.val ≤ 6)
            step with rust_heap_slot_spec vh1 h u (by omega) (by omega) (by rw [hvh1]; exact huv) as ⟨pslot, hpslot⟩
            have hps_v : pslot.val = 2 ^ (13 - h.val) + u.val := by rw [hpslot, hvh1]
            have hps_pos : 0 < pslot.val := by have : 0 < 2 ^ (13 - h.val) := Nat.pow_pos (by decide); omega
            have hps_lt : pslot.val < 128 := by omega
            step as ⟨lslot, hlslot⟩
            step as ⟨rslot, hrslot⟩
            step as ⟨al, hal⟩
            step as ⟨ar, har⟩
            step with rust_pack_pair16_spec al ar as ⟨pair, hpair⟩
            step as ⟨hl8, hhl8⟩; step as ⟨h8, hh8⟩; step as ⟨u64, hu64⟩
            have hhl8_v : hl8.val = 13 := by rw [hhl8, ucast_u8_val _ (by omega)]; exact hvh1
            have hh8_v : h8.val = h.val := by rw [hh8, ucast_u8_val _ (by omega)]
            have hu64_v : u64.val = u.val := by rw [hu64, ucast_u64_val _ (by omega)]
            have hq_lt : (0#u64).val * 2 ^ hl8.val + (2 ^ (hl8.val - h8.val) + u64.val) < 2 ^ 46 := by
              have h0z : (0#u64).val = 0 := rfl; rw [h0z, hhl8_v, hh8_v, hu64_v]; omega
            rw [t_ht_node_bridge]
            step with BlincsShapeProof.rust_shape_t_ht_node_spec 1#u8 0#u64 hl8 h8 u64
              (by decide) (by omega) (by omega) (by omega) (by rw [hhl8_v, hh8_v, hu64_v]; exact huv) hq_lt as ⟨ctr, _, hctr⟩
            have hth32 : S.blincs_verifybackendVerifyBackendInst.thash16_in32 p pair ctr ⦃ nd =>
                bytesToList nd = thash16 (bytesToList p) (bytesToList pair) 32 (u64ToUInt64 ctr) ⦄ :=
              hS.verify_sound.thash16_in32_spec p pair ctr
            step with hth32 as ⟨nd, hnd⟩
            step as ⟨cu1, hcu1⟩
            step as ⟨u1, hu1⟩
            have hpow_pred : 2 * 2 ^ (13 - h.val) = 2 ^ (13 - (h.val - 1)) := by
              rw [← Nat.pow_succ', show (13 - h.val).succ = 13 - (h.val - 1) by omega]
            have hnd_spec : bytesToList nd = upperMerkleNode (bytesToList p) baseFn (h.val - 6) u.val := by
              have hl_eq := hcu_prev (h.val - 1) (2 * u.val) (by omega) (by omega) (by omega)
              have hr_eq := hcu_prev (h.val - 1) (2 * u.val + 1) (by omega) (by omega) (by omega)
              have hls_v : lslot.val = 2 ^ (13 - (h.val - 1)) + 2 * u.val := by omega
              have hrs_v : rslot.val = 2 ^ (13 - (h.val - 1)) + (2 * u.val + 1) := by omega
              rw [hnd, hpair, hal, har, u64ToUInt64_eq_ofNat, hctr, hhl8_v, hh8_v, hu64_v]
              simp only [hls_v, hrs_v]
              rw [hl_eq, hr_eq]
              have hkm : h.val - 6 = (h.val - 1 - 6) + 1 := by omega
              conv_rhs => rw [hkm]; unfold upperMerkleNode
              rw [show 6 + (h.val - 1 - 6) + 1 = h.val by omega]
            refine ⟨⟨by omega, ?_, ?_, ?_⟩, by omega⟩
            · rw [hcu1]; simp only [Array.set_val_eq, List.getElem_set_ne (by omega : pslot.val ≠ 0)]; exact hcu0
            · intro u' hu'
              by_cases hequ : u' = u.val
              · subst hequ
                rw [hcu1]; simp only [Array.set_val_eq, show 2 ^ (13 - h.val) + u.val = pslot.val by omega, List.getElem_set_self]
                exact hnd_spec
              · rw [hcu1]; simp only [Array.set_val_eq, List.getElem_set_ne (by omega : pslot.val ≠ 2 ^ (13 - h.val) + u')]
                exact hcu_cur u' (by omega)
            · intro h' u' hlo hhi hu'
              have hne : pslot.val ≠ 2 ^ (13 - h') + u' := by
                intro heq
                have ⟨hhe, _⟩ := heap_slot_injective h.val u.val h' u' hhv (by omega) huv hu' (by rw [← hps_v, heq])
                omega
              rw [hcu1]; simp only [Array.set_val_eq, List.getElem_set_ne hne]
              exact hcu_prev h' u' hlo hhi hu'
          · simp only [hltu, ↓reduceIte]; apply wp_ok
            have hu_eq : u.val = 2 ^ (13 - h.val) := by have : ¬ (u.val < cnt.val) := hltu; omega
            exact ⟨hcu0, fun u' hu' => hcu_cur u' (by omega), hcu_prev⟩
        · exact ⟨by scalar_tac, hc0, fun _ hu => by scalar_tac, hinv⟩
      step with hinner as ⟨ca_u, hca_u0, hca_ucur, hca_uprev⟩
      step as ⟨h1, hh1'⟩
      refine ⟨⟨by omega, by omega, hca_u0, ?_⟩, by omega⟩
      intro h' u' hlo hhi hu'
      by_cases heqh : h' = h.val
      · subst heqh; exact hca_ucur u' hu'
      · exact hca_uprev h' u' hlo (by omega) hu'
    · simp only [hle, ↓reduceIte]; apply wp_ok
      have hh14 : h.val = 14 := by have : ¬ (h.val ≤ vh1.val) := hle; omega
      exact ⟨hc0, fun h' u' hlo hhi hu' => hinv h' u' hlo (by omega) hu'⟩
  · dsimp only
    have hst7 : hstart.val = 7 := by
      have h6 : (6#usize).val = 6 := rfl; have h1 : (1#usize).val = 1 := rfl; omega
    refine ⟨by omega, by omega, hca0, fun h' u' hlo hhi hu' => ?_⟩
    have hh6 : h' = 6 := by omega
    subst hh6
    have hu128 : u' < 128 := by simpa using hu'
    simpa [upperMerkleNode] using hbase u' hu128

theorem rust_merkle_push_subroot_spec {T : Type _}
    (S : blincs.backend.SignBackend T) (hS : SignBackendSound S)
    (skTree : List UInt8) (p : Array Std.U8 32#usize)
    (sub_idx local_leaf : Std.Usize) (node_in : Array Std.U8 16#usize)
    (slots : Array (Array Std.U8 16#usize) 6#usize) (sub_root : Array Std.U8 16#usize)
    (hsub : sub_idx.val < 128) (hleaf : local_leaf.val < 64)
    (hnode : bytesToList node_in = subLeafFn skTree (bytesToList p) 1 0 13 6 sub_idx.val local_leaf.val)
    (hslots : MerkleStackInv (subLeafFn skTree (bytesToList p) 1 0 13 6 sub_idx.val)
      (subNodeHash (bytesToList p) 1 0 13 6 sub_idx.val) 6#usize local_leaf.val slots) :
    blincs.compact.merkle_push_subroot S p sub_idx local_leaf node_in slots sub_root ⦃ res =>
      MerkleStackInv (subLeafFn skTree (bytesToList p) 1 0 13 6 sub_idx.val)
        (subNodeHash (bytesToList p) 1 0 13 6 sub_idx.val) 6#usize (local_leaf.val + 1) res.1 ∧
      (local_leaf.val = 63 → bytesToList res.2 = htNodeSpec skTree (bytesToList p) 1 0 13 6 sub_idx.val) ⦄ := by
  let lf := subLeafFn skTree (bytesToList p) 1 0 13 6 sub_idx.val
  let nh := subNodeHash (bytesToList p) 1 0 13 6 sub_idx.val
  unfold blincs.compact.merkle_push_subroot blincs.compact.merkle_push_subroot_loop
  have hmax := usize_max_ge
  have hnb := usize_numBits_ge32
  have hmin : blincs.params.COMPACT_CACHE_MIN_H = 6#usize := by
    unfold blincs.params.COMPACT_CACHE_MIN_H blincs.params.MIN_CACHE_CUT_H; rfl
  apply loop.spec_decr_nat
    (inv := fun s =>
      let sl := s.1; let sr := s.2.1; let nd := s.2.2.1
      let u := s.2.2.2.1; let h := s.2.2.2.2.1; let dn := s.2.2.2.2.2
      ∃ (hh : h.val ≤ 6),
        if dn then
          MerkleStackInv lf nh 6#usize (local_leaf.val + 1) sl ∧
          local_leaf.val < 63
        else
          u.val = local_leaf.val / 2 ^ h.val ∧
          local_leaf.val % 2 ^ h.val = 2 ^ h.val - 1 ∧
          bytesToList nd = merkleNode lf nh h.val u.val ∧
          (h.val = 6 → bytesToList sr = merkleNode lf nh 6 0) ∧
          (∀ k (hk1 : h.val ≤ k) (hk2 : k < 6), (local_leaf.val / 2 ^ k) % 2 = 1 →
            bytesToList (sl.val[k]'(by have := sl.property; scalar_tac)) =
              merkleNode lf nh k (local_leaf.val / 2 ^ k - 1)))
    (measure := fun s => if s.2.2.2.2.2 then 0 else 7 - s.2.2.2.2.1.val)
  · intro ⟨sl, sr, nd, u, h, dn⟩ ⟨hh, hstate⟩
    dsimp only at hh hstate
    unfold blincs.compact.merkle_push_subroot_loop.body
    rw [hmin]
    by_cases hlt : h < 6#usize
    · simp only [hlt, ↓reduceIte]; have hhv : h.val < 6 := hlt
      cases dn with
      | true =>
        simp only [↓reduceIte] at hstate ⊢
        rcases hstate with ⟨hsl, hlt63⟩
        apply wp_ok
        exact ⟨hsl, fun heq => by omega⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hstate ⊢
        rcases hstate with ⟨hu, hlow, hnd, _, hsl_hi⟩
        have hu_lt : u.val < 2 ^ (6 - h.val) := by
          have hpow : 2 ^ h.val * 2 ^ (6 - h.val) = 64 := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
          rw [hu]; exact Nat.div_lt_of_lt_mul (by omega)
        step as ⟨par, _, hpar_bv⟩
        have hpar_val : par.val = u.val % 2 := by
          have h1 := congrArg BitVec.toNat hpar_bv
          rw [BitVec.toNat_and] at h1
          change par.val = u.val &&& 1 at h1
          rw [h1, Nat.and_one_is_mod]
        by_cases heven : par = 0#usize
        · simp only [heven, ↓reduceIte]
          have hu_even : (local_leaf.val / 2 ^ h.val) % 2 = 0 := by
            have : par.val = 0 := congrArg UScalar.val heven; omega
          step as ⟨sl1, hsl1⟩
          refine ⟨⟨by omega, ?_⟩, by simp; omega⟩
          simp only [↓reduceIte]
          refine ⟨?_, ?_⟩
          · intro k hk hodd
            by_cases hkh : k = h.val
            · subst hkh
              rw [hsl1]; simp only [Array.set_val_eq, List.getElem_set_self, hnd]
              have hsucc := (merkle_carry_succ_div local_leaf.val h.val hlow).1
              rw [hsucc, show local_leaf.val / 2 ^ h.val + 1 - 1 = u.val by omega]
            · rw [hsl1]; simp only [Array.set_val_eq, List.getElem_set_ne (by omega : h.val ≠ k)]
              by_cases hlt' : k < h.val
              · exfalso
                have hmod0 := (merkle_carry_succ_div local_leaf.val h.val hlow).2
                have hpow : 2 ^ h.val = 2 ^ k * 2 ^ (h.val - k) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
                have h2 : 2 ^ (h.val - k) = 2 * 2 ^ (h.val - k - 1) := by
                  rw [← Nat.pow_succ', show (h.val - k - 1).succ = h.val - k by omega]
                have hdvd : (2 ^ k * 2) ∣ (local_leaf.val + 1) := by
                  have hdv : 2 ^ h.val ∣ (local_leaf.val + 1) := Nat.dvd_of_mod_eq_zero hmod0
                  rw [hpow, h2, ← Nat.mul_assoc] at hdv
                  exact Nat.dvd_trans (Nat.dvd_mul_right _ _) hdv
                rcases hdvd with ⟨q, hq⟩
                have hposk : 0 < 2 ^ k := Nat.pow_pos (by decide)
                have hdiv2 : (local_leaf.val + 1) / 2 ^ k = 2 * q := by
                  rw [hq, Nat.mul_assoc, Nat.mul_div_cancel_left _ hposk]
                omega
              · have hsame := merkle_no_carry_hi local_leaf.val h.val k hlow hu_even (by omega)
                rw [hsame] at hodd ⊢
                exact hsl_hi k (by omega) hk hodd
          · by_contra hge
            have heq63 : local_leaf.val = 63 := by omega
            have h63_odd : (63 / 2 ^ h.val) % 2 = 1 := by
              have hcases : h.val = 0 ∨ h.val = 1 ∨ h.val = 2 ∨ h.val = 3 ∨ h.val = 4 ∨ h.val = 5 := by omega
              rcases hcases with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> decide
            rw [heq63] at hu_even; omega
        · simp only [heven, Std.lift, bind_ok, ↓reduceIte]
          have hu_odd : (local_leaf.val / 2 ^ h.val) % 2 = 1 := by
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
          let sub64 : Std.U64 := UScalar.cast .U64 sub_idx
          step as ⟨shdiff, hshdiff⟩
          step as ⟨shsub, hshsub⟩
          let pu64 : Std.U64 := UScalar.cast .U64 pu
          have hsub64_v : sub64.val = sub_idx.val := ucast_u64_val sub_idx (by omega)
          have hpu64_v : pu64.val = pu.val := by
            have hpu_lt64 : pu.val < 64 := by
              have : 2 ^ (6 - h.val) ≤ 64 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 6 - h.val ≤ 6)
              omega
            exact ucast_u64_val pu (by omega)
          have hshsub_v : shsub.val = sub_idx.val * 2 ^ (6 - (h.val + 1)) := by
            have h1 : shsub.val = (sub64.val <<< shdiff.val) % U64.size := hshsub
            rw [Nat.shiftLeft_eq, hsub64_v, show shdiff.val = 6 - (h.val + 1) by omega] at h1
            have hpow_le : 2 ^ (6 - (h.val + 1)) ≤ 32 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 6 - (h.val + 1) ≤ 5)
            have hmul_le : sub_idx.val * 2 ^ (6 - (h.val + 1)) ≤ 127 * 32 := Nat.mul_le_mul (by omega) hpow_le
            have hlt64 : sub_idx.val * 2 ^ (6 - (h.val + 1)) < U64.size := by
              have hsz : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
              rw [hsz]; omega
            rw [h1, Nat.mod_eq_of_lt hlt64]
          have hpg_lt : shsub.val + pu64.val < 2 ^ (13 - (h.val + 1)) := by
            rw [hshsub_v, hpu64_v, hpu_val]
            have hp1 : 2 ^ (6 - h.val) = 2 * 2 ^ (6 - (h.val + 1)) := by
              rw [← Nat.pow_succ', show (6 - (h.val + 1)).succ = 6 - h.val by omega]
            have hp2 : 2 ^ (13 - (h.val + 1)) = 128 * 2 ^ (6 - (h.val + 1)) := by
              rw [show (128 : Nat) = 2 ^ 7 by decide, ← Nat.pow_add, show 7 + (6 - (h.val + 1)) = 13 - (h.val + 1) by omega]
            have hu2 : u.val / 2 < 2 ^ (6 - (h.val + 1)) := by omega
            have hsm : (sub_idx.val + 1) * 2 ^ (6 - (h.val + 1)) ≤ 128 * 2 ^ (6 - (h.val + 1)) :=
              Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, Nat.one_mul] at hsm
            omega
          have hpg_u64 : shsub.val + pu64.val ≤ U64.max := by
            have : 2 ^ (13 - (h.val + 1)) ≤ 4096 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 13 - (h.val + 1) ≤ 12)
            simp [U64.max, U64.numBits]; omega
          step with @U64.add_spec shsub pu64 hpg_u64 as ⟨pglob, hpglob⟩
          have hpglob_v : pglob.val = sub_idx.val * 2 ^ (6 - (h.val + 1)) + pu.val := by
            have h1 : pglob.val = shsub.val + pu64.val := hpglob
            rw [h1, hshsub_v, hpu64_v]
          have hpglob_lt : pglob.val < 2 ^ (13 - (h.val + 1)) := by
            have h1 : pglob.val = shsub.val + pu64.val := hpglob
            rw [h1]; exact hpg_lt
          step with emb_h1_spec as ⟨eh1, heh1⟩
          let eh1_u8 : Std.U8 := UScalar.cast .U8 eh1
          let ph_u8 : Std.U8 := UScalar.cast .U8 ph
          have heh1_u8_v : eh1_u8.val = 13 := by rw [ucast_u8_val eh1 (by omega), heh1]
          have hph_u8_v : ph_u8.val = h.val + 1 := by rw [ucast_u8_val ph (by omega)]; omega
          have hq_lt : (0#u64).val * 2 ^ eh1_u8.val + (2 ^ (eh1_u8.val - ph_u8.val) + pglob.val) < 2 ^ 46 := by
            have h0z : (0#u64).val = 0 := rfl
            rw [h0z, heh1_u8_v, hph_u8_v, Nat.zero_mul, Nat.zero_add]
            have hle4096 : 2 ^ (13 - (h.val + 1)) ≤ 4096 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 13 - (h.val + 1) ≤ 12)
            exact lt_of_lt_of_le (Nat.add_lt_add_left hpglob_lt _) (by omega)
          rw [t_ht_node_bridge]
          step with BlincsShapeProof.rust_shape_t_ht_node_spec 1#u8 0#u64 eh1_u8 ph_u8 pglob
            (by decide) (by omega) (by omega) (by omega) (by rw [heh1_u8_v, hph_u8_v]; exact hpglob_lt) hq_lt as ⟨ctr, _, hctr⟩
          have hth32 : S.blincs_verifybackendVerifyBackendInst.thash16_in32 p pair ctr ⦃ nd1 =>
              bytesToList nd1 = thash16 (bytesToList p) (bytesToList pair) 32 (u64ToUInt64 ctr) ⦄ :=
            hS.verify_sound.thash16_in32_spec p pair ctr
          step with hth32 as ⟨nd1, hnd1⟩
          have hnd1_spec : bytesToList nd1 = merkleNode lf nh (h.val + 1) pu.val := by
            have heh1_eq : (UScalar.cast .U8 eh1).val = 13 := heh1_u8_v
            have hph_eq : (UScalar.cast .U8 ph).val = h.val + 1 := hph_u8_v
            rw [hnd1, hpair, hleft_spec, hnd, u64ToUInt64_eq_ofNat, hctr, heh1_eq, hph_eq, hpglob_v]
            change thash16 (bytesToList p) (merkleNode lf nh h.val (u.val - 1) ++ merkleNode lf nh h.val u.val) 32
              (UInt64.ofNat (tHtNode 1 0 13 (h.val + 1) (sub_idx.val * 2 ^ (6 - (h.val + 1)) + pu.val))) =
              merkleNode lf nh (h.val + 1) pu.val
            rw [show u.val - 1 = 2 * pu.val by omega, show u.val = 2 * pu.val + 1 by omega]
            rfl
          have hlow1 : local_leaf.val % 2 ^ (h.val + 1) = 2 ^ (h.val + 1) - 1 :=
            merkle_carry_step_mod local_leaf.val h.val hlow hu_odd
          have hpu_div : pu.val = local_leaf.val / 2 ^ (h.val + 1) := by
            rw [hpu_val, hu, Nat.div_div_eq_div_mul, ← Nat.pow_succ]
          by_cases htop : ph = 6#usize
          · simp only [htop, ↓reduceIte]; apply wp_ok; dsimp only
            have hh5 : h.val = 5 := by have : ph.val = 6 := congrArg UScalar.val htop; omega
            have h6v : (6#usize).val = 6 := rfl
            have hpu0 : pu.val = 0 := by rw [hpu_div, hh5]; exact Nat.div_eq_of_lt hleaf
            refine ⟨⟨by omega, ?_⟩, by simp; omega⟩
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact ⟨by rw [h6v, show 6 = h.val + 1 by omega]; exact hpu_div,
              by rw [h6v, show 6 = h.val + 1 by omega]; exact hlow1,
              by rw [h6v, show 6 = h.val + 1 by omega]; exact hnd1_spec,
              fun _ => by rw [hnd1_spec, hh5, hpu0],
              fun k hk1 hk2 => by omega⟩
          · simp only [htop, ↓reduceIte]; apply wp_ok; dsimp only
            have hh_lt6 : ph.val < 6 := by
              have : ph.val ≠ 6 := fun hc => htop (UScalar.eq_of_val_eq hc); omega
            refine ⟨⟨by omega, ?_⟩, by simp; omega⟩
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact ⟨by rw [hph]; exact hpu_div,
              by rw [hph]; exact hlow1,
              by rw [hph]; exact hnd1_spec,
              fun hc => by omega,
              fun k hk1 hk2 => hsl_hi k (by omega) hk2⟩
    · simp only [hlt, ↓reduceIte]; apply wp_ok
      have hh6 : h.val = 6 := by scalar_tac
      cases dn with
      | true =>
        simp only [↓reduceIte] at hstate
        exact ⟨hstate.1, fun heq => by omega⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hstate
        rcases hstate with ⟨_, hlow, _, hsr, _⟩
        have h63 : local_leaf.val = 63 := by rw [hh6] at hlow; omega
        refine ⟨?_, fun _ => ?_⟩
        · intro k hk hodd
          exfalso
          rw [h63] at hodd
          have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by scalar_tac
          rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hodd
        · rw [hsr hh6]
          have hm := merkleNode_sub_eq_htNodeSpec skTree (bytesToList p) 1 0 13 6 sub_idx.val 6 (by decide) 0
          simpa using hm
  · refine ⟨by scalar_tac, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨by simp, by simp [Nat.mod_one], hnode, fun hc => by scalar_tac, fun k _ hk => hslots k hk⟩

private theorem shape_eq_embedded_of_valid_raw (sh : blincs.blincs_verify.shape.Shape)
    (_hvalid : BlincsShapeProof.ShapeValid (toFlagShape sh))
    (hsfb : shapeFromBytes (bytesToList sh.raw) = some (BlincsShapeProof.shapeToSpec (toFlagShape sh)))
    (hraw : bytesToList sh.raw = compactShape4) :
    sh = embeddedShapeVal := by
  rw [hraw, shapeFromBytes_compact, Option.some.injEq] at hsfb
  unfold BlincsShapeProof.shapeToSpec compactShapeSpec toFlagShape at hsfb
  have hr_eq : sh.raw = Array.make 4#usize [37#u8, 13#u8, 0#u8, 8#u8] := by
    have h4 : sh.raw.val.length = 4 := sh.raw.property
    cases hsr : sh.raw with | mk l =>
    have hto : l.toList = [37#u8, 13#u8, 0#u8, 8#u8] := by
      apply List.ext_getElem
      · rw [hsr] at h4; exact h4.trans rfl
      · intro k h1 h2
        have hk : k < 4 := by simpa using h2
        have hget := congrArg (fun x => x[k]?) hraw
        have hl1 : k < (bytesToList sh.raw).length := by simp [bytesToList, sh.raw.property]; exact hk
        have hl2 : k < compactShape4.length := by simp [compactShape4]; exact hk
        rw [List.getElem?_eq_getElem hl1, List.getElem?_eq_getElem hl2, Option.some.injEq] at hget
        simp only [bytesToList, hsr, List.getElem_map] at hget
        have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;>
          · simp only [compactShape4, List.getElem_cons_zero, List.getElem_cons_succ] at hget ⊢
            exact UScalar.eq_of_val_eq (congrArg UInt8.toNat hget)
    cases l with | cons a0 l1 => cases l1 with | cons a1 l2 => cases l2 with | cons a2 l3 => cases l3 with | cons a3 l4 => cases l4 with | nil =>
    simp only [Aeneas.Data.ListN.ListN.toList, List.cons.injEq] at hto
    rcases hto with ⟨rfl, rfl, rfl, rfl, _⟩; rfl
  have hd_eq : sh.d = 2#u8 := by
    have h := congrArg ShapeSpec.d hsfb; exact UScalar.eq_of_val_eq (by simpa using h.symm)
  have htot_eq : sh.total_height = 22#u8 := by
    have h := congrArg ShapeSpec.totalHeight hsfb; exact UScalar.eq_of_val_eq (by simpa using h.symm)
  have hh_eq : sh.heights = Array.make 4#usize [9#u8, 13#u8, 0#u8, 0#u8] := by
    have h := congrArg ShapeSpec.heights hsfb
    cases hsh : sh.heights with | mk l =>
    cases l with | cons a0 l1 => cases l1 with | cons a1 l2 => cases l2 with | cons a2 l3 => cases l3 with | cons a3 l4 => cases l4 with | nil =>
    simp only [hsh] at h
    change [9, 13, 0, 0] = [a0.val, a1.val, a2.val, a3.val] at h
    simp only [List.cons.injEq] at h
    rcases h with ⟨h0, h1, h2, h3, _⟩
    have ha0 : a0 = 9#u8 := UScalar.eq_of_val_eq h0.symm
    have ha1 : a1 = 13#u8 := UScalar.eq_of_val_eq h1.symm
    have ha2 : a2 = 0#u8 := UScalar.eq_of_val_eq h2.symm
    have ha3 : a3 = 0#u8 := UScalar.eq_of_val_eq h3.symm
    subst ha0; subst ha1; subst ha2; subst ha3; rfl
  cases sh
  unfold embeddedShapeVal
  simp only at hr_eq hd_eq htot_eq hh_eq
  subst hr_eq; subst hd_eq; subst htot_eq; subst hh_eq; rfl

theorem rust_compact_from_derived_with_spec {T : Type _}
    (S : blincs.backend.SignBackend T) (hS : SignBackendSound S)
    (entropy : List UInt8) (sk : blincs.params.SecretKey)
    (hcs : bytesToList sk.core_secret = compactShape4 ++ entropy)
    (hsh : sk.shape = embeddedShapeVal)
    (hp : bytesToList sk.p = derivePSpec entropy compactShape4)
    (htree : bytesToList sk.sk_tree = deriveSkTreeSpec entropy compactShape4)
    (hprf : bytesToList sk.sk_prf = deriveSkPrfSpec entropy compactShape4) :
    blincs.compact.CompactSigningKey.from_derived_with S sk ⦃ csk => CompactKeyValid entropy csk ⦄ := by
  unfold blincs.compact.CompactSigningKey.from_derived_with
    blincs.params.SecretKey.public_seed
    blincs.blincs_verify.shape.Shape.to_bytes
  have hmax := usize_max_ge
  have hnb := usize_numBits_ge32
  have h256 : (256#usize).val = 256 := rfl
  have hmin : blincs.params.COMPACT_CACHE_MIN_H = 6#usize := by
    unfold blincs.params.COMPACT_CACHE_MIN_H blincs.params.MIN_CACHE_CUT_H; rfl
  have hraw : bytesToList embeddedShapeVal.raw = compactShape4 := by
    unfold embeddedShapeVal compactShape4 bytesToList; decide
  have hloop :
      blincs.compact.CompactSigningKey.from_derived_with_loop0 S sk sk.p
        (Array.repeat 256#usize (Array.repeat 16#usize 0#u8)) 0#usize ⦃ ca1 =>
          bytesToList (ca1.val[0]'(by rw [ca1.property]; decide)) = List.replicate 16 0 ∧
          ∀ slot (hs : slot < 128),
            bytesToList (ca1.val[128 + slot]'(by rw [ca1.property]; omega)) =
              htNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) 1 0 13 6 slot ⦄ := by
    unfold blincs.compact.CompactSigningKey.from_derived_with_loop0
    apply loop.spec_decr_nat
      (inv := fun s => ∃ (hs : s.2.val ≤ 128),
        bytesToList (s.1.val[0]'(by rw [s.1.property]; decide)) = List.replicate 16 0 ∧
        ∀ slot (hsl : slot < s.2.val),
          bytesToList (s.1.val[128 + slot]'(by rw [s.1.property]; omega)) =
            htNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) 1 0 13 6 slot)
      (measure := fun s => 128 - s.2.val)
    · intro ⟨ca, sub_idx⟩ ⟨hs, hca0, hinv⟩
      dsimp only at hs hca0 hinv
      unfold blincs.compact.CompactSigningKey.from_derived_with_loop0.body
      step with compact_cache_roots_spec as ⟨lim, hlim⟩
      by_cases hlt : sub_idx < lim
      · simp only [hlt, ↓reduceIte, hmin]
        have hsub : sub_idx.val < 128 := by have : sub_idx.val < lim.val := hlt; omega
        step as ⟨base_leaf, hbase_leaf, _⟩
        have hbl_v : base_leaf.val = sub_idx.val * 64 := by
          have h1 : base_leaf.val = (sub_idx.val <<< 6) % Usize.size := hbase_leaf
          rw [Nat.shiftLeft_eq] at h1
          have hlt_u : sub_idx.val * 2 ^ 6 < Usize.size := by scalar_tac
          rw [h1, Nat.mod_eq_of_lt hlt_u]; rfl
        have hinner :
            blincs.compact.CompactSigningKey.from_derived_with_loop0_loop0 S sk sk.p sub_idx
              (Array.repeat 6#usize (Array.repeat 16#usize 0#u8))
              (Array.repeat 16#usize 0#u8) base_leaf 0#usize ⦃ sr =>
                bytesToList sr = htNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) 1 0 13 6 sub_idx.val ⦄ := by
          unfold blincs.compact.CompactSigningKey.from_derived_with_loop0_loop0
          apply loop.spec_decr_nat
            (inv := fun q => ∃ (hl : q.2.2.val ≤ 64),
              MerkleStackInv (subLeafFn (bytesToList sk.sk_tree) (bytesToList sk.p) 1 0 13 6 sub_idx.val)
                (subNodeHash (bytesToList sk.p) 1 0 13 6 sub_idx.val) 6#usize q.2.2.val q.1 ∧
              (q.2.2.val = 64 →
                bytesToList q.2.1 = htNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) 1 0 13 6 sub_idx.val))
            (measure := fun q => 64 - q.2.2.val)
          · intro ⟨sl, sr, loc⟩ ⟨hloc, hsl, hsr⟩
            dsimp only at hloc hsl hsr
            unfold blincs.compact.CompactSigningKey.from_derived_with_loop0_loop0.body
            step with compact_cache_sub_leaves_spec as ⟨slim, hslim⟩
            by_cases hltl : loc < slim
            · simp only [hltl, Std.lift, bind_ok, ↓reduceIte]
              have hloc_lt : loc.val < 64 := by have : loc.val < slim.val := hltl; omega
              step as ⟨pos_u, hpos_u⟩
              let pos64 : Std.U64 := UScalar.cast .U64 pos_u
              have hp64_v : pos64.val = sub_idx.val * 64 + loc.val := by
                rw [ucast_u64_val pos_u (by omega), hpos_u, hbl_v]
              step with rust_wots_pk_single_with_spec S hS sk 1#u8 pos64 (by decide) (by omega) as ⟨wpk, hwpk⟩
              have hwpk' : bytesToList wpk =
                  subLeafFn (bytesToList sk.sk_tree) (bytesToList sk.p) 1 0 13 6 sub_idx.val loc.val := by
                unfold subLeafFn; simp only [Nat.zero_mul, Nat.zero_add]; rw [hwpk, hp64_v]; rfl
              step with rust_merkle_push_subroot_spec S hS (bytesToList sk.sk_tree) sk.p sub_idx loc wpk sl sr
                hsub hloc_lt hwpk' hsl as ⟨sl1, sr1, hsl1, hsr1⟩
              step as ⟨loc1, hloc1⟩
              exact ⟨⟨by omega, by rw [hloc1]; exact hsl1, fun h64 => hsr1 (by omega)⟩, by omega⟩
            · simp only [hltl, ↓reduceIte]; apply wp_ok
              have h64 : loc.val = 64 := by have : ¬ (loc.val < slim.val) := hltl; omega
              exact hsr h64
          · exact ⟨by scalar_tac, fun _ _ hodd => by simp at hodd, fun hc => by scalar_tac⟩
        step with hinner as ⟨sr1, hsr1⟩
        step as ⟨dst, hdst⟩
        step as ⟨ca1, hca1⟩
        step as ⟨sub1, hsub1⟩
        refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
        · rw [hca1]; simp only [Array.set_val_eq, List.getElem_set_ne (by omega : dst.val ≠ 0)]; exact hca0
        · intro s hsl
          by_cases hss : s = sub_idx.val
          · subst hss
            rw [hca1]; simp only [Array.set_val_eq, show 128 + sub_idx.val = dst.val by omega, List.getElem_set_self, hsr1]
          · rw [hca1]; simp only [Array.set_val_eq, List.getElem_set_ne (by omega : dst.val ≠ 128 + s)]
            exact hinv s (by omega)
      · simp only [hlt, ↓reduceIte]; apply wp_ok
        have h128 : sub_idx.val = 128 := by have : ¬ (sub_idx.val < lim.val) := hlt; omega
        exact ⟨hca0, fun s hsl => hinv s (by omega)⟩
    · refine ⟨by scalar_tac, ?_, fun _ hs => by scalar_tac⟩
      rw [array_repeat_getElem (n := 256#usize) (Array.repeat 16#usize 0#u8) 0 (by decide)]
      apply List.ext_getElem
      · simp [bytesToList]
      · intro k hk1 _
        have hk16 : k < 16 := by simp [bytesToList] at hk1; exact hk1
        simp only [bytesToList, List.getElem_map, List.getElem_replicate]
        rw [array_repeat_getElem (n := 16#usize) 0#u8 k hk16]; rfl
  step with hloop as ⟨cache1, hcache1_0, hcache1⟩
  step with rust_fill_upper_cache_with_spec S hS sk.p cache1
    (htNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) 1 0 13 6) hcache1_0 hcache1
    as ⟨cache2, hcache2_0, hcache2⟩
  step as ⟨root, hroot⟩
  step with rust_shape_embedded_spec as ⟨emb_s, hemb_s⟩
  subst hemb_s
  rw [compute_vk_with_bridge]
  step with BlincsEndToEndProof.rust_compute_vk_with_spec (toFlagBackend S.blincs_verifybackendVerifyBackendInst) hS.verify_sound
    sk.p root embeddedShapeVal.raw as ⟨vk, hvk⟩
  have hroot_eq : bytesToList root = htNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) 1 0 13 13 0 := by
    rw [hroot]
    have hc13 := hcache2 13 0 (by decide) (by decide) (by decide)
    simp only [show 2 ^ (13 - 13) + 0 = 1 by decide, show 13 - 6 = 7 by decide] at hc13
    rw [hc13, upperMerkleNode_htNodeSpec _ _ 7 (by decide) 0 (by decide)]
  refine ⟨hcs, hsh, hp, htree, hprf, ?_, hcache2_0, ?_⟩
  · rw [hvk, hroot_eq, hraw, hp, htree]; rfl
  · intro h u hh1 hh2 hu
    rw [hcache2 h u hh1 hh2 hu,
        upperMerkleNode_htNodeSpec _ _ (h - 6) (by omega) u (by simpa [show 7 - (h - 6) = 13 - h by omega] using hu),
        show 6 + (h - 6) = h by omega, hp, htree]

theorem rust_compact_from_core_secret_with_spec {T : Type _}
    (S : blincs.backend.SignBackend T) (hS : SignBackendSound S)
    (core_secret : Array Std.U8 36#usize) :
    blincs.compact.CompactSigningKey.from_core_secret_with S core_secret ⦃ res =>
      match res with
      | .Ok csk =>
        (bytesToList core_secret).take 4 = compactShape4 ∧
        CompactKeyValid ((bytesToList core_secret).drop 4) csk
      | .Err (.InvalidShape _) => shapeFromBytes ((bytesToList core_secret).take 4) = none
      | .Err (.UnsupportedShape _) =>
        shapeFromBytes ((bytesToList core_secret).take 4) ≠ none ∧
        (bytesToList core_secret).take 4 ≠ compactShape4 ⦄ := by
  unfold blincs.compact.CompactSigningKey.from_core_secret_with blincs.params.SecretKey.impl.shape
  step with rust_secret_key_derive_with_spec S hS core_secret as ⟨r, hrok, hrerr⟩
  cases r with
  | Err e =>
    rcases hrerr e rfl with ⟨⟨is_e, his_e⟩, hnone⟩
    subst his_e
    apply wp_ok; exact hnone
  | Ok sk =>
    rcases hrok sk rfl with ⟨hcs, hvalid, hsfb, hraw, hp, htree, hprf⟩
    step with rust_shape_is_embedded_spec sk.shape as ⟨b, hb⟩
    cases b with
    | true =>
      simp only [↓reduceIte]
      have hraw_emb : bytesToList sk.shape.raw = compactShape4 := hb.mp rfl
      have htake : (bytesToList core_secret).take 4 = compactShape4 := by rw [← hraw, hraw_emb]
      have hsh_emb : sk.shape = embeddedShapeVal :=
        shape_eq_embedded_of_valid_raw sk.shape hvalid (by rw [hraw]; exact hsfb) hraw_emb
      have hcs_eq : bytesToList sk.core_secret = compactShape4 ++ (bytesToList core_secret).drop 4 := by
        rw [hcs, ← htake, List.take_append_drop]
      rw [htake] at hp htree hprf
      step with rust_compact_from_derived_with_spec S hS ((bytesToList core_secret).drop 4) sk
        hcs_eq hsh_emb hp htree hprf as ⟨csk, hcsk⟩
      exact ⟨htake, hcsk⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]; apply wp_ok
      have hne : bytesToList sk.shape.raw ≠ compactShape4 := fun heq => by
        have := hb.mpr heq; cases this
      exact ⟨(by rw [hsfb]; intro h; cases h), (by rw [← hraw]; exact hne)⟩

theorem rust_compact_from_core_secret_spec [hs : Blake3CoreSignHost]
    (hCore : Blake3CoreSignSound)
    (core_secret : Array Std.U8 36#usize) :
    blincs.compact.CompactSigningKey.from_core_secret core_secret ⦃ res =>
      match res with
      | .Ok csk =>
        (bytesToList core_secret).take 4 = compactShape4 ∧
        CompactKeyValid ((bytesToList core_secret).drop 4) csk
      | .Err (.InvalidShape _) => shapeFromBytes ((bytesToList core_secret).take 4) = none
      | .Err (.UnsupportedShape _) =>
        shapeFromBytes ((bytesToList core_secret).take 4) ≠ none ∧
        (bytesToList core_secret).take 4 ≠ compactShape4 ⦄ := by
  unfold blincs.compact.CompactSigningKey.from_core_secret
  exact rust_compact_from_core_secret_with_spec _ (rust_servil_sign_backend_sound hCore) core_secret

theorem rust_compact_from_embedded_entropy_with_spec {T : Type _}
    (S : blincs.backend.SignBackend T) (hS : SignBackendSound S)
    (entropy : Array Std.U8 32#usize) :
    blincs.compact.CompactSigningKey.from_embedded_entropy_with S entropy ⦃ csk =>
      CompactKeyValid (bytesToList entropy) csk ⦄ := by
  unfold blincs.compact.CompactSigningKey.from_embedded_entropy_with
  step with rust_shape_embedded_spec as ⟨emb_s, hemb_s⟩
  subst hemb_s
  step with rust_secret_key_from_parts_with_spec S hS embeddedShapeVal entropy
    as ⟨sk, hcs, hsh, hp, htree, hprf⟩
  have hraw : bytesToList embeddedShapeVal.raw = compactShape4 := by
    unfold embeddedShapeVal compactShape4 bytesToList; decide
  rw [hraw] at hcs hp htree hprf
  exact rust_compact_from_derived_with_spec S hS (bytesToList entropy) sk hcs hsh hp htree hprf

theorem rust_compact_from_embedded_entropy_spec [hs : Blake3CoreSignHost]
    (hCore : Blake3CoreSignSound)
    (entropy : Array Std.U8 32#usize) :
    blincs.compact.CompactSigningKey.from_embedded_entropy entropy ⦃ csk =>
      CompactKeyValid (bytesToList entropy) csk ⦄ := by
  unfold blincs.compact.CompactSigningKey.from_embedded_entropy
  exact rust_compact_from_embedded_entropy_with_spec _ (rust_servil_sign_backend_sound hCore) entropy

/-! ### 3. `verifying_key`, `cache_bytes`, and C1 Cache Load Gate `from_core_secret_and_cache_with` -/

theorem rust_compact_verifying_key_spec (csk : blincs.compact.CompactSigningKey) :
    blincs.compact.CompactSigningKey.verifying_key csk ⦃ vk => vk = csk.vk ⦄ := by
  unfold blincs.compact.CompactSigningKey.verifying_key blincs.blincs_verify.VerifyingKey.from_bytes
  apply wp_ok; rfl

theorem rust_compact_cache_bytes_spec (csk : blincs.compact.CompactSigningKey) :
    blincs.compact.CompactSigningKey.cache_bytes csk ⦃ raw =>
      ∀ slot (hs : slot < 128) k (hk : k < 16),
        raw.val[slot * 16 + k]'(by have hp : raw.val.length = 2048 := raw.property; omega) =
          (csk.cache.val[128 + slot]'(by have hp : csk.cache.val.length = 256 := csk.cache.property; omega)).val[k]'(by
            have hp : (csk.cache.val[128 + slot]'(by have hp : csk.cache.val.length = 256 := csk.cache.property; omega)).val.length = 16 :=
              (csk.cache.val[128 + slot]'(by have hp : csk.cache.val.length = 256 := csk.cache.property; omega)).property
            omega) ⦄ := by
  unfold blincs.compact.CompactSigningKey.cache_bytes blincs.compact.CompactSigningKey.cache_bytes_loop
  have hmax := usize_max_ge
  have hN : blincs.blincs_verify.shape.N = 16#usize := by unfold blincs.blincs_verify.shape.N; rfl
  apply loop.spec_decr_nat
    (inv := fun s => ∃ (hs : s.2.val ≤ 128),
      ∀ slot (hsl : slot < s.2.val) k (hk : k < 16),
        s.1.val[slot * 16 + k]'(by have hp : s.1.val.length = 2048 := s.1.property; omega) =
          (csk.cache.val[128 + slot]'(by have hp : csk.cache.val.length = 256 := csk.cache.property; omega)).val[k]'(by
            have hp : (csk.cache.val[128 + slot]'(by have hp : csk.cache.val.length = 256 := csk.cache.property; omega)).val.length = 16 :=
              (csk.cache.val[128 + slot]'(by have hp : csk.cache.val.length = 256 := csk.cache.property; omega)).property
            omega))
    (measure := fun s => 128 - s.2.val)
  · intro ⟨cur, slot⟩ ⟨hs, hinv⟩
    dsimp only at hs hinv
    unfold blincs.compact.CompactSigningKey.cache_bytes_loop.body
    step with compact_cache_roots_spec as ⟨lim, hlim⟩
    by_cases hlt : slot < lim
    · simp only [hlt, ↓reduceIte, hN]; have hsv : slot.val < 128 := by have : slot.val < lim.val := hlt; omega
      step as ⟨sl, back, hsl_val, hback⟩
      step as ⟨off, hoff⟩
      step as ⟨idx, hidx⟩
      step as ⟨nd, hnd⟩
      have hcur_len : cur.val.length = 2048 := cur.property
      have hbound : off.val + 16 ≤ sl.val.length := by rw [hsl_val, hcur_len]; omega
      step with rust_write_node16_spec sl off nd hbound as ⟨sl1, hlen1, hwr1, hfr1⟩
      step as ⟨slot1, hslot1⟩
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      intro s hs_lt k hk
      have hback_val : (back sl1).val = sl1.val := by
        rw [hback]; exact Array.from_slice_val cur sl1 (by rw [hlen1, hsl_val, cur.property])
      by_cases hss : s = slot.val
      · subst hss
        have h1 := hwr1 k hk
        simp only [hback_val, show slot.val * 16 + k = off.val + k by omega, h1, hnd, show idx.val = 128 + slot.val by omega]
      · have hdisj : s * 16 + k < off.val ∨ off.val + 16 ≤ s * 16 + k := by
          by_cases hlt' : s < slot.val <;> omega
        have h1 := hfr1 (s * 16 + k) (by rw [hsl_val, hcur_len]; omega) hdisj
        simp only [hback_val, h1, hsl_val]
        exact hinv s (by omega) k hk
    · simp only [hlt, ↓reduceIte]; apply wp_ok
      have h128 : slot.val = 128 := by have : ¬ (slot.val < lim.val) := hlt; omega
      intro s hs_lt k hk; exact hinv s (by omega) k hk
  · exact ⟨by scalar_tac, fun _ hs => by scalar_tac⟩

/-- Pure mathematical upper-tree Merkle node rebuilt bottom-up from the 128 `h = 6`
    frontier roots in a 2 KiB (`2,048`-byte) `CompactSigningKey` cache (`k = h - 6 ∈ 0..=7`). -/
def frontierMerkleNode (P cb : List UInt8) : Nat → Nat → List UInt8 :=
  upperMerkleNode P (fun u => (cb.drop (u * 16)).take 16)

/-- Exact soundness & completeness of `CompactSigningKey::from_core_secret_and_cache_with`:
    accepts `(core_secret, vk, cache_bytes)` (`2 KiB` frontier) **iff** `core_secret[0..4]`
    is `Shape::EMBEDDED` (`[9, 13]`) AND rebuilding all 127 upper internal nodes (`h = 7..=13`)
    from the 128 `h = 6` frontier roots yields `vkCommit24 P root compactShape4 = vk`. -/
theorem rust_compact_from_core_secret_and_cache_with_spec {T : Type _}
    (S : blincs.backend.SignBackend T) (hS : SignBackendSound S)
    (core_secret : Array Std.U8 36#usize) (vk : blincs.blincs_verify.VerifyingKey)
    (cache_bytes : Array Std.U8 2048#usize) :
    blincs.compact.CompactSigningKey.from_core_secret_and_cache_with S core_secret vk cache_bytes ⦃ res =>
      let entropy := (bytesToList core_secret).drop 4
      let P := derivePSpec entropy compactShape4
      let rebuiltRoot := frontierMerkleNode P (bytesToList cache_bytes) 7 0
      let expectedVk := vkCommit24 P rebuiltRoot compactShape4
      match res with
      | .Ok csk =>
        (bytesToList core_secret).take 4 = compactShape4 ∧
        expectedVk = bytesToList vk ∧
        csk.sk.core_secret = core_secret ∧
        csk.sk.shape = embeddedShapeVal ∧
        bytesToList csk.sk.p = P ∧
        bytesToList csk.sk.sk_tree = deriveSkTreeSpec entropy compactShape4 ∧
        bytesToList csk.sk.sk_prf = deriveSkPrfSpec entropy compactShape4 ∧
        bytesToList csk.vk = bytesToList vk ∧
        bytesToList (csk.cache.val[0]'(by rw [csk.cache.property]; decide)) = List.replicate 16 0 ∧
        (∀ h u (hh1 : 6 ≤ h) (hh2 : h ≤ 13) (hu : u < 2 ^ (13 - h)),
          bytesToList (csk.cache.val[2 ^ (13 - h) + u]'(by
            have hp : csk.cache.val.length = 256 := csk.cache.property
            have hpow : 2 ^ (13 - h) ≤ 128 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 13 - h ≤ 7)
            omega)) = frontierMerkleNode P (bytesToList cache_bytes) (h - 6) u)
      | .Err () =>
        ¬ ((bytesToList core_secret).take 4 = compactShape4 ∧ expectedVk = bytesToList vk) ⦄ := by
  unfold blincs.compact.CompactSigningKey.from_core_secret_and_cache_with
    blincs.params.SecretKey.impl.shape
    blincs.params.SecretKey.public_seed
    blincs.blincs_verify.shape.Shape.to_bytes
    blincs.blincs_verify.VerifyingKey.as_bytes
  have hmax := usize_max_ge
  have hnb := usize_numBits_ge32
  have h256 : (256#usize).val = 256 := rfl
  have hN : blincs.blincs_verify.shape.N = 16#usize := by unfold blincs.blincs_verify.shape.N; rfl
  have hcb_len : cache_bytes.val.length = 2048 := cache_bytes.property
  step with rust_secret_key_derive_with_spec S hS core_secret as ⟨r, hrok, hrerr⟩
  cases r with
  | Err e =>
    apply wp_ok
    have hnone := (hrerr e rfl).2
    intro ⟨htake, _⟩
    rw [htake, shapeFromBytes_compact] at hnone; cases hnone
  | Ok sk =>
    rcases hrok sk rfl with ⟨hsk_cs, hvalid, hsfb, hsk_raw, hsk_p, hsk_tree, hsk_prf⟩
    step with rust_shape_is_embedded_spec sk.shape as ⟨b_emb, hb_emb⟩
    cases b_emb with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]; apply wp_ok
      intro ⟨htake, _⟩
      have hraw_emb : bytesToList sk.shape.raw = compactShape4 := by rw [hsk_raw, htake]
      have := hb_emb.mpr hraw_emb; cases this
    | true =>
      simp only [↓reduceIte]
      have hraw_emb : bytesToList sk.shape.raw = compactShape4 := hb_emb.mp rfl
      have htake : (bytesToList core_secret).take 4 = compactShape4 := by rw [← hsk_raw, hraw_emb]
      have hsh_emb : sk.shape = embeddedShapeVal :=
        shape_eq_embedded_of_valid_raw sk.shape hvalid (by rw [hsk_raw]; exact hsfb) hraw_emb
      rw [htake] at hsk_p hsk_tree hsk_prf
      have hraw : bytesToList embeddedShapeVal.raw = compactShape4 := by
        unfold embeddedShapeVal compactShape4 bytesToList; decide
      have hloop0 :
          blincs.compact.CompactSigningKey.from_core_secret_and_cache_with_loop0 cache_bytes
            (Array.repeat 256#usize (Array.repeat 16#usize 0#u8)) 0#usize ⦃ ca =>
              bytesToList (ca.val[0]'(by rw [ca.property]; decide)) = List.replicate 16 0 ∧
              ∀ slot (hs : slot < 128),
                bytesToList (ca.val[128 + slot]'(by rw [ca.property]; omega)) =
                  ((bytesToList cache_bytes).drop (slot * 16)).take 16 ⦄ := by
        unfold blincs.compact.CompactSigningKey.from_core_secret_and_cache_with_loop0
        apply loop.spec_decr_nat
          (inv := fun s => ∃ (hs : s.2.val ≤ 128),
            bytesToList (s.1.val[0]'(by rw [s.1.property]; decide)) = List.replicate 16 0 ∧
            ∀ slot (hsl : slot < s.2.val),
              bytesToList (s.1.val[128 + slot]'(by rw [s.1.property]; omega)) =
                ((bytesToList cache_bytes).drop (slot * 16)).take 16)
          (measure := fun s => 128 - s.2.val)
        · intro ⟨ca, slot⟩ ⟨hs, hca0, hinv⟩
          dsimp only at hs hca0 hinv
          unfold blincs.compact.CompactSigningKey.from_core_secret_and_cache_with_loop0.body
          step with compact_cache_roots_spec as ⟨lim, hlim⟩
          by_cases hlt : slot < lim
          · simp only [hlt, ↓reduceIte, hN]; have hsv : slot.val < 128 := by have : slot.val < lim.val := hlt; omega
            step as ⟨base, hbase⟩
            step as ⟨dst, hdst⟩
            have hdst_v : dst.val = 128 + slot.val := by omega
            have hinner :
                blincs.compact.CompactSigningKey.from_core_secret_and_cache_with_loop0_loop0 cache_bytes ca base dst 0#usize ⦃ ca1 =>
                  bytesToList (ca1.val[0]'(by rw [ca1.property]; decide)) = List.replicate 16 0 ∧
                  bytesToList (ca1.val[128 + slot.val]'(by rw [ca1.property]; omega)) =
                    ((bytesToList cache_bytes).drop (slot.val * 16)).take 16 ∧
                  ∀ s (hsl : s < slot.val),
                    bytesToList (ca1.val[128 + s]'(by rw [ca1.property]; omega)) =
                      ((bytesToList cache_bytes).drop (s * 16)).take 16 ⦄ := by
              unfold blincs.compact.CompactSigningKey.from_core_secret_and_cache_with_loop0_loop0
              apply loop.spec_decr_nat
                (inv := fun r => ∃ (hk : r.2.val ≤ 16),
                  bytesToList (r.1.val[0]'(by rw [r.1.property]; decide)) = List.replicate 16 0 ∧
                  (∀ k (hklt : k < r.2.val),
                    (r.1.val[128 + slot.val]'(by rw [r.1.property]; omega)).val[k]'(by
                      have hp : (r.1.val[128 + slot.val]'(by rw [r.1.property]; omega)).val.length = 16 :=
                        (r.1.val[128 + slot.val]'(by rw [r.1.property]; omega)).property
                      omega) =
                    cache_bytes.val[slot.val * 16 + k]'(by omega)) ∧
                  ∀ s (hsl : s < slot.val),
                    bytesToList (r.1.val[128 + s]'(by rw [r.1.property]; omega)) =
                      ((bytesToList cache_bytes).drop (s * 16)).take 16)
                (measure := fun r => 16 - r.2.val)
              · intro ⟨c1, k⟩ ⟨hk, hc0, hc_cur, hc_prev⟩
                dsimp only at hk hc0 hc_cur hc_prev
                unfold blincs.compact.CompactSigningKey.from_core_secret_and_cache_with_loop0_loop0.body
                rw [hN]
                by_cases hltk : k < 16#usize
                · simp only [hltk, ↓reduceIte]; have hkv : k.val < 16 := hltk
                  step as ⟨idx, hidx⟩
                  step as ⟨b, hb⟩
                  step as ⟨row, rback, hrow, hrback⟩
                  step as ⟨row1, hrow1⟩
                  step as ⟨k1, hk1⟩
                  refine ⟨⟨by omega, ?_, ?_, ?_⟩, by omega⟩
                  · rw [hrback]; simp only [Array.set_val_eq, List.getElem_set_ne (by omega : dst.val ≠ 0)]; exact hc0
                  · intro j hj
                    rw [hrback]
                    simp only [Array.set_val_eq, show 128 + slot.val = dst.val by omega, List.getElem_set_self, hrow1]
                    by_cases hjk : j = k.val
                    · subst hjk; simp only [List.getElem_set_self, hb, show idx.val = slot.val * 16 + k.val by omega]
                    · simp only [List.getElem_set_ne (Ne.symm hjk), hrow]
                      have hdst_eq : dst.val = 128 + slot.val := by omega
                      simpa only [hdst_eq] using hc_cur j (by omega)
                  · intro s hsl
                    rw [hrback]; simp only [Array.set_val_eq, List.getElem_set_ne (by omega : dst.val ≠ 128 + s)]
                    exact hc_prev s hsl
                · simp only [hltk, ↓reduceIte]; apply wp_ok
                  have hk16 : k.val = 16 := by scalar_tac
                  refine ⟨hc0, ?_, hc_prev⟩
                  apply List.ext_getElem
                  · simp [bytesToList, (c1.val[128 + slot.val]'(by rw [c1.property]; omega)).property, hcb_len]; omega
                  · intro j h1 h2
                    have hj : j < 16 := by simp [bytesToList, (c1.val[128 + slot.val]'(by rw [c1.property]; omega)).property] at h1; exact h1
                    simp only [bytesToList, List.getElem_map, List.getElem_take, List.getElem_drop]
                    exact congrArg u8ToUInt8 (hc_cur j (by omega))
              · exact ⟨by scalar_tac, hca0, fun _ hk => by scalar_tac, hinv⟩
            step with hinner as ⟨ca1, hca1_0, hca1_cur, hca1_prev⟩
            step as ⟨slot1, hslot1⟩
            refine ⟨⟨by omega, hca1_0, ?_⟩, by omega⟩
            intro s hsl
            by_cases hss : s = slot.val
            · subst hss; exact hca1_cur
            · exact hca1_prev s (by omega)
          · simp only [hlt, ↓reduceIte]; apply wp_ok
            have h128 : slot.val = 128 := by have : ¬ (slot.val < lim.val) := hlt; omega
            exact ⟨hca0, fun s hsl => hinv s (by omega)⟩
        · refine ⟨by scalar_tac, ?_, fun _ hs => by scalar_tac⟩
          rw [array_repeat_getElem (n := 256#usize) (Array.repeat 16#usize 0#u8) 0 (by decide)]
          apply List.ext_getElem
          · simp [bytesToList]
          · intro k hk1 _
            have hk16 : k < 16 := by simp [bytesToList] at hk1; exact hk1
            simp only [bytesToList, List.getElem_map, List.getElem_replicate]
            rw [array_repeat_getElem (n := 16#usize) 0#u8 k hk16]; rfl
      step with hloop0 as ⟨cache1, hcache1_0, hcache1⟩
      step with rust_fill_upper_cache_with_spec S hS sk.p cache1
        (fun u => ((bytesToList cache_bytes).drop (u * 16)).take 16) hcache1_0 hcache1
        as ⟨cache2, hcache2_0, hcache2⟩
      have hcache2' : ∀ h u (hh1 : 6 ≤ h) (hh2 : h ≤ 13) (hu : u < 2 ^ (13 - h)),
          bytesToList (cache2.val[2 ^ (13 - h) + u]'(by
            have hp : cache2.val.length = 256 := cache2.property
            have : 2 ^ (13 - h) ≤ 128 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 13 - h ≤ 7)
            omega)) = frontierMerkleNode (derivePSpec ((bytesToList core_secret).drop 4) compactShape4) (bytesToList cache_bytes) (h - 6) u := by
        intro h u hh1 hh2 hu
        rw [hcache2 h u hh1 hh2 hu, hsk_p]; rfl
      step as ⟨root, hroot⟩
      step with rust_shape_embedded_spec as ⟨emb_s, hemb_s⟩
      subst hemb_s
      rw [compute_vk_with_bridge]
      step with BlincsEndToEndProof.rust_compute_vk_with_spec (toFlagBackend S.blincs_verifybackendVerifyBackendInst) hS.verify_sound
        sk.p root embeddedShapeVal.raw as ⟨dvk, hdvk⟩
      have hroot_eq : bytesToList root =
          frontierMerkleNode (derivePSpec ((bytesToList core_secret).drop 4) compactShape4) (bytesToList cache_bytes) 7 0 := by
        rw [hroot]
        simpa using hcache2' 13 0 (by decide) (by decide) (by decide)
      have hdvk_eq : bytesToList dvk = vkCommit24 (derivePSpec ((bytesToList core_secret).drop 4) compactShape4)
          (frontierMerkleNode (derivePSpec ((bytesToList core_secret).drop 4) compactShape4) (bytesToList cache_bytes) 7 0) compactShape4 := by
        rw [hdvk, hsk_p, hroot_eq, hraw]
      have hct : S.blincs_verifybackendVerifyBackendInst.ct_eq_24 dvk vk ⦃ b => b = (bytesToList dvk == bytesToList vk) ⦄ :=
        hS.verify_sound.ct_eq_24_spec dvk vk
      step with hct as ⟨b, hb⟩
      by_cases heq : bytesToList dvk = bytesToList vk
      · have hb1 : b = true := by rw [hb, beq_iff_eq]; exact heq
        simp only [hb1, ↓reduceIte]; apply wp_ok
        exact ⟨htake, by rw [← hdvk_eq]; exact heq, hsk_cs, hsh_emb, hsk_p, hsk_tree, hsk_prf, heq, hcache2_0, hcache2'⟩
      · have hb0 : b = false := by rw [hb]; exact beq_false_of_ne heq
        simp only [hb0, Bool.false_eq_true, ↓reduceIte]; apply wp_ok
        intro ⟨_, hvk⟩; rw [← hdvk_eq] at hvk; exact heq hvk

theorem rust_compact_from_core_secret_and_cache_spec [hs : Blake3CoreSignHost]
    (hCore : Blake3CoreSignSound)
    (core_secret : Array Std.U8 36#usize)
    (vk : blincs.blincs_verify.VerifyingKey) (cache_bytes : Array Std.U8 2048#usize) :
    blincs.compact.CompactSigningKey.from_core_secret_and_cache core_secret vk cache_bytes ⦃ res =>
      let entropy := (bytesToList core_secret).drop 4
      let P := derivePSpec entropy compactShape4
      let expectedVk := vkCommit24 P (frontierMerkleNode P (bytesToList cache_bytes) 7 0) compactShape4
      match res with
      | .Ok csk =>
        (bytesToList core_secret).take 4 = compactShape4 ∧ expectedVk = bytesToList vk ∧ bytesToList csk.vk = bytesToList vk
      | .Err () =>
        ¬ ((bytesToList core_secret).take 4 = compactShape4 ∧ expectedVk = bytesToList vk) ⦄ := by
  unfold blincs.compact.CompactSigningKey.from_core_secret_and_cache
  exact WP.spec_mono (rust_compact_from_core_secret_and_cache_with_spec _ (rust_servil_sign_backend_sound hCore) core_secret vk cache_bytes)
    (fun res hres => by cases res with | Ok csk => exact ⟨hres.1, hres.2.1, hres.2.2.2.2.2.2.2.1⟩ | Err u => cases u; exact hres)

/-- Exact round-trip: `from_embedded_entropy_with` -> `verifying_key` + `cache_bytes` (`2 KiB`)
    -> `from_core_secret_and_cache_with` unconditionally accepts and reconstructs a
    `CompactKeyValid` Official Embedded `[9, 13]` signing key. -/
theorem rust_compact_cache_roundtrip_spec {T : Type _}
    (S : blincs.backend.SignBackend T) (hS : SignBackendSound S)
    (entropy : Array Std.U8 32#usize) :
    (do
      let csk ← blincs.compact.CompactSigningKey.from_embedded_entropy_with S entropy
      let vk ← blincs.compact.CompactSigningKey.verifying_key csk
      let cb ← blincs.compact.CompactSigningKey.cache_bytes csk
      blincs.compact.CompactSigningKey.from_core_secret_and_cache_with S csk.sk.core_secret vk cb) ⦃ res =>
      ∃ csk', res = .Ok csk' ∧ CompactKeyValid (bytesToList entropy) csk' ⦄ := by
  step with rust_compact_from_embedded_entropy_with_spec S hS entropy as ⟨csk, hcsk⟩
  step with rust_compact_verifying_key_spec csk as ⟨vk, hvk⟩
  step with rust_compact_cache_bytes_spec csk as ⟨cb, hcb⟩
  step with rust_compact_from_core_secret_and_cache_with_spec S hS csk.sk.core_secret vk cb as ⟨res, hres⟩
  have htake : (bytesToList csk.sk.core_secret).take 4 = compactShape4 := by
    rw [hcsk.1, List.take_left' (by decide)]
  have hdrop : (bytesToList csk.sk.core_secret).drop 4 = bytesToList entropy := by
    rw [hcsk.1, List.drop_left' (by decide)]
  have h256 : (256#usize).val = 256 := rfl
  have hcb_slot : ∀ slot (hs : slot < 128),
      ((bytesToList cb).drop (slot * 16)).take 16 =
        bytesToList (csk.cache.val[128 + slot]'(by rw [csk.cache.property]; omega)) := by
    intro slot hs
    apply List.ext_getElem
    · simp [bytesToList, cb.property, (csk.cache.val[128 + slot]'(by rw [csk.cache.property]; omega)).property]; omega
    · intro k h1 h2
      have hk : k < 16 := by simp [bytesToList, cb.property] at h1; omega
      simp only [bytesToList, List.getElem_take, List.getElem_drop, List.getElem_map]
      exact congrArg u8ToUInt8 (by simpa using hcb slot hs k hk)
  have hfm_eq : ∀ k (hk : k ≤ 7) u (hu : u < 2 ^ (7 - k)),
      frontierMerkleNode (derivePSpec (bytesToList entropy) compactShape4) (bytesToList cb) k u =
        htNodeSpec (deriveSkTreeSpec (bytesToList entropy) compactShape4)
          (derivePSpec (bytesToList entropy) compactShape4) 1 0 13 (6 + k) u := by
    intro k
    induction k with
    | zero =>
      intro _ u hu
      have hu128 : u < 128 := by simpa using hu
      unfold frontierMerkleNode upperMerkleNode
      rw [hcb_slot u hu128]
      simpa [show 2 ^ (13 - 6) = 128 by decide] using hcsk.2.2.2.2.2.2.2 6 u (by decide) (by decide) hu128
    | succ m ih =>
      intro hm u hu
      have hpow : 2 ^ (7 - m) = 2 * 2 ^ (7 - (m + 1)) := by
        rw [← Nat.pow_succ', show (7 - (m + 1)).succ = 7 - m by omega]
      unfold frontierMerkleNode at ih ⊢
      unfold upperMerkleNode
      rw [ih (by omega) (2 * u) (by omega), ih (by omega) (2 * u + 1) (by omega)]
      rfl
  have hroot_spec : frontierMerkleNode (derivePSpec (bytesToList entropy) compactShape4) (bytesToList cb) 7 0 =
      compactRootSpec (bytesToList entropy) := by
    simpa [compactRootSpec] using hfm_eq 7 (by decide) 0 (by decide)
  have hvk_match : vkCommit24 (derivePSpec (bytesToList entropy) compactShape4)
      (frontierMerkleNode (derivePSpec (bytesToList entropy) compactShape4) (bytesToList cb) 7 0) compactShape4 =
      bytesToList vk := by
    rw [hroot_spec, hvk, hcsk.2.2.2.2.2.1]; rfl
  cases res with
  | Err u =>
    cases u; rw [hdrop] at hres
    exact False.elim (hres ⟨htake, hvk_match⟩)
  | Ok csk' =>
    rw [hdrop] at hres
    rcases hres with ⟨_, _, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8⟩
    refine ⟨csk', rfl, ?_, hs2, hs3, hs4, hs5, ?_, hs7, ?_⟩
    · rw [hs1]; exact hcsk.1
    · rw [hs6, hvk, hcsk.2.2.2.2.2.1]
    · intro h u hh1 hh2 hu
      rw [hs8 h u hh1 hh2 hu]
      have h1 := hfm_eq (h - 6) (by omega) u (by simpa [show 7 - (h - 6) = 13 - h by omega] using hu)
      simpa [show 6 + (h - 6) = h by omega] using h1

/-! ### 4. `merkle_push_auth` and `sign_subtree_compact_with` (L0 `SUB_H=9` & L1 `SUB_H=6`) -/

theorem rust_merkle_push_auth_spec {T : Type _} {SUB_H : Std.Usize}
    (S : blincs.backend.SignBackend T) (hS : SignBackendSound S)
    (skTree : List UInt8) (p : Array Std.U8 32#usize)
    (layer : Std.U8) (tree : Std.U64) (full_hl : Std.U8)
    (sub_idx local_target local_idx : Std.Usize)
    (node_in : Array Std.U8 16#usize)
    (slots : Array (Array Std.U8 16#usize) SUB_H) (root : Array Std.U8 16#usize)
    (out : Slice Std.U8) (auth_off : Std.Usize)
    (hlay : layer.val < 4) (hsh1 : 1 ≤ SUB_H.val) (hsh2 : SUB_H.val ≤ full_hl.val)
    (hhl : full_hl.val ≤ 14)
    (hsub : sub_idx.val < 2 ^ (full_hl.val - SUB_H.val))
    (hq_top : tree.val * 2 ^ full_hl.val + 2 ^ full_hl.val < 2 ^ 46)
    (_htgt : local_target.val < 2 ^ SUB_H.val) (hloc : local_idx.val < 2 ^ SUB_H.val)
    (hbound : auth_off.val + SUB_H.val * 16 ≤ out.val.length)
    (hnode : bytesToList node_in = subLeafFn skTree (bytesToList p) layer.val tree.val full_hl.val SUB_H.val sub_idx.val local_idx.val)
    (hslots : MerkleStackInv (subLeafFn skTree (bytesToList p) layer.val tree.val full_hl.val SUB_H.val sub_idx.val)
      (subNodeHash (bytesToList p) layer.val tree.val full_hl.val SUB_H.val sub_idx.val) SUB_H local_idx.val slots)
    (hauth_pre : ∀ h (_hh : h < SUB_H.val),
      (((local_target.val / 2 ^ h) ^^^ 1) + 1) * 2 ^ h ≤ local_idx.val →
      ((sliceToList out).drop (auth_off.val + h * 16)).take 16 =
        htNodeSpec skTree (bytesToList p) layer.val tree.val full_hl.val h
          (sub_idx.val * 2 ^ (SUB_H.val - h) + ((local_target.val / 2 ^ h) ^^^ 1))) :
    blincs.compact.merkle_push_auth S p layer tree full_hl sub_idx local_target local_idx
      node_in slots root out auth_off ⦃ res =>
      ∃ (hlen : res.2.2.val.length = out.val.length),
      MerkleStackInv (subLeafFn skTree (bytesToList p) layer.val tree.val full_hl.val SUB_H.val sub_idx.val)
        (subNodeHash (bytesToList p) layer.val tree.val full_hl.val SUB_H.val sub_idx.val) SUB_H (local_idx.val + 1) res.1 ∧
      (local_idx.val + 1 = 2 ^ SUB_H.val →
        bytesToList res.2.1 = htNodeSpec skTree (bytesToList p) layer.val tree.val full_hl.val SUB_H.val sub_idx.val) ∧
      (∀ h (_hh : h < SUB_H.val),
        (((local_target.val / 2 ^ h) ^^^ 1) + 1) * 2 ^ h ≤ local_idx.val + 1 →
        ((sliceToList res.2.2).drop (auth_off.val + h * 16)).take 16 =
          htNodeSpec skTree (bytesToList p) layer.val tree.val full_hl.val h
            (sub_idx.val * 2 ^ (SUB_H.val - h) + ((local_target.val / 2 ^ h) ^^^ 1))) ∧
      (∀ idx (hidx : idx < out.val.length),
        (idx < auth_off.val ∨ auth_off.val + SUB_H.val * 16 ≤ idx) →
        res.2.2.val[idx]'(by omega) = out.val[idx]'hidx) ⦄ := by
  let lf := subLeafFn skTree (bytesToList p) layer.val tree.val full_hl.val SUB_H.val sub_idx.val
  let nh := subNodeHash (bytesToList p) layer.val tree.val full_hl.val SUB_H.val sub_idx.val
  unfold blincs.compact.merkle_push_auth blincs.compact.merkle_push_auth_loop
  have hmax := usize_max_ge
  have hnb := usize_numBits_ge32
  have hlen_max : out.val.length ≤ Usize.max := out.property
  have hN : blincs.blincs_verify.shape.N = 16#usize := by unfold blincs.blincs_verify.shape.N; rfl
  apply loop.spec_decr_nat
    (inv := fun s => ∃ (hh : s.2.2.2.2.2.1.val ≤ SUB_H.val) (hlen : s.2.2.1.val.length = out.val.length),
      (∀ idx (hidx : idx < out.val.length),
        (idx < auth_off.val ∨ auth_off.val + SUB_H.val * 16 ≤ idx) →
        s.2.2.1.val[idx]'(by omega) = out.val[idx]'hidx) ∧
      if s.2.2.2.2.2.2 then
        MerkleStackInv lf nh SUB_H (local_idx.val + 1) s.1 ∧
        local_idx.val + 1 < 2 ^ SUB_H.val ∧
        (∀ k (hk : k < SUB_H.val),
          (((local_target.val / 2 ^ k) ^^^ 1) + 1) * 2 ^ k ≤ local_idx.val + 1 →
          ((sliceToList s.2.2.1).drop (auth_off.val + k * 16)).take 16 =
            merkleNode lf nh k ((local_target.val / 2 ^ k) ^^^ 1))
      else
        s.2.2.2.2.1.val = local_idx.val / 2 ^ s.2.2.2.2.2.1.val ∧
        local_idx.val % 2 ^ s.2.2.2.2.2.1.val = 2 ^ s.2.2.2.2.2.1.val - 1 ∧
        bytesToList s.2.2.2.1 = merkleNode lf nh s.2.2.2.2.2.1.val s.2.2.2.2.1.val ∧
        (s.2.2.2.2.2.1.val = SUB_H.val → bytesToList s.2.1 = merkleNode lf nh SUB_H.val 0) ∧
        (∀ k (hk1 : s.2.2.2.2.2.1.val ≤ k) (hk2 : k < SUB_H.val), (local_idx.val / 2 ^ k) % 2 = 1 →
          bytesToList (s.1.val[k]'(by have := s.1.property; scalar_tac)) = merkleNode lf nh k (local_idx.val / 2 ^ k - 1)) ∧
        (∀ k (hk : k < SUB_H.val),
          (if k < s.2.2.2.2.2.1.val then (((local_target.val / 2 ^ k) ^^^ 1) + 1) * 2 ^ k ≤ local_idx.val + 1
           else (((local_target.val / 2 ^ k) ^^^ 1) + 1) * 2 ^ k ≤ local_idx.val) →
          ((sliceToList s.2.2.1).drop (auth_off.val + k * 16)).take 16 =
            merkleNode lf nh k ((local_target.val / 2 ^ k) ^^^ 1)))
    (measure := fun s => (SUB_H.val - s.2.2.2.2.2.1.val) + (if s.2.2.2.2.2.2 then 0 else 1))
  · intro ⟨sl, rt, buf, nd, u, h, dn⟩ ⟨hh, hlen, hfr, hstate⟩
    dsimp only at hh hlen hfr hstate
    unfold blincs.compact.merkle_push_auth_loop.body
    by_cases hlt : h < SUB_H
    · simp only [hlt, ↓reduceIte]; have hhv : h.val < SUB_H.val := hlt
      cases dn with
      | true =>
        simp only [↓reduceIte] at hstate ⊢
        rcases hstate with ⟨hsl, hlt_max, hauth⟩
        apply wp_ok
        refine ⟨hlen, hsl, fun heq => by omega, ?_, hfr⟩
        intro k hk hle
        rw [hauth k hk hle, merkleNode_sub_eq_htNodeSpec _ _ _ _ _ _ _ k (by omega)]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hstate ⊢
        rcases hstate with ⟨hu, hlow, hnd, _, hsl_hi, hauth⟩
        have hu_lt : u.val < 2 ^ (SUB_H.val - h.val) := by
          have hpow : 2 ^ h.val * 2 ^ (SUB_H.val - h.val) = 2 ^ SUB_H.val := by
            rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
          rw [hu]; exact Nat.div_lt_of_lt_mul (by omega)
        step as ⟨sh, hsh⟩
        have hsh_val : sh.val = local_target.val / 2 ^ h.val := by
          have : sh.val = local_target.val >>> h.val := hsh
          rw [Nat.shiftRight_eq_div_pow] at this; exact this
        step as ⟨sib_u, _, hsib_bv⟩
        have hsib_val : sib_u.val = (local_target.val / 2 ^ h.val) ^^^ 1 := by
          have h1 := congrArg BitVec.toNat hsib_bv
          rw [BitVec.toNat_xor] at h1
          change sib_u.val = sh.val ^^^ 1 at h1
          rw [h1, hsh_val]
        have hout1_spec :
            (if u = sib_u then do
              let i2 ← h * blincs.blincs_verify.shape.N
              let i3 ← auth_off + i2
              blincs.params.write_node16 buf i3 nd
             else ok buf) ⦃ buf1 =>
              ∃ (hlen1 : buf1.val.length = out.val.length),
              (∀ idx (hidx : idx < out.val.length),
                (idx < auth_off.val ∨ auth_off.val + SUB_H.val * 16 ≤ idx) →
                buf1.val[idx]'(by omega) = out.val[idx]'hidx) ∧
              (∀ k (hk : k < SUB_H.val),
                (if k ≤ h.val then (((local_target.val / 2 ^ k) ^^^ 1) + 1) * 2 ^ k ≤ local_idx.val + 1
                 else (((local_target.val / 2 ^ k) ^^^ 1) + 1) * 2 ^ k ≤ local_idx.val) →
                ((sliceToList buf1).drop (auth_off.val + k * 16)).take 16 =
                  merkleNode lf nh k ((local_target.val / 2 ^ k) ^^^ 1)) ⦄ := by
          by_cases hmatch : u = sib_u
          · simp only [hmatch, ↓reduceIte, hN]
            step as ⟨i2, hi2⟩; step as ⟨aoff, haoff⟩
            have haoff_eq : aoff.val = auth_off.val + h.val * 16 := by omega
            step with rust_write_node16_spec buf aoff nd (by omega) as ⟨buf1, hlen1, hwr1, hfr1⟩
            refine ⟨by omega, ?_, ?_⟩
            · intro idx hidx hout
              rw [hfr1 idx (by omega) (by omega)]; exact hfr idx hidx hout
            · intro k hk hcond
              by_cases hkh : k = h.val
              · subst hkh
                have ht := slice_take16_eq_bytesToList (s := buf1) (off := aoff.val) (node := nd) (by omega) hwr1
                rw [haoff_eq] at ht; rw [ht, hnd]
                have hueq : u.val = (local_target.val / 2 ^ h.val) ^^^ 1 := by
                  rw [congrArg UScalar.val hmatch, hsib_val]
                rw [hueq]
              · have hsame : ((sliceToList buf1).drop (auth_off.val + k * 16)).take 16 =
                    ((sliceToList buf).drop (auth_off.val + k * 16)).take 16 := by
                  apply List.ext_getElem
                  · simp [sliceToList, hlen1, hlen]
                  · intro j hj1 hj2
                    have hj : j < 16 := by simp [sliceToList, hlen1] at hj1; omega
                    simp only [sliceToList, List.getElem_take, List.getElem_drop, List.getElem_map]
                    rw [hfr1 (auth_off.val + k * 16 + j) (by omega) (by by_cases hlt' : k < h.val <;> omega)]
                rw [hsame]; apply hauth k hk
                by_cases hlt' : k < h.val
                · simp only [hlt', ↓reduceIte]; simp only [show k ≤ h.val by omega, ↓reduceIte] at hcond; exact hcond
                · simp only [hlt', ↓reduceIte]; simp only [show ¬ (k ≤ h.val) by omega, ↓reduceIte] at hcond; exact hcond
          · simp only [hmatch, ↓reduceIte]; apply wp_ok
            refine ⟨hlen, hfr, ?_⟩
            intro k hk hcond
            apply hauth k hk
            by_cases hkh : k = h.val
            · subst hkh
              simp only [show ¬ (h.val < h.val) by omega, ↓reduceIte]
              simp only [le_refl, ↓reduceIte] at hcond
              have hne : (local_target.val / 2 ^ h.val) ^^^ 1 ≠ local_idx.val / 2 ^ h.val := by
                intro heq; apply hmatch; apply UScalar.eq_of_val_eq; omega
              exact ((merkle_visited_step local_idx.val h.val ((local_target.val / 2 ^ h.val) ^^^ 1) hlow).mp hcond).resolve_right hne
            · by_cases hlt' : k < h.val
              · simp only [hlt', ↓reduceIte]; simp only [show k ≤ h.val by omega, ↓reduceIte] at hcond; exact hcond
              · simp only [hlt', ↓reduceIte]; simp only [show ¬ (k ≤ h.val) by omega, ↓reduceIte] at hcond; exact hcond
        step with hout1_spec as ⟨buf1, hlen1, hfr1, hauth1⟩
        step as ⟨par, _, hpar_bv⟩
        have hpar_val : par.val = u.val % 2 := by
          have h1 := congrArg BitVec.toNat hpar_bv
          rw [BitVec.toNat_and] at h1
          change par.val = u.val &&& 1 at h1
          rw [h1, Nat.and_one_is_mod]
        by_cases heven : par = 0#usize
        · simp only [heven, ↓reduceIte]
          have hu_even : (local_idx.val / 2 ^ h.val) % 2 = 0 := by
            have : par.val = 0 := congrArg UScalar.val heven; omega
          step as ⟨sl1, hsl1⟩
          refine ⟨⟨by omega, hlen1, hfr1, ?_⟩, by simp only [↓reduceIte]; omega⟩
          simp only [↓reduceIte]
          refine ⟨?_, ?_, ?_⟩
          · intro k hk hodd
            by_cases hkh : k = h.val
            · subst hkh
              rw [hsl1]; simp only [Array.set_val_eq, List.getElem_set_self, hnd]
              have hsucc := (merkle_carry_succ_div local_idx.val h.val hlow).1
              rw [hsucc, show local_idx.val / 2 ^ h.val + 1 - 1 = u.val by omega]
            · rw [hsl1]; simp only [Array.set_val_eq, List.getElem_set_ne (by omega : h.val ≠ k)]
              by_cases hlt' : k < h.val
              · exfalso
                have hmod0 := (merkle_carry_succ_div local_idx.val h.val hlow).2
                have hpow : 2 ^ h.val = 2 ^ k * 2 ^ (h.val - k) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
                have h2 : 2 ^ (h.val - k) = 2 * 2 ^ (h.val - k - 1) := by
                  rw [← Nat.pow_succ', show (h.val - k - 1).succ = h.val - k by omega]
                have hdvd : (2 ^ k * 2) ∣ (local_idx.val + 1) := by
                  have hdv : 2 ^ h.val ∣ (local_idx.val + 1) := Nat.dvd_of_mod_eq_zero hmod0
                  rw [hpow, h2, ← Nat.mul_assoc] at hdv
                  exact Nat.dvd_trans (Nat.dvd_mul_right _ _) hdv
                rcases hdvd with ⟨q, hq⟩
                have hposk : 0 < 2 ^ k := Nat.pow_pos (by decide)
                have hdiv2 : (local_idx.val + 1) / 2 ^ k = 2 * q := by
                  rw [hq, Nat.mul_assoc, Nat.mul_div_cancel_left _ hposk]
                omega
              · have hsame := merkle_no_carry_hi local_idx.val h.val k hlow hu_even (by omega)
                rw [hsame] at hodd ⊢
                exact hsl_hi k (by omega) hk hodd
          · by_contra hge
            have heqmax : local_idx.val = 2 ^ SUB_H.val - 1 := by omega
            have hpow : 2 ^ SUB_H.val = 2 ^ h.val * (2 * 2 ^ (SUB_H.val - h.val - 1)) := by
              have h2 : 2 ^ (SUB_H.val - h.val) = 2 * 2 ^ (SUB_H.val - h.val - 1) := by
                rw [← Nat.pow_succ', show (SUB_H.val - h.val - 1).succ = SUB_H.val - h.val by omega]
              rw [← h2, ← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
            have hqpos : 0 < 2 ^ (SUB_H.val - h.val - 1) := Nat.pow_pos (by decide)
            have hphpos : 0 < 2 ^ h.val := Nat.pow_pos (by decide)
            have hdiv : (2 ^ SUB_H.val - 1) / 2 ^ h.val = 2 * 2 ^ (SUB_H.val - h.val - 1) - 1 := by
              have hle1 : 2 ^ h.val * (2 * 2 ^ (SUB_H.val - h.val - 1) - 1) ≤ 2 ^ SUB_H.val - 1 := by
                rw [hpow, Nat.mul_sub_left_distrib, Nat.mul_one]; omega
              have hlt2 : 2 ^ SUB_H.val - 1 < 2 ^ h.val * (2 * 2 ^ (SUB_H.val - h.val - 1)) := by omega
              have h1 := Nat.div_le_div_right (c := 2 ^ h.val) hle1
              rw [Nat.mul_div_cancel_left _ hphpos] at h1
              have h2 := Nat.div_lt_of_lt_mul hlt2
              omega
            rw [heqmax, hdiv] at hu_even; omega
          · intro k hk hle
            apply hauth1 k hk
            by_cases hlek : k ≤ h.val
            · simp only [hlek, ↓reduceIte]; exact hle
            · simp only [hlek, ↓reduceIte]
              exact merkle_not_visited_gt local_idx.val h.val k ((local_target.val / 2 ^ k) ^^^ 1) hlow hu_even (by omega) hle
        · simp only [heven, ↓reduceIte]
          have hu_odd : (local_idx.val / 2 ^ h.val) % 2 = 1 := by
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
          step as ⟨dsh, hdsh⟩
          step as ⟨sh_sub, hsh_sub, _⟩
          have hsub_shift : sh_sub.val = sub_idx.val * 2 ^ (SUB_H.val - (h.val + 1)) := by
            have hsh : sh_sub.val = (sub_idx.val <<< dsh.val) % Usize.size := hsh_sub
            rw [Nat.shiftLeft_eq] at hsh
            have hlt_pow : sub_idx.val * 2 ^ (SUB_H.val - (h.val + 1)) < 2 ^ (full_hl.val - (h.val + 1)) := by
              have hmul : sub_idx.val * 2 ^ (SUB_H.val - (h.val + 1)) <
                  2 ^ (full_hl.val - SUB_H.val) * 2 ^ (SUB_H.val - (h.val + 1)) :=
                Nat.mul_lt_mul_of_pos_right hsub (Nat.pow_pos (by decide))
              rw [← Nat.pow_add, show full_hl.val - SUB_H.val + (SUB_H.val - (h.val + 1)) = full_hl.val - (h.val + 1) by omega] at hmul
              exact hmul
            have hle14 : 2 ^ (full_hl.val - (h.val + 1)) ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
            have hlt_u : sub_idx.val * 2 ^ dsh.val < Usize.size := by rw [show dsh.val = SUB_H.val - (h.val + 1) by omega]; scalar_tac
            rw [hsh, Nat.mod_eq_of_lt hlt_u, show dsh.val = SUB_H.val - (h.val + 1) by omega]
          have hpu_lt_sub : pu.val < 2 ^ (SUB_H.val - (h.val + 1)) := by
            rw [hpu_val]
            have : 2 ^ (SUB_H.val - h.val) = 2 * 2 ^ (SUB_H.val - (h.val + 1)) := by
              rw [← Nat.pow_succ', show (SUB_H.val - (h.val + 1)).succ = SUB_H.val - h.val by omega]
            omega
          have hgu_lt_full : sh_sub.val + pu.val < 2 ^ (full_hl.val - (h.val + 1)) := by
            rw [hsub_shift]
            have h1 : (sub_idx.val + 1) * 2 ^ (SUB_H.val - (h.val + 1)) ≤
                2 ^ (full_hl.val - SUB_H.val) * 2 ^ (SUB_H.val - (h.val + 1)) :=
              Nat.mul_le_mul_right _ (by omega)
            rw [← Nat.pow_add, show full_hl.val - SUB_H.val + (SUB_H.val - (h.val + 1)) = full_hl.val - (h.val + 1) by omega,
                Nat.add_mul, Nat.one_mul] at h1
            omega
          have hgu_le_u : sh_sub.val + pu.val ≤ Usize.max := by
            have : 2 ^ (full_hl.val - (h.val + 1)) ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
            omega
          step as ⟨gu_u, hgu_u⟩
          step as ⟨gu64, hgu64⟩
          step as ⟨ph8, hph8⟩
          have hgu64_v : gu64.val = sub_idx.val * 2 ^ (SUB_H.val - (h.val + 1)) + pu.val := by
            have h1 : gu64.val = gu_u.val := by
              rw [hgu64, ucast_u64_val _ (by
                have h2 : 2 ^ (full_hl.val - (h.val + 1)) ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : full_hl.val - (h.val + 1) ≤ 14)
                omega)]
            omega
          have hph8_v : ph8.val = h.val + 1 := by rw [hph8, ucast_u8_val _ (by omega)]; omega
          have hq_b : tree.val * 2 ^ full_hl.val + (2 ^ (full_hl.val - ph8.val) + gu64.val) < 2 ^ 46 := by
            have hpow2 : 2 ^ (full_hl.val - ph8.val) + 2 ^ (full_hl.val - ph8.val) ≤ 2 ^ full_hl.val := by
              have : 2 ^ (full_hl.val - ph8.val) + 2 ^ (full_hl.val - ph8.val) = 2 ^ (full_hl.val - ph8.val + 1) := by
                rw [Nat.pow_succ]; omega
              rw [this]; exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
            rw [hph8_v] at hpow2 ⊢; omega
          rw [t_ht_node_bridge]
          step with BlincsShapeProof.rust_shape_t_ht_node_spec layer tree full_hl ph8 gu64
            hlay (by omega) (by omega) (by omega) (by rw [hgu64_v, hph8_v]; omega) hq_b as ⟨ctr, _, hctr⟩
          have hth32 : S.blincs_verifybackendVerifyBackendInst.thash16_in32 p pair ctr ⦃ nd1 =>
              bytesToList nd1 = thash16 (bytesToList p) (bytesToList pair) 32 (u64ToUInt64 ctr) ⦄ :=
            hS.verify_sound.thash16_in32_spec p pair ctr
          step with hth32 as ⟨nd1, hnd1⟩
          have hnd1_spec : bytesToList nd1 = merkleNode lf nh (h.val + 1) pu.val := by
            have hctr_u : u64ToUInt64 ctr = UInt64.ofNat (tHtNode layer.val tree.val full_hl.val (h.val + 1)
                (sub_idx.val * 2 ^ (SUB_H.val - (h.val + 1)) + pu.val)) := by
              rw [u64ToUInt64_eq_ofNat, hctr, hph8_v, hgu64_v]
            rw [hnd1, hpair, hleft_spec, hnd, hctr_u]
            change thash16 (bytesToList p) (merkleNode lf nh h.val (u.val - 1) ++ merkleNode lf nh h.val u.val) 32
              (UInt64.ofNat (tHtNode layer.val tree.val full_hl.val (h.val + 1)
                (sub_idx.val * 2 ^ (SUB_H.val - (h.val + 1)) + pu.val))) =
              merkleNode lf nh (h.val + 1) pu.val
            rw [show u.val - 1 = 2 * pu.val by omega, show u.val = 2 * pu.val + 1 by omega]; rfl
          have hlow1 : local_idx.val % 2 ^ (h.val + 1) = 2 ^ (h.val + 1) - 1 :=
            merkle_carry_step_mod local_idx.val h.val hlow hu_odd
          have hpu_div : pu.val = local_idx.val / 2 ^ (h.val + 1) := by
            rw [hpu_val, hu, Nat.div_div_eq_div_mul, ← Nat.pow_succ]
          by_cases htop : ph = SUB_H
          · simp only [htop, ↓reduceIte]; apply wp_ok; dsimp only
            have hh_top : h.val + 1 = SUB_H.val := by have : ph.val = SUB_H.val := congrArg UScalar.val htop; omega
            have hpu0 : pu.val = 0 := by rw [hpu_div, hh_top]; exact Nat.div_eq_of_lt hloc
            refine ⟨⟨le_refl _, hlen1, hfr1, ?_⟩, by simp; omega⟩
            simp only [Bool.false_eq_true, ↓reduceIte]
            refine ⟨by rw [← hh_top]; exact hpu_div, by rw [← hh_top]; exact hlow1,
              by rw [← hh_top]; exact hnd1_spec,
              fun _ => by rw [hnd1_spec, hh_top, hpu0], fun k hk1 hk2 => by omega, ?_⟩
            intro k hk hcond
            apply hauth1 k hk
            simp only [show k ≤ h.val by omega, ↓reduceIte]
            simp only [show k < SUB_H.val by omega, ↓reduceIte] at hcond; exact hcond
          · simp only [htop, ↓reduceIte]; apply wp_ok; dsimp only
            have hh_lt : ph.val < SUB_H.val := by
              have : ph.val ≠ SUB_H.val := fun hc => htop (UScalar.eq_of_val_eq hc); omega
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
      have hh_eq : h.val = SUB_H.val := by scalar_tac
      cases dn with
      | true =>
        simp only [↓reduceIte] at hstate
        rcases hstate with ⟨hsl, hlt_max, hauth⟩
        refine ⟨hlen, hsl, fun heq => by omega, ?_, hfr⟩
        intro k hk hle; rw [hauth k hk hle, merkleNode_sub_eq_htNodeSpec _ _ _ _ _ _ _ k (by omega)]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hstate
        rcases hstate with ⟨hu, hlow, hnd, hrt, _, hauth⟩
        have hmax_loc : local_idx.val = 2 ^ SUB_H.val - 1 := by
          rw [hh_eq, Nat.mod_eq_of_lt hloc] at hlow; exact hlow
        refine ⟨hlen, ?_, ?_, ?_, hfr⟩
        · intro k hk hodd; exfalso; rw [hmax_loc] at hodd
          have h2 : 2 ^ (SUB_H.val - k) = 2 * 2 ^ (SUB_H.val - k - 1) := by
            rw [← Nat.pow_succ', show (SUB_H.val - k - 1).succ = SUB_H.val - k by omega]
          have hd : 2 ^ SUB_H.val / 2 ^ k = 2 * 2 ^ (SUB_H.val - k - 1) := by
            have : 2 ^ SUB_H.val = 2 ^ k * (2 * 2 ^ (SUB_H.val - k - 1)) := by
              rw [← h2, ← Nat.pow_add, Nat.add_sub_of_le (by omega : k ≤ SUB_H.val)]
            rw [this, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]
          have hpos_sub : 0 < 2 ^ SUB_H.val := Nat.pow_pos (by decide)
          rw [Nat.sub_add_cancel hpos_sub, hd] at hodd; omega
        · intro _
          rw [hrt hh_eq, merkleNode_sub_eq_htNodeSpec _ _ _ _ _ _ _ SUB_H.val (le_refl _)]
          simp
        · intro k hk hle
          have h1 := hauth k hk (by simp only [show k < h.val by omega, ↓reduceIte]; exact hle)
          rw [h1, merkleNode_sub_eq_htNodeSpec _ _ _ _ _ _ _ k (by omega)]
  · refine ⟨by scalar_tac, rfl, fun _ _ _ => rfl, ?_⟩
    dsimp only
    simp only [Bool.false_eq_true, ↓reduceIte]
    have h0z : (0#usize).val = 0 := rfl
    refine ⟨by rw [h0z]; simp, by rw [h0z]; exact Nat.mod_one _, by rw [h0z]; exact hnode, fun hc => by rw [h0z] at hc; omega,
      fun k _ hk => hslots k hk, fun k hk hcond => ?_⟩
    rw [h0z] at hcond
    simp only [Nat.not_lt_zero, ↓reduceIte] at hcond
    rw [hauth_pre k hk hcond, merkleNode_sub_eq_htNodeSpec _ _ _ _ _ _ _ k (by omega)]

theorem rust_sign_subtree_compact_with_spec {T : Type _} (SUB_H : Std.Usize)
    (S : blincs.backend.SignBackend T) (hS : SignBackendSound S)
    (csk : blincs.compact.CompactSigningKey)
    (layer : Std.U8) (tree : Std.U64) (full_hl : Std.U8)
    (sub_idx local_target : Std.Usize) (digest : Array Std.U8 16#usize)
    (out : Slice Std.U8) (layer_off : Std.Usize)
    (hlay : layer.val < 4) (hsh1 : 1 ≤ SUB_H.val) (hsh2 : SUB_H.val ≤ full_hl.val)
    (hhl : full_hl.val ≤ 14)
    (hsub : sub_idx.val < 2 ^ (full_hl.val - SUB_H.val))
    (hq_top : tree.val * 2 ^ full_hl.val + 2 ^ full_hl.val < 2 ^ 46)
    (htgt : local_target.val < 2 ^ SUB_H.val)
    (hbound : layer_off.val + 1024 + SUB_H.val * 16 ≤ out.val.length) :
    blincs.compact.CompactSigningKey.sign_subtree_compact_with SUB_H S csk
      layer tree full_hl sub_idx local_target digest out layer_off ⦃ res =>
      ∃ (hlen : res.2.val.length = out.val.length),
      bytesToList res.1 = htNodeSpec (bytesToList csk.sk.sk_tree) (bytesToList csk.sk.p)
        layer.val tree.val full_hl.val SUB_H.val sub_idx.val ∧
      (∀ c (_hc : c < 64),
        ((sliceToList res.2).drop (layer_off.val + c * 16)).take 16 =
          wotsSignElemSpec (bytesToList csk.sk.sk_tree) (bytesToList csk.sk.p)
            layer.val (tree.val * 2 ^ full_hl.val + sub_idx.val * 2 ^ SUB_H.val + local_target.val)
            (bytesToList digest) c) ∧
      (∀ h (_hh : h < SUB_H.val),
        ((sliceToList res.2).drop (layer_off.val + 1024 + h * 16)).take 16 =
          htNodeSpec (bytesToList csk.sk.sk_tree) (bytesToList csk.sk.p)
            layer.val tree.val full_hl.val h
            (sub_idx.val * 2 ^ (SUB_H.val - h) + ((local_target.val / 2 ^ h) ^^^ 1))) ∧
      (∀ idx (hidx : idx < out.val.length),
        (idx < layer_off.val ∨ layer_off.val + 1024 + SUB_H.val * 16 ≤ idx) →
        res.2.val[idx]'(by omega) = out.val[idx]'hidx) ⦄ := by
  unfold blincs.compact.CompactSigningKey.sign_subtree_compact_with blincs.params.SecretKey.public_seed
  have hmax := usize_max_ge
  have hnb := usize_numBits_ge32
  have hlen_max : out.val.length ≤ Usize.max := out.property
  have hU64 : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
  step with wots_layer_len_spec as ⟨wlen, hwlen⟩
  step as ⟨auth_off, hauth_off⟩
  step as ⟨sh_t, hsh_t, _⟩
  have hsh_t_v : sh_t.val = tree.val * 2 ^ full_hl.val := by
    have h1 : sh_t.val = (tree.val <<< full_hl.val) % U64.size := hsh_t
    rw [Nat.shiftLeft_eq] at h1
    have hlt64 : tree.val * 2 ^ full_hl.val < U64.size := by
      rw [hU64]; exact Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_add_right _ (2 ^ full_hl.val)) hq_top) (by decide : 2 ^ 46 < 2 ^ 64)
    rw [h1, Nat.mod_eq_of_lt hlt64]
  step as ⟨sub64, hsub64⟩
  have hsub_lt14 : sub_idx.val < 2 ^ 14 := by
    have : 2 ^ (full_hl.val - SUB_H.val) ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : full_hl.val - SUB_H.val ≤ 14)
    omega
  have hsub64_v : sub64.val = sub_idx.val := by rw [hsub64]; scalar_tac
  step as ⟨sh_s, hsh_s, _⟩
  have hsh_s_v : sh_s.val = sub_idx.val * 2 ^ SUB_H.val := by
    have h1 : sh_s.val = (sub64.val <<< SUB_H.val) % U64.size := hsh_s
    rw [Nat.shiftLeft_eq, hsub64_v] at h1
    have hmul : sub_idx.val * 2 ^ SUB_H.val < 2 ^ full_hl.val := by
      have hm := Nat.mul_lt_mul_of_pos_right hsub (Nat.pow_pos (by decide : 0 < 2) (n := SUB_H.val))
      rw [← Nat.pow_add, Nat.sub_add_cancel hsh2] at hm; exact hm
    have hlt64 : sub_idx.val * 2 ^ SUB_H.val < U64.size := by rw [hU64]; omega
    rw [h1, Nat.mod_eq_of_lt hlt64]
  have hpos_sum_lt : sh_t.val + sh_s.val + 2 ^ SUB_H.val ≤ tree.val * 2 ^ full_hl.val + 2 ^ full_hl.val := by
    have h1 : (sub_idx.val + 1) * 2 ^ SUB_H.val ≤ 2 ^ (full_hl.val - SUB_H.val) * 2 ^ SUB_H.val :=
      Nat.mul_le_mul_right _ (by omega)
    rw [← Nat.pow_add, Nat.sub_add_cancel hsh2, Nat.add_mul, Nat.one_mul] at h1
    rw [hsh_t_v, hsh_s_v]; omega
  step as ⟨pos_base, hpos_base⟩
  step as ⟨n_leaves, hn_leaves, _⟩
  have hnl_v : n_leaves.val = 2 ^ SUB_H.val := by
    have h1 : n_leaves.val = (1 <<< SUB_H.val) % Usize.size := hn_leaves
    rw [Nat.shiftLeft_eq, Nat.one_mul] at h1
    have hle14 : 2 ^ SUB_H.val ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have hlt_u : 2 ^ SUB_H.val < Usize.size := by scalar_tac
    rw [h1, Nat.mod_eq_of_lt hlt_u]
  unfold blincs.compact.CompactSigningKey.sign_subtree_compact_with_loop
  apply loop.spec_decr_nat
    (inv := fun s => ∃ (hl : s.2.2.2.val ≤ 2 ^ SUB_H.val) (hlen : s.1.val.length = out.val.length),
      MerkleStackInv (subLeafFn (bytesToList csk.sk.sk_tree) (bytesToList csk.sk.p) layer.val tree.val full_hl.val SUB_H.val sub_idx.val)
        (subNodeHash (bytesToList csk.sk.p) layer.val tree.val full_hl.val SUB_H.val sub_idx.val) SUB_H s.2.2.2.val s.2.1 ∧
      (s.2.2.2.val = 2 ^ SUB_H.val →
        bytesToList s.2.2.1 = htNodeSpec (bytesToList csk.sk.sk_tree) (bytesToList csk.sk.p) layer.val tree.val full_hl.val SUB_H.val sub_idx.val) ∧
      (local_target.val < s.2.2.2.val → ∀ c (hc : c < 64),
        ((sliceToList s.1).drop (layer_off.val + c * 16)).take 16 =
          wotsSignElemSpec (bytesToList csk.sk.sk_tree) (bytesToList csk.sk.p)
            layer.val (pos_base.val + local_target.val) (bytesToList digest) c) ∧
      (∀ h (hh : h < SUB_H.val),
        (((local_target.val / 2 ^ h) ^^^ 1) + 1) * 2 ^ h ≤ s.2.2.2.val →
        ((sliceToList s.1).drop (auth_off.val + h * 16)).take 16 =
          htNodeSpec (bytesToList csk.sk.sk_tree) (bytesToList csk.sk.p) layer.val tree.val full_hl.val h
            (sub_idx.val * 2 ^ (SUB_H.val - h) + ((local_target.val / 2 ^ h) ^^^ 1))) ∧
      (∀ idx (hidx : idx < out.val.length),
        (idx < layer_off.val ∨ layer_off.val + 1024 + SUB_H.val * 16 ≤ idx) →
        s.1.val[idx]'(by omega) = out.val[idx]'hidx))
    (measure := fun s => 2 ^ SUB_H.val - s.2.2.2.val)
  · intro ⟨buf, sl, rt, loc⟩ ⟨hl, hlen, hsl, hrt, hwots, hauth, hfr⟩
    dsimp only at hl hlen hsl hrt hwots hauth hfr
    unfold blincs.compact.CompactSigningKey.sign_subtree_compact_with_loop.body
    by_cases hlt : loc < n_leaves
    · simp only [hlt, ↓reduceIte]; have hlv : loc.val < 2 ^ SUB_H.val := by have : loc.val < n_leaves.val := hlt; omega
      have hbr :
          (if loc = local_target then do
            let i ← lift (UScalar.cast .U64 loc)
            let i1 ← pos_base + i
            let (wpk1, out2) ← blincs.one_time.wots_sign_capture_with S csk.sk layer i1 digest buf layer_off
            ok (out2, wpk1)
           else do
            let i ← lift (UScalar.cast .U64 loc)
            let i1 ← pos_base + i
            let wpk1 ← blincs.one_time.wots_pk_single_with S csk.sk layer i1
            ok (buf, wpk1)) ⦃ p =>
            ∃ (hlen1 : p.1.val.length = out.val.length),
            bytesToList p.2 = subLeafFn (bytesToList csk.sk.sk_tree) (bytesToList csk.sk.p)
              layer.val tree.val full_hl.val SUB_H.val sub_idx.val loc.val ∧
            (local_target.val < loc.val + 1 → ∀ c (hc : c < 64),
              ((sliceToList p.1).drop (layer_off.val + c * 16)).take 16 =
                wotsSignElemSpec (bytesToList csk.sk.sk_tree) (bytesToList csk.sk.p)
                  layer.val (pos_base.val + local_target.val) (bytesToList digest) c) ∧
            (∀ h (hh : h < SUB_H.val),
              (((local_target.val / 2 ^ h) ^^^ 1) + 1) * 2 ^ h ≤ loc.val →
              ((sliceToList p.1).drop (auth_off.val + h * 16)).take 16 =
                htNodeSpec (bytesToList csk.sk.sk_tree) (bytesToList csk.sk.p) layer.val tree.val full_hl.val h
                  (sub_idx.val * 2 ^ (SUB_H.val - h) + ((local_target.val / 2 ^ h) ^^^ 1))) ∧
            (∀ idx (hidx : idx < out.val.length),
              (idx < layer_off.val ∨ layer_off.val + 1024 + SUB_H.val * 16 ≤ idx) →
              p.1.val[idx]'(by omega) = out.val[idx]'hidx) ⦄ := by
        by_cases hmt : loc = local_target
        · simp only [hmt, ↓reduceIte]
          step as ⟨l64, hl64⟩
          have hl64_v : l64.val = loc.val := by rw [hl64]; scalar_tac
          step as ⟨pos, hpos⟩
          step with rust_wots_sign_capture_with_spec S hS csk.sk layer pos digest buf layer_off
            hlay (by omega) (by omega) as ⟨wpk, buf1, hlen1, hwpk, hcap, hfr1⟩
          refine ⟨by omega, ?_, ?_, ?_, ?_⟩
          · unfold subLeafFn; rw [hwpk, hpos, hpos_base, hsh_t_v, hsh_s_v, hl64_v, congrArg UScalar.val hmt]
          · intro _ c hc
            rw [hcap c hc, show pos.val = pos_base.val + local_target.val by rw [hpos, hl64_v, congrArg UScalar.val hmt]]
          · intro h hh hle
            have hsame : ((sliceToList buf1).drop (auth_off.val + h * 16)).take 16 =
                ((sliceToList buf).drop (auth_off.val + h * 16)).take 16 := by
              apply List.ext_getElem
              · simp [sliceToList, hlen1, hlen]
              · intro k hk1 hk2
                have hk : k < 16 := by simp [sliceToList, hlen1] at hk1; omega
                simp only [sliceToList, List.getElem_take, List.getElem_drop, List.getElem_map]
                rw [hfr1 (auth_off.val + h * 16 + k) (by omega) (Or.inr (by omega))]
            rw [hsame]; exact hauth h hh (by rw [congrArg UScalar.val hmt]; exact hle)
          · intro idx hidx hout
            rw [hfr1 idx (by omega) (by omega)]; exact hfr idx hidx hout
        · simp only [hmt, ↓reduceIte]
          step as ⟨l64, hl64⟩
          have hl64_v : l64.val = loc.val := by rw [hl64]; scalar_tac
          step as ⟨pos, hpos⟩
          step with rust_wots_pk_single_with_spec S hS csk.sk layer pos hlay (by omega) as ⟨wpk, hwpk⟩
          refine ⟨hlen, ?_, ?_, hauth, hfr⟩
          · unfold subLeafFn; rw [hwpk, hpos, hpos_base, hsh_t_v, hsh_s_v, hl64_v]
          · intro hlt'
            have hne : loc.val ≠ local_target.val := fun heq => hmt (UScalar.eq_of_val_eq heq)
            exact hwots (by omega)
      step with hbr as ⟨buf1, wpk, hlen1, hwpk, hwots1, hauth1, hfr1⟩
      step with rust_merkle_push_auth_spec S hS (bytesToList csk.sk.sk_tree) csk.sk.p
        layer tree full_hl sub_idx local_target loc wpk sl rt buf1 auth_off
        hlay hsh1 hsh2 hhl hsub hq_top htgt hlv (by omega) hwpk hsl hauth1
        as ⟨sl1, rt1, buf2, hlen2, hsl1, hrt1, hauth2, hfr2⟩
      step as ⟨loc1, hloc1⟩
      refine ⟨⟨by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩, by omega⟩
      · rw [hloc1]; exact hsl1
      · intro hfull; exact hrt1 (by omega)
      · intro htlt c hc
        have hsame : ((sliceToList buf2).drop (layer_off.val + c * 16)).take 16 =
            ((sliceToList buf1).drop (layer_off.val + c * 16)).take 16 := by
          apply List.ext_getElem
          · simp [sliceToList, hlen2, hlen1]
          · intro k hk1 hk2
            have hk : k < 16 := by simp [sliceToList, hlen2] at hk1; omega
            simp only [sliceToList, List.getElem_take, List.getElem_drop, List.getElem_map]
            rw [hfr2 (layer_off.val + c * 16 + k) (by omega) (Or.inl (by omega))]
        rw [hsame]; exact hwots1 (by omega) c hc
      · intro h hh hle; exact hauth2 h hh (by omega)
      · intro idx hidx hout
        rw [hfr2 idx (by omega) (by omega)]; exact hfr1 idx hidx hout
    · simp only [hlt, ↓reduceIte]; apply wp_ok
      have heq_nl : loc.val = 2 ^ SUB_H.val := by have : ¬ (loc.val < n_leaves.val) := hlt; omega
      refine ⟨hlen, hrt heq_nl, ?_, ?_, hfr⟩
      · intro c hc
        rw [show tree.val * 2 ^ full_hl.val + sub_idx.val * 2 ^ SUB_H.val + local_target.val =
          pos_base.val + local_target.val by omega]
        exact hwots (by omega) c hc
      · intro h hh
        rw [show layer_off.val + 1024 + h * 16 = auth_off.val + h * 16 by omega]
        apply hauth h hh
        have hpow : 2 ^ h * 2 ^ (SUB_H.val - h) = 2 ^ SUB_H.val := by
          rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
        have hdiv : local_target.val / 2 ^ h < 2 ^ (SUB_H.val - h) := Nat.div_lt_of_lt_mul (by omega)
        have hxor := nat_xor_one_lt_pow (by omega : 1 ≤ SUB_H.val - h) hdiv
        have hmul : (((local_target.val / 2 ^ h) ^^^ 1) + 1) * 2 ^ h ≤ 2 ^ (SUB_H.val - h) * 2 ^ h :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.mul_comm (2 ^ (SUB_H.val - h))] at hmul; omega
  · refine ⟨by scalar_tac, rfl, fun _ _ hodd => by simp at hodd, fun hc => by
        have hpos : 0 < 2 ^ SUB_H.val := Nat.pow_pos (by decide); scalar_tac,
      fun hc => by scalar_tac, fun h _ hle => by
        have hpos : 0 < 2 ^ h := Nat.pow_pos (by decide)
        have : 1 * 2 ^ h ≤ (((local_target.val / 2 ^ h) ^^^ 1) + 1) * 2 ^ h := Nat.mul_le_mul_right _ (by omega)
        scalar_tac, fun _ _ _ => rfl⟩

/-! ### 5. Unified All-Shape Pre-Release Gate (`finalize_and_verify_sig_with`) -/

/-- Exact all-shape crash-only pre-release gate theorem (`blincs::finalize_and_verify_sig_with`),
    shared by BOTH host `SigningKey` (all wire-valid Option 3 + Design X shapes `8 <= H <= 46`)
    and `#![no_std]` `CompactSigningKey` (`[9, 13]`):
    1. **Completeness:** if `glitch_pair` is `none` or `some (d1, d2)` with `d1 = d2`, AND
       `parseHeaderSpec sig = some hdrSpec`, AND `reconstructRootSpec hdr x sig = expected_root` (C1),
       AND `H_VK(hdr.p, reconstructRootSpec hdr x sig, hdr.shape) = vk`,
       then `finalize_and_verify_sig_with` returns `ok ()`.
    2. **Fail-closed soundness:** on ANY `glitch_pair` digest mismatch, malformed header, C1 root
       mismatch, or `H_VK` mismatch, `finalize_and_verify_sig_with` returns `fail Error.assertionFailure`
       (crash-only fail-stop). -/
theorem rust_finalize_and_verify_sig_with_spec {T : Type _}
    (S : blincs.backend.SignBackend T) (hS : SignBackendSound S)
    (vk : Array Std.U8 24#usize) (expected_root : Array Std.U8 16#usize)
    (x : Array Std.U8 32#usize) (sig : Slice Std.U8)
    (glitch_pair : Option ((Array Std.U8 32#usize) × (Array Std.U8 32#usize))) :
    let glitchOk : Prop := ∀ d1 d2, glitch_pair = some (d1, d2) → bytesToList d1 = bytesToList d2
    let okCond : Prop := ∃ hdrSpec,
      parseHeaderSpec (sliceToList sig) = some hdrSpec ∧
      reconstructRootSpec hdrSpec (bytesToList x) (sliceToList sig) = bytesToList expected_root ∧
      vkCommit24 hdrSpec.p (reconstructRootSpec hdrSpec (bytesToList x) (sliceToList sig))
        hdrSpec.shape.raw = bytesToList vk
    ((glitchOk ∧ okCond) → blincs.finalize_and_verify_sig_with S vk expected_root x sig glitch_pair = ok ()) ∧
    (¬ (glitchOk ∧ okCond) → blincs.finalize_and_verify_sig_with S vk expected_root x sig glitch_pair = fail Error.assertionFailure) := by
  intro glitchOk okCond
  have hparse_wp :
      blincs.blincs_verify.verified_path.parse_and_validate_header sig ⦃ o =>
        match o with
        | some hdr =>
          BlincsShapeProof.ParsedHeaderValid (toFlagHdr hdr) ∧
          sig.val.length = (BlincsShapeProof.shapeToSpec (toFlagShape hdr.shape)).sigLen ∧
          parseHeaderSpec (sliceToList sig) = some (BlincsShapeProof.parsedHeaderToSpec (toFlagHdr hdr))
        | none =>
          parseHeaderSpec (sliceToList sig) = none ⦄ := by
    rw [parse_and_validate_header_bridge]
    step with BlincsShapeProof.rust_parse_and_validate_header_spec sig as ⟨o, ho⟩
    cases o with
    | none => exact ho
    | some hdr => exact ho
  rcases wp_exists_ok hparse_wp with ⟨oHdr, hoHdr_eq, hoHdr_spec⟩
  have hbody :
      (do
        let o ← blincs.blincs_verify.verified_path.parse_and_validate_header sig
        let ok1 ← match o with
          | none => ok false
          | some hdr => do
            let root ← blincs.blincs_verify.verified_path.reconstruct_root_from_x_with S.blincs_verifybackendVerifyBackendInst hdr x sig
            let a ← blincs.blincs_verify.shape.Shape.to_bytes hdr.shape
            let candidate_vk ← blincs.blincs_verify.verified_path.compute_vk_with S.blincs_verifybackendVerifyBackendInst hdr.p root a
            let b ← S.ct_eq_16 root expected_root
            if b then S.blincs_verifybackendVerifyBackendInst.ct_eq_24 candidate_vk vk else ok false
        massert ok1) =
      if okCond then ok () else fail Error.assertionFailure := by
    rw [hoHdr_eq]; simp only [bind_ok]
    cases oHdr with
    | none =>
      have hnok : ¬ okCond := by
        rintro ⟨hs, hp, _⟩; rw [hoHdr_spec] at hp; cases hp
      simp only [bind_ok, hnok, ↓reduceIte, massert, Bool.false_eq_true]
    | some hdr =>
      rcases hoHdr_spec with ⟨hval, hslen, hparse_eq⟩
      have hrec_wp :
          blincs.blincs_verify.verified_path.reconstruct_root_from_x_with S.blincs_verifybackendVerifyBackendInst hdr x sig ⦃ root =>
            bytesToList root = reconstructRootSpec (BlincsShapeProof.parsedHeaderToSpec (toFlagHdr hdr))
              (bytesToList x) (sliceToList sig) ⦄ := by
        rw [reconstruct_root_from_x_with_bridge]
        exact BlincsEndToEndProof.rust_reconstruct_root_from_x_with_spec
          (toFlagBackend S.blincs_verifybackendVerifyBackendInst) hS.verify_sound (toFlagHdr hdr) x sig hval hslen
      rcases wp_exists_ok hrec_wp with ⟨root, hrec_eq, hroot⟩
      have hcvk_wp :
          blincs.blincs_verify.verified_path.compute_vk_with S.blincs_verifybackendVerifyBackendInst hdr.p root hdr.shape.raw ⦃ cvk =>
            bytesToList cvk = vkCommit24 (BlincsShapeProof.parsedHeaderToSpec (toFlagHdr hdr)).p
              (reconstructRootSpec (BlincsShapeProof.parsedHeaderToSpec (toFlagHdr hdr))
                (bytesToList x) (sliceToList sig))
              (BlincsShapeProof.parsedHeaderToSpec (toFlagHdr hdr)).shape.raw ⦄ := by
        rw [compute_vk_with_bridge]
        exact WP.spec_mono (BlincsEndToEndProof.rust_compute_vk_with_spec
            (toFlagBackend S.blincs_verifybackendVerifyBackendInst) hS.verify_sound hdr.p root hdr.shape.raw) (fun cvk hcvk => by
          rw [hcvk, hroot]; rfl)
      rcases wp_exists_ok hcvk_wp with ⟨cvk, hcvk_eq, hcvk⟩
      rcases wp_exists_ok (hS.ct_eq_16_spec root expected_root) with ⟨eq16, hct16_eq, heq16⟩
      rcases wp_exists_ok (hS.verify_sound.ct_eq_24_spec cvk vk) with ⟨eq24, hct24_eq, heq24⟩
      have hct24_eq' : S.blincs_verifybackendVerifyBackendInst.ct_eq_24 cvk vk = ok eq24 := hct24_eq
      have htobytes : blincs.blincs_verify.shape.Shape.to_bytes hdr.shape = ok hdr.shape.raw := rfl
      simp only [hrec_eq, bind_ok, htobytes, hcvk_eq, hct16_eq]
      have hok_iff : okCond ↔
          reconstructRootSpec (BlincsShapeProof.parsedHeaderToSpec (toFlagHdr hdr))
            (bytesToList x) (sliceToList sig) = bytesToList expected_root ∧
          vkCommit24 (BlincsShapeProof.parsedHeaderToSpec (toFlagHdr hdr)).p
            (reconstructRootSpec (BlincsShapeProof.parsedHeaderToSpec (toFlagHdr hdr))
              (bytesToList x) (sliceToList sig))
            (BlincsShapeProof.parsedHeaderToSpec (toFlagHdr hdr)).shape.raw = bytesToList vk := by
        constructor
        · rintro ⟨hs, hp, hr_eq, hvk⟩; rw [hparse_eq] at hp; cases hp; exact ⟨hr_eq, hvk⟩
        · rintro ⟨hr_eq, hvk⟩; exact ⟨_, hparse_eq, hr_eq, hvk⟩
      by_cases hr_ok : reconstructRootSpec (BlincsShapeProof.parsedHeaderToSpec (toFlagHdr hdr))
          (bytesToList x) (sliceToList sig) = bytesToList expected_root
      · have heq16_1 : eq16 = true := by rw [heq16, hroot, beq_iff_eq]; exact hr_ok
        simp only [heq16_1, ↓reduceIte, hct24_eq', bind_ok]
        by_cases hvk : vkCommit24 (BlincsShapeProof.parsedHeaderToSpec (toFlagHdr hdr)).p
            (reconstructRootSpec (BlincsShapeProof.parsedHeaderToSpec (toFlagHdr hdr))
              (bytesToList x) (sliceToList sig))
            (BlincsShapeProof.parsedHeaderToSpec (toFlagHdr hdr)).shape.raw = bytesToList vk
        · have hok : okCond := hok_iff.mpr ⟨hr_ok, hvk⟩
          have heq24_1 : eq24 = true := by rw [heq24, hcvk, beq_iff_eq]; exact hvk
          simp only [heq24_1, hok, ↓reduceIte, massert]
        · have hnok : ¬ okCond := fun h => hvk (hok_iff.mp h).2
          have heq24_0 : eq24 = false := by rw [heq24, hcvk]; exact beq_false_of_ne hvk
          simp only [heq24_0, hnok, ↓reduceIte, massert, Bool.false_eq_true]
      · have hnok : ¬ okCond := fun h => hr_ok (hok_iff.mp h).1
        have heq16_0 : eq16 = false := by rw [heq16, hroot]; exact beq_false_of_ne hr_ok
        simp only [heq16_0, hnok, ↓reduceIte, bind_ok, massert, Bool.false_eq_true]
  cases glitch_pair with
  | none =>
    have hrun : blincs.finalize_and_verify_sig_with S vk expected_root x sig none =
        if okCond then ok () else fail Error.assertionFailure := by
      unfold blincs.finalize_and_verify_sig_with
      simp only [bind_ok]
      exact hbody
    constructor
    · intro ⟨_, hok⟩; rw [hrun]; simp only [hok, ↓reduceIte]
    · intro hnot
      have hnok : ¬ okCond := fun h => hnot ⟨(fun _ _ h' => by cases h'), h⟩
      rw [hrun]; simp only [hnok, ↓reduceIte]
  | some pair =>
    rcases pair with ⟨d1, d2⟩
    rcases wp_exists_ok (rust_ct_eq_bytes_spec d1.to_slice d2.to_slice) with ⟨eqb, hct_eq, heqb⟩
    have hsl_eq : (sliceToList d1.to_slice = sliceToList d2.to_slice) ↔ (bytesToList d1 = bytesToList d2) := by
      simp [sliceToList, bytesToList, Array.to_slice]
    let guardAct : Result (Option (Array Std.U8 32#usize × Array Std.U8 32#usize)) := do
      let s ← lift (Array.to_slice d1)
      let s1 ← lift (Array.to_slice d2)
      let b ← blincs.params.ct_eq_bytes s s1
      massert (b = true)
      ok (some (d1, d2))
    let mainAct : Result Unit := do
      let o ← blincs.blincs_verify.verified_path.parse_and_validate_header sig
      let ok1 ← match o with
        | none => ok false
        | some hdr => do
          let root ← blincs.blincs_verify.verified_path.reconstruct_root_from_x_with S.blincs_verifybackendVerifyBackendInst hdr x sig
          let a ← blincs.blincs_verify.shape.Shape.to_bytes hdr.shape
          let candidate_vk ← blincs.blincs_verify.verified_path.compute_vk_with S.blincs_verifybackendVerifyBackendInst hdr.p root a
          let b ← S.ct_eq_16 root expected_root
          if b then S.blincs_verifybackendVerifyBackendInst.ct_eq_24 candidate_vk vk else ok false
      massert ok1
    have hsplit : blincs.finalize_and_verify_sig_with S vk expected_root x sig (some (d1, d2)) =
        (do let _ ← guardAct; mainAct) := rfl
    have hrun_eq : bytesToList d1 = bytesToList d2 →
        blincs.finalize_and_verify_sig_with S vk expected_root x sig (some (d1, d2)) =
          if okCond then ok () else fail Error.assertionFailure := by
      intro heq
      have heqb1 : eqb = true := by rw [heqb, decide_eq_true_eq, hsl_eq]; exact heq
      have hguard : guardAct = ok (some (d1, d2)) := by
        simp only [guardAct, Std.lift, bind_ok, hct_eq, heqb1, massert, ↓reduceIte]
      rw [hsplit, hguard]; simp only [bind_ok]; exact hbody
    have hrun_ne : bytesToList d1 ≠ bytesToList d2 →
        blincs.finalize_and_verify_sig_with S vk expected_root x sig (some (d1, d2)) = fail Error.assertionFailure := by
      intro hne
      have heqb0 : eqb = false := by rw [heqb, decide_eq_false_iff_not, hsl_eq]; exact hne
      have hguard : guardAct = fail Error.assertionFailure := by
        simp only [guardAct, Std.lift, bind_ok, hct_eq, heqb0, massert, Bool.false_eq_true, ↓reduceIte, bind_fail]
      rw [hsplit, hguard]; simp only [bind_fail]
    constructor
    · intro ⟨hgl, hok⟩
      rw [hrun_eq (hgl d1 d2 rfl)]; simp only [hok, ↓reduceIte]
    · intro hnot
      by_cases hgl : bytesToList d1 = bytesToList d2
      · have hnok : ¬ okCond := fun h => hnot ⟨fun x1 x2 hx => by cases hx; exact hgl, h⟩
        rw [hrun_eq hgl]; simp only [hnok, ↓reduceIte]
      · exact hrun_ne hgl

/-! ### 6. `assemble_once_with` (C1 Checks), `sign_into_with`, & End-to-End Signer-to-Verifier Round-Trip -/

private theorem array_preserve_drop_take {n : Std.Usize} (a1 a2 : Array Std.U8 n)
    (lo hi a len : Nat) (hdisj : a + len ≤ lo ∨ hi ≤ a)
    (hfr : ∀ idx (hidx : idx < n.val), (idx < lo ∨ hi ≤ idx) →
      a2.val[idx]'(by rw [a2.property]; exact hidx) = a1.val[idx]'(by rw [a1.property]; exact hidx)) :
    ((bytesToList a2).drop a).take len = ((bytesToList a1).drop a).take len := by
  apply List.ext_getElem
  · simp [bytesToList, a1.property, a2.property]
  · intro k hk1 hk2
    have hkl : k < len ∧ a + k < n.val := by
      simp [bytesToList, a2.property] at hk1; omega
    simp only [bytesToList, List.getElem_take, List.getElem_drop, List.getElem_map]
    exact congrArg u8ToUInt8 (hfr (a + k) hkl.2 (by omega))

set_option maxHeartbeats 800000 in
/-- Core signature-assembly theorem: given a valid Official Embedded `[9, 13]` `CompactSigningKey`
    and `(r, x)`, `assemble_once_with` passes BOTH C2 (`ct_eq_16 sub_root cached_sub`) and C1
    (`ct_eq_24 computed_vk self.vk`) WITHOUT panicking and produces the exact canonical
    4,756-byte signature layout matching `(entropy, r, x)`. -/
theorem rust_compact_assemble_once_with_spec {T : Type _}
    (S : blincs.backend.SignBackend T) (hS : SignBackendSound S)
    (entropy : List UInt8) (csk : blincs.compact.CompactSigningKey)
    (hcsk : CompactKeyValid entropy csk)
    (r x : Array Std.U8 32#usize) (out : Array Std.U8 4756#usize) :
    let P := derivePSpec entropy compactShape4
    let skTree := deriveSkTreeSpec entropy compactShape4
    let sel := parseSelectorSpec (bytesToList x) compactShapeSpec
    let xs := sel.1
    let j := sel.2
    let leaf0 := j % 512
    let tree0 := j / 512
    let leaf1 := tree0
    let forsRoot := forsRootSpec skTree P j
    let l0Root := htNodeSpec skTree P 0 tree0 9 9 0
    blincs.compact.CompactSigningKey.assemble_once_with S csk r x out ⦃ sig =>
      (bytesToList sig).length = 4756 ∧
      (bytesToList sig).take 4 = compactShape4 ∧
      ((bytesToList sig).drop 4).take 32 = P ∧
      ((bytesToList sig).drop 36).take 32 = bytesToList r ∧
      (∀ i, i < 11 → ((bytesToList sig).drop (68 + i * 16)).take 16 = forsSecretSpec skTree j i (xs.getD i 0)) ∧
      (∀ i h, i < 11 → h < 12 →
        ((bytesToList sig).drop (68 + ((h + 1) * 11 + i) * 16)).take 16 =
          forsTreeNodeSpec skTree P j i h ((xs.getD i 0 / 2 ^ h) ^^^ 1)) ∧
      (∀ c, c < 64 → ((bytesToList sig).drop (2356 + c * 16)).take 16 = wotsSignElemSpec skTree P 0 (tree0 * 512 + leaf0) forsRoot c) ∧
      (∀ h, h < 9 → ((bytesToList sig).drop (3380 + h * 16)).take 16 = htNodeSpec skTree P 0 tree0 9 h ((leaf0 / 2 ^ h) ^^^ 1)) ∧
      (∀ c, c < 64 → ((bytesToList sig).drop (3524 + c * 16)).take 16 = wotsSignElemSpec skTree P 1 leaf1 l0Root c) ∧
      (∀ h, h < 13 → ((bytesToList sig).drop (4548 + h * 16)).take 16 = htNodeSpec skTree P 1 0 13 h ((leaf1 / 2 ^ h) ^^^ 1)) ⦄ := by
  rcases hcsk with ⟨hcs, hshape, hP, hskTree, hskPrf, hvk, _hcache0, hcache⟩
  unfold blincs.compact.CompactSigningKey.assemble_once_with
    blincs.params.SecretKey.public_seed
    blincs.blincs_verify.shape.Shape.to_bytes
  have hmax := usize_max_ge
  have hnb := usize_numBits_ge32
  have hU64 : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
  have hK32 : blincs.blincs_verify.shape.KEY_LEN = 32#usize := by unfold blincs.blincs_verify.shape.KEY_LEN; rfl
  have hN : blincs.blincs_verify.shape.N = 16#usize := by unfold blincs.blincs_verify.shape.N; rfl
  have hBH : blincs.blincs_verify.shape.BASE_HEADER_LEN = 68#usize := by unfold blincs.blincs_verify.shape.BASE_HEADER_LEN; rfl
  have hmin : blincs.params.COMPACT_CACHE_MIN_H = 6#usize := by
    unfold blincs.params.COMPACT_CACHE_MIN_H blincs.params.MIN_CACHE_CUT_H; rfl
  have hs4_bytes : bytesToList embeddedShapeVal.raw = compactShape4 := by
    unfold embeddedShapeVal compactShape4 bytesToList; decide
  step with rust_shape_embedded_spec as ⟨emb_s, hemb_s⟩
  subst hemb_s
  step as ⟨s0, hs0⟩; step as ⟨out1, hout1⟩
  step as ⟨s1, hs1⟩; step as ⟨out2, hout2⟩
  step as ⟨s2, hs2⟩; step as ⟨out3, hout3⟩
  step as ⟨s3, hs3⟩; step as ⟨out_hdr, hout_hdr⟩
  -- Header copy loop `assemble_once_with_loop0` (`P` at `4..36`, `r` at `36..68`):
  have hloop0 :
      blincs.compact.CompactSigningKey.assemble_once_with_loop0 r out_hdr csk.sk.p 0#usize ⦃ o4 =>
        (bytesToList o4).take 4 = compactShape4 ∧
        ((bytesToList o4).drop 4).take 32 = bytesToList csk.sk.p ∧
        ((bytesToList o4).drop 36).take 32 = bytesToList r ⦄ := by
    unfold blincs.compact.CompactSigningKey.assemble_once_with_loop0
    apply loop.spec_decr_nat
      (inv := fun s => ∃ (hi : s.2.val ≤ 32),
        (∀ k (hk : k < 4),
          s.1.val[k]'(by have hp : s.1.val.length = 4756 := s.1.property; omega) =
            embeddedShapeVal.raw.val[k]'(by
              have hp : embeddedShapeVal.raw.val.length = 4 :=
                embeddedShapeVal.raw.property
              omega)) ∧
        (∀ k (hk : k < s.2.val),
          s.1.val[4 + k]'(by have hp : s.1.val.length = 4756 := s.1.property; omega) =
            csk.sk.p.val[k]'(by have hp : csk.sk.p.val.length = 32 := csk.sk.p.property; omega)) ∧
        (∀ k (hk : k < s.2.val),
          s.1.val[36 + k]'(by have hp : s.1.val.length = 4756 := s.1.property; omega) =
            r.val[k]'(by have hp : r.val.length = 32 := r.property; omega)))
      (measure := fun s => 32 - s.2.val)
    · intro ⟨cur, i⟩ ⟨hi, hh4, hpk, hrk⟩
      dsimp only at hi hh4 hpk hrk
      unfold blincs.compact.CompactSigningKey.assemble_once_with_loop0.body
      rw [hK32]
      by_cases hlt : i < 32#usize
      · simp only [hlt, ↓reduceIte]; have hiv : i.val < 32 := hlt
        step as ⟨b1, hb1⟩; step as ⟨i2, hi2⟩; step as ⟨o1, ho1⟩
        step as ⟨b2, hb2⟩; step as ⟨i4, hi4⟩; step as ⟨o2, ho2⟩
        step as ⟨i5, hi5⟩
        refine ⟨⟨by omega, ?_, ?_, ?_⟩, by omega⟩
        · intro k hk
          rw [ho2, ho1]; simp only [Array.set_val_eq, List.getElem_set_ne (by omega : i4.val ≠ k),
            List.getElem_set_ne (by omega : i2.val ≠ k)]; exact hh4 k hk
        · intro k hk
          rw [ho2, ho1]; simp only [Array.set_val_eq, List.getElem_set_ne (by omega : i4.val ≠ 4 + k)]
          by_cases hki : k = i.val
          · subst hki; simp only [show i2.val = 4 + i.val by omega, List.getElem_set_self, hb1]
          · simp only [List.getElem_set_ne (by omega : i2.val ≠ 4 + k)]; exact hpk k (by omega)
        · intro k hk
          rw [ho2]; simp only [Array.set_val_eq]
          by_cases hki : k = i.val
          · subst hki; simp only [show i4.val = 36 + i.val by omega, List.getElem_set_self, hb2]
          · simp only [List.getElem_set_ne (by omega : i4.val ≠ 36 + k), ho1, Array.set_val_eq,
              List.getElem_set_ne (by omega : i2.val ≠ 36 + k)]; exact hrk k (by omega)
      · simp only [hlt, ↓reduceIte]; apply wp_ok
        have hi32 : i.val = 32 := by scalar_tac
        refine ⟨?_, ?_, ?_⟩
        · rw [← hs4_bytes]; apply List.ext_getElem
          · simp [bytesToList, cur.property, embeddedShapeVal.raw.property]
          · intro k h1 h2
            have hk : k < 4 := by simp [bytesToList, cur.property] at h1; omega
            simp only [bytesToList, List.getElem_take, List.getElem_map]; exact congrArg u8ToUInt8 (hh4 k hk)
        · apply List.ext_getElem
          · simp [bytesToList, cur.property, csk.sk.p.property]
          · intro k h1 h2
            have hk : k < 32 := by simp [bytesToList, cur.property] at h1; omega
            simp only [bytesToList, List.getElem_take, List.getElem_drop, List.getElem_map]; exact congrArg u8ToUInt8 (hpk k (by omega))
        · apply List.ext_getElem
          · simp [bytesToList, cur.property, r.property]
          · intro k h1 h2
            have hk : k < 32 := by simp [bytesToList, cur.property] at h1; omega
            simp only [bytesToList, List.getElem_take, List.getElem_drop, List.getElem_map]; exact congrArg u8ToUInt8 (hrk k (by omega))
    · refine ⟨by scalar_tac, ?_, fun _ hk => by scalar_tac, fun _ hk => by scalar_tac⟩
      intro k hk
      have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hcases with rfl | rfl | rfl | rfl <;>
        simp [hout_hdr, hout3, hout2, hout1, hs0, hs1, hs2, hs3, Array.set_val_eq]
  step with hloop0 as ⟨out4, ho4_sh, ho4_p, ho4_r⟩
  -- Parse selector `(fors_idx, j)`:
  rw [parse_selector_bridge]
  step with BlincsCodingProof.rust_parse_selector_spec x (toFlagShape embeddedShapeVal)
    embedded_shape_valid as ⟨fors_idx, j, hfi_map, hj_eq, hj_lt46, hfi_lt⟩
  rw [embedded_shape_spec] at hfi_map hj_eq
  have hj_lt22 : j.val < 2 ^ 22 := by
    rw [hj_eq]; unfold parseSelectorSpec; dsimp only
    exact Nat.mod_lt _ (by decide)
  have hfi_getD : ∀ i (hi : i < 11),
      (fors_idx.val[i]'(by rw [fors_idx.property]; exact hi)).val =
        (parseSelectorSpec (bytesToList x) compactShapeSpec).1.getD i 0 := by
    intro i hi
    have h1 := congrArg (fun l => l[i]?) hfi_map
    have hlen1 : i < (fors_idx.val.map (fun w => w.val)).length := by simp [fors_idx.property]; exact hi
    rw [List.getElem?_eq_getElem hlen1, List.getElem_map] at h1
    simp only [List.getD, ← h1, Option.getD_some]
  -- FORS sign (`68 .. 2356`):
  step as ⟨sl0, back0, hsl0, hback0⟩
  rw [hBH]
  have hbound_fors : (68#usize).val + 2288 ≤ sl0.val.length := by rw [hsl0, out4.property]; decide
  step with rust_fors_sign_compact_with_spec S hS csk.sk j fors_idx sl0 68#usize
    hj_lt46 hfi_lt hbound_fors as ⟨fors_root, sl1, hsl1_len, hfors_root, hfors_sec, hfors_auth, hfors_fr⟩
  step with fors_section_len_spec as ⟨fslen, hfslen⟩
  step as ⟨off, hoff⟩
  have hoff_v : off.val = 2356 := by omega
  -- Split `j` into `(leaf0, tree0, leaf1)` (`h_0 = 9`, `h_1 = 13`):
  step with emb_h0_spec as ⟨eh0, heh0⟩
  step as ⟨sh0, hsh0, _⟩; step as ⟨m0, hm0⟩; step as ⟨j_l0, _, hj_l0_bv⟩; step as ⟨leaf0, hleaf0⟩
  step as ⟨tree0, htree0⟩; step as ⟨leaf1, hleaf1⟩; step as ⟨eh0_u8, heh0_u8⟩
  have hm0_v : m0.val = 511 := by
    have h1 : sh0.val = (1 <<< eh0.val) % U64.size := hsh0
    rw [Nat.shiftLeft_eq, Nat.one_mul, heh0, hU64, Nat.mod_eq_of_lt (by decide)] at h1; omega
  have hleaf0_v : leaf0.val = j.val % 512 := by
    have h1 := congrArg BitVec.toNat hj_l0_bv
    rw [BitVec.toNat_and] at h1
    change j_l0.val = j.val &&& m0.val at h1
    rw [hm0_v, show (511 : Nat) = 2 ^ 9 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod] at h1
    have hlt512 : j_l0.val < 512 := by rw [h1]; exact Nat.mod_lt _ (by decide)
    rw [hleaf0, ucast_usize_val _ (by omega)]; exact h1
  have htree0_v : tree0.val = j.val / 512 := by
    have h1 : tree0.val = j.val >>> eh0.val := htree0
    rw [Nat.shiftRight_eq_div_pow, heh0] at h1; exact h1
  have hleaf1_v : leaf1.val = tree0.val := by
    have : tree0.val < 8192 := by omega
    rw [hleaf1, ucast_usize_val _ (by omega)]
  have heh0_u8_v : eh0_u8.val = 9 := by rw [heh0_u8, ucast_u8_val _ (by omega), heh0]
  let out5 := back0 sl1
  have hout5_val : out5.val = sl1.val := by
    simp only [out5, hback0]; exact Array.from_slice_val out4 sl1 (by rw [hsl1_len, hsl0, out4.property])
  have ho5_fr : ∀ idx (hidx : idx < 4756), (idx < 68 ∨ 2356 ≤ idx) →
      out5.val[idx]'(by rw [out5.property]; exact hidx) = out4.val[idx]'(by rw [out4.property]; exact hidx) := by
    intro idx hidx hcond
    have h1 := hfors_fr idx (by rw [hsl0, out4.property]; exact hidx) (by omega)
    simpa only [hout5_val, hsl0] using h1
  -- Layer 0 (`h = 9`, `2356 .. 3524`):
  step as ⟨sl2, back1, hsl2, hback1⟩
  have h29 : (2 : Nat) ^ 9 = 512 := by decide
  have hq0 : tree0.val * 2 ^ eh0_u8.val + 2 ^ eh0_u8.val < 2 ^ 46 := by
    rw [heh0_u8_v, h29]; omega
  have h0u_val : (0#usize).val = 0 := rfl
  have h9u_val : (9#usize).val = 9 := rfl
  have h0_lay : (0#u8).val < 4 := by decide
  have h0_sh1 : 1 ≤ (9#usize).val := by rw [h9u_val]; decide
  have h0_sh2 : (9#usize).val ≤ eh0_u8.val := by rw [h9u_val, heh0_u8_v]
  have h0_hl : eh0_u8.val ≤ 14 := by rw [heh0_u8_v]; decide
  have h0_sub : (0#usize).val < 2 ^ (eh0_u8.val - (9#usize).val) := by rw [h0u_val, h9u_val, heh0_u8_v]; decide
  have h0_tgt : leaf0.val < 2 ^ (9#usize).val := by rw [h9u_val, h29, hleaf0_v]; exact Nat.mod_lt _ (by decide)
  have h0_bnd : off.val + 1024 + (9#usize).val * 16 ≤ sl2.val.length := by
    have hp : out5.val.length = 4756 := out5.property; rw [hsl2, hp, hoff_v, h9u_val]; decide
  step with rust_sign_subtree_compact_with_spec 9#usize S hS csk 0#u8 tree0 eh0_u8 0#usize leaf0 fors_root sl2 off
    h0_lay h0_sh1 h0_sh2 h0_hl h0_sub hq0 h0_tgt h0_bnd as ⟨l0_root, sl3, hsl3_len, hl0_root, hl0_wots, hl0_auth, hl0_fr⟩
  rw [hN]; step as ⟨i10, hi10⟩; step with wots_layer_len_spec as ⟨wlen1, hwlen1⟩
  step as ⟨i12, hi12⟩; step as ⟨off1, hoff1⟩
  have hi10_v : i10.val = 144 := by have h16u : (16#usize).val = 16 := rfl; omega
  have hoff1_v : off1.val = 3524 := by omega
  let out6 := back1 sl3
  have hout6_val : out6.val = sl3.val := by
    simp only [out6, hback1]; exact Array.from_slice_val out5 sl3 (by rw [hsl3_len, hsl2, out5.property])
  have ho6_fr : ∀ idx (hidx : idx < 4756), (idx < 2356 ∨ 3524 ≤ idx) →
      out6.val[idx]'(by rw [out6.property]; exact hidx) = out5.val[idx]'(by rw [out5.property]; exact hidx) := by
    intro idx hidx hcond
    have h1 := hl0_fr idx (by rw [hsl2, out5.property]; exact hidx) (by omega)
    simpa only [hout6_val, hsl2] using h1
  -- Layer 1 lower subtree (`SUB_H = 6`, `3524 .. 4644`):
  rw [hmin]
  step as ⟨sub_idx, hsub_idx⟩
  have hsub_v : sub_idx.val = leaf1.val / 64 := by
    have h1 : sub_idx.val = leaf1.val >>> 6 := hsub_idx
    rw [Nat.shiftRight_eq_div_pow] at h1; exact h1
  step with compact_cache_sub_leaves_spec as ⟨sub_leaves, hsub_leaves⟩
  step as ⟨sub_mask, hsub_mask⟩
  step as ⟨loc_tgt, _, hloc_tgt_bv⟩
  have hloct_v : loc_tgt.val = leaf1.val % 64 := by
    have h1 := congrArg BitVec.toNat hloc_tgt_bv
    rw [BitVec.toNat_and] at h1
    change loc_tgt.val = leaf1.val &&& sub_mask.val at h1
    rw [show sub_mask.val = 2 ^ 6 - 1 by omega, Nat.and_two_pow_sub_one_eq_mod] at h1; exact h1
  step with emb_h1_spec as ⟨eh1, heh1⟩
  step as ⟨eh1_u8, heh1_u8⟩
  have heh1_u8_v : eh1_u8.val = 13 := by rw [heh1_u8, ucast_u8_val _ (by omega), heh1]
  step as ⟨sl5, back2, hsl5, hback2⟩
  have h6u_val : (6#usize).val = 6 := rfl
  have h1_lay : (1#u8).val < 4 := by decide
  have h1_sh1 : 1 ≤ (6#usize).val := by rw [h6u_val]; decide
  have h1_sh2 : (6#usize).val ≤ eh1_u8.val := by rw [h6u_val, heh1_u8_v]; decide
  have h1_hl : eh1_u8.val ≤ 14 := by rw [heh1_u8_v]; decide
  have h1_sub : sub_idx.val < 2 ^ (eh1_u8.val - (6#usize).val) := by rw [heh1_u8_v, h6u_val]; omega
  have h1_q : (0#u64).val * 2 ^ eh1_u8.val + 2 ^ eh1_u8.val < 2 ^ 46 := by
    have h0u64 : (0#u64).val = 0 := rfl; rw [h0u64, heh1_u8_v]; decide
  have h1_tgt : loc_tgt.val < 2 ^ (6#usize).val := by rw [h6u_val, hloct_v]; exact Nat.mod_lt _ (by decide)
  have h1_bnd : off1.val + 1024 + (6#usize).val * 16 ≤ sl5.val.length := by
    have hp : out6.val.length = 4756 := out6.property; rw [hsl5, hp, hoff1_v, h6u_val]; decide
  step with rust_sign_subtree_compact_with_spec 6#usize S hS csk 1#u8 0#u64 eh1_u8 sub_idx loc_tgt l0_root sl5 off1
    h1_lay h1_sh1 h1_sh2 h1_hl h1_sub h1_q h1_tgt h1_bnd as ⟨sub_root, sl6, hsl6_len, hsub_root, hl1_wots, hl1_auth_lo, hl1_fr⟩
  let out7 := back2 sl6
  have hout7_val : out7.val = sl6.val := by
    simp only [out7, hback2]; exact Array.from_slice_val out6 sl6 (by rw [hsl6_len, hsl5, out6.property])
  have ho7_fr : ∀ idx (hidx : idx < 4756), (idx < 3524 ∨ 4644 ≤ idx) →
      out7.val[idx]'(by rw [out7.property]; exact hidx) = out6.val[idx]'(by rw [out6.property]; exact hidx) := by
    intro idx hidx hcond
    have h1 := hl1_fr idx (by rw [hsl5, out6.property]; exact hidx) (by omega)
    simpa only [hout7_val, hsl5] using h1
  -- C2 check: `ct_eq_16 sub_root self.cache[heap_slot(13, 6, sub_idx)]`
  have hcs1 : (6#usize).val ≤ eh1.val := by rw [h6u_val, heh1]; decide
  have hcs2 : eh1.val - (6#usize).val ≤ 14 := by rw [h6u_val, heh1]; decide
  have hcs3 : sub_idx.val < 2 ^ (eh1.val - (6#usize).val) := by rw [h6u_val, heh1]; omega
  step with rust_heap_slot_spec eh1 6#usize sub_idx hcs1 hcs2 hcs3 as ⟨cslot, hcslot⟩
  have hcslot_eq : cslot.val = 2 ^ (13 - 6) + sub_idx.val := by rw [hcslot, heh1]
  have hcslot_lt : cslot.val < 256 := by omega
  step as ⟨cached_sub, hcached_sub⟩
  have hsub_match : bytesToList sub_root = bytesToList cached_sub := by
    rw [hsub_root, hskTree, hP, heh1_u8_v]
    have hca := hcache 6 sub_idx.val (by decide) (by decide) (by omega)
    rw [hcached_sub]
    simp only [hcslot_eq] at hca ⊢
    exact hca.symm
  step with hS.ct_eq_16_spec sub_root cached_sub as ⟨b_c1, hb_c1⟩
  have hb_c1_true : b_c1 = true := by rw [hb_c1]; simp [hsub_match]
  simp only [hb_c1_true, massert, ↓reduceIte, bind_ok]
  step as ⟨auth1_off, hauth1_off⟩
  have ha1_v : auth1_off.val = 4548 := by omega
  -- Upper L1 auth copy loop `assemble_once_with_loop1` (`h = 6..12`, `4644 .. 4756`):
  have hloop1 :
      blincs.compact.CompactSigningKey.assemble_once_with_loop1 eh1 csk.cache out7 auth1_off sub_idx 6#usize ⦃ o8 =>
        (∀ h (hh1 : 6 ≤ h) (hh2 : h < 13),
          ((bytesToList o8).drop (4548 + h * 16)).take 16 =
            htNodeSpec (deriveSkTreeSpec entropy compactShape4)
              (derivePSpec entropy compactShape4) 1 0 13 h ((leaf1.val / 2 ^ h) ^^^ 1)) ∧
        (∀ idx (hidx : idx < 4756), idx < 4644 →
          o8.val[idx]'(by rw [o8.property]; exact hidx) = out7.val[idx]'(by rw [out7.property]; exact hidx)) ⦄ := by
    unfold blincs.compact.CompactSigningKey.assemble_once_with_loop1
    apply loop.spec_decr_nat
      (inv := fun s => ∃ (hh1 : 6 ≤ s.2.2.val) (hh2 : s.2.2.val ≤ 13),
        s.2.1.val = leaf1.val / 2 ^ s.2.2.val ∧
        (∀ h (hlo : 6 ≤ h) (hhi : h < s.2.2.val),
          ((bytesToList s.1).drop (4548 + h * 16)).take 16 =
            htNodeSpec (deriveSkTreeSpec entropy compactShape4)
              (derivePSpec entropy compactShape4) 1 0 13 h ((leaf1.val / 2 ^ h) ^^^ 1)) ∧
        (∀ idx (hidx : idx < 4756), idx < 4644 →
          s.1.val[idx]'(by rw [s.1.property]; exact hidx) = out7.val[idx]'(by rw [out7.property]; exact hidx)))
      (measure := fun s => 13 - s.2.2.val)
    · intro ⟨cur, idx_up, h⟩ ⟨hh1, hh2, hup, hhi_auth, hlo_fr⟩
      dsimp only at hh1 hh2 hup hhi_auth hlo_fr
      unfold blincs.compact.CompactSigningKey.assemble_once_with_loop1.body
      by_cases hlt : h < eh1
      · simp only [hlt, ↓reduceIte, hN]; have hhv : h.val < 13 := by have : h.val < eh1.val := hlt; omega
        have hup_lt : idx_up.val < 2 ^ (13 - h.val) := by
          have hpow : 2 ^ h.val * 2 ^ (13 - h.val) = 8192 := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
          rw [hup]; exact Nat.div_lt_of_lt_mul (by omega)
        step as ⟨sib_i, _, hsib_bv⟩
        have hsib_v : sib_i.val = (leaf1.val / 2 ^ h.val) ^^^ 1 := by
          have h1 := congrArg BitVec.toNat hsib_bv
          rw [BitVec.toNat_xor] at h1
          change sib_i.val = idx_up.val ^^^ 1 at h1
          rw [h1, hup]
        have hsib_lt : sib_i.val < 2 ^ (13 - h.val) := by
          rw [hsib_v, ← hup]; exact nat_xor_one_lt_pow (by omega) hup_lt
        step with rust_heap_slot_spec eh1 h sib_i (by omega) (by omega) (by rw [heh1]; exact hsib_lt) as ⟨hslot, hhslot⟩
        have hhslot_lt : hslot.val < 256 := by
          have : 2 ^ (13 - h.val) ≤ 128 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 13 - h.val ≤ 7)
          rw [hhslot, heh1]; omega
        step as ⟨sib_nd, hsib_nd⟩
        step as ⟨sl, back, hsl, hback⟩
        step as ⟨i3, hi3⟩; step as ⟨woff, hwoff⟩
        have hwoff_v : woff.val = 4548 + h.val * 16 := by omega
        have hcur_len : cur.val.length = 4756 := cur.property
        step with rust_write_node16_spec sl woff sib_nd (by rw [hsl, hcur_len]; omega) as ⟨sl1, hlen1, hwr1, hfr1⟩
        step as ⟨idx_up1, hidx_up1⟩
        step as ⟨h1, hh1'⟩
        have hup1_v : idx_up1.val = leaf1.val / 2 ^ (h.val + 1) := by
          have hsh : idx_up1.val = idx_up.val >>> 1 := hidx_up1
          rw [Nat.shiftRight_eq_div_pow, Nat.pow_one, hup, Nat.div_div_eq_div_mul, ← Nat.pow_succ] at hsh; exact hsh
        let cur1 := back sl1
        have hcur1_val : cur1.val = sl1.val := by
          simp only [cur1, hback]; exact Array.from_slice_val cur sl1 (by rw [hlen1, hsl, cur.property])
        refine ⟨⟨by omega, by omega, ?_, ?_, ?_⟩, by omega⟩
        · rw [hh1']; exact hup1_v
        · intro k hk1 hk2
          by_cases hkh : k = h.val
          · subst hkh
            have ht := slice_take16_eq_bytesToList (s := sl1) (off := woff.val) (node := sib_nd) (by rw [hlen1, hsl, hcur_len]; omega) hwr1
            have hcur1_bl : bytesToList cur1 = sliceToList sl1 := by unfold bytesToList sliceToList; rw [hcur1_val]
            rw [hcur1_bl, show 4548 + h.val * 16 = woff.val by omega, ht, hsib_nd]
            have hca := hcache h.val sib_i.val hh1 (by omega) hsib_lt
            have hidx_eq : hslot.val = 2 ^ (13 - h.val) + sib_i.val := by rw [hhslot, heh1]
            simp only [hidx_eq, hsib_v] at hca ⊢
            exact hca
          · have hsame : ((bytesToList cur1).drop (4548 + k * 16)).take 16 =
                ((bytesToList cur).drop (4548 + k * 16)).take 16 := by
              apply array_preserve_drop_take cur cur1 woff.val (woff.val + 16) (4548 + k * 16) 16
                (by by_cases hlt' : k < h.val <;> omega)
              intro idx hidx hout
              have h1 := hfr1 idx (by rw [hsl, hcur_len]; exact hidx) hout
              simpa only [hcur1_val, hsl] using h1
            rw [hsame]; exact hhi_auth k hk1 (by omega)
        · intro idx hidx hlt_4644
          have h1 := hfr1 idx (by rw [hsl, hcur_len]; exact hidx) (Or.inl (by omega))
          have h2 : cur1.val[idx]'(by rw [cur1.property]; exact hidx) = cur.val[idx]'(by rw [cur.property]; exact hidx) := by
            simpa only [hcur1_val, hsl] using h1
          rw [h2]; exact hlo_fr idx hidx hlt_4644
      · simp only [hlt, ↓reduceIte]; apply wp_ok
        have hh13 : h.val = 13 := by have : ¬ (h.val < eh1.val) := hlt; omega
        exact ⟨fun k hk1 hk2 => hhi_auth k hk1 (by omega), hlo_fr⟩
    · refine ⟨by rw [h6u_val], by rw [h6u_val]; decide, ?_, fun _ h1 h2 => by scalar_tac, fun _ _ _ => rfl⟩
      exact hsub_v
  refine WP.spec_mono hloop1 (fun out8 ⟨ho8_hi, ho8_fr⟩ => ?_)
  -- Assemble all 10 canonical slice predicates on `out8` via `array_preserve_drop_take`:
  have h4756 : (4756#usize).val = 4756 := rfl
  have hfr_o7_o8 : ∀ a len, a + len ≤ 4644 → ((bytesToList out8).drop a).take len = ((bytesToList out7).drop a).take len :=
    fun a len h => array_preserve_drop_take out7 out8 4644 4756 a len (Or.inl h) (fun idx hidx hc => by
      have : idx < 4644 := by omega
      exact ho8_fr idx hidx this)
  have hfr_o6_o7 : ∀ a len, a + len ≤ 3524 → ((bytesToList out7).drop a).take len = ((bytesToList out6).drop a).take len :=
    fun a len h => array_preserve_drop_take out6 out7 3524 4644 a len (Or.inl h) ho7_fr
  have hfr_o5_o6 : ∀ a len, a + len ≤ 2356 → ((bytesToList out6).drop a).take len = ((bytesToList out5).drop a).take len :=
    fun a len h => array_preserve_drop_take out5 out6 2356 3524 a len (Or.inl h) ho6_fr
  have hfr_o4_o5 : ∀ a len, a + len ≤ 68 → ((bytesToList out5).drop a).take len = ((bytesToList out4).drop a).take len :=
    fun a len h => array_preserve_drop_take out4 out5 68 2356 a len (Or.inl h) ho5_fr
  have hbl5 : bytesToList out5 = sliceToList sl1 := by unfold bytesToList sliceToList; rw [hout5_val]
  have hbl6 : bytesToList out6 = sliceToList sl3 := by unfold bytesToList sliceToList; rw [hout6_val]
  have hbl7 : bytesToList out7 = sliceToList sl6 := by unfold bytesToList sliceToList; rw [hout7_val]
  refine ⟨by simp [bytesToList, out8.property], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := hfr_o7_o8 0 4 (by decide); rw [hfr_o6_o7 0 4 (by decide),
      hfr_o5_o6 0 4 (by decide), hfr_o4_o5 0 4 (by decide)] at this
    simpa only [List.drop_zero] using this.trans ho4_sh
  · rw [hfr_o7_o8 4 32 (by decide), hfr_o6_o7 4 32 (by decide),
      hfr_o5_o6 4 32 (by decide), hfr_o4_o5 4 32 (by decide), ho4_p, hP]
  · rw [hfr_o7_o8 36 32 (by decide), hfr_o6_o7 36 32 (by decide),
      hfr_o5_o6 36 32 (by decide), hfr_o4_o5 36 32 (by decide), ho4_r]
  · intro i hi
    rw [hfr_o7_o8 (68 + i * 16) 16 (by omega), hfr_o6_o7 (68 + i * 16) 16 (by omega),
      hfr_o5_o6 (68 + i * 16) 16 (by omega), hbl5]
    rw [hfors_sec i hi, hskTree, hj_eq, hfi_getD i hi]
  · intro i h hi hh
    rw [hfr_o7_o8 (68 + ((h + 1) * 11 + i) * 16) 16 (by omega),
      hfr_o6_o7 (68 + ((h + 1) * 11 + i) * 16) 16 (by omega),
      hfr_o5_o6 (68 + ((h + 1) * 11 + i) * 16) 16 (by omega), hbl5]
    rw [hfors_auth i h hi hh, hskTree, hP, hj_eq, hfi_getD i hi]
  · intro c hc
    rw [hfr_o7_o8 (2356 + c * 16) 16 (by omega), hfr_o6_o7 (2356 + c * 16) 16 (by omega),
      hbl6, show 2356 + c * 16 = off.val + c * 16 by omega]
    rw [hl0_wots c hc, hskTree, hP, hfors_root, hskTree, hP, heh0_u8_v, htree0_v, hleaf0_v, hj_eq]
    simp
  · intro h hh
    rw [hfr_o7_o8 (3380 + h * 16) 16 (by omega), hfr_o6_o7 (3380 + h * 16) 16 (by omega),
      hbl6, show 3380 + h * 16 = off.val + 1024 + h * 16 by omega]
    rw [hl0_auth h hh, hskTree, hP, heh0_u8_v, htree0_v, hleaf0_v, hj_eq]; simp
  · intro c hc
    rw [hfr_o7_o8 (3524 + c * 16) 16 (by omega), hbl7, show 3524 + c * 16 = off1.val + c * 16 by omega]
    rw [hl1_wots c hc, hskTree, hP, hl0_root, hskTree, hP, heh0_u8_v, heh1_u8_v, hsub_v, hloct_v, hleaf1_v, htree0_v, hj_eq]
    simp only [Nat.zero_mul, Nat.zero_add, show (2 : Nat) ^ 6 = 64 by decide, Nat.mul_comm _ 64, Nat.div_add_mod]
  · intro h hh
    by_cases h6 : h < 6
    · rw [hfr_o7_o8 (4548 + h * 16) 16 (by omega), hbl7, show 4548 + h * 16 = off1.val + 1024 + h * 16 by omega]
      rw [hl1_auth_lo h h6, hskTree, hP, heh1_u8_v, hsub_v, hloct_v]
      have hidx_eq : leaf1.val / 64 * 2 ^ (6 - h) + ((leaf1.val % 64 / 2 ^ h) ^^^ 1) =
          (leaf1.val / 2 ^ h) ^^^ 1 := by
        have hpow : 64 = 2 ^ h * 2 ^ (6 - h) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
        have hdiv : leaf1.val / 2 ^ h = leaf1.val / 64 * 2 ^ (6 - h) + leaf1.val % 64 / 2 ^ h := by
          have hdm := Nat.div_add_mod leaf1.val 64
          have hpos : 0 < 2 ^ h := Nat.pow_pos (by decide)
          have hmul : 64 * (leaf1.val / 64) = 2 ^ h * (leaf1.val / 64 * 2 ^ (6 - h)) := by
            rw [hpow]; ring
          conv_lhs => rw [← hdm, hmul, Nat.mul_add_div hpos]
        have heven : (leaf1.val / 64 * 2 ^ (6 - h)) % 2 = 0 := by
          have h2 : 2 ^ (6 - h) = 2 * 2 ^ (6 - h - 1) := by
            rw [← Nat.pow_succ', show (6 - h - 1).succ = 6 - h by omega]
          rw [h2, ← Nat.mul_assoc, Nat.mul_comm (leaf1.val / 64) 2, Nat.mul_assoc]
          exact Nat.mul_mod_right 2 _
        rw [hdiv]
        have hxor_add : ∀ a b, a % 2 = 0 → (a + b) ^^^ 1 = a + (b ^^^ 1) := by
          intro a b ha
          by_cases hb : b % 2 = 0
          · rw [nat_xor_one_even _ (by omega), nat_xor_one_even _ hb]; omega
          · have hb1 : b % 2 = 1 := by omega
            rw [nat_xor_one_odd _ (by omega), nat_xor_one_odd _ hb1]; omega
        exact (hxor_add _ _ heven).symm
      rw [hidx_eq, hleaf1_v, htree0_v, hj_eq]
    · rw [ho8_hi h (by omega) hh, hleaf1_v, htree0_v, hj_eq]

/-- Shared post-preparation assembly + C1 + C2 self-verify theorem for `assemble_and_verify_with`:
    shared by BOTH one-pass `sign_into_with` AND two-pass streaming `finish_stream_sign_into_with`. -/
private theorem compact_reconstruct_root_complete
    (entropy optRand ctx msg sig : List UInt8)
    (hsig : IsCanonicalCompactSig entropy optRand ctx msg sig) :
    let P := derivePSpec entropy compactShape4
    let R := hprfSpec (deriveSkPrfSpec entropy compactShape4) optRand ctx msg
    let KMsg := deriveKMsgSpec P (compactVkSpec entropy) R compactShape4
    let DMsg := blake3Keyed KMsg (ctxFrame ctx msg)
    let X := deriveXSpec P DMsg R
    reconstructRootSpec { shape := compactShapeSpec, p := P, r := R } X sig =
      compactRootSpec entropy := by
  unfold IsCanonicalCompactSig at hsig
  dsimp only at hsig ⊢
  rcases hsig with ⟨_, _, _, _, hfors_sec, hfors_auth, hwots0, hauth0, hwots1, hauth1⟩
  let letP := derivePSpec entropy compactShape4
  let letSkTree := deriveSkTreeSpec entropy compactShape4
  let letR := hprfSpec (deriveSkPrfSpec entropy compactShape4) optRand ctx msg
  let letVk := compactVkSpec entropy
  let letKMsg := deriveKMsgSpec letP letVk letR compactShape4
  let letDMsg := blake3Keyed letKMsg (ctxFrame ctx msg)
  let letX := deriveXSpec letP letDMsg letR
  let letSel := parseSelectorSpec letX compactShapeSpec
  let letXs := letSel.1
  let letJ := letSel.2
  let letLeaf0 := letJ % 512
  let letTree0 := letJ / 512
  let letLeaf1 := letTree0
  let letForsRoot := forsRootSpec letSkTree letP letJ
  let letL0Root := htNodeSpec letSkTree letP 0 letTree0 9 9 0
  have hxs_lt : ∀ i, i < 11 → letXs.getD i 0 < 4096 := by
    intro i hi
    have hdef : letXs = (List.range 11).map (fun k => loadLE16 letX (2 * k) % 4096) := rfl
    rw [hdef]
    simp only [List.getD, List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]
    exact Nat.mod_lt _ (by decide)
  have hj_lt : letJ < 2 ^ 22 := by
    have hdef : letJ = loadLE64 letX 24 % 2 ^ compactShapeSpec.totalHeight := rfl
    rw [hdef]; exact Nat.mod_lt _ (by decide)
  have hleaf1_lt : letLeaf1 < 2 ^ 13 := by omega
  unfold reconstructRootSpec
  have hsel_eq : parseSelectorSpec letX compactShapeSpec = (letXs, letJ) := rfl
  rw [hsel_eq]; dsimp only
  rw [compactShapeSpec_headerLen]
  rw [fors_sign_verify_complete letSkTree letP sig letJ 68 letXs hxs_lt hfors_sec hfors_auth]
  unfold reconstructRootSpec.climbLayers
  simp only [show ¬ ((0 : Nat) ≥ compactShapeSpec.d) by decide, ↓reduceIte]
  have hl0 : compactShapeSpec.heights.getD 0 0 = 9 := by decide
  rw [hl0]
  have hpos0 : letJ / 2 ^ 9 * 2 ^ 9 + letJ % 2 ^ 9 = letTree0 * 512 + letLeaf0 := rfl
  rw [show 68 + 2288 = 2356 by decide, show 2356 + 1024 = 3380 by decide, hpos0]
  rw [wots_sign_verify_complete letSkTree letP letForsRoot sig 2356 0 (letTree0 * 512 + letLeaf0) hwots0]
  rw [walkHtPathSpec_complete letSkTree letP sig 3380 0 letTree0 9 letLeaf0 (by omega) hauth0]
  unfold reconstructRootSpec.climbLayers
  simp only [show ¬ ((0 + 1 : Nat) ≥ compactShapeSpec.d) by decide, ↓reduceIte]
  have hl1 : compactShapeSpec.heights.getD (0 + 1) 0 = 13 := by decide
  rw [hl1]
  have htree1_0 : letTree0 / 2 ^ 13 = 0 := Nat.div_eq_of_lt hleaf1_lt
  have hleaf1_eq : letTree0 % 2 ^ 13 = letLeaf1 := Nat.mod_eq_of_lt hleaf1_lt
  rw [show 2356 + 1024 + 9 * 16 = 3524 by decide, show 3524 + 1024 = 4548 by decide,
    htree1_0, hleaf1_eq, Nat.zero_mul, show (0 + 1 : Nat) = 1 by decide, Nat.zero_add]
  rw [wots_sign_verify_complete letSkTree letP letL0Root sig 3524 1 letLeaf1 hwots1]
  have hwalk1 := walkHtPathSpec_complete letSkTree letP sig 4548 1 0 13 letLeaf1 hleaf1_lt hauth1
  rw [Nat.zero_mul, Nat.zero_add] at hwalk1
  rw [hwalk1]
  unfold reconstructRootSpec.climbLayers
  simp only [show (1 + 1 : Nat) ≥ compactShapeSpec.d by decide, ↓reduceIte]
  rfl

theorem rust_compact_assemble_and_verify_with_spec {T : Type _}
    (S : blincs.backend.SignBackend T) (hS : SignBackendSound S)
    (entropy : List UInt8) (csk : blincs.compact.CompactSigningKey)
    (hcsk : CompactKeyValid entropy csk)
    (opt_rand : Array Std.U8 32#usize) (ctx msg : List UInt8)
    (r x : Array Std.U8 32#usize) (out : Array Std.U8 4756#usize)
    (hctx : ctx.length ≤ 255)
    (hr_spec : bytesToList r = hprfSpec (deriveSkPrfSpec entropy compactShape4)
      (bytesToList opt_rand) ctx msg)
    (hx_spec : bytesToList x =
      deriveXSpec (derivePSpec entropy compactShape4)
        (blake3Keyed (deriveKMsgSpec (derivePSpec entropy compactShape4)
          (compactVkSpec entropy)
          (hprfSpec (deriveSkPrfSpec entropy compactShape4)
            (bytesToList opt_rand) ctx msg) compactShape4)
          (ctxFrame ctx msg))
        (hprfSpec (deriveSkPrfSpec entropy compactShape4)
          (bytesToList opt_rand) ctx msg)) :
    blincs.compact.CompactSigningKey.assemble_and_verify_with S csk r x out ⦃ sig =>
      IsCanonicalCompactSig entropy (bytesToList opt_rand) ctx msg (bytesToList sig) ∧
      verifySpec (bytesToList csk.vk) ctx msg (bytesToList sig) = true ⦄ := by
  unfold blincs.compact.CompactSigningKey.assemble_and_verify_with
  have hmax := usize_max_ge
  step with rust_compact_assemble_once_with_spec S hS entropy csk hcsk r x out
    as ⟨sig1, hlen1, hsh1, hp1, hr1, hfs1, hfa1, hw0, ha0, hw1, ha1⟩
  have hcanon : IsCanonicalCompactSig entropy (bytesToList opt_rand)
      ctx msg (bytesToList sig1) := by
    unfold IsCanonicalCompactSig; dsimp only
    rw [← hx_spec, ← hr_spec]
    exact ⟨hlen1, hsh1, hp1, hr1, hfs1, hfa1, hw0, ha0, hw1, ha1⟩
  have hverify_true : verifySpec (compactVkSpec entropy) ctx msg (bytesToList sig1) = true :=
    blincs_spec_roundtrip_complete entropy (bytesToList opt_rand) ctx msg (bytesToList sig1) hctx hcanon
  step as ⟨exp_root, hexp_root⟩
  have hs_idx : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) sig1 () = ok (Array.to_slice sig1) := rfl
  have hs_bytes : sliceToList (Array.to_slice sig1) = bytesToList sig1 := by
    simp [sliceToList, bytesToList, Array.to_slice]
  have hparse : parseHeaderSpec (sliceToList (Array.to_slice sig1)) =
      some { shape := compactShapeSpec,
             p := ((bytesToList sig1).drop 4).take 32,
             r := ((bytesToList sig1).drop 36).take 32 } := by
    rw [hs_bytes]
    unfold parseHeaderSpec
    rw [hlen1, hsh1, shapeFromBytes_compact]
    have hneq : ¬ (4756 ≠ compactShapeSpec.sigLen) := by rw [compactShapeSpec_sigLen]; decide
    simp only [show ¬ (4756 < 68) by decide, hneq, ↓reduceIte]
  have hexp_eq : bytesToList exp_root = compactRootSpec entropy := by
    rw [hexp_root]
    have hca1 := hcsk.2.2.2.2.2.2.2 13 0 (by decide) (by decide) (by decide)
    simpa [compactRootSpec, show 2 ^ (13 - 13) + 0 = 1 by decide] using hca1
  have hrec_eq : reconstructRootSpec
      { shape := compactShapeSpec,
        p := ((bytesToList sig1).drop 4).take 32,
        r := ((bytesToList sig1).drop 36).take 32 }
      (bytesToList x) (sliceToList (Array.to_slice sig1)) = bytesToList exp_root := by
    rw [hs_bytes, hp1, hr1, hr_spec, hx_spec, hexp_eq]
    exact compact_reconstruct_root_complete entropy (bytesToList opt_rand) ctx msg (bytesToList sig1) hcanon
  have hvk_eq : vkCommit24 (((bytesToList sig1).drop 4).take 32)
      (reconstructRootSpec
        { shape := compactShapeSpec,
          p := ((bytesToList sig1).drop 4).take 32,
          r := ((bytesToList sig1).drop 36).take 32 }
        (bytesToList x) (sliceToList (Array.to_slice sig1))) compactShape4 = bytesToList csk.vk := by
    rw [hrec_eq, hexp_eq, hp1, hcsk.2.2.2.2.2.1]; rfl
  have hfin_ok : blincs.finalize_and_verify_sig_with S csk.vk exp_root x (Array.to_slice sig1) none = ok () :=
    (rust_finalize_and_verify_sig_with_spec S hS csk.vk exp_root x (Array.to_slice sig1) none).1
      ⟨(fun _ _ h => by cases h), ⟨_, hparse, hrec_eq, hvk_eq⟩⟩
  rw [hs_idx]; simp only [bind_ok]; rw [hfin_ok]; simp only [bind_ok]; apply wp_ok
  rw [hcsk.2.2.2.2.2.1]
  exact ⟨hcanon, hverify_true⟩

/-- Parametric end-to-end signing theorem for `CompactSigningKey::sign_into_with`:
    for ANY sound `SignBackend S`, any `CompactKeyValid entropy csk`, any `opt_rand`,
    any `ctx` (`≤ 255 B`), any `msg` (within BLAKE3 and `Usize` framing limits),
    and any initial output buffer `out`, `sign_into_with` succeeds without panicking
    (passing BOTH C2/C1 cache/VK checks and post-sign self-verification!) and
    produces a canonical 4,756-byte Official Embedded `[9, 13]` signature satisfying
    `BlincsSpec.verifySpec = true`. -/
theorem rust_compact_sign_into_with_spec {T : Type _}
    (S : blincs.backend.SignBackend T) (hS : SignBackendSound S)
    (entropy : List UInt8) (csk : blincs.compact.CompactSigningKey)
    (hcsk : CompactKeyValid entropy csk)
    (opt_rand : Array Std.U8 32#usize) (ctx msg : Slice Std.U8)
    (out : Array Std.U8 4756#usize)
    (hctx : ctx.val.length ≤ 255)
    (hmsg : 10 + ctx.val.length + msg.val.length ≤ 1024 * (2 ^ 54 - 1))
    (hmsg_u : 10 + ctx.val.length + msg.val.length ≤ Usize.max) :
    blincs.compact.CompactSigningKey.sign_into_with S csk opt_rand ctx msg out ⦃ sig =>
      IsCanonicalCompactSig entropy (bytesToList opt_rand)
        (sliceToList ctx) (sliceToList msg) (bytesToList sig) ∧
      verifySpec (bytesToList csk.vk) (sliceToList ctx) (sliceToList msg) (bytesToList sig) = true ⦄ := by
  unfold blincs.compact.CompactSigningKey.sign_into_with
  have hraw : bytesToList embeddedShapeVal.raw = compactShape4 := by
    unfold embeddedShapeVal compactShape4 bytesToList; decide
  step with rust_prepare_sign_slice_with_spec S hS csk.sk csk.vk opt_rand ctx msg hctx hmsg hmsg_u
    as ⟨r, d_msg, x, hr, hd_msg, hx⟩
  have hr_spec : bytesToList r = hprfSpec (deriveSkPrfSpec entropy compactShape4)
      (bytesToList opt_rand) (sliceToList ctx) (sliceToList msg) := by
    rw [hr, hcsk.2.2.2.2.1]
  have hx_spec : bytesToList x =
      deriveXSpec (derivePSpec entropy compactShape4)
        (blake3Keyed (deriveKMsgSpec (derivePSpec entropy compactShape4)
          (compactVkSpec entropy)
          (hprfSpec (deriveSkPrfSpec entropy compactShape4)
            (bytesToList opt_rand) (sliceToList ctx) (sliceToList msg)) compactShape4)
          (ctxFrame (sliceToList ctx) (sliceToList msg)))
        (hprfSpec (deriveSkPrfSpec entropy compactShape4)
          (bytesToList opt_rand) (sliceToList ctx) (sliceToList msg)) := by
    rcases hcsk with ⟨_, hsh, hP, _, hskPrf, hvk, _, _⟩
    rw [hx, hP, hvk, hsh, hraw, hskPrf]
  exact rust_compact_assemble_and_verify_with_spec S hS entropy csk hcsk opt_rand
    (sliceToList ctx) (sliceToList msg) r x out (by simp [sliceToList, hctx]) hr_spec hx_spec

theorem rust_compact_sign_into_spec [hs : Blake3CoreSignHost]
    (hCore : Blake3CoreSignSound)
    (entropy : List UInt8)
    (csk : blincs.compact.CompactSigningKey) (hcsk : CompactKeyValid entropy csk)
    (opt_rand : Array Std.U8 32#usize) (ctx msg : Slice Std.U8)
    (out : Array Std.U8 4756#usize)
    (hctx : ctx.val.length ≤ 255)
    (hmsg : 10 + ctx.val.length + msg.val.length ≤ 1024 * (2 ^ 54 - 1))
    (hmsg_u : 10 + ctx.val.length + msg.val.length ≤ Usize.max) :
    blincs.compact.CompactSigningKey.sign_into csk opt_rand ctx msg out ⦃ sig =>
      IsCanonicalCompactSig entropy (bytesToList opt_rand)
        (sliceToList ctx) (sliceToList msg) (bytesToList sig) ∧
      verifySpec (bytesToList csk.vk) (sliceToList ctx) (sliceToList msg) (bytesToList sig) = true ⦄ := by
  unfold blincs.compact.CompactSigningKey.sign_into
  exact rust_compact_sign_into_with_spec _ (rust_servil_sign_backend_sound hCore) entropy csk hcsk opt_rand ctx msg out hctx hmsg hmsg_u

/-- **CROWN JEWEL #1 — End-to-End Rust Signer -> One-Shot Rust Verifier Round-Trip
    (Official Embedded `[9, 13]`, `4,756 B`, INCLUDING live-extracted `backend.rs`!):**
    For EVERY single `Blake3CoreSignHost` satisfying `Blake3CoreSignSound` (the 14-hook
    functional contract for `blake3-servil-core 0.21.0`), ANY `entropy`, `opt_rand`, `ctx`
    (`≤ 255 B`), `msg`, and initial buffer `out`, running
    `CompactSigningKey::from_embedded_entropy` -> `CompactSigningKey::sign_into` ->
    `VerifyingKey::verify` succeeds with `Ok (Ok ())` (strictly standard Lean axioms)! -/
theorem rust_compact_sign_then_verify_roundtrip [hs : Blake3CoreSignHost]
    (hCore : Blake3CoreSignSound)
    (entropy opt_rand : Array Std.U8 32#usize) (ctx msg : Slice Std.U8)
    (out : Array Std.U8 4756#usize)
    (hctx : ctx.val.length ≤ 255)
    (hmsg : 10 + ctx.val.length + msg.val.length ≤ 1024 * (2 ^ 54 - 1))
    (hmsg_u : 10 + ctx.val.length + msg.val.length ≤ Usize.max) :
    (do
      let csk ← blincs.compact.CompactSigningKey.from_embedded_entropy entropy
      let sig ← blincs.compact.CompactSigningKey.sign_into csk opt_rand ctx msg out
      blincs_verify.VerifyingKey.verify csk.vk ctx msg (Array.to_slice sig)) ⦃ res =>
      res = core.result.Result.Ok () ⦄ := by
  step with rust_compact_from_embedded_entropy_spec hCore entropy as ⟨csk, hcsk⟩
  step with rust_compact_sign_into_spec hCore (bytesToList entropy) csk hcsk opt_rand ctx msg out hctx hmsg hmsg_u as ⟨sig, _, hspec⟩
  exact WP.spec_mono (BlincsEndToEndProof.rust_verifying_key_verify_iff_spec hCore.verify csk.vk ctx msg (Array.to_slice sig) (by omega))
    (fun res hiff => hiff.mpr (by simpa [sliceToList, bytesToList] using hspec))

/-- **CROWN JEWEL #2 — End-to-End Rust Signer -> Streaming Rust Verifier Round-Trip
    (Official Embedded `[9, 13]`, `4,756 B`, INCLUDING live-extracted `backend.rs`!):**
    For EVERY single sound `Blake3CoreSignHost`, ANY `entropy`, `opt_rand`, `ctx` (`≤ 255 B`),
    `msg`, and ANY arbitrary chunk split `chunks` whose concatenation equals `sliceToList msg`,
    running `CompactSigningKey::from_embedded_entropy` -> `CompactSigningKey::sign_into` ->
    streaming `VerifyingKey::verifier` -> `Verifier::update*` -> `Verifier::verify` succeeds
    with `Ok (Ok ())`! -/
theorem rust_compact_sign_then_streaming_verify_roundtrip [hs : Blake3CoreSignHost]
    (hCore : Blake3CoreSignSound)
    (entropy opt_rand : Array Std.U8 32#usize) (ctx msg : Slice Std.U8)
    (chunks : List (Slice Std.U8)) (out : Array Std.U8 4756#usize)
    (hchunks : chunks.flatMap sliceToList = sliceToList msg)
    (hctx : ctx.val.length ≤ 255)
    (hmsg : 10 + ctx.val.length + msg.val.length ≤ 1024 * (2 ^ 54 - 1))
    (hmsg_u : 10 + ctx.val.length + msg.val.length ≤ Usize.max) :
    (do
      let csk ← blincs.compact.CompactSigningKey.from_embedded_entropy entropy
      let sig ← blincs.compact.CompactSigningKey.sign_into csk opt_rand ctx msg out
      let init ← blincs_verify.VerifyingKey.verifier csk.vk ctx (Array.to_slice sig)
      match init with
      | .Err e => ok (core.result.Result.Err e)
      | .Ok v =>
        let v1 ← BlincsStreamingProof.feedVerifier v chunks
        blincs_verify.Verifier.verify v1) ⦃ res =>
      res = core.result.Result.Ok () ⦄ := by
  step with rust_compact_from_embedded_entropy_spec hCore entropy as ⟨csk, hcsk⟩
  step with rust_compact_sign_into_spec hCore (bytesToList entropy) csk hcsk opt_rand ctx msg out hctx hmsg hmsg_u as ⟨sig, _, hspec⟩
  have hlen_stream : 2 + ctx.val.length + (chunks.flatMap sliceToList).length ≤ 1024 * (2 ^ 54 - 1) := by
    rw [hchunks]; simp [sliceToList]; omega
  exact WP.spec_mono
    (BlincsStreamingProof.rust_verifying_key_streaming_verifier_iff_spec hCore.verify csk.vk ctx (Array.to_slice sig) chunks hlen_stream)
    (fun res hiff => hiff.mpr (by rw [hchunks]; simpa [sliceToList, bytesToList] using hspec))

end BlincsSignerProof
