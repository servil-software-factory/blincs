/-
  EndToEndFlagshipProof.lean — Complete end-to-end formal verification of flagship
  `blincs_verify::VerifyingKey::verify()` (and parametric `verified_path.verify_with_backend B`)
  against the independent mathematical BLINCS specification `BlincsSpec.verifySpec`.

  Main theorems:
    1. `rust_verify_with_backend_iff_spec` — for ANY backend `B` satisfying `VerifyBackendSound B`
       (including live-extracted `Blake3ServilBackend` under the 12-hook `blake3-servil-core 0.21.0`
       functional contract `Blake3CoreVerifySound`, see `verify/README.md`):
         `verified_path.verify_with_backend B vk ctx msg sig`
         succeeds without panic/UB AND returns `Ok ()` **iff**
         `BlincsSpec.verifySpec (bytesToList vk) (sliceToList ctx) (sliceToList msg) (sliceToList sig) = true`!
    2. `rust_verifying_key_verify_iff_spec` — proves the flagship `VerifyingKey.verify`
       entrypoint (directly wired to live-extracted `Blake3ServilBackend`) for EVERY
       `Blake3CoreVerifyHost` satisfying `Blake3CoreVerifySound`.
-/
import Aeneas
import BlincsFlagshipVerify
import BlincsSpec
import BackendContract
import ShapeAndTweaksProof
import CodingProof
import ServilVerifyProof

open Aeneas Aeneas.Std Result
open blincs_verify
open BlincsFlagshipProof
open BlincsShapeProof
open BlincsCodingProof

set_option linter.concreteInstances false

namespace BlincsEndToEndProof

-- ========================================================================== --
-- 1. Node Readers, Byte Packers, and KDF / VK Helpers                        --
-- ========================================================================== --

private theorem bytesToList_get {n : Std.Usize} (a : Array Std.U8 n) (k : Nat)
    (hk : k < (bytesToList a).length) :
    (bytesToList a)[k]'hk = u8ToUInt8 (a.val[k]'(by unfold bytesToList at hk; simpa using hk)) := by
  unfold bytesToList; exact List.getElem_map _

private theorem u64_ofNat_eq (x : Std.U64) (n : Nat) (hx : x.val = n) :
    u64ToUInt64 x = UInt64.ofNat n := by
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  have hlt : n < 2 ^ 64 := by have := x.hBounds; rw [hx] at this; exact this
  change x.val = n % 2 ^ 64
  rw [hx, Nat.mod_eq_of_lt hlt]

private theorem bind_wp {α β : Type} {x : Result α} {f : α → Result β} {P : α → Prop} {Q : β → Prop}
    (hx : x ⦃ P ⦄) (hf : ∀ a, P a → f a ⦃ Q ⦄) : (x >>= f) ⦃ Q ⦄ := by
  step with hx as ⟨a, ha⟩; exact hf a ha

private theorem slice_idx_wp {α : Type} (s : Slice α) (i : Std.Usize) (hi : i.val < s.val.length) :
    Slice.index_usize s i ⦃ v => v = s.val[i.val]'hi ⦄ := by
  unfold Slice.index_usize; simp [hi]

private theorem usize_add_lit_wp (off k : Std.Usize) (n : Nat) (hk : k.val = n) (h : off.val + n ≤ Usize.max) :
    (off + k) ⦃ r => r.val = off.val + n ⦄ := by
  have := Usize.add_spec (x := off) (y := k) (by omega)
  simpa [hk] using this

private theorem lt_of_add_le {a b c d : Nat} (h1 : a = b + c) (h2 : b + 16 ≤ d) (h3 : c < 16) : a < d := by omega

@[step]
theorem rust_read_node16_spec (slice : Slice Std.U8) (off : Std.Usize)
    (hbound : off.val + 16 ≤ slice.val.length) :
    verified_path.read_node16 slice off ⦃ out =>
      bytesToList out = ((sliceToList slice).drop off.val).take 16 ⦄ := by
  have hlen : slice.val.length ≤ Usize.max := slice.property
  have hN : shape.N.val = 16 := by unfold shape.N; rfl
  unfold verified_path.read_node16
  step as ⟨end_off, hend⟩
  step as ⟨s, hs⟩
  have hslen : s.val.length = 16 := by rw [hs]; simp [List.slice]; omega
  have hsget : ∀ k (hk : k < 16), s.val[k]'(by omega) = slice.val[off.val + k]'(by omega) := by
    intro k hk
    have hopt := congrArg (fun l => l[k]?) hs
    rw [List.getElem?_eq_getElem (by omega : k < s.val.length)] at hopt
    simp only [List.slice] at hopt
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, List.getElem?_eq_getElem (by omega)] at hopt
    exact Option.some.inj hopt
  refine bind_wp (slice_idx_wp s 0#usize (by rw [hslen]; decide)) fun b0 hb0 => ?_
  refine bind_wp (slice_idx_wp s 1#usize (by rw [hslen]; decide)) fun b1 hb1 => ?_
  refine bind_wp (slice_idx_wp s 2#usize (by rw [hslen]; decide)) fun b2 hb2 => ?_
  refine bind_wp (slice_idx_wp s 3#usize (by rw [hslen]; decide)) fun b3 hb3 => ?_
  refine bind_wp (slice_idx_wp s 4#usize (by rw [hslen]; decide)) fun b4 hb4 => ?_
  refine bind_wp (slice_idx_wp s 5#usize (by rw [hslen]; decide)) fun b5 hb5 => ?_
  refine bind_wp (slice_idx_wp s 6#usize (by rw [hslen]; decide)) fun b6 hb6 => ?_
  refine bind_wp (slice_idx_wp s 7#usize (by rw [hslen]; decide)) fun b7 hb7 => ?_
  refine bind_wp (slice_idx_wp s 8#usize (by rw [hslen]; decide)) fun b8 hb8 => ?_
  refine bind_wp (slice_idx_wp s 9#usize (by rw [hslen]; decide)) fun b9 hb9 => ?_
  refine bind_wp (slice_idx_wp s 10#usize (by rw [hslen]; decide)) fun b10 hb10 => ?_
  refine bind_wp (slice_idx_wp s 11#usize (by rw [hslen]; decide)) fun b11 hb11 => ?_
  refine bind_wp (slice_idx_wp s 12#usize (by rw [hslen]; decide)) fun b12 hb12 => ?_
  refine bind_wp (slice_idx_wp s 13#usize (by rw [hslen]; decide)) fun b13 hb13 => ?_
  refine bind_wp (slice_idx_wp s 14#usize (by rw [hslen]; decide)) fun b14 hb14 => ?_
  refine bind_wp (slice_idx_wp s 15#usize (by rw [hslen]; decide)) fun b15 hb15 => ?_
  apply wp_ok
  have h16 : (((sliceToList slice).drop off.val).take 16).length = 16 := by
    rw [List.length_take, List.length_drop, sliceToList_length]; exact Nat.min_eq_left (Nat.le_sub_of_add_le' hbound)
  apply bytesToList_ext 16 rfl h16
  intro k hk
  rw [List.getElem_take, List.getElem_drop]
  have hrm : (sliceToList slice)[off.val + k]'(by rw [sliceToList_length]; exact lt_of_add_le rfl hbound hk) =
      u8ToUInt8 (slice.val[off.val + k]'(lt_of_add_le rfl hbound hk)) := by unfold sliceToList; exact List.getElem_map _
  rw [hrm]
  have hget : ∀ (l : List Std.U8) (hl : l.length = 16) (i : Nat) (hi : i < 16),
      (Array.make 16#usize l hl).val[i]'(by rw [Array.make_val, hl]; exact hi) = l[i]'(by rw [hl]; exact hi) := by
    intro l hl i hi; simp [Array.make_val]
  match k, hk with
  | 0, h => rw [hget _ _ 0 h, hb0]; exact congrArg u8ToUInt8 (hsget 0 h)
  | 1, h => rw [hget _ _ 1 h, hb1]; exact congrArg u8ToUInt8 (hsget 1 h)
  | 2, h => rw [hget _ _ 2 h, hb2]; exact congrArg u8ToUInt8 (hsget 2 h)
  | 3, h => rw [hget _ _ 3 h, hb3]; exact congrArg u8ToUInt8 (hsget 3 h)
  | 4, h => rw [hget _ _ 4 h, hb4]; exact congrArg u8ToUInt8 (hsget 4 h)
  | 5, h => rw [hget _ _ 5 h, hb5]; exact congrArg u8ToUInt8 (hsget 5 h)
  | 6, h => rw [hget _ _ 6 h, hb6]; exact congrArg u8ToUInt8 (hsget 6 h)
  | 7, h => rw [hget _ _ 7 h, hb7]; exact congrArg u8ToUInt8 (hsget 7 h)
  | 8, h => rw [hget _ _ 8 h, hb8]; exact congrArg u8ToUInt8 (hsget 8 h)
  | 9, h => rw [hget _ _ 9 h, hb9]; exact congrArg u8ToUInt8 (hsget 9 h)
  | 10, h => rw [hget _ _ 10 h, hb10]; exact congrArg u8ToUInt8 (hsget 10 h)
  | 11, h => rw [hget _ _ 11 h, hb11]; exact congrArg u8ToUInt8 (hsget 11 h)
  | 12, h => rw [hget _ _ 12 h, hb12]; exact congrArg u8ToUInt8 (hsget 12 h)
  | 13, h => rw [hget _ _ 13 h, hb13]; exact congrArg u8ToUInt8 (hsget 13 h)
  | 14, h => rw [hget _ _ 14 h, hb14]; exact congrArg u8ToUInt8 (hsget 14 h)
  | 15, h => rw [hget _ _ 15 h, hb15]; exact congrArg u8ToUInt8 (hsget 15 h)
  | k + 16, hk => exact absurd hk (Nat.not_lt_of_ge (Nat.le_add_left 16 k))

private theorem sliceToList_slice_drop_take (sig sub : Slice Std.U8) (start len k : Nat)
    (hsub : sub.val = sig.val.slice start (start + len))
    (hbound : start + len ≤ sig.val.length) (hk : k + 16 ≤ len) :
    ((sliceToList sub).drop k).take 16 = ((sliceToList sig).drop (start + k)).take 16 := by
  have hslen : sub.val.length = len := by rw [hsub]; simp [List.slice]; omega
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, sliceToList_length]; omega
  · intro i hi1 hi2
    have hi16 : i < 16 := by simp only [List.length_take] at hi1; omega
    simp only [List.getElem_take, List.getElem_drop, sliceToList, List.getElem_map]
    congr 1
    have hopt := congrArg (fun l => l[k + i]?) hsub
    rw [List.getElem?_eq_getElem (by omega : k + i < sub.val.length)] at hopt
    simp only [List.slice] at hopt
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, List.getElem?_eq_getElem (by omega)] at hopt
    have h1 := Option.some.inj hopt
    have hidx : start + (k + i) = start + k + i := by omega
    simp only [hidx] at h1; exact h1

@[step]
theorem rust_pack_pair16_spec (a b : Array Std.U8 16#usize) :
    verified_path.pack_pair16 a b ⦃ out =>
      bytesToList out = bytesToList a ++ bytesToList b ⦄ := by
  unfold verified_path.pack_pair16
  step as ⟨a0, ha0⟩; step as ⟨a1, ha1⟩; step as ⟨a2, ha2⟩; step as ⟨a3, ha3⟩
  step as ⟨a4, ha4⟩; step as ⟨a5, ha5⟩; step as ⟨a6, ha6⟩; step as ⟨a7, ha7⟩
  step as ⟨a8, ha8⟩; step as ⟨a9, ha9⟩; step as ⟨a10, ha10⟩; step as ⟨a11, ha11⟩
  step as ⟨a12, ha12⟩; step as ⟨a13, ha13⟩; step as ⟨a14, ha14⟩; step as ⟨a15, ha15⟩
  step as ⟨b0, hb0⟩; step as ⟨b1, hb1⟩; step as ⟨b2, hb2⟩; step as ⟨b3, hb3⟩
  step as ⟨b4, hb4⟩; step as ⟨b5, hb5⟩; step as ⟨b6, hb6⟩; step as ⟨b7, hb7⟩
  step as ⟨b8, hb8⟩; step as ⟨b9, hb9⟩; step as ⟨b10, hb10⟩; step as ⟨b11, hb11⟩
  step as ⟨b12, hb12⟩; step as ⟨b13, hb13⟩; step as ⟨b14, hb14⟩; step as ⟨b15, hb15⟩
  apply bytesToList_ext 32 rfl (by simp)
  intro k hk
  have hget : ∀ (l : List Std.U8) (hl : l.length = 32) (i : Nat) (hi : i < 32),
      (Array.make 32#usize l hl).val[i]'(by rw [Array.make_val, hl]; exact hi) = l[i]'(by rw [hl]; exact hi) := by
    intro l hl i hi; simp [Array.make_val]
  match k, hk with
  | 0, h => rw [hget _ _ 0 h, ha0, List.getElem_append_left (by simp), bytesToList_get]; rfl
  | 1, h => rw [hget _ _ 1 h, ha1, List.getElem_append_left (by simp), bytesToList_get]; rfl
  | 2, h => rw [hget _ _ 2 h, ha2, List.getElem_append_left (by simp), bytesToList_get]; rfl
  | 3, h => rw [hget _ _ 3 h, ha3, List.getElem_append_left (by simp), bytesToList_get]; rfl
  | 4, h => rw [hget _ _ 4 h, ha4, List.getElem_append_left (by simp), bytesToList_get]; rfl
  | 5, h => rw [hget _ _ 5 h, ha5, List.getElem_append_left (by simp), bytesToList_get]; rfl
  | 6, h => rw [hget _ _ 6 h, ha6, List.getElem_append_left (by simp), bytesToList_get]; rfl
  | 7, h => rw [hget _ _ 7 h, ha7, List.getElem_append_left (by simp), bytesToList_get]; rfl
  | 8, h => rw [hget _ _ 8 h, ha8, List.getElem_append_left (by simp), bytesToList_get]; rfl
  | 9, h => rw [hget _ _ 9 h, ha9, List.getElem_append_left (by simp), bytesToList_get]; rfl
  | 10, h => rw [hget _ _ 10 h, ha10, List.getElem_append_left (by simp), bytesToList_get]; rfl
  | 11, h => rw [hget _ _ 11 h, ha11, List.getElem_append_left (by simp), bytesToList_get]; rfl
  | 12, h => rw [hget _ _ 12 h, ha12, List.getElem_append_left (by simp), bytesToList_get]; rfl
  | 13, h => rw [hget _ _ 13 h, ha13, List.getElem_append_left (by simp), bytesToList_get]; rfl
  | 14, h => rw [hget _ _ 14 h, ha14, List.getElem_append_left (by simp), bytesToList_get]; rfl
  | 15, h => rw [hget _ _ 15 h, ha15, List.getElem_append_left (by simp), bytesToList_get]; rfl
  | 16, h => rw [hget _ _ 16 h, hb0, List.getElem_append_right (by simp)]; simp only [bytesToList_len16]; rw [bytesToList_get]; rfl
  | 17, h => rw [hget _ _ 17 h, hb1, List.getElem_append_right (by simp)]; simp only [bytesToList_len16]; rw [bytesToList_get]; rfl
  | 18, h => rw [hget _ _ 18 h, hb2, List.getElem_append_right (by simp)]; simp only [bytesToList_len16]; rw [bytesToList_get]; rfl
  | 19, h => rw [hget _ _ 19 h, hb3, List.getElem_append_right (by simp)]; simp only [bytesToList_len16]; rw [bytesToList_get]; rfl
  | 20, h => rw [hget _ _ 20 h, hb4, List.getElem_append_right (by simp)]; simp only [bytesToList_len16]; rw [bytesToList_get]; rfl
  | 21, h => rw [hget _ _ 21 h, hb5, List.getElem_append_right (by simp)]; simp only [bytesToList_len16]; rw [bytesToList_get]; rfl
  | 22, h => rw [hget _ _ 22 h, hb6, List.getElem_append_right (by simp)]; simp only [bytesToList_len16]; rw [bytesToList_get]; rfl
  | 23, h => rw [hget _ _ 23 h, hb7, List.getElem_append_right (by simp)]; simp only [bytesToList_len16]; rw [bytesToList_get]; rfl
  | 24, h => rw [hget _ _ 24 h, hb8, List.getElem_append_right (by simp)]; simp only [bytesToList_len16]; rw [bytesToList_get]; rfl
  | 25, h => rw [hget _ _ 25 h, hb9, List.getElem_append_right (by simp)]; simp only [bytesToList_len16]; rw [bytesToList_get]; rfl
  | 26, h => rw [hget _ _ 26 h, hb10, List.getElem_append_right (by simp)]; simp only [bytesToList_len16]; rw [bytesToList_get]; rfl
  | 27, h => rw [hget _ _ 27 h, hb11, List.getElem_append_right (by simp)]; simp only [bytesToList_len16]; rw [bytesToList_get]; rfl
  | 28, h => rw [hget _ _ 28 h, hb12, List.getElem_append_right (by simp)]; simp only [bytesToList_len16]; rw [bytesToList_get]; rfl
  | 29, h => rw [hget _ _ 29 h, hb13, List.getElem_append_right (by simp)]; simp only [bytesToList_len16]; rw [bytesToList_get]; rfl
  | 30, h => rw [hget _ _ 30 h, hb14, List.getElem_append_right (by simp)]; simp only [bytesToList_len16]; rw [bytesToList_get]; rfl
  | 31, h => rw [hget _ _ 31 h, hb15, List.getElem_append_right (by simp)]; simp only [bytesToList_len16]; rw [bytesToList_get]; rfl
  | k + 32, hk => exact absurd hk (Nat.not_lt_of_ge (Nat.le_add_left 32 k))

@[step]
theorem rust_pack_triple16_spec (a b c : Array Std.U8 16#usize) :
    verified_path.pack_triple16 a b c ⦃ out =>
      bytesToList out = bytesToList a ++ bytesToList b ++ bytesToList c ⦄ := by
  unfold verified_path.pack_triple16 verified_path.pack_triple16_loop
  have hmax := usize_max_ge
  have hN : shape.N.val = 16 := by unfold shape.N; rfl
  apply loop.spec_decr_nat
    (inv := fun p => ∃ (hi : p.2.val ≤ 16),
      ∀ k (hk : k < p.2.val),
        p.1.val[k]'(by have h : p.1.val.length = 48 := p.1.property; omega) =
          a.val[k]'(by have h : a.val.length = 16 := a.property; omega) ∧
        p.1.val[16 + k]'(by have h : p.1.val.length = 48 := p.1.property; omega) =
          b.val[k]'(by have h : b.val.length = 16 := b.property; omega) ∧
        p.1.val[32 + k]'(by have h : p.1.val.length = 48 := p.1.property; omega) =
          c.val[k]'(by have h : c.val.length = 16 := c.property; omega))
    (measure := fun p => 16 - p.2.val)
  · intro ⟨out, i⟩ ⟨hi, hinv⟩; dsimp only at hi hinv
    unfold verified_path.pack_triple16_loop.body
    by_cases hlt : i < shape.N
    · simp only [hlt, ↓reduceIte]; have hiv : i.val < 16 := by have : i.val < shape.N.val := hlt; omega
      step as ⟨x, hx⟩; step as ⟨o1, ho1⟩
      step as ⟨y, hy⟩; step as ⟨i3, hi3⟩; step as ⟨o2, ho2⟩
      step as ⟨z, hz⟩; step as ⟨i5, hi5⟩; step as ⟨o3, ho3⟩; step as ⟨i6, hi6⟩
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      intro k hk
      by_cases hki : k = i.val
      · subst hki; refine ⟨?_, ?_, ?_⟩
        · rw [ho3, array_set_get_ne _ _ _ _ _ (by omega), ho2, array_set_get_ne _ _ _ _ _ (by omega), ho1, array_set_get_self, hx]
        · have hidx : 16 + i.val = i3.val := by omega
          have hset := array_set_get_self o1 i3 y (by have h : (o1.set i3 y).val.length = 48 := (o1.set i3 y).property; omega)
          rw [ho3, array_set_get_ne _ _ _ _ _ (by omega), ho2]; simp only [hidx]; rw [hset, hy]
        · have hidx : 32 + i.val = i5.val := by omega
          have hset := array_set_get_self o2 i5 z (by have h : (o2.set i5 z).val.length = 48 := (o2.set i5 z).property; omega)
          rw [ho3]; simp only [hidx]; rw [hset, hz]
      · refine ⟨?_, ?_, ?_⟩
        · rw [ho3, array_set_get_ne _ _ _ _ _ (by omega), ho2, array_set_get_ne _ _ _ _ _ (by omega),
              ho1, array_set_get_ne _ _ _ _ _ (by omega)]; exact (hinv k (by omega)).1
        · rw [ho3, array_set_get_ne _ _ _ _ _ (by omega), ho2, array_set_get_ne _ _ _ _ _ (by omega),
              ho1, array_set_get_ne _ _ _ _ _ (by omega)]; exact (hinv k (by omega)).2.1
        · rw [ho3, array_set_get_ne _ _ _ _ _ (by omega), ho2, array_set_get_ne _ _ _ _ _ (by omega),
              ho1, array_set_get_ne _ _ _ _ _ (by omega)]; exact (hinv k (by omega)).2.2
    · simp only [hlt, ↓reduceIte]; apply wp_ok; dsimp only
      have hi16 : i.val = 16 := by have : ¬ (i.val < shape.N.val) := hlt; omega
      apply bytesToList_ext 48 rfl (by simp)
      intro k hk
      by_cases h32 : k < 32
      · rw [List.getElem_append_left (by simp; omega)]
        by_cases h16 : k < 16
        · rw [List.getElem_append_left (by simp; omega), bytesToList_get, (hinv k (by omega)).1]
        · rw [List.getElem_append_right (by simp; omega), bytesToList_get]; simp only [bytesToList_len16]
          have h := (hinv (k - 16) (by omega)).2.1
          have hadd : 16 + (k - 16) = k := by omega
          simp only [hadd] at h; rw [h]
      · rw [List.getElem_append_right (by simp; omega), bytesToList_get]
        simp only [List.length_append, bytesToList_len16, show (16 + 16 : Nat) = 32 by decide]
        have h := (hinv (k - 32) (by omega)).2.2
        have hadd : 32 + (k - 32) = k := by omega
        simp only [hadd] at h; rw [h]
  · exact ⟨Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero k)⟩

@[step]
theorem rust_pack_quad16_spec (a b c d : Array Std.U8 16#usize) :
    verified_path.pack_quad16 a b c d ⦃ out =>
      bytesToList out = bytesToList a ++ bytesToList b ++ bytesToList c ++ bytesToList d ⦄ := by
  unfold verified_path.pack_quad16 verified_path.pack_quad16_loop
  have hmax := usize_max_ge
  have hN : shape.N.val = 16 := by unfold shape.N; rfl
  apply loop.spec_decr_nat
    (inv := fun p => ∃ (hi : p.2.val ≤ 16),
      ∀ k (hk : k < p.2.val),
        p.1.val[k]'(by have h : p.1.val.length = 64 := p.1.property; omega) =
          a.val[k]'(by have h : a.val.length = 16 := a.property; omega) ∧
        p.1.val[16 + k]'(by have h : p.1.val.length = 64 := p.1.property; omega) =
          b.val[k]'(by have h : b.val.length = 16 := b.property; omega) ∧
        p.1.val[32 + k]'(by have h : p.1.val.length = 64 := p.1.property; omega) =
          c.val[k]'(by have h : c.val.length = 16 := c.property; omega) ∧
        p.1.val[48 + k]'(by have h : p.1.val.length = 64 := p.1.property; omega) =
          d.val[k]'(by have h : d.val.length = 16 := d.property; omega))
    (measure := fun p => 16 - p.2.val)
  · intro ⟨out, i⟩ ⟨hi, hinv⟩; dsimp only at hi hinv
    unfold verified_path.pack_quad16_loop.body
    by_cases hlt : i < shape.N
    · simp only [hlt, ↓reduceIte]; have hiv : i.val < 16 := by have : i.val < shape.N.val := hlt; omega
      step as ⟨x, hx⟩; step as ⟨o1, ho1⟩
      step as ⟨y, hy⟩; step as ⟨i3, hi3⟩; step as ⟨o2, ho2⟩
      step as ⟨z, hz⟩; step as ⟨i5, hi5⟩; step as ⟨o3, ho3⟩
      step as ⟨w, hw⟩; step as ⟨i7, hi7⟩; step as ⟨o4, ho4⟩; step as ⟨i8, hi8⟩
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      intro k hk
      by_cases hki : k = i.val
      · subst hki; refine ⟨?_, ?_, ?_, ?_⟩
        · rw [ho4, array_set_get_ne _ _ _ _ _ (by omega), ho3, array_set_get_ne _ _ _ _ _ (by omega),
              ho2, array_set_get_ne _ _ _ _ _ (by omega), ho1, array_set_get_self, hx]
        · have hidx : 16 + i.val = i3.val := by omega
          have hset := array_set_get_self o1 i3 y (by have h : (o1.set i3 y).val.length = 64 := (o1.set i3 y).property; omega)
          rw [ho4, array_set_get_ne _ _ _ _ _ (by omega), ho3, array_set_get_ne _ _ _ _ _ (by omega), ho2]
          simp only [hidx]; rw [hset, hy]
        · have hidx : 32 + i.val = i5.val := by omega
          have hset := array_set_get_self o2 i5 z (by have h : (o2.set i5 z).val.length = 64 := (o2.set i5 z).property; omega)
          rw [ho4, array_set_get_ne _ _ _ _ _ (by omega), ho3]; simp only [hidx]; rw [hset, hz]
        · have hidx : 48 + i.val = i7.val := by omega
          have hset := array_set_get_self o3 i7 w (by have h : (o3.set i7 w).val.length = 64 := (o3.set i7 w).property; omega)
          rw [ho4]; simp only [hidx]; rw [hset, hw]
      · refine ⟨?_, ?_, ?_, ?_⟩
        · rw [ho4, array_set_get_ne _ _ _ _ _ (by omega), ho3, array_set_get_ne _ _ _ _ _ (by omega),
              ho2, array_set_get_ne _ _ _ _ _ (by omega), ho1, array_set_get_ne _ _ _ _ _ (by omega)]
          exact (hinv k (by omega)).1
        · rw [ho4, array_set_get_ne _ _ _ _ _ (by omega), ho3, array_set_get_ne _ _ _ _ _ (by omega),
              ho2, array_set_get_ne _ _ _ _ _ (by omega), ho1, array_set_get_ne _ _ _ _ _ (by omega)]
          exact (hinv k (by omega)).2.1
        · rw [ho4, array_set_get_ne _ _ _ _ _ (by omega), ho3, array_set_get_ne _ _ _ _ _ (by omega),
              ho2, array_set_get_ne _ _ _ _ _ (by omega), ho1, array_set_get_ne _ _ _ _ _ (by omega)]
          exact (hinv k (by omega)).2.2.1
        · rw [ho4, array_set_get_ne _ _ _ _ _ (by omega), ho3, array_set_get_ne _ _ _ _ _ (by omega),
              ho2, array_set_get_ne _ _ _ _ _ (by omega), ho1, array_set_get_ne _ _ _ _ _ (by omega)]
          exact (hinv k (by omega)).2.2.2
    · simp only [hlt, ↓reduceIte]; apply wp_ok; dsimp only
      have hi16 : i.val = 16 := by have : ¬ (i.val < shape.N.val) := hlt; omega
      apply bytesToList_ext 64 rfl (by simp)
      intro k hk
      by_cases h48 : k < 48
      · rw [List.getElem_append_left (by simp; omega)]
        by_cases h32 : k < 32
        · rw [List.getElem_append_left (by simp; omega)]
          by_cases h16 : k < 16
          · rw [List.getElem_append_left (by simp; omega), bytesToList_get, (hinv k (by omega)).1]
          · rw [List.getElem_append_right (by simp; omega), bytesToList_get]; simp only [bytesToList_len16]
            have h := (hinv (k - 16) (by omega)).2.1
            have hadd : 16 + (k - 16) = k := by omega
            simp only [hadd] at h; rw [h]
        · rw [List.getElem_append_right (by simp; omega), bytesToList_get]
          simp only [List.length_append, bytesToList_len16, show (16 + 16 : Nat) = 32 by decide]
          have h := (hinv (k - 32) (by omega)).2.2.1
          have hadd : 32 + (k - 32) = k := by omega
          simp only [hadd] at h; rw [h]
      · rw [List.getElem_append_right (by simp; omega), bytesToList_get]
        simp only [List.length_append, bytesToList_len16, show (16 + 16 + 16 : Nat) = 48 by decide]
        have h := (hinv (k - 48) (by omega)).2.2.2
        have hadd : 48 + (k - 48) = k := by omega
        simp only [hadd] at h; rw [h]
  · exact ⟨Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero k)⟩

theorem rust_compute_vk_with_spec {T : Type _} (B : backend.VerifyBackend T)
    (hB : VerifyBackendSound B) (p : Array Std.U8 32#usize)
    (root : Array Std.U8 16#usize) (shape4 : Array Std.U8 4#usize) :
    verified_path.compute_vk_with B p root shape4 ⦃ out =>
      bytesToList out = BlincsSpec.vkCommit24 (bytesToList p) (bytesToList root) (bytesToList shape4) ⦄ := by
  unfold verified_path.compute_vk_with
  exact hB.vk_commit_24_spec p root shape4

theorem rust_pack_pair32_spec (a b : Array Std.U8 32#usize) :
    verified_path.pack_pair32 a b ⦃ out =>
      bytesToList out = bytesToList a ++ bytesToList b ⦄ := by
  unfold verified_path.pack_pair32 verified_path.pack_pair32_loop
  have hmax := usize_max_ge
  apply loop.spec_decr_nat
    (inv := fun p => ∃ (hi : p.2.val ≤ 32),
      ∀ k (hk : k < p.2.val),
        p.1.val[k]'(by have h : p.1.val.length = 64 := p.1.property; omega) =
          a.val[k]'(by have h : a.val.length = 32 := a.property; omega) ∧
        p.1.val[32 + k]'(by have h : p.1.val.length = 64 := p.1.property; omega) =
          b.val[k]'(by have h : b.val.length = 32 := b.property; omega))
    (measure := fun p => 32 - p.2.val)
  · intro ⟨out, i⟩ ⟨hi, hinv⟩
    dsimp only at hi hinv
    unfold verified_path.pack_pair32_loop.body
    by_cases hlt : i < 32#usize
    · simp only [hlt, ↓reduceIte]; have hiv : i.val < 32 := hlt
      step as ⟨i1, hi1⟩; step as ⟨out1, hout1⟩; step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩; step as ⟨a1, ha1⟩; step as ⟨i4, hi4⟩
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      intro k hk
      by_cases hki : k = i.val
      · subst hki
        constructor
        · rw [ha1, array_set_get_ne _ _ _ _ _ (by omega), hout1, array_set_get_self, hi1]
        · have hidx : (32 + i.val) = i3.val := by omega
          have := array_set_get_self out1 i3 i2 (by have h : (out1.set i3 i2).val.length = 64 := (out1.set i3 i2).property; omega)
          rw [ha1]; simp only [hidx]; rw [this, hi2]
      · constructor
        · rw [ha1, array_set_get_ne _ _ _ _ _ (by omega), hout1, array_set_get_ne _ _ _ _ _ (by omega)]
          exact (hinv k (by omega)).1
        · rw [ha1, array_set_get_ne _ _ _ _ _ (by omega), hout1, array_set_get_ne _ _ _ _ _ (by omega)]
          exact (hinv k (by omega)).2
    · simp only [hlt, ↓reduceIte]; apply wp_ok; dsimp only
      have hi32 : i.val = 32 := by have : ¬ (i.val < 32) := hlt; omega
      apply bytesToList_ext 64 rfl (by simp)
      intro k hk
      by_cases h32 : k < 32
      · rw [List.getElem_append_left (by simp; omega)]
        have ha : (bytesToList a)[k]'(by simp; omega) = u8ToUInt8 (a.val[k]'(by have h : a.val.length = 32 := a.property; omega)) := by
          unfold bytesToList; exact List.getElem_map _
        rw [ha, (hinv k (by omega)).1]
      · rw [List.getElem_append_right (by simp; omega)]
        have hb : (bytesToList b)[k - (bytesToList a).length]'(by simp; omega) =
            u8ToUInt8 (b.val[k - 32]'(by have h : b.val.length = 32 := b.property; omega)) := by
          simp only [bytesToList_len32]; unfold bytesToList; exact List.getElem_map _
        rw [hb]; have := (hinv (k - 32) (by omega)).2
        have hadd : 32 + (k - 32) = k := by omega
        simp only [hadd] at this; rw [this]
  · exact ⟨Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero k)⟩

theorem rust_derive_x_with_spec {T : Type _} (B : backend.VerifyBackend T)
    (hB : VerifyBackendSound B) (p d_msg r : Array Std.U8 32#usize) :
    verified_path.derive_x_with B p d_msg r ⦃ out =>
      bytesToList out = BlincsSpec.thash32 (bytesToList p) (bytesToList d_msg ++ bytesToList r) 64
        (UInt64.ofNat (BlincsSpec.tKdf 1 0)) ⦄ := by
  unfold verified_path.derive_x_with
  step with rust_pack_pair32_spec d_msg r as ⟨blk, hblk⟩
  step with rust_shape_T_H_MSG_X_spec as ⟨ctr, hctr⟩
  step with hB.thash32_in64_spec p blk ctr as ⟨out, hout⟩
  rw [hout, hblk, hctr]

theorem rust_derive_k_msg_with_spec {T : Type _} (B : backend.VerifyBackend T)
    (hB : VerifyBackendSound B) (p : Array Std.U8 32#usize) (vk : Array Std.U8 24#usize)
    (r : Array Std.U8 32#usize) (sh : shape.Shape) :
    verified_path.derive_k_msg_with B p vk r sh ⦃ out =>
      bytesToList out = BlincsSpec.thash32 (bytesToList p)
        ((bytesToList r).take 32 ++ (bytesToList vk).take 24 ++ bytesToList sh.raw)
        60 (UInt64.ofNat (BlincsSpec.tKdf 12 0)) ⦄ := by
  unfold verified_path.derive_k_msg_with shape.Shape.to_bytes
  have hmax := usize_max_ge
  have hsll : shape.SALT_LEN.val = 32 := by unfold shape.SALT_LEN; rfl
  have hvkl : shape.VERIFYING_KEY_LEN.val = 24 := by unfold shape.VERIFYING_KEY_LEN; rfl
  have hloop0 :
      verified_path.derive_k_msg_with_loop0 r (Array.repeat 60#usize 0#u8) 0#usize ⦃ m1 =>
        ∀ k (hk : k < 32),
          m1.val[k]'(by have h : m1.val.length = 60 := m1.property; omega) =
            r.val[k]'(by have h : r.val.length = 32 := r.property; omega) ⦄ := by
    unfold verified_path.derive_k_msg_with_loop0
    apply loop.spec_decr_nat
      (inv := fun p => ∃ (hi : p.2.val ≤ 32),
        ∀ k (hk : k < p.2.val),
          p.1.val[k]'(by have h : p.1.val.length = 60 := p.1.property; omega) =
            r.val[k]'(by have h : r.val.length = 32 := r.property; omega))
      (measure := fun p => 32 - p.2.val)
    · intro ⟨m, i⟩ ⟨hi, hinv⟩; dsimp only at hi hinv
      unfold verified_path.derive_k_msg_with_loop0.body
      by_cases hlt : i < shape.SALT_LEN
      · simp only [hlt, ↓reduceIte]; have hiv : i.val < 32 := by have : i.val < shape.SALT_LEN.val := hlt; omega
        step as ⟨b, hb⟩; step as ⟨m', hm'⟩; step as ⟨i1, hi1⟩
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro k hk
        by_cases hki : k = i.val
        · subst hki; rw [hm', array_set_get_self, hb]
        · rw [hm', array_set_get_ne _ _ _ _ _ (by omega)]; exact hinv k (by omega)
      · simp only [hlt, ↓reduceIte]; apply wp_ok; dsimp only
        have hi32 : i.val = 32 := by have : ¬ (i.val < shape.SALT_LEN.val) := hlt; omega
        exact fun k hk => hinv k (by omega)
    · exact ⟨Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  step with hloop0 as ⟨m1, hm1⟩
  have hloop1 :
      verified_path.derive_k_msg_with_loop1 vk m1 0#usize ⦃ m2 =>
        (∀ k (hk : k < 32),
          m2.val[k]'(by have h : m2.val.length = 60 := m2.property; omega) =
            r.val[k]'(by have h : r.val.length = 32 := r.property; omega)) ∧
        (∀ k (hk : k < 24),
          m2.val[32 + k]'(by have h : m2.val.length = 60 := m2.property; omega) =
            vk.val[k]'(by have h : vk.val.length = 24 := vk.property; omega)) ⦄ := by
    unfold verified_path.derive_k_msg_with_loop1
    apply loop.spec_decr_nat
      (inv := fun p => ∃ (hj : p.2.val ≤ 24),
        (∀ k (hk : k < 32),
          p.1.val[k]'(by have h : p.1.val.length = 60 := p.1.property; omega) =
            r.val[k]'(by have h : r.val.length = 32 := r.property; omega)) ∧
        (∀ k (hk : k < p.2.val),
          p.1.val[32 + k]'(by have h : p.1.val.length = 60 := p.1.property; omega) =
            vk.val[k]'(by have h : vk.val.length = 24 := vk.property; omega)))
      (measure := fun p => 24 - p.2.val)
    · intro ⟨m, j⟩ ⟨hj, hr, hvk⟩; dsimp only at hj hr hvk
      unfold verified_path.derive_k_msg_with_loop1.body
      by_cases hlt : j < shape.VERIFYING_KEY_LEN
      · simp only [hlt, ↓reduceIte]; have hjv : j.val < 24 := by have : j.val < shape.VERIFYING_KEY_LEN.val := hlt; omega
        step as ⟨b, hb⟩; step as ⟨idx, hidx⟩; step as ⟨m', hm'⟩; step as ⟨j1, hj1⟩
        refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
        · intro k hk; rw [hm', array_set_get_ne _ _ _ _ _ (by omega)]; exact hr k hk
        · intro k hk
          by_cases hkj : k = j.val
          · subst hkj
            have heq : 32 + j.val = idx.val := by omega
            have hset := array_set_get_self m idx b (by have h : (m.set idx b).val.length = 60 := (m.set idx b).property; omega)
            rw [hm']; simp only [heq]; rw [hset, hb]
          · rw [hm', array_set_get_ne _ _ _ _ _ (by omega)]; exact hvk k (by omega)
      · simp only [hlt, ↓reduceIte]; apply wp_ok; dsimp only
        have hj24 : j.val = 24 := by have : ¬ (j.val < shape.VERIFYING_KEY_LEN.val) := hlt; omega
        exact ⟨hr, fun k hk => hvk k (by omega)⟩
    · exact ⟨Nat.zero_le _, hm1, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  step with hloop1 as ⟨m2, hm2_r, hm2_vk⟩
  step as ⟨s0, hs0⟩; step as ⟨m3, hm3⟩
  step as ⟨s1, hs1⟩; step as ⟨m4, hm4⟩
  step as ⟨s2, hs2⟩; step as ⟨m5, hm5⟩
  step as ⟨s3, hs3⟩; step as ⟨m6, hm6⟩
  step with rust_shape_T_K_MSG_spec as ⟨ctr, hctr⟩
  step with hB.thash32_in60_spec p m6 ctr as ⟨out, hout⟩
  have hm6_eq : bytesToList m6 =
      (bytesToList r).take 32 ++ (bytesToList vk).take 24 ++ bytesToList sh.raw := by
    rw [List.take_of_length_le (by simp : (bytesToList r).length ≤ 32),
        List.take_of_length_le (by simp : (bytesToList vk).length ≤ 24)]
    apply bytesToList_ext 60 rfl (by simp)
    intro k hk
    by_cases h56 : k < 56
    · rw [List.getElem_append_left (by simp; omega)]
      have hpres : m6.val[k]'(by have h : m6.val.length = 60 := m6.property; omega) =
          m2.val[k]'(by have h : m2.val.length = 60 := m2.property; omega) := by
        rw [hm6, array_set_get_ne _ _ _ _ _ (by change 59 ≠ k; omega),
            hm5, array_set_get_ne _ _ _ _ _ (by change 58 ≠ k; omega),
            hm4, array_set_get_ne _ _ _ _ _ (by change 57 ≠ k; omega),
            hm3, array_set_get_ne _ _ _ _ _ (by change 56 ≠ k; omega)]
      by_cases h32 : k < 32
      · rw [List.getElem_append_left (by simp; omega), bytesToList_get, hpres, hm2_r k h32]
      · rw [List.getElem_append_right (by simp; omega), bytesToList_get]
        simp only [bytesToList_len32]
        have h := hm2_vk (k - 32) (by omega)
        have hadd : 32 + (k - 32) = k := by omega
        simp only [hadd] at h; rw [hpres, h]
    · rw [List.getElem_append_right (by simp; omega), bytesToList_get]
      simp only [List.length_append, bytesToList_len32, bytesToList_len24]
      rcases (show k = 56 ∨ k = 57 ∨ k = 58 ∨ k = 59 by omega) with rfl|rfl|rfl|rfl
      · rw [hm6, array_set_get_ne _ _ _ _ _ (by decide), hm5, array_set_get_ne _ _ _ _ _ (by decide),
            hm4, array_set_get_ne _ _ _ _ _ (by decide), hm3]
        have hset := array_set_get_self m2 56#usize s0 (by have h : (m2.set 56#usize s0).val.length = 60 := (m2.set 56#usize s0).property; change 56 < _; omega)
        change u8ToUInt8 ((m2.set 56#usize s0).val[(56#usize).val]'_) = _; rw [hset, hs0]
      · rw [hm6, array_set_get_ne _ _ _ _ _ (by decide), hm5, array_set_get_ne _ _ _ _ _ (by decide), hm4]
        have hset := array_set_get_self m3 57#usize s1 (by have h : (m3.set 57#usize s1).val.length = 60 := (m3.set 57#usize s1).property; change 57 < _; omega)
        change u8ToUInt8 ((m3.set 57#usize s1).val[(57#usize).val]'_) = _; rw [hset, hs1]
      · rw [hm6, array_set_get_ne _ _ _ _ _ (by decide), hm5]
        have hset := array_set_get_self m4 58#usize s2 (by have h : (m4.set 58#usize s2).val.length = 60 := (m4.set 58#usize s2).property; change 58 < _; omega)
        change u8ToUInt8 ((m4.set 58#usize s2).val[(58#usize).val]'_) = _; rw [hset, hs2]
      · rw [hm6]
        have hset := array_set_get_self m5 59#usize s3 (by have h : (m5.set 59#usize s3).val.length = 60 := (m5.set 59#usize s3).property; change 59 < _; omega)
        change u8ToUInt8 ((m5.set 59#usize s3).val[(59#usize).val]'_) = _; rw [hset, hs3]
  rw [hout, hm6_eq, hctr]

-- ========================================================================== --
-- 2. Parametric FORS + Fold11 + QuadFold64 + HT Path Verification            --
-- ========================================================================== --

private theorem u64_or_low_eq (base low : Std.U64) (s : Nat)
    (hdiv : base.val % 2 ^ s = 0) (hlow : low.val < 2 ^ s) :
    (base ||| low).val = base.val + low.val := by
  have h1 : (base ||| low).val = base.val ||| low.val := by
    change (base.bv ||| low.bv).toNat = base.bv.toNat ||| low.bv.toNat
    exact BitVec.toNat_or _ _
  rw [h1]
  have hq : base.val = (base.val / 2 ^ s) * 2 ^ s := by
    have hdm := Nat.div_add_mod base.val (2 ^ s); rw [hdiv, Nat.add_zero, Nat.mul_comm] at hdm; exact hdm.symm
  conv_lhs => rw [hq]
  rw [nat_or_add_shift (base.val / 2 ^ s) low.val s hlow, ← hq]

private theorem u16_or_low_eq (a b : Std.U16) (s : Nat)
    (hdiv : a.val % 2 ^ s = 0) (hlow : b.val < 2 ^ s) :
    (a ||| b).val = a.val + b.val := by
  have h1 : (a ||| b).val = a.val ||| b.val := by
    change (a.bv ||| b.bv).toNat = a.bv.toNat ||| b.bv.toNat
    exact BitVec.toNat_or _ _
  rw [h1]
  have hq : a.val = (a.val / 2 ^ s) * 2 ^ s := by
    have hdm := Nat.div_add_mod a.val (2 ^ s); rw [hdiv, Nat.add_zero, Nat.mul_comm] at hdm; exact hdm.symm
  conv_lhs => rw [hq]
  rw [nat_or_add_shift (a.val / 2 ^ s) b.val s hlow, ← hq]

private theorem u64_and1_val (x : Std.U64) : (x &&& 1#u64).val = x.val % 2 := by
  change (x.bv &&& 1#64).toNat = x.bv.toNat % 2
  rw [BitVec.toNat_and]; exact Nat.and_one_is_mod x.bv.toNat

private theorem u16_and1_val (x : Std.U16) : (x &&& 1#u16).val = x.val % 2 := by
  change (x.bv &&& 1#16).toNat = x.bv.toNat % 2
  rw [BitVec.toNat_and]; exact Nat.and_one_is_mod x.bv.toNat

theorem rust_fold11_with_spec {T : Type _} (B : backend.VerifyBackend T)
    (hB : VerifyBackendSound B) (p : Array Std.U8 32#usize) (j : Std.U64)
    (hj : j.val < 2 ^ 46) (roots : Array (Array Std.U8 16#usize) 11#usize) :
    verified_path.fold11_with B p j roots ⦃ out =>
      bytesToList out = BlincsSpec.fold11Spec (bytesToList p) j.val
        (fun i => if h : i < 11 then bytesToList (roots.val[i]'(by have hr : roots.val.length = 11 := roots.property; omega)) else []) ⦄ := by
  unfold verified_path.fold11_with BlincsSpec.fold11Spec
  step as ⟨a0, ha0⟩; step as ⟨a1, ha1⟩; step as ⟨a2, ha2⟩; step as ⟨a3, ha3⟩
  step with rust_pack_quad16_spec a0 a1 a2 a3 as ⟨b0, hb0⟩
  step as ⟨a4, ha4⟩; step as ⟨a5, ha5⟩; step as ⟨a6, ha6⟩; step as ⟨a7, ha7⟩
  step with rust_pack_quad16_spec a4 a5 a6 a7 as ⟨b1, hb1⟩
  step with rust_shape_t_fors_fold_spec j 0#u8 hj (by decide) as ⟨c0, hc0⟩
  step with hB.thash16_in64_spec p b0 c0 as ⟨g0, hg0⟩
  step with rust_shape_t_fors_fold_spec j 1#u8 hj (by decide) as ⟨c1, hc1⟩
  step with hB.thash16_in64_spec p b1 c1 as ⟨g1, hg1⟩
  step as ⟨a8, ha8⟩; step as ⟨a9, ha9⟩; step as ⟨a10, ha10⟩
  step with rust_pack_triple16_spec a8 a9 a10 as ⟨b2, hb2⟩
  step with rust_shape_t_fors_fold_spec j 2#u8 hj (by decide) as ⟨c2, hc2⟩
  step with hB.thash16_in48_spec p b2 c2 as ⟨g2, hg2⟩
  step with rust_pack_triple16_spec g0 g1 g2 as ⟨top, htop⟩
  step with rust_shape_t_fors_fold_spec j 3#u8 hj (by decide) as ⟨c3, hc3⟩
  step with hB.thash16_in48_spec p top c3 as ⟨out, hout⟩
  rw [hout, htop, hg0, hg1, hg2, hb0, hb1, hb2, hc0, hc1, hc2, hc3,
      ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10]
  simp only [show (0 : Nat) < 11 by decide, show (1 : Nat) < 11 by decide, show (2 : Nat) < 11 by decide,
    show (3 : Nat) < 11 by decide, show (4 : Nat) < 11 by decide, show (5 : Nat) < 11 by decide,
    show (6 : Nat) < 11 by decide, show (7 : Nat) < 11 by decide, show (8 : Nat) < 11 by decide,
    show (9 : Nat) < 11 by decide, show (10 : Nat) < 11 by decide, ↓reduceDIte]

private theorem tWotsFold_0_mod9 (l pos : Nat) : BlincsSpec.tWotsFold l pos 0 % 2 ^ 9 = 0 := by
  unfold BlincsSpec.tWotsFold BlincsSpec.hi6
  have h : pos / 2 ^ 40 * 2 ^ 58 + 2 ^ 54 + 2 * 2 ^ 51 + l * 2 ^ 49 + BlincsSpec.lo40 pos * 2 ^ 9 + 0 =
      (pos / 2 ^ 40 * 2 ^ 49 + 2 ^ 45 + 2 * 2 ^ 42 + l * 2 ^ 40 + BlincsSpec.lo40 pos) * 2 ^ 9 := by
    rw [Nat.add_zero, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul,
        Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add,
        show (49 + 9 : Nat) = 58 by decide, show (45 + 9 : Nat) = 54 by decide,
        show (42 + 9 : Nat) = 51 by decide, show (40 + 9 : Nat) = 49 by decide]
  exact (congrArg (· % 2 ^ 9) h).trans (Nat.mul_mod_left _ _)

private theorem tFors_0_0_mod16 (role j : Nat) : BlincsSpec.tFors role j 0 0 % 2 ^ 16 = 0 := by
  have h : BlincsSpec.tFors role j 0 0 = (j / 2 ^ 40 * 2 ^ 42 + role * 2 ^ 40 + BlincsSpec.lo40 j) * 2 ^ 16 := by
    unfold BlincsSpec.tFors BlincsSpec.hi6
    rw [Nat.zero_mul, Nat.add_zero, Nat.add_mul, Nat.add_mul,
        Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add,
        show (42 + 16 : Nat) = 58 by decide, show (40 + 16 : Nat) = 56 by decide]
  rw [h]; exact Nat.mul_mod_left _ _

theorem rust_quadfold64_with_spec {T : Type _} (B : backend.VerifyBackend T)
    (hB : VerifyBackendSound B) (p : Array Std.U8 32#usize)
    (layer : Std.U8) (pos : Std.U64) (hlay : layer.val < 4) (hpos : pos.val < 2 ^ 46)
    (ends : Array (Array Std.U8 16#usize) 64#usize) :
    verified_path.quadfold64_with B p layer pos ends ⦃ out =>
      bytesToList out = BlincsSpec.quadFold64Spec (bytesToList p) layer.val pos.val
        (fun i => if h : i < 64 then bytesToList (ends.val[i]'(by have he : ends.val.length = 64 := ends.property; omega)) else []) ⦄ := by
  unfold verified_path.quadfold64_with BlincsSpec.quadFold64Spec
  have hmax := usize_max_ge
  have hloop0 :
      verified_path.quadfold64_with_loop layer pos (Array.repeat 16#usize 0#u64) 0#usize ⦃ ctr16 =>
        ∀ q (hq : q < 16),
          u64ToUInt64 (ctr16.val[q]'(by have h : ctr16.val.length = 16 := ctr16.property; omega)) =
            UInt64.ofNat (BlincsSpec.tWotsFold layer.val pos.val q) ⦄ := by
    unfold verified_path.quadfold64_with_loop
    apply loop.spec_decr_nat
      (inv := fun s => ∃ (hq : s.2.val ≤ 16),
        ∀ k (hk : k < s.2.val),
          u64ToUInt64 (s.1.val[k]'(by have h : s.1.val.length = 16 := s.1.property; omega)) =
            UInt64.ofNat (BlincsSpec.tWotsFold layer.val pos.val k))
      (measure := fun s => 16 - s.2.val)
    · intro ⟨ct, q⟩ ⟨hq, hinv⟩; dsimp only at hq hinv
      unfold verified_path.quadfold64_with_loop.body
      by_cases hlt : q < 16#usize
      · simp only [hlt, ↓reduceIte]; have hqv : q.val < 16 := hlt
        step as ⟨qu8, hqu8⟩
        have hqu_val : qu8.val = q.val := by
          rw [hqu8]; change (BitVec.setWidth 8 q.bv).toNat = q.val
          rw [BitVec.toNat_setWidth, show q.bv.toNat = q.val from rfl]; exact Nat.mod_eq_of_lt (by omega)
        step with rust_shape_t_wots_fold_spec layer pos qu8 hlay hpos (by omega) as ⟨v, hv_u64, _⟩
        step as ⟨ct1, hct1⟩; step as ⟨q1, hq1⟩
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro k hk
        by_cases hkq : k = q.val
        · subst hkq; rw [hct1, array_set_get_self, hv_u64, hqu_val]
        · rw [hct1, array_set_get_ne _ _ _ _ _ (by omega)]; exact hinv k (by omega)
      · simp only [hlt, ↓reduceIte]; apply wp_ok; dsimp only
        have hq16 : q.val = 16 := by have : ¬ (q.val < 16) := hlt; omega
        exact fun k hk => hinv k (by omega)
    · exact ⟨Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  step with hloop0 as ⟨ctr16, hctr16⟩
  step with hB.thash16_quad64_x16_spec p ends ctr16 as ⟨m2, hm2_raw⟩
  have hm2 : ∀ q (hq : q < 16),
      bytesToList (m2.val[q]'(by have h : m2.val.length = 16 := m2.property; omega)) =
        BlincsSpec.thash16 (bytesToList p)
          (bytesToList (ends.val[4 * q]'(by have h : ends.val.length = 64 := ends.property; omega)) ++
           bytesToList (ends.val[4 * q + 1]'(by have h : ends.val.length = 64 := ends.property; omega)) ++
           bytesToList (ends.val[4 * q + 2]'(by have h : ends.val.length = 64 := ends.property; omega)) ++
           bytesToList (ends.val[4 * q + 3]'(by have h : ends.val.length = 64 := ends.property; omega)))
          64 (UInt64.ofNat (BlincsSpec.tWotsFold layer.val pos.val q)) := by
    intro q hq; rw [hm2_raw q hq, hctr16 q hq]
  step with rust_shape_t_wots_fold_spec layer pos 16#u8 hlay hpos (by decide) as ⟨i5, hi5, _⟩
  step with rust_shape_t_wots_fold_spec layer pos 17#u8 hlay hpos (by decide) as ⟨i6, hi6, _⟩
  step with rust_shape_t_wots_fold_spec layer pos 18#u8 hlay hpos (by decide) as ⟨i7, hi7, _⟩
  step with rust_shape_t_wots_fold_spec layer pos 19#u8 hlay hpos (by decide) as ⟨i8, hi8, _⟩
  step with hB.thash16_quad16_x4_spec p m2 (Array.make 4#usize [i5, i6, i7, i8]) as ⟨mid4, hmid4⟩
  step as ⟨a1, ha1⟩; step as ⟨a2, ha2⟩; step as ⟨a3, ha3⟩; step as ⟨a4, ha4⟩
  step with rust_pack_quad16_spec a1 a2 a3 a4 as ⟨root_blk, hroot_blk⟩
  step with rust_shape_t_wots_fold_spec layer pos 20#u8 hlay hpos (by decide) as ⟨i9, hi9, _⟩
  step with hB.thash16_in64_spec p root_blk i9 as ⟨out, hout⟩
  have hmid_spec : ∀ r (hr : r < 4),
      bytesToList (mid4.val[r]'(by have h : mid4.val.length = 4 := mid4.property; omega)) =
        BlincsSpec.thash16 (bytesToList p)
          (bytesToList (m2.val[4 * r]'(by have h : m2.val.length = 16 := m2.property; omega)) ++
           bytesToList (m2.val[4 * r + 1]'(by have h : m2.val.length = 16 := m2.property; omega)) ++
           bytesToList (m2.val[4 * r + 2]'(by have h : m2.val.length = 16 := m2.property; omega)) ++
           bytesToList (m2.val[4 * r + 3]'(by have h : m2.val.length = 16 := m2.property; omega)))
          64 (UInt64.ofNat (BlincsSpec.tWotsFold layer.val pos.val (16 + r))) := by
    intro r hr; rw [hmid4 r hr]; congr 1
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with rfl|rfl|rfl|rfl
    · exact hi5
    · exact hi6
    · exact hi7
    · exact hi8
  rw [hout, hroot_blk, ha1, ha2, ha3, ha4, hmid_spec 0 (by decide), hmid_spec 1 (by decide),
      hmid_spec 2 (by decide), hmid_spec 3 (by decide), hi9]
  have hm2' : ∀ q (hq : q < 16),
      bytesToList (m2.val[q]'(by have h : m2.val.length = 16 := m2.property; omega)) =
        BlincsSpec.thash16 (bytesToList p)
          ((if h : 4 * q < 64 then bytesToList (ends.val[4 * q]'(by have he : ends.val.length = 64 := ends.property; omega)) else []) ++
           (if h : 4 * q + 1 < 64 then bytesToList (ends.val[4 * q + 1]'(by have he : ends.val.length = 64 := ends.property; omega)) else []) ++
           (if h : 4 * q + 2 < 64 then bytesToList (ends.val[4 * q + 2]'(by have he : ends.val.length = 64 := ends.property; omega)) else []) ++
           (if h : 4 * q + 3 < 64 then bytesToList (ends.val[4 * q + 3]'(by have he : ends.val.length = 64 := ends.property; omega)) else []))
          64 (UInt64.ofNat (BlincsSpec.tWotsFold layer.val pos.val q)) := by
    intro q hq; rw [hm2 q hq]
    simp only [show 4 * q < 64 by omega, show 4 * q + 1 < 64 by omega,
      show 4 * q + 2 < 64 by omega, show 4 * q + 3 < 64 by omega, ↓reduceDIte]
  rw [hm2' 0 (by decide), hm2' 1 (by decide), hm2' 2 (by decide), hm2' 3 (by decide),
      hm2' 4 (by decide), hm2' 5 (by decide), hm2' 6 (by decide), hm2' 7 (by decide),
      hm2' 8 (by decide), hm2' 9 (by decide), hm2' 10 (by decide), hm2' 11 (by decide),
      hm2' 12 (by decide), hm2' 13 (by decide), hm2' 14 (by decide), hm2' 15 (by decide)]

theorem rust_walk_ht_path_with_spec {T : Type _} (B : backend.VerifyBackend T)
    (hB : VerifyBackendSound B) (p : Array Std.U8 32#usize) (leaf : Array Std.U8 16#usize)
    (sig : Slice Std.U8) (auth_off : Std.Usize) (layer : Std.U8) (tree : Std.U64)
    (hl : Std.U8) (leaf_idx : Std.U64)
    (hlay : layer.val < 4) (hhl1 : 1 ≤ hl.val) (hhl40 : hl.val ≤ 40)
    (htree_bd : (tree.val + 1) * 2 ^ hl.val ≤ 2 ^ 46)
    (hleaf_lt : leaf_idx.val < 2 ^ hl.val)
    (hsig_bd : auth_off.val + hl.val * 16 ≤ sig.val.length) :
    verified_path.walk_ht_path_with B p leaf sig auth_off layer tree hl leaf_idx ⦃ out =>
      bytesToList out = BlincsSpec.walkHtPathSpec (bytesToList p) (bytesToList leaf)
        (sliceToList sig) auth_off.val layer.val tree.val hl.val leaf_idx.val ⦄ := by
  unfold verified_path.walk_ht_path_with verified_path.walk_ht_path_with_loop BlincsSpec.walkHtPathSpec
  have hmax := usize_max_ge
  have hN : shape.N.val = 16 := by unfold shape.N; rfl
  have hsig_u : sig.val.length ≤ Usize.max := sig.property
  step as ⟨hl_u, hhl_u⟩
  have hhl_val : hl_u.val = hl.val := by
    rw [hhl_u]; change (BitVec.setWidth System.Platform.numBits hl.bv).toNat = hl.val
    rw [BitVec.toNat_setWidth]
    have hlt : hl.val < 2 ^ System.Platform.numBits := by
      have hb : hl.val < 256 := hl.hBounds
      cases System.Platform.numBits_eq with | inl h32 => rw [h32]; omega | inr h64 => rw [h64]; omega
    exact Nat.mod_eq_of_lt hlt
  step as ⟨alen, halen⟩; rw [hN] at halen
  step as ⟨aend, haend⟩
  step as ⟨auth, hauth⟩
  have hauth_len : auth.val.length = hl.val * 16 := by rw [hauth]; simp [List.slice]; omega
  apply loop.spec_decr_nat
    (inv := fun s => 1 ≤ s.2.2.val ∧ s.2.2.val ≤ hl.val + 1 ∧
      s.2.1.val < 2 ^ (hl.val + 1 - s.2.2.val) ∧
      BlincsSpec.walkHtPathSpec.climb (bytesToList p) (sliceToList sig) auth_off.val layer.val tree.val hl.val
        1 (bytesToList leaf) leaf_idx.val =
      BlincsSpec.walkHtPathSpec.climb (bytesToList p) (sliceToList sig) auth_off.val layer.val tree.val hl.val
        s.2.2.val (bytesToList s.1) s.2.1.val)
    (measure := fun s => hl.val + 1 - s.2.2.val)
  · intro ⟨cur, u, h⟩ ⟨hh1, hh_le, hu_lt, hclimb⟩; dsimp only at hh1 hh_le hu_lt hclimb
    unfold verified_path.walk_ht_path_with_loop.body
    by_cases hle : h <= hl
    · simp only [hle, ↓reduceIte]; have hhv : h.val ≤ hl.val := hle
      step as ⟨hm1, hhm1⟩
      step as ⟨hm1_u, hhm1_u⟩
      have hhm1_val : hm1_u.val = h.val - 1 := by
        rw [hhm1_u]; change (BitVec.setWidth System.Platform.numBits hm1.bv).toNat = h.val - 1
        rw [BitVec.toNat_setWidth]
        have hlt : hm1.val < 2 ^ System.Platform.numBits := by
          have hb : hm1.val < 256 := hm1.hBounds
          cases System.Platform.numBits_eq with | inl h32 => rw [h32]; omega | inr h64 => rw [h64]; omega
        change hm1.val % 2 ^ System.Platform.numBits = h.val - 1
        rw [Nat.mod_eq_of_lt hlt]; exact hhm1
      step as ⟨mul16, hmul16⟩
      rw [hN] at hmul16
      step with rust_read_node16_spec auth mul16 (by omega) as ⟨sib, hsib⟩
      have hsib_sig : bytesToList sib = ((sliceToList sig).drop (auth_off.val + (h.val - 1) * 16)).take 16 := by
        rw [hsib, show mul16.val = (h.val - 1) * 16 by omega]
        exact sliceToList_slice_drop_take sig auth auth_off.val (hl.val * 16) ((h.val - 1) * 16)
          (by rw [hauth]; congr 1; omega) hsig_bd (by omega)
      step as ⟨bit, hbit, _⟩
      have hbit_mod : bit.val = u.val % 2 := by rw [hbit, u64_and1_val]
      have hlr_step : (if bit = 0#u64 then ok (cur, sib) else ok (sib, cur)) ⦃ lr =>
          bytesToList lr.1 ++ bytesToList lr.2 =
            if (u.val % 2 == 0) then bytesToList cur ++ bytesToList sib else bytesToList sib ++ bytesToList cur ⦄ := by
        by_cases hz : bit = 0#u64
        · simp only [hz, ↓reduceIte]; apply wp_ok
          have hm0 : u.val % 2 = 0 := by have : bit.val = 0 := congrArg UScalar.val hz; omega
          simp only [hm0, beq_self_eq_true, ↓reduceIte]
        · simp only [hz, ↓reduceIte]; apply wp_ok
          have hm1' : u.val % 2 ≠ 0 := by intro h0; exact hz (UScalar.eq_of_val_eq (by change bit.val = 0; omega))
          simp only [beq_false_of_ne hm1', Bool.false_eq_true, ↓reduceIte]
      step with hlr_step as ⟨left, right, hlr⟩
      step with rust_pack_pair16_spec left right as ⟨pair, hpair⟩
      step as ⟨u1, hu1, _⟩
      have hu1_div : u1.val = u.val / 2 := by rw [hu1, Nat.shiftRight_eq_div_pow]
      have hu1_lt : u1.val < 2 ^ (hl.val - h.val) := by
        have hpow : 2 ^ (hl.val + 1 - h.val) = 2 * 2 ^ (hl.val - h.val) := by
          have : hl.val + 1 - h.val = (hl.val - h.val) + 1 := by omega
          rw [this, Nat.pow_succ, Nat.mul_comm]
        omega
      have hq_bd : tree.val * 2 ^ hl.val + (2 ^ (hl.val - h.val) + u1.val) < 2 ^ 46 := by
        have h2le : 2 * 2 ^ (hl.val - h.val) ≤ 2 ^ hl.val := by
          have : 2 ^ (hl.val - h.val + 1) ≤ 2 ^ hl.val := Nat.pow_le_pow_right (n := 2) (by decide) (by omega)
          rw [Nat.pow_succ, Nat.mul_comm] at this; exact this
        have hmul : (tree.val + 1) * 2 ^ hl.val = tree.val * 2 ^ hl.val + 2 ^ hl.val := by rw [Nat.add_mul, Nat.one_mul]
        omega
      step with rust_shape_t_ht_node_spec layer tree hl h u1 hlay hhl40 hh1 hhv hu1_lt hq_bd as ⟨ctr, hctr, _⟩
      step with hB.thash16_in32_spec p pair ctr as ⟨cur1, hcur1⟩
      step as ⟨h1, hh1'⟩
      refine ⟨by omega, by omega, by rw [show hl.val + 1 - h1.val = hl.val - h.val by omega]; exact hu1_lt, ?_, by omega⟩
      rw [hclimb]
      conv_lhs => unfold BlincsSpec.walkHtPathSpec.climb
      simp only [show ¬ (h.val > hl.val) by omega, ↓reduceIte]
      rw [hcur1, hpair, hlr, hctr, hsib_sig, show h.val + 1 = h1.val by omega, ← hu1_div]
    · simp only [hle, ↓reduceIte]; apply wp_ok; dsimp only
      have hgt : h.val > hl.val := by have : ¬ (h.val ≤ hl.val) := hle; omega
      rw [hclimb]; conv_rhs => unfold BlincsSpec.walkHtPathSpec.climb
      simp only [hgt, ↓reduceIte]
  · refine ⟨by simp, by change 1 ≤ hl.val + 1; omega, by simpa using hleaf_lt, rfl⟩

private theorem verify_fors_loop1_inner_spec (j : Std.U64) (sig : Slice Std.U8)
    (y : Array (Array Std.U8 16#usize) 11#usize) (idx : Array Std.U16 11#usize)
    (pairs : Array (Array Std.U8 32#usize) 11#usize) (nctrs : Array Std.U64 11#usize)
    (start_off off : Std.Usize) (h : Std.Usize)
    (hj : j.val < 2 ^ 46)
    (hh1 : 1 ≤ h.val) (hh12 : h.val ≤ 12)
    (hoff : off.val = start_off.val + h.val * 11 * 16)
    (hsig_bd : start_off.val + 2288 ≤ sig.val.length)
    (hidx_lt : ∀ t (ht : t < 11), (idx.val[t]'(by have hi : idx.val.length = 11 := idx.property; omega)).val < 2 ^ (13 - h.val)) :
    verified_path.verify_fors_with_loop1_loop0 j sig y idx pairs nctrs off h 0#usize ⦃ q =>
      q.2.2.2.val = start_off.val + (h.val + 1) * 11 * 16 ∧
      ∀ t (ht : t < 11),
        let prev_idx := (idx.val[t]'(by have hi : idx.val.length = 11 := idx.property; omega)).val
        let sib := ((sliceToList sig).drop (start_off.val + (h.val * 11 + t) * 16)).take 16
        let cur := bytesToList (y.val[t]'(by have hy : y.val.length = 11 := y.property; omega))
        (q.1.val[t]'(by have hq1 : q.1.val.length = 11 := q.1.property; omega)).val = prev_idx / 2 ∧
        bytesToList (q.2.1.val[t]'(by have hq2 : q.2.1.val.length = 11 := q.2.1.property; omega)) =
          (if prev_idx % 2 == 0 then cur ++ sib else sib ++ cur) ∧
        u64ToUInt64 (q.2.2.1.val[t]'(by have hq3 : q.2.2.1.val.length = 11 := q.2.2.1.property; omega)) =
          UInt64.ofNat (BlincsSpec.tForsNode j.val t h.val (prev_idx / 2)) ⦄ := by
  have hmax := usize_max_ge
  have hN : shape.N.val = 16 := by unfold shape.N; rfl
  have hFK : shape.FORS_K.val = 11 := by unfold shape.FORS_K; rfl
  have hsig_u : sig.val.length ≤ Usize.max := by
    have := (Slice.len sig).hBounds
    have h1 : (Slice.len sig).val = sig.val.length := rfl
    have hum : Usize.max = 2 ^ UScalarTy.Usize.numBits - 1 := by simp [Usize.max, Usize.numBits]
    omega
  unfold verified_path.verify_fors_with_loop1_loop0
  apply loop.spec_decr_nat
    (inv := fun r => ∃ (ht11 : r.2.2.2.2.val ≤ 11),
      r.2.2.2.1.val = start_off.val + (h.val * 11 + r.2.2.2.2.val) * 16 ∧
      (∀ t (ht1 : r.2.2.2.2.val ≤ t) (ht2 : t < 11),
        r.1.val[t]'(by have hi : r.1.val.length = 11 := r.1.property; omega) =
          idx.val[t]'(by have hi : idx.val.length = 11 := idx.property; omega)) ∧
      (∀ t (ht : t < r.2.2.2.2.val),
        let prev_idx := (idx.val[t]'(by have hi : idx.val.length = 11 := idx.property; omega)).val
        let sib := ((sliceToList sig).drop (start_off.val + (h.val * 11 + t) * 16)).take 16
        let cur := bytesToList (y.val[t]'(by have hy : y.val.length = 11 := y.property; omega))
        (r.1.val[t]'(by have hi : r.1.val.length = 11 := r.1.property; omega)).val = prev_idx / 2 ∧
        bytesToList (r.2.1.val[t]'(by have hp : r.2.1.val.length = 11 := r.2.1.property; omega)) =
          (if prev_idx % 2 == 0 then cur ++ sib else sib ++ cur) ∧
        u64ToUInt64 (r.2.2.1.val[t]'(by have hn : r.2.2.1.val.length = 11 := r.2.2.1.property; omega)) =
          UInt64.ofNat (BlincsSpec.tForsNode j.val t h.val (prev_idx / 2))))
    (measure := fun r => 11 - r.2.2.2.2.val)
  · intro ⟨idx', pr', nc', off', t⟩ ⟨ht11, hoff', hpres, hdone⟩
    dsimp only at ht11 hoff' hpres hdone
    unfold verified_path.verify_fors_with_loop1_loop0.body
    by_cases hlt : t < shape.FORS_K
    · simp only [hlt, ↓reduceIte]; have htv : t.val < 11 := by have : t.val < shape.FORS_K.val := hlt; omega
      step with rust_read_node16_spec sig off' (by omega) as ⟨sib, hsib⟩
      step as ⟨off1, hoff1⟩
      step as ⟨iv, hiv⟩
      have hiv_eq : iv = idx.val[t.val]'(by have hi : idx.val.length = 11 := idx.property; omega) := by
        rw [hiv, hpres t.val (Nat.le_refl _) htv]
      step as ⟨bit, hbit, _⟩
      have hbit_mod : bit.val = iv.val % 2 := by rw [hbit, u16_and1_val]
      have hlr_step : (if bit = 0#u16 then do let a1 ← Array.index_usize y t; ok (a1, sib)
          else do let a1 ← Array.index_usize y t; ok (sib, a1)) ⦃ lr =>
            bytesToList lr.1 ++ bytesToList lr.2 = if iv.val % 2 == 0 then
              bytesToList (y.val[t.val]'(by have hy : y.val.length = 11 := y.property; omega)) ++ bytesToList sib
            else bytesToList sib ++ bytesToList (y.val[t.val]'(by have hy : y.val.length = 11 := y.property; omega)) ⦄ := by
        by_cases hz : bit = 0#u16
        · simp only [hz, ↓reduceIte]
          have hm0 : iv.val % 2 = 0 := by have : bit.val = 0 := congrArg UScalar.val hz; omega
          simp only [hm0, beq_self_eq_true, ↓reduceIte]
          step as ⟨a1, ha1⟩; rw [ha1]
        · simp only [hz, ↓reduceIte]
          have hm1 : iv.val % 2 ≠ 0 := by intro h0; exact hz (UScalar.eq_of_val_eq (by change bit.val = 0; omega))
          simp only [beq_false_of_ne hm1, Bool.false_eq_true, ↓reduceIte]
          step as ⟨a1, ha1⟩; rw [ha1]
      step with hlr_step as ⟨left, right, hlr⟩
      step with rust_pack_pair16_spec left right as ⟨a, ha⟩
      rw [hlr] at ha
      step as ⟨pr1, hpr1⟩
      step as ⟨iv_div, hiv_div, _⟩
      have hiv_div_val : iv_div.val = iv.val / 2 := by rw [hiv_div, Nat.shiftRight_eq_div_pow]
      step as ⟨idx1, hidx1⟩
      step as ⟨tu8, htu8⟩
      have htu8_val : tu8.val = t.val := by
        rw [htu8]; change (BitVec.setWidth 8 t.bv).toNat = t.val
        rw [BitVec.toNat_setWidth, show t.bv.toNat = t.val from rfl]; exact Nat.mod_eq_of_lt (by omega)
      step as ⟨hu8, hhu8⟩
      have hhu8_val : hu8.val = h.val := by
        rw [hhu8]; change (BitVec.setWidth 8 h.bv).toNat = h.val
        rw [BitVec.toNat_setWidth, show h.bv.toNat = h.val from rfl]; exact Nat.mod_eq_of_lt (by omega)
      step as ⟨iv_read, hiv_read⟩
      have hiv_read_eq : iv_read = iv_div := by rw [hiv_read, hidx1, array_set_get_self]
      have hiv_div_lt : iv_div.val < 2 ^ (12 - h.val) := by
        have hlt_prev := hidx_lt t.val htv
        have hpow : 2 ^ (13 - h.val) = 2 * 2 ^ (12 - h.val) := by
          have : 13 - h.val = (12 - h.val) + 1 := by omega
          rw [this, Nat.pow_succ, Nat.mul_comm]
        rw [← hiv_eq] at hlt_prev; omega
      step with BlincsShapeProof.rust_shape_t_fors_node_spec j tu8 hu8 iv_read hj (by omega) (by omega) (by omega)
        (by rw [hhu8_val, hiv_read_eq]; exact hiv_div_lt) as ⟨ctr, hctr_u64, _⟩
      rw [htu8_val, hhu8_val, hiv_read_eq, hiv_div_val] at hctr_u64
      step as ⟨nc1, hnc1⟩
      step as ⟨t1, ht1⟩
      refine ⟨⟨by omega, by omega, ?_, ?_⟩, by omega⟩
      · intro k hk1 hk2
        rw [hidx1, array_set_get_ne _ _ _ _ _ (by omega)]; exact hpres k (by omega) hk2
      · intro k hk
        by_cases hkt : k = t.val
        · subst hkt; refine ⟨?_, ?_, ?_⟩
          · rw [hidx1, array_set_get_self, hiv_div_val, hiv_eq]
          · rw [hpr1, array_set_get_self, ha, hsib, hiv_eq, hoff']
          · rw [hnc1, array_set_get_self, hctr_u64, hiv_eq]
        · refine ⟨?_, ?_, ?_⟩
          · rw [hidx1, array_set_get_ne _ _ _ _ _ (by omega)]; exact (hdone k (by omega)).1
          · rw [hpr1, array_set_get_ne _ _ _ _ _ (by omega)]; exact (hdone k (by omega)).2.1
          · rw [hnc1, array_set_get_ne _ _ _ _ _ (by omega)]; exact (hdone k (by omega)).2.2
    · simp only [hlt, ↓reduceIte]; apply wp_ok; dsimp only
      have ht_eq11 : t.val = 11 := by have : ¬ (t.val < shape.FORS_K.val) := hlt; omega
      exact ⟨by omega, fun k hk => hdone k (by omega)⟩
  · exact ⟨Nat.zero_le _, by change off.val = start_off.val + (h.val * 11 + 0) * 16; omega,
      fun _ _ _ => rfl, fun k hk => absurd hk (Nat.not_lt_zero k)⟩

theorem rust_verify_fors_with_spec {T : Type _} (B : backend.VerifyBackend T)
    (hB : VerifyBackendSound B) (p : Array Std.U8 32#usize) (j : Std.U64)
    (xs : Array Std.U16 11#usize) (sig : Slice Std.U8) (start_off : Std.Usize)
    (hj : j.val < 2 ^ 46)
    (hxs_lt : ∀ i (hi : i < 11), (xs.val[i]'(by have h : xs.val.length = 11 := xs.property; omega)).val < 4096)
    (hsig_bd : start_off.val + 2288 ≤ sig.val.length) :
    verified_path.verify_fors_with B p j xs sig start_off ⦃ out =>
      bytesToList out = BlincsSpec.forsVerifyPKSpec (bytesToList p) j.val
        (xs.val.map (fun w => w.val)) (sliceToList sig) start_off.val ⦄ := by
  unfold verified_path.verify_fors_with BlincsSpec.forsVerifyPKSpec
  have hmax := usize_max_ge
  have hN : shape.N.val = 16 := by unfold shape.N; rfl
  have hFK : shape.FORS_K.val = 11 := by unfold shape.FORS_K; rfl
  have hFA : shape.FORS_A.val = 12 := by unfold shape.FORS_A; rfl
  have hsig_u : sig.val.length ≤ Usize.max := sig.property
  have hfl : shape.FORS_SECTION_LEN ⦃ x => x.val = 2288 ⦄ := by
    unfold shape.FORS_SECTION_LEN shape.FORS_A shape.FORS_K shape.N; step*
  step with hfl as ⟨flen, hflen⟩
  step as ⟨fend, hfend⟩
  step as ⟨fors_sig, hfors_sig⟩
  have hfs_len : fors_sig.val.length = 2288 := by rw [hfors_sig]; simp [List.slice]; omega
  have hloop0 :
      verified_path.verify_fors_with_loop0 j xs fors_sig
        (Array.repeat 11#usize (Array.repeat 16#usize 0#u8)) (Array.repeat 11#usize 0#u64) 0#usize ⦃ r =>
          ∀ t (ht : t < 11),
            bytesToList (r.1.val[t]'(by have h : r.1.val.length = 11 := r.1.property; omega)) =
              ((sliceToList sig).drop (start_off.val + t * 16)).take 16 ∧
            u64ToUInt64 (r.2.val[t]'(by have h : r.2.val.length = 11 := r.2.property; omega)) =
              UInt64.ofNat (BlincsSpec.tForsLeaf j.val t (xs.val[t]'(by have h : xs.val.length = 11 := xs.property; omega)).val) ⦄ := by
    unfold verified_path.verify_fors_with_loop0
    apply loop.spec_decr_nat
      (inv := fun s => ∃ (hi : s.2.2.val ≤ 11),
        ∀ t (ht : t < s.2.2.val),
          bytesToList (s.1.val[t]'(by have h : s.1.val.length = 11 := s.1.property; omega)) =
            ((sliceToList sig).drop (start_off.val + t * 16)).take 16 ∧
          u64ToUInt64 (s.2.1.val[t]'(by have h : s.2.1.val.length = 11 := s.2.1.property; omega)) =
            UInt64.ofNat (BlincsSpec.tForsLeaf j.val t (xs.val[t]'(by have h : xs.val.length = 11 := xs.property; omega)).val))
      (measure := fun s => 11 - s.2.2.val)
    · intro ⟨lin, lctr, i⟩ ⟨hi, hinv⟩; dsimp only at hi hinv
      unfold verified_path.verify_fors_with_loop0.body
      by_cases hlt : i < shape.FORS_K
      · simp only [hlt, ↓reduceIte]; have hiv : i.val < 11 := by have : i.val < shape.FORS_K.val := hlt; omega
        step as ⟨i1, hi1⟩; rw [hN] at hi1
        step with rust_read_node16_spec fors_sig i1 (by omega) as ⟨a, ha⟩
        step as ⟨lin1, hlin1⟩; step as ⟨i3, hi3⟩
        have hi3_val : i3.val = i.val := by
          rw [hi3]; change (BitVec.setWidth 8 i.bv).toNat = i.val
          rw [BitVec.toNat_setWidth]; change i.val % 2 ^ 8 = i.val; exact Nat.mod_eq_of_lt (by omega)
        step as ⟨i4, hi4⟩
        step with rust_shape_t_fors_leaf_spec j i3 i4 hj (by omega) (by rw [hi4]; exact hxs_lt i.val hiv) as ⟨i5, hi5⟩
        step as ⟨lctr1, hlctr1⟩; step as ⟨i6, hi6⟩
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro t ht
        by_cases hti : t = i.val
        · subst hti; constructor
          · rw [hlin1, array_set_get_self, ha, hi1]
            exact sliceToList_slice_drop_take sig fors_sig start_off.val 2288 (i.val * 16)
              (by rw [hfors_sig]; congr 1; omega) hsig_bd (by omega)
          · rw [hlctr1, array_set_get_self, hi5, hi3_val, hi4]
        · constructor
          · rw [hlin1, array_set_get_ne _ _ _ _ _ (by omega)]; exact (hinv t (by omega)).1
          · rw [hlctr1, array_set_get_ne _ _ _ _ _ (by omega)]; exact (hinv t (by omega)).2
      · simp only [hlt, ↓reduceIte]; apply wp_ok; dsimp only
        have hi11 : i.val = 11 := by have : ¬ (i.val < shape.FORS_K.val) := hlt; omega
        exact fun t ht => hinv t (by omega)
    · exact ⟨Nat.zero_le _, fun t ht => absurd ht (Nat.not_lt_zero t)⟩
  step with hloop0 as ⟨leaves_in, leaf_ctrs, hlin⟩
  step with hB.thash16_in16_x11_spec p leaves_in leaf_ctrs as ⟨y0, hy0⟩
  step as ⟨off0, hoff0⟩; rw [hFK, hN] at hoff0
  have hloop1 :
      verified_path.verify_fors_with_loop1 B p j fors_sig y0 xs
        (Array.repeat 11#usize (Array.repeat 32#usize 0#u8)) (Array.repeat 11#usize 0#u64) off0 1#usize ⦃ yF =>
          ∀ t (ht : t < 11),
            bytesToList (yF.val[t]'(by have h : yF.val.length = 11 := yF.property; omega)) =
              BlincsSpec.forsClimbTree (bytesToList p) j.val t (sliceToList sig) start_off.val
                ((xs.val.map (fun w => w.val)).getD t 0) ⦄ := by
    unfold verified_path.verify_fors_with_loop1
    apply loop.spec_decr_nat
      (inv := fun s => ∃ (hh1 : 1 ≤ s.2.2.2.2.2.val) (hh13 : s.2.2.2.2.2.val ≤ 13),
        s.2.2.2.2.1.val = s.2.2.2.2.2.val * 11 * 16 ∧
        ∀ t (ht : t < 11),
          (s.2.1.val[t]'(by have h : s.2.1.val.length = 11 := s.2.1.property; omega)).val < 2 ^ (13 - s.2.2.2.2.2.val) ∧
          BlincsSpec.forsClimbTree (bytesToList p) j.val t (sliceToList sig) start_off.val
            ((xs.val.map (fun w => w.val)).getD t 0) =
          BlincsSpec.forsClimbTree.climb (bytesToList p) j.val t (sliceToList sig) start_off.val
            s.2.2.2.2.2.val (bytesToList (s.1.val[t]'(by have h : s.1.val.length = 11 := s.1.property; omega)))
            (s.2.1.val[t]'(by have h : s.2.1.val.length = 11 := s.2.1.property; omega)).val)
      (measure := fun s => 13 - s.2.2.2.2.2.val)
    · intro ⟨y, idx, pairs, nctrs, off, h⟩ ⟨hh1, hh13, hoff, hinv⟩
      dsimp only at hh1 hh13 hoff hinv
      unfold verified_path.verify_fors_with_loop1.body
      by_cases hle : h <= shape.FORS_A
      · simp only [hle, ↓reduceIte]; have hhv : h.val ≤ 12 := by have : h.val ≤ shape.FORS_A.val := hle; omega
        step with verify_fors_loop1_inner_spec j fors_sig y idx pairs nctrs 0#usize off h hj
          hh1 hhv (by change off.val = 0 + h.val * 11 * 16; omega) (by change 0 + 2288 ≤ fors_sig.val.length; omega) (fun t ht => (hinv t ht).1)
          as ⟨idx1, pairs1, nctrs1, off1, hoff1, hinner_t⟩
        step with hB.thash16_in32_x11_spec p pairs1 nctrs1 as ⟨y1, hy1⟩
        step as ⟨h1, hh1'⟩
        refine ⟨⟨by omega, by omega, by change off1.val = 0 + (h.val + 1) * 11 * 16 at hoff1; omega, ?_⟩, by omega⟩
        intro t ht
        have ⟨hidx1_t, hpr1_t, hnc1_t⟩ := hinner_t t ht
        have ⟨hlt_prev, hcl_prev⟩ := hinv t ht
        have hsib_eq : ((sliceToList fors_sig).drop (0 + (h.val * 11 + t) * 16)).take 16 =
            ((sliceToList sig).drop (start_off.val + (h.val * 11 + t) * 16)).take 16 := by
          rw [Nat.zero_add]
          exact sliceToList_slice_drop_take sig fors_sig start_off.val 2288 ((h.val * 11 + t) * 16)
            (by rw [hfors_sig]; congr 1; omega) hsig_bd (by omega)
        constructor
        · have hpow : 2 ^ (13 - h.val) = 2 * 2 ^ (13 - h1.val) := by
            have : 13 - h.val = (13 - h1.val) + 1 := by omega
            rw [this, Nat.pow_succ, Nat.mul_comm]
          omega
        · rw [hcl_prev]
          conv_lhs => unfold BlincsSpec.forsClimbTree.climb
          simp only [show ¬ (h.val > 12) by omega, ↓reduceIte]
          rw [hy1 t ht, hpr1_t, hsib_eq, hnc1_t, hidx1_t, show h.val + 1 = h1.val by omega]
      · simp only [hle, ↓reduceIte]; apply wp_ok; dsimp only
        have hh_eq13 : h.val = 13 := by have : ¬ (h.val ≤ shape.FORS_A.val) := hle; omega
        intro t ht
        have hcl := (hinv t ht).2
        rw [hcl]; conv_rhs => unfold BlincsSpec.forsClimbTree.climb
        simp only [show h.val > 12 by omega, ↓reduceIte]
    · dsimp only
      refine ⟨by decide, by decide, by change off0.val = 1 * 11 * 16; omega, ?_⟩
      intro t ht
      have hgetd : (xs.val.map (fun w => w.val)).getD t 0 = (xs.val[t]'(by have h : xs.val.length = 11 := xs.property; omega)).val := by
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map]
      constructor
      · have := hxs_lt t ht; change (xs.val[t]'_).val < 2 ^ (13 - 1); omega
      · unfold BlincsSpec.forsClimbTree
        rw [hgetd, hy0 t ht, (hlin t ht).1, (hlin t ht).2]; rfl
  step with hloop1 as ⟨y1, hy1⟩
  step with rust_fold11_with_spec B hB p j hj y1 as ⟨out, hout⟩
  rw [hout]
  have hfun : (fun i => if h : i < 11 then bytesToList (y1.val[i]'(by have hr : y1.val.length = 11 := y1.property; omega)) else []) =
      fun i => if i < 11 then BlincsSpec.forsClimbTree (bytesToList p) j.val i (sliceToList sig) start_off.val
        ((xs.val.map (fun w => w.val)).getD i 0) else [] := by
    funext i; by_cases hi : i < 11 <;> simp [hi, hy1]
  unfold BlincsSpec.fold11Spec
  simp only [show (0 : Nat) < 11 by decide, show (1 : Nat) < 11 by decide, show (2 : Nat) < 11 by decide,
    show (3 : Nat) < 11 by decide, show (4 : Nat) < 11 by decide, show (5 : Nat) < 11 by decide,
    show (6 : Nat) < 11 by decide, show (7 : Nat) < 11 by decide, show (8 : Nat) < 11 by decide,
    show (9 : Nat) < 11 by decide, show (10 : Nat) < 11 by decide, ↓reduceDIte, hy1]

-- ========================================================================== --
-- 3. Parametric 4-Wave WOTS-MT SIMD Schedule (`22+22+22+23 = 89`)            --
--    ≡ Sequential `BlincsSpec.wotsVerifyPKSpec`                              --
-- ========================================================================== --

private theorem wotsChainWalk_snoc (p : List UInt8) (l pos c : Nat) (v : List UInt8) (s k : Nat) :
    BlincsSpec.thash16 p (BlincsSpec.wotsChainWalk p l pos c v s k) 16
      (UInt64.ofNat (BlincsSpec.tWotsChain l pos c (s + k))) =
      BlincsSpec.wotsChainWalk p l pos c v s (k + 1) := by
  induction k generalizing v s with
  | zero => simp [BlincsSpec.wotsChainWalk]
  | succ m ih =>
    unfold BlincsSpec.wotsChainWalk
    rw [show s + (m + 1) = (s + 1) + m by omega]
    exact ih _ (s + 1)

private theorem rust_t_wots_chain_eq (layer : Std.U8) (posu : Std.U64) (c st : Std.U8) (l pos : Nat)
    (hlay : layer.val = l ∧ l < 4) (hpos : posu.val = pos ∧ pos < 2 ^ 46)
    (hc : c.val < 64) (hst : st.val < 4) :
    shape.t_wots_chain layer posu c st ⦃ r =>
      u64ToUInt64 r = UInt64.ofNat (BlincsSpec.tWotsChain l pos c.val st.val) ⦄ := by
  refine Std.WP.spec_mono (BlincsShapeProof.rust_shape_t_wots_chain_spec layer posu c st
    (by omega) (by omega) hc hst) fun r hr => ?_
  rw [hr.1, hlay.1, hpos.1]

private abbrev u8Val (b : Std.U8) : Nat := b.val

private theorem u8_cast_usize_val (x : Std.U8) : (UScalar.cast .Usize x).val = x.val := by
  change (BitVec.setWidth System.Platform.numBits x.bv).toNat = x.val
  rw [BitVec.toNat_setWidth]
  have hx : x.val < 256 := x.hBounds
  have hlt : x.val < 2 ^ System.Platform.numBits := by
    cases System.Platform.numBits_eq with | inl h32 => rw [h32]; omega | inr h64 => rw [h64]; omega
  exact Nat.mod_eq_of_lt hlt

private theorem array_u8_mem_map {n : Std.Usize} (a : Array Std.U8 n) (i : Nat) (hi : i < a.val.length) :
    (a.val[i]'hi).val ∈ a.val.map u8Val :=
  List.mem_map.mpr ⟨a.val[i]'hi, List.getElem_mem hi, rfl⟩

private theorem array_u8_nodup_ne {n : Std.Usize} (a : Array Std.U8 n)
    (hnd : (a.val.map u8Val).Nodup) (i j : Nat) (hi : i < a.val.length) (hj : j < a.val.length)
    (hne : i ≠ j) : (a.val[i]'hi).val ≠ (a.val[j]'hj).val := by
  intro heq
  have hi' : i < (a.val.map u8Val).length := by rw [List.length_map]; exact hi
  have hj' : j < (a.val.map u8Val).length := by rw [List.length_map]; exact hj
  have hget : (a.val.map u8Val)[i]'hi' = (a.val.map u8Val)[j]'hj' := by
    rw [List.getElem_map, List.getElem_map]; exact heq
  exact hne ((List.Nodup.getElem_inj_iff hnd).mp hget)

private theorem array_set_get_eq {α : Type} {n : Std.Usize} (a : Array α n) (i : Std.Usize) (v : α)
    (idx : Nat) (hidx : idx = i.val) (h : idx < (a.set i v).val.length) :
    (a.set i v).val[idx]'h = v := by
  subst hidx; exact array_set_get_self a i v h

private theorem list_get_eq_of_idx {α : Type} (l : List α) {i j : Nat} (h : i = j)
    (hi : i < l.length) (hj : j < l.length) : l[i]'hi = l[j]'hj := by
  subst h; rfl

private theorem mem_4of4 {α : Type} {a b c d : List α} {x : α} (h : x ∈ a) : x ∈ a ++ b ++ c ++ d :=
  List.mem_append_left d (List.mem_append_left c (List.mem_append_left b h))
private theorem mem_3of4 {α : Type} {a b c d : List α} {x : α} (h : x ∈ b) : x ∈ a ++ b ++ c ++ d :=
  List.mem_append_left d (List.mem_append_left c (List.mem_append_right a h))
private theorem mem_2of4 {α : Type} {a b c d : List α} {x : α} (h : x ∈ c) : x ∈ a ++ b ++ c ++ d :=
  List.mem_append_left d (List.mem_append_right (a ++ b) h)
private theorem mem_1of4 {α : Type} {a b c d : List α} {x : α} (h : x ∈ d) : x ∈ a ++ b ++ c ++ d :=
  List.mem_append_right (a ++ b ++ c) h

private theorem wots_wave12_gather_w1 {T α : Type _} (B : backend.VerifyBackend T)
    (hB : VerifyBackendSound B) (p : Array Std.U8 32#usize) (layer : Std.U8) (posu : Std.U64)
    (l pos : Nat) (hlay : layer.val = l ∧ l < 4) (hpos : posu.val = pos ∧ pos < 2 ^ 46)
    (b4 : Array Std.U8 6#usize) (b3 : Array Std.U8 9#usize) (b2 : Array Std.U8 12#usize)
    (ends : Array (Array Std.U8 16#usize) 64#usize) (init : Nat → List UInt8)
    (hends : ∀ c (hc : c < 64), bytesToList (ends.val[c]'(by have h : ends.val.length = 64 := ends.property; omega)) = init c)
    (hb4_lt : ∀ i (hi : i < 6), (b4.val[i]'(by have h : b4.val.length = 6 := b4.property; omega)).val < 64)
    (hb3_lt : ∀ j (hj : j < 9), (b3.val[j]'(by have h : b3.val.length = 9 := b3.property; omega)).val < 64)
    (hb2_lt : ∀ k (hk : k < 12), (b2.val[k]'(by have h : b2.val.length = 12 := b2.property; omega)).val < 64)
    (k : Array (Array Std.U8 16#usize) 22#usize → Array Std.U64 22#usize → Result α) (Q : α → Prop)
    (hk : ∀ w_b wc3,
        (∀ i (hi : i < 6), let c := (b4.val[i]'(by have h : b4.val.length = 6 := b4.property; omega)).val
          bytesToList (w_b.val[i]'(by have h : w_b.val.length = 22 := w_b.property; omega)) =
            BlincsSpec.wotsChainWalk (bytesToList p) l pos c (init c) 0 1) →
        (∀ j (hj : j < 9), let c := (b3.val[j]'(by have h : b3.val.length = 9 := b3.property; omega)).val
          bytesToList (w_b.val[6 + j]'(by have h : w_b.val.length = 22 := w_b.property; omega)) =
            BlincsSpec.wotsChainWalk (bytesToList p) l pos c (init c) 1 1) →
        (∀ m (hm : m < 7), let c := (b2.val[m]'(by have h : b2.val.length = 12 := b2.property; omega)).val
          bytesToList (w_b.val[15 + m]'(by have h : w_b.val.length = 22 := w_b.property; omega)) =
            BlincsSpec.wotsChainWalk (bytesToList p) l pos c (init c) 2 1) →
        k w_b wc3 ⦃ Q ⦄) :
    (do
      let a := Array.repeat 16#usize 0#u8
      let w_in := Array.repeat 22#usize a
      let w_ctr := Array.repeat 22#usize 0#u64
      let (w_in1, w_ctr1) ← verified_path.wots_wave12_loop0 layer posu b4 ends w_in w_ctr 0#usize
      let (w_in2, w_ctr2) ← verified_path.wots_wave12_loop1 layer posu b3 ends w_in1 w_ctr1 0#usize
      let (w_in3, w_ctr3) ← verified_path.wots_wave12_loop2 layer posu b2 ends w_in2 w_ctr2 0#usize
      let w_b ← B.thash16_in16_x22 p w_in3 w_ctr3
      k w_b w_ctr3) ⦃ Q ⦄ := by
  have hmax := usize_max_ge
  have hl0 : verified_path.wots_wave12_loop0 layer posu b4 ends
      (Array.repeat 22#usize (Array.repeat 16#usize 0#u8)) (Array.repeat 22#usize 0#u64) 0#usize ⦃ q =>
        ∀ i (hi : i < 6),
          let c := (b4.val[i]'(by have h : b4.val.length = 6 := b4.property; omega)).val
          bytesToList (q.1.val[i]'(by have h : q.1.val.length = 22 := q.1.property; omega)) = init c ∧
          u64ToUInt64 (q.2.val[i]'(by have h : q.2.val.length = 22 := q.2.property; omega)) =
            UInt64.ofNat (BlincsSpec.tWotsChain l pos c 0) ⦄ := by
    unfold verified_path.wots_wave12_loop0
    apply loop.spec_decr_nat
      (inv := fun s => ∃ (hi : s.2.2.val ≤ 6), ∀ t (ht : t < s.2.2.val),
        let c := (b4.val[t]'(by have h : b4.val.length = 6 := b4.property; omega)).val
        bytesToList (s.1.val[t]'(by have h : s.1.val.length = 22 := s.1.property; omega)) = init c ∧
        u64ToUInt64 (s.2.1.val[t]'(by have h : s.2.1.val.length = 22 := s.2.1.property; omega)) =
          UInt64.ofNat (BlincsSpec.tWotsChain l pos c 0))
      (measure := fun s => 6 - s.2.2.val)
    · intro ⟨wi, wc, i⟩ ⟨hi, hinv⟩; dsimp only at hi hinv; unfold verified_path.wots_wave12_loop0.body
      by_cases hlt : i < 6#usize
      · simp only [hlt, ↓reduceIte]; have hiv : i.val < 6 := hlt
        step as ⟨c, hc⟩; step as ⟨cu, hcu⟩; have hcu_v : cu.val = c.val := by rw [hcu]; exact u8_cast_usize_val c
        have hc_lt : c.val < 64 := by rw [hc]; exact hb4_lt i.val hiv
        step as ⟨a, ha⟩; step as ⟨wi1, hwi1⟩
        step with rust_t_wots_chain_eq layer posu c 0#u8 l pos hlay hpos hc_lt (by decide) as ⟨ct, hct⟩
        step as ⟨wc1, hwc1⟩; step as ⟨i1, hi1⟩
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro t ht; by_cases hti : t = i.val
        · subst hti; refine ⟨?_, ?_⟩
          · rw [hwi1, array_set_get_self, ha, hends _ (by omega)]; exact congrArg init (hcu_v.trans (congrArg UScalar.val hc))
          · rw [hwc1, array_set_get_self, hct, hc]
        · exact ⟨by rw [hwi1, array_set_get_ne _ _ _ _ _ (by omega)]; exact (hinv t (by omega)).1,
                 by rw [hwc1, array_set_get_ne _ _ _ _ _ (by omega)]; exact (hinv t (by omega)).2⟩
      · simp only [hlt, ↓reduceIte]; apply wp_ok; dsimp only
        have hi6 : i.val = 6 := by have : ¬ (i.val < 6) := hlt; omega
        exact fun t ht => hinv t (by omega)
    · exact ⟨Nat.zero_le _, fun t ht => absurd ht (Nat.not_lt_zero t)⟩
  step with hl0 as ⟨wi1, wc1, hwi1⟩
  have hl1 : verified_path.wots_wave12_loop1 layer posu b3 ends wi1 wc1 0#usize ⦃ q =>
        (∀ i (hi : i < 6), let c := (b4.val[i]'(by have h : b4.val.length = 6 := b4.property; omega)).val
          bytesToList (q.1.val[i]'(by have h : q.1.val.length = 22 := q.1.property; omega)) = init c ∧
          u64ToUInt64 (q.2.val[i]'(by have h : q.2.val.length = 22 := q.2.property; omega)) =
            UInt64.ofNat (BlincsSpec.tWotsChain l pos c 0)) ∧
        (∀ j (hj : j < 9), let c := (b3.val[j]'(by have h : b3.val.length = 9 := b3.property; omega)).val
          bytesToList (q.1.val[6 + j]'(by have h : q.1.val.length = 22 := q.1.property; omega)) = init c ∧
          u64ToUInt64 (q.2.val[6 + j]'(by have h : q.2.val.length = 22 := q.2.property; omega)) =
            UInt64.ofNat (BlincsSpec.tWotsChain l pos c 1)) ⦄ := by
    unfold verified_path.wots_wave12_loop1
    apply loop.spec_decr_nat
      (inv := fun s => ∃ (hj : s.2.2.val ≤ 9),
        (∀ i (hi : i < 6), let c := (b4.val[i]'(by have h : b4.val.length = 6 := b4.property; omega)).val
          bytesToList (s.1.val[i]'(by have h : s.1.val.length = 22 := s.1.property; omega)) = init c ∧
          u64ToUInt64 (s.2.1.val[i]'(by have h : s.2.1.val.length = 22 := s.2.1.property; omega)) =
            UInt64.ofNat (BlincsSpec.tWotsChain l pos c 0)) ∧
        (∀ t (ht : t < s.2.2.val), let c := (b3.val[t]'(by have h : b3.val.length = 9 := b3.property; omega)).val
          bytesToList (s.1.val[6 + t]'(by have h : s.1.val.length = 22 := s.1.property; omega)) = init c ∧
          u64ToUInt64 (s.2.1.val[6 + t]'(by have h : s.2.1.val.length = 22 := s.2.1.property; omega)) =
            UInt64.ofNat (BlincsSpec.tWotsChain l pos c 1)))
      (measure := fun s => 9 - s.2.2.val)
    · intro ⟨wi, wc, j⟩ ⟨hj, hlo, hhi⟩; dsimp only at hj hlo hhi; unfold verified_path.wots_wave12_loop1.body
      by_cases hlt : j < 9#usize
      · simp only [hlt, ↓reduceIte]; have hjv : j.val < 9 := hlt
        step as ⟨c, hc⟩; step as ⟨cu, hcu⟩; have hcu_v : cu.val = c.val := by rw [hcu]; exact u8_cast_usize_val c
        have hc_lt : c.val < 64 := by rw [hc]; exact hb3_lt j.val hjv
        step as ⟨a, ha⟩; step as ⟨idx, hidx⟩; step as ⟨wi', hwi'⟩
        step with rust_t_wots_chain_eq layer posu c 1#u8 l pos hlay hpos hc_lt (by decide) as ⟨ct, hct⟩
        step as ⟨wc', hwc'⟩; step as ⟨j1, hj1⟩
        refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
        · intro i hi; exact ⟨by rw [hwi', array_set_get_ne _ _ _ _ _ (by omega)]; exact (hlo i hi).1,
                             by rw [hwc', array_set_get_ne _ _ _ _ _ (by omega)]; exact (hlo i hi).2⟩
        · intro t ht; by_cases htj : t = j.val
          · subst htj
            have heq : 6 + j.val = idx.val := by omega
            have hsw := array_set_get_self wi idx a (by have h : (wi.set idx a).val.length = 22 := (wi.set idx a).property; omega)
            have hsc := array_set_get_self wc idx ct (by have h : (wc.set idx ct).val.length = 22 := (wc.set idx ct).property; omega)
            refine ⟨?_, ?_⟩
            · rw [hwi']; simp only [heq]; rw [hsw, ha, hends _ (by omega)]; exact congrArg init (hcu_v.trans (congrArg UScalar.val hc))
            · rw [hwc']; simp only [heq]; rw [hsc, hct, hc]
          · exact ⟨by rw [hwi', array_set_get_ne _ _ _ _ _ (by omega)]; exact (hhi t (by omega)).1,
                   by rw [hwc', array_set_get_ne _ _ _ _ _ (by omega)]; exact (hhi t (by omega)).2⟩
      · simp only [hlt, ↓reduceIte]; apply wp_ok; dsimp only
        have hj9 : j.val = 9 := by have : ¬ (j.val < 9) := hlt; omega
        exact ⟨hlo, fun t ht => hhi t (by omega)⟩
    · exact ⟨Nat.zero_le _, hwi1, fun t ht => absurd ht (Nat.not_lt_zero t)⟩
  step with hl1 as ⟨wi2, wc2, hwi2_4, hwi2_3⟩
  have hl2 : verified_path.wots_wave12_loop2 layer posu b2 ends wi2 wc2 0#usize ⦃ q =>
        (∀ i (hi : i < 6), let c := (b4.val[i]'(by have h : b4.val.length = 6 := b4.property; omega)).val
          bytesToList (q.1.val[i]'(by have h : q.1.val.length = 22 := q.1.property; omega)) = init c ∧
          u64ToUInt64 (q.2.val[i]'(by have h : q.2.val.length = 22 := q.2.property; omega)) =
            UInt64.ofNat (BlincsSpec.tWotsChain l pos c 0)) ∧
        (∀ j (hj : j < 9), let c := (b3.val[j]'(by have h : b3.val.length = 9 := b3.property; omega)).val
          bytesToList (q.1.val[6 + j]'(by have h : q.1.val.length = 22 := q.1.property; omega)) = init c ∧
          u64ToUInt64 (q.2.val[6 + j]'(by have h : q.2.val.length = 22 := q.2.property; omega)) =
            UInt64.ofNat (BlincsSpec.tWotsChain l pos c 1)) ∧
        (∀ k (hk : k < 7), let c := (b2.val[k]'(by have h : b2.val.length = 12 := b2.property; omega)).val
          bytesToList (q.1.val[15 + k]'(by have h : q.1.val.length = 22 := q.1.property; omega)) = init c ∧
          u64ToUInt64 (q.2.val[15 + k]'(by have h : q.2.val.length = 22 := q.2.property; omega)) =
            UInt64.ofNat (BlincsSpec.tWotsChain l pos c 2)) ⦄ := by
    unfold verified_path.wots_wave12_loop2
    apply loop.spec_decr_nat
      (inv := fun s => ∃ (hk : s.2.2.val ≤ 7),
        (∀ i (hi : i < 6), let c := (b4.val[i]'(by have h : b4.val.length = 6 := b4.property; omega)).val
          bytesToList (s.1.val[i]'(by have h : s.1.val.length = 22 := s.1.property; omega)) = init c ∧
          u64ToUInt64 (s.2.1.val[i]'(by have h : s.2.1.val.length = 22 := s.2.1.property; omega)) =
            UInt64.ofNat (BlincsSpec.tWotsChain l pos c 0)) ∧
        (∀ j (hj : j < 9), let c := (b3.val[j]'(by have h : b3.val.length = 9 := b3.property; omega)).val
          bytesToList (s.1.val[6 + j]'(by have h : s.1.val.length = 22 := s.1.property; omega)) = init c ∧
          u64ToUInt64 (s.2.1.val[6 + j]'(by have h : s.2.1.val.length = 22 := s.2.1.property; omega)) =
            UInt64.ofNat (BlincsSpec.tWotsChain l pos c 1)) ∧
        (∀ t (ht : t < s.2.2.val), let c := (b2.val[t]'(by have h : b2.val.length = 12 := b2.property; omega)).val
          bytesToList (s.1.val[15 + t]'(by have h : s.1.val.length = 22 := s.1.property; omega)) = init c ∧
          u64ToUInt64 (s.2.1.val[15 + t]'(by have h : s.2.1.val.length = 22 := s.2.1.property; omega)) =
            UInt64.ofNat (BlincsSpec.tWotsChain l pos c 2)))
      (measure := fun s => 7 - s.2.2.val)
    · intro ⟨wi, wc, k⟩ ⟨hk, h4, h3, h2⟩; dsimp only at hk h4 h3 h2; unfold verified_path.wots_wave12_loop2.body
      by_cases hlt : k < 7#usize
      · simp only [hlt, ↓reduceIte]; have hkv : k.val < 7 := hlt
        step as ⟨c, hc⟩; step as ⟨cu, hcu⟩; have hcu_v : cu.val = c.val := by rw [hcu]; exact u8_cast_usize_val c
        have hc_lt : c.val < 64 := by rw [hc]; exact hb2_lt k.val (by omega)
        step as ⟨a, ha⟩; step as ⟨idx, hidx⟩; step as ⟨wi', hwi'⟩
        step with rust_t_wots_chain_eq layer posu c 2#u8 l pos hlay hpos hc_lt (by decide) as ⟨ct, hct⟩
        step as ⟨wc', hwc'⟩; step as ⟨k1, hk1⟩
        refine ⟨⟨by omega, ?_, ?_, ?_⟩, by omega⟩
        · intro i hi; exact ⟨by rw [hwi', array_set_get_ne _ _ _ _ _ (by omega)]; exact (h4 i hi).1,
                             by rw [hwc', array_set_get_ne _ _ _ _ _ (by omega)]; exact (h4 i hi).2⟩
        · intro j hj; exact ⟨by rw [hwi', array_set_get_ne _ _ _ _ _ (by omega)]; exact (h3 j hj).1,
                             by rw [hwc', array_set_get_ne _ _ _ _ _ (by omega)]; exact (h3 j hj).2⟩
        · intro t ht; by_cases htk : t = k.val
          · subst htk
            have heq : 15 + k.val = idx.val := by omega
            have hsw := array_set_get_self wi idx a (by have h : (wi.set idx a).val.length = 22 := (wi.set idx a).property; omega)
            have hsc := array_set_get_self wc idx ct (by have h : (wc.set idx ct).val.length = 22 := (wc.set idx ct).property; omega)
            refine ⟨?_, ?_⟩
            · rw [hwi']; simp only [heq]; rw [hsw, ha, hends _ (by omega)]; exact congrArg init (hcu_v.trans (congrArg UScalar.val hc))
            · rw [hwc']; simp only [heq]; rw [hsc, hct, hc]
          · exact ⟨by rw [hwi', array_set_get_ne _ _ _ _ _ (by omega)]; exact (h2 t (by omega)).1,
                   by rw [hwc', array_set_get_ne _ _ _ _ _ (by omega)]; exact (h2 t (by omega)).2⟩
      · simp only [hlt, ↓reduceIte]; apply wp_ok; dsimp only
        have hk7 : k.val = 7 := by have : ¬ (k.val < 7) := hlt; omega
        exact ⟨h4, h3, fun t ht => h2 t (by omega)⟩
    · exact ⟨Nat.zero_le _, hwi2_4, hwi2_3, fun t ht => absurd ht (Nat.not_lt_zero t)⟩
  step with hl2 as ⟨wi3, wc3, hwi3_4, hwi3_3, hwi3_2⟩
  step with hB.thash16_in16_x22_spec p wi3 wc3 as ⟨w_b, hw_b⟩
  apply hk w_b wc3
  · intro i hi; rw [hw_b i (by omega), (hwi3_4 i hi).1, (hwi3_4 i hi).2]; exact wotsChainWalk_snoc (bytesToList p) l pos _ _ 0 0
  · intro j hj; rw [hw_b (6 + j) (by omega), (hwi3_3 j hj).1, (hwi3_3 j hj).2]; exact wotsChainWalk_snoc (bytesToList p) l pos _ _ 1 0
  · intro m hm; rw [hw_b (15 + m) (by omega), (hwi3_2 m hm).1, (hwi3_2 m hm).2]; exact wotsChainWalk_snoc (bytesToList p) l pos _ _ 2 0

private theorem wots_wave12_step2a {α : Type _} (layer : Std.U8) (posu : Std.U64)
    (l pos : Nat) (hlay : layer.val = l ∧ l < 4) (hpos : posu.val = pos ∧ pos < 2 ^ 46) (p_bytes : List UInt8)
    (b4 : Array Std.U8 6#usize) (b3 : Array Std.U8 9#usize) (b2 : Array Std.U8 12#usize)
    (ends : Array (Array Std.U8 16#usize) 64#usize)
    (w_b : Array (Array Std.U8 16#usize) 22#usize) (wc3 : Array Std.U64 22#usize)
    (init : Nat → List UInt8)
    (hends : ∀ c (hc : c < 64), bytesToList (ends.val[c]'(by have h : ends.val.length = 64 := ends.property; omega)) = init c)
    (hwb_2 : ∀ k (hk : k < 7), let c := (b2.val[k]'(by have h : b2.val.length = 12 := b2.property; omega)).val
      bytesToList (w_b.val[15 + k]'(by have h : w_b.val.length = 22 := w_b.property; omega)) =
        BlincsSpec.wotsChainWalk p_bytes l pos c (init c) 2 1)
    (hb4_lt : ∀ i (hi : i < 6), (b4.val[i]'(by have h : b4.val.length = 6 := b4.property; omega)).val < 64)
    (hb3_lt : ∀ j (hj : j < 9), (b3.val[j]'(by have h : b3.val.length = 9 := b3.property; omega)).val < 64)
    (hb2_lt : ∀ k (hk : k < 12), (b2.val[k]'(by have h : b2.val.length = 12 := b2.property; omega)).val < 64)
    (hnd_b2 : (b2.val.map u8Val).Nodup)
    (k : Array Std.U64 22#usize → Array (Array Std.U8 16#usize) 64#usize → Result α) (Q : α → Prop)
    (hk : ∀ wc5 ends1,
        (∀ i (hi : i < 6), u64ToUInt64 (wc5.val[i]'(by have h : wc5.val.length = 22 := wc5.property; omega)) =
          UInt64.ofNat (BlincsSpec.tWotsChain l pos (b4.val[i]'(by have h : b4.val.length = 6 := b4.property; omega)).val 1)) →
        (∀ j (hj : j < 9), u64ToUInt64 (wc5.val[6 + j]'(by have h : wc5.val.length = 22 := wc5.property; omega)) =
          UInt64.ofNat (BlincsSpec.tWotsChain l pos (b3.val[j]'(by have h : b3.val.length = 9 := b3.property; omega)).val 2)) →
        (∀ m (hm : m < 7), let c := (b2.val[m]'(by have h : b2.val.length = 12 := b2.property; omega)).val
          bytesToList (ends1.val[c]'(by have h : ends1.val.length = 64 := ends1.property; have := hb2_lt m (by omega); omega)) =
            BlincsSpec.wotsChainWalk p_bytes l pos c (init c) 2 1) →
        (∀ c (hc : c < 64), (∀ m (hm : m < 7), c ≠ (b2.val[m]'(by have h : b2.val.length = 12 := b2.property; omega)).val) →
          bytesToList (ends1.val[c]'(by have h : ends1.val.length = 64 := ends1.property; omega)) = init c) →
        k wc5 ends1 ⦃ Q ⦄) :
    (do
      let w_ctr4 ← verified_path.wots_wave12_loop3 layer posu b4 wc3 0#usize
      let w_ctr5 ← verified_path.wots_wave12_loop4 layer posu b3 w_ctr4 0#usize
      let ends1 ← verified_path.wots_wave12_loop5 b2 ends w_b 0#usize
      k w_ctr5 ends1) ⦃ Q ⦄ := by
  have hmax := usize_max_ge
  have hl3 : verified_path.wots_wave12_loop3 layer posu b4 wc3 0#usize ⦃ wc4 =>
        ∀ i (hi : i < 6), u64ToUInt64 (wc4.val[i]'(by have h : wc4.val.length = 22 := wc4.property; omega)) =
          UInt64.ofNat (BlincsSpec.tWotsChain l pos (b4.val[i]'(by have h : b4.val.length = 6 := b4.property; omega)).val 1) ⦄ := by
    unfold verified_path.wots_wave12_loop3
    apply loop.spec_decr_nat
      (inv := fun s => ∃ (hi : s.2.val ≤ 6), ∀ t (ht : t < s.2.val),
        u64ToUInt64 (s.1.val[t]'(by have h : s.1.val.length = 22 := s.1.property; omega)) =
          UInt64.ofNat (BlincsSpec.tWotsChain l pos (b4.val[t]'(by have h : b4.val.length = 6 := b4.property; omega)).val 1))
      (measure := fun s => 6 - s.2.val)
    · intro ⟨wc, i⟩ ⟨hi, hinv⟩; dsimp only at hi hinv; unfold verified_path.wots_wave12_loop3.body
      by_cases hlt : i < 6#usize
      · simp only [hlt, ↓reduceIte]; have hiv : i.val < 6 := hlt
        step as ⟨c, hc⟩; step with rust_t_wots_chain_eq layer posu c 1#u8 l pos hlay hpos (by rw [hc]; exact hb4_lt i.val hiv) (by decide) as ⟨ct, hct⟩
        step as ⟨wc', hwc'⟩; step as ⟨i1, hi1⟩
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro t ht; by_cases hti : t = i.val
        · subst hti; rw [hwc', array_set_get_self, hct, hc]
        · rw [hwc', array_set_get_ne _ _ _ _ _ (by omega)]; exact hinv t (by omega)
      · simp only [hlt, ↓reduceIte]; apply wp_ok; dsimp only
        have hi6 : i.val = 6 := by have : ¬ (i.val < 6) := hlt; omega
        exact fun t ht => hinv t (by omega)
    · exact ⟨Nat.zero_le _, fun t ht => absurd ht (Nat.not_lt_zero t)⟩
  step with hl3 as ⟨wc4, hwc4⟩
  have hl4 : verified_path.wots_wave12_loop4 layer posu b3 wc4 0#usize ⦃ wc5 =>
        (∀ i (hi : i < 6), u64ToUInt64 (wc5.val[i]'(by have h : wc5.val.length = 22 := wc5.property; omega)) =
          UInt64.ofNat (BlincsSpec.tWotsChain l pos (b4.val[i]'(by have h : b4.val.length = 6 := b4.property; omega)).val 1)) ∧
        (∀ j (hj : j < 9), u64ToUInt64 (wc5.val[6 + j]'(by have h : wc5.val.length = 22 := wc5.property; omega)) =
          UInt64.ofNat (BlincsSpec.tWotsChain l pos (b3.val[j]'(by have h : b3.val.length = 9 := b3.property; omega)).val 2)) ⦄ := by
    unfold verified_path.wots_wave12_loop4
    apply loop.spec_decr_nat
      (inv := fun s => ∃ (hj : s.2.val ≤ 9),
        (∀ i (hi : i < 6), u64ToUInt64 (s.1.val[i]'(by have h : s.1.val.length = 22 := s.1.property; omega)) =
          UInt64.ofNat (BlincsSpec.tWotsChain l pos (b4.val[i]'(by have h : b4.val.length = 6 := b4.property; omega)).val 1)) ∧
        (∀ t (ht : t < s.2.val), u64ToUInt64 (s.1.val[6 + t]'(by have h : s.1.val.length = 22 := s.1.property; omega)) =
          UInt64.ofNat (BlincsSpec.tWotsChain l pos (b3.val[t]'(by have h : b3.val.length = 9 := b3.property; omega)).val 2)))
      (measure := fun s => 9 - s.2.val)
    · intro ⟨wc, j⟩ ⟨hj, h4, h3⟩; dsimp only at hj h4 h3; unfold verified_path.wots_wave12_loop4.body
      by_cases hlt : j < 9#usize
      · simp only [hlt, ↓reduceIte]; have hjv : j.val < 9 := hlt
        step as ⟨c, hc⟩; step with rust_t_wots_chain_eq layer posu c 2#u8 l pos hlay hpos (by rw [hc]; exact hb3_lt j.val hjv) (by decide) as ⟨ct, hct⟩
        step as ⟨idx, hidx⟩; step as ⟨wc', hwc'⟩; step as ⟨j1, hj1⟩
        refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
        · intro i hi; rw [hwc', array_set_get_ne _ _ _ _ _ (by omega)]; exact h4 i hi
        · intro t ht; by_cases htj : t = j.val
          · subst htj; have heq : 6 + j.val = idx.val := by omega
            have hsc := array_set_get_self wc idx ct (by have h : (wc.set idx ct).val.length = 22 := (wc.set idx ct).property; omega)
            rw [hwc']; simp only [heq]; rw [hsc, hct, hc]
          · rw [hwc', array_set_get_ne _ _ _ _ _ (by omega)]; exact h3 t (by omega)
      · simp only [hlt, ↓reduceIte]; apply wp_ok; dsimp only
        have hj9 : j.val = 9 := by have : ¬ (j.val < 9) := hlt; omega
        exact ⟨h4, fun t ht => h3 t (by omega)⟩
    · exact ⟨Nat.zero_le _, hwc4, fun t ht => absurd ht (Nat.not_lt_zero t)⟩
  step with hl4 as ⟨wc5, hwc5_4, hwc5_3⟩
  have hl5 : verified_path.wots_wave12_loop5 b2 ends w_b 0#usize ⦃ ends1 =>
        (∀ k (hk : k < 7), let c := (b2.val[k]'(by have h : b2.val.length = 12 := b2.property; omega)).val
          bytesToList (ends1.val[c]'(by have h : ends1.val.length = 64 := ends1.property; have := hb2_lt k (by omega); omega)) =
            BlincsSpec.wotsChainWalk p_bytes l pos c (init c) 2 1) ∧
        (∀ c (hc : c < 64), (∀ k (hk : k < 7), c ≠ (b2.val[k]'(by have h : b2.val.length = 12 := b2.property; omega)).val) →
          bytesToList (ends1.val[c]'(by have h : ends1.val.length = 64 := ends1.property; omega)) = init c) ⦄ := by
    unfold verified_path.wots_wave12_loop5
    apply loop.spec_decr_nat
      (inv := fun s => ∃ (hk : s.2.val ≤ 7),
        (∀ t (ht : t < s.2.val), let c := (b2.val[t]'(by have h : b2.val.length = 12 := b2.property; omega)).val
          bytesToList (s.1.val[c]'(by have h : s.1.val.length = 64 := s.1.property; have := hb2_lt t (by omega); omega)) =
            BlincsSpec.wotsChainWalk p_bytes l pos c (init c) 2 1) ∧
        (∀ c (hc : c < 64), (∀ t (ht : t < s.2.val), c ≠ (b2.val[t]'(by have h : b2.val.length = 12 := b2.property; omega)).val) →
          bytesToList (s.1.val[c]'(by have h : s.1.val.length = 64 := s.1.property; omega)) = init c))
      (measure := fun s => 7 - s.2.val)
    · intro ⟨e, k⟩ ⟨hk, hdone, hpres⟩; dsimp only at hk hdone hpres; unfold verified_path.wots_wave12_loop5.body
      by_cases hlt : k < 7#usize
      · simp only [hlt, ↓reduceIte]; have hkv : k.val < 7 := hlt
        step as ⟨idx, hidx⟩; step as ⟨a, ha⟩; step as ⟨c, hc⟩; step as ⟨cu, hcu⟩
        have hcu_v : cu.val = c.val := by rw [hcu]; exact u8_cast_usize_val c
        have hc_lt : c.val < 64 := by rw [hc]; exact hb2_lt k.val (by omega)
        step as ⟨e1, he1⟩; step as ⟨k1, hk1⟩
        refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
        · intro t ht; by_cases htk : t = k.val
          · subst htk
            have hceq : (b2.val[k.val]'(by have h : b2.val.length = 12 := b2.property; omega)).val = cu.val := by
              rw [hcu_v, hc]
            have hidx_e : idx.val = 15 + k.val := by omega
            rw [he1, array_set_get_eq e cu a _ hceq, ha, list_get_eq_of_idx w_b.val hidx_e]
            exact hwb_2 k.val hkv
          · have hne : cu.val ≠ (b2.val[t]'(by have h : b2.val.length = 12 := b2.property; omega)).val := by
              rw [hcu_v, hc]; exact array_u8_nodup_ne b2 hnd_b2 k.val t (by have h : b2.val.length = 12 := b2.property; omega) (by have h : b2.val.length = 12 := b2.property; omega) (by omega)
            rw [he1, array_set_get_ne _ _ _ _ _ hne]; exact hdone t (by omega)
        · intro x hx hne_all
          have hne : cu.val ≠ x := by rw [hcu_v, hc]; exact Ne.symm (hne_all k.val (by omega))
          rw [he1, array_set_get_ne _ _ _ _ _ hne]; exact hpres x hx (fun t ht => hne_all t (by omega))
      · simp only [hlt, ↓reduceIte]; apply wp_ok; dsimp only
        have hk7 : k.val = 7 := by have : ¬ (k.val < 7) := hlt; omega
        exact ⟨fun t ht => hdone t (by omega), fun x hx hne => hpres x hx (fun t ht => hne t (by omega))⟩
    · exact ⟨Nat.zero_le _, fun t ht => absurd ht (Nat.not_lt_zero t), fun c hc _ => hends c hc⟩
  step with hl5 as ⟨ends1, hends1_b2, hends1_pres⟩
  exact hk wc5 ends1 hwc5_4 hwc5_3 hends1_b2 hends1_pres

private theorem wots_wave12_step2b {α : Type _} (layer : Std.U8) (posu : Std.U64)
    (l pos : Nat) (hlay : layer.val = l ∧ l < 4) (hpos : posu.val = pos ∧ pos < 2 ^ 46) (p_bytes : List UInt8)
    (b4 : Array Std.U8 6#usize) (b3 : Array Std.U8 9#usize)
    (b2 : Array Std.U8 12#usize) (b1 : Array Std.U8 14#usize)
    (ends1 : Array (Array Std.U8 16#usize) 64#usize)
    (w_b : Array (Array Std.U8 16#usize) 22#usize) (wc5 : Array Std.U64 22#usize)
    (init : Nat → List UInt8)
    (hwb_4 : ∀ i (hi : i < 6), let c := (b4.val[i]'(by have h : b4.val.length = 6 := b4.property; omega)).val
      bytesToList (w_b.val[i]'(by have h : w_b.val.length = 22 := w_b.property; omega)) =
        BlincsSpec.wotsChainWalk p_bytes l pos c (init c) 0 1)
    (hwb_3 : ∀ j (hj : j < 9), let c := (b3.val[j]'(by have h : b3.val.length = 9 := b3.property; omega)).val
      bytesToList (w_b.val[6 + j]'(by have h : w_b.val.length = 22 := w_b.property; omega)) =
        BlincsSpec.wotsChainWalk p_bytes l pos c (init c) 1 1)
    (hwc5_4 : ∀ i (hi : i < 6), u64ToUInt64 (wc5.val[i]'(by have h : wc5.val.length = 22 := wc5.property; omega)) =
      UInt64.ofNat (BlincsSpec.tWotsChain l pos (b4.val[i]'(by have h : b4.val.length = 6 := b4.property; omega)).val 1))
    (hwc5_3 : ∀ j (hj : j < 9), u64ToUInt64 (wc5.val[6 + j]'(by have h : wc5.val.length = 22 := wc5.property; omega)) =
      UInt64.ofNat (BlincsSpec.tWotsChain l pos (b3.val[j]'(by have h : b3.val.length = 9 := b3.property; omega)).val 2))
    (hb2_lt : ∀ k (hk : k < 12), (b2.val[k]'(by have h : b2.val.length = 12 := b2.property; omega)).val < 64)
    (hb1_lt : ∀ n (hn : n < 14), (b1.val[n]'(by have h : b1.val.length = 14 := b1.property; omega)).val < 64)
    (hends1_pres : ∀ c (hc : c < 64), (∀ k (hk : k < 7), c ≠ (b2.val[k]'(by have h : b2.val.length = 12 := b2.property; omega)).val) →
      bytesToList (ends1.val[c]'(by have h : ends1.val.length = 64 := ends1.property; omega)) = init c)
    (hnd_b2 : (b2.val.map u8Val).Nodup)
    (hdisj_b2_b1 : ∀ x ∈ b2.val.map u8Val, x ∉ b1.val.map u8Val)
    (k : Array Std.U64 22#usize → Array (Array Std.U8 16#usize) 22#usize → Result α) (Q : α → Prop)
    (hk : ∀ wc7 wb2,
        (∀ i (hi : i < 6), let c := (b4.val[i]'(by have h : b4.val.length = 6 := b4.property; omega)).val
          bytesToList (wb2.val[i]'(by have h : wb2.val.length = 22 := wb2.property; omega)) =
            BlincsSpec.wotsChainWalk p_bytes l pos c (init c) 0 1 ∧
          u64ToUInt64 (wc7.val[i]'(by have h : wc7.val.length = 22 := wc7.property; omega)) =
            UInt64.ofNat (BlincsSpec.tWotsChain l pos c 1)) →
        (∀ j (hj : j < 9), let c := (b3.val[j]'(by have h : b3.val.length = 9 := b3.property; omega)).val
          bytesToList (wb2.val[6 + j]'(by have h : wb2.val.length = 22 := wb2.property; omega)) =
            BlincsSpec.wotsChainWalk p_bytes l pos c (init c) 1 1 ∧
          u64ToUInt64 (wc7.val[6 + j]'(by have h : wc7.val.length = 22 := wc7.property; omega)) =
            UInt64.ofNat (BlincsSpec.tWotsChain l pos c 2)) →
        (∀ m (hm : m < 5), let c := (b2.val[7 + m]'(by have h : b2.val.length = 12 := b2.property; omega)).val
          bytesToList (wb2.val[15 + m]'(by have h : wb2.val.length = 22 := wb2.property; omega)) = init c ∧
          u64ToUInt64 (wc7.val[15 + m]'(by have h : wc7.val.length = 22 := wc7.property; omega)) =
            UInt64.ofNat (BlincsSpec.tWotsChain l pos c 2)) →
        (∀ n (hn : n < 2), let c := (b1.val[n]'(by have h : b1.val.length = 14 := b1.property; omega)).val
          bytesToList (wb2.val[20 + n]'(by have h : wb2.val.length = 22 := wb2.property; omega)) = init c ∧
          u64ToUInt64 (wc7.val[20 + n]'(by have h : wc7.val.length = 22 := wc7.property; omega)) =
            UInt64.ofNat (BlincsSpec.tWotsChain l pos c 3)) →
        k wc7 wb2 ⦃ Q ⦄) :
    (do
      let (w_ctr6, w_b1) ← verified_path.wots_wave12_loop6 layer posu b2 ends1 wc5 w_b 0#usize
      let (w_ctr7, w_b2) ← verified_path.wots_wave12_loop7 layer posu b1 ends1 w_ctr6 w_b1 0#usize
      k w_ctr7 w_b2) ⦃ Q ⦄ := by
  have hmax := usize_max_ge
  -- Loops 6 & 7: load b2[7..12] (step 2) into 15..20 and b1[0..2] (step 3) into 20..22
  have hl6 : verified_path.wots_wave12_loop6 layer posu b2 ends1 wc5 w_b 0#usize ⦃ q =>
        (∀ i (hi : i < 6), let c := (b4.val[i]'(by have h : b4.val.length = 6 := b4.property; omega)).val
          bytesToList (q.2.val[i]'(by have h : q.2.val.length = 22 := q.2.property; omega)) =
            BlincsSpec.wotsChainWalk p_bytes l pos c (init c) 0 1 ∧
          u64ToUInt64 (q.1.val[i]'(by have h : q.1.val.length = 22 := q.1.property; omega)) =
            UInt64.ofNat (BlincsSpec.tWotsChain l pos c 1)) ∧
        (∀ j (hj : j < 9), let c := (b3.val[j]'(by have h : b3.val.length = 9 := b3.property; omega)).val
          bytesToList (q.2.val[6 + j]'(by have h : q.2.val.length = 22 := q.2.property; omega)) =
            BlincsSpec.wotsChainWalk p_bytes l pos c (init c) 1 1 ∧
          u64ToUInt64 (q.1.val[6 + j]'(by have h : q.1.val.length = 22 := q.1.property; omega)) =
            UInt64.ofNat (BlincsSpec.tWotsChain l pos c 2)) ∧
        (∀ m (hm : m < 5), let c := (b2.val[7 + m]'(by have h : b2.val.length = 12 := b2.property; omega)).val
          bytesToList (q.2.val[15 + m]'(by have h : q.2.val.length = 22 := q.2.property; omega)) = init c ∧
          u64ToUInt64 (q.1.val[15 + m]'(by have h : q.1.val.length = 22 := q.1.property; omega)) =
            UInt64.ofNat (BlincsSpec.tWotsChain l pos c 2)) ⦄ := by
    unfold verified_path.wots_wave12_loop6
    apply loop.spec_decr_nat
      (inv := fun s => ∃ (hm : s.2.2.val ≤ 5),
        (∀ i (hi : i < 6), let c := (b4.val[i]'(by have h : b4.val.length = 6 := b4.property; omega)).val
          bytesToList (s.2.1.val[i]'(by have h : s.2.1.val.length = 22 := s.2.1.property; omega)) =
            BlincsSpec.wotsChainWalk p_bytes l pos c (init c) 0 1 ∧
          u64ToUInt64 (s.1.val[i]'(by have h : s.1.val.length = 22 := s.1.property; omega)) =
            UInt64.ofNat (BlincsSpec.tWotsChain l pos c 1)) ∧
        (∀ j (hj : j < 9), let c := (b3.val[j]'(by have h : b3.val.length = 9 := b3.property; omega)).val
          bytesToList (s.2.1.val[6 + j]'(by have h : s.2.1.val.length = 22 := s.2.1.property; omega)) =
            BlincsSpec.wotsChainWalk p_bytes l pos c (init c) 1 1 ∧
          u64ToUInt64 (s.1.val[6 + j]'(by have h : s.1.val.length = 22 := s.1.property; omega)) =
            UInt64.ofNat (BlincsSpec.tWotsChain l pos c 2)) ∧
        (∀ t (ht : t < s.2.2.val), let c := (b2.val[7 + t]'(by have h : b2.val.length = 12 := b2.property; omega)).val
          bytesToList (s.2.1.val[15 + t]'(by have h : s.2.1.val.length = 22 := s.2.1.property; omega)) = init c ∧
          u64ToUInt64 (s.1.val[15 + t]'(by have h : s.1.val.length = 22 := s.1.property; omega)) =
            UInt64.ofNat (BlincsSpec.tWotsChain l pos c 2)))
      (measure := fun s => 5 - s.2.2.val)
    · intro ⟨wc, wb, m⟩ ⟨hm, h4, h3, h2⟩; dsimp only at hm h4 h3 h2; unfold verified_path.wots_wave12_loop6.body
      by_cases hlt : m < 5#usize
      · simp only [hlt, ↓reduceIte]; have hmv : m.val < 5 := hlt
        step as ⟨idx_b, hidx_b⟩; step as ⟨c, hc⟩; step as ⟨cu, hcu⟩
        have hcu_v : cu.val = c.val := by rw [hcu]; exact u8_cast_usize_val c
        have hc_lt : c.val < 64 := by rw [hc]; exact hb2_lt idx_b.val (by omega)
        step as ⟨a, ha⟩; step as ⟨slot, hslot⟩; step as ⟨wb1, hwb1⟩
        step as ⟨c2, hc2⟩
        step with rust_t_wots_chain_eq layer posu c2 2#u8 l pos hlay hpos (by rw [hc2]; exact hb2_lt idx_b.val (by omega)) (by decide) as ⟨ct, hct⟩
        step as ⟨wc1', hwc1'⟩; step as ⟨m1, hm1⟩
        refine ⟨⟨by omega, ?_, ?_, ?_⟩, by omega⟩
        · intro i hi; exact ⟨by rw [hwb1, array_set_get_ne _ _ _ _ _ (by omega)]; exact (h4 i hi).1,
                             by rw [hwc1', array_set_get_ne _ _ _ _ _ (by omega)]; exact (h4 i hi).2⟩
        · intro j hj; exact ⟨by rw [hwb1, array_set_get_ne _ _ _ _ _ (by omega)]; exact (h3 j hj).1,
                             by rw [hwc1', array_set_get_ne _ _ _ _ _ (by omega)]; exact (h3 j hj).2⟩
        · intro t ht; by_cases htm : t = m.val
          · subst htm; have heq : 15 + m.val = slot.val := by omega
            have hsb := array_set_get_self wb slot a (by have h : (wb.set slot a).val.length = 22 := (wb.set slot a).property; omega)
            have hsc := array_set_get_self wc slot ct (by have h : (wc.set slot ct).val.length = 22 := (wc.set slot ct).property; omega)
            have hne7 : ∀ k (hk : k < 7), cu.val ≠ (b2.val[k]'(by have h : b2.val.length = 12 := b2.property; omega)).val := by
              intro k hk; rw [hcu_v, hc]
              exact array_u8_nodup_ne b2 hnd_b2 idx_b.val k (by have h : b2.val.length = 12 := b2.property; omega) (by have h : b2.val.length = 12 := b2.property; omega) (by omega)
            have hidx_e : idx_b.val = 7 + m.val := by omega
            have hcu_b2 : cu.val = (b2.val[7 + m.val]'(by have h : b2.val.length = 12 := b2.property; omega)).val :=
              hcu_v.trans (congrArg UScalar.val (hc.trans (list_get_eq_of_idx b2.val hidx_e _ _)))
            have hc2_b2 : c2.val = (b2.val[7 + m.val]'(by have h : b2.val.length = 12 := b2.property; omega)).val :=
              congrArg UScalar.val (hc2.trans (list_get_eq_of_idx b2.val hidx_e _ _))
            refine ⟨?_, ?_⟩
            · rw [hwb1, array_set_get_eq wb slot a _ heq, ha, hends1_pres _ (by omega) hne7]
              exact congrArg init hcu_b2
            · rw [hwc1', array_set_get_eq wc slot ct _ heq, hct, hc2_b2]
          · exact ⟨by rw [hwb1, array_set_get_ne _ _ _ _ _ (by omega)]; exact (h2 t (by omega)).1,
                   by rw [hwc1', array_set_get_ne _ _ _ _ _ (by omega)]; exact (h2 t (by omega)).2⟩
      · simp only [hlt, ↓reduceIte]; apply wp_ok; dsimp only
        have hm5 : m.val = 5 := by have : ¬ (m.val < 5) := hlt; omega
        exact ⟨h4, h3, fun t ht => h2 t (by omega)⟩
    · exact ⟨Nat.zero_le _, fun i hi => ⟨hwb_4 i hi, hwc5_4 i hi⟩,
             fun j hj => ⟨hwb_3 j hj, hwc5_3 j hj⟩, fun t ht => absurd ht (Nat.not_lt_zero t)⟩
  step with hl6 as ⟨wc6, wb1, hwb1_4, hwb1_3, hwb1_2⟩
  have hl7 : verified_path.wots_wave12_loop7 layer posu b1 ends1 wc6 wb1 0#usize ⦃ q =>
        (∀ i (hi : i < 6), let c := (b4.val[i]'(by have h : b4.val.length = 6 := b4.property; omega)).val
          bytesToList (q.2.val[i]'(by have h : q.2.val.length = 22 := q.2.property; omega)) =
            BlincsSpec.wotsChainWalk p_bytes l pos c (init c) 0 1 ∧
          u64ToUInt64 (q.1.val[i]'(by have h : q.1.val.length = 22 := q.1.property; omega)) =
            UInt64.ofNat (BlincsSpec.tWotsChain l pos c 1)) ∧
        (∀ j (hj : j < 9), let c := (b3.val[j]'(by have h : b3.val.length = 9 := b3.property; omega)).val
          bytesToList (q.2.val[6 + j]'(by have h : q.2.val.length = 22 := q.2.property; omega)) =
            BlincsSpec.wotsChainWalk p_bytes l pos c (init c) 1 1 ∧
          u64ToUInt64 (q.1.val[6 + j]'(by have h : q.1.val.length = 22 := q.1.property; omega)) =
            UInt64.ofNat (BlincsSpec.tWotsChain l pos c 2)) ∧
        (∀ m (hm : m < 5), let c := (b2.val[7 + m]'(by have h : b2.val.length = 12 := b2.property; omega)).val
          bytesToList (q.2.val[15 + m]'(by have h : q.2.val.length = 22 := q.2.property; omega)) = init c ∧
          u64ToUInt64 (q.1.val[15 + m]'(by have h : q.1.val.length = 22 := q.1.property; omega)) =
            UInt64.ofNat (BlincsSpec.tWotsChain l pos c 2)) ∧
        (∀ n (hn : n < 2), let c := (b1.val[n]'(by have h : b1.val.length = 14 := b1.property; omega)).val
          bytesToList (q.2.val[20 + n]'(by have h : q.2.val.length = 22 := q.2.property; omega)) = init c ∧
          u64ToUInt64 (q.1.val[20 + n]'(by have h : q.1.val.length = 22 := q.1.property; omega)) =
            UInt64.ofNat (BlincsSpec.tWotsChain l pos c 3)) ⦄ := by
    unfold verified_path.wots_wave12_loop7
    apply loop.spec_decr_nat
      (inv := fun s => ∃ (hn : s.2.2.val ≤ 2),
        (∀ i (hi : i < 6), let c := (b4.val[i]'(by have h : b4.val.length = 6 := b4.property; omega)).val
          bytesToList (s.2.1.val[i]'(by have h : s.2.1.val.length = 22 := s.2.1.property; omega)) =
            BlincsSpec.wotsChainWalk p_bytes l pos c (init c) 0 1 ∧
          u64ToUInt64 (s.1.val[i]'(by have h : s.1.val.length = 22 := s.1.property; omega)) =
            UInt64.ofNat (BlincsSpec.tWotsChain l pos c 1)) ∧
        (∀ j (hj : j < 9), let c := (b3.val[j]'(by have h : b3.val.length = 9 := b3.property; omega)).val
          bytesToList (s.2.1.val[6 + j]'(by have h : s.2.1.val.length = 22 := s.2.1.property; omega)) =
            BlincsSpec.wotsChainWalk p_bytes l pos c (init c) 1 1 ∧
          u64ToUInt64 (s.1.val[6 + j]'(by have h : s.1.val.length = 22 := s.1.property; omega)) =
            UInt64.ofNat (BlincsSpec.tWotsChain l pos c 2)) ∧
        (∀ m (hm : m < 5), let c := (b2.val[7 + m]'(by have h : b2.val.length = 12 := b2.property; omega)).val
          bytesToList (s.2.1.val[15 + m]'(by have h : s.2.1.val.length = 22 := s.2.1.property; omega)) = init c ∧
          u64ToUInt64 (s.1.val[15 + m]'(by have h : s.1.val.length = 22 := s.1.property; omega)) =
            UInt64.ofNat (BlincsSpec.tWotsChain l pos c 2)) ∧
        (∀ t (ht : t < s.2.2.val), let c := (b1.val[t]'(by have h : b1.val.length = 14 := b1.property; omega)).val
          bytesToList (s.2.1.val[20 + t]'(by have h : s.2.1.val.length = 22 := s.2.1.property; omega)) = init c ∧
          u64ToUInt64 (s.1.val[20 + t]'(by have h : s.1.val.length = 22 := s.1.property; omega)) =
            UInt64.ofNat (BlincsSpec.tWotsChain l pos c 3)))
      (measure := fun s => 2 - s.2.2.val)
    · intro ⟨wc, wb, n⟩ ⟨hn, h4, h3, h2, h1⟩; dsimp only at hn h4 h3 h2 h1; unfold verified_path.wots_wave12_loop7.body
      by_cases hlt : n < 2#usize
      · simp only [hlt, ↓reduceIte]; have hnv : n.val < 2 := hlt
        step as ⟨c, hc⟩; step as ⟨cu, hcu⟩; have hcu_v : cu.val = c.val := by rw [hcu]; exact u8_cast_usize_val c
        have hc_lt : c.val < 64 := by rw [hc]; exact hb1_lt n.val (by omega)
        step as ⟨a, ha⟩; step as ⟨slot, hslot⟩; step as ⟨wb', hwb'⟩
        step with rust_t_wots_chain_eq layer posu c 3#u8 l pos hlay hpos hc_lt (by decide) as ⟨ct, hct⟩
        step as ⟨wc', hwc'⟩; step as ⟨n1, hn1⟩
        refine ⟨⟨by omega, ?_, ?_, ?_, ?_⟩, by omega⟩
        · intro i hi; exact ⟨by rw [hwb', array_set_get_ne _ _ _ _ _ (by omega)]; exact (h4 i hi).1,
                             by rw [hwc', array_set_get_ne _ _ _ _ _ (by omega)]; exact (h4 i hi).2⟩
        · intro j hj; exact ⟨by rw [hwb', array_set_get_ne _ _ _ _ _ (by omega)]; exact (h3 j hj).1,
                             by rw [hwc', array_set_get_ne _ _ _ _ _ (by omega)]; exact (h3 j hj).2⟩
        · intro m hm; exact ⟨by rw [hwb', array_set_get_ne _ _ _ _ _ (by omega)]; exact (h2 m hm).1,
                             by rw [hwc', array_set_get_ne _ _ _ _ _ (by omega)]; exact (h2 m hm).2⟩
        · intro t ht; by_cases htn : t = n.val
          · subst htn; have heq : 20 + n.val = slot.val := by omega
            have hsb := array_set_get_self wb slot a (by have h : (wb.set slot a).val.length = 22 := (wb.set slot a).property; omega)
            have hsc := array_set_get_self wc slot ct (by have h : (wc.set slot ct).val.length = 22 := (wc.set slot ct).property; omega)
            have hne7 : ∀ k (hk : k < 7), cu.val ≠ (b2.val[k]'(by have h : b2.val.length = 12 := b2.property; omega)).val := by
              intro k hk heq'; rw [hcu_v, hc] at heq'
              exact hdisj_b2_b1 _ (array_u8_mem_map b2 k (by have h : b2.val.length = 12 := b2.property; omega))
                (heq' ▸ array_u8_mem_map b1 n.val (by have h : b1.val.length = 14 := b1.property; omega))
            refine ⟨?_, ?_⟩
            · rw [hwb']; simp only [heq]; rw [hsb, ha, hends1_pres _ (by omega) hne7]
              exact congrArg init (hcu_v.trans (congrArg UScalar.val hc))
            · rw [hwc']; simp only [heq]; rw [hsc, hct, hc]
          · exact ⟨by rw [hwb', array_set_get_ne _ _ _ _ _ (by omega)]; exact (h1 t (by omega)).1,
                   by rw [hwc', array_set_get_ne _ _ _ _ _ (by omega)]; exact (h1 t (by omega)).2⟩
      · simp only [hlt, ↓reduceIte]; apply wp_ok; dsimp only
        have hn2 : n.val = 2 := by have : ¬ (n.val < 2) := hlt; omega
        exact ⟨h4, h3, h2, fun t ht => h1 t (by omega)⟩
    · exact ⟨Nat.zero_le _, hwb1_4, hwb1_3, hwb1_2, fun t ht => absurd ht (Nat.not_lt_zero t)⟩
  step with hl7 as ⟨wc7, wb2, h4, h3, h2, h1⟩
  exact hk wc7 wb2 h4 h3 h2 h1

private theorem wots_wave12_loop8_spec (p_bytes : List UInt8) (l pos : Nat)
    (b2 : Array Std.U8 12#usize) (b1 : Array Std.U8 14#usize)
    (ends2' : Array (Array Std.U8 16#usize) 64#usize) (w_a : Array (Array Std.U8 16#usize) 22#usize)
    (init : Nat → List UInt8)
    (hb2_lt : ∀ k (hk : k < 12), (b2.val[k]'(by have h : b2.val.length = 12 := b2.property; omega)).val < 64)
    (hb1_lt : ∀ n (hn : n < 14), (b1.val[n]'(by have h : b1.val.length = 14 := b1.property; omega)).val < 64)
    (hnd_b2 : (b2.val.map u8Val).Nodup)
    (hdisj_b2_b1 : ∀ x ∈ b2.val.map u8Val, x ∉ b1.val.map u8Val)
    (hwa_b2 : ∀ m (hm : m < 5), let c := (b2.val[7 + m]'(by have h : b2.val.length = 12 := b2.property; omega)).val
      bytesToList (w_a.val[15 + m]'(by have h : w_a.val.length = 22 := w_a.property; omega)) =
        BlincsSpec.wotsChainWalk p_bytes l pos c (init c) 2 1)
    (he_b2 : ∀ k (hk : k < 7), let c := (b2.val[k]'(by have h : b2.val.length = 12 := b2.property; omega)).val
      bytesToList (ends2'.val[c]'(by have h : ends2'.val.length = 64 := ends2'.property; have := hb2_lt k (by omega); omega)) =
        BlincsSpec.wotsChainWalk p_bytes l pos c (init c) 2 1)
    (he_b1 : ∀ n (hn : n < 2), let c := (b1.val[n]'(by have h : b1.val.length = 14 := b1.property; omega)).val
      bytesToList (ends2'.val[c]'(by have h : ends2'.val.length = 64 := ends2'.property; have := hb1_lt n (by omega); omega)) =
        BlincsSpec.wotsChainWalk p_bytes l pos c (init c) 3 1)
    (he_pres : ∀ c (hc : c < 64), c ∉ b2.val.map u8Val →
      c ≠ (b1.val[0]'(by have h : b1.val.length = 14 := b1.property; omega)).val →
      c ≠ (b1.val[1]'(by have h : b1.val.length = 14 := b1.property; omega)).val →
      bytesToList (ends2'.val[c]'(by have h : ends2'.val.length = 64 := ends2'.property; omega)) = init c) :
    verified_path.wots_wave12_loop8 b2 ends2' w_a 0#usize ⦃ ends3 =>
        (∀ k (hk : k < 12), let c := (b2.val[k]'(by have h : b2.val.length = 12 := b2.property; omega)).val
          bytesToList (ends3.val[c]'(by have h : ends3.val.length = 64 := ends3.property; have := hb2_lt k hk; omega)) =
            BlincsSpec.wotsChainWalk p_bytes l pos c (init c) 2 1) ∧
        (∀ n (hn : n < 2), let c := (b1.val[n]'(by have h : b1.val.length = 14 := b1.property; omega)).val
          bytesToList (ends3.val[c]'(by have h : ends3.val.length = 64 := ends3.property; have := hb1_lt n (by omega); omega)) =
            BlincsSpec.wotsChainWalk p_bytes l pos c (init c) 3 1) ∧
        (∀ c (hc : c < 64), c ∉ b2.val.map u8Val →
          c ≠ (b1.val[0]'(by have h : b1.val.length = 14 := b1.property; omega)).val →
          c ≠ (b1.val[1]'(by have h : b1.val.length = 14 := b1.property; omega)).val →
          bytesToList (ends3.val[c]'(by have h : ends3.val.length = 64 := ends3.property; omega)) = init c) ⦄ := by
  have hmax := usize_max_ge
  unfold verified_path.wots_wave12_loop8
  apply loop.spec_decr_nat
    (inv := fun s => ∃ (hm : s.2.val ≤ 5),
      (∀ k (hk : k < 7 + s.2.val), let c := (b2.val[k]'(by have h : b2.val.length = 12 := b2.property; omega)).val
        bytesToList (s.1.val[c]'(by have h : s.1.val.length = 64 := s.1.property; have := hb2_lt k (by omega); omega)) =
          BlincsSpec.wotsChainWalk p_bytes l pos c (init c) 2 1) ∧
      (∀ n (hn : n < 2), let c := (b1.val[n]'(by have h : b1.val.length = 14 := b1.property; omega)).val
        bytesToList (s.1.val[c]'(by have h : s.1.val.length = 64 := s.1.property; have := hb1_lt n (by omega); omega)) =
          BlincsSpec.wotsChainWalk p_bytes l pos c (init c) 3 1) ∧
      (∀ c (hc : c < 64), c ∉ b2.val.map u8Val →
        c ≠ (b1.val[0]'(by have h : b1.val.length = 14 := b1.property; omega)).val →
        c ≠ (b1.val[1]'(by have h : b1.val.length = 14 := b1.property; omega)).val →
        bytesToList (s.1.val[c]'(by have h : s.1.val.length = 64 := s.1.property; omega)) = init c))
    (measure := fun s => 5 - s.2.val)
  · intro ⟨e, m⟩ ⟨hm, hb2_ok, hb1_ok, hpres⟩; dsimp only at hm hb2_ok hb1_ok hpres; unfold verified_path.wots_wave12_loop8.body
    by_cases hlt : m < 5#usize
    · simp only [hlt, ↓reduceIte]; have hmv : m.val < 5 := hlt
      step as ⟨slot, hslot⟩; step as ⟨a, ha⟩; step as ⟨idx_b, hidx_b⟩; step as ⟨c, hc⟩; step as ⟨cu, hcu⟩
      have hcu_v : cu.val = c.val := by rw [hcu]; exact u8_cast_usize_val c
      have hc_lt : c.val < 64 := by rw [hc]; exact hb2_lt idx_b.val (by omega)
      step as ⟨e1, he1⟩; step as ⟨m1, hm1⟩
      refine ⟨⟨by omega, ?_, ?_, ?_⟩, by omega⟩
      · intro k hk; by_cases hkeq : k = 7 + m.val
        · subst hkeq
          have hidx_e : idx_b.val = 7 + m.val := by omega
          have hceq : (b2.val[7 + m.val]'(by have h : b2.val.length = 12 := b2.property; omega)).val = cu.val :=
            (hcu_v.trans (congrArg UScalar.val (hc.trans (list_get_eq_of_idx b2.val hidx_e _ _)))).symm
          have hslot_e : slot.val = 15 + m.val := by omega
          rw [he1, array_set_get_eq e cu a _ hceq, ha, list_get_eq_of_idx w_a.val hslot_e]
          exact hwa_b2 m.val hmv
        · have hne : cu.val ≠ (b2.val[k]'(by have h : b2.val.length = 12 := b2.property; omega)).val := by
            rw [hcu_v, hc]
            exact array_u8_nodup_ne b2 hnd_b2 idx_b.val k (by have h : b2.val.length = 12 := b2.property; omega) (by have h : b2.val.length = 12 := b2.property; omega) (by omega)
          rw [he1, array_set_get_ne _ _ _ _ _ hne]; exact hb2_ok k (by omega)
      · intro n hn
        have hne : cu.val ≠ (b1.val[n]'(by have h : b1.val.length = 14 := b1.property; omega)).val := by
          intro heq; rw [hcu_v, hc] at heq
          exact hdisj_b2_b1 _ (array_u8_mem_map b2 idx_b.val (by have h : b2.val.length = 12 := b2.property; omega))
            (heq ▸ array_u8_mem_map b1 n (by have h : b1.val.length = 14 := b1.property; omega))
        rw [he1, array_set_get_ne _ _ _ _ _ hne]; exact hb1_ok n hn
      · intro x hx hx2 hxb0 hxb1
        have hne : cu.val ≠ x := by
          intro heq; rw [hcu_v, hc] at heq
          exact hx2 (heq ▸ array_u8_mem_map b2 idx_b.val (by have h : b2.val.length = 12 := b2.property; omega))
        rw [he1, array_set_get_ne _ _ _ _ _ hne]; exact hpres x hx hx2 hxb0 hxb1
    · simp only [hlt, ↓reduceIte]; apply wp_ok; dsimp only
      have hm5 : m.val = 5 := by have : ¬ (m.val < 5) := hlt; omega
      exact ⟨fun k hk => hb2_ok k (by omega), hb1_ok, hpres⟩
  · exact ⟨Nat.zero_le _, he_b2, he_b1, he_pres⟩

private theorem wots_wave12_step2c {T : Type _} (B : backend.VerifyBackend T)
    (hB : VerifyBackendSound B) (p : Array Std.U8 32#usize) (l pos : Nat)
    (b4 : Array Std.U8 6#usize) (b3 : Array Std.U8 9#usize)
    (b2 : Array Std.U8 12#usize) (b1 : Array Std.U8 14#usize)
    (ends1 : Array (Array Std.U8 16#usize) 64#usize)
    (wb2 : Array (Array Std.U8 16#usize) 22#usize) (wc7 : Array Std.U64 22#usize)
    (init : Nat → List UInt8)
    (hwb2_4 : ∀ i (hi : i < 6), let c := (b4.val[i]'(by have h : b4.val.length = 6 := b4.property; omega)).val
      bytesToList (wb2.val[i]'(by have h : wb2.val.length = 22 := wb2.property; omega)) =
        BlincsSpec.wotsChainWalk (bytesToList p) l pos c (init c) 0 1 ∧
      u64ToUInt64 (wc7.val[i]'(by have h : wc7.val.length = 22 := wc7.property; omega)) =
        UInt64.ofNat (BlincsSpec.tWotsChain l pos c 1))
    (hwb2_3 : ∀ j (hj : j < 9), let c := (b3.val[j]'(by have h : b3.val.length = 9 := b3.property; omega)).val
      bytesToList (wb2.val[6 + j]'(by have h : wb2.val.length = 22 := wb2.property; omega)) =
        BlincsSpec.wotsChainWalk (bytesToList p) l pos c (init c) 1 1 ∧
      u64ToUInt64 (wc7.val[6 + j]'(by have h : wc7.val.length = 22 := wc7.property; omega)) =
        UInt64.ofNat (BlincsSpec.tWotsChain l pos c 2))
    (hwb2_2 : ∀ m (hm : m < 5), let c := (b2.val[7 + m]'(by have h : b2.val.length = 12 := b2.property; omega)).val
      bytesToList (wb2.val[15 + m]'(by have h : wb2.val.length = 22 := wb2.property; omega)) = init c ∧
      u64ToUInt64 (wc7.val[15 + m]'(by have h : wc7.val.length = 22 := wc7.property; omega)) =
        UInt64.ofNat (BlincsSpec.tWotsChain l pos c 2))
    (hwb2_1 : ∀ n (hn : n < 2), let c := (b1.val[n]'(by have h : b1.val.length = 14 := b1.property; omega)).val
      bytesToList (wb2.val[20 + n]'(by have h : wb2.val.length = 22 := wb2.property; omega)) = init c ∧
      u64ToUInt64 (wc7.val[20 + n]'(by have h : wc7.val.length = 22 := wc7.property; omega)) =
        UInt64.ofNat (BlincsSpec.tWotsChain l pos c 3))
    (hb2_lt : ∀ k (hk : k < 12), (b2.val[k]'(by have h : b2.val.length = 12 := b2.property; omega)).val < 64)
    (hb1_lt : ∀ n (hn : n < 14), (b1.val[n]'(by have h : b1.val.length = 14 := b1.property; omega)).val < 64)
    (hends1_b2 : ∀ k (hk : k < 7), let c := (b2.val[k]'(by have h : b2.val.length = 12 := b2.property; omega)).val
      bytesToList (ends1.val[c]'(by have h : ends1.val.length = 64 := ends1.property; have := hb2_lt k (by omega); omega)) =
        BlincsSpec.wotsChainWalk (bytesToList p) l pos c (init c) 2 1)
    (hends1_pres : ∀ c (hc : c < 64), (∀ k (hk : k < 7), c ≠ (b2.val[k]'(by have h : b2.val.length = 12 := b2.property; omega)).val) →
      bytesToList (ends1.val[c]'(by have h : ends1.val.length = 64 := ends1.property; omega)) = init c)
    (hnd_b2 : (b2.val.map u8Val).Nodup)
    (hnd_b1 : (b1.val.map u8Val).Nodup)
    (hdisj_b2_b1 : ∀ x ∈ b2.val.map u8Val, x ∉ b1.val.map u8Val) :
    (do
      let w_a ← B.thash16_in16_x22 p wb2 wc7
      let a1 ← Array.index_usize w_a 20#usize
      let i ← Array.index_usize b1 0#usize
      let i1 ← lift (UScalar.cast .Usize i)
      let ends2 ← Array.update ends1 i1 a1
      let a2 ← Array.index_usize w_a 21#usize
      let i2 ← Array.index_usize b1 1#usize
      let i3 ← lift (UScalar.cast .Usize i2)
      let a3 ← Array.update ends2 i3 a2
      let ends3 ← verified_path.wots_wave12_loop8 b2 a3 w_a 0#usize
      ok (w_a, ends3)) ⦃ r =>
        let (w_a, ends3) := r
        (∀ i (hi : i < 6), let c := (b4.val[i]'(by have h : b4.val.length = 6 := b4.property; omega)).val
          bytesToList (w_a.val[i]'(by have h : w_a.val.length = 22 := w_a.property; omega)) =
            BlincsSpec.wotsChainWalk (bytesToList p) l pos c (init c) 0 2) ∧
        (∀ j (hj : j < 9), let c := (b3.val[j]'(by have h : b3.val.length = 9 := b3.property; omega)).val
          bytesToList (w_a.val[6 + j]'(by have h : w_a.val.length = 22 := w_a.property; omega)) =
            BlincsSpec.wotsChainWalk (bytesToList p) l pos c (init c) 1 2) ∧
        (∀ k (hk : k < 12), let c := (b2.val[k]'(by have h : b2.val.length = 12 := b2.property; omega)).val
          bytesToList (ends3.val[c]'(by have h : ends3.val.length = 64 := ends3.property; have := hb2_lt k hk; omega)) =
            BlincsSpec.wotsChainWalk (bytesToList p) l pos c (init c) 2 1) ∧
        (∀ n (hn : n < 2), let c := (b1.val[n]'(by have h : b1.val.length = 14 := b1.property; omega)).val
          bytesToList (ends3.val[c]'(by have h : ends3.val.length = 64 := ends3.property; have := hb1_lt n (by omega); omega)) =
            BlincsSpec.wotsChainWalk (bytesToList p) l pos c (init c) 3 1) ∧
        (∀ c (hc : c < 64), c ∉ b2.val.map u8Val →
          c ≠ (b1.val[0]'(by have h : b1.val.length = 14 := b1.property; omega)).val →
          c ≠ (b1.val[1]'(by have h : b1.val.length = 14 := b1.property; omega)).val →
          bytesToList (ends3.val[c]'(by have h : ends3.val.length = 64 := ends3.property; omega)) = init c) ⦄ := by
  have hmax := usize_max_ge
  step with hB.thash16_in16_x22_spec p wb2 wc7 as ⟨w_a, hw_a⟩
  step as ⟨wa20, hwa20⟩; step as ⟨b1_0, hb1_0⟩; step as ⟨u1_0, hu1_0⟩
  have hu1_0_v : u1_0.val = b1_0.val := by rw [hu1_0]; exact u8_cast_usize_val b1_0
  have hb1_0_lt : b1_0.val < 64 := by rw [hb1_0]; exact hb1_lt 0 (by decide)
  step as ⟨ends2, hends2⟩
  step as ⟨wa21, hwa21⟩; step as ⟨b1_1, hb1_1⟩; step as ⟨u1_1, hu1_1⟩
  have hu1_1_v : u1_1.val = b1_1.val := by rw [hu1_1]; exact u8_cast_usize_val b1_1
  have hb1_1_lt : b1_1.val < 64 := by rw [hb1_1]; exact hb1_lt 1 (by decide)
  step as ⟨ends2', hends2'⟩
  have hwa_b2 : ∀ m (hm : m < 5), let c := (b2.val[7 + m]'(by have h : b2.val.length = 12 := b2.property; omega)).val
      bytesToList (w_a.val[15 + m]'(by have h : w_a.val.length = 22 := w_a.property; omega)) =
        BlincsSpec.wotsChainWalk (bytesToList p) l pos c (init c) 2 1 := by
    intro m hm; rw [hw_a (15 + m) (by omega), (hwb2_2 m hm).1, (hwb2_2 m hm).2]
    exact wotsChainWalk_snoc (bytesToList p) l pos _ _ 2 0
  have he_b2 : ∀ k (hk : k < 7), let c := (b2.val[k]'(by have h : b2.val.length = 12 := b2.property; omega)).val
      bytesToList (ends2'.val[c]'(by have h : ends2'.val.length = 64 := ends2'.property; have := hb2_lt k (by omega); omega)) =
        BlincsSpec.wotsChainWalk (bytesToList p) l pos c (init c) 2 1 := by
    intro k hk; dsimp only
    have hne1 : u1_1.val ≠ (b2.val[k]'(by have h : b2.val.length = 12 := b2.property; omega)).val := by
      intro heq; rw [hu1_1_v, hb1_1] at heq
      exact hdisj_b2_b1 _ (array_u8_mem_map b2 k (by have h : b2.val.length = 12 := b2.property; omega))
        (heq ▸ array_u8_mem_map b1 1 (by have h : b1.val.length = 14 := b1.property; omega))
    have hne0 : u1_0.val ≠ (b2.val[k]'(by have h : b2.val.length = 12 := b2.property; omega)).val := by
      intro heq; rw [hu1_0_v, hb1_0] at heq
      exact hdisj_b2_b1 _ (array_u8_mem_map b2 k (by have h : b2.val.length = 12 := b2.property; omega))
        (heq ▸ array_u8_mem_map b1 0 (by have h : b1.val.length = 14 := b1.property; omega))
    rw [hends2', array_set_get_ne _ _ _ _ _ hne1, hends2, array_set_get_ne _ _ _ _ _ hne0]
    exact hends1_b2 k hk
  have he_b1 : ∀ n (hn : n < 2), let c := (b1.val[n]'(by have h : b1.val.length = 14 := b1.property; omega)).val
      bytesToList (ends2'.val[c]'(by have h : ends2'.val.length = 64 := ends2'.property; have := hb1_lt n (by omega); omega)) =
        BlincsSpec.wotsChainWalk (bytesToList p) l pos c (init c) 3 1 := by
    intro n hn; dsimp only; rcases (show n = 0 ∨ n = 1 by omega) with rfl|rfl
    · have hne10 : u1_1.val ≠ (b1.val[0]'(by have h : b1.val.length = 14 := b1.property; omega)).val := by
        rw [hu1_1_v, hb1_1]
        exact array_u8_nodup_ne b1 hnd_b1 1 0 (by have h : b1.val.length = 14 := b1.property; omega) (by have h : b1.val.length = 14 := b1.property; omega) (by decide)
      have hceq : (b1.val[0]'(by have h : b1.val.length = 14 := b1.property; omega)).val = u1_0.val := by rw [hu1_0_v, hb1_0]
      rw [hends2', array_set_get_ne _ _ _ _ _ hne10, hends2, array_set_get_eq ends1 u1_0 wa20 _ hceq,
          hwa20, hw_a 20 (by decide), (hwb2_1 0 (by decide)).1, (hwb2_1 0 (by decide)).2]
      exact wotsChainWalk_snoc (bytesToList p) l pos _ _ 3 0
    · have hceq : (b1.val[1]'(by have h : b1.val.length = 14 := b1.property; omega)).val = u1_1.val := by rw [hu1_1_v, hb1_1]
      rw [hends2', array_set_get_eq ends2 u1_1 wa21 _ hceq,
          hwa21, hw_a 21 (by decide), (hwb2_1 1 (by decide)).1, (hwb2_1 1 (by decide)).2]
      exact wotsChainWalk_snoc (bytesToList p) l pos _ _ 3 0
  have he_pres : ∀ c (hc : c < 64), c ∉ b2.val.map u8Val →
      c ≠ (b1.val[0]'(by have h : b1.val.length = 14 := b1.property; omega)).val →
      c ≠ (b1.val[1]'(by have h : b1.val.length = 14 := b1.property; omega)).val →
      bytesToList (ends2'.val[c]'(by have h : ends2'.val.length = 64 := ends2'.property; omega)) = init c := by
    intro c hc hc2 hcb0 hcb1
    rw [hends2', array_set_get_ne _ _ _ _ _ (by rw [hu1_1_v, hb1_1]; exact Ne.symm hcb1),
        hends2, array_set_get_ne _ _ _ _ _ (by rw [hu1_0_v, hb1_0]; exact Ne.symm hcb0)]
    exact hends1_pres c hc (fun k hk heq => hc2 (heq ▸ array_u8_mem_map b2 k (by have h : b2.val.length = 12 := b2.property; omega)))
  step with wots_wave12_loop8_spec (bytesToList p) l pos b2 b1 ends2' w_a init hb2_lt hb1_lt hnd_b2 hdisj_b2_b1 hwa_b2 he_b2 he_b1 he_pres as ⟨ends3, h3_b2, h3_b1, h3_pres⟩
  refine ⟨?_, ?_, h3_b2, h3_b1, h3_pres⟩
  · intro i hi; rw [hw_a i (by omega), (hwb2_4 i hi).1, (hwb2_4 i hi).2]
    exact wotsChainWalk_snoc (bytesToList p) l pos _ _ 0 1
  · intro j hj; rw [hw_a (6 + j) (by omega), (hwb2_3 j hj).1, (hwb2_3 j hj).2]
    exact wotsChainWalk_snoc (bytesToList p) l pos _ _ 1 1

private theorem wots_wave12_spec {T : Type _} (B : backend.VerifyBackend T)
    (hB : VerifyBackendSound B) (p : Array Std.U8 32#usize) (layer : Std.U8) (posu : Std.U64)
    (l pos : Nat) (hlay : layer.val = l ∧ l < 4) (hpos : posu.val = pos ∧ pos < 2 ^ 46)
    (b4 : Array Std.U8 6#usize) (b3 : Array Std.U8 9#usize)
    (b2 : Array Std.U8 12#usize) (b1 : Array Std.U8 14#usize)
    (ends : Array (Array Std.U8 16#usize) 64#usize) (init : Nat → List UInt8)
    (hends : ∀ c (hc : c < 64), bytesToList (ends.val[c]'(by have h : ends.val.length = 64 := ends.property; omega)) = init c)
    (hnodup : (b4.val.map u8Val ++ b3.val.map u8Val ++ b2.val.map u8Val ++ b1.val.map u8Val).Nodup)
    (hlt64 : ∀ c ∈ b4.val.map u8Val ++ b3.val.map u8Val ++ b2.val.map u8Val ++ b1.val.map u8Val, c < 64) :
    verified_path.wots_wave12 B p layer posu b4 b3 b2 b1 ends ⦃ r =>
      let (w_a, ends3) := r
      (∀ i (hi : i < 6), let c := (b4.val[i]'(by have h : b4.val.length = 6 := b4.property; omega)).val
        bytesToList (w_a.val[i]'(by have h : w_a.val.length = 22 := w_a.property; omega)) =
          BlincsSpec.wotsChainWalk (bytesToList p) l pos c (init c) 0 2) ∧
      (∀ j (hj : j < 9), let c := (b3.val[j]'(by have h : b3.val.length = 9 := b3.property; omega)).val
        bytesToList (w_a.val[6 + j]'(by have h : w_a.val.length = 22 := w_a.property; omega)) =
          BlincsSpec.wotsChainWalk (bytesToList p) l pos c (init c) 1 2) ∧
      (∀ k (hk : k < 12), let c := (b2.val[k]'(by have h : b2.val.length = 12 := b2.property; omega)).val
        bytesToList (ends3.val[c]'(by have h : ends3.val.length = 64 := ends3.property; have := hlt64 c (mem_2of4 (array_u8_mem_map b2 k (by have h : b2.val.length = 12 := b2.property; omega))); omega)) =
          BlincsSpec.wotsChainWalk (bytesToList p) l pos c (init c) 2 1) ∧
      (∀ n (hn : n < 2), let c := (b1.val[n]'(by have h : b1.val.length = 14 := b1.property; omega)).val
        bytesToList (ends3.val[c]'(by have h : ends3.val.length = 64 := ends3.property; have := hlt64 c (mem_1of4 (array_u8_mem_map b1 n (by have h : b1.val.length = 14 := b1.property; omega))); omega)) =
          BlincsSpec.wotsChainWalk (bytesToList p) l pos c (init c) 3 1) ∧
      (∀ c (hc : c < 64), c ∉ b2.val.map u8Val →
        c ≠ (b1.val[0]'(by have h : b1.val.length = 14 := b1.property; omega)).val →
        c ≠ (b1.val[1]'(by have h : b1.val.length = 14 := b1.property; omega)).val →
        bytesToList (ends3.val[c]'(by have h : ends3.val.length = 64 := ends3.property; omega)) = init c) ⦄ := by
  have hb4_lt : ∀ i (hi : i < 6), (b4.val[i]'(by have h : b4.val.length = 6 := b4.property; omega)).val < 64 :=
    fun i hi => hlt64 _ (mem_4of4 (array_u8_mem_map b4 i (by have h : b4.val.length = 6 := b4.property; omega)))
  have hb3_lt : ∀ j (hj : j < 9), (b3.val[j]'(by have h : b3.val.length = 9 := b3.property; omega)).val < 64 :=
    fun j hj => hlt64 _ (mem_3of4 (array_u8_mem_map b3 j (by have h : b3.val.length = 9 := b3.property; omega)))
  have hb2_lt : ∀ k (hk : k < 12), (b2.val[k]'(by have h : b2.val.length = 12 := b2.property; omega)).val < 64 :=
    fun k hk => hlt64 _ (mem_2of4 (array_u8_mem_map b2 k (by have h : b2.val.length = 12 := b2.property; omega)))
  have hb1_lt : ∀ n (hn : n < 14), (b1.val[n]'(by have h : b1.val.length = 14 := b1.property; omega)).val < 64 :=
    fun n hn => hlt64 _ (mem_1of4 (array_u8_mem_map b1 n (by have h : b1.val.length = 14 := b1.property; omega)))
  have hnd_b2 : (b2.val.map u8Val).Nodup := (List.nodup_append.mp (List.nodup_append.mp hnodup).1).2.1
  have hnd_b1 : (b1.val.map u8Val).Nodup := (List.nodup_append.mp hnodup).2.1
  have hdisj_b2_b1 : ∀ x ∈ b2.val.map u8Val, x ∉ b1.val.map u8Val := fun x hx2 hx1 =>
    (List.nodup_append.mp hnodup).2.2 x (List.mem_append_right _ hx2) x hx1 rfl
  unfold verified_path.wots_wave12
  apply wots_wave12_gather_w1 B hB p layer posu l pos hlay hpos b4 b3 b2 ends init hends hb4_lt hb3_lt hb2_lt
  intro w_b wc3 hwb4 hwb3 hwb2
  apply wots_wave12_step2a layer posu l pos hlay hpos (bytesToList p) b4 b3 b2 ends w_b wc3 init hends hwb2 hb4_lt hb3_lt hb2_lt hnd_b2
  intro wc5 ends1 hwc5_4 hwc5_3 he1_b2 he1_pres
  apply wots_wave12_step2b layer posu l pos hlay hpos (bytesToList p) b4 b3 b2 b1 ends1 w_b wc5 init hwb4 hwb3 hwc5_4 hwc5_3 hb2_lt hb1_lt he1_pres hnd_b2 hdisj_b2_b1
  intro wc7 wb2 hwb2_4 hwb2_3 hwb2_2 hwb2_1
  exact wots_wave12_step2c B hB p l pos b4 b3 b2 b1 ends1 wb2 wc7 init hwb2_4 hwb2_3 hwb2_2 hwb2_1 hb2_lt hb1_lt he1_b2 he1_pres hnd_b2 hnd_b1 hdisj_b2_b1

private theorem wots_wave3_prep {T α : Type _} (B : backend.VerifyBackend T)
    (hB : VerifyBackendSound B) (p : Array Std.U8 32#usize) (layer : Std.U8) (posu : Std.U64)
    (l pos : Nat) (hlay : layer.val = l ∧ l < 4) (hpos : posu.val = pos ∧ pos < 2 ^ 46)
    (b4 : Array Std.U8 6#usize) (b3 : Array Std.U8 9#usize) (b2 : Array Std.U8 12#usize)
    (ends : Array (Array Std.U8 16#usize) 64#usize) (w_a : Array (Array Std.U8 16#usize) 22#usize)
    (init : Nat → List UInt8)
    (hb4_lt : ∀ i (hi : i < 6), (b4.val[i]'(by have h : b4.val.length = 6 := b4.property; omega)).val < 64)
    (hb3_lt : ∀ j (hj : j < 9), (b3.val[j]'(by have h : b3.val.length = 9 := b3.property; omega)).val < 64)
    (hb2_lt : ∀ k (hk : k < 12), (b2.val[k]'(by have h : b2.val.length = 12 := b2.property; omega)).val < 64)
    (hwa_4 : ∀ i (hi : i < 6), let c := (b4.val[i]'(by have h : b4.val.length = 6 := b4.property; omega)).val
      bytesToList (w_a.val[i]'(by have h : w_a.val.length = 22 := w_a.property; omega)) =
        BlincsSpec.wotsChainWalk (bytesToList p) l pos c (init c) 0 2)
    (hwa_3 : ∀ j (hj : j < 9), let c := (b3.val[j]'(by have h : b3.val.length = 9 := b3.property; omega)).val
      bytesToList (w_a.val[6 + j]'(by have h : w_a.val.length = 22 := w_a.property; omega)) =
        BlincsSpec.wotsChainWalk (bytesToList p) l pos c (init c) 1 2)
    (he_2 : ∀ k (hk : k < 7), let c := (b2.val[k]'(by have h : b2.val.length = 12 := b2.property; omega)).val
      bytesToList (ends.val[c]'(by have h : ends.val.length = 64 := ends.property; have := hb2_lt k (by omega); omega)) =
        BlincsSpec.wotsChainWalk (bytesToList p) l pos c (init c) 2 1)
    (k : Array (Array Std.U8 16#usize) 22#usize → Array (Array Std.U8 16#usize) 22#usize → Result α) (Q : α → Prop)
    (hk : ∀ w_a1 w_c,
        (∀ i (hi : i < 6), let c := (b4.val[i]'(by have h : b4.val.length = 6 := b4.property; omega)).val
          bytesToList (w_c.val[i]'(by have h : w_c.val.length = 22 := w_c.property; omega)) =
            BlincsSpec.wotsChainWalk (bytesToList p) l pos c (init c) 0 3) →
        (∀ j (hj : j < 9), let c := (b3.val[j]'(by have h : b3.val.length = 9 := b3.property; omega)).val
          bytesToList (w_c.val[6 + j]'(by have h : w_c.val.length = 22 := w_c.property; omega)) =
            BlincsSpec.wotsChainWalk (bytesToList p) l pos c (init c) 1 3) →
        (∀ m (hm : m < 7), let c := (b2.val[m]'(by have h : b2.val.length = 12 := b2.property; omega)).val
          bytesToList (w_c.val[15 + m]'(by have h : w_c.val.length = 22 := w_c.property; omega)) =
            BlincsSpec.wotsChainWalk (bytesToList p) l pos c (init c) 2 2) →
        k w_a1 w_c ⦃ Q ⦄) :
    (do
      let w_ctr := Array.repeat 22#usize 0#u64
      let w_ctr1 ← verified_path.wots_wave3_loop0 layer posu b4 w_ctr 0#usize
      let w_ctr2 ← verified_path.wots_wave3_loop1 layer posu b3 w_ctr1 0#usize
      let (w_a1, w_ctr3) ← verified_path.wots_wave3_loop2 layer posu b2 ends w_a w_ctr2 0#usize
      let w_c ← B.thash16_in16_x22 p w_a1 w_ctr3
      k w_a1 w_c) ⦃ Q ⦄ := by
  have hmax := usize_max_ge
  have hl0 : verified_path.wots_wave3_loop0 layer posu b4 (Array.repeat 22#usize 0#u64) 0#usize ⦃ wc1 =>
        ∀ i (hi : i < 6), u64ToUInt64 (wc1.val[i]'(by have h : wc1.val.length = 22 := wc1.property; omega)) =
          UInt64.ofNat (BlincsSpec.tWotsChain l pos (b4.val[i]'(by have h : b4.val.length = 6 := b4.property; omega)).val 2) ⦄ := by
    unfold verified_path.wots_wave3_loop0
    apply loop.spec_decr_nat
      (inv := fun s => ∃ (hi : s.2.val ≤ 6), ∀ t (ht : t < s.2.val),
        u64ToUInt64 (s.1.val[t]'(by have h : s.1.val.length = 22 := s.1.property; omega)) =
          UInt64.ofNat (BlincsSpec.tWotsChain l pos (b4.val[t]'(by have h : b4.val.length = 6 := b4.property; omega)).val 2))
      (measure := fun s => 6 - s.2.val)
    · intro ⟨wc, i⟩ ⟨hi, hinv⟩; dsimp only at hi hinv; unfold verified_path.wots_wave3_loop0.body
      by_cases hlt : i < 6#usize
      · simp only [hlt, ↓reduceIte]; have hiv : i.val < 6 := hlt
        step as ⟨c, hc⟩; step with rust_t_wots_chain_eq layer posu c 2#u8 l pos hlay hpos (by rw [hc]; exact hb4_lt i.val hiv) (by decide) as ⟨ct, hct⟩
        step as ⟨wc', hwc'⟩; step as ⟨i1, hi1⟩
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro t ht; by_cases hti : t = i.val
        · subst hti; rw [hwc', array_set_get_self, hct, hc]
        · rw [hwc', array_set_get_ne _ _ _ _ _ (by omega)]; exact hinv t (by omega)
      · simp only [hlt, ↓reduceIte]; apply wp_ok; dsimp only
        have hi6 : i.val = 6 := by have : ¬ (i.val < 6) := hlt; omega
        exact fun t ht => hinv t (by omega)
    · exact ⟨Nat.zero_le _, fun t ht => absurd ht (Nat.not_lt_zero t)⟩
  step with hl0 as ⟨wc1, hwc1⟩
  have hl1 : verified_path.wots_wave3_loop1 layer posu b3 wc1 0#usize ⦃ wc2 =>
        (∀ i (hi : i < 6), u64ToUInt64 (wc2.val[i]'(by have h : wc2.val.length = 22 := wc2.property; omega)) =
          UInt64.ofNat (BlincsSpec.tWotsChain l pos (b4.val[i]'(by have h : b4.val.length = 6 := b4.property; omega)).val 2)) ∧
        (∀ j (hj : j < 9), u64ToUInt64 (wc2.val[6 + j]'(by have h : wc2.val.length = 22 := wc2.property; omega)) =
          UInt64.ofNat (BlincsSpec.tWotsChain l pos (b3.val[j]'(by have h : b3.val.length = 9 := b3.property; omega)).val 3)) ⦄ := by
    unfold verified_path.wots_wave3_loop1
    apply loop.spec_decr_nat
      (inv := fun s => ∃ (hj : s.2.val ≤ 9),
        (∀ i (hi : i < 6), u64ToUInt64 (s.1.val[i]'(by have h : s.1.val.length = 22 := s.1.property; omega)) =
          UInt64.ofNat (BlincsSpec.tWotsChain l pos (b4.val[i]'(by have h : b4.val.length = 6 := b4.property; omega)).val 2)) ∧
        (∀ t (ht : t < s.2.val), u64ToUInt64 (s.1.val[6 + t]'(by have h : s.1.val.length = 22 := s.1.property; omega)) =
          UInt64.ofNat (BlincsSpec.tWotsChain l pos (b3.val[t]'(by have h : b3.val.length = 9 := b3.property; omega)).val 3)))
      (measure := fun s => 9 - s.2.val)
    · intro ⟨wc, j⟩ ⟨hj, h4, h3⟩; dsimp only at hj h4 h3; unfold verified_path.wots_wave3_loop1.body
      by_cases hlt : j < 9#usize
      · simp only [hlt, ↓reduceIte]; have hjv : j.val < 9 := hlt
        step as ⟨c, hc⟩; step with rust_t_wots_chain_eq layer posu c 3#u8 l pos hlay hpos (by rw [hc]; exact hb3_lt j.val hjv) (by decide) as ⟨ct, hct⟩
        step as ⟨idx, hidx⟩; step as ⟨wc', hwc'⟩; step as ⟨j1, hj1⟩
        refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
        · intro i hi; rw [hwc', array_set_get_ne _ _ _ _ _ (by omega)]; exact h4 i hi
        · intro t ht; by_cases htj : t = j.val
          · subst htj; have heq : 6 + j.val = idx.val := by omega
            rw [hwc', array_set_get_eq wc idx ct _ heq, hct, hc]
          · rw [hwc', array_set_get_ne _ _ _ _ _ (by omega)]; exact h3 t (by omega)
      · simp only [hlt, ↓reduceIte]; apply wp_ok; dsimp only
        have hj9 : j.val = 9 := by have : ¬ (j.val < 9) := hlt; omega
        exact ⟨h4, fun t ht => h3 t (by omega)⟩
    · exact ⟨Nat.zero_le _, hwc1, fun t ht => absurd ht (Nat.not_lt_zero t)⟩
  step with hl1 as ⟨wc2, hwc2_4, hwc2_3⟩
  have hl2 : verified_path.wots_wave3_loop2 layer posu b2 ends w_a wc2 0#usize ⦃ q =>
        (∀ i (hi : i < 6), let c := (b4.val[i]'(by have h : b4.val.length = 6 := b4.property; omega)).val
          bytesToList (q.1.val[i]'(by have h : q.1.val.length = 22 := q.1.property; omega)) =
            BlincsSpec.wotsChainWalk (bytesToList p) l pos c (init c) 0 2 ∧
          u64ToUInt64 (q.2.val[i]'(by have h : q.2.val.length = 22 := q.2.property; omega)) =
            UInt64.ofNat (BlincsSpec.tWotsChain l pos c 2)) ∧
        (∀ j (hj : j < 9), let c := (b3.val[j]'(by have h : b3.val.length = 9 := b3.property; omega)).val
          bytesToList (q.1.val[6 + j]'(by have h : q.1.val.length = 22 := q.1.property; omega)) =
            BlincsSpec.wotsChainWalk (bytesToList p) l pos c (init c) 1 2 ∧
          u64ToUInt64 (q.2.val[6 + j]'(by have h : q.2.val.length = 22 := q.2.property; omega)) =
            UInt64.ofNat (BlincsSpec.tWotsChain l pos c 3)) ∧
        (∀ m (hm : m < 7), let c := (b2.val[m]'(by have h : b2.val.length = 12 := b2.property; omega)).val
          bytesToList (q.1.val[15 + m]'(by have h : q.1.val.length = 22 := q.1.property; omega)) =
            BlincsSpec.wotsChainWalk (bytesToList p) l pos c (init c) 2 1 ∧
          u64ToUInt64 (q.2.val[15 + m]'(by have h : q.2.val.length = 22 := q.2.property; omega)) =
            UInt64.ofNat (BlincsSpec.tWotsChain l pos c 3)) ⦄ := by
    unfold verified_path.wots_wave3_loop2
    apply loop.spec_decr_nat
      (inv := fun s => ∃ (hm : s.2.2.val ≤ 7),
        (∀ i (hi : i < 6), let c := (b4.val[i]'(by have h : b4.val.length = 6 := b4.property; omega)).val
          bytesToList (s.1.val[i]'(by have h : s.1.val.length = 22 := s.1.property; omega)) =
            BlincsSpec.wotsChainWalk (bytesToList p) l pos c (init c) 0 2 ∧
          u64ToUInt64 (s.2.1.val[i]'(by have h : s.2.1.val.length = 22 := s.2.1.property; omega)) =
            UInt64.ofNat (BlincsSpec.tWotsChain l pos c 2)) ∧
        (∀ j (hj : j < 9), let c := (b3.val[j]'(by have h : b3.val.length = 9 := b3.property; omega)).val
          bytesToList (s.1.val[6 + j]'(by have h : s.1.val.length = 22 := s.1.property; omega)) =
            BlincsSpec.wotsChainWalk (bytesToList p) l pos c (init c) 1 2 ∧
          u64ToUInt64 (s.2.1.val[6 + j]'(by have h : s.2.1.val.length = 22 := s.2.1.property; omega)) =
            UInt64.ofNat (BlincsSpec.tWotsChain l pos c 3)) ∧
        (∀ t (ht : t < s.2.2.val), let c := (b2.val[t]'(by have h : b2.val.length = 12 := b2.property; omega)).val
          bytesToList (s.1.val[15 + t]'(by have h : s.1.val.length = 22 := s.1.property; omega)) =
            BlincsSpec.wotsChainWalk (bytesToList p) l pos c (init c) 2 1 ∧
          u64ToUInt64 (s.2.1.val[15 + t]'(by have h : s.2.1.val.length = 22 := s.2.1.property; omega)) =
            UInt64.ofNat (BlincsSpec.tWotsChain l pos c 3)))
      (measure := fun s => 7 - s.2.2.val)
    · intro ⟨wa, wc, m⟩ ⟨hm, h4, h3, h2⟩; dsimp only at hm h4 h3 h2; unfold verified_path.wots_wave3_loop2.body
      by_cases hlt : m < 7#usize
      · simp only [hlt, ↓reduceIte]; have hmv : m.val < 7 := hlt
        step as ⟨c, hc⟩; step as ⟨cu, hcu⟩; have hcu_v : cu.val = c.val := by rw [hcu]; exact u8_cast_usize_val c
        have hc_lt : c.val < 64 := by rw [hc]; exact hb2_lt m.val (by omega)
        step as ⟨a, ha⟩; step as ⟨slot, hslot⟩; step as ⟨wa1, hwa1⟩
        step with rust_t_wots_chain_eq layer posu c 3#u8 l pos hlay hpos hc_lt (by decide) as ⟨ct, hct⟩
        step as ⟨wc1', hwc1'⟩; step as ⟨m1, hm1⟩
        refine ⟨⟨by omega, ?_, ?_, ?_⟩, by omega⟩
        · intro i hi; exact ⟨by rw [hwa1, array_set_get_ne _ _ _ _ _ (by omega)]; exact (h4 i hi).1,
                             by rw [hwc1', array_set_get_ne _ _ _ _ _ (by omega)]; exact (h4 i hi).2⟩
        · intro j hj; exact ⟨by rw [hwa1, array_set_get_ne _ _ _ _ _ (by omega)]; exact (h3 j hj).1,
                             by rw [hwc1', array_set_get_ne _ _ _ _ _ (by omega)]; exact (h3 j hj).2⟩
        · intro t ht; by_cases htm : t = m.val
          · subst htm; have heq : 15 + m.val = slot.val := by omega
            have hcu_e : cu.val = (b2.val[m.val]'(by have h : b2.val.length = 12 := b2.property; omega)).val :=
              hcu_v.trans (congrArg UScalar.val hc)
            refine ⟨?_, ?_⟩
            · rw [hwa1, array_set_get_eq wa slot a _ heq, ha, list_get_eq_of_idx ends.val hcu_e]
              exact he_2 m.val hmv
            · rw [hwc1', array_set_get_eq wc slot ct _ heq, hct, hc]
          · exact ⟨by rw [hwa1, array_set_get_ne _ _ _ _ _ (by omega)]; exact (h2 t (by omega)).1,
                   by rw [hwc1', array_set_get_ne _ _ _ _ _ (by omega)]; exact (h2 t (by omega)).2⟩
      · simp only [hlt, ↓reduceIte]; apply wp_ok; dsimp only
        have hm7 : m.val = 7 := by have : ¬ (m.val < 7) := hlt; omega
        exact ⟨h4, h3, fun t ht => h2 t (by omega)⟩
    · exact ⟨Nat.zero_le _, fun i hi => ⟨hwa_4 i hi, hwc2_4 i hi⟩,
             fun j hj => ⟨hwa_3 j hj, hwc2_3 j hj⟩, fun t ht => absurd ht (Nat.not_lt_zero t)⟩
  step with hl2 as ⟨wa1, wc3, hwa1_4, hwa1_3, hwa1_2⟩
  step with hB.thash16_in16_x22_spec p wa1 wc3 as ⟨w_c, hw_c⟩
  apply hk wa1 w_c
  · intro i hi; rw [hw_c i (by omega), (hwa1_4 i hi).1, (hwa1_4 i hi).2]; exact wotsChainWalk_snoc (bytesToList p) l pos _ _ 0 2
  · intro j hj; rw [hw_c (6 + j) (by omega), (hwa1_3 j hj).1, (hwa1_3 j hj).2]; exact wotsChainWalk_snoc (bytesToList p) l pos _ _ 1 2
  · intro m hm; rw [hw_c (15 + m) (by omega), (hwa1_2 m hm).1, (hwa1_2 m hm).2]; exact wotsChainWalk_snoc (bytesToList p) l pos _ _ 2 1

private theorem wots_wave3_loop3_spec (b3 : Array Std.U8 9#usize)
    (ends : Array (Array Std.U8 16#usize) 64#usize) (w_c : Array (Array Std.U8 16#usize) 22#usize)
    (hb3_lt : ∀ (j : Nat) (hj : j < 9), (b3.val[j]'(by have h : b3.val.length = 9 := b3.property; omega)).val < 64)
    (hnd_b3 : (b3.val.map u8Val).Nodup) :
    verified_path.wots_wave3_loop3 b3 ends w_c 0#usize ⦃ ends1 =>
      (∀ (j : Nat) (hj : j < 9),
        ends1.val[(b3.val[j]'(by have h : b3.val.length = 9 := b3.property; omega)).val]'(by have h : ends1.val.length = 64 := ends1.property; have := hb3_lt j hj; omega) =
          w_c.val[6 + j]'(by have h : w_c.val.length = 22 := w_c.property; omega)) ∧
      (∀ (c : Nat) (hc : c < 64), c ∉ b3.val.map u8Val →
        ends1.val[c]'(by have h : ends1.val.length = 64 := ends1.property; omega) =
          ends.val[c]'(by have h : ends.val.length = 64 := ends.property; omega)) ⦄ := by
  have hmax := usize_max_ge
  unfold verified_path.wots_wave3_loop3
  apply loop.spec_decr_nat
    (inv := fun s => ∃ (hj : s.2.val ≤ 9),
      (∀ t (ht : t < s.2.val),
        s.1.val[(b3.val[t]'(by have h : b3.val.length = 9 := b3.property; omega)).val]'(by have h : s.1.val.length = 64 := s.1.property; have := hb3_lt t (by omega); omega) =
          w_c.val[6 + t]'(by have h : w_c.val.length = 22 := w_c.property; omega)) ∧
      (∀ c (hc : c < 64), c ∉ b3.val.map u8Val →
        s.1.val[c]'(by have h : s.1.val.length = 64 := s.1.property; omega) =
          ends.val[c]'(by have h : ends.val.length = 64 := ends.property; omega)))
    (measure := fun s => 9 - s.2.val)
  · intro ⟨e, j⟩ ⟨hj, hdone, hpres⟩; dsimp only at hj hdone hpres; unfold verified_path.wots_wave3_loop3.body
    by_cases hlt : j < 9#usize
    · simp only [hlt, ↓reduceIte]; have hjv : j.val < 9 := hlt
      step as ⟨idx, hidx⟩; step as ⟨a, ha⟩; step as ⟨c, hc⟩; step as ⟨cu, hcu⟩
      have hcu_v : cu.val = c.val := by rw [hcu]; exact u8_cast_usize_val c
      have hc_lt : c.val < 64 := by rw [hc]; exact hb3_lt j.val hjv
      step as ⟨e1, he1⟩; step as ⟨j1, hj1⟩
      refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
      · intro t ht; by_cases htj : t = j.val
        · subst htj
          have hceq : (b3.val[j.val]'(by have h : b3.val.length = 9 := b3.property; omega)).val = cu.val := by rw [hcu_v, hc]
          have hidx_e : idx.val = 6 + j.val := by omega
          rw [he1, array_set_get_eq e cu a _ hceq, ha, list_get_eq_of_idx w_c.val hidx_e _ (by have h : w_c.val.length = 22 := w_c.property; omega)]
        · have hne : cu.val ≠ (b3.val[t]'(by have h : b3.val.length = 9 := b3.property; omega)).val := by
            rw [hcu_v, hc]; exact array_u8_nodup_ne b3 hnd_b3 j.val t (by have h : b3.val.length = 9 := b3.property; omega) (by have h : b3.val.length = 9 := b3.property; omega) (by omega)
          rw [he1, array_set_get_ne _ _ _ _ _ hne]; exact hdone t (by omega)
      · intro x hx hx3
        have hne : cu.val ≠ x := by intro heq; rw [hcu_v, hc] at heq; exact hx3 (heq ▸ array_u8_mem_map b3 j.val (by have h : b3.val.length = 9 := b3.property; omega))
        rw [he1, array_set_get_ne _ _ _ _ _ hne]; exact hpres x hx hx3
    · simp only [hlt, ↓reduceIte]; apply wp_ok; dsimp only
      have hj9 : j.val = 9 := by have : ¬ (j.val < 9) := hlt; omega
      exact ⟨fun t ht => hdone t (by omega), hpres⟩
  · exact ⟨Nat.zero_le _, fun t ht => absurd ht (Nat.not_lt_zero t), fun _ _ _ => rfl⟩

private theorem wots_wave3_loop4_spec (b2 : Array Std.U8 12#usize)
    (ends1 : Array (Array Std.U8 16#usize) 64#usize) (w_c : Array (Array Std.U8 16#usize) 22#usize)
    (hb2_lt : ∀ (k : Nat) (hk : k < 12), (b2.val[k]'(by have h : b2.val.length = 12 := b2.property; omega)).val < 64)
    (hnd_b2 : (b2.val.map u8Val).Nodup) :
    verified_path.wots_wave3_loop4 b2 ends1 w_c 0#usize ⦃ ends2 =>
      (∀ (k : Nat) (hk : k < 7),
        ends2.val[(b2.val[k]'(by have h : b2.val.length = 12 := b2.property; omega)).val]'(by have h : ends2.val.length = 64 := ends2.property; have := hb2_lt k (by omega); omega) =
          w_c.val[15 + k]'(by have h : w_c.val.length = 22 := w_c.property; omega)) ∧
      (∀ (c : Nat) (hc : c < 64), (∀ (k : Nat) (hk : k < 7), c ≠ (b2.val[k]'(by have h : b2.val.length = 12 := b2.property; omega)).val) →
        ends2.val[c]'(by have h : ends2.val.length = 64 := ends2.property; omega) =
          ends1.val[c]'(by have h : ends1.val.length = 64 := ends1.property; omega)) ⦄ := by
  have hmax := usize_max_ge
  unfold verified_path.wots_wave3_loop4
  apply loop.spec_decr_nat
    (inv := fun s => ∃ (hk : s.2.val ≤ 7),
      (∀ t (ht : t < s.2.val),
        s.1.val[(b2.val[t]'(by have h : b2.val.length = 12 := b2.property; omega)).val]'(by have h : s.1.val.length = 64 := s.1.property; have := hb2_lt t (by omega); omega) =
          w_c.val[15 + t]'(by have h : w_c.val.length = 22 := w_c.property; omega)) ∧
      (∀ c (hc : c < 64), (∀ t (ht : t < s.2.val), c ≠ (b2.val[t]'(by have h : b2.val.length = 12 := b2.property; omega)).val) →
        s.1.val[c]'(by have h : s.1.val.length = 64 := s.1.property; omega) =
          ends1.val[c]'(by have h : ends1.val.length = 64 := ends1.property; omega)))
    (measure := fun s => 7 - s.2.val)
  · intro ⟨e, k⟩ ⟨hk, hdone, hpres⟩; dsimp only at hk hdone hpres; unfold verified_path.wots_wave3_loop4.body
    by_cases hlt : k < 7#usize
    · simp only [hlt, ↓reduceIte]; have hkv : k.val < 7 := hlt
      step as ⟨idx, hidx⟩; step as ⟨a, ha⟩; step as ⟨c, hc⟩; step as ⟨cu, hcu⟩
      have hcu_v : cu.val = c.val := by rw [hcu]; exact u8_cast_usize_val c
      have hc_lt : c.val < 64 := by rw [hc]; exact hb2_lt k.val (by omega)
      step as ⟨e1, he1⟩; step as ⟨k1, hk1⟩
      refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
      · intro t ht; by_cases htk : t = k.val
        · subst htk
          have hceq : (b2.val[k.val]'(by have h : b2.val.length = 12 := b2.property; omega)).val = cu.val := by rw [hcu_v, hc]
          have hidx_e : idx.val = 15 + k.val := by omega
          rw [he1, array_set_get_eq e cu a _ hceq, ha, list_get_eq_of_idx w_c.val hidx_e _ (by have h : w_c.val.length = 22 := w_c.property; omega)]
        · have hne : cu.val ≠ (b2.val[t]'(by have h : b2.val.length = 12 := b2.property; omega)).val := by
            rw [hcu_v, hc]; exact array_u8_nodup_ne b2 hnd_b2 k.val t (by have h : b2.val.length = 12 := b2.property; omega) (by have h : b2.val.length = 12 := b2.property; omega) (by omega)
          rw [he1, array_set_get_ne _ _ _ _ _ hne]; exact hdone t (by omega)
      · intro x hx hne_all
        have hne : cu.val ≠ x := by rw [hcu_v, hc]; exact Ne.symm (hne_all k.val (by omega))
        rw [he1, array_set_get_ne _ _ _ _ _ hne]; exact hpres x hx (fun t ht => hne_all t (by omega))
    · simp only [hlt, ↓reduceIte]; apply wp_ok; dsimp only
      have hk7 : k.val = 7 := by have : ¬ (k.val < 7) := hlt; omega
      exact ⟨fun t ht => hdone t (by omega), fun x hx hne => hpres x hx (fun t ht => hne t (by omega))⟩
  · exact ⟨Nat.zero_le _, fun t ht => absurd ht (Nat.not_lt_zero t), fun _ _ _ => rfl⟩

private theorem wots_wave3_spec {T : Type _} (B : backend.VerifyBackend T)
    (hB : VerifyBackendSound B) (p : Array Std.U8 32#usize) (layer : Std.U8) (posu : Std.U64)
    (l pos : Nat) (hlay : layer.val = l ∧ l < 4) (hpos : posu.val = pos ∧ pos < 2 ^ 46)
    (b4 : Array Std.U8 6#usize) (b3 : Array Std.U8 9#usize)
    (b2 : Array Std.U8 12#usize) (b1 : Array Std.U8 14#usize)
    (ends : Array (Array Std.U8 16#usize) 64#usize) (w_a : Array (Array Std.U8 16#usize) 22#usize)
    (init : Nat → List UInt8)
    (hnodup : (b4.val.map u8Val ++ b3.val.map u8Val ++ b2.val.map u8Val ++ b1.val.map u8Val).Nodup)
    (hlt64 : ∀ c ∈ b4.val.map u8Val ++ b3.val.map u8Val ++ b2.val.map u8Val ++ b1.val.map u8Val, c < 64)
    (hwa_4 : ∀ i (hi : i < 6), let c := (b4.val[i]'(by have h : b4.val.length = 6 := b4.property; omega)).val
      bytesToList (w_a.val[i]'(by have h : w_a.val.length = 22 := w_a.property; omega)) =
        BlincsSpec.wotsChainWalk (bytesToList p) l pos c (init c) 0 2)
    (hwa_3 : ∀ j (hj : j < 9), let c := (b3.val[j]'(by have h : b3.val.length = 9 := b3.property; omega)).val
      bytesToList (w_a.val[6 + j]'(by have h : w_a.val.length = 22 := w_a.property; omega)) =
        BlincsSpec.wotsChainWalk (bytesToList p) l pos c (init c) 1 2)
    (he_2 : ∀ k (hk : k < 12), let c := (b2.val[k]'(by have h : b2.val.length = 12 := b2.property; omega)).val
      bytesToList (ends.val[c]'(by have h : ends.val.length = 64 := ends.property; have := hlt64 c (mem_2of4 (array_u8_mem_map b2 k (by have h : b2.val.length = 12 := b2.property; omega))); omega)) =
        BlincsSpec.wotsChainWalk (bytesToList p) l pos c (init c) 2 1)
    (he_1 : ∀ n (hn : n < 2), let c := (b1.val[n]'(by have h : b1.val.length = 14 := b1.property; omega)).val
      bytesToList (ends.val[c]'(by have h : ends.val.length = 64 := ends.property; have := hlt64 c (mem_1of4 (array_u8_mem_map b1 n (by have h : b1.val.length = 14 := b1.property; omega))); omega)) =
        BlincsSpec.wotsChainWalk (bytesToList p) l pos c (init c) 3 1)
    (he_pres : ∀ c (hc : c < 64), c ∉ b2.val.map u8Val →
      c ≠ (b1.val[0]'(by have h : b1.val.length = 14 := b1.property; omega)).val →
      c ≠ (b1.val[1]'(by have h : b1.val.length = 14 := b1.property; omega)).val →
      bytesToList (ends.val[c]'(by have h : ends.val.length = 64 := ends.property; omega)) = init c) :
    verified_path.wots_wave3 B p layer posu b4 b3 b2 ends w_a ⦃ r =>
      let (w_c, ends2, _) := r
      (∀ i (hi : i < 6), let c := (b4.val[i]'(by have h : b4.val.length = 6 := b4.property; omega)).val
        bytesToList (w_c.val[i]'(by have h : w_c.val.length = 22 := w_c.property; omega)) =
          BlincsSpec.wotsChainWalk (bytesToList p) l pos c (init c) 0 3) ∧
      (∀ j (hj : j < 9), let c := (b3.val[j]'(by have h : b3.val.length = 9 := b3.property; omega)).val
        bytesToList (ends2.val[c]'(by have h : ends2.val.length = 64 := ends2.property; have := hlt64 c (mem_3of4 (array_u8_mem_map b3 j (by have h : b3.val.length = 9 := b3.property; omega))); omega)) =
          BlincsSpec.wotsChainWalk (bytesToList p) l pos c (init c) 1 3) ∧
      (∀ k (hk : k < 7), let c := (b2.val[k]'(by have h : b2.val.length = 12 := b2.property; omega)).val
        bytesToList (ends2.val[c]'(by have h : ends2.val.length = 64 := ends2.property; have := hlt64 c (mem_2of4 (array_u8_mem_map b2 k (by have h : b2.val.length = 12 := b2.property; omega))); omega)) =
          BlincsSpec.wotsChainWalk (bytesToList p) l pos c (init c) 2 2) ∧
      (∀ m (hm : m < 5), let c := (b2.val[7 + m]'(by have h : b2.val.length = 12 := b2.property; omega)).val
        bytesToList (ends2.val[c]'(by have h : ends2.val.length = 64 := ends2.property; have := hlt64 c (mem_2of4 (array_u8_mem_map b2 (7 + m) (by have h : b2.val.length = 12 := b2.property; omega))); omega)) =
          BlincsSpec.wotsChainWalk (bytesToList p) l pos c (init c) 2 1) ∧
      (∀ n (hn : n < 2), let c := (b1.val[n]'(by have h : b1.val.length = 14 := b1.property; omega)).val
        bytesToList (ends2.val[c]'(by have h : ends2.val.length = 64 := ends2.property; have := hlt64 c (mem_1of4 (array_u8_mem_map b1 n (by have h : b1.val.length = 14 := b1.property; omega))); omega)) =
          BlincsSpec.wotsChainWalk (bytesToList p) l pos c (init c) 3 1) ∧
      (∀ c (hc : c < 64), c ∉ b3.val.map u8Val → c ∉ b2.val.map u8Val →
        c ≠ (b1.val[0]'(by have h : b1.val.length = 14 := b1.property; omega)).val →
        c ≠ (b1.val[1]'(by have h : b1.val.length = 14 := b1.property; omega)).val →
        bytesToList (ends2.val[c]'(by have h : ends2.val.length = 64 := ends2.property; omega)) = init c) ⦄ := by
  have hb4_lt : ∀ i (hi : i < 6), (b4.val[i]'(by have h : b4.val.length = 6 := b4.property; omega)).val < 64 :=
    fun i hi => hlt64 _ (mem_4of4 (array_u8_mem_map b4 i (by have h : b4.val.length = 6 := b4.property; omega)))
  have hb3_lt : ∀ j (hj : j < 9), (b3.val[j]'(by have h : b3.val.length = 9 := b3.property; omega)).val < 64 :=
    fun j hj => hlt64 _ (mem_3of4 (array_u8_mem_map b3 j (by have h : b3.val.length = 9 := b3.property; omega)))
  have hb2_lt : ∀ k (hk : k < 12), (b2.val[k]'(by have h : b2.val.length = 12 := b2.property; omega)).val < 64 :=
    fun k hk => hlt64 _ (mem_2of4 (array_u8_mem_map b2 k (by have h : b2.val.length = 12 := b2.property; omega)))
  have hnd_432 := (List.nodup_append.mp hnodup).1
  have hnd_43 := (List.nodup_append.mp hnd_432).1
  have hnd_b3 : (b3.val.map u8Val).Nodup := (List.nodup_append.mp hnd_43).2.1
  have hnd_b2 : (b2.val.map u8Val).Nodup := (List.nodup_append.mp hnd_432).2.1
  have hdisj_3_2 : ∀ x ∈ b3.val.map u8Val, x ∉ b2.val.map u8Val := fun x hx3 hx2 =>
    (List.nodup_append.mp hnd_432).2.2 x (List.mem_append_right _ hx3) x hx2 rfl
  have hdisj_3_1 : ∀ x ∈ b3.val.map u8Val, x ∉ b1.val.map u8Val := fun x hx3 hx1 =>
    (List.nodup_append.mp hnodup).2.2 x (List.mem_append_left _ (List.mem_append_right _ hx3)) x hx1 rfl
  have hdisj_2_1 : ∀ x ∈ b2.val.map u8Val, x ∉ b1.val.map u8Val := fun x hx2 hx1 =>
    (List.nodup_append.mp hnodup).2.2 x (List.mem_append_right _ hx2) x hx1 rfl
  unfold verified_path.wots_wave3
  apply wots_wave3_prep B hB p layer posu l pos hlay hpos b4 b3 b2 ends w_a init hb4_lt hb3_lt hb2_lt hwa_4 hwa_3 (fun k hk => he_2 k (by omega))
  intro _wa1 w_c hwc_4 hwc_3 hwc_2
  step with wots_wave3_loop3_spec b3 ends w_c hb3_lt hnd_b3 as ⟨ends1, he1_3, he1_pres⟩
  step with wots_wave3_loop4_spec b2 ends1 w_c hb2_lt hnd_b2 as ⟨ends2, he2_2, he2_pres⟩
  refine ⟨hwc_4, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have hne2 : ∀ k (hk : k < 7), (b3.val[j]'(by have h : b3.val.length = 9 := b3.property; omega)).val ≠ (b2.val[k]'(by have h : b2.val.length = 12 := b2.property; omega)).val :=
      fun k hk heq => hdisj_3_2 _ (array_u8_mem_map b3 j (by have h : b3.val.length = 9 := b3.property; omega)) (heq ▸ array_u8_mem_map b2 k (by have h : b2.val.length = 12 := b2.property; omega))
    rw [he2_pres _ (hb3_lt j hj) hne2, he1_3 j hj]; exact hwc_3 j hj
  · intro k hk; rw [he2_2 k hk]; exact hwc_2 k hk
  · intro m hm
    have hne7 : ∀ k (hk : k < 7), (b2.val[7 + m]'(by have h : b2.val.length = 12 := b2.property; omega)).val ≠ (b2.val[k]'(by have h : b2.val.length = 12 := b2.property; omega)).val :=
      fun k hk => array_u8_nodup_ne b2 hnd_b2 (7 + m) k (by have h : b2.val.length = 12 := b2.property; omega) (by have h : b2.val.length = 12 := b2.property; omega) (by omega)
    have hnb3 : (b2.val[7 + m]'(by have h : b2.val.length = 12 := b2.property; omega)).val ∉ b3.val.map u8Val :=
      fun hx => hdisj_3_2 _ hx (array_u8_mem_map b2 (7 + m) (by have h : b2.val.length = 12 := b2.property; omega))
    rw [he2_pres _ (hb2_lt (7 + m) (by omega)) hne7, he1_pres _ (hb2_lt (7 + m) (by omega)) hnb3]; exact he_2 (7 + m) (by omega)
  · intro n hn
    have hne7 : ∀ k (hk : k < 7), (b1.val[n]'(by have h : b1.val.length = 14 := b1.property; omega)).val ≠ (b2.val[k]'(by have h : b2.val.length = 12 := b2.property; omega)).val :=
      fun k hk heq => hdisj_2_1 _ (array_u8_mem_map b2 k (by have h : b2.val.length = 12 := b2.property; omega)) (heq ▸ array_u8_mem_map b1 n (by have h : b1.val.length = 14 := b1.property; omega))
    have hnb3 : (b1.val[n]'(by have h : b1.val.length = 14 := b1.property; omega)).val ∉ b3.val.map u8Val :=
      fun hx => hdisj_3_1 _ hx (array_u8_mem_map b1 n (by have h : b1.val.length = 14 := b1.property; omega))
    rw [he2_pres _ (hlt64 _ (mem_1of4 (array_u8_mem_map b1 n (by have h : b1.val.length = 14 := b1.property; omega)))) hne7,
        he1_pres _ (hlt64 _ (mem_1of4 (array_u8_mem_map b1 n (by have h : b1.val.length = 14 := b1.property; omega)))) hnb3]
    exact he_1 n hn
  · intro c hc hc3 hc2 hcb0 hcb1
    rw [he2_pres c hc (fun k hk heq => hc2 (heq ▸ array_u8_mem_map b2 k (by have h : b2.val.length = 12 := b2.property; omega))),
        he1_pres c hc hc3]
    exact he_pres c hc hc2 hcb0 hcb1

private theorem scatter_wave4_loop0_spec (b4 : Array Std.U8 6#usize)
    (ends : Array (Array Std.U8 16#usize) 64#usize) (w_d : Array (Array Std.U8 16#usize) 23#usize)
    (hb4_lt : ∀ (i : Nat) (hi : i < 6), (b4.val[i]'(by have h : b4.val.length = 6 := b4.property; omega)).val < 64)
    (hnd_b4 : (b4.val.map u8Val).Nodup) :
    verified_path.scatter_wave4_loop0 ends b4 w_d 0#usize ⦃ ends1 =>
      (∀ (i : Nat) (hi : i < 6),
        ends1.val[(b4.val[i]'(by have h : b4.val.length = 6 := b4.property; omega)).val]'(by have h : ends1.val.length = 64 := ends1.property; have := hb4_lt i hi; omega) =
          w_d.val[i]'(by have h : w_d.val.length = 23 := w_d.property; omega)) ∧
      (∀ (c : Nat) (hc : c < 64), c ∉ b4.val.map u8Val →
        ends1.val[c]'(by have h : ends1.val.length = 64 := ends1.property; omega) =
          ends.val[c]'(by have h : ends.val.length = 64 := ends.property; omega)) ⦄ := by
  have hmax := usize_max_ge
  unfold verified_path.scatter_wave4_loop0
  apply loop.spec_decr_nat
    (inv := fun s => ∃ (hi : s.2.val ≤ 6),
      (∀ t (ht : t < s.2.val),
        s.1.val[(b4.val[t]'(by have h : b4.val.length = 6 := b4.property; omega)).val]'(by have h : s.1.val.length = 64 := s.1.property; have := hb4_lt t (by omega); omega) =
          w_d.val[t]'(by have h : w_d.val.length = 23 := w_d.property; omega)) ∧
      (∀ c (hc : c < 64), c ∉ b4.val.map u8Val →
        s.1.val[c]'(by have h : s.1.val.length = 64 := s.1.property; omega) =
          ends.val[c]'(by have h : ends.val.length = 64 := ends.property; omega)))
    (measure := fun s => 6 - s.2.val)
  · intro ⟨e, i⟩ ⟨hi, hdone, hpres⟩; dsimp only at hi hdone hpres; unfold verified_path.scatter_wave4_loop0.body
    by_cases hlt : i < 6#usize
    · simp only [hlt, ↓reduceIte]; have hiv : i.val < 6 := hlt
      step as ⟨a, ha⟩; step as ⟨c, hc⟩; step as ⟨cu, hcu⟩
      have hcu_v : cu.val = c.val := by rw [hcu]; exact u8_cast_usize_val c
      have hc_lt : c.val < 64 := by rw [hc]; exact hb4_lt i.val hiv
      step as ⟨e1, he1⟩; step as ⟨i1, hi1⟩
      refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
      · intro t ht; by_cases hti : t = i.val
        · subst hti
          have hceq : (b4.val[i.val]'(by have h : b4.val.length = 6 := b4.property; omega)).val = cu.val := by rw [hcu_v, hc]
          rw [he1, array_set_get_eq e cu a _ hceq, ha]
        · have hne : cu.val ≠ (b4.val[t]'(by have h : b4.val.length = 6 := b4.property; omega)).val := by
            rw [hcu_v, hc]; exact array_u8_nodup_ne b4 hnd_b4 i.val t (by have h : b4.val.length = 6 := b4.property; omega) (by have h : b4.val.length = 6 := b4.property; omega) (by omega)
          rw [he1, array_set_get_ne _ _ _ _ _ hne]; exact hdone t (by omega)
      · intro x hx hx4
        have hne : cu.val ≠ x := by intro heq; rw [hcu_v, hc] at heq; exact hx4 (heq ▸ array_u8_mem_map b4 i.val (by have h : b4.val.length = 6 := b4.property; omega))
        rw [he1, array_set_get_ne _ _ _ _ _ hne]; exact hpres x hx hx4
    · simp only [hlt, ↓reduceIte]; apply wp_ok; dsimp only
      have hi6 : i.val = 6 := by have : ¬ (i.val < 6) := hlt; omega
      exact ⟨fun t ht => hdone t (by omega), hpres⟩
  · exact ⟨Nat.zero_le _, fun t ht => absurd ht (Nat.not_lt_zero t), fun _ _ _ => rfl⟩

private theorem scatter_wave4_loop1_spec (b2 : Array Std.U8 12#usize)
    (ends1 : Array (Array Std.U8 16#usize) 64#usize) (w_d : Array (Array Std.U8 16#usize) 23#usize)
    (hb2_lt : ∀ (k : Nat) (hk : k < 12), (b2.val[k]'(by have h : b2.val.length = 12 := b2.property; omega)).val < 64)
    (hnd_b2 : (b2.val.map u8Val).Nodup) :
    verified_path.scatter_wave4_loop1 ends1 b2 w_d 0#usize ⦃ ends2 =>
      (∀ (m : Nat) (hm : m < 5),
        ends2.val[(b2.val[7 + m]'(by have h : b2.val.length = 12 := b2.property; omega)).val]'(by have h : ends2.val.length = 64 := ends2.property; have := hb2_lt (7 + m) (by omega); omega) =
          w_d.val[6 + m]'(by have h : w_d.val.length = 23 := w_d.property; omega)) ∧
      (∀ (c : Nat) (hc : c < 64), (∀ (m : Nat) (hm : m < 5), c ≠ (b2.val[7 + m]'(by have h : b2.val.length = 12 := b2.property; omega)).val) →
        ends2.val[c]'(by have h : ends2.val.length = 64 := ends2.property; omega) =
          ends1.val[c]'(by have h : ends1.val.length = 64 := ends1.property; omega)) ⦄ := by
  have hmax := usize_max_ge
  unfold verified_path.scatter_wave4_loop1
  apply loop.spec_decr_nat
    (inv := fun s => ∃ (hm : s.2.val ≤ 5),
      (∀ t (ht : t < s.2.val),
        s.1.val[(b2.val[7 + t]'(by have h : b2.val.length = 12 := b2.property; omega)).val]'(by have h : s.1.val.length = 64 := s.1.property; have := hb2_lt (7 + t) (by omega); omega) =
          w_d.val[6 + t]'(by have h : w_d.val.length = 23 := w_d.property; omega)) ∧
      (∀ c (hc : c < 64), (∀ t (ht : t < s.2.val), c ≠ (b2.val[7 + t]'(by have h : b2.val.length = 12 := b2.property; omega)).val) →
        s.1.val[c]'(by have h : s.1.val.length = 64 := s.1.property; omega) =
          ends1.val[c]'(by have h : ends1.val.length = 64 := ends1.property; omega)))
    (measure := fun s => 5 - s.2.val)
  · intro ⟨e, m⟩ ⟨hm, hdone, hpres⟩; dsimp only at hm hdone hpres; unfold verified_path.scatter_wave4_loop1.body
    by_cases hlt : m < 5#usize
    · simp only [hlt, ↓reduceIte]; have hmv : m.val < 5 := hlt
      step as ⟨slot, hslot⟩; step as ⟨a, ha⟩; step as ⟨idx_b, hidx_b⟩; step as ⟨c, hc⟩; step as ⟨cu, hcu⟩
      have hcu_v : cu.val = c.val := by rw [hcu]; exact u8_cast_usize_val c
      have hc_lt : c.val < 64 := by rw [hc]; exact hb2_lt idx_b.val (by omega)
      step as ⟨e1, he1⟩; step as ⟨m1, hm1⟩
      refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
      · intro t ht; by_cases htm : t = m.val
        · subst htm
          have hidx_e : idx_b.val = 7 + m.val := by omega
          have hceq : (b2.val[7 + m.val]'(by have h : b2.val.length = 12 := b2.property; omega)).val = cu.val :=
            (hcu_v.trans (congrArg UScalar.val (hc.trans (list_get_eq_of_idx b2.val hidx_e _ _)))).symm
          have hslot_e : slot.val = 6 + m.val := by omega
          rw [he1, array_set_get_eq e cu a _ hceq, ha, list_get_eq_of_idx w_d.val hslot_e _ (by have h : w_d.val.length = 23 := w_d.property; omega)]
        · have hne : cu.val ≠ (b2.val[7 + t]'(by have h : b2.val.length = 12 := b2.property; omega)).val := by
            rw [hcu_v, hc]; exact array_u8_nodup_ne b2 hnd_b2 idx_b.val (7 + t) (by have h : b2.val.length = 12 := b2.property; omega) (by have h : b2.val.length = 12 := b2.property; omega) (by omega)
          rw [he1, array_set_get_ne _ _ _ _ _ hne]; exact hdone t (by omega)
      · intro x hx hne_all
        have hidx_e : idx_b.val = 7 + m.val := by omega
        have hne : cu.val ≠ x := by
          rw [hcu_v, hc, list_get_eq_of_idx b2.val hidx_e _ (by have h : b2.val.length = 12 := b2.property; omega)]; exact Ne.symm (hne_all m.val (by omega))
        rw [he1, array_set_get_ne _ _ _ _ _ hne]; exact hpres x hx (fun t ht => hne_all t (by omega))
    · simp only [hlt, ↓reduceIte]; apply wp_ok; dsimp only
      have hm5 : m.val = 5 := by have : ¬ (m.val < 5) := hlt; omega
      exact ⟨fun t ht => hdone t (by omega), fun x hx hne => hpres x hx (fun t ht => hne t (by omega))⟩
  · exact ⟨Nat.zero_le _, fun t ht => absurd ht (Nat.not_lt_zero t), fun _ _ _ => rfl⟩

private theorem scatter_wave4_loop2_spec (b1 : Array Std.U8 14#usize)
    (ends2 : Array (Array Std.U8 16#usize) 64#usize) (w_d : Array (Array Std.U8 16#usize) 23#usize)
    (hb1_lt : ∀ (n : Nat) (hn : n < 14), (b1.val[n]'(by have h : b1.val.length = 14 := b1.property; omega)).val < 64)
    (hnd_b1 : (b1.val.map u8Val).Nodup) :
    verified_path.scatter_wave4_loop2 ends2 b1 w_d 0#usize ⦃ ends3 =>
      (∀ (n : Nat) (hn : n < 12),
        ends3.val[(b1.val[2 + n]'(by have h : b1.val.length = 14 := b1.property; omega)).val]'(by have h : ends3.val.length = 64 := ends3.property; have := hb1_lt (2 + n) (by omega); omega) =
          w_d.val[11 + n]'(by have h : w_d.val.length = 23 := w_d.property; omega)) ∧
      (∀ (c : Nat) (hc : c < 64), (∀ (n : Nat) (hn : n < 12), c ≠ (b1.val[2 + n]'(by have h : b1.val.length = 14 := b1.property; omega)).val) →
        ends3.val[c]'(by have h : ends3.val.length = 64 := ends3.property; omega) =
          ends2.val[c]'(by have h : ends2.val.length = 64 := ends2.property; omega)) ⦄ := by
  have hmax := usize_max_ge
  unfold verified_path.scatter_wave4_loop2
  apply loop.spec_decr_nat
    (inv := fun s => ∃ (hn : s.2.val ≤ 12),
      (∀ t (ht : t < s.2.val),
        s.1.val[(b1.val[2 + t]'(by have h : b1.val.length = 14 := b1.property; omega)).val]'(by have h : s.1.val.length = 64 := s.1.property; have := hb1_lt (2 + t) (by omega); omega) =
          w_d.val[11 + t]'(by have h : w_d.val.length = 23 := w_d.property; omega)) ∧
      (∀ c (hc : c < 64), (∀ t (ht : t < s.2.val), c ≠ (b1.val[2 + t]'(by have h : b1.val.length = 14 := b1.property; omega)).val) →
        s.1.val[c]'(by have h : s.1.val.length = 64 := s.1.property; omega) =
          ends2.val[c]'(by have h : ends2.val.length = 64 := ends2.property; omega)))
    (measure := fun s => 12 - s.2.val)
  · intro ⟨e, n⟩ ⟨hn, hdone, hpres⟩; dsimp only at hn hdone hpres; unfold verified_path.scatter_wave4_loop2.body
    by_cases hlt : n < 12#usize
    · simp only [hlt, ↓reduceIte]; have hnv : n.val < 12 := hlt
      step as ⟨slot, hslot⟩; step as ⟨a, ha⟩; step as ⟨idx_b, hidx_b⟩; step as ⟨c, hc⟩; step as ⟨cu, hcu⟩
      have hcu_v : cu.val = c.val := by rw [hcu]; exact u8_cast_usize_val c
      have hc_lt : c.val < 64 := by rw [hc]; exact hb1_lt idx_b.val (by omega)
      step as ⟨e1, he1⟩; step as ⟨n1, hn1⟩
      refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
      · intro t ht; by_cases htn : t = n.val
        · subst htn
          have hidx_e : idx_b.val = 2 + n.val := by omega
          have hceq : (b1.val[2 + n.val]'(by have h : b1.val.length = 14 := b1.property; omega)).val = cu.val :=
            (hcu_v.trans (congrArg UScalar.val (hc.trans (list_get_eq_of_idx b1.val hidx_e _ _)))).symm
          have hslot_e : slot.val = 11 + n.val := by omega
          rw [he1, array_set_get_eq e cu a _ hceq, ha, list_get_eq_of_idx w_d.val hslot_e _ (by have h : w_d.val.length = 23 := w_d.property; omega)]
        · have hne : cu.val ≠ (b1.val[2 + t]'(by have h : b1.val.length = 14 := b1.property; omega)).val := by
            rw [hcu_v, hc]; exact array_u8_nodup_ne b1 hnd_b1 idx_b.val (2 + t) (by have h : b1.val.length = 14 := b1.property; omega) (by have h : b1.val.length = 14 := b1.property; omega) (by omega)
          rw [he1, array_set_get_ne _ _ _ _ _ hne]; exact hdone t (by omega)
      · intro x hx hne_all
        have hidx_e : idx_b.val = 2 + n.val := by omega
        have hne : cu.val ≠ x := by
          rw [hcu_v, hc, list_get_eq_of_idx b1.val hidx_e _ (by have h : b1.val.length = 14 := b1.property; omega)]; exact Ne.symm (hne_all n.val (by omega))
        rw [he1, array_set_get_ne _ _ _ _ _ hne]; exact hpres x hx (fun t ht => hne_all t (by omega))
    · simp only [hlt, ↓reduceIte]; apply wp_ok; dsimp only
      have hn12 : n.val = 12 := by have : ¬ (n.val < 12) := hlt; omega
      exact ⟨fun t ht => hdone t (by omega), fun x hx hne => hpres x hx (fun t ht => hne t (by omega))⟩
  · exact ⟨Nat.zero_le _, fun t ht => absurd ht (Nat.not_lt_zero t), fun _ _ _ => rfl⟩

private theorem wots_wave4_prep {T α : Type _} (B : backend.VerifyBackend T)
    (hB : VerifyBackendSound B) (p : Array Std.U8 32#usize) (layer : Std.U8) (posu : Std.U64)
    (l pos : Nat) (hlay : layer.val = l ∧ l < 4) (hpos : posu.val = pos ∧ pos < 2 ^ 46)
    (b4 : Array Std.U8 6#usize) (b2 : Array Std.U8 12#usize) (b1 : Array Std.U8 14#usize)
    (ends : Array (Array Std.U8 16#usize) 64#usize) (w_c : Array (Array Std.U8 16#usize) 22#usize)
    (init : Nat → List UInt8)
    (hb4_lt : ∀ i (hi : i < 6), (b4.val[i]'(by have h : b4.val.length = 6 := b4.property; omega)).val < 64)
    (hb2_lt : ∀ k (hk : k < 12), (b2.val[k]'(by have h : b2.val.length = 12 := b2.property; omega)).val < 64)
    (hb1_lt : ∀ n (hn : n < 14), (b1.val[n]'(by have h : b1.val.length = 14 := b1.property; omega)).val < 64)
    (hwc_4 : ∀ i (hi : i < 6), let c := (b4.val[i]'(by have h : b4.val.length = 6 := b4.property; omega)).val
      bytesToList (w_c.val[i]'(by have h : w_c.val.length = 22 := w_c.property; omega)) =
        BlincsSpec.wotsChainWalk (bytesToList p) l pos c (init c) 0 3)
    (he_2hi : ∀ m (hm : m < 5), let c := (b2.val[7 + m]'(by have h : b2.val.length = 12 := b2.property; omega)).val
      bytesToList (ends.val[c]'(by have h : ends.val.length = 64 := ends.property; have := hb2_lt (7 + m) (by omega); omega)) =
        BlincsSpec.wotsChainWalk (bytesToList p) l pos c (init c) 2 1)
    (he_1hi : ∀ n (hn : n < 12), let c := (b1.val[2 + n]'(by have h : b1.val.length = 14 := b1.property; omega)).val
      bytesToList (ends.val[c]'(by have h : ends.val.length = 64 := ends.property; have := hb1_lt (2 + n) (by omega); omega)) = init c)
    (k : Array (Array Std.U8 16#usize) 23#usize → Result α) (Q : α → Prop)
    (hk : ∀ w_d,
        (∀ i (hi : i < 6), let c := (b4.val[i]'(by have h : b4.val.length = 6 := b4.property; omega)).val
          bytesToList (w_d.val[i]'(by have h : w_d.val.length = 23 := w_d.property; omega)) =
            BlincsSpec.wotsChainWalk (bytesToList p) l pos c (init c) 0 4) →
        (∀ m (hm : m < 5), let c := (b2.val[7 + m]'(by have h : b2.val.length = 12 := b2.property; omega)).val
          bytesToList (w_d.val[6 + m]'(by have h : w_d.val.length = 23 := w_d.property; omega)) =
            BlincsSpec.wotsChainWalk (bytesToList p) l pos c (init c) 2 2) →
        (∀ n (hn : n < 12), let c := (b1.val[2 + n]'(by have h : b1.val.length = 14 := b1.property; omega)).val
          bytesToList (w_d.val[11 + n]'(by have h : w_d.val.length = 23 := w_d.property; omega)) =
            BlincsSpec.wotsChainWalk (bytesToList p) l pos c (init c) 3 1) →
        k w_d ⦃ Q ⦄) :
    (do
      let a := Array.repeat 16#usize 0#u8
      let w_in := Array.repeat 23#usize a
      let w_ctr := Array.repeat 23#usize 0#u64
      let (w_in1, w_ctr1) ← verified_path.wots_wave4_loop0 layer posu b4 w_c w_in w_ctr 0#usize
      let (w_in2, w_ctr2) ← verified_path.wots_wave4_loop1 layer posu b2 ends w_in1 w_ctr1 0#usize
      let (w_in3, w_ctr3) ← verified_path.wots_wave4_loop2 layer posu b1 ends w_in2 w_ctr2 0#usize
      let w_d ← B.thash16_in16_x23 p w_in3 w_ctr3
      k w_d) ⦃ Q ⦄ := by
  have hmax := usize_max_ge
  have hl0 : verified_path.wots_wave4_loop0 layer posu b4 w_c
      (Array.repeat 23#usize (Array.repeat 16#usize 0#u8)) (Array.repeat 23#usize 0#u64) 0#usize ⦃ q =>
        ∀ i (hi : i < 6), let c := (b4.val[i]'(by have h : b4.val.length = 6 := b4.property; omega)).val
          bytesToList (q.1.val[i]'(by have h : q.1.val.length = 23 := q.1.property; omega)) =
            BlincsSpec.wotsChainWalk (bytesToList p) l pos c (init c) 0 3 ∧
          u64ToUInt64 (q.2.val[i]'(by have h : q.2.val.length = 23 := q.2.property; omega)) =
            UInt64.ofNat (BlincsSpec.tWotsChain l pos c 3) ⦄ := by
    unfold verified_path.wots_wave4_loop0
    apply loop.spec_decr_nat
      (inv := fun s => ∃ (hi : s.2.2.val ≤ 6), ∀ t (ht : t < s.2.2.val),
        let c := (b4.val[t]'(by have h : b4.val.length = 6 := b4.property; omega)).val
        bytesToList (s.1.val[t]'(by have h : s.1.val.length = 23 := s.1.property; omega)) =
          BlincsSpec.wotsChainWalk (bytesToList p) l pos c (init c) 0 3 ∧
        u64ToUInt64 (s.2.1.val[t]'(by have h : s.2.1.val.length = 23 := s.2.1.property; omega)) =
          UInt64.ofNat (BlincsSpec.tWotsChain l pos c 3))
      (measure := fun s => 6 - s.2.2.val)
    · intro ⟨wi, wc, i⟩ ⟨hi, hinv⟩; dsimp only at hi hinv; unfold verified_path.wots_wave4_loop0.body
      by_cases hlt : i < 6#usize
      · simp only [hlt, ↓reduceIte]; have hiv : i.val < 6 := hlt
        step as ⟨a, ha⟩; step as ⟨wi', hwi'⟩
        step as ⟨c, hc⟩; step with rust_t_wots_chain_eq layer posu c 3#u8 l pos hlay hpos (by rw [hc]; exact hb4_lt i.val hiv) (by decide) as ⟨ct, hct⟩
        step as ⟨wc', hwc'⟩; step as ⟨i1, hi1⟩
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro t ht; by_cases hti : t = i.val
        · subst hti; exact ⟨by rw [hwi', array_set_get_self, ha]; exact hwc_4 i.val hiv,
                            by rw [hwc', array_set_get_self, hct, hc]⟩
        · exact ⟨by rw [hwi', array_set_get_ne _ _ _ _ _ (by omega)]; exact (hinv t (by omega)).1,
                 by rw [hwc', array_set_get_ne _ _ _ _ _ (by omega)]; exact (hinv t (by omega)).2⟩
      · simp only [hlt, ↓reduceIte]; apply wp_ok; dsimp only
        have hi6 : i.val = 6 := by have : ¬ (i.val < 6) := hlt; omega
        exact fun t ht => hinv t (by omega)
    · exact ⟨Nat.zero_le _, fun t ht => absurd ht (Nat.not_lt_zero t)⟩
  step with hl0 as ⟨wi1, wc1, hwi1⟩
  have hl1 : verified_path.wots_wave4_loop1 layer posu b2 ends wi1 wc1 0#usize ⦃ q =>
        (∀ i (hi : i < 6), let c := (b4.val[i]'(by have h : b4.val.length = 6 := b4.property; omega)).val
          bytesToList (q.1.val[i]'(by have h : q.1.val.length = 23 := q.1.property; omega)) =
            BlincsSpec.wotsChainWalk (bytesToList p) l pos c (init c) 0 3 ∧
          u64ToUInt64 (q.2.val[i]'(by have h : q.2.val.length = 23 := q.2.property; omega)) =
            UInt64.ofNat (BlincsSpec.tWotsChain l pos c 3)) ∧
        (∀ m (hm : m < 5), let c := (b2.val[7 + m]'(by have h : b2.val.length = 12 := b2.property; omega)).val
          bytesToList (q.1.val[6 + m]'(by have h : q.1.val.length = 23 := q.1.property; omega)) =
            BlincsSpec.wotsChainWalk (bytesToList p) l pos c (init c) 2 1 ∧
          u64ToUInt64 (q.2.val[6 + m]'(by have h : q.2.val.length = 23 := q.2.property; omega)) =
            UInt64.ofNat (BlincsSpec.tWotsChain l pos c 3)) ⦄ := by
    unfold verified_path.wots_wave4_loop1
    apply loop.spec_decr_nat
      (inv := fun s => ∃ (hm : s.2.2.val ≤ 5),
        (∀ i (hi : i < 6), let c := (b4.val[i]'(by have h : b4.val.length = 6 := b4.property; omega)).val
          bytesToList (s.1.val[i]'(by have h : s.1.val.length = 23 := s.1.property; omega)) =
            BlincsSpec.wotsChainWalk (bytesToList p) l pos c (init c) 0 3 ∧
          u64ToUInt64 (s.2.1.val[i]'(by have h : s.2.1.val.length = 23 := s.2.1.property; omega)) =
            UInt64.ofNat (BlincsSpec.tWotsChain l pos c 3)) ∧
        (∀ t (ht : t < s.2.2.val), let c := (b2.val[7 + t]'(by have h : b2.val.length = 12 := b2.property; omega)).val
          bytesToList (s.1.val[6 + t]'(by have h : s.1.val.length = 23 := s.1.property; omega)) =
            BlincsSpec.wotsChainWalk (bytesToList p) l pos c (init c) 2 1 ∧
          u64ToUInt64 (s.2.1.val[6 + t]'(by have h : s.2.1.val.length = 23 := s.2.1.property; omega)) =
            UInt64.ofNat (BlincsSpec.tWotsChain l pos c 3)))
      (measure := fun s => 5 - s.2.2.val)
    · intro ⟨wc_, wct, m⟩ ⟨hm, h4, h2⟩; dsimp only at hm h4 h2; unfold verified_path.wots_wave4_loop1.body
      by_cases hlt : m < 5#usize
      · simp only [hlt, ↓reduceIte]; have hmv : m.val < 5 := hlt
        step as ⟨idx_b, hidx_b⟩; step as ⟨c, hc⟩; step as ⟨cu, hcu⟩
        have hcu_v : cu.val = c.val := by rw [hcu]; exact u8_cast_usize_val c
        have hc_lt : c.val < 64 := by rw [hc]; exact hb2_lt idx_b.val (by omega)
        step as ⟨a, ha⟩; step as ⟨slot, hslot⟩; step as ⟨wc1', hwc1'⟩
        step as ⟨c2, hc2⟩
        step with rust_t_wots_chain_eq layer posu c2 3#u8 l pos hlay hpos (by rw [hc2]; exact hb2_lt idx_b.val (by omega)) (by decide) as ⟨ct, hct⟩
        step as ⟨wct1, hwct1⟩; step as ⟨m1, hm1⟩
        refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
        · intro i hi; exact ⟨by rw [hwc1', array_set_get_ne _ _ _ _ _ (by omega)]; exact (h4 i hi).1,
                             by rw [hwct1, array_set_get_ne _ _ _ _ _ (by omega)]; exact (h4 i hi).2⟩
        · intro t ht; by_cases htm : t = m.val
          · subst htm; have heq : 6 + m.val = slot.val := by omega
            have hidx_e : idx_b.val = 7 + m.val := by omega
            have hcu_b2 : cu.val = (b2.val[7 + m.val]'(by have h : b2.val.length = 12 := b2.property; omega)).val :=
              hcu_v.trans (congrArg UScalar.val (hc.trans (list_get_eq_of_idx b2.val hidx_e _ _)))
            have hc2_b2 : c2.val = (b2.val[7 + m.val]'(by have h : b2.val.length = 12 := b2.property; omega)).val :=
              congrArg UScalar.val (hc2.trans (list_get_eq_of_idx b2.val hidx_e _ _))
            refine ⟨?_, ?_⟩
            · rw [hwc1', array_set_get_eq wc_ slot a _ heq, ha, list_get_eq_of_idx ends.val hcu_b2]; exact he_2hi m.val hmv
            · rw [hwct1, array_set_get_eq wct slot ct _ heq, hct, hc2_b2]
          · exact ⟨by rw [hwc1', array_set_get_ne _ _ _ _ _ (by omega)]; exact (h2 t (by omega)).1,
                   by rw [hwct1, array_set_get_ne _ _ _ _ _ (by omega)]; exact (h2 t (by omega)).2⟩
      · simp only [hlt, ↓reduceIte]; apply wp_ok; dsimp only
        have hm5 : m.val = 5 := by have : ¬ (m.val < 5) := hlt; omega
        exact ⟨h4, fun t ht => h2 t (by omega)⟩
    · exact ⟨Nat.zero_le _, hwi1, fun t ht => absurd ht (Nat.not_lt_zero t)⟩
  step with hl1 as ⟨wc1', wct2, hwc1'_4, hwc1'_2⟩
  have hl2 : verified_path.wots_wave4_loop2 layer posu b1 ends wc1' wct2 0#usize ⦃ q =>
        (∀ i (hi : i < 6), let c := (b4.val[i]'(by have h : b4.val.length = 6 := b4.property; omega)).val
          bytesToList (q.1.val[i]'(by have h : q.1.val.length = 23 := q.1.property; omega)) =
            BlincsSpec.wotsChainWalk (bytesToList p) l pos c (init c) 0 3 ∧
          u64ToUInt64 (q.2.val[i]'(by have h : q.2.val.length = 23 := q.2.property; omega)) =
            UInt64.ofNat (BlincsSpec.tWotsChain l pos c 3)) ∧
        (∀ m (hm : m < 5), let c := (b2.val[7 + m]'(by have h : b2.val.length = 12 := b2.property; omega)).val
          bytesToList (q.1.val[6 + m]'(by have h : q.1.val.length = 23 := q.1.property; omega)) =
            BlincsSpec.wotsChainWalk (bytesToList p) l pos c (init c) 2 1 ∧
          u64ToUInt64 (q.2.val[6 + m]'(by have h : q.2.val.length = 23 := q.2.property; omega)) =
            UInt64.ofNat (BlincsSpec.tWotsChain l pos c 3)) ∧
        (∀ n (hn : n < 12), let c := (b1.val[2 + n]'(by have h : b1.val.length = 14 := b1.property; omega)).val
          bytesToList (q.1.val[11 + n]'(by have h : q.1.val.length = 23 := q.1.property; omega)) = init c ∧
          u64ToUInt64 (q.2.val[11 + n]'(by have h : q.2.val.length = 23 := q.2.property; omega)) =
            UInt64.ofNat (BlincsSpec.tWotsChain l pos c 3)) ⦄ := by
    unfold verified_path.wots_wave4_loop2
    apply loop.spec_decr_nat
      (inv := fun s => ∃ (hn : s.2.2.val ≤ 12),
        (∀ i (hi : i < 6), let c := (b4.val[i]'(by have h : b4.val.length = 6 := b4.property; omega)).val
          bytesToList (s.1.val[i]'(by have h : s.1.val.length = 23 := s.1.property; omega)) =
            BlincsSpec.wotsChainWalk (bytesToList p) l pos c (init c) 0 3 ∧
          u64ToUInt64 (s.2.1.val[i]'(by have h : s.2.1.val.length = 23 := s.2.1.property; omega)) =
            UInt64.ofNat (BlincsSpec.tWotsChain l pos c 3)) ∧
        (∀ m (hm : m < 5), let c := (b2.val[7 + m]'(by have h : b2.val.length = 12 := b2.property; omega)).val
          bytesToList (s.1.val[6 + m]'(by have h : s.1.val.length = 23 := s.1.property; omega)) =
            BlincsSpec.wotsChainWalk (bytesToList p) l pos c (init c) 2 1 ∧
          u64ToUInt64 (s.2.1.val[6 + m]'(by have h : s.2.1.val.length = 23 := s.2.1.property; omega)) =
            UInt64.ofNat (BlincsSpec.tWotsChain l pos c 3)) ∧
        (∀ t (ht : t < s.2.2.val), let c := (b1.val[2 + t]'(by have h : b1.val.length = 14 := b1.property; omega)).val
          bytesToList (s.1.val[11 + t]'(by have h : s.1.val.length = 23 := s.1.property; omega)) = init c ∧
          u64ToUInt64 (s.2.1.val[11 + t]'(by have h : s.2.1.val.length = 23 := s.2.1.property; omega)) =
            UInt64.ofNat (BlincsSpec.tWotsChain l pos c 3)))
      (measure := fun s => 12 - s.2.2.val)
    · intro ⟨wc_, wct, n⟩ ⟨hn, h4, h2, h1⟩; dsimp only at hn h4 h2 h1; unfold verified_path.wots_wave4_loop2.body
      by_cases hlt : n < 12#usize
      · simp only [hlt, ↓reduceIte]; have hnv : n.val < 12 := hlt
        step as ⟨idx_b, hidx_b⟩; step as ⟨c, hc⟩; step as ⟨cu, hcu⟩
        have hcu_v : cu.val = c.val := by rw [hcu]; exact u8_cast_usize_val c
        have hc_lt : c.val < 64 := by rw [hc]; exact hb1_lt idx_b.val (by omega)
        step as ⟨a, ha⟩; step as ⟨slot, hslot⟩; step as ⟨wc2', hwc2'⟩
        step as ⟨c2, hc2⟩
        step with rust_t_wots_chain_eq layer posu c2 3#u8 l pos hlay hpos (by rw [hc2]; exact hb1_lt idx_b.val (by omega)) (by decide) as ⟨ct, hct⟩
        step as ⟨wct3, hwct3⟩; step as ⟨n1, hn1⟩
        refine ⟨⟨by omega, ?_, ?_, ?_⟩, by omega⟩
        · intro i hi; exact ⟨by rw [hwc2', array_set_get_ne _ _ _ _ _ (by omega)]; exact (h4 i hi).1,
                             by rw [hwct3, array_set_get_ne _ _ _ _ _ (by omega)]; exact (h4 i hi).2⟩
        · intro m hm; exact ⟨by rw [hwc2', array_set_get_ne _ _ _ _ _ (by omega)]; exact (h2 m hm).1,
                             by rw [hwct3, array_set_get_ne _ _ _ _ _ (by omega)]; exact (h2 m hm).2⟩
        · intro t ht; by_cases htn : t = n.val
          · subst htn; have heq : 11 + n.val = slot.val := by omega
            have hidx_e : idx_b.val = 2 + n.val := by omega
            have hcu_b1 : cu.val = (b1.val[2 + n.val]'(by have h : b1.val.length = 14 := b1.property; omega)).val :=
              hcu_v.trans (congrArg UScalar.val (hc.trans (list_get_eq_of_idx b1.val hidx_e _ _)))
            have hc2_b1 : c2.val = (b1.val[2 + n.val]'(by have h : b1.val.length = 14 := b1.property; omega)).val :=
              congrArg UScalar.val (hc2.trans (list_get_eq_of_idx b1.val hidx_e _ _))
            refine ⟨?_, ?_⟩
            · rw [hwc2', array_set_get_eq wc_ slot a _ heq, ha, list_get_eq_of_idx ends.val hcu_b1]; exact he_1hi n.val hnv
            · rw [hwct3, array_set_get_eq wct slot ct _ heq, hct, hc2_b1]
          · exact ⟨by rw [hwc2', array_set_get_ne _ _ _ _ _ (by omega)]; exact (h1 t (by omega)).1,
                   by rw [hwct3, array_set_get_ne _ _ _ _ _ (by omega)]; exact (h1 t (by omega)).2⟩
      · simp only [hlt, ↓reduceIte]; apply wp_ok; dsimp only
        have hn12 : n.val = 12 := by have : ¬ (n.val < 12) := hlt; omega
        exact ⟨h4, h2, fun t ht => h1 t (by omega)⟩
    · exact ⟨Nat.zero_le _, hwc1'_4, hwc1'_2, fun t ht => absurd ht (Nat.not_lt_zero t)⟩
  step with hl2 as ⟨wc2', wct3, hwc2'_4, hwc2'_2, hwc2'_1⟩
  step with hB.thash16_in16_x23_spec p wc2' wct3 as ⟨w_d, hw_d⟩
  apply hk w_d
  · intro i hi; rw [hw_d i (by omega), (hwc2'_4 i hi).1, (hwc2'_4 i hi).2]; exact wotsChainWalk_snoc (bytesToList p) l pos _ _ 0 3
  · intro m hm; rw [hw_d (6 + m) (by omega), (hwc2'_2 m hm).1, (hwc2'_2 m hm).2]; exact wotsChainWalk_snoc (bytesToList p) l pos _ _ 2 1
  · intro n hn; rw [hw_d (11 + n) (by omega), (hwc2'_1 n hn).1, (hwc2'_1 n hn).2]; exact wotsChainWalk_snoc (bytesToList p) l pos _ _ 3 0

private theorem array_u8_mem_iff_exists {n : Std.Usize} (a : Array Std.U8 n) (c : Nat) :
    c ∈ a.val.map u8Val ↔ ∃ (i : Nat), ∃ (hi : i < n.val), (a.val[i]'(by have h : a.val.length = n.val := a.property; omega)).val = c := by
  have hlen : a.val.length = n.val := a.property
  constructor
  · intro hm; rcases List.mem_map.mp hm with ⟨x, hxm, rfl⟩
    rcases List.mem_iff_getElem.mp hxm with ⟨i, hi, rfl⟩
    exact ⟨i, by omega, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact array_u8_mem_map a i (by omega)

private theorem scatter_wave4_spec (p_bytes : List UInt8) (l pos : Nat)
    (b4 : Array Std.U8 6#usize) (b3 : Array Std.U8 9#usize)
    (b2 : Array Std.U8 12#usize) (b1 : Array Std.U8 14#usize)
    (ends : Array (Array Std.U8 16#usize) 64#usize) (w_d : Array (Array Std.U8 16#usize) 23#usize)
    (init : Nat → List UInt8)
    (hnodup : (b4.val.map u8Val ++ b3.val.map u8Val ++ b2.val.map u8Val ++ b1.val.map u8Val).Nodup)
    (hlt64 : ∀ c ∈ b4.val.map u8Val ++ b3.val.map u8Val ++ b2.val.map u8Val ++ b1.val.map u8Val, c < 64)
    (hwd_4 : ∀ (i : Nat) (hi : i < 6), let c := (b4.val[i]'(by have h : b4.val.length = 6 := b4.property; omega)).val
      bytesToList (w_d.val[i]'(by have h : w_d.val.length = 23 := w_d.property; omega)) =
        BlincsSpec.wotsChainWalk p_bytes l pos c (init c) 0 4)
    (hwd_2 : ∀ (m : Nat) (hm : m < 5), let c := (b2.val[7 + m]'(by have h : b2.val.length = 12 := b2.property; omega)).val
      bytesToList (w_d.val[6 + m]'(by have h : w_d.val.length = 23 := w_d.property; omega)) =
        BlincsSpec.wotsChainWalk p_bytes l pos c (init c) 2 2)
    (hwd_1 : ∀ (n : Nat) (hn : n < 12), let c := (b1.val[2 + n]'(by have h : b1.val.length = 14 := b1.property; omega)).val
      bytesToList (w_d.val[11 + n]'(by have h : w_d.val.length = 23 := w_d.property; omega)) =
        BlincsSpec.wotsChainWalk p_bytes l pos c (init c) 3 1)
    (he_3 : ∀ (j : Nat) (hj : j < 9), let c := (b3.val[j]'(by have h : b3.val.length = 9 := b3.property; omega)).val
      bytesToList (ends.val[c]'(by have h : ends.val.length = 64 := ends.property; have := hlt64 c (mem_3of4 (array_u8_mem_map b3 j (by have h : b3.val.length = 9 := b3.property; omega))); omega)) =
        BlincsSpec.wotsChainWalk p_bytes l pos c (init c) 1 3)
    (he_2lo : ∀ (k : Nat) (hk : k < 7), let c := (b2.val[k]'(by have h : b2.val.length = 12 := b2.property; omega)).val
      bytesToList (ends.val[c]'(by have h : ends.val.length = 64 := ends.property; have := hlt64 c (mem_2of4 (array_u8_mem_map b2 k (by have h : b2.val.length = 12 := b2.property; omega))); omega)) =
        BlincsSpec.wotsChainWalk p_bytes l pos c (init c) 2 2)
    (he_1lo : ∀ (n : Nat) (hn : n < 2), let c := (b1.val[n]'(by have h : b1.val.length = 14 := b1.property; omega)).val
      bytesToList (ends.val[c]'(by have h : ends.val.length = 64 := ends.property; have := hlt64 c (mem_1of4 (array_u8_mem_map b1 n (by have h : b1.val.length = 14 := b1.property; omega))); omega)) =
        BlincsSpec.wotsChainWalk p_bytes l pos c (init c) 3 1)
    (he_pres : ∀ (c : Nat) (hc : c < 64), c ∉ b3.val.map u8Val → c ∉ b2.val.map u8Val →
      c ≠ (b1.val[0]'(by have h : b1.val.length = 14 := b1.property; omega)).val →
      c ≠ (b1.val[1]'(by have h : b1.val.length = 14 := b1.property; omega)).val →
      bytesToList (ends.val[c]'(by have h : ends.val.length = 64 := ends.property; omega)) = init c) :
    verified_path.scatter_wave4 ends b4 b2 b1 w_d ⦃ ends4 =>
      ∀ (c : Nat) (hc : c < 64),
        let v := if c ∈ b4.val.map u8Val then 4 else if c ∈ b3.val.map u8Val then 3
                 else if c ∈ b2.val.map u8Val then 2 else if c ∈ b1.val.map u8Val then 1 else 0
        bytesToList (ends4.val[c]'(by have h : ends4.val.length = 64 := ends4.property; omega)) =
          BlincsSpec.wotsChainWalk p_bytes l pos c (init c) (4 - v) v ⦄ := by
  have hb4_len : b4.val.length = 6 := b4.property
  have hb3_len : b3.val.length = 9 := b3.property
  have hb2_len : b2.val.length = 12 := b2.property
  have hb1_len : b1.val.length = 14 := b1.property
  have hb4_lt : ∀ (i : Nat) (hi : i < 6), (b4.val[i]'(by omega)).val < 64 :=
    fun i hi => hlt64 _ (mem_4of4 (array_u8_mem_map b4 i (by omega)))
  have hb3_lt : ∀ (j : Nat) (hj : j < 9), (b3.val[j]'(by omega)).val < 64 :=
    fun j hj => hlt64 _ (mem_3of4 (array_u8_mem_map b3 j (by omega)))
  have hb2_lt : ∀ (k : Nat) (hk : k < 12), (b2.val[k]'(by omega)).val < 64 :=
    fun k hk => hlt64 _ (mem_2of4 (array_u8_mem_map b2 k (by omega)))
  have hb1_lt : ∀ (n : Nat) (hn : n < 14), (b1.val[n]'(by omega)).val < 64 :=
    fun n hn => hlt64 _ (mem_1of4 (array_u8_mem_map b1 n (by omega)))
  have hnd_432 := (List.nodup_append.mp hnodup).1
  have hnd_43 := (List.nodup_append.mp hnd_432).1
  have hnd_b4 : (b4.val.map u8Val).Nodup := (List.nodup_append.mp hnd_43).1
  have hnd_b2 : (b2.val.map u8Val).Nodup := (List.nodup_append.mp hnd_432).2.1
  have hnd_b1 : (b1.val.map u8Val).Nodup := (List.nodup_append.mp hnodup).2.1
  have hdisj_4_2 : ∀ x ∈ b4.val.map u8Val, x ∉ b2.val.map u8Val := fun x hx4 hx2 =>
    (List.nodup_append.mp hnd_432).2.2 x (List.mem_append_left _ hx4) x hx2 rfl
  have hdisj_4_1 : ∀ x ∈ b4.val.map u8Val, x ∉ b1.val.map u8Val := fun x hx4 hx1 =>
    (List.nodup_append.mp hnodup).2.2 x (List.mem_append_left _ (List.mem_append_left _ hx4)) x hx1 rfl
  have hdisj_3_2 : ∀ x ∈ b3.val.map u8Val, x ∉ b2.val.map u8Val := fun x hx3 hx2 =>
    (List.nodup_append.mp hnd_432).2.2 x (List.mem_append_right _ hx3) x hx2 rfl
  have hdisj_3_1 : ∀ x ∈ b3.val.map u8Val, x ∉ b1.val.map u8Val := fun x hx3 hx1 =>
    (List.nodup_append.mp hnodup).2.2 x (List.mem_append_left _ (List.mem_append_right _ hx3)) x hx1 rfl
  have hdisj_2_1 : ∀ x ∈ b2.val.map u8Val, x ∉ b1.val.map u8Val := fun x hx2 hx1 =>
    (List.nodup_append.mp hnodup).2.2 x (List.mem_append_right _ hx2) x hx1 rfl
  unfold verified_path.scatter_wave4
  step with scatter_wave4_loop0_spec b4 ends w_d hb4_lt hnd_b4 as ⟨ends1, he1_4, he1_pres⟩
  step with scatter_wave4_loop1_spec b2 ends1 w_d hb2_lt hnd_b2 as ⟨ends2, he2_2, he2_pres⟩
  step with scatter_wave4_loop2_spec b1 ends2 w_d hb1_lt hnd_b1 as ⟨ends3, he3_1, he3_pres⟩
  rename_i c hc
  by_cases hc4 : c ∈ b4.val.map u8Val
  · simp only [hc4, ↓reduceIte]
    rcases (array_u8_mem_iff_exists b4 c).mp hc4 with ⟨i, hi, rfl⟩; change i < 6 at hi
    have hm4 := array_u8_mem_map b4 i (by omega)
    have hne_1 : ∀ n (hn : n < 12), (b4.val[i]'(by omega)).val ≠ (b1.val[2 + n]'(by omega)).val := fun n hn heq =>
      hdisj_4_1 _ hm4 (heq ▸ array_u8_mem_map b1 (2 + n) (by omega))
    have hne_2 : ∀ m (hm : m < 5), (b4.val[i]'(by omega)).val ≠ (b2.val[7 + m]'(by omega)).val := fun m hm heq =>
      hdisj_4_2 _ hm4 (heq ▸ array_u8_mem_map b2 (7 + m) (by omega))
    rw [he3_pres _ (hb4_lt i hi) hne_1, he2_pres _ (hb4_lt i hi) hne_2, he1_4 i hi]
    exact hwd_4 i hi
  · simp only [hc4, ↓reduceIte]
    by_cases hc3 : c ∈ b3.val.map u8Val
    · simp only [hc3, ↓reduceIte]
      rcases (array_u8_mem_iff_exists b3 c).mp hc3 with ⟨j, hj, rfl⟩; change j < 9 at hj
      have hm3 := array_u8_mem_map b3 j (by omega)
      have hne_1 : ∀ n (hn : n < 12), (b3.val[j]'(by omega)).val ≠ (b1.val[2 + n]'(by omega)).val := fun n hn heq =>
        hdisj_3_1 _ hm3 (heq ▸ array_u8_mem_map b1 (2 + n) (by omega))
      have hne_2 : ∀ m (hm : m < 5), (b3.val[j]'(by omega)).val ≠ (b2.val[7 + m]'(by omega)).val := fun m hm heq =>
        hdisj_3_2 _ hm3 (heq ▸ array_u8_mem_map b2 (7 + m) (by omega))
      rw [he3_pres _ (hb3_lt j hj) hne_1, he2_pres _ (hb3_lt j hj) hne_2, he1_pres _ (hb3_lt j hj) hc4]
      exact he_3 j hj
    · simp only [hc3, ↓reduceIte]
      by_cases hc2 : c ∈ b2.val.map u8Val
      · simp only [hc2, ↓reduceIte]
        rcases (array_u8_mem_iff_exists b2 c).mp hc2 with ⟨k, hk, rfl⟩; change k < 12 at hk
        have hm2 := array_u8_mem_map b2 k (by omega)
        have hne_1 : ∀ n (hn : n < 12), (b2.val[k]'(by omega)).val ≠ (b1.val[2 + n]'(by omega)).val := fun n hn heq =>
          hdisj_2_1 _ hm2 (heq ▸ array_u8_mem_map b1 (2 + n) (by omega))
        by_cases hk7 : k < 7
        · have hne_2 : ∀ m (hm : m < 5), (b2.val[k]'(by omega)).val ≠ (b2.val[7 + m]'(by omega)).val := fun m hm =>
            array_u8_nodup_ne b2 hnd_b2 k (7 + m) (by omega) (by omega) (by omega)
          rw [he3_pres _ (hb2_lt k hk) hne_1, he2_pres _ (hb2_lt k hk) hne_2, he1_pres _ (hb2_lt k hk) hc4]
          exact he_2lo k hk7
        · have hm : k - 7 < 5 := by omega
          have hk_eq : k = 7 + (k - 7) := by omega
          have hc_eq : (b2.val[k]'(by omega)).val = (b2.val[7 + (k - 7)]'(by omega)).val :=
            congrArg UScalar.val (list_get_eq_of_idx b2.val hk_eq _ _)
          rw [he3_pres _ (hb2_lt k hk) hne_1,
              list_get_eq_of_idx ends2.val hc_eq _ (by have h : ends2.val.length = 64 := ends2.property; have := hb2_lt (7 + (k - 7)) (by omega); omega),
              he2_2 (k - 7) hm]
          have hgoal := hwd_2 (k - 7) hm; dsimp only at hgoal; rw [hc_eq]; exact hgoal
      · simp only [hc2, ↓reduceIte]
        by_cases hc1 : c ∈ b1.val.map u8Val
        · simp only [hc1, ↓reduceIte]
          rcases (array_u8_mem_iff_exists b1 c).mp hc1 with ⟨n, hn, rfl⟩; change n < 14 at hn
          by_cases hn2 : n < 2
          · have hne_1 : ∀ t (ht : t < 12), (b1.val[n]'(by omega)).val ≠ (b1.val[2 + t]'(by omega)).val := fun t ht =>
              array_u8_nodup_ne b1 hnd_b1 n (2 + t) (by omega) (by omega) (by omega)
            have hne_2 : ∀ m (hm : m < 5), (b1.val[n]'(by omega)).val ≠ (b2.val[7 + m]'(by omega)).val := fun m hm heq =>
              hdisj_2_1 _ (array_u8_mem_map b2 (7 + m) (by omega)) (heq ▸ array_u8_mem_map b1 n (by omega))
            rw [he3_pres _ (hb1_lt n hn) hne_1, he2_pres _ (hb1_lt n hn) hne_2, he1_pres _ (hb1_lt n hn) hc4]
            exact he_1lo n hn2
          · have ht : n - 2 < 12 := by omega
            have hn_eq : n = 2 + (n - 2) := by omega
            have hc_eq : (b1.val[n]'(by omega)).val = (b1.val[2 + (n - 2)]'(by omega)).val :=
              congrArg UScalar.val (list_get_eq_of_idx b1.val hn_eq _ _)
            rw [list_get_eq_of_idx ends3.val hc_eq _ (by have h : ends3.val.length = 64 := ends3.property; have := hb1_lt (2 + (n - 2)) (by omega); omega),
                he3_1 (n - 2) ht]
            have hgoal := hwd_1 (n - 2) ht; dsimp only at hgoal; rw [hc_eq]; exact hgoal
        · simp only [hc1, ↓reduceIte]
          have hne_1 : ∀ n (hn : n < 12), c ≠ (b1.val[2 + n]'(by omega)).val := fun n hn heq =>
            hc1 (heq ▸ array_u8_mem_map b1 (2 + n) (by omega))
          have hne_2 : ∀ m (hm : m < 5), c ≠ (b2.val[7 + m]'(by omega)).val := fun m hm heq =>
            hc2 (heq ▸ array_u8_mem_map b2 (7 + m) (by omega))
          rw [he3_pres c hc hne_1, he2_pres c hc hne_2, he1_pres c hc hc4]
          exact he_pres c hc hc3 hc2 (fun heq => hc1 (heq ▸ array_u8_mem_map b1 0 (by omega))) (fun heq => hc1 (heq ▸ array_u8_mem_map b1 1 (by omega)))

private theorem wots_wave4_spec {T : Type _} (B : backend.VerifyBackend T)
    (hB : VerifyBackendSound B) (p : Array Std.U8 32#usize) (layer : Std.U8) (posu : Std.U64)
    (l pos : Nat) (hlay : layer.val = l ∧ l < 4) (hpos : posu.val = pos ∧ pos < 2 ^ 46)
    (b4 : Array Std.U8 6#usize) (b3 : Array Std.U8 9#usize)
    (b2 : Array Std.U8 12#usize) (b1 : Array Std.U8 14#usize)
    (ends : Array (Array Std.U8 16#usize) 64#usize) (w_c : Array (Array Std.U8 16#usize) 22#usize)
    (init : Nat → List UInt8)
    (hnodup : (b4.val.map u8Val ++ b3.val.map u8Val ++ b2.val.map u8Val ++ b1.val.map u8Val).Nodup)
    (hlt64 : ∀ c ∈ b4.val.map u8Val ++ b3.val.map u8Val ++ b2.val.map u8Val ++ b1.val.map u8Val, c < 64)
    (hwc_4 : ∀ i (hi : i < 6), let c := (b4.val[i]'(by have h : b4.val.length = 6 := b4.property; omega)).val
      bytesToList (w_c.val[i]'(by have h : w_c.val.length = 22 := w_c.property; omega)) =
        BlincsSpec.wotsChainWalk (bytesToList p) l pos c (init c) 0 3)
    (he_3 : ∀ j (hj : j < 9), let c := (b3.val[j]'(by have h : b3.val.length = 9 := b3.property; omega)).val
      bytesToList (ends.val[c]'(by have h : ends.val.length = 64 := ends.property; have := hlt64 c (mem_3of4 (array_u8_mem_map b3 j (by have h : b3.val.length = 9 := b3.property; omega))); omega)) =
        BlincsSpec.wotsChainWalk (bytesToList p) l pos c (init c) 1 3)
    (he_2lo : ∀ k (hk : k < 7), let c := (b2.val[k]'(by have h : b2.val.length = 12 := b2.property; omega)).val
      bytesToList (ends.val[c]'(by have h : ends.val.length = 64 := ends.property; have := hlt64 c (mem_2of4 (array_u8_mem_map b2 k (by have h : b2.val.length = 12 := b2.property; omega))); omega)) =
        BlincsSpec.wotsChainWalk (bytesToList p) l pos c (init c) 2 2)
    (he_2hi : ∀ m (hm : m < 5), let c := (b2.val[7 + m]'(by have h : b2.val.length = 12 := b2.property; omega)).val
      bytesToList (ends.val[c]'(by have h : ends.val.length = 64 := ends.property; have := hlt64 c (mem_2of4 (array_u8_mem_map b2 (7 + m) (by have h : b2.val.length = 12 := b2.property; omega))); omega)) =
        BlincsSpec.wotsChainWalk (bytesToList p) l pos c (init c) 2 1)
    (he_1lo : ∀ n (hn : n < 2), let c := (b1.val[n]'(by have h : b1.val.length = 14 := b1.property; omega)).val
      bytesToList (ends.val[c]'(by have h : ends.val.length = 64 := ends.property; have := hlt64 c (mem_1of4 (array_u8_mem_map b1 n (by have h : b1.val.length = 14 := b1.property; omega))); omega)) =
        BlincsSpec.wotsChainWalk (bytesToList p) l pos c (init c) 3 1)
    (he_pres : ∀ c (hc : c < 64), c ∉ b3.val.map u8Val → c ∉ b2.val.map u8Val →
      c ≠ (b1.val[0]'(by have h : b1.val.length = 14 := b1.property; omega)).val →
      c ≠ (b1.val[1]'(by have h : b1.val.length = 14 := b1.property; omega)).val →
      bytesToList (ends.val[c]'(by have h : ends.val.length = 64 := ends.property; omega)) = init c) :
    verified_path.wots_wave4 B p layer posu b4 b2 b1 ends w_c ⦃ ends4 =>
      ∀ c (hc : c < 64),
        let v := if c ∈ b4.val.map u8Val then 4 else if c ∈ b3.val.map u8Val then 3
                 else if c ∈ b2.val.map u8Val then 2 else if c ∈ b1.val.map u8Val then 1 else 0
        bytesToList (ends4.val[c]'(by have h : ends4.val.length = 64 := ends4.property; omega)) =
          BlincsSpec.wotsChainWalk (bytesToList p) l pos c (init c) (4 - v) v ⦄ := by
  have hb4_lt : ∀ i (hi : i < 6), (b4.val[i]'(by have h : b4.val.length = 6 := b4.property; omega)).val < 64 :=
    fun i hi => hlt64 _ (mem_4of4 (array_u8_mem_map b4 i (by have h : b4.val.length = 6 := b4.property; omega)))
  have hb2_lt : ∀ k (hk : k < 12), (b2.val[k]'(by have h : b2.val.length = 12 := b2.property; omega)).val < 64 :=
    fun k hk => hlt64 _ (mem_2of4 (array_u8_mem_map b2 k (by have h : b2.val.length = 12 := b2.property; omega)))
  have hb1_lt : ∀ n (hn : n < 14), (b1.val[n]'(by have h : b1.val.length = 14 := b1.property; omega)).val < 64 :=
    fun n hn => hlt64 _ (mem_1of4 (array_u8_mem_map b1 n (by have h : b1.val.length = 14 := b1.property; omega)))
  have hnd_b1 : (b1.val.map u8Val).Nodup := (List.nodup_append.mp hnodup).2.1
  have hdisj_3_1 : ∀ x ∈ b3.val.map u8Val, x ∉ b1.val.map u8Val := fun x hx3 hx1 =>
    (List.nodup_append.mp hnodup).2.2 x (List.mem_append_left _ (List.mem_append_right _ hx3)) x hx1 rfl
  have hdisj_2_1 : ∀ x ∈ b2.val.map u8Val, x ∉ b1.val.map u8Val := fun x hx2 hx1 =>
    (List.nodup_append.mp hnodup).2.2 x (List.mem_append_right _ hx2) x hx1 rfl
  have he_1hi : ∀ n (hn : n < 12), let c := (b1.val[2 + n]'(by have h : b1.val.length = 14 := b1.property; omega)).val
      bytesToList (ends.val[c]'(by have h : ends.val.length = 64 := ends.property; have := hb1_lt (2 + n) (by omega); omega)) = init c := by
    intro n hn; dsimp only
    have hm1 := array_u8_mem_map b1 (2 + n) (by have h : b1.val.length = 14 := b1.property; omega)
    exact he_pres _ (hb1_lt (2 + n) (by omega)) (fun h3 => hdisj_3_1 _ h3 hm1) (fun h2 => hdisj_2_1 _ h2 hm1)
      (array_u8_nodup_ne b1 hnd_b1 (2 + n) 0 (by have h : b1.val.length = 14 := b1.property; omega) (by have h : b1.val.length = 14 := b1.property; omega) (by omega))
      (array_u8_nodup_ne b1 hnd_b1 (2 + n) 1 (by have h : b1.val.length = 14 := b1.property; omega) (by have h : b1.val.length = 14 := b1.property; omega) (by omega))
  unfold verified_path.wots_wave4
  apply wots_wave4_prep B hB p layer posu l pos hlay hpos b4 b2 b1 ends w_c init hb4_lt hb2_lt hb1_lt hwc_4 he_2hi he_1hi
  intro w_d hwd_4 hwd_2 hwd_1
  exact scatter_wave4_spec (bytesToList p) l pos b4 b3 b2 b1 ends w_d init hnodup hlt64 hwd_4 hwd_2 hwd_1 he_3 he_2lo he_1lo he_pres

theorem rust_wots_verify_pk_with_spec {T : Type _} (B : backend.VerifyBackend T)
    (hB : VerifyBackendSound B) (p : Array Std.U8 32#usize) (digest : Array Std.U8 16#usize)
    (sig : Slice Std.U8) (sig_off : Std.Usize) (layer : Std.U8) (pos : Std.U64)
    (hsig : sig_off.val + 1024 ≤ sig.val.length) (hl : layer.val < 4) (hpos : pos.val < 2 ^ 46) :
    verified_path.wots_verify_pk_with B p digest sig sig_off layer pos ⦃ out =>
      bytesToList out = BlincsSpec.wotsVerifyPKSpec (bytesToList p) (bytesToList digest) (sliceToList sig) sig_off.val layer.val pos.val ⦄ := by
  unfold verified_path.wots_verify_pk_with BlincsSpec.wotsVerifyPKSpec
  have hmax := usize_max_ge; have hsig_max : sig.val.length ≤ Std.Usize.max := sig.property
  have hWLL : shape.WOTS_LAYER_LEN ⦃ x => x.val = 1024 ⦄ := by
    unfold shape.WOTS_LAYER_LEN shape.WOTS_LEN shape.N
    step as ⟨x, hx⟩; omega
  step with hWLL as ⟨wll, hwll⟩
  step as ⟨wend, hwend⟩
  step as ⟨wots_sig, hwots_sig⟩
  have hws_len : wots_sig.val.length = 1024 := by rw [hwots_sig]; simp [List.slice]; omega
  have hload : verified_path.wots_verify_pk_with_loop wots_sig
      (Array.repeat 64#usize (Array.repeat 16#usize 0#u8)) 0#usize ⦃ ends1 =>
        ∀ c (hc : c < 64), bytesToList (ends1.val[c]'(by have h : ends1.val.length = 64 := ends1.property; omega)) =
          ((sliceToList sig).drop (sig_off.val + c * 16)).take 16 ⦄ := by
    unfold verified_path.wots_verify_pk_with_loop
    apply loop.spec_decr_nat
      (inv := fun s => ∃ (hc : s.2.val ≤ 64), ∀ t (ht : t < s.2.val),
        bytesToList (s.1.val[t]'(by have h : s.1.val.length = 64 := s.1.property; omega)) =
          ((sliceToList sig).drop (sig_off.val + t * 16)).take 16)
      (measure := fun s => 64 - s.2.val)
    · intro ⟨e, c⟩ ⟨hc, hinv⟩; dsimp only at hc hinv; unfold verified_path.wots_verify_pk_with_loop.body
      have hwl : shape.WOTS_LEN = 64#usize := by unfold shape.WOTS_LEN; rfl
      have hN : shape.N = 16#usize := by unfold shape.N; rfl
      rw [hwl, hN]
      by_cases hlt : c < 64#usize
      · simp only [hlt, ↓reduceIte]; have hcv : c.val < 64 := hlt
        step as ⟨i, hi⟩
        step with rust_read_node16_spec wots_sig i (by omega) as ⟨a, ha⟩
        step as ⟨e1, he1⟩; step as ⟨c1, hc1⟩
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro t ht; by_cases htc : t = c.val
        · subst htc; rw [he1, array_set_get_self, ha, hi]
          exact sliceToList_slice_drop_take sig wots_sig sig_off.val 1024 (c.val * 16)
            (by rw [hwots_sig]; congr 1; omega) hsig (by omega)
        · rw [he1, array_set_get_ne _ _ _ _ _ (by omega)]; exact hinv t (by omega)
      · simp only [hlt, ↓reduceIte]; apply wp_ok; dsimp only
        have hc64 : c.val = 64 := by have : ¬ (c.val < 64) := hlt; omega
        exact fun t ht => hinv t (by omega)
    · exact ⟨Nat.zero_le _, fun t ht => absurd ht (Nat.not_lt_zero t)⟩
  step with hload as ⟨ends1, hends1⟩
  step with BlincsCodingProof.rust_wots_mt_buckets_spec digest as ⟨b4, b3, b2, b1, hb⟩
  rcases hb with ⟨hb4_eq, hb3_eq, hb2_eq, hb1_eq, hnd_s, hlt_s⟩
  have hnd : (b4.val.map u8Val ++ b3.val.map u8Val ++ b2.val.map u8Val ++ b1.val.map u8Val).Nodup := by
    change (b4.val.map (fun b => b.val) ++ b3.val.map (fun b => b.val) ++ b2.val.map (fun b => b.val) ++ b1.val.map (fun b => b.val)).Nodup
    rw [hb4_eq, hb3_eq, hb2_eq, hb1_eq]; exact hnd_s
  have hlt64 : ∀ c ∈ b4.val.map u8Val ++ b3.val.map u8Val ++ b2.val.map u8Val ++ b1.val.map u8Val, c < 64 := by
    intro c hc; change c ∈ b4.val.map (fun b => b.val) ++ b3.val.map (fun b => b.val) ++ b2.val.map (fun b => b.val) ++ b1.val.map (fun b => b.val) at hc
    rw [hb4_eq, hb3_eq, hb2_eq, hb1_eq] at hc; exact hlt_s c hc
  let init : Nat → List UInt8 := fun c => ((sliceToList sig).drop (sig_off.val + c * 16)).take 16
  step with wots_wave12_spec B hB p layer pos layer.val pos.val ⟨rfl, hl⟩ ⟨rfl, hpos⟩ b4 b3 b2 b1 ends1 init hends1 hnd hlt64
    as ⟨w_a, ends11, h12⟩
  rcases h12 with ⟨hwa_4, hwa_3, he11_2, he11_1, he11_pres⟩
  step with wots_wave3_spec B hB p layer pos layer.val pos.val ⟨rfl, hl⟩ ⟨rfl, hpos⟩ b4 b3 b2 b1 ends11 w_a init hnd hlt64 hwa_4 hwa_3 he11_2 he11_1 he11_pres
    as ⟨w_c, ends2, _wa1, h3⟩
  rcases h3 with ⟨hwc_4, he2_3, he2_2lo, he2_2hi, he2_1lo, he2_pres⟩
  step with wots_wave4_spec B hB p layer pos layer.val pos.val ⟨rfl, hl⟩ ⟨rfl, hpos⟩ b4 b3 b2 b1 ends2 w_c init hnd hlt64 hwc_4 he2_3 he2_2lo he2_2hi he2_1lo he2_pres
    as ⟨ends3, hends3⟩
  step with rust_quadfold64_with_spec B hB p layer pos hl hpos ends3 as ⟨out, hout⟩
  rw [hout]
  have hfn : ∀ c (hc : c < 64), bytesToList (ends3.val[c]'(by have h : ends3.val.length = 64 := ends3.property; omega)) =
      BlincsSpec.wotsChainWalk (bytesToList p) layer.val pos.val c (init c) (4 - BlincsSpec.wotsDigitsSpec (bytesToList digest) c) (BlincsSpec.wotsDigitsSpec (bytesToList digest) c) := by
    intro c hc
    have hdig : BlincsSpec.wotsDigitsSpec (bytesToList digest) c =
        (if c ∈ b4.val.map u8Val then 4 else if c ∈ b3.val.map u8Val then 3
         else if c ∈ b2.val.map u8Val then 2 else if c ∈ b1.val.map u8Val then 1 else 0) := by
      unfold BlincsSpec.wotsDigitsSpec
      generalize hwb : BlincsSpec.wotsBucketsSpec (bytesToList digest) = wb
      rcases wb with ⟨s4, s3, s2, s1⟩
      dsimp only
      rw [hwb] at hb4_eq hb3_eq hb2_eq hb1_eq
      dsimp only at hb4_eq hb3_eq hb2_eq hb1_eq
      change (if c ∈ s4 then 4 else if c ∈ s3 then 3 else if c ∈ s2 then 2 else if c ∈ s1 then 1 else 0) =
        (if c ∈ b4.val.map (fun b => b.val) then 4 else if c ∈ b3.val.map (fun b => b.val) then 3
         else if c ∈ b2.val.map (fun b => b.val) then 2 else if c ∈ b1.val.map (fun b => b.val) then 1 else 0)
      rw [hb4_eq, hb3_eq, hb2_eq, hb1_eq]
    rw [hdig]; exact hends3 c hc
  have hcongr : ∀ (f g : Nat → List UInt8), (∀ c, c < 64 → f c = g c) →
      BlincsSpec.quadFold64Spec (bytesToList p) layer.val pos.val f =
      BlincsSpec.quadFold64Spec (bytesToList p) layer.val pos.val g := by
    intro f g hfg; unfold BlincsSpec.quadFold64Spec; dsimp only
    have hq : ∀ q, q < 16 → f (4 * q) ++ f (4 * q + 1) ++ f (4 * q + 2) ++ f (4 * q + 3) =
        g (4 * q) ++ g (4 * q + 1) ++ g (4 * q + 2) ++ g (4 * q + 3) := fun q hq => by
      rw [hfg (4 * q) (by omega), hfg (4 * q + 1) (by omega), hfg (4 * q + 2) (by omega), hfg (4 * q + 3) (by omega)]
    rw [hq 0 (by decide), hq 1 (by decide), hq 2 (by decide), hq 3 (by decide),
        hq 4 (by decide), hq 5 (by decide), hq 6 (by decide), hq 7 (by decide),
        hq 8 (by decide), hq 9 (by decide), hq 10 (by decide), hq 11 (by decide),
        hq 12 (by decide), hq 13 (by decide), hq 14 (by decide), hq 15 (by decide)]
  apply hcongr; intro c hc; simp only [hc, ↓reduceDIte]; exact hfn c hc

-- ========================================================================== --
-- 4. End-to-End Hypertree Reconstruction & Top-Level `VerifyingKey.verify`   --
-- ========================================================================== --

private def sumHeightsPrefix (s : shape.Shape) (l : Nat) : Nat :=
  (if 0 < l then (s.heights.val[0]'(by rw [s.heights.property]; decide)).val else 0) +
  (if 1 < l then (s.heights.val[1]'(by rw [s.heights.property]; decide)).val else 0) +
  (if 2 < l then (s.heights.val[2]'(by rw [s.heights.property]; decide)).val else 0) +
  (if 3 < l then (s.heights.val[3]'(by rw [s.heights.property]; decide)).val else 0)

private theorem sumHeightsPrefix_step (s : shape.Shape) (l : Nat) (hl : l < 4) :
    sumHeightsPrefix s (l + 1) =
      sumHeightsPrefix s l + (s.heights.val[l]'(by rw [s.heights.property]; exact hl)).val := by
  unfold sumHeightsPrefix
  rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl <;> simp

private theorem sumHeightsPrefix_mono (s : shape.Shape) (a b : Nat) (h : a ≤ b) :
    sumHeightsPrefix s a ≤ sumHeightsPrefix s b := by
  unfold sumHeightsPrefix
  have h0 : (if 0 < a then (s.heights.val[0]'(by rw [s.heights.property]; decide)).val else 0) ≤
            (if 0 < b then (s.heights.val[0]'(by rw [s.heights.property]; decide)).val else 0) := by split <;> split <;> omega
  have h1 : (if 1 < a then (s.heights.val[1]'(by rw [s.heights.property]; decide)).val else 0) ≤
            (if 1 < b then (s.heights.val[1]'(by rw [s.heights.property]; decide)).val else 0) := by split <;> split <;> omega
  have h2 : (if 2 < a then (s.heights.val[2]'(by rw [s.heights.property]; decide)).val else 0) ≤
            (if 2 < b then (s.heights.val[2]'(by rw [s.heights.property]; decide)).val else 0) := by split <;> split <;> omega
  have h3 : (if 3 < a then (s.heights.val[3]'(by rw [s.heights.property]; decide)).val else 0) ≤
            (if 3 < b then (s.heights.val[3]'(by rw [s.heights.property]; decide)).val else 0) := by split <;> split <;> omega
  omega

private theorem u64_shl_one_val (k : Std.U8) (hk : k.val < 64) :
    (1#u64 <<< k) ⦃ r => r.val = 2 ^ k.val ⦄ := by
  step as ⟨r, _, hr_bv⟩
  have h := congrArg BitVec.toNat hr_bv
  change r.val = (U64.bv 1#u64 <<< k.val).toNat at h
  rw [h, BitVec.toNat_shiftLeft, show (U64.bv 1#u64).toNat = 1 by rfl, Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hk)

private theorem u64_and_mask_val (x : Std.U64) (m : Std.U64) (k : Nat) (hm : m.val = 2 ^ k - 1) :
    (x &&& m).val = x.val % 2 ^ k := by
  change (x.bv &&& m.bv).toNat = x.val % 2 ^ k
  rw [BitVec.toNat_and, show x.bv.toNat = x.val from rfl, show m.bv.toNat = m.val from rfl, hm]
  exact Nat.and_two_pow_sub_one_eq_mod x.val k

private theorem u64_shr_val (x : Std.U64) (k : Std.U8) (hk : k.val < 64) :
    (x >>> k) ⦃ r => r.val = x.val / 2 ^ k.val ⦄ := by
  step as ⟨r, hr_nat, _⟩
  rw [hr_nat]; exact Nat.shiftRight_eq_div_pow x.val k.val

private theorem u64_shl_mul_val (x : Std.U64) (k : Std.U8) (hk : k.val < 64)
    (hlt : x.val * 2 ^ k.val < 2 ^ 64) :
    (x <<< k) ⦃ r => r.val = x.val * 2 ^ k.val ⦄ := by
  step as ⟨r, _, hr_bv⟩
  have h := congrArg BitVec.toNat hr_bv
  change r.val = (x.bv <<< k.val).toNat at h
  rw [h, BitVec.toNat_shiftLeft, show x.bv.toNat = x.val from rfl, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hlt]

private theorem climbLayers_step (hdr : BlincsSpec.ParsedHeaderSpec) (sig : List UInt8)
    (l : Nat) (cur : List UInt8) (rem off : Nat) (hlt : l < hdr.shape.d) :
    BlincsSpec.reconstructRootSpec.climbLayers hdr sig l cur rem off =
      let hl := hdr.shape.heights.getD l 0
      let leaf := rem % (2 ^ hl)
      let tree := rem / (2 ^ hl)
      let pos := tree * (2 ^ hl) + leaf
      let wpk := BlincsSpec.wotsVerifyPKSpec hdr.p cur sig off l pos
      let rootL := BlincsSpec.walkHtPathSpec hdr.p wpk sig (off + 1024) l tree hl leaf
      BlincsSpec.reconstructRootSpec.climbLayers hdr sig (l + 1) rootL tree (off + 1024 + hl * 16) := by
  rw [BlincsSpec.reconstructRootSpec.climbLayers.eq_def]
  have hge : ¬ (l ≥ hdr.shape.d) := Nat.not_le.mpr hlt
  simp only [hge, ↓reduceIte]

private theorem climbLayers_done (hdr : BlincsSpec.ParsedHeaderSpec) (sig : List UInt8)
    (l : Nat) (cur : List UInt8) (rem off : Nat) (hge : l ≥ hdr.shape.d) :
    BlincsSpec.reconstructRootSpec.climbLayers hdr sig l cur rem off = cur := by
  rw [BlincsSpec.reconstructRootSpec.climbLayers.eq_def]
  simp only [hge, ↓reduceIte]

theorem rust_reconstruct_root_from_x_with_spec {T : Type _} (B : backend.VerifyBackend T)
    (hB : VerifyBackendSound B) (hdr : verified_path.ParsedHeader) (x : Array Std.U8 32#usize)
    (sig : Slice Std.U8) (hvalid : BlincsShapeProof.ParsedHeaderValid hdr)
    (hsig_len : sig.val.length = (BlincsShapeProof.shapeToSpec hdr.shape).sigLen) :
    verified_path.reconstruct_root_from_x_with B hdr x sig ⦃ root =>
      bytesToList root = BlincsSpec.reconstructRootSpec
        (BlincsShapeProof.parsedHeaderToSpec hdr) (bytesToList x) (sliceToList sig) ⦄ := by
  have hsv := hvalid
  have ⟨hd1, hd4, htot8, htot46, hslots, htot_eq⟩ := hsv
  have hmax := usize_max_ge
  have hsig_def : sig.val.length = (BlincsShapeProof.shapeToSpec hdr.shape).headerLen + 2288 +
      hdr.shape.d.val * 1024 + hdr.shape.total_height.val * 16 := by
    rw [hsig_len]; unfold BlincsSpec.ShapeSpec.sigLen BlincsShapeProof.shapeToSpec; simp
  have hsig_le : sig.val.length ≤ 7200 := by
    rw [hsig_def]; unfold BlincsSpec.ShapeSpec.headerLen; omega
  have hsum_d : sumHeightsPrefix hdr.shape hdr.shape.d.val = hdr.shape.total_height.val := htot_eq.symm
  unfold verified_path.reconstruct_root_from_x_with BlincsSpec.reconstructRootSpec
  step with BlincsCodingProof.rust_parse_selector_spec x hdr.shape hsv as ⟨xs, j, hxs_eq, hj_eq, hj_lt46, hxs_lt⟩
  have hoff0 : shape.BASE_HEADER_LEN.val = (BlincsShapeProof.shapeToSpec hdr.shape).headerLen := by
    unfold shape.BASE_HEADER_LEN BlincsSpec.ShapeSpec.headerLen; rfl
  step with rust_verify_fors_with_spec B hB hdr.p j xs sig shape.BASE_HEADER_LEN hj_lt46 hxs_lt (by omega) as ⟨cur0, hcur0⟩
  have hfl : shape.FORS_SECTION_LEN ⦃ x => x.val = 2288 ⦄ := by
    unfold shape.FORS_SECTION_LEN shape.FORS_A shape.FORS_K shape.N; step*
  have hN : shape.N.val = 16 := by unfold shape.N; rfl
  step with hfl as ⟨i_2288, hi2288⟩; step as ⟨off1, hoff1⟩
  step with BlincsShapeProof.rust_shape_layers_spec hdr.shape hsv as ⟨layers, hlayers⟩
  have hcur0_spec : bytesToList cur0 = BlincsSpec.forsVerifyPKSpec (bytesToList hdr.p)
      (BlincsSpec.parseSelectorSpec (bytesToList x) (BlincsShapeProof.shapeToSpec hdr.shape)).2
      (BlincsSpec.parseSelectorSpec (bytesToList x) (BlincsShapeProof.shapeToSpec hdr.shape)).1
      (sliceToList sig) (BlincsShapeProof.shapeToSpec hdr.shape).headerLen := by
    rw [hcur0, hoff0, hj_eq]
    have hxs' : List.map (fun w : Std.U16 => w.val) xs.val =
        (BlincsSpec.parseSelectorSpec (bytesToList x) (BlincsShapeProof.shapeToSpec hdr.shape)).1 := hxs_eq
    exact congrArg (fun xs' => BlincsSpec.forsVerifyPKSpec (bytesToList hdr.p) _ xs' _ _) hxs'
  let hdrSpec := BlincsShapeProof.parsedHeaderToSpec hdr
  let target := BlincsSpec.reconstructRootSpec.climbLayers hdrSpec (sliceToList sig) 0
    (bytesToList cur0) j.val ((BlincsShapeProof.shapeToSpec hdr.shape).headerLen + 2288)
  have hloop : verified_path.reconstruct_root_from_x_with_loop B hdr.shape hdr.p sig off1 cur0 j layers 0#usize ⦃ root =>
      bytesToList root = target ⦄ := by
    unfold verified_path.reconstruct_root_from_x_with_loop
    apply loop.spec_decr_nat
      (inv := fun s => ∃ (hl_le : s.2.2.2.val ≤ hdr.shape.d.val),
        s.2.2.1.val < 2 ^ 46 ∧
        s.1.val = (BlincsShapeProof.shapeToSpec hdr.shape).headerLen + 2288 +
          s.2.2.2.val * 1024 + sumHeightsPrefix hdr.shape s.2.2.2.val * 16 ∧
        BlincsSpec.reconstructRootSpec.climbLayers hdrSpec (sliceToList sig) s.2.2.2.val
          (bytesToList s.2.1) s.2.2.1.val s.1.val = target)
      (measure := fun s => hdr.shape.d.val - s.2.2.2.val)
    · intro ⟨off, cur, rem, l⟩ ⟨hl_le, hrem_lt, hoff_eq, hclimb⟩
      dsimp only at hl_le hrem_lt hoff_eq hclimb
      unfold verified_path.reconstruct_root_from_x_with_loop.body
      by_cases hlt : l < layers
      · simp only [hlt, ↓reduceIte]
        have hlv : l.val < hdr.shape.d.val := by have : l.val < layers.val := hlt; omega
        have hlv4 : l.val < 4 := by omega
        step with BlincsShapeProof.rust_shape_height_spec hdr.shape hsv l hlv4 as ⟨hl, hhl_eq⟩
        have hslot_l := hslots l.val hlv4
        simp only [hlv, ↓reduceIte] at hslot_l
        have hhl_get : (BlincsShapeProof.shapeToSpec hdr.shape).heights.getD l.val 0 =
            (hdr.shape.heights.val[l.val]'(by rw [hdr.shape.heights.property]; exact hlv4)).val := by
          unfold BlincsShapeProof.shapeToSpec
          rw [List.getD_eq_getElem _ _ (by simp [hdr.shape.heights.property]; exact hlv4), List.getElem_map]
        have hhl1 : 1 ≤ hl.val := by rw [hhl_eq, hhl_get]; exact hslot_l.1
        have hhl40 : hl.val ≤ 40 := by rw [hhl_eq, hhl_get]; exact hslot_l.2
        have hhl64 : hl.val < 64 := by omega
        step with u64_shl_one_val hl hhl64 as ⟨pow_hl, hpow_hl⟩
        have hpow_ge1 : 1 ≤ pow_hl.val := by rw [hpow_hl]; exact Nat.one_le_two_pow
        step as ⟨leaf_mask, hmask_val⟩
        have hmask_eq : leaf_mask.val = 2 ^ hl.val - 1 := by
          have : leaf_mask.val = pow_hl.val - 1 := by omega
          rw [this, hpow_hl]
        step as ⟨leaf, hleaf_def⟩
        have hleaf_val : leaf.val = rem.val % 2 ^ hl.val := by
          rw [hleaf_def]; exact u64_and_mask_val rem leaf_mask hl.val hmask_eq
        have hleaf_lt : leaf.val < 2 ^ hl.val := by rw [hleaf_val]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
        step with u64_shr_val rem hl hhl64 as ⟨tree, htree_val⟩
        have htree_lt_rem : tree.val ≤ rem.val := by rw [htree_val]; exact Nat.div_le_self _ _
        have htree_lt46 : tree.val < 2 ^ 46 := Nat.lt_of_le_of_lt htree_lt_rem hrem_lt
        have htree_mul_le : tree.val * 2 ^ hl.val ≤ rem.val := by
          rw [htree_val, Nat.mul_comm]; exact Nat.mul_div_le _ _
        have htree_mul_lt64 : tree.val * 2 ^ hl.val < 2 ^ 64 :=
          Nat.lt_trans (Nat.lt_of_le_of_lt htree_mul_le hrem_lt) (Nat.pow_lt_pow_right (by decide) (by decide))
        step with u64_shl_mul_val tree hl hhl64 htree_mul_lt64 as ⟨sh_tree, hsh_tree⟩
        step as ⟨pos, hpos_def⟩
        have hpos_val : pos.val = tree.val * 2 ^ hl.val + leaf.val := by
          rw [hpos_def]
          have hmod0 : sh_tree.val % 2 ^ hl.val = 0 := by rw [hsh_tree]; exact Nat.mul_mod_left _ _
          rw [u64_or_low_eq sh_tree leaf hl.val hmod0 hleaf_lt, hsh_tree]
        have hpos_eq_rem : pos.val = rem.val := by
          rw [hpos_val, htree_val, hleaf_val, Nat.mul_comm]; exact Nat.div_add_mod rem.val (2 ^ hl.val)
        have hpos_lt46 : pos.val < 2 ^ 46 := by rw [hpos_eq_rem]; exact hrem_lt
        have htree_lt_sub : tree.val < 2 ^ (46 - hl.val) := by
          rw [htree_val]; apply Nat.div_lt_of_lt_mul
          rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]; exact hrem_lt
        have htree_bd : (tree.val + 1) * 2 ^ hl.val ≤ 2 ^ 46 := by
          calc (tree.val + 1) * 2 ^ hl.val ≤ 2 ^ (46 - hl.val) * 2 ^ hl.val := Nat.mul_le_mul_right _ htree_lt_sub
            _ = 2 ^ 46 := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
        have hsum_next : sumHeightsPrefix hdr.shape (l.val + 1) = sumHeightsPrefix hdr.shape l.val + hl.val := by
          rw [sumHeightsPrefix_step hdr.shape l.val hlv4, hhl_eq, hhl_get]
        have hsum_le_tot : sumHeightsPrefix hdr.shape (l.val + 1) ≤ hdr.shape.total_height.val := by
          rw [← hsum_d]; exact sumHeightsPrefix_mono hdr.shape (l.val + 1) hdr.shape.d.val (by omega)
        step as ⟨l_u8, hl_u8⟩
        have hl_u8_val : l_u8.val = l.val := by
          rw [hl_u8]; change (BitVec.setWidth 8 l.bv).toNat = l.val
          rw [BitVec.toNat_setWidth, show l.bv.toNat = l.val from rfl]; exact Nat.mod_eq_of_lt (by omega)
        step with rust_wots_verify_pk_with_spec B hB hdr.p cur sig off l_u8 pos (by omega) (by omega) hpos_lt46 as ⟨cur1, hcur1⟩
        have hwl : shape.WOTS_LAYER_LEN ⦃ x => x.val = 1024 ⦄ := by
          unfold shape.WOTS_LAYER_LEN shape.WOTS_LEN shape.N; step*
        step with hwl as ⟨wlen, hwlen⟩
        step as ⟨off1', hoff1'⟩
        step as ⟨l_u8', hl_u8'⟩
        have hl_u8'_val : l_u8'.val = l.val := by
          rw [hl_u8']; change (BitVec.setWidth 8 l.bv).toNat = l.val
          rw [BitVec.toNat_setWidth, show l.bv.toNat = l.val from rfl]; exact Nat.mod_eq_of_lt (by omega)
        step with rust_walk_ht_path_with_spec B hB hdr.p cur1 sig off1' l_u8' tree hl leaf
          (by omega) hhl1 hhl40 htree_bd hleaf_lt (by omega) as ⟨cur2, hcur2⟩
        step as ⟨hl_u, hhl_u⟩
        have hhl_u_val : hl_u.val = hl.val := by rw [hhl_u]; exact u8_cast_usize_val hl
        step as ⟨auth_bytes, hauth_bytes⟩
        have hab_val : auth_bytes.val = hl.val * 16 := by rw [hauth_bytes, hhl_u_val, hN]
        step as ⟨off2, hoff2⟩
        step as ⟨l1, hl1⟩
        refine ⟨⟨by omega, htree_lt46, by rw [hl1, hsum_next]; omega, ?_⟩, by omega⟩
        rw [← hclimb, climbLayers_step hdrSpec (sliceToList sig) l.val (bytesToList cur) rem.val off.val hlv]
        dsimp only
        have hhl_spec : hdrSpec.shape.heights.getD l.val 0 = hl.val := hhl_eq.symm
        have hoff2_eq : off2.val = off.val + 1024 + hl.val * 16 := by omega
        have hoff1'_eq : off1'.val = off.val + 1024 := by omega
        rw [hhl_spec, hl1, hoff2_eq, ← htree_val, hcur2, hcur1, hoff1'_eq, hl_u8_val, hl_u8'_val, hpos_val, hleaf_val, htree_val]
        rfl
      · simp only [hlt, ↓reduceIte]; apply wp_ok; dsimp only
        have hl_eq : l.val = hdr.shape.d.val := by have : ¬ (l.val < layers.val) := hlt; omega
        rw [← hclimb, climbLayers_done hdrSpec (sliceToList sig) l.val (bytesToList cur) rem.val off.val (by change hdr.shape.d.val ≤ l.val; omega)]
    · exact ⟨Nat.zero_le _, hj_lt46, by unfold sumHeightsPrefix; simp; omega,
             by dsimp only; rw [show off1.val = (BlincsShapeProof.shapeToSpec hdr.shape).headerLen + 2288 by omega]; rfl⟩
  step with hloop as ⟨root, hroot⟩
  rw [hroot]
  change target = _
  dsimp only [target]
  rw [hcur0_spec, hj_eq]
  rfl

@[step]
theorem rust_verify_parsed_from_d_msg_with_spec {T : Type _} (B : backend.VerifyBackend T)
    (hB : VerifyBackendSound B) (vk : Array Std.U8 24#usize) (hdr : verified_path.ParsedHeader)
    (d_msg : Array Std.U8 32#usize) (sig : Slice Std.U8)
    (hvalid : BlincsShapeProof.ParsedHeaderValid hdr)
    (hsig_len : sig.val.length = (BlincsShapeProof.shapeToSpec hdr.shape).sigLen) :
    verified_path.verify_parsed_from_d_msg_with B vk hdr d_msg sig ⦃ b =>
      b = (let hs := BlincsShapeProof.parsedHeaderToSpec hdr
           let x := BlincsSpec.thash32 hs.p (bytesToList d_msg ++ hs.r) 64 (UInt64.ofNat (BlincsSpec.tKdf 1 0))
           let root := BlincsSpec.reconstructRootSpec hs x (sliceToList sig)
           let candVk := BlincsSpec.vkCommit24 hs.p root hs.shape.raw
           candVk == (bytesToList vk).take 24) ⦄ := by
  unfold verified_path.verify_parsed_from_d_msg_with
  step with rust_derive_x_with_spec B hB hdr.p d_msg hdr.r as ⟨x, hx⟩
  step with rust_reconstruct_root_from_x_with_spec B hB hdr x sig hvalid hsig_len as ⟨root, hroot⟩
  have htb : shape.Shape.to_bytes hdr.shape ⦃ a => a = hdr.shape.raw ⦄ := by
    unfold shape.Shape.to_bytes; apply wp_ok; rfl
  step with htb as ⟨sh4, hsh4⟩
  step with rust_compute_vk_with_spec B hB hdr.p root sh4 as ⟨cand_vk, hcand_vk⟩
  step with hB.ct_eq_24_spec cand_vk vk as ⟨b, hb⟩
  have hvk24 : (bytesToList vk).take 24 = bytesToList vk := by
    rw [List.take_of_length_le]; simp [bytesToList, vk.property]
  rw [hb, hcand_vk, hsh4, hroot, hx, hvk24]
  rfl

theorem rust_verify_parsed_with_spec {T : Type _} (B : backend.VerifyBackend T)
    (hB : VerifyBackendSound B) (vk : Array Std.U8 24#usize) (hdr : verified_path.ParsedHeader)
    (ctx msg sig : Slice Std.U8) (hvalid : BlincsShapeProof.ParsedHeaderValid hdr)
    (hsig_len : sig.val.length = (BlincsShapeProof.shapeToSpec hdr.shape).sigLen)
    (hctx : ctx.val.length ≤ 255) (htot : 2 + ctx.val.length + msg.val.length ≤ Usize.max) :
    verified_path.verify_parsed_with B vk hdr ctx msg sig ⦃ b =>
      b = (let hs := BlincsShapeProof.parsedHeaderToSpec hdr
           let msg60 := hs.r.take 32 ++ (bytesToList vk).take 24 ++ hs.shape.raw
           let kMsg := BlincsSpec.thash32 hs.p msg60 60 (UInt64.ofNat (BlincsSpec.tKdf 12 0))
           let dMsg := BlincsSpec.blake3Keyed kMsg (BlincsSpec.ctxFrame (sliceToList ctx) (sliceToList msg))
           let x := BlincsSpec.thash32 hs.p (dMsg ++ hs.r) 64 (UInt64.ofNat (BlincsSpec.tKdf 1 0))
           let root := BlincsSpec.reconstructRootSpec hs x (sliceToList sig)
           let candVk := BlincsSpec.vkCommit24 hs.p root hs.shape.raw
           candVk == (bytesToList vk).take 24) ⦄ := by
  unfold verified_path.verify_parsed_with
  step with rust_derive_k_msg_with_spec B hB hdr.p vk hdr.r hdr.shape as ⟨k_msg, hk_msg⟩
  step with rust_hash_d_msg_framed_with_spec B hB k_msg ctx msg hctx htot as ⟨d_msg, hd_msg⟩
  step with rust_verify_parsed_from_d_msg_with_spec B hB vk hdr d_msg sig hvalid hsig_len as ⟨b, hb⟩
  rw [hb, hd_msg, hk_msg]
  rfl

/-- Main Parametric Flagship Theorem:
    For ANY `VerifyBackend` `B` satisfying `VerifyBackendSound B` (including live-extracted
    `Blake3ServilBackend` under the 12-hook `blake3-servil-core 0.21.0` functional contract
    `Blake3CoreVerifySound`; see `verify/README.md`),
    flagship `verified_path.verify_with_backend B` never panics/UBs and returns `Ok ()`
    **if and only if** the independent mathematical specification `BlincsSpec.verifySpec`
    returns `true`! -/
theorem rust_verify_with_backend_iff_spec {T : Type _} (B : backend.VerifyBackend T)
    (hB : VerifyBackendSound B) (vk : Array Std.U8 24#usize)
    (ctx message signature : Slice Std.U8)
    (htot : 2 + ctx.val.length + message.val.length ≤ Usize.max) :
    verified_path.verify_with_backend B vk ctx message signature ⦃ res =>
      (res = core.result.Result.Ok ()) ↔
      BlincsSpec.verifySpec (bytesToList vk) (sliceToList ctx) (sliceToList message) (sliceToList signature) = true ⦄ := by
  unfold verified_path.verify_with_backend BlincsSpec.verifySpec
  have hclen_s : (sliceToList ctx).length = ctx.val.length := sliceToList_length ctx
  have hmax_ctx : shape.MAX_CTX_LEN.val = 255 := by unfold shape.MAX_CTX_LEN; rfl
  by_cases hgt : Slice.len ctx > shape.MAX_CTX_LEN
  · simp only [hgt, ↓reduceIte]; apply wp_ok
    have hgt_n : (sliceToList ctx).length > 255 := by
      have : (Slice.len ctx).val > shape.MAX_CTX_LEN.val := hgt
      have hlv : (Slice.len ctx).val = ctx.val.length := Slice.len_val ctx
      omega
    simp [hgt_n]
  · simp only [hgt, ↓reduceIte]
    have hctx_le : ctx.val.length ≤ 255 := by
      have : ¬ ((Slice.len ctx).val > shape.MAX_CTX_LEN.val) := hgt
      have hlv : (Slice.len ctx).val = ctx.val.length := Slice.len_val ctx
      omega
    have hngt_s : ¬ ((sliceToList ctx).length > 255) := by omega
    simp only [hngt_s, ↓reduceIte]
    step with BlincsShapeProof.rust_parse_and_validate_header_spec signature as ⟨opt, hopt⟩
    cases opt with
    | none =>
      simp only; apply wp_ok; simp [hopt]
    | some hdr =>
      rcases hopt with ⟨hvalid, hsig_len, hparse_spec⟩
      simp only [hparse_spec]
      step with rust_verify_parsed_with_spec B hB vk hdr ctx message signature hvalid hsig_len hctx_le htot as ⟨b, hb⟩
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]; apply wp_ok; rw [← hb]; simp
      · simp only [↓reduceIte]; apply wp_ok; rw [← hb]; simp

/-- Main Flagship Entrypoint Theorem:
    Directly on the extracted flagship entrypoint `blincs_verify::VerifyingKey::verify`
    AND the live-extracted `crates/blincs-verify/src/backend.rs` adapter
    (`Blake3ServilBackend`), for EVERY `Blake3CoreVerifyHost` satisfying
    `Blake3CoreVerifySound` (the 12-hook functional contract for pinned
    `blake3-servil-core 0.21.0`; see `verify/README.md`),
    using strictly `[propext, Classical.choice, Quot.sound]`! -/
theorem rust_verifying_key_verify_iff_spec [host : Blake3CoreVerifyHost]
    (hCore : BlincsServilVerifyProof.Blake3CoreVerifySound)
    (self : VerifyingKey)
    (ctx message signature : Slice Std.U8)
    (htot : 2 + ctx.val.length + message.val.length ≤ Usize.max) :
    VerifyingKey.verify self ctx message signature ⦃ res =>
      (res = core.result.Result.Ok ()) ↔
      BlincsSpec.verifySpec (bytesToList self) (sliceToList ctx) (sliceToList message) (sliceToList signature) = true ⦄ := by
  unfold VerifyingKey.verify
  exact rust_verify_with_backend_iff_spec _
    (BlincsServilVerifyProof.rust_servil_verify_backend_sound hCore) self ctx message signature htot

end BlincsEndToEndProof
