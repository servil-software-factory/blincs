/-
  SignerBackendProof.lean — Abstract `SignBackendSound` and `SignerStreamHasherSound`
  contracts plus constructive Lean 4.36.0 non-vacuity witnesses proving both contracts
  are consistent and satisfiable without shipping any pure-Rust fallback.
-/
import Aeneas
import BlincsSpec
import SignerSpec
import BlincsFlagshipVerify
import BlincsSignerVerify
import BackendContract
import StreamingVerifierProof
import SignerBridge

open Aeneas Aeneas.Std Result ControlFlow Error
open BlincsSpec BlincsSignerSpec BlincsFlagshipProof BlincsSignerBridge

namespace BlincsSignerBackendProof

/-! ### 1. Abstract `SignBackendSound` Contract -/

structure SignBackendSound {T : Type _} (S : blincs.backend.SignBackend T) : Prop where
  verify_sound : VerifyBackendSound (toFlagBackend S.blincs_verifybackendVerifyBackendInst)
  thash32_in0_spec : ∀ (key : Array Std.U8 32#usize) (ctr : Std.U64),
    S.thash32_in0 key ctr ⦃ out =>
      bytesToList out = thash32 (bytesToList key) [] 0 (u64ToUInt64 ctr) ⦄
  thash32_in4_spec : ∀ (key : Array Std.U8 32#usize) (inp : Array Std.U8 4#usize) (ctr : Std.U64),
    S.thash32_in4 key inp ctr ⦃ out =>
      bytesToList out = thash32 (bytesToList key) (bytesToList inp) 4 (u64ToUInt64 ctr) ⦄
  thash32_in32_spec : ∀ (key : Array Std.U8 32#usize) (inp : Array Std.U8 32#usize) (ctr : Std.U64),
    S.thash32_in32 key inp ctr ⦃ out =>
      bytesToList out = thash32 (bytesToList key) (bytesToList inp) 32 (u64ToUInt64 ctr) ⦄
  hash_d_salt_framed_spec : ∀ (k_in : Array Std.U8 32#usize) (ctx msg : Slice Std.U8),
    ctx.val.length ≤ 255 →
    10 + ctx.val.length + msg.val.length ≤ 1024 * (2 ^ 54 - 1) →
    10 + ctx.val.length + msg.val.length ≤ Usize.max →
    S.hash_d_salt_framed k_in ctx msg ⦃ out =>
      bytesToList out = blake3Keyed (bytesToList k_in) (saltFrame (sliceToList ctx) (sliceToList msg)) ⦄
  ct_eq_16_spec : ∀ (a b : Array Std.U8 16#usize),
    S.ct_eq_16 a b ⦃ eq => eq = (bytesToList a == bytesToList b) ⦄
  fors_prf_4_spec : ∀ (sk : Array Std.U8 32#usize) (base_ctr : Std.U64),
    base_ctr.val + 1 < 2 ^ 64 →
    S.fors_prf_4 sk base_ctr ⦃ out =>
      ∀ k (hk : k < 4),
        bytesToList (out.val[k]'(by rw [out.property]; exact hk)) =
          if k % 2 == 0 then prfPairLo (bytesToList sk) (base_ctr.val + k / 2)
          else prfPairHi (bytesToList sk) (base_ctr.val + k / 2) ⦄
  fors_leaves_4_spec : ∀ (p : Array Std.U8 32#usize) (raw4 : Array (Array Std.U8 16#usize) 4#usize) (base_ctr : Std.U64),
    base_ctr.val + 3 < 2 ^ 64 →
    S.fors_leaves_4 p raw4 base_ctr ⦃ out =>
      ∀ k (hk : k < 4),
        bytesToList (out.val[k]'(by rw [out.property]; exact hk)) =
          thash16 (bytesToList p) (bytesToList (raw4.val[k]'(by rw [raw4.property]; exact hk)))
            16 (UInt64.ofNat (base_ctr.val + k)) ⦄
  wots_prf_64_spec : ∀ (sk : Array Std.U8 32#usize) (base_ctr : Std.U64),
    base_ctr.val + 31 < 2 ^ 64 →
    S.wots_prf_64 sk base_ctr ⦃ out =>
      ∀ c (hc : c < 64),
        bytesToList (out.val[c]'(by rw [out.property]; exact hc)) =
          if c % 2 == 0 then prfPairLo (bytesToList sk) (base_ctr.val + c / 2)
          else prfPairHi (bytesToList sk) (base_ctr.val + c / 2) ⦄
  wots_chains_64_step1_spec : ∀ (p : Array Std.U8 32#usize) (cur : Array (Array Std.U8 16#usize) 64#usize) (base_ctr : Std.U64),
    base_ctr.val + 252 < 2 ^ 64 →
    S.wots_chains_64_step1 p cur base_ctr ⦃ out =>
      ∀ c (hc : c < 64),
        bytesToList (out.val[c]'(by rw [out.property]; exact hc)) =
          thash16 (bytesToList p) (bytesToList (cur.val[c]'(by rw [cur.property]; exact hc)))
            16 (UInt64.ofNat (base_ctr.val + 4 * c)) ⦄
  wots_chains_64_step4_spec : ∀ (p : Array Std.U8 32#usize) (raw : Array (Array Std.U8 16#usize) 64#usize) (base_ctr : Std.U64),
    base_ctr.val + 255 < 2 ^ 64 →
    S.wots_chains_64_step4 p raw base_ctr ⦃ out =>
      ∀ c (hc : c < 64),
        let x0 := bytesToList (raw.val[c]'(by rw [raw.property]; exact hc))
        let x1 := thash16 (bytesToList p) x0 16 (UInt64.ofNat (base_ctr.val + 4 * c))
        let x2 := thash16 (bytesToList p) x1 16 (UInt64.ofNat (base_ctr.val + 4 * c + 1))
        let x3 := thash16 (bytesToList p) x2 16 (UInt64.ofNat (base_ctr.val + 4 * c + 2))
        bytesToList (out.val[c]'(by rw [out.property]; exact hc)) =
          thash16 (bytesToList p) x3 16 (UInt64.ofNat (base_ctr.val + 4 * c + 3)) ⦄

/-! ### 2. Parametric `StreamHasher` Contract for Signer (`SignerStreamHasherSound`) -/

/-- Parametric soundness contract for any `blincs.blincs_verify.backend.StreamHasher H`
    (matching `BlincsStreamingProof.StreamHasherSound` on the signer extraction). -/
structure SignerStreamHasherSound {H : Type _}
    (SH : blincs.blincs_verify.backend.StreamHasher H) where
  Inv : List UInt8 → List UInt8 → H → Prop
  new_keyed_spec : ∀ (k : Array Std.U8 32#usize),
    SH.new_keyed k ⦃ h => Inv (bytesToList k) [] h ⦄
  update_spec : ∀ (key bs : List UInt8) (h : H) (inp : Slice Std.U8),
    Inv key bs h →
    bs.length + inp.val.length ≤ 1024 * (2 ^ 54 - 1) →
    SH.update h inp ⦃ h' => Inv key (bs ++ sliceToList inp) h' ⦄
  finalize_spec : ∀ (key bs : List UInt8) (h : H),
    Inv key bs h →
    SH.finalize h ⦃ out => bytesToList out = blake3Keyed key bs ⦄

/-! ### 3. Constructive Non-Vacuity Witnesses (`SignBackendSound` & `SignerStreamHasherSound`) -/

private def mkSpecArrayS {α : Type _} (n : Std.Usize) (f : Fin n.val → α) : Array α n :=
  Array.make n ((List.finRange n.val).map f) (by rw [List.length_map, List.length_finRange])

private theorem mkSpecArrayS_getElem {α : Type _} (n : Std.Usize) (f : Fin n.val → α)
    (i : Nat) (hi : i < (mkSpecArrayS n f).val.length) :
    (mkSpecArrayS n f).val[i]'hi = f ⟨i, by simpa [mkSpecArrayS] using hi⟩ := by
  simp [mkSpecArrayS]

private theorem prfPairLo_length (sk : List UInt8) (ctr : Nat) :
    (prfPairLo sk ctr).length = 16 := by
  unfold prfPairLo; rw [List.length_take, thash32_length]; decide

private theorem prfPairHi_length (sk : List UInt8) (ctr : Nat) :
    (prfPairHi sk ctr).length = 16 := by
  unfold prfPairHi; rw [List.length_drop, thash32_length]

private def fromFlagBackend {T : Type _} (B : blincs_verify.backend.VerifyBackend T) :
    blincs.blincs_verify.backend.VerifyBackend T :=
  { thash16_in16 := B.thash16_in16
    thash16_in32 := B.thash16_in32
    thash16_in48 := B.thash16_in48
    thash16_in64 := B.thash16_in64
    thash32_in60 := B.thash32_in60
    thash32_in64 := B.thash32_in64
    vk_commit_24 := B.vk_commit_24
    ct_eq_24 := B.ct_eq_24
    thash16_in16_x11 := B.thash16_in16_x11
    thash16_in32_x11 := B.thash16_in32_x11
    thash16_in16_x22 := B.thash16_in16_x22
    thash16_in16_x23 := B.thash16_in16_x23
    thash16_quad64_x16 := B.thash16_quad64_x16
    thash16_quad16_x4 := B.thash16_quad16_x4
    hash_d_msg_framed := B.hash_d_msg_framed }

/-- Constructive proof that `SignBackendSound` is consistent and inhabited on
    `blincs_verify.backend.Blake3ServilBackend` (strictly standard axioms). -/
theorem sign_backend_sound_inhabited :
    ∃ (S : blincs.backend.SignBackend blincs.blincs_verify.backend.Blake3ServilBackend),
      SignBackendSound S := by
  rcases verify_backend_sound_inhabited with ⟨B, hB⟩
  let S : blincs.backend.SignBackend blincs.blincs_verify.backend.Blake3ServilBackend := {
    blincs_verifybackendVerifyBackendInst := fromFlagBackend B
    thash32_in0 := fun k ctr =>
      ok (listToByteArray 32#usize (thash32 (bytesToList k) [] 0 (u64ToUInt64 ctr))
        (thash32_length _ _ _ _))
    thash32_in4 := fun k inp ctr =>
      ok (listToByteArray 32#usize (thash32 (bytesToList k) (bytesToList inp) 4 (u64ToUInt64 ctr))
        (thash32_length _ _ _ _))
    thash32_in32 := fun k inp ctr =>
      ok (listToByteArray 32#usize (thash32 (bytesToList k) (bytesToList inp) 32 (u64ToUInt64 ctr))
        (thash32_length _ _ _ _))
    hash_d_salt_framed := fun k_in ctx msg =>
      ok (listToByteArray 32#usize (blake3Keyed (bytesToList k_in) (saltFrame (sliceToList ctx) (sliceToList msg)))
        (blake3Keyed_length _ _))
    ct_eq_16 := fun a b => ok (bytesToList a == bytesToList b)
    fors_prf_4 := fun sk base_ctr =>
      ok (mkSpecArrayS 4#usize fun k =>
        if k.val % 2 == 0 then
          listToByteArray 16#usize (prfPairLo (bytesToList sk) (base_ctr.val + k.val / 2)) (prfPairLo_length _ _)
        else
          listToByteArray 16#usize (prfPairHi (bytesToList sk) (base_ctr.val + k.val / 2)) (prfPairHi_length _ _))
    fors_leaves_4 := fun p raw4 base_ctr =>
      ok (mkSpecArrayS 4#usize fun k =>
        listToByteArray 16#usize
          (thash16 (bytesToList p) (bytesToList (raw4.val[k.val]'(by rw [raw4.property]; exact k.isLt)))
            16 (UInt64.ofNat (base_ctr.val + k.val)))
          (thash16_length _ _ _ _))
    wots_prf_64 := fun sk base_ctr =>
      ok (mkSpecArrayS 64#usize fun c =>
        if c.val % 2 == 0 then
          listToByteArray 16#usize (prfPairLo (bytesToList sk) (base_ctr.val + c.val / 2)) (prfPairLo_length _ _)
        else
          listToByteArray 16#usize (prfPairHi (bytesToList sk) (base_ctr.val + c.val / 2)) (prfPairHi_length _ _))
    wots_chains_64_step1 := fun p cur base_ctr =>
      ok (mkSpecArrayS 64#usize fun c =>
        listToByteArray 16#usize
          (thash16 (bytesToList p) (bytesToList (cur.val[c.val]'(by rw [cur.property]; exact c.isLt)))
            16 (UInt64.ofNat (base_ctr.val + 4 * c.val)))
          (thash16_length _ _ _ _))
    wots_chains_64_step4 := fun p raw base_ctr =>
      ok (mkSpecArrayS 64#usize fun c =>
        let x0 := bytesToList (raw.val[c.val]'(by rw [raw.property]; exact c.isLt))
        let x1 := thash16 (bytesToList p) x0 16 (UInt64.ofNat (base_ctr.val + 4 * c.val))
        let x2 := thash16 (bytesToList p) x1 16 (UInt64.ofNat (base_ctr.val + 4 * c.val + 1))
        let x3 := thash16 (bytesToList p) x2 16 (UInt64.ofNat (base_ctr.val + 4 * c.val + 2))
        listToByteArray 16#usize (thash16 (bytesToList p) x3 16 (UInt64.ofNat (base_ctr.val + 4 * c.val + 3)))
          (thash16_length _ _ _ _))
  }
  refine ⟨S, ?_⟩
  constructor
  · exact hB
  · intro _ _; apply wp_ok; exact bytesToList_listToByteArray _ _ _
  · intro _ _ _; apply wp_ok; exact bytesToList_listToByteArray _ _ _
  · intro _ _ _; apply wp_ok; exact bytesToList_listToByteArray _ _ _
  · intro _ _ _ _ _ _; apply wp_ok; exact bytesToList_listToByteArray _ _ _
  · intro _ _; apply wp_ok; rfl
  · intro _ _ _; apply wp_ok; intro k hk
    rw [mkSpecArrayS_getElem]; split <;> exact bytesToList_listToByteArray _ _ _
  · intro _ _ _ _; apply wp_ok; intro k hk
    rw [mkSpecArrayS_getElem]; exact bytesToList_listToByteArray _ _ _
  · intro _ _ _; apply wp_ok; intro c hc
    rw [mkSpecArrayS_getElem]; split <;> exact bytesToList_listToByteArray _ _ _
  · intro _ _ _ _; apply wp_ok; intro c hc
    rw [mkSpecArrayS_getElem]; exact bytesToList_listToByteArray _ _ _
  · intro _ _ _ _; apply wp_ok; intro c hc
    rw [mkSpecArrayS_getElem]; exact bytesToList_listToByteArray _ _ _

/-- Constructive proof that `SignerStreamHasherSound` is consistent and inhabited
    (strictly standard axioms). -/
theorem signer_stream_hasher_sound_inhabited :
    ∃ (H : Type) (SH : blincs.blincs_verify.backend.StreamHasher H),
      Nonempty (SignerStreamHasherSound SH) := by
  let SH : blincs.blincs_verify.backend.StreamHasher (List UInt8 × List UInt8) := {
    new_keyed := fun k => ok (bytesToList k, [])
    update := fun h inp => ok (h.1, h.2 ++ sliceToList inp)
    finalize := fun h => ok (listToByteArray 32#usize (blake3Keyed h.1 h.2) (blake3Keyed_length _ _))
  }
  refine ⟨List UInt8 × List UInt8, SH, ⟨{
    Inv := fun key bs h => h.1 = key ∧ h.2 = bs
    new_keyed_spec := fun _ => by apply wp_ok; exact ⟨rfl, rfl⟩
    update_spec := fun _ _ _ _ hinv _ => by apply wp_ok; exact ⟨hinv.1, by simp [hinv.2]⟩
    finalize_spec := fun _ _ _ hinv => by apply wp_ok; rw [bytesToList_listToByteArray, hinv.1, hinv.2]
  }⟩⟩

end BlincsSignerBackendProof
