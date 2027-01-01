import SignerProof
import StreamingVerifierProof

/-!
# Streaming Two-Pass Signer Proof (`StreamSignPass1`, `StreamSignPass2`, `CompactSigningKey` Streaming Sign)

Formally proves from the live Charon + Aeneas extraction (`BlincsSignerVerify.lean`) using
strictly Lean's three standard axioms (`[propext, Classical.choice, Quot.sound]`):
1. Pass-1 arbitrary-chunking invariance (`StreamSignPass1::{new_with, update*}`):
   absorbs `saltFrame ctx (concat chunks1)` and tracks exact `len1 = (concat chunks1).length`.
2. Pass-1 -> Pass-2 transition (`StreamSignPass1::into_pass2`): derives `(R, K_msg)` and initializes
   both `h_salt2` (`saltFrame ctx []`) and `h_msg` (`ctxFrame ctx []`).
3. Pass-2 arbitrary-chunking invariance (`StreamSignPass2::update*`): simultaneously absorbs
   `saltFrame ctx (concat chunks2)` and `ctxFrame ctx (concat chunks2)` with exact `len2`.
4. **TOCTOU fail-closed anti-mutation soundness (`StreamSignPass2::finalize`)**:
   never panics; returns `none` (`SignError::StreamChanged`) **iff**
   `len1 ≠ len2 ∨ D_salt(ctx, m1) ≠ D_salt(ctx, m2)`, and `some (R, D_msg, X)` otherwise.
5. **Bit-for-bit slice-vs-stream parity & 3-way arbitrary-chunk round-trip completeness**
   (`rust_compact_stream_sign_then_verify_and_stream_verify_roundtrip`):
   `CompactSigningKey::from_embedded_entropy` -> streaming two-pass sign (arbitrary `chunks1`, arbitrary `chunks2`
   with `concat chunks1 = concat chunks2 = msg`) produces a signature **bit-for-bit identical** to
   one-pass `CompactSigningKey::sign_into`, which verifies under BOTH
   `VerifyingKey::verify` AND streaming `Verifier::verify` over ANY third arbitrary chunking `chunks3`
   for every backend satisfying the soundness contracts!
-/

set_option linter.concreteInstances false

namespace BlincsStreamingSignerProof

open Aeneas Aeneas.Std Aeneas.Std.WP
open Result (ok fail)
open BlincsSpec BlincsFlagshipProof BlincsSignerSpec BlincsSignerBridge BlincsSignerBackendProof BlincsSignerProof

/-! ### 1. Multi-Chunk Fold Helpers & State Invariants -/

def concatSlices (chunks : List (Slice Std.U8)) : List UInt8 :=
  chunks.flatMap sliceToList

theorem concatSlices_nil : concatSlices [] = [] := rfl

theorem concatSlices_cons (c : Slice Std.U8) (cs : List (Slice Std.U8)) :
    concatSlices (c :: cs) = sliceToList c ++ concatSlices cs := rfl

def streamSignPass1Updates {H : Type _}
    (SH : blincs.blincs_verify.backend.StreamHasher H) :
    blincs.content.StreamSignPass1 H → List (Slice Std.U8) → Result (blincs.content.StreamSignPass1 H)
  | st, [] => ok st
  | st, c :: cs => do
    let st1 ← blincs.content.StreamSignPass1.update SH st c
    streamSignPass1Updates SH st1 cs

def streamSignPass2Updates {H : Type _}
    (SH : blincs.blincs_verify.backend.StreamHasher H) :
    blincs.content.StreamSignPass2 H → List (Slice Std.U8) → Result (blincs.content.StreamSignPass2 H)
  | st, [] => ok st
  | st, c :: cs => do
    let st1 ← blincs.content.StreamSignPass2.update SH st c
    streamSignPass2Updates SH st1 cs

def StreamPass1Inv {H : Type _} {SH : blincs.blincs_verify.backend.StreamHasher H}
    (hSH : SignerStreamHasherSound SH)
    (sk : blincs.params.SecretKey) (opt_rand : Array Std.U8 32#usize)
    (ctx m1 : List UInt8) (st : blincs.content.StreamSignPass1 H) : Prop :=
  let kIn := thash32 (bytesToList sk.sk_prf) (bytesToList opt_rand) 32 (UInt64.ofNat (tKdf 0x3 0))
  st.fresh_entropy = opt_rand ∧
  bytesToList st.k_in = kIn ∧
  hSH.Inv kIn (saltFrame ctx m1) st.h_salt ∧
  st.len.val = m1.length

def StreamPass2Inv {H : Type _} {SH : blincs.blincs_verify.backend.StreamHasher H}
    (hSH : SignerStreamHasherSound SH)
    (sk : blincs.params.SecretKey) (vk : Array Std.U8 24#usize)
    (opt_rand : Array Std.U8 32#usize) (ctx m1 m2 : List UInt8)
    (st : blincs.content.StreamSignPass2 H) : Prop :=
  let kIn := thash32 (bytesToList sk.sk_prf) (bytesToList opt_rand) 32 (UInt64.ofNat (tKdf 0x3 0))
  let dSalt1 := blake3Keyed kIn (saltFrame ctx m1)
  let rSpec := thash32 (bytesToList sk.sk_prf) (dSalt1 ++ bytesToList opt_rand) 64 (UInt64.ofNat (tKdf 0x2 0))
  let kMsg := deriveKMsgSpec (bytesToList sk.p) (bytesToList vk) rSpec (bytesToList sk.shape.raw)
  bytesToList st.r = rSpec ∧
  bytesToList st.d_salt1 = dSalt1 ∧
  st.len1.val = m1.length ∧
  hSH.Inv kIn (saltFrame ctx m2) st.h_salt2 ∧
  hSH.Inv kMsg (ctxFrame ctx m2) st.h_msg ∧
  st.len2.val = m2.length

private theorem saltFrame_nil (ctx : List UInt8) :
    saltFrame ctx [] = [0, 0, 0, 0, 0, 0, 0, 0, 0, UInt8.ofNat ctx.length] ++ ctx := by
  unfold saltFrame ctxFrame; simp [List.replicate]

private theorem saltFrame_append (ctx m c : List UInt8) :
    saltFrame ctx m ++ c = saltFrame ctx (m ++ c) := by
  unfold saltFrame ctxFrame; simp [List.append_assoc]

private theorem saltFrame_length (ctx m : List UInt8) :
    (saltFrame ctx m).length = 10 + ctx.length + m.length := by
  unfold saltFrame ctxFrame; simp; omega

private theorem ctxFrame_nil (ctx : List UInt8) :
    ctxFrame ctx [] = [0, UInt8.ofNat ctx.length] ++ ctx := by
  unfold ctxFrame; simp

private theorem ctxFrame_append (ctx m c : List UInt8) :
    ctxFrame ctx m ++ c = ctxFrame ctx (m ++ c) := by
  unfold ctxFrame; simp [List.append_assoc]

private theorem ctxFrame_length (ctx m : List UInt8) :
    (ctxFrame ctx m).length = 2 + ctx.length + m.length := by
  unfold ctxFrame; simp; omega

private theorem u8ToUInt8_eq_ofNat (b : Std.U8) : u8ToUInt8 b = UInt8.ofNat b.val := by
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change b.bv.toNat = b.bv.toNat % 256
  exact (Nat.mod_eq_of_lt b.bv.isLt).symm

private theorem salt_prefix_slice (ctx : Slice Std.U8) (hctx : ctx.val.length ≤ 255) :
    let i2 : Std.U8 := UScalar.cast .U8 (Slice.len ctx)
    let pfx := Array.to_slice (Array.make 10#usize [0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, i2])
    pfx.val.length = 10 ∧
    sliceToList pfx = [0, 0, 0, 0, 0, 0, 0, 0, 0, UInt8.ofNat (sliceToList ctx).length] := by
  intro i2 pfx
  have hi2 : u8ToUInt8 i2 = UInt8.ofNat (sliceToList ctx).length := by
    have hval : i2.val = ctx.val.length := by
      show (UScalar.cast .U8 (Slice.len ctx)).val = ctx.val.length
      have hlen : (Slice.len ctx).val = ctx.val.length := rfl
      simp [UScalar.cast_val_eq, hlen, Nat.mod_eq_of_lt (by omega : ctx.val.length < 256)]
    rw [u8ToUInt8_eq_ofNat, hval]; simp [sliceToList]
  constructor
  · rfl
  · have h0 : u8ToUInt8 0#u8 = 0 := rfl
    change List.map u8ToUInt8 [0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, i2] = _
    simp only [List.map_cons, List.map_nil, h0, hi2]

private theorem msg_prefix_slice (ctx : Slice Std.U8) (hctx : ctx.val.length ≤ 255) :
    let i2 : Std.U8 := UScalar.cast .U8 (Slice.len ctx)
    let pfx := Array.to_slice (Array.make 2#usize [0#u8, i2])
    pfx.val.length = 2 ∧
    sliceToList pfx = [0, UInt8.ofNat (sliceToList ctx).length] := by
  intro i2 pfx
  have hi2 : u8ToUInt8 i2 = UInt8.ofNat (sliceToList ctx).length := by
    have hval : i2.val = ctx.val.length := by
      show (UScalar.cast .U8 (Slice.len ctx)).val = ctx.val.length
      have hlen : (Slice.len ctx).val = ctx.val.length := rfl
      simp [UScalar.cast_val_eq, hlen, Nat.mod_eq_of_lt (by omega : ctx.val.length < 256)]
    rw [u8ToUInt8_eq_ofNat, hval]; simp [sliceToList]
  constructor
  · rfl
  · have h0 : u8ToUInt8 0#u8 = 0 := rfl
    change List.map u8ToUInt8 [0#u8, i2] = _
    simp only [List.map_cons, List.map_nil, h0, hi2]

private theorem checked_add_u64_some (a b : Std.U64) (h : a.val + b.val ≤ U64.max) :
    ∃ z, U64.checked_add a b = some z ∧ z.val = a.val + b.val := by
  have hs := U64.checked_add_bv_spec a b
  cases hc : U64.checked_add a b with
  | none => rw [hc] at hs; omega
  | some z => rw [hc] at hs; exact ⟨z, rfl, hs.2.1⟩

private theorem cast_usize_to_u64_val (x : Std.Usize) :
    (UScalar.cast .U64 x).val = x.val := by
  have hbits : System.Platform.numBits ≤ 64 := by cases System.Platform.numBits_eq <;> omega
  have hlt : x.bv.toNat < 2 ^ System.Platform.numBits := x.bv.isLt
  have hle : 2 ^ System.Platform.numBits ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hbits
  have hxval : x.val = x.bv.toNat := rfl
  have hx : x.val < 2 ^ 64 := by omega
  simp only [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (by simpa using hx)

/-! ### 2. Pass-1 Proofs (`StreamSignPass1::{new_with, update, update*}`) -/

private theorem rust_init_salt_hasher_spec {H : Type _}
    (SH : blincs.blincs_verify.backend.StreamHasher H) (hSH : SignerStreamHasherSound SH)
    (k_in : Array Std.U8 32#usize) (ctx : Slice Std.U8) (hctx : ctx.val.length ≤ 255) :
    blincs.content.init_salt_hasher SH k_in ctx ⦃ h =>
      hSH.Inv (bytesToList k_in) (saltFrame (sliceToList ctx) []) h ⦄ := by
  unfold blincs.content.init_salt_hasher
  step with hSH.new_keyed_spec k_in as ⟨h0, hh0⟩
  have ⟨hpfx_len, hpfx_val⟩ := salt_prefix_slice ctx hctx
  step as ⟨i2, hi2⟩
  step as ⟨s, hs⟩
  have hs_len : s.val.length = 10 := by rw [hs, hi2]; exact hpfx_len
  have hs_val : sliceToList s = [0, 0, 0, 0, 0, 0, 0, 0, 0, UInt8.ofNat (sliceToList ctx).length] := by
    rw [hs, hi2]; exact hpfx_val
  step with hSH.update_spec (bytesToList k_in) [] h0 s hh0 (by simp [hs_len]) as ⟨h1, hh1⟩
  step with hSH.update_spec (bytesToList k_in) ([] ++ sliceToList s) h1 ctx hh1
    (by simp [sliceToList, hs_len]; omega) as ⟨h2, hh2⟩
  rw [List.nil_append, hs_val, ← saltFrame_nil] at hh2
  exact hh2

theorem rust_stream_sign_pass1_new_with_spec {T H : Type _}
    (SH : blincs.blincs_verify.backend.StreamHasher H) (hSH : SignerStreamHasherSound SH)
    (S : blincs.backend.SignBackend T) (hS : SignBackendSound S)
    (sk : blincs.params.SecretKey) (opt_rand : Array Std.U8 32#usize)
    (ctx : Slice Std.U8) (hctx : ctx.val.length ≤ 255) :
    blincs.content.StreamSignPass1.new_with SH S sk opt_rand ctx ⦃ st =>
      StreamPass1Inv hSH sk opt_rand (sliceToList ctx) [] st ⦄ := by
  unfold blincs.content.StreamSignPass1.new_with blincs.blincs_verify.shape.MAX_CTX_LEN
  have hle : Slice.len ctx <= 255#usize := by
    have : (Slice.len ctx).val = ctx.val.length := rfl; scalar_tac
  simp only [hle, massert, ↓reduceIte]
  step with rust_derive_k_in_with_spec S hS sk opt_rand as ⟨k_in, hk_in⟩
  step with rust_init_salt_hasher_spec SH hSH k_in ctx hctx as ⟨h2, hh2⟩
  refine ⟨rfl, hk_in, ?_, rfl⟩
  rw [hk_in] at hh2; exact hh2

theorem rust_stream_sign_pass1_update_spec {H : Type _}
    (SH : blincs.blincs_verify.backend.StreamHasher H) (hSH : SignerStreamHasherSound SH)
    (sk : blincs.params.SecretKey) (opt_rand : Array Std.U8 32#usize)
    (ctx m1 : List UInt8) (st : blincs.content.StreamSignPass1 H) (chunk : Slice Std.U8)
    (hst : StreamPass1Inv hSH sk opt_rand ctx m1 st)
    (hlen : 10 + ctx.length + m1.length + chunk.val.length ≤ 1024 * (2 ^ 54 - 1)) :
    blincs.content.StreamSignPass1.update SH st chunk ⦃ st' =>
      StreamPass1Inv hSH sk opt_rand ctx (m1 ++ sliceToList chunk) st' ⦄ := by
  rcases hst with ⟨hfe, hkin, hinv, hst_len⟩
  unfold blincs.content.StreamSignPass1.update
  have hcast : (UScalar.cast .U64 (Slice.len chunk)).val = chunk.val.length := by
    rw [cast_usize_to_u64_val]; rfl
  have hbound : st.len.val + (UScalar.cast .U64 (Slice.len chunk)).val ≤ U64.max := by scalar_tac
  rcases checked_add_u64_some st.len (UScalar.cast .U64 (Slice.len chunk)) hbound with ⟨next, hadd, hnext⟩
  simp only [lift, bind_ok]; rw [hadd]; dsimp only
  step with hSH.update_spec _ (saltFrame ctx m1) st.h_salt chunk hinv
    (by rw [saltFrame_length]; omega) as ⟨h', hh'⟩
  refine ⟨hfe, hkin, ?_, ?_⟩
  · rw [saltFrame_append] at hh'; exact hh'
  · simp [sliceToList, hnext, hcast, hst_len]

theorem rust_stream_sign_pass1_updates_spec {H : Type _}
    (SH : blincs.blincs_verify.backend.StreamHasher H) (hSH : SignerStreamHasherSound SH)
    (sk : blincs.params.SecretKey) (opt_rand : Array Std.U8 32#usize)
    (ctx m0 : List UInt8) (chunks : List (Slice Std.U8)) (st : blincs.content.StreamSignPass1 H)
    (hst : StreamPass1Inv hSH sk opt_rand ctx m0 st)
    (hlen : 10 + ctx.length + m0.length + (concatSlices chunks).length ≤ 1024 * (2 ^ 54 - 1)) :
    streamSignPass1Updates SH st chunks ⦃ st' =>
      StreamPass1Inv hSH sk opt_rand ctx (m0 ++ concatSlices chunks) st' ⦄ := by
  induction chunks generalizing m0 st with
  | nil =>
    unfold streamSignPass1Updates
    rw [concatSlices_nil, List.append_nil]
    simpa [WP.spec_ok] using hst
  | cons c cs ih =>
    unfold streamSignPass1Updates
    have hcl : (concatSlices (c :: cs)).length = c.val.length + (concatSlices cs).length := by
      simp [concatSlices_cons, sliceToList]
    step with rust_stream_sign_pass1_update_spec SH hSH sk opt_rand ctx m0 st c hst (by omega)
      as ⟨st1, hst1⟩
    have hlen1 : 10 + ctx.length + (m0 ++ sliceToList c).length + (concatSlices cs).length ≤
        1024 * (2 ^ 54 - 1) := by simp [sliceToList]; omega
    step with ih (m0 ++ sliceToList c) st1 hst1 hlen1 as ⟨st2, hst2⟩
    simpa [concatSlices_cons, List.append_assoc] using hst2

/-! ### 3. Pass-1 -> Pass-2 Transition & Pass-2 Proofs (`into_pass2`, `update*`, `finalize`) -/

theorem rust_stream_sign_pass1_into_pass2_spec {T H : Type _}
    (SH : blincs.blincs_verify.backend.StreamHasher H) (hSH : SignerStreamHasherSound SH)
    (S : blincs.backend.SignBackend T) (hS : SignBackendSound S)
    (sk : blincs.params.SecretKey) (vk : Array Std.U8 24#usize)
    (opt_rand : Array Std.U8 32#usize) (ctx : Slice Std.U8) (m1 : List UInt8)
    (st : blincs.content.StreamSignPass1 H)
    (hctx : ctx.val.length ≤ 255)
    (hst : StreamPass1Inv hSH sk opt_rand (sliceToList ctx) m1 st) :
    blincs.content.StreamSignPass1.into_pass2 SH S st sk vk ctx ⦃ p2 =>
      StreamPass2Inv hSH sk vk opt_rand (sliceToList ctx) m1 [] p2 ⦄ := by
  rcases hst with ⟨hfe, hkin, hinv1, hlen1⟩
  unfold blincs.content.StreamSignPass1.into_pass2
    blincs.blincs_verify.shape.MAX_CTX_LEN
    blincs.params.SecretKey.public_seed
    blincs.params.SecretKey.impl.shape
  have hle : Slice.len ctx <= 255#usize := by
    have : (Slice.len ctx).val = ctx.val.length := rfl; scalar_tac
  simp only [hle, massert, ↓reduceIte]
  step with hSH.finalize_spec _ (saltFrame (sliceToList ctx) m1) st.h_salt hinv1 as ⟨d_salt1, hd_salt1⟩
  rw [hfe]
  step with rust_finalize_salt_with_spec S hS sk d_salt1 opt_rand as ⟨r, hr⟩
  have hkmsg_wp :
      blincs.blincs_verify.verified_path.derive_k_msg_with S.blincs_verifybackendVerifyBackendInst sk.p vk r sk.shape ⦃ k_msg =>
        bytesToList k_msg =
          deriveKMsgSpec (bytesToList sk.p) (bytesToList vk) (bytesToList r) (bytesToList sk.shape.raw) ⦄ := by
    rw [derive_k_msg_with_bridge]
    exact WP.spec_mono (BlincsEndToEndProof.rust_derive_k_msg_with_spec
        (toFlagBackend S.blincs_verifybackendVerifyBackendInst) hS.verify_sound sk.p vk r (toFlagShape sk.shape)) (fun km hkm => by
      rw [hkm]; rfl)
  step with hkmsg_wp as ⟨k_msg, hk_msg⟩
  step with rust_init_salt_hasher_spec SH hSH st.k_in ctx hctx as ⟨hs22, hhs22⟩
  step with hSH.new_keyed_spec k_msg as ⟨hm0, hhm0⟩
  have ⟨hmp_len, hmp_val⟩ := msg_prefix_slice ctx hctx
  step as ⟨i4, hi4⟩
  step as ⟨s2, hs2⟩
  have hs2_len : s2.val.length = 2 := by rw [hs2, hi4]; exact hmp_len
  have hs2_val : sliceToList s2 = [0, UInt8.ofNat (sliceToList ctx).length] := by
    rw [hs2, hi4]; exact hmp_val
  step with hSH.update_spec (bytesToList k_msg) [] hm0 s2 hhm0 (by simp [hs2_len]) as ⟨hm1, hhm1⟩
  step with hSH.update_spec (bytesToList k_msg) ([] ++ sliceToList s2) hm1 ctx hhm1
    (by simp [sliceToList, hs2_len]; omega) as ⟨hm2, hhm2⟩
  refine ⟨by rw [hr, hd_salt1], hd_salt1, hlen1, ?_, ?_, rfl⟩
  · rw [hkin] at hhs22; exact hhs22
  · rw [hk_msg, hr, hd_salt1, List.nil_append, hs2_val, ← ctxFrame_nil] at hhm2; exact hhm2

theorem rust_stream_sign_pass2_update_spec {H : Type _}
    (SH : blincs.blincs_verify.backend.StreamHasher H) (hSH : SignerStreamHasherSound SH)
    (sk : blincs.params.SecretKey) (vk : Array Std.U8 24#usize)
    (opt_rand : Array Std.U8 32#usize) (ctx m1 m2 : List UInt8)
    (st : blincs.content.StreamSignPass2 H) (chunk : Slice Std.U8)
    (hst : StreamPass2Inv hSH sk vk opt_rand ctx m1 m2 st)
    (hlen : 10 + ctx.length + m2.length + chunk.val.length ≤ 1024 * (2 ^ 54 - 1)) :
    blincs.content.StreamSignPass2.update SH st chunk ⦃ st' =>
      StreamPass2Inv hSH sk vk opt_rand ctx m1 (m2 ++ sliceToList chunk) st' ⦄ := by
  rcases hst with ⟨hr, hds1, hlen1, hs2, hm, hlen2⟩
  unfold blincs.content.StreamSignPass2.update
  have hcast : (UScalar.cast .U64 (Slice.len chunk)).val = chunk.val.length := by
    rw [cast_usize_to_u64_val]; rfl
  have hbound : st.len2.val + (UScalar.cast .U64 (Slice.len chunk)).val ≤ U64.max := by scalar_tac
  rcases checked_add_u64_some st.len2 (UScalar.cast .U64 (Slice.len chunk)) hbound with ⟨next, hadd, hnext⟩
  simp only [lift, bind_ok]; rw [hadd]; dsimp only
  step with hSH.update_spec _ (saltFrame ctx m2) st.h_salt2 chunk hs2
    (by rw [saltFrame_length]; omega) as ⟨hs2', hhs2'⟩
  step with hSH.update_spec _ (ctxFrame ctx m2) st.h_msg chunk hm
    (by rw [ctxFrame_length]; omega) as ⟨hm', hhm'⟩
  refine ⟨hr, hds1, hlen1, ?_, ?_, ?_⟩
  · rw [saltFrame_append] at hhs2'; exact hhs2'
  · rw [ctxFrame_append] at hhm'; exact hhm'
  · simp [sliceToList, hnext, hcast, hlen2]

theorem rust_stream_sign_pass2_updates_spec {H : Type _}
    (SH : blincs.blincs_verify.backend.StreamHasher H) (hSH : SignerStreamHasherSound SH)
    (sk : blincs.params.SecretKey) (vk : Array Std.U8 24#usize)
    (opt_rand : Array Std.U8 32#usize) (ctx m1 m2 : List UInt8)
    (chunks : List (Slice Std.U8)) (st : blincs.content.StreamSignPass2 H)
    (hst : StreamPass2Inv hSH sk vk opt_rand ctx m1 m2 st)
    (hlen : 10 + ctx.length + m2.length + (concatSlices chunks).length ≤ 1024 * (2 ^ 54 - 1)) :
    streamSignPass2Updates SH st chunks ⦃ st' =>
      StreamPass2Inv hSH sk vk opt_rand ctx m1 (m2 ++ concatSlices chunks) st' ⦄ := by
  induction chunks generalizing m2 st with
  | nil =>
    unfold streamSignPass2Updates
    rw [concatSlices_nil, List.append_nil]
    simpa [WP.spec_ok] using hst
  | cons c cs ih =>
    unfold streamSignPass2Updates
    have hcl : (concatSlices (c :: cs)).length = c.val.length + (concatSlices cs).length := by
      simp [concatSlices_cons, sliceToList]
    step with rust_stream_sign_pass2_update_spec SH hSH sk vk opt_rand ctx m1 m2 st c hst (by omega)
      as ⟨st1, hst1⟩
    have hlen1 : 10 + ctx.length + (m2 ++ sliceToList c).length + (concatSlices cs).length ≤
        1024 * (2 ^ 54 - 1) := by simp [sliceToList]; omega
    step with ih (m2 ++ sliceToList c) st1 hst1 hlen1 as ⟨st2, hst2⟩
    simpa [concatSlices_cons, List.append_assoc] using hst2

/-- **Exact TOCTOU anti-mutation soundness & completeness for `StreamSignPass2::finalize`:**
    Never panics; returns `none` (`SignError::StreamChanged`) **iff** pass 1 and pass 2 differ
    in byte length OR `D_salt`, and otherwise returns `some (r, d_msg, x)` matching `HPRF` & `H_MSG`. -/
theorem rust_stream_sign_pass2_finalize_iff_spec {T H : Type _}
    (SH : blincs.blincs_verify.backend.StreamHasher H) (hSH : SignerStreamHasherSound SH)
    (S : blincs.backend.SignBackend T) (hS : SignBackendSound S)
    (sk : blincs.params.SecretKey) (vk : Array Std.U8 24#usize)
    (opt_rand : Array Std.U8 32#usize) (ctx m1 m2 : List UInt8)
    (st : blincs.content.StreamSignPass2 H)
    (hst : StreamPass2Inv hSH sk vk opt_rand ctx m1 m2 st) :
    let kIn := thash32 (bytesToList sk.sk_prf) (bytesToList opt_rand) 32 (UInt64.ofNat (tKdf 0x3 0))
    let dSalt1 := blake3Keyed kIn (saltFrame ctx m1)
    let dSalt2 := blake3Keyed kIn (saltFrame ctx m2)
    let rSpec := thash32 (bytesToList sk.sk_prf) (dSalt1 ++ bytesToList opt_rand) 64 (UInt64.ofNat (tKdf 0x2 0))
    let kMsg := deriveKMsgSpec (bytesToList sk.p) (bytesToList vk) rSpec (bytesToList sk.shape.raw)
    let dMsg2 := blake3Keyed kMsg (ctxFrame ctx m2)
    let xSpec2 := deriveXSpec (bytesToList sk.p) dMsg2 rSpec
    blincs.content.StreamSignPass2.finalize SH S st sk ⦃ res =>
      (res = none ↔ (m1.length ≠ m2.length ∨ dSalt1 ≠ dSalt2)) ∧
      (∀ r d_msg x, res = some (r, d_msg, x) →
        m1.length = m2.length ∧ dSalt1 = dSalt2 ∧
        bytesToList r = rSpec ∧ bytesToList d_msg = dMsg2 ∧ bytesToList x = xSpec2) ⦄ := by
  intro kIn dSalt1 dSalt2 rSpec kMsg dMsg2 xSpec2
  rcases hst with ⟨hr, hds1, hlen1, hs2, hm, hlen2⟩
  unfold blincs.content.StreamSignPass2.finalize blincs.params.SecretKey.public_seed
  step with hSH.finalize_spec kIn (saltFrame ctx m2) st.h_salt2 hs2 as ⟨d_salt2, hds2⟩
  by_cases hm_eq : m1.length = m2.length
  · have hlen_eq : st.len1 = st.len2 := UScalar.eq_of_val_eq (by omega)
    simp only [hlen_eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, lift, bind_ok]
    step with rust_ct_eq_bytes_spec (Array.to_slice st.d_salt1) (Array.to_slice d_salt2) as ⟨b, hb⟩
    have hsl1 : sliceToList (Array.to_slice st.d_salt1) = dSalt1 := by
      have h0 : sliceToList (Array.to_slice st.d_salt1) = bytesToList st.d_salt1 := by
        simp [sliceToList, bytesToList, Array.to_slice]
      rw [h0]; exact hds1
    have hsl2 : sliceToList (Array.to_slice d_salt2) = dSalt2 := by
      have h0 : sliceToList (Array.to_slice d_salt2) = bytesToList d_salt2 := by
        simp [sliceToList, bytesToList, Array.to_slice]
      rw [h0]; exact hds2
    rw [hsl1, hsl2] at hb
    by_cases hds_eq : dSalt1 = dSalt2
    · have hb1 : b = true := by rw [hb]; simp [hds_eq]
      simp only [hb1, ↓reduceIte]
      step with hSH.finalize_spec kMsg (ctxFrame ctx m2) st.h_msg hm as ⟨d_msg, hd_msg⟩
      have hx_wp : blincs.blincs_verify.verified_path.derive_x_with S.blincs_verifybackendVerifyBackendInst sk.p d_msg st.r ⦃ x =>
          bytesToList x = xSpec2 ⦄ := by
        rw [derive_x_with_bridge]
        exact WP.spec_mono (BlincsEndToEndProof.rust_derive_x_with_spec
            (toFlagBackend S.blincs_verifybackendVerifyBackendInst) hS.verify_sound sk.p d_msg st.r) (fun x hx => by
          rw [hx, hd_msg, hr]; rfl)
      step with hx_wp as ⟨x, hx⟩
      refine ⟨⟨(fun h => by cases h), (fun h => by rcases h with h1 | h2 <;> contradiction)⟩, ?_⟩
      intro r' dm' x' hsome
      cases hsome
      exact ⟨hm_eq, hds_eq, hr, hd_msg, hx⟩
    · have hb0 : b = false := by rw [hb]; simp [hds_eq]
      simp only [hb0, Bool.false_eq_true, ↓reduceIte]; apply wp_ok
      exact ⟨⟨fun _ => Or.inr hds_eq, fun _ => rfl⟩, fun _ _ _ h => by cases h⟩
  · have hlen_ne : st.len1 ≠ st.len2 := fun h => hm_eq (by have := congrArg UScalar.val h; omega)
    simp only [bne_iff_ne, ne_eq, hlen_ne, not_false_eq_true, ↓reduceIte]
    apply wp_ok
    exact ⟨⟨fun _ => Or.inl hm_eq, fun _ => rfl⟩, fun _ _ _ h => by cases h⟩

/-! ### 4. `CompactSigningKey` Two-Pass Streaming Sign + Bit-for-Bit Parity & 3-Way Chunk Round-Trip -/

private theorem option_exists_some_of_ne_none {α : Type _} {o : Option α} (h : o ≠ none) :
    ∃ t, o = some t := by
  cases o with
  | none => exact (h rfl).elim
  | some t => exact ⟨t, rfl⟩

/-- Parametric soundness & completeness of `CompactSigningKey::finish_stream_sign_into_with`:
    - If pass 1 and pass 2 differ in length or `D_salt`, returns `(false, out)` leaving `out` untouched.
    - If `m2 = m1` (even under completely different chunk splits!), returns `(true, sig)` where `sig`
      is canonical (`IsCanonicalCompactSig`) and satisfies `BlincsSpec.verifySpec = true`. -/
theorem rust_compact_finish_stream_sign_into_with_spec {T H : Type _}
    (S : blincs.backend.SignBackend T) (hS : SignBackendSound S)
    (SH : blincs.blincs_verify.backend.StreamHasher H) (hSH : SignerStreamHasherSound SH)
    (entropy : List UInt8) (csk : blincs.compact.CompactSigningKey)
    (hcsk : CompactKeyValid entropy csk)
    (opt_rand : Array Std.U8 32#usize) (ctx m1 m2 : List UInt8)
    (p2 : blincs.content.StreamSignPass2 H) (out : Array Std.U8 4756#usize)
    (hctx : ctx.length ≤ 255)
    (hp2 : StreamPass2Inv hSH csk.sk csk.vk opt_rand ctx m1 m2 p2) :
    let kIn := thash32 (bytesToList csk.sk.sk_prf) (bytesToList opt_rand) 32 (UInt64.ofNat (tKdf 0x3 0))
    let mismatch := m1.length ≠ m2.length ∨ blake3Keyed kIn (saltFrame ctx m1) ≠ blake3Keyed kIn (saltFrame ctx m2)
    (mismatch →
      blincs.compact.CompactSigningKey.finish_stream_sign_into_with S SH csk p2 out ⦃ res =>
        res = (false, out) ⦄) ∧
    (m2 = m1 →
      blincs.compact.CompactSigningKey.finish_stream_sign_into_with S SH csk p2 out ⦃ res =>
        res.1 = true ∧
        IsCanonicalCompactSig entropy (bytesToList opt_rand) ctx m1 (bytesToList res.2) ∧
        verifySpec (bytesToList csk.vk) ctx m1 (bytesToList res.2) = true ⦄) := by
  intro kIn mismatch
  have hraw : bytesToList embeddedShapeVal.raw = compactShape4 := by
    unfold embeddedShapeVal compactShape4 bytesToList; decide
  constructor
  · intro hmis
    unfold blincs.compact.CompactSigningKey.finish_stream_sign_into_with
    step with rust_stream_sign_pass2_finalize_iff_spec SH hSH S hS csk.sk csk.vk opt_rand ctx m1 m2 p2 hp2
      as ⟨o, ho_none, _⟩
    have hnone : o = none := ho_none.mpr hmis
    subst hnone; apply wp_ok; rfl
  · intro hmeq
    rw [hmeq] at hp2
    unfold blincs.compact.CompactSigningKey.finish_stream_sign_into_with
    step with rust_stream_sign_pass2_finalize_iff_spec SH hSH S hS csk.sk csk.vk opt_rand ctx m1 m1 p2 hp2
      as ⟨o, ho_none, ho_some⟩
    have ho_ne_none : o ≠ none := fun hn => by
      rcases ho_none.mp hn with h1 | h2
      · exact h1 rfl
      · exact h2 rfl
    rcases option_exists_some_of_ne_none ho_ne_none with ⟨⟨r, d_msg, x⟩, ho_eq⟩
    rw [ho_eq]; dsimp only
    have hres := ho_some r d_msg x ho_eq
    have hr := hres.1
    have hx := hres.2.2
    rcases hcsk with ⟨hcs, hsh, hP, hskTree, hskPrf, hvk, hcache0, hcache⟩
    have hr_spec : bytesToList r = hprfSpec (deriveSkPrfSpec entropy compactShape4)
        (bytesToList opt_rand) ctx m1 := by
      rw [hr, hskPrf]; rfl
    have hx_spec : bytesToList x =
        deriveXSpec (derivePSpec entropy compactShape4)
          (blake3Keyed (deriveKMsgSpec (derivePSpec entropy compactShape4)
            (compactVkSpec entropy)
            (hprfSpec (deriveSkPrfSpec entropy compactShape4)
              (bytesToList opt_rand) ctx m1) compactShape4)
            (ctxFrame ctx m1))
          (hprfSpec (deriveSkPrfSpec entropy compactShape4)
            (bytesToList opt_rand) ctx m1) := by
      rw [hx, hP, hvk, hsh, hraw, hskPrf]; rfl
    have hcsk' : CompactKeyValid entropy csk := ⟨hcs, hsh, hP, hskTree, hskPrf, hvk, hcache0, hcache⟩
    step with rust_compact_assemble_and_verify_with_spec S hS entropy csk hcsk' opt_rand
      ctx m1 r x out hctx hr_spec hx_spec as ⟨sig1, hcanon, hvs⟩
    exact ⟨hcanon, hvs⟩

private theorem listN_eq_of_toList_eq {α : Type _} : ∀ {n : Nat} {a b : Aeneas.Data.ListN.ListN α n},
    a.toList = b.toList → a = b
  | 0, .nil, .nil, _ => rfl
  | _ + 1, .cons _ _, .cons _ _, h => by
    simp only [Aeneas.Data.ListN.ListN.toList, List.cons.injEq] at h
    rw [h.1, listN_eq_of_toList_eq h.2]

def runStreamVerify [hv : Blake3CoreVerifyHost] (vk : blincs_verify.VerifyingKey) (ctx sig : Slice Std.U8)
    (chunks : List (Slice Std.U8)) : Result (core.result.Result Unit blincs_verify.VerifyError) := do
  let init ← blincs_verify.VerifyingKey.verifier vk ctx sig
  match init with
  | .Err e => ok (core.result.Result.Err e)
  | .Ok v => do
    let st1 ← BlincsStreamingProof.feedVerifier v chunks
    blincs_verify.Verifier.verify st1

/-- **CROWN JEWEL #3 — Two-Pass Streaming Rust Signer -> Bit-for-Bit Slice Parity
    & 3-Way Arbitrary-Chunk Verifier Round-Trip (INCLUDING live-extracted `backend.rs`
    `Blake3ServilBackend` AND `ServilStreamHasher` on BOTH signer and verifier sides!):**
    For EVERY single `Blake3CoreSignHost` satisfying `Blake3CoreSignSound` (the 14-hook
    functional contract for `blake3-servil-core 0.21.0`), ANY `seed`, `opt_rand`, `ctx`
    (`≤ 255 B`), message `msg`, and THREE COMPLETELY INDEPENDENT arbitrary chunk splittings
    `chunks1`, `chunks2`, `chunks3` all concatenating to `msg`:
    1. Live two-pass streaming Rust `CompactSigningKey` signing over live-extracted
       `ServilStreamHasher` (`chunks1` on pass 1, `chunks2` on pass 2) succeeds with
       `(true, sig)` — NEVER panics and NEVER falsely triggers `StreamChanged`.
    2. `sig` is **BIT-FOR-BIT IDENTICAL** to one-pass `CompactSigningKey::sign_into`.
    3. Feeding `(vk, sig)` into live one-shot `blincs_verify::VerifyingKey::verify` returns `Ok (Ok ())`.
    4. Feeding `(vk, sig)` into live streaming `blincs_verify::VerifyingKey::verifier` over `chunks3`
       and calling `Verifier::verify` returns `Ok (Ok ())`! -/
theorem rust_compact_stream_sign_then_verify_and_stream_verify_roundtrip
    [hs : Blake3CoreSignHost]
    (hCore : BlincsServilSignerProof.Blake3CoreSignSound)
    (entropy opt_rand : Array Std.U8 32#usize) (ctx msg : Slice Std.U8)
    (chunks1 chunks2 : List (Slice Std.U8))
    (chunks3 : List (Slice Std.U8))
    (out1 out2 : Array Std.U8 4756#usize)
    (hctx : ctx.val.length ≤ 255)
    (hmsg : 10 + ctx.val.length + msg.val.length ≤ 1024 * (2 ^ 54 - 1))
    (hmsg_u : 10 + ctx.val.length + msg.val.length ≤ Usize.max)
    (h1 : concatSlices chunks1 = sliceToList msg)
    (h2 : concatSlices chunks2 = sliceToList msg)
    (h3 : concatSlices chunks3 = sliceToList msg) :
    (do
      let csk ← blincs.compact.CompactSigningKey.from_embedded_entropy entropy
      let p1 ← blincs.compact.CompactSigningKey.start_stream_sign_with
        blincs.blincs_verify.backend.Blake3ServilBackend.Insts.BlincsBackendSignBackend
        blincs.blincs_verify.backend.ServilStreamHasher.Insts.Blincs_verifyBackendStreamHasher
        csk opt_rand ctx
      let p1' ← streamSignPass1Updates
        blincs.blincs_verify.backend.ServilStreamHasher.Insts.Blincs_verifyBackendStreamHasher
        p1 chunks1
      let p2 ← blincs.compact.CompactSigningKey.stream_sign_pass2_with
        blincs.blincs_verify.backend.Blake3ServilBackend.Insts.BlincsBackendSignBackend
        blincs.blincs_verify.backend.ServilStreamHasher.Insts.Blincs_verifyBackendStreamHasher
        csk p1' ctx
      let p2' ← streamSignPass2Updates
        blincs.blincs_verify.backend.ServilStreamHasher.Insts.Blincs_verifyBackendStreamHasher
        p2 chunks2
      let (okFlag, sigStream) ← blincs.compact.CompactSigningKey.finish_stream_sign_into_with
        blincs.blincs_verify.backend.Blake3ServilBackend.Insts.BlincsBackendSignBackend
        blincs.blincs_verify.backend.ServilStreamHasher.Insts.Blincs_verifyBackendStreamHasher
        csk p2' out1
      let sigSlice ← blincs.compact.CompactSigningKey.sign_into csk opt_rand ctx msg out2
      let v1 ← blincs_verify.VerifyingKey.verify csk.vk ctx msg (Array.to_slice sigStream)
      let v2 ← runStreamVerify csk.vk ctx (Array.to_slice sigStream) chunks3
      ok (okFlag, sigStream, sigSlice, v1, v2)) ⦃ res =>
        res.1 = true ∧
        res.2.1 = res.2.2.1 ∧
        res.2.2.2.1 = core.result.Result.Ok () ∧
        res.2.2.2.2 = core.result.Result.Ok () ⦄ := by
  have hS := BlincsServilSignerProof.rust_servil_sign_backend_sound hCore
  let SH := blincs.blincs_verify.backend.ServilStreamHasher.Insts.Blincs_verifyBackendStreamHasher
  let hSH := BlincsServilSignerProof.rust_servil_signer_stream_hasher_sound hCore
  step with rust_compact_from_embedded_entropy_spec hCore entropy as ⟨csk, hcsk⟩
  unfold blincs.compact.CompactSigningKey.start_stream_sign_with
  step with rust_stream_sign_pass1_new_with_spec SH hSH
    _ hS csk.sk opt_rand ctx hctx as ⟨p1, hp1⟩
  have hlen1 : 10 + (sliceToList ctx).length + ([] : List UInt8).length + (concatSlices chunks1).length ≤
      1024 * (2 ^ 54 - 1) := by rw [h1]; simp [sliceToList]; omega
  step with rust_stream_sign_pass1_updates_spec SH hSH
    csk.sk opt_rand (sliceToList ctx) [] chunks1 p1 hp1 hlen1 as ⟨p1', hp1'⟩
  rw [List.nil_append, h1] at hp1'
  unfold blincs.compact.CompactSigningKey.stream_sign_pass2_with
  step with rust_stream_sign_pass1_into_pass2_spec SH hSH
    _ hS csk.sk csk.vk opt_rand ctx (sliceToList msg) p1' hctx hp1' as ⟨p2, hp2⟩
  have hlen2 : 10 + (sliceToList ctx).length + ([] : List UInt8).length + (concatSlices chunks2).length ≤
      1024 * (2 ^ 54 - 1) := by rw [h2]; simp [sliceToList]; omega
  step with rust_stream_sign_pass2_updates_spec SH hSH
    csk.sk csk.vk opt_rand (sliceToList ctx) (sliceToList msg) [] chunks2 p2 hp2 hlen2 as ⟨p2', hp2'⟩
  rw [List.nil_append, h2] at hp2'
  step with (rust_compact_finish_stream_sign_into_with_spec _ hS
    SH hSH (bytesToList entropy) csk hcsk opt_rand
    (sliceToList ctx) (sliceToList msg) (sliceToList msg) p2' out1
    (by simp [sliceToList, hctx]) hp2').2 rfl as ⟨okFlag, sigStream, hokFlag, hcanon1, hvs1⟩
  step with rust_compact_sign_into_spec hCore (bytesToList entropy) csk hcsk opt_rand ctx msg out2 hctx hmsg hmsg_u
    as ⟨sigSlice, hcanon2, _⟩
  have hbytes_eq : bytesToList sigStream = bytesToList sigSlice :=
    isCanonicalCompactSig_unique _ _ _ _ _ _ hcanon1 hcanon2
  have hsig_eq : sigStream = sigSlice := by
    have hval_eq : sigStream.val = sigSlice.val := by
      apply List.ext_getElem
      · rw [sigStream.property, sigSlice.property]
      · intro k hk1 hk2
        have hk : k < 4756 := by rw [sigStream.property] at hk1; exact hk1
        have h1' : k < (bytesToList sigStream).length := by simp [bytesToList, sigStream.property]; exact hk
        have h2' : k < (bytesToList sigSlice).length := by simp [bytesToList, sigSlice.property]; exact hk
        have hg := congrArg (fun l => l[k]?) hbytes_eq
        rw [List.getElem?_eq_getElem h1', List.getElem?_eq_getElem h2', Option.some.injEq] at hg
        simp only [bytesToList, List.getElem_map] at hg
        exact UScalar.eq_of_val_eq (congrArg UInt8.toNat hg)
    cases sigStream with | mk l1 =>
    cases sigSlice with | mk l2 =>
    congr 1; exact listN_eq_of_toList_eq hval_eq
  have hvs_sl : verifySpec (bytesToList csk.vk) (sliceToList ctx) (sliceToList msg)
      (sliceToList (Array.to_slice sigStream)) = true := by
    simpa [sliceToList, bytesToList] using hvs1
  step with BlincsEndToEndProof.rust_verifying_key_verify_iff_spec hCore.verify csk.vk ctx msg (Array.to_slice sigStream) (by omega)
    as ⟨v1, hv1_iff⟩
  have hlen3 : 2 + ctx.val.length + (chunks3.flatMap sliceToList).length ≤ 1024 * (2 ^ 54 - 1) := by
    change 2 + ctx.val.length + (concatSlices chunks3).length ≤ _
    rw [h3]; simp [sliceToList]; omega
  have hv2_spec : runStreamVerify csk.vk ctx (Array.to_slice sigStream) chunks3 ⦃ v2 =>
      v2 = core.result.Result.Ok () ↔
        verifySpec (bytesToList csk.vk) (sliceToList ctx) (chunks3.flatMap sliceToList)
          (sliceToList (Array.to_slice sigStream)) = true ⦄ := by
    unfold runStreamVerify
    exact BlincsStreamingProof.rust_verifying_key_streaming_verifier_iff_spec hCore.verify
      csk.vk ctx (Array.to_slice sigStream) chunks3 hlen3
  step with hv2_spec as ⟨v2, hv2_iff⟩
  have hvs_stream : verifySpec (bytesToList csk.vk) (sliceToList ctx)
      (chunks3.flatMap sliceToList) (sliceToList (Array.to_slice sigStream)) = true := by
    change verifySpec (bytesToList csk.vk) (sliceToList ctx) (concatSlices chunks3) _ = true
    rw [h3]; exact hvs_sl
  exact ⟨hokFlag, hsig_eq, hv1_iff.mpr hvs_sl, hv2_iff.mpr hvs_stream⟩

/-! ### 5. Unified Frontier Cache Sizing (`cache_p_cut`, `cache_len`) Across All Shapes -/

/-- Exact soundness of `blincs::params::cache_p_cut`:
    NEVER panics and returns `h_top - min(14, h_top - 6)`, guaranteeing at least 6 sub-cut
    levels (`p_cut >= 6` whenever `h_top >= 6`) and capping frontier cache depth at `14`
    levels (`<= 256 KiB` serialized frontier) for every `h_top` (`256 KiB` for Default `[10, 22]`,
    `2 KiB` for Embedded `[9, 13]`). -/
theorem rust_cache_p_cut_spec (h_top : Std.Usize) :
    blincs.params.cache_p_cut h_top ⦃ p_cut =>
      p_cut.val = h_top.val - min (h_top.val - 6) 14 ∧
      h_top.val - p_cut.val = min (h_top.val - 6) 14 ∧
      h_top.val - p_cut.val ≤ 14 ⦄ := by
  unfold blincs.params.cache_p_cut
  have hmin6 : blincs.params.MIN_CACHE_CUT_H.val = 6 := by
    unfold blincs.params.MIN_CACHE_CUT_H; rfl
  have hmax14 : blincs.params.MAX_CACHE_LEVELS.val = 14 := by
    unfold blincs.params.MAX_CACHE_LEVELS; rfl
  by_cases hgt : h_top > blincs.params.MIN_CACHE_CUT_H
  · simp only [hgt, ↓reduceIte]
    have hgt6 : 6 < h_top.val := by have : blincs.params.MIN_CACHE_CUT_H.val < h_top.val := hgt; omega
    step as ⟨avail, havail⟩
    by_cases hlt : avail < blincs.params.MAX_CACHE_LEVELS
    · simp only [hlt, ↓reduceIte]
      have hav_lt : avail.val < 14 := by have : avail.val < blincs.params.MAX_CACHE_LEVELS.val := hlt; omega
      step as ⟨pcut, hpcut⟩
      omega
    · simp only [hlt, ↓reduceIte]
      have hav_ge : 14 ≤ avail.val := by have : ¬ (avail.val < blincs.params.MAX_CACHE_LEVELS.val) := hlt; omega
      step as ⟨pcut, hpcut⟩
      omega
  · simp only [hgt, ↓reduceIte]
    have hle6 : h_top.val ≤ 6 := by have : ¬ (blincs.params.MIN_CACHE_CUT_H.val < h_top.val) := hgt; omega
    step as ⟨pcut, hpcut⟩
    have h0 : (0#usize).val = 0 := rfl
    omega

/-- Exact soundness & 32-bit shift safety of `blincs::params::cache_len`:
    For ANY valid wire `Shape` (`ShapeValid (toFlagShape shape)`, `1 <= d <= 4, 8 <= H <= 46`),
    `cache_len` NEVER overflows or panics on 32- or 64-bit targets and returns exact
    `16 * 2 ^ min(h_top - 6, 14) ≤ 262,144` (`256 KiB` for Default `[10, 22]`, `2 KiB` for Embedded `[9, 13]`). -/
theorem rust_cache_len_spec (shape : blincs.blincs_verify.shape.Shape)
    (hvalid : BlincsShapeProof.ShapeValid (toFlagShape shape)) :
    blincs.params.cache_len shape ⦃ len =>
      let h_top := (shape.heights.val[shape.d.val - 1]'(by
        have h1 : shape.heights.val.length = (4#usize).val := shape.heights.property
        have h2 : shape.d.val ≤ 4 := hvalid.2.1
        have h3 : 1 ≤ shape.d.val := hvalid.1
        have h4 : (4#usize).val = 4 := by scalar_tac
        omega)).val
      len.val = 16 * 2 ^ (min (h_top - 6) 14) ∧ len.val ≤ 262144 ⦄ := by
  have hd1 : 1 ≤ shape.d.val := hvalid.1
  have hd4 : shape.d.val ≤ 4 := hvalid.2.1
  have hmax := usize_max_ge
  have hnb : 32 ≤ System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
  unfold blincs.params.cache_len blincs.blincs_verify.shape.Shape.layers
    blincs.blincs_verify.shape.Shape.height blincs.blincs_verify.shape.N
  have hd_cast : (UScalar.cast .Usize shape.d).val = shape.d.val := by
    have hlt_bits : shape.d.val < 2 ^ System.Platform.numBits := by
      have : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by decide) hnb
      omega
    simp [UScalar.cast_val_eq, Nat.mod_eq_of_lt hlt_bits]
  simp only [lift, bind_ok]
  step as ⟨top_idx, htop_idx⟩
  have hlt : top_idx < UScalar.cast .Usize shape.d := by
    change top_idx.val < (UScalar.cast .Usize shape.d).val; omega
  simp only [hlt, ↓reduceIte]
  step as ⟨ht_u8, hht_u8⟩
  have hht_cast : (UScalar.cast .Usize ht_u8).val = ht_u8.val := by
    have hlt_bits : ht_u8.val < 2 ^ System.Platform.numBits := by
      have : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by decide) hnb
      have : ht_u8.val < 256 := ht_u8.hBounds
      omega
    simp [UScalar.cast_val_eq, Nat.mod_eq_of_lt hlt_bits]
  step with rust_cache_p_cut_spec (UScalar.cast .Usize ht_u8) as ⟨pcut, hpcut, hdiff, hdiff14⟩
  have hpcut_le : pcut.val ≤ (UScalar.cast .Usize ht_u8).val := by omega
  step as ⟨cache_h, hcache_h⟩
  have hch_eq : cache_h.val = min (ht_u8.val - 6) 14 := by omega
  have hch_lt_nb : cache_h.val < UScalarTy.Usize.numBits := by
    have : UScalarTy.Usize.numBits = System.Platform.numBits := rfl; omega
  step as ⟨len, hlen, _⟩
  have hpow_le : 2 ^ (min (ht_u8.val - 6) 14) ≤ 16384 :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.min_le_right _ _)
  have hlen_v : len.val = 16 * 2 ^ (min (ht_u8.val - 6) 14) := by
    have hsh : len.val = (16 <<< cache_h.val) % Usize.size := hlen
    rw [Nat.shiftLeft_eq, hch_eq] at hsh
    have hlt_sz : 16 * 2 ^ (min (ht_u8.val - 6) 14) < Usize.size := by scalar_tac
    rw [hsh, Nat.mod_eq_of_lt hlt_sz]
  have hht_eq : ht_u8.val = (shape.heights.val[shape.d.val - 1]'(by
      have h1 : shape.heights.val.length = (4#usize).val := shape.heights.property
      have h4 : (4#usize).val = 4 := by scalar_tac
      omega)).val := by
    have hidx : top_idx.val = shape.d.val - 1 := by omega
    rw [hht_u8]; simp only [hidx]
  rw [hlen_v, hht_eq]
  rw [hht_eq] at hpow_le
  exact ⟨rfl, by omega⟩

end BlincsStreamingSignerProof
