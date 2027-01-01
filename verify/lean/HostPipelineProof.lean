/-
  HostPipelineProof.lean — Crown Jewel #5: Full Public-API Host Signing Pipeline Proofs
  in Lean 4.36.0 (`-DwarningAsError=true`, strictly `[propext, Classical.choice, Quot.sound]`).

  Proves on the live Charon+Aeneas extracted `--features std` Rust host signer (`BlincsHost`):
    1. `host_signing_workspace_new_spec`: `SigningWorkspace::new` constructs a `WorkspaceValid`
       workspace (eliminates external `WorkspaceValid` hypothesis).
    2. `host_top_cache_root_spec`, `host_signing_key_root_spec`, `host_signing_key_cache_bytes_spec`.
    3. `host_signature_from_bytes_spec`: `host::Signature::from_bytes` fails closed with
       `Err MalformedSignature` iff `parseHeaderSpec bytes = none`, and preserves the exact wire slice.
    4. `host_ct_eq_bytes_spec`: `params::ct_eq_bytes` computes exact byte-slice equality.
    5. `host_secret_key_derive_spec`: `params::SecretKey::derive_with` implements the exact
       two-step isolated `T_MASTER` Core Secret KDF (`0xE:5 -> 0xE:4/1/0`) and fails closed
       on any invalid 4-byte shape prefix.
    6. `host_signing_key_from_core_secret_and_cache_spec`: `host::SigningKey::from_core_secret_and_cache`
       constructs a `HostSigningKeyValid` key on valid `(core_secret, vk, cache_bytes)` and
       fails closed with `Err InvalidCache` on bad shape, wrong frontier length, or wrong VK
       (eliminates external `HostSigningKeyValid` hypothesis).
    7. `host_prepare_sign_slice_spec`: `content::prepare_sign_slice_with` computes the exact
       `(r, d_msg, x)` (eliminates external `hx_eq` hypothesis).
    8. `host_finalize_and_verify_sig_spec`: `finalize_and_verify_sig_with` returns `Ok ()` when
       all checks pass and aborts (`fail .panic`) on any glitch mismatch, malformed header,
       root mismatch, or VK mismatch.
    9. `host_assemble_and_verify_spec`: `host::SigningKey::assemble_and_verify` runs
       `assemble_once` + pre-release `ct_eq_bytes(&out[36..68], r)` + `finalize_and_verify_sig_with`
       and returns the exact wire signature + valid workspace.
   10. **Crown Jewel #5 (`rust_host_full_pipeline_verify_and_stream_verify_roundtrip`)**:
       Full zero-gap public-API pipeline from raw `core_secret`, `verifying_key`, `cache_bytes`,
       `fresh_entropy`, `ctx`, `msg`:
         `SigningWorkspace::new` -> `SigningKey::from_core_secret_and_cache` ->
         `prepare_sign_slice_with` -> `SigningKey::assemble_and_verify` ->
         BOTH live Rust `VerifyingKey::verify == Ok(())` AND live Rust streaming
         `Verifier::update* -> Verifier::verify == Ok(())` across ALL valid shapes!
-/
import Aeneas
import BlincsHostVerify
import BlincsFlagshipVerify
import BlincsSpec
import SignerSpec
import ShapeAndTweaksProof
import CodingProof
import EndToEndFlagshipProof
import StreamingVerifierProof
import ServilVerifyProof
import ServilSignerProof
import HostContract
import HostForsProof
import HostWotsTileProof
import HostHypertreeProof
import HostSignerProof

set_option linter.concreteInstances false
set_option maxHeartbeats 1600000

open Aeneas Aeneas.Std Result ControlFlow Error
open BlincsFlagshipProof BlincsSpec BlincsSignerSpec BlincsShapeProof BlincsCodingProof
open BlincsServilVerifyProof BlincsServilSignerProof
open BlincsHostProof BlincsHostForsProof BlincsHostWotsTileProof BlincsHostHypertreeProof
open BlincsHostSignerProof

namespace BlincsHostPipelineProof

/-! ### 1. Workspace, Accessors, Signature::from_bytes, and ct_eq_bytes -/

/-- `SigningWorkspace::new` always succeeds and returns a `WorkspaceValid` workspace
    (`32,768` node slots = `2 * 16,384`, `4,096` counter slots). -/
theorem host_signing_workspace_new_spec [_host : Blake3CoreHost] :
    BlincsHost.blincs.params.SigningWorkspace.new ⦃ ws => WorkspaceValid ws ⦄ := by
  unfold BlincsHost.blincs.params.SigningWorkspace.new
    BlincsHost.blincs.params.SigningWorkspace.HALF_NODES
    BlincsHost.blincs.alloc.vec.Vec.into_boxed_slice
  have hmax := host_usize_max_ge
  have hwl : (_root_.blincs_verify.shape.WOTS_LEN).val = 64 := by
    unfold _root_.blincs_verify.shape.WOTS_LEN; rfl
  step*
  · change core.array.CloneArray.clone { clone := liftFun1 core.clone.impls.CloneU8.clone }
        (Array.repeat 16#usize 0#u8) = ok (Array.repeat 16#usize 0#u8)
    have h : (core.array.CloneArray.clone { clone := liftFun1 core.clone.impls.CloneU8.clone }
        (Array.repeat 16#usize 0#u8)) ⦃ fun r => r = Array.repeat 16#usize 0#u8 ⦄ := by step*
    cases hm : core.array.CloneArray.clone { clone := liftFun1 core.clone.impls.CloneU8.clone }
        (Array.repeat 16#usize 0#u8)
    · rw [hm] at h; rw [(WP.spec_ok _).mp h]
    · rw [hm] at h; exact False.elim ((WP.spec_vis _ _).mp h)
    · rw [hm] at h; exact False.elim (WP.spec_div.mp h)
  · unfold WorkspaceValid
    refine ⟨?_, ?_⟩
    · simp [Slice.from_val, v_post1]; omega
    · simp [Slice.from_val, v1_post1]; omega

/-- `TopCache::root` returns the exact top-layer hypertree root stored at slot `1`. -/
theorem host_top_cache_root_spec [_host : Blake3CoreHost]
    (sk_tree p : List UInt8) (top_l h_top : Nat)
    (tc : BlincsHost.blincs.one_time.TopCache) (htc : TopCacheValid sk_tree p top_l h_top tc) :
    BlincsHost.blincs.one_time.TopCache.root tc ⦃ r =>
      bytesToList r = htNodeSpec sk_tree p top_l 0 h_top h_top 0 ⦄ := by
  unfold BlincsHost.blincs.one_time.TopCache.root
  rcases htc with ⟨hpc_pos, hpc_le, _, hlen, helem⟩
  have hpow : 1 ≤ 2 ^ (h_top - tc.p_cut.val) := Nat.one_le_two_pow
  step as ⟨r, hr⟩
  have h1 := helem h_top hpc_le (Nat.le_refl _) 0 (by simp)
  have hidx : 2 ^ (h_top - h_top) + 0 = 1 := by simp
  simp only [hidx] at h1
  rw [hr]; exact h1

/-- `host::SigningKey::root` returns the exact top-layer hypertree root. -/
theorem host_signing_key_root_spec [host : Blake3CoreHost]
    (hsk : BlincsHost.blincs.host.SigningKey) (hvalid : HostSigningKeyValid hsk) :
    BlincsHost.blincs.host.SigningKey.root hsk ⦃ r =>
      bytesToList r =
        htNodeSpec (bytesToList hsk.sk.sk_tree) (bytesToList hsk.sk.p)
          (hsk.sk.shape.d.val - 1) 0
          ((shapeToSpec hsk.sk.shape).heights.getD (hsk.sk.shape.d.val - 1) 0)
          ((shapeToSpec hsk.sk.shape).heights.getD (hsk.sk.shape.d.val - 1) 0) 0 ⦄ := by
  unfold BlincsHost.blincs.host.SigningKey.root
  exact host_top_cache_root_spec _ _ _ _ hsk.top_cache hvalid.top_cache_valid

/-- `host::SigningKey::cache_bytes` exports the exact `2^(h_top - p_cut) * 16` frontier bytes. -/
theorem host_signing_key_cache_bytes_spec [_host : Blake3CoreHost]
    (hsk : BlincsHost.blincs.host.SigningKey) (hvalid : HostSigningKeyValid hsk) :
    let top_l := hsk.sk.shape.d.val - 1
    let h_top := (shapeToSpec hsk.sk.shape).heights.getD top_l 0
    BlincsHost.blincs.host.SigningKey.cache_bytes hsk ⦃ fb =>
      fb.val.length = 2 ^ (h_top - hsk.top_cache.p_cut.val) * 16 ∧
      ∀ u (_hu : u < 2 ^ (h_top - hsk.top_cache.p_cut.val)),
        ((sliceToList fb).drop (u * 16)).take 16 =
          htNodeSpec (bytesToList hsk.sk.sk_tree) (bytesToList hsk.sk.p)
            top_l 0 h_top hsk.top_cache.p_cut.val u ⦄ := by
  unfold BlincsHost.blincs.host.SigningKey.cache_bytes
  exact host_top_cache_export_frontier_spec hsk.top_cache hvalid.top_cache_valid

/-- `host::Signature::from_bytes` is fail-closed: it returns `Err ()` (`MalformedSignature`)
    if and only if `parseHeaderSpec (sliceToList bytes) = none`, and otherwise returns `Ok s`
    preserving the exact wire byte slice. -/
theorem host_signature_from_bytes_spec [_host : Blake3CoreHost] (bytes : Slice Std.U8) :
    BlincsHost.blincs.host.Signature.from_bytes bytes ⦃ res =>
      match BlincsSpec.parseHeaderSpec (sliceToList bytes) with
      | none => res = core.result.Result.Err ()
      | some _ => ∃ s, res = core.result.Result.Ok s ∧ sliceToList s = sliceToList bytes ⦄ := by
  unfold BlincsHost.blincs.host.Signature.from_bytes
    BlincsHost.blincs.blincs_verify.verified_path.parse_and_validate_header
    BlincsHost.blincs.alloc.vec.Vec.into_boxed_slice
  have hparse0 :
      (do
        let opt ← _root_.blincs_verify.verified_path.parse_and_validate_header bytes
        ok (Option.map BlincsHost.blincs.fromVerifyParsedHeader opt)) ⦃ o =>
        match o with
        | none => BlincsSpec.parseHeaderSpec (sliceToList bytes) = none
        | some _ => ∃ ph, BlincsSpec.parseHeaderSpec (sliceToList bytes) = some ph ⦄ := by
    refine res_bind (rust_parse_and_validate_header_spec bytes) ?_
    intro opt hopt
    apply wp_ok
    cases opt with
    | none => exact hopt
    | some hdr => exact ⟨_, hopt.2.2⟩
  refine res_bind hparse0 ?_
  intro o ho
  cases o with
  | none =>
    simp only [ho]
    unfold core.option.Option.ok_or
      core.result.Result.Insts.CoreOpsTry.branch
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
    simp [core.convert.FromSame.from]
  | some _ =>
    rcases ho with ⟨ph, hparse⟩
    simp only [hparse]
    unfold core.option.Option.ok_or
      core.result.Result.Insts.CoreOpsTry.branch
    simp only [bind_ok]
    step as ⟨v, hv⟩
    refine ⟨Slice.from v.val v.property, rfl, ?_⟩
    unfold sliceToList
    have hv_val : v.val = bytes.val := by rw [hv]; rfl
    rw [Slice.from_val, hv_val]

private theorem u8_or_xor_zero_iff (d x y : Std.U8) :
    (d ||| (x ^^^ y)) = 0#u8 ↔ d = 0#u8 ∧ x = y := by
  constructor
  · intro h
    have hbv : d.bv ||| (x.bv ^^^ y.bv) = 0#8 := congrArg UScalar.bv h
    have hd : d.bv = 0#8 := by
      apply BitVec.eq_of_getLsbD_eq; intro i _
      have hi := congrArg (fun b : BitVec 8 => b.getLsbD i) hbv
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hi
      simpa using hi.1
    have hxy : x.bv ^^^ y.bv = 0#8 := by
      apply BitVec.eq_of_getLsbD_eq; intro i _
      have hi := congrArg (fun b : BitVec 8 => b.getLsbD i) hbv
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hi
      simpa using hi.2
    have hxeq : x.bv = y.bv := by
      apply BitVec.eq_of_getLsbD_eq; intro i _
      have hi := congrArg (fun b : BitVec 8 => b.getLsbD i) hxy
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hi
      cases hx : x.bv.getLsbD i <;> cases hy : y.bv.getLsbD i <;> simp_all
    exact ⟨UScalar.eq_of_val_eq (congrArg BitVec.toNat hd),
      UScalar.eq_of_val_eq (congrArg BitVec.toNat hxeq)⟩
  · rintro ⟨rfl, rfl⟩
    apply UScalar.eq_of_val_eq
    have hbv : (0#u8 ||| (x ^^^ x)).bv = (0#u8).bv := by
      apply BitVec.eq_of_getLsbD_eq; intro i _
      simp [UScalar.bv_xor]
    exact congrArg BitVec.toNat hbv

/-- `params::ct_eq_bytes` computes exact byte-slice equality (`a = b` as byte lists). -/
theorem host_ct_eq_bytes_spec [_host : Blake3CoreHost] (a b : Slice Std.U8) :
    BlincsHost.blincs.params.ct_eq_bytes a b ⦃ eq =>
      eq = decide (sliceToList a = sliceToList b) ⦄ := by
  unfold BlincsHost.blincs.params.ct_eq_bytes BlincsHost.blincs.core.hint.black_box
  have hmax := host_usize_max_ge
  by_cases hlen : Slice.len a = Slice.len b
  · have hne : (Slice.len a != Slice.len b) = false := by simp [hlen]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have hlen_val : a.val.length = b.val.length := by
      have := congrArg UScalar.val hlen; simpa [Slice.len_val] using this
    have hloop :
        BlincsHost.blincs.params.ct_eq_bytes_loop a b 0#u8 0#usize ⦃ diff =>
          (diff = 0#u8) ↔ ∀ k (hk : k < a.val.length),
            a.val[k]'hk = b.val[k]'(by omega) ⦄ := by
      unfold BlincsHost.blincs.params.ct_eq_bytes_loop
      apply loop.spec_decr_nat
        (inv := fun st => ∃ (hi : st.2.val ≤ a.val.length),
          (st.1 = 0#u8) ↔ ∀ k (hk : k < st.2.val),
            a.val[k]'(by omega) = b.val[k]'(by omega))
        (measure := fun st => a.val.length - st.2.val)
      · rintro ⟨diff, i⟩ ⟨hi, hinv⟩
        dsimp only at hi hinv
        unfold BlincsHost.blincs.params.ct_eq_bytes_loop.body
        by_cases hlt : i < Slice.len a
        · simp only [hlt, ↓reduceIte]
          have hilt : i.val < a.val.length := by
            have : i.val < (Slice.len a).val := hlt; simpa [Slice.len_val] using this
          have hia : i.val < a.val.length := hilt
          have hib : i.val < b.val.length := by omega
          have hi_lt_max : i.val < Usize.max := by
            have := a.property; omega
          step*
          refine ⟨⟨by omega, ?_⟩, by omega⟩
          have hd_eq : diff1 = diff ||| (i2 ^^^ i3) :=
            UScalar.eq_of_val_eq (congrArg BitVec.toNat (by rw [diff1_post1, i4_post1]; rfl))
          rw [hd_eq, u8_or_xor_zero_iff, hinv, i2_post, i3_post]
          constructor
          · rintro ⟨hprev, hcur⟩ k hk
            by_cases hki : k < i.val
            · exact hprev k hki
            · have : k = i.val := by omega
              subst this; exact hcur
          · intro hall
            exact ⟨fun k hk => hall k (by omega), hall i.val (by omega)⟩
        · simp only [hlt, ↓reduceIte]; apply wp_ok
          have hige : a.val.length ≤ i.val := by
            have : ¬ (i.val < (Slice.len a).val) := hlt; simpa [Slice.len_val] using this
          have hieq : i.val = a.val.length := by omega
          simpa [hieq] using hinv
      · exact ⟨Nat.zero_le _, by simp⟩
    refine res_bind hloop ?_
    intro diff hdiff
    simp only [bind_ok]
    apply wp_ok
    have hiff : (diff = 0#u8) ↔ sliceToList a = sliceToList b := by
      rw [hdiff]
      constructor
      · intro hall
        unfold sliceToList
        apply List.ext_getElem (by simp [hlen_val])
        intro k hk1 _
        simp only [List.getElem_map]
        exact congrArg u8ToUInt8 (hall k (by simpa using hk1))
      · intro heq k hk
        have hget := congrArg (fun l => l[k]?) heq
        simp only [sliceToList, List.getElem?_map, List.getElem?_eq_getElem hk,
          List.getElem?_eq_getElem (by omega : k < b.val.length), Option.map_some,
          Option.some.injEq] at hget
        exact UScalar.eq_of_val_eq (by
          have := congrArg UInt8.toNat hget
          simpa [u8ToUInt8] using this)
    by_cases h0 : diff = 0#u8
    · simp [h0, hiff.mp h0]
    · simp [h0, mt hiff.mpr h0]
  · have hne : (Slice.len a != Slice.len b) = true := by simp [hlen]
    simp only [hne, ↓reduceIte]; apply wp_ok
    have hne_list : sliceToList a ≠ sliceToList b := by
      intro heq
      have hl := congrArg List.length heq
      simp only [sliceToList_length] at hl
      exact hlen (UScalar.eq_of_val_eq (by simpa [Slice.len_val] using hl))
    simp [hne_list]

/-! ### 2. `BlincsHost` `Blake3ServilBackend` Bridge & Core Secret KDF (`SecretKey::derive_with`) -/

private theorem host_toVerifyBackend_servil_eq [host : Blake3CoreHost] :
    BlincsHost.blincs.toVerifyBackend
      BlincsHost.blincs.blincs_verify.backend.Blake3ServilBackend.Insts.Blincs_verifyBackendVerifyBackend =
    _root_.blincs_verify.backend.Blake3ServilBackend.Insts.Blincs_verifyBackendVerifyBackend := rfl

private theorem host_sign_thash32_single_wp {N : Std.Usize} [host : Blake3CoreHost]
    (hCore : Blake3CoreHostSound)
    (key : Array Std.U8 32#usize) (input : Array Std.U8 N) (ctr : Std.U64)
    (hN : N.val ≤ 64) :
    (do
      let c ← BlincsHost.blincs.blake3_servil_core.throughput.Compressor.new
        (BlincsHost.blincs.blake3_servil_core.Mode.Keyed key)
      let c1 ← BlincsHost.blincs.blake3_servil_core.throughput.Compressor.on_this_core c
      let s ← lift (Array.to_slice input)
      let h ← BlincsHost.blincs.blake3_servil_core.throughput.Compressor.compress_at c1 s ctr
      BlincsHost.blincs.blake3_servil_core.Hash.as_bytes h) ⦃ out =>
      bytesToList out = BlincsSpec.thash32 (bytesToList key) (bytesToList input) (UInt32.ofNat N.val) (u64ToUInt64 ctr) ⦄ := by
  unfold BlincsHost.blincs.blake3_servil_core.throughput.Compressor.new blincsHostToVerifyMode
    BlincsHost.blincs.blake3_servil_core.throughput.Compressor.on_this_core
    BlincsHost.blincs.blake3_servil_core.throughput.Compressor.compress_at
    BlincsHost.blincs.blake3_servil_core.Hash.as_bytes
  step with hCore.sign.verify.compressor_new_keyed key as ⟨c, hc⟩
  step with hCore.sign.verify.compressor_on_this_core c (.keyed (bytesToList key)) hc as ⟨c1, hc1⟩
  step as ⟨s, hs⟩
  have hsl : s.val.length = N.val := by rw [hs]; simp [Array.to_slice, input.property]
  step with hCore.sign.verify.compressor_compress_at_keyed c1 (bytesToList key) s ctr hc1 (by omega)
    as ⟨h, hh⟩
  step with hCore.sign.verify.hash_as_bytes_spec h _ hh (thash32_length _ _ _ _) as ⟨out, hout⟩
  have hs_bytes : sliceToList s = bytesToList input := by
    unfold sliceToList bytesToList; rw [hs]; simp [Array.to_slice]
  rw [hout, hsl, hs_bytes]

private theorem host_servil_thash32_in0_spec [host : Blake3CoreHost] (hCore : Blake3CoreHostSound)
    (key : Array Std.U8 32#usize) (ctr : Std.U64) :
    BlincsHost.blincs.blincs_verify.backend.Blake3ServilBackend.Insts.BlincsBackendSignBackend.thash32_in0
      key ctr ⦃ out =>
      bytesToList out = BlincsSpec.thash32 (bytesToList key) [] 0 (u64ToUInt64 ctr) ⦄ := by
  unfold BlincsHost.blincs.blincs_verify.backend.Blake3ServilBackend.Insts.BlincsBackendSignBackend.thash32_in0
  refine res_mono (host_sign_thash32_single_wp hCore key (Std.Array.empty Std.U8) ctr (by decide)) ?_
  intro out hout
  have hempty : bytesToList (Std.Array.empty Std.U8) = [] := rfl
  have h0 : UInt32.ofNat (0#usize).val = 0 := rfl
  simpa [hempty, h0] using hout

private theorem host_servil_thash32_in4_spec [host : Blake3CoreHost] (hCore : Blake3CoreHostSound)
    (key : Array Std.U8 32#usize) (input : Array Std.U8 4#usize) (ctr : Std.U64) :
    BlincsHost.blincs.blincs_verify.backend.Blake3ServilBackend.Insts.BlincsBackendSignBackend.thash32_in4
      key input ctr ⦃ out =>
      bytesToList out = BlincsSpec.thash32 (bytesToList key) (bytesToList input) 4 (u64ToUInt64 ctr) ⦄ := by
  unfold BlincsHost.blincs.blincs_verify.backend.Blake3ServilBackend.Insts.BlincsBackendSignBackend.thash32_in4
  have h4 : UInt32.ofNat (4#usize).val = 4 := rfl
  simpa [h4] using host_sign_thash32_single_wp hCore key input ctr (by decide)

private theorem host_servil_thash32_in32_spec [host : Blake3CoreHost] (hCore : Blake3CoreHostSound)
    (key input : Array Std.U8 32#usize) (ctr : Std.U64) :
    BlincsHost.blincs.blincs_verify.backend.Blake3ServilBackend.Insts.BlincsBackendSignBackend.thash32_in32
      key input ctr ⦃ out =>
      bytesToList out = BlincsSpec.thash32 (bytesToList key) (bytesToList input) 32 (u64ToUInt64 ctr) ⦄ := by
  unfold BlincsHost.blincs.blincs_verify.backend.Blake3ServilBackend.Insts.BlincsBackendSignBackend.thash32_in32
  have h32 : UInt32.ofNat (32#usize).val = 32 := rfl
  simpa [h32] using host_sign_thash32_single_wp hCore key input ctr (by decide)

private theorem host_servil_hash_d_salt_framed_spec [host : Blake3CoreHost] (hCore : Blake3CoreHostSound)
    (k_in : Array Std.U8 32#usize) (ctx msg : Slice Std.U8)
    (hctx : ctx.val.length ≤ 255) (htot : 10 + ctx.val.length + msg.val.length ≤ Usize.max) :
    BlincsHost.blincs.blincs_verify.backend.Blake3ServilBackend.Insts.BlincsBackendSignBackend.hash_d_salt_framed
      k_in ctx msg ⦃ out =>
      bytesToList out =
        BlincsSpec.blake3Keyed (bytesToList k_in) (saltFrame (sliceToList ctx) (sliceToList msg)) ⦄ := by
  unfold BlincsHost.blincs.blincs_verify.backend.Blake3ServilBackend.Insts.BlincsBackendSignBackend.hash_d_salt_framed
  step as ⟨len_u8, hlen_u8⟩
  step as ⟨hdr_s, hhdr_s⟩
  have hhdr_len : hdr_s.val.length = 10 := by rw [hhdr_s]; simp [Array.make]
  step with rust_backend_hash_framed_spec hCore.sign.verify k_in hdr_s ctx msg (by omega) as ⟨out, hout⟩
  rw [hout]
  congr 1
  unfold saltFrame ctxFrame
  have hctx_len : (sliceToList ctx).length = ctx.val.length := sliceToList_length ctx
  have hcast : u8ToUInt8 len_u8 = UInt8.ofNat (sliceToList ctx).length := by
    have hv : len_u8.val = ctx.val.length := by
      have : len_u8.val = (Slice.len ctx).val % 2 ^ UScalarTy.U8.numBits := by
        rw [hlen_u8, UScalar.cast_val_eq]
      have h8 : UScalarTy.U8.numBits = 8 := rfl
      have hcl : (Slice.len ctx).val = ctx.val.length := Slice.len_val ctx
      rw [h8, hcl] at this
      rw [this, Nat.mod_eq_of_lt (by omega)]
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change len_u8.val = (sliceToList ctx).length % 256
    rw [hv, hctx_len, Nat.mod_eq_of_lt (by omega)]
  have hhdr_eq : sliceToList hdr_s =
      [0, 0, 0, 0, 0, 0, 0, 0, 0, UInt8.ofNat (sliceToList ctx).length] := by
    unfold sliceToList
    rw [hhdr_s]
    have h0 : u8ToUInt8 0#u8 = 0 := rfl
    have h1 : u8ToUInt8 len_u8 = UInt8.ofNat (List.map u8ToUInt8 ctx.val).length := hcast
    simp [Array.make, Array.to_slice, h0, h1]
  rw [hhdr_eq]
  simp [List.replicate]

private theorem host_servil_ct_eq_16_spec [_host : Blake3CoreHost]
    (a b : Array Std.U8 16#usize) :
    BlincsHost.blincs.blincs_verify.backend.Blake3ServilBackend.Insts.BlincsBackendSignBackend.ct_eq_16
      a b ⦃ eq => eq = decide (bytesToList a = bytesToList b) ⦄ := by
  unfold BlincsHost.blincs.blincs_verify.backend.Blake3ServilBackend.Insts.BlincsBackendSignBackend.ct_eq_16
    BlincsHost.blincs.core.hint.black_box
  have hmax := host_usize_max_ge
  have ha16 : a.val.length = 16 := a.property
  have hb16 : b.val.length = 16 := b.property
  have hloop :
      BlincsHost.blincs.blincs_verify.backend.Blake3ServilBackend.Insts.BlincsBackendSignBackend.ct_eq_16_loop
        a b 0#u8 0#usize ⦃ diff =>
        (diff = 0#u8) ↔ ∀ k (hk : k < 16),
          a.val[k]'(by omega) = b.val[k]'(by omega) ⦄ := by
    unfold BlincsHost.blincs.blincs_verify.backend.Blake3ServilBackend.Insts.BlincsBackendSignBackend.ct_eq_16_loop
    apply loop.spec_decr_nat
      (inv := fun st => ∃ (hi : st.2.val ≤ 16),
        (st.1 = 0#u8) ↔ ∀ k (hk : k < st.2.val),
          a.val[k]'(by omega) = b.val[k]'(by omega))
      (measure := fun st => 16 - st.2.val)
    · rintro ⟨diff, i⟩ ⟨hi, hinv⟩
      dsimp only at hi hinv
      unfold BlincsHost.blincs.blincs_verify.backend.Blake3ServilBackend.Insts.BlincsBackendSignBackend.ct_eq_16_loop.body
      by_cases hlt : i < 16#usize
      · simp only [hlt, ↓reduceIte]
        have hilt : i.val < 16 := hlt
        step*
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        have hd_eq : diff1 = diff ||| (i1 ^^^ i2) :=
          UScalar.eq_of_val_eq (congrArg BitVec.toNat (by rw [diff1_post1, i3_post1]; rfl))
        rw [hd_eq, u8_or_xor_zero_iff, hinv, i1_post, i2_post]
        constructor
        · rintro ⟨hprev, hcur⟩ k hk
          by_cases hki : k < i.val
          · exact hprev k hki
          · have : k = i.val := by omega
            subst this; exact hcur
        · intro hall
          exact ⟨fun k hk => hall k (by omega), hall i.val (by omega)⟩
      · simp only [hlt, ↓reduceIte]; apply wp_ok
        have hige : 16 ≤ i.val := by have : ¬ (i.val < 16) := hlt; omega
        have hieq : i.val = 16 := by omega
        simpa [hieq] using hinv
    · exact ⟨Nat.zero_le _, by simp⟩
  refine res_bind hloop ?_
  intro diff hdiff
  simp only [bind_ok]
  apply wp_ok
  have hiff : (diff = 0#u8) ↔ bytesToList a = bytesToList b := by
    rw [hdiff]
    constructor
    · intro hall
      apply bytesToList_ext 16 (by simp) (by simp)
      intro k hk
      simp only [bytesToList, List.getElem_map]
      exact congrArg u8ToUInt8 (hall k hk)
    · intro heq k hk
      have hget := congrArg (fun l => l[k]?) heq
      have h1 : (bytesToList a)[k]? = some (u8ToUInt8 (a.val[k]'(by omega))) := by
        simp [bytesToList, List.getElem?_eq_getElem (by omega : k < a.val.length)]
      have h2 : (bytesToList b)[k]? = some (u8ToUInt8 (b.val[k]'(by omega))) := by
        simp [bytesToList, List.getElem?_eq_getElem (by omega : k < b.val.length)]
      rw [h1, h2, Option.some.injEq] at hget
      exact UScalar.eq_of_val_eq (by
        have := congrArg UInt8.toNat hget; simpa [u8ToUInt8] using this)
  by_cases h0 : diff = 0#u8
  · simp [h0, hiff.mp h0]
  · simp [h0, mt hiff.mpr h0]

private theorem host_t_kdf_const (dom : Std.U8) (tag : Std.U64)
    (hd : dom.val < 16) (ht : tag.val < 2 ^ 47) :
    BlincsHost.blincs.blincs_verify.shape.t_kdf dom tag ⦃ c =>
      u64ToUInt64 c = UInt64.ofNat (BlincsSpec.tKdf dom.val tag.val) ⦄ :=
  res_mono (rust_shape_t_kdf_spec dom tag hd ht) (fun _ h => h.1)

/-- `params::SecretKey::derive_with` (under `Blake3ServilBackend`) implements the exact
    two-step isolated `T_MASTER` Core Secret KDF (`0xE:5 -> 0xE:4/1/0`) and fails closed
    with `InvalidCoreSecret::InvalidShape` iff the 4-byte shape prefix is invalid. -/
theorem host_secret_key_derive_spec [host : Blake3CoreHost] (hCore : Blake3CoreHostSound)
    (core_secret : Array Std.U8 36#usize) :
    let raw4 := (bytesToList core_secret).take 4
    let ent := (bytesToList core_secret).drop 4
    BlincsHost.blincs.params.SecretKey.derive_with
      BlincsHost.blincs.blincs_verify.backend.Blake3ServilBackend.Insts.BlincsBackendSignBackend
      core_secret ⦃ res =>
      match BlincsSpec.shapeFromBytes raw4 with
      | none => ∃ e, res = core.result.Result.Err (BlincsHost.blincs.params.InvalidCoreSecret.InvalidShape e)
      | some sh =>
        ∃ sk, res = core.result.Result.Ok sk ∧
          ShapeValid sk.shape ∧
          shapeToSpec sk.shape = sh ∧
          BlincsSpec.shapeFromBytes (bytesToList sk.shape.raw) = some sh ∧
          bytesToList sk.shape.raw = raw4 ∧
          bytesToList sk.core_secret = bytesToList core_secret ∧
          bytesToList sk.p = derivePSpec ent raw4 ∧
          bytesToList sk.sk_tree = deriveSkTreeSpec ent raw4 ∧
          bytesToList sk.sk_prf = deriveSkPrfSpec ent raw4 ⦄ := by
  intro raw4 ent
  unfold BlincsHost.blincs.params.SecretKey.derive_with
  have hmax := host_usize_max_ge
  have hcs36 : core_secret.val.length = 36 := core_secret.property
  step as ⟨b0, hb0⟩; step as ⟨b1, hb1⟩; step as ⟨b2, hb2⟩; step as ⟨b3, hb3⟩
  let arr4 : Array Std.U8 4#usize := Array.make 4#usize [b0, b1, b2, b3]
  have harr4_eq : bytesToList arr4 = raw4 := by
    apply bytesToList_ext 4 (by simp) (by simp [raw4, bytesToList, hcs36])
    intro k hk4
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;>
      simp [arr4, raw4, bytesToList, Array.make, hb0, hb1, hb2, hb3]
  refine res_bind (rust_shape_from_bytes_spec arr4) ?_
  intro r hr
  cases r with
  | Err e =>
    rw [harr4_eq] at hr
    simp only [hr]
    apply wp_ok; exact ⟨e, rfl⟩
  | Ok s =>
    rcases hr with ⟨hsv, hsf⟩
    rw [harr4_eq] at hsf
    simp only [hsf]
    have hraw_eq : bytesToList s.raw = raw4 := by
      have h1 : ∀ (x : List UInt8) (sh : ShapeSpec), shapeFromBytes x = some sh → sh.raw = x := by
        intro x sh hx
        simp [shapeFromBytes] at hx
        exact congrArg ShapeSpec.raw hx.2.2.2.2.2.2.2.2.2.2.symm
      exact (by simpa [shapeToSpec] using (h1 raw4 (shapeToSpec s) hsf))
    -- Loop extracting `entropy = core_secret[4..36]`.
    have hloop_ent :
        BlincsHost.blincs.params.SecretKey.derive_with_loop core_secret (Array.repeat 32#usize 0#u8) 0#usize ⦃ e1 =>
          bytesToList e1 = ent ⦄ := by
      unfold BlincsHost.blincs.params.SecretKey.derive_with_loop
      have hloop_raw :
          loop (fun (st : Array Std.U8 32#usize × Std.Usize) =>
            BlincsHost.blincs.params.SecretKey.derive_with_loop.body core_secret st.1 st.2)
            (Array.repeat 32#usize 0#u8, 0#usize) ⦃ e1 =>
            ∀ k (hk : k < 32),
              e1.val[k]'(by have : e1.val.length = 32 := e1.property; omega) = core_secret.val[4 + k]'(by omega) ⦄ := by
        apply loop.spec_decr_nat
          (inv := fun (st : Array Std.U8 32#usize × Std.Usize) => ∃ (hi : st.2.val ≤ 32),
            ∀ k (hk : k < st.2.val),
              st.1.val[k]'(by have : st.1.val.length = 32 := st.1.property; omega) =
                core_secret.val[4 + k]'(by omega))
          (measure := fun (st : Array Std.U8 32#usize × Std.Usize) => 32 - st.2.val)
        · rintro ⟨e_acc, i⟩ ⟨hi, hinv⟩
          dsimp only at hi hinv
          unfold BlincsHost.blincs.params.SecretKey.derive_with_loop.body
            BlincsHost.blincs.params.ENTROPY_LEN
          by_cases hlt : i < 32#usize
          · simp only [hlt, ↓reduceIte]
            have hilt : i.val < 32 := hlt
            step*
            refine ⟨⟨by omega, ?_⟩, by omega⟩
            intro k hk
            by_cases hki : k < i.val
            · rw [a_post]; simp [List.getElem_set_ne (by omega : i.val ≠ k)]; exact hinv k hki
            · have : k = i.val := by omega
              subst this; rw [a_post]; simp [i2_post, i1_post]
          · simp only [hlt, ↓reduceIte]; apply wp_ok
            have hige : 32 ≤ i.val := by have : ¬ (i.val < 32) := hlt; omega
            have hieq : i.val = 32 := by omega
            simpa [hieq] using hinv
        · exact ⟨Nat.zero_le _, by simp⟩
      refine res_mono hloop_raw ?_
      intro e1 he1
      have he1_32 : e1.val.length = 32 := e1.property
      apply bytesToList_ext 32 (by simp) (by simp [ent, bytesToList, hcs36])
      intro k hk
      simp only [bytesToList, ent, List.getElem_drop, List.getElem_map]
      exact congrArg u8ToUInt8 (he1 k hk)
    refine res_bind hloop_ent ?_
    intro entropy1 hent1
    -- Unfold `from_parts_with` and `pack_core_secret`.
    unfold BlincsHost.blincs.params.SecretKey.from_parts_with
      BlincsHost.blincs.params.pack_core_secret
      BlincsHost.blincs.blincs_verify.shape.Shape.to_bytes
      _root_.blincs_verify.shape.Shape.to_bytes
    simp only [bind_ok]
    let sh4_a : Array Std.U8 4#usize := s.raw
    have hsh4_raw : bytesToList sh4_a = raw4 := hraw_eq
    have hsh4_len : sh4_a.val.length = 4 := sh4_a.property
    -- `pack_core_secret` copies `shape4[0..4]` and `entropy1[0..32]` back into `core_secret[0..36]`.
    step as ⟨c0, hc0⟩; step as ⟨o1, ho1⟩
    step as ⟨c1, hc1⟩; step as ⟨o2, ho2⟩
    step as ⟨c2, hc2⟩; step as ⟨o3, ho3⟩
    step as ⟨c3, hc3⟩; step as ⟨o4, ho4⟩
    have ho4_len : o4.val.length = 36 := o4.property
    have ho4_pref : ∀ k (hk : k < 4),
        o4.val[k]'(by omega) = core_secret.val[k]'(by omega) := by
      intro k hk
      have hsh4_idx : ∀ j (hj : j < 4), sh4_a.val[j]'(by omega) =
          core_secret.val[j]'(by omega) := by
        intro j hj
        have hget := congrArg (fun l => l[j]?) hsh4_raw
        have hjl : (bytesToList sh4_a)[j]? = some (u8ToUInt8 (sh4_a.val[j]'(by omega))) := by
          simp [bytesToList, List.getElem?_eq_getElem (by omega : j < sh4_a.val.length)]
        have hjr : raw4[j]? = some (u8ToUInt8 (core_secret.val[j]'(by omega))) := by
          simp [raw4, bytesToList, hj]
        rw [hjl, hjr, Option.some.injEq] at hget
        exact UScalar.eq_of_val_eq (by
          have := congrArg UInt8.toNat hget; simpa [u8ToUInt8] using this)
      have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hcases with rfl | rfl | rfl | rfl <;>
        simp [ho4, ho3, ho2, ho1, hc0, hc1, hc2, hc3] <;> exact hsh4_idx _ (by omega)
    have hloop_pack :
        BlincsHost.blincs.params.pack_core_secret_loop entropy1 o4 0#usize ⦃ cs_out =>
          bytesToList cs_out = bytesToList core_secret ⦄ := by
      unfold BlincsHost.blincs.params.pack_core_secret_loop
      have he1_32 : entropy1.val.length = 32 := entropy1.property
      have hloop_raw :
          loop (fun (st : Array Std.U8 36#usize × Std.Usize) =>
            BlincsHost.blincs.params.pack_core_secret_loop.body entropy1 st.1 st.2)
            (o4, 0#usize) ⦃ cs_out =>
            (∀ k (hk : k < 4),
              cs_out.val[k]'(by have : cs_out.val.length = 36 := cs_out.property; omega) = core_secret.val[k]'(by omega)) ∧
            (∀ k (hk : k < 32),
              cs_out.val[4 + k]'(by have : cs_out.val.length = 36 := cs_out.property; omega) =
                entropy1.val[k]'(by omega)) ⦄ := by
        apply loop.spec_decr_nat
          (inv := fun (st : Array Std.U8 36#usize × Std.Usize) => ∃ (hi : st.2.val ≤ 32),
            (∀ k (hk : k < 4),
              st.1.val[k]'(by have : st.1.val.length = 36 := st.1.property; omega) = core_secret.val[k]'(by omega)) ∧
            (∀ k (hk : k < st.2.val),
              st.1.val[4 + k]'(by have : st.1.val.length = 36 := st.1.property; omega) =
                entropy1.val[k]'(by omega)))
          (measure := fun (st : Array Std.U8 36#usize × Std.Usize) => 32 - st.2.val)
        · rintro ⟨out_a, i⟩ ⟨hi, hp0, hpe⟩
          dsimp only at hi hp0 hpe
          unfold BlincsHost.blincs.params.pack_core_secret_loop.body
            BlincsHost.blincs.params.ENTROPY_LEN
          by_cases hlt : i < 32#usize
          · simp only [hlt, ↓reduceIte]
            have hilt : i.val < 32 := hlt
            step*
            refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
            · intro k hk
              rw [a_post]; simp [i2_post, List.getElem_set_ne (by omega : 4 + i.val ≠ k)]; exact hp0 k hk
            · intro k hk
              by_cases hki : k < i.val
              · rw [a_post]; simp [i2_post, List.getElem_set_ne (by omega : 4 + i.val ≠ 4 + k)]; exact hpe k hki
              · have : k = i.val := by omega
                subst this; rw [a_post]; simp [i2_post, i1_post]
          · simp only [hlt, ↓reduceIte]; apply wp_ok
            have hige : 32 ≤ i.val := by have : ¬ (i.val < 32) := hlt; omega
            have hieq : i.val = 32 := by omega
            exact ⟨hp0, by simpa [hieq] using hpe⟩
        · exact ⟨Nat.zero_le _, ho4_pref, by simp⟩
      refine res_mono hloop_raw ?_
      rintro cs_out ⟨hp0, hpe⟩
      have hcs_out36 : cs_out.val.length = 36 := cs_out.property
      apply List.ext_getElem (by simp [bytesToList, hcs_out36, hcs36])
      intro k hk1 _
      have hk36 : k < 36 := by simp [bytesToList, hcs_out36] at hk1; exact hk1
      by_cases hk4 : k < 4
      · simp only [bytesToList, List.getElem_map]; exact congrArg u8ToUInt8 (hp0 k hk4)
      · have hk32 : k - 4 < 32 := by omega
        have h1 := hpe (k - 4) hk32
        have h4k : 4 + (k - 4) = k := by omega
        have h1' : cs_out.val[k]'(by omega) = entropy1.val[k - 4]'(by omega) := by
          simpa [h4k] using h1
        have h2 := congrArg (fun l => l[k - 4]?) hent1
        have h2l : (bytesToList entropy1)[k - 4]? = some (u8ToUInt8 (entropy1.val[k - 4]'(by omega))) := by
          simp [bytesToList, List.getElem?_eq_getElem (by omega : k - 4 < entropy1.val.length)]
        have h2r : ent[k - 4]? = some (u8ToUInt8 (core_secret.val[k]'(by omega))) := by
          simp [ent, bytesToList, List.getElem?_drop, h4k, List.getElem?_eq_getElem (by omega : k < core_secret.val.length)]
        rw [h2l, h2r, Option.some.injEq] at h2
        simp only [bytesToList, List.getElem_map]
        rw [h1', h2]
    refine res_bind hloop_pack ?_
    intro cs_out hcs_out
    have hsh4_b_raw : bytesToList s.raw = raw4 := hraw_eq
    unfold BlincsHost.blincs.blincs_verify.shape.T_MASTER
      BlincsHost.blincs.blincs_verify.shape.T_PK_SEED
      BlincsHost.blincs.blincs_verify.shape.T_SK_TREE
      BlincsHost.blincs.blincs_verify.shape.T_SK_PRF
    step with host_t_kdf_const 14#u8 5#u64 (by decide) (by decide) as ⟨tm, htm⟩
    step with host_servil_thash32_in4_spec hCore entropy1 s.raw tm as ⟨master, hmaster⟩
    step with host_t_kdf_const 14#u8 4#u64 (by decide) (by decide) as ⟨tpk, htpk⟩
    step with host_servil_thash32_in0_spec hCore master tpk as ⟨p_arr, hp_arr⟩
    step with host_t_kdf_const 14#u8 1#u64 (by decide) (by decide) as ⟨tskt, htskt⟩
    step with host_servil_thash32_in0_spec hCore master tskt as ⟨skt_arr, hskt_arr⟩
    step with host_t_kdf_const 14#u8 0#u64 (by decide) (by decide) as ⟨tskp, htskp⟩
    step with host_servil_thash32_in0_spec hCore master tskp as ⟨skp_arr, hskp_arr⟩
    have hmaster_spec : bytesToList master = deriveMasterSpec ent raw4 := by
      rw [hmaster, hent1, hsh4_b_raw, htm]; rfl
    refine ⟨{ core_secret := cs_out, shape := s, p := p_arr, sk_tree := skt_arr, sk_prf := skp_arr },
      rfl, hsv, rfl, by rw [hraw_eq]; exact hsf, hraw_eq, hcs_out, ?_, ?_, ?_⟩
    · rw [hp_arr, hmaster_spec, htpk]; rfl
    · rw [hskt_arr, hmaster_spec, htskt]; rfl
    · rw [hskp_arr, hmaster_spec, htskp]; rfl

/-! ### 3. `SigningKey::from_core_secret_and_cache` & `prepare_sign_slice_with` -/

/-- `host::SigningKey::from_core_secret_and_cache` is fail-closed and constructs a
    `HostSigningKeyValid` signing key directly from `(core_secret, verifying_key, cache_bytes)`:
    - Rejects any invalid 4-byte shape prefix in `core_secret` with `Err ()` (`InvalidCache`).
    - Rejects any `cache_bytes` whose length differs from `2^(h_top - p_cut) * 16` with `Err ()`.
    - When `cache_bytes` holds the canonical top-layer frontier for the derived `(sk_tree, p)`:
      returns `Ok hsk` satisfying `HostSigningKeyValid hsk` if `verifying_key` equals the
      true `vkCommit24` commitment, and returns `Err ()` otherwise! -/
theorem host_signing_key_from_core_secret_and_cache_spec [host : Blake3CoreHost]
    (hCore : Blake3CoreHostSound)
    (core_secret : Array Std.U8 36#usize)
    (verifying_key : blincs_verify.VerifyingKey)
    (cache_bytes : Slice Std.U8) :
    let raw4 := (bytesToList core_secret).take 4
    let ent := (bytesToList core_secret).drop 4
    BlincsHost.blincs.host.SigningKey.from_core_secret_and_cache
      core_secret verifying_key cache_bytes ⦃ res =>
      match BlincsSpec.shapeFromBytes raw4 with
      | none => res = core.result.Result.Err ()
      | some sh =>
        let p := derivePSpec ent raw4
        let sk_tree := deriveSkTreeSpec ent raw4
        let sk_prf := deriveSkPrfSpec ent raw4
        let top_l := sh.d - 1
        let h_top := sh.heights.getD top_l 0
        let p_cut := if h_top > 6 then h_top - min (h_top - 6) 14 else h_top
        let true_root := htNodeSpec sk_tree p top_l 0 h_top h_top 0
        let true_vk := vkCommit24 p true_root raw4
        (cache_bytes.val.length ≠ 2 ^ (h_top - p_cut) * 16 → res = core.result.Result.Err ()) ∧
        (cache_bytes.val.length = 2 ^ (h_top - p_cut) * 16 →
          (∀ u (_hu : u < 2 ^ (h_top - p_cut)),
            ((sliceToList cache_bytes).drop (u * 16)).take 16 =
              htNodeSpec sk_tree p top_l 0 h_top p_cut u) →
          if bytesToList verifying_key = true_vk then
            ∃ hsk, res = core.result.Result.Ok hsk ∧
              HostSigningKeyValid hsk ∧
              bytesToList hsk.sk.core_secret = bytesToList core_secret ∧
              bytesToList hsk.sk.p = p ∧
              bytesToList hsk.sk.sk_tree = sk_tree ∧
              bytesToList hsk.sk.sk_prf = sk_prf ∧
              bytesToList hsk.vk = true_vk
          else
            res = core.result.Result.Err ()) ⦄ := by
  intro raw4 ent
  unfold BlincsHost.blincs.host.SigningKey.from_core_secret_and_cache
  refine res_bind (host_secret_key_derive_spec hCore core_secret) ?_
  intro r hr
  cases hsf : BlincsSpec.shapeFromBytes raw4 with
  | none =>
    rw [hsf] at hr
    rcases hr with ⟨e, rfl⟩
    have hcall :
        BlincsHost.blincs.host.SigningKey.from_core_secret_and_cache.closure.Insts.CoreOpsFunctionFnOnceTupleInvalidCoreSecretInvalidCache.call_once
          () (BlincsHost.blincs.params.InvalidCoreSecret.InvalidShape e) = ok () := rfl
    have hfrom :
        (core.convert.FromSame BlincsHost.blincs.params.InvalidCache).from () = ok () := rfl
    unfold core.result.Result.map_err
      core.result.Result.Insts.CoreOpsTry.branch
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
    dsimp only [BlincsHost.blincs.host.SigningKey.from_core_secret_and_cache.closure.Insts.CoreOpsFunctionFnOnceTupleInvalidCoreSecretInvalidCache]
    rw [hcall]
    simp
  | some sh =>
    rw [hsf] at hr
    rcases hr with ⟨sk, rfl, hsv, hsh_eq, hsf_sk, hraw_sk, hcs_sk, hp_sk, hskt_sk, hskp_sk⟩
    unfold core.result.Result.map_err
      core.result.Result.Insts.CoreOpsTry.branch
      BlincsHost.blincs.blincs_verify.VerifyingKey.as_bytes
      _root_.blincs_verify.VerifyingKey.as_bytes
    simp only [bind_ok]
    let vk_arr : Array Std.U8 24#usize := verifying_key
    have hvk_eq : vk_arr = verifying_key := rfl
    refine res_bind (host_top_cache_from_frontier_bytes_spec hCore sk hsv vk_arr cache_bytes) ?_
    intro r2 hr2
    rcases hr2 with ⟨hbad_len, hgood⟩
    have hd_eq : sk.shape.d.val = sh.d := by
      have := congrArg BlincsSpec.ShapeSpec.d hsh_eq
      simpa [shapeToSpec] using this
    have hh_eq : (shapeToSpec sk.shape).heights = sh.heights :=
      congrArg BlincsSpec.ShapeSpec.heights hsh_eq
    have hspec_rew :
        (shapeToSpec sk.shape).heights.getD (sk.shape.d.val - 1) 0 =
        sh.heights.getD (sh.d - 1) 0 := by
      rw [hd_eq, hh_eq]
    cases r2 with
    | Err e_ic =>
      have hres_eq :
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            BlincsHost.blincs.host.SigningKey (core.convert.FromSame BlincsHost.blincs.params.InvalidCache)
            (core.result.Result.Err e_ic) =
          ok (core.result.Result.Err ()) := by
        have : e_ic = () := rfl
        subst this
        unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        simp [core.convert.FromSame.from]
      simp only [bind_ok]
      rw [hres_eq]
      apply wp_ok
      refine ⟨fun _ => rfl, fun hlen hfront => ?_⟩
      have hlen' : cache_bytes.val.length =
          2 ^ ((shapeToSpec sk.shape).heights.getD (sk.shape.d.val - 1) 0 -
            if (shapeToSpec sk.shape).heights.getD (sk.shape.d.val - 1) 0 > 6 then
              (shapeToSpec sk.shape).heights.getD (sk.shape.d.val - 1) 0 -
                min ((shapeToSpec sk.shape).heights.getD (sk.shape.d.val - 1) 0 - 6) 14
            else (shapeToSpec sk.shape).heights.getD (sk.shape.d.val - 1) 0) * 16 := by
        rw [hspec_rew]; exact hlen
      have hfront' : ∀ u (_hu : u < 2 ^ ((shapeToSpec sk.shape).heights.getD (sk.shape.d.val - 1) 0 -
            if (shapeToSpec sk.shape).heights.getD (sk.shape.d.val - 1) 0 > 6 then
              (shapeToSpec sk.shape).heights.getD (sk.shape.d.val - 1) 0 -
                min ((shapeToSpec sk.shape).heights.getD (sk.shape.d.val - 1) 0 - 6) 14
            else (shapeToSpec sk.shape).heights.getD (sk.shape.d.val - 1) 0)),
          ((sliceToList cache_bytes).drop (u * 16)).take 16 =
            htNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) (sk.shape.d.val - 1) 0
              ((shapeToSpec sk.shape).heights.getD (sk.shape.d.val - 1) 0)
              (if (shapeToSpec sk.shape).heights.getD (sk.shape.d.val - 1) 0 > 6 then
                (shapeToSpec sk.shape).heights.getD (sk.shape.d.val - 1) 0 -
                  min ((shapeToSpec sk.shape).heights.getD (sk.shape.d.val - 1) 0 - 6) 14
              else (shapeToSpec sk.shape).heights.getD (sk.shape.d.val - 1) 0) u := by
        intro u hu
        rw [hspec_rew] at hu
        rw [hspec_rew, hskt_sk, hp_sk, hd_eq]
        exact hfront u hu
      have hgood' := hgood hlen' hfront'
      have hvk_rew : bytesToList vk_arr = bytesToList verifying_key := congrArg bytesToList hvk_eq
      have hroot_rew :
          vkCommit24 (bytesToList sk.p)
            (htNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) (sk.shape.d.val - 1) 0
              ((shapeToSpec sk.shape).heights.getD (sk.shape.d.val - 1) 0)
              ((shapeToSpec sk.shape).heights.getD (sk.shape.d.val - 1) 0) 0)
            (bytesToList sk.shape.raw) =
          vkCommit24 (derivePSpec ent raw4)
            (htNodeSpec (deriveSkTreeSpec ent raw4) (derivePSpec ent raw4) (sh.d - 1) 0
              (sh.heights.getD (sh.d - 1) 0) (sh.heights.getD (sh.d - 1) 0) 0) raw4 := by
        rw [hspec_rew, hp_sk, hskt_sk, hd_eq, hraw_sk]
      by_cases hvk_t : bytesToList verifying_key =
          vkCommit24 (derivePSpec ent raw4)
            (htNodeSpec (deriveSkTreeSpec ent raw4) (derivePSpec ent raw4) (sh.d - 1) 0
              (sh.heights.getD (sh.d - 1) 0) (sh.heights.getD (sh.d - 1) 0) 0) raw4
      · simp only [hvk_rew, hroot_rew, hvk_t, ↓reduceIte] at hgood'
        rcases hgood' with ⟨_, hcontra, _, _⟩
        exact absurd hcontra (by simp)
      · simp only [hvk_t, ↓reduceIte]
    | Ok tc =>
      simp only [bind_ok]
      apply wp_ok
      refine ⟨fun hne => absurd (hbad_len (by rw [hspec_rew]; exact hne)) (by simp),
        fun hlen hfront => ?_⟩
      have hlen' : cache_bytes.val.length =
          2 ^ ((shapeToSpec sk.shape).heights.getD (sk.shape.d.val - 1) 0 -
            if (shapeToSpec sk.shape).heights.getD (sk.shape.d.val - 1) 0 > 6 then
              (shapeToSpec sk.shape).heights.getD (sk.shape.d.val - 1) 0 -
                min ((shapeToSpec sk.shape).heights.getD (sk.shape.d.val - 1) 0 - 6) 14
            else (shapeToSpec sk.shape).heights.getD (sk.shape.d.val - 1) 0) * 16 := by
        rw [hspec_rew]; exact hlen
      have hfront' : ∀ u (_hu : u < 2 ^ ((shapeToSpec sk.shape).heights.getD (sk.shape.d.val - 1) 0 -
            if (shapeToSpec sk.shape).heights.getD (sk.shape.d.val - 1) 0 > 6 then
              (shapeToSpec sk.shape).heights.getD (sk.shape.d.val - 1) 0 -
                min ((shapeToSpec sk.shape).heights.getD (sk.shape.d.val - 1) 0 - 6) 14
            else (shapeToSpec sk.shape).heights.getD (sk.shape.d.val - 1) 0)),
          ((sliceToList cache_bytes).drop (u * 16)).take 16 =
            htNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) (sk.shape.d.val - 1) 0
              ((shapeToSpec sk.shape).heights.getD (sk.shape.d.val - 1) 0)
              (if (shapeToSpec sk.shape).heights.getD (sk.shape.d.val - 1) 0 > 6 then
                (shapeToSpec sk.shape).heights.getD (sk.shape.d.val - 1) 0 -
                  min ((shapeToSpec sk.shape).heights.getD (sk.shape.d.val - 1) 0 - 6) 14
              else (shapeToSpec sk.shape).heights.getD (sk.shape.d.val - 1) 0) u := by
        intro u hu
        rw [hspec_rew] at hu
        rw [hspec_rew, hskt_sk, hp_sk, hd_eq]
        exact hfront u hu
      have hgood' := hgood hlen' hfront'
      have hvk_rew : bytesToList vk_arr = bytesToList verifying_key := congrArg bytesToList hvk_eq
      have hroot_rew :
          vkCommit24 (bytesToList sk.p)
            (htNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) (sk.shape.d.val - 1) 0
              ((shapeToSpec sk.shape).heights.getD (sk.shape.d.val - 1) 0)
              ((shapeToSpec sk.shape).heights.getD (sk.shape.d.val - 1) 0) 0)
            (bytesToList sk.shape.raw) =
          vkCommit24 (derivePSpec ent raw4)
            (htNodeSpec (deriveSkTreeSpec ent raw4) (derivePSpec ent raw4) (sh.d - 1) 0
              (sh.heights.getD (sh.d - 1) 0) (sh.heights.getD (sh.d - 1) 0) 0) raw4 := by
        rw [hspec_rew, hp_sk, hskt_sk, hd_eq, hraw_sk]
      by_cases hvk_t : bytesToList verifying_key =
          vkCommit24 (derivePSpec ent raw4)
            (htNodeSpec (deriveSkTreeSpec ent raw4) (derivePSpec ent raw4) (sh.d - 1) 0
              (sh.heights.getD (sh.d - 1) 0) (sh.heights.getD (sh.d - 1) 0) 0) raw4
      · simp only [hvk_rew, hroot_rew, hvk_t, ↓reduceIte] at hgood' ⊢
        rcases hgood' with ⟨tc', htc_eq, _, htc_valid⟩
        cases htc_eq
        refine ⟨{ sk := sk, vk := vk_arr, top_cache := tc }, rfl,
          ⟨hsv, by rw [hsh_eq]; exact hsf_sk, htc_valid, by rw [hvk_rew, hroot_rew]; exact hvk_t⟩,
          hcs_sk, hp_sk, hskt_sk, hskp_sk, by rw [hvk_rew]; exact hvk_t⟩
      · simp only [hvk_rew, hroot_rew, hvk_t, ↓reduceIte] at hgood'
        exact absurd hgood' (by simp)

/-- `content::prepare_sign_slice_with` (under `Blake3ServilBackend`) computes the exact
    hedged salt `r`, framed message digest `d_msg`, and selector input `x`! -/
theorem host_prepare_sign_slice_spec [host : Blake3CoreHost] (hCore : Blake3CoreHostSound)
    (sk : BlincsHost.blincs.params.SecretKey)
    (vk : Array Std.U8 24#usize) (fresh_entropy : Array Std.U8 32#usize)
    (ctx msg : Slice Std.U8) (hctx : ctx.val.length ≤ 255)
    (htot : 10 + ctx.val.length + msg.val.length ≤ Usize.max) :
    BlincsHost.blincs.content.prepare_sign_slice_with
      BlincsHost.blincs.blincs_verify.backend.Blake3ServilBackend.Insts.BlincsBackendSignBackend
      sk vk fresh_entropy ctx msg ⦃ res =>
      let (r, d_msg, x) := res
      bytesToList r =
        hprfSpec (bytesToList sk.sk_prf) (bytesToList fresh_entropy) (sliceToList ctx) (sliceToList msg) ∧
      bytesToList d_msg =
        BlincsSpec.blake3Keyed
          (deriveKMsgSpec (bytesToList sk.p) (bytesToList vk) (bytesToList r) (bytesToList sk.shape.raw))
          (BlincsSpec.ctxFrame (sliceToList ctx) (sliceToList msg)) ∧
      bytesToList x =
        deriveXSpec (bytesToList sk.p) (bytesToList d_msg) (bytesToList r) ⦄ := by
  have hB := rust_servil_verify_backend_sound hCore.sign.verify
  have hmax := host_usize_max_ge
  have hctx_le : Slice.len ctx ≤ _root_.blincs_verify.shape.MAX_CTX_LEN := by
    change (Slice.len ctx).val ≤ (_root_.blincs_verify.shape.MAX_CTX_LEN).val
    have : (_root_.blincs_verify.shape.MAX_CTX_LEN).val = 255 := by
      unfold _root_.blincs_verify.shape.MAX_CTX_LEN; rfl
    rw [this, Slice.len_val]; exact hctx
  unfold BlincsHost.blincs.content.prepare_sign_slice_with
    BlincsHost.blincs.params.SecretKey.derive_salt_slice_with
    BlincsHost.blincs.params.SecretKey.derive_k_in_with
    BlincsHost.blincs.params.SecretKey.finalize_salt_with
    BlincsHost.blincs.params.SecretKey.public_seed
    BlincsHost.blincs.params.SecretKey.impl.shape
    BlincsHost.blincs.blincs_verify.shape.MAX_CTX_LEN
    BlincsHost.blincs.blincs_verify.shape.T_H_SALT_IN
    BlincsHost.blincs.blincs_verify.shape.T_H_SALT_OUT
  simp only [massert, hctx_le, ↓reduceIte, bind_ok]
  step with host_t_kdf_const 3#u8 0#u64 (by decide) (by decide) as ⟨tin, htin⟩
  step with host_servil_thash32_in32_spec hCore sk.sk_prf fresh_entropy tin as ⟨k_in, hk_in⟩
  step with host_servil_hash_d_salt_framed_spec hCore k_in ctx msg hctx htot as ⟨d_salt, hd_salt⟩
  have hloop_blk :
      BlincsHost.blincs.params.SecretKey.finalize_salt_with_loop
        d_salt fresh_entropy (Array.repeat 64#usize 0#u8) 0#usize ⦃ blk64 =>
        bytesToList blk64 = bytesToList d_salt ++ bytesToList fresh_entropy ⦄ := by
    unfold BlincsHost.blincs.params.SecretKey.finalize_salt_with_loop
    have hd32 : d_salt.val.length = 32 := d_salt.property
    have hf32 : fresh_entropy.val.length = 32 := fresh_entropy.property
    have hloop_raw :
        loop (fun (st : Array Std.U8 64#usize × Std.Usize) =>
          BlincsHost.blincs.params.SecretKey.finalize_salt_with_loop.body d_salt fresh_entropy st.1 st.2)
          (Array.repeat 64#usize 0#u8, 0#usize) ⦃ blk64 =>
          (∀ k (hk : k < 32),
            blk64.val[k]'(by have : blk64.val.length = 64 := blk64.property; omega) =
              d_salt.val[k]'(by omega)) ∧
          (∀ k (hk : k < 32),
            blk64.val[32 + k]'(by have : blk64.val.length = 64 := blk64.property; omega) =
              fresh_entropy.val[k]'(by omega)) ⦄ := by
      apply loop.spec_decr_nat
        (inv := fun (st : Array Std.U8 64#usize × Std.Usize) => ∃ (hi : st.2.val ≤ 32),
          (∀ k (hk : k < st.2.val),
            st.1.val[k]'(by have : st.1.val.length = 64 := st.1.property; omega) =
              d_salt.val[k]'(by omega)) ∧
          (∀ k (hk : k < st.2.val),
            st.1.val[32 + k]'(by have : st.1.val.length = 64 := st.1.property; omega) =
              fresh_entropy.val[k]'(by omega)))
        (measure := fun (st : Array Std.U8 64#usize × Std.Usize) => 32 - st.2.val)
      · rintro ⟨blk, i⟩ ⟨hi, hd, hf⟩
        unfold BlincsHost.blincs.params.SecretKey.finalize_salt_with_loop.body
        by_cases hlt : i < 32#usize
        · simp only [hlt, ↓reduceIte]
          have hilt : i.val < 32 := hlt
          step*
          refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
          · intro k hk
            by_cases hki : k < i.val
            · rw [a_post, blk641_post]
              simp [i3_post, List.getElem_set_ne (by omega : 32 + i.val ≠ k),
                List.getElem_set_ne (by omega : i.val ≠ k)]
              exact hd k hki
            · have : k = i.val := by omega
              subst this; rw [a_post, blk641_post]
              simp [i3_post, List.getElem_set_ne (by omega : 32 + i.val ≠ i.val), i1_post]
          · intro k hk
            by_cases hki : k < i.val
            · rw [a_post, blk641_post]
              simp [i3_post, List.getElem_set_ne (by omega : 32 + i.val ≠ 32 + k),
                List.getElem_set_ne (by omega : i.val ≠ 32 + k)]
              exact hf k hki
            · have : k = i.val := by omega
              subst this; rw [a_post]; simp [i3_post, i2_post]
        · simp only [hlt, ↓reduceIte]; apply wp_ok
          dsimp only at hi
          have hige : 32 ≤ i.val := by have : ¬ (i.val < 32) := hlt; omega
          have hieq : i.val = 32 := by omega
          exact ⟨by simpa [hieq] using hd, by simpa [hieq] using hf⟩
      · exact ⟨Nat.zero_le _, by simp, by simp⟩
    refine res_mono hloop_raw ?_
    rintro blk64 ⟨hd, hf⟩
    apply bytesToList_ext 64 (by simp) (by simp [bytesToList, hd32, hf32])
    intro k hk64
    by_cases hk32 : k < 32
    · rw [List.getElem_append_left (by simp [bytesToList, hd32]; omega)]
      simp only [bytesToList, List.getElem_map]
      exact congrArg u8ToUInt8 (hd k hk32)
    · rw [List.getElem_append_right (by simp [bytesToList, hd32]; omega)]
      simp only [bytesToList, List.getElem_map, List.length_map, hd32]
      have h1 := hf (k - 32) (by omega)
      have h32k : 32 + (k - 32) = k := by omega
      have h1' : blk64.val[k]'(by have : blk64.val.length = 64 := blk64.property; omega) = fresh_entropy.val[k - 32]'(by omega) := by
        simpa [h32k] using h1
      exact congrArg u8ToUInt8 h1'
  refine res_bind hloop_blk ?_
  intro blk64 hblk64
  step with host_t_kdf_const 2#u8 0#u64 (by decide) (by decide) as ⟨tout, htout⟩
  step with hB.thash32_in64_spec sk.sk_prf blk64 tout as ⟨r, hr⟩
  have hr_spec : bytesToList r =
      hprfSpec (bytesToList sk.sk_prf) (bytesToList fresh_entropy) (sliceToList ctx) (sliceToList msg) := by
    unfold hprfSpec
    rw [hr, hblk64, hd_salt, hk_in, htin, htout]
  unfold BlincsHost.blincs.blincs_verify.verified_path.derive_k_msg_with
    BlincsHost.blincs.blincs_verify.verified_path.hash_d_msg_framed_with
    _root_.blincs_verify.verified_path.hash_d_msg_framed_with
    BlincsHost.blincs.blincs_verify.verified_path.derive_x_with
  rw [host_toVerifyBackend_servil_eq]
  refine res_bind (BlincsEndToEndProof.rust_derive_k_msg_with_spec _ hB sk.p vk r sk.shape) ?_
  intro k_msg hk_msg
  have hk_msg_spec : bytesToList k_msg =
      deriveKMsgSpec (bytesToList sk.p) (bytesToList vk) (bytesToList r) (bytesToList sk.shape.raw) := by
    unfold deriveKMsgSpec
    rw [hk_msg]
  refine res_bind (hB.hash_d_msg_framed_spec k_msg ctx msg hctx (by omega)) ?_
  intro d_msg hd_msg
  refine res_bind (BlincsEndToEndProof.rust_derive_x_with_spec _ hB sk.p d_msg r) ?_
  intro x hx
  apply wp_ok
  refine ⟨hr_spec, ?_, ?_⟩
  · rw [hd_msg, hk_msg_spec]
  · unfold deriveXSpec; rw [hx]

/-! ### 4. Pre-Release Fault Check (`finalize_and_verify_sig_with`, `assemble_and_verify`) & Crown Jewel #5 -/

/-- Exact boolean predicate for the optional glitch-check pair in `finalize_and_verify_sig_with`. -/
def glitchCheckOk : Option ((Array Std.U8 32#usize) × (Array Std.U8 32#usize)) → Bool
  | none => true
  | some (d1, d2) => decide (bytesToList d1 = bytesToList d2)

/-- Exact fail-closed semantics of `finalize_and_verify_sig_with`:
    - When `glitch_pair = some (d1, d2)` with `d1 ≠ d2`, **aborts** (`fail .panic`).
    - When `parseHeaderSpec sig = none`, **aborts** (`fail .panic`).
    - When `parseHeaderSpec sig = some hdr`, computes `root = reconstructRootSpec hdr x sig`
      and `cand_vk = vkCommit24 hdr.p root hdr.shape.raw`: returns `ok ()` if and only if
      `root = expected_root ∧ cand_vk = vk`, and **aborts** (`fail .panic`) otherwise! -/
theorem host_finalize_and_verify_sig_spec [host : Blake3CoreHost] (hCore : Blake3CoreHostSound)
    (vk : Array Std.U8 24#usize) (expected_root : Array Std.U8 16#usize)
    (x : Array Std.U8 32#usize) (sig : Slice Std.U8)
    (glitch_pair : Option ((Array Std.U8 32#usize) × (Array Std.U8 32#usize))) :
    BlincsHost.blincs.finalize_and_verify_sig_with
      BlincsHost.blincs.blincs_verify.backend.Blake3ServilBackend.Insts.BlincsBackendSignBackend
      vk expected_root x sig glitch_pair =
    if glitchCheckOk glitch_pair = true ∧
       (match BlincsSpec.parseHeaderSpec (sliceToList sig) with
        | Option.none => false
        | Option.some hdr =>
          let root := BlincsSpec.reconstructRootSpec hdr (bytesToList x) (sliceToList sig)
          let cand_vk := BlincsSpec.vkCommit24 hdr.p root hdr.shape.raw
          decide (root = bytesToList expected_root) && decide (cand_vk = bytesToList vk)) = true
    then ok ()
    else fail .panic := by
  have hB := rust_servil_verify_backend_sound hCore.sign.verify
  have h_wp_eq : ∀ {α : Type _} (m : Result α) (P : α → Prop), m ⦃ P ⦄ → ∃ a, m = ok a ∧ P a := by
    intro α m P hm
    cases m
    · exact ⟨_, rfl, (WP.spec_ok _).mp hm⟩
    · exact False.elim ((WP.spec_vis _ _).mp hm)
    · exact False.elim (WP.spec_div.mp hm)
  unfold BlincsHost.blincs.finalize_and_verify_sig_with
    BlincsHost.blincs.blincs_verify.verified_path.parse_and_validate_header
    BlincsHost.blincs.blincs_verify.verified_path.reconstruct_root_from_x_with
    BlincsHost.blincs.blincs_verify.verified_path.compute_vk_with
    BlincsHost.blincs.std.process.abort
  rw [host_toVerifyBackend_servil_eq]
  have htail :
      (do
        let o ←
          do
            let opt ← _root_.blincs_verify.verified_path.parse_and_validate_header sig
            ok (Option.map BlincsHost.blincs.fromVerifyParsedHeader opt)
        let ok1 ←
          match o with
          | Option.none => ok false
          | Option.some hdr =>
            do
            let root ←
              _root_.blincs_verify.verified_path.reconstruct_root_from_x_with
                _root_.blincs_verify.backend.Blake3ServilBackend.Insts.Blincs_verifyBackendVerifyBackend
                (BlincsHost.blincs.toVerifyParsedHeader hdr) x sig
            let a ← BlincsHost.blincs.blincs_verify.shape.Shape.to_bytes hdr.shape
            let candidate_vk ←
              _root_.blincs_verify.verified_path.compute_vk_with
                _root_.blincs_verify.backend.Blake3ServilBackend.Insts.Blincs_verifyBackendVerifyBackend
                hdr.p root a
            let b ←
              BlincsHost.blincs.blincs_verify.backend.Blake3ServilBackend.Insts.BlincsBackendSignBackend.ct_eq_16
                root expected_root
            if b = true then
              BlincsHost.blincs.blincs_verify.backend.Blake3ServilBackend.Insts.BlincsBackendSignBackend.blincs_verifybackendVerifyBackendInst.ct_eq_24
                candidate_vk vk
            else ok false
        if ok1 = true then ok () else do let _ ← (fail .panic : Result Never); ok ()) =
      if (match BlincsSpec.parseHeaderSpec (sliceToList sig) with
          | Option.none => false
          | Option.some hdr =>
            let root := BlincsSpec.reconstructRootSpec hdr (bytesToList x) (sliceToList sig)
            let cand_vk := BlincsSpec.vkCommit24 hdr.p root hdr.shape.raw
            decide (root = bytesToList expected_root) && decide (cand_vk = bytesToList vk)) = true
      then ok ()
      else fail .panic := by
    obtain ⟨opt, hopt_eq, hopt_spec⟩ := h_wp_eq _ _ (rust_parse_and_validate_header_spec sig)
    rw [hopt_eq]
    cases opt with
    | none =>
      simp [hopt_spec]
    | some hdr =>
      rcases hopt_spec with ⟨hvalid, hsig_len, hparse⟩
      simp only [Option.map_some, hparse, bind_ok]
      have hconv : BlincsHost.blincs.toVerifyParsedHeader (BlincsHost.blincs.fromVerifyParsedHeader hdr) = hdr := rfl
      rw [hconv]
      obtain ⟨root, hroot_eq, hroot_spec⟩ :=
        h_wp_eq _ _ (BlincsEndToEndProof.rust_reconstruct_root_from_x_with_spec _ hB hdr x sig hvalid hsig_len)
      rw [hroot_eq, bind_ok]
      dsimp only [BlincsHost.blincs.fromVerifyParsedHeader]
      have hsh_to : BlincsHost.blincs.blincs_verify.shape.Shape.to_bytes hdr.shape = ok hdr.shape.raw := rfl
      rw [hsh_to, bind_ok]
      obtain ⟨cand_vk, hvk_eq, hvk_spec⟩ :=
        h_wp_eq _ _ (BlincsEndToEndProof.rust_compute_vk_with_spec _ hB hdr.p root hdr.shape.raw)
      rw [hvk_eq, bind_ok]
      obtain ⟨b16, hb16_eq, hb16_spec⟩ := h_wp_eq _ _ (host_servil_ct_eq_16_spec root expected_root)
      rw [hb16_eq, hb16_spec, hroot_spec, bind_ok]
      have hvk_rew : bytesToList cand_vk =
          BlincsSpec.vkCommit24 (parsedHeaderToSpec hdr).p
            (BlincsSpec.reconstructRootSpec (parsedHeaderToSpec hdr) (bytesToList x) (sliceToList sig))
            (parsedHeaderToSpec hdr).shape.raw := by
        rw [hvk_spec, hroot_spec]; rfl
      by_cases hr : BlincsSpec.reconstructRootSpec (parsedHeaderToSpec hdr) (bytesToList x) (sliceToList sig) =
          bytesToList expected_root
      · simp only [hr, decide_true, ↓reduceIte, Bool.true_and]
        obtain ⟨b24, hb24_eq, hb24_spec⟩ := h_wp_eq _ _ (hB.ct_eq_24_spec cand_vk vk)
        have hct24_eq :
            BlincsHost.blincs.blincs_verify.backend.Blake3ServilBackend.Insts.Blincs_verifyBackendVerifyBackend.ct_eq_24
              cand_vk vk = ok b24 := hb24_eq
        rw [hct24_eq, hb24_spec, hvk_rew, bind_ok]
        by_cases hv : BlincsSpec.vkCommit24 (parsedHeaderToSpec hdr).p
            (BlincsSpec.reconstructRootSpec (parsedHeaderToSpec hdr) (bytesToList x) (sliceToList sig))
            (parsedHeaderToSpec hdr).shape.raw = bytesToList vk
        · simp [hr]
        · simp [hr]
      · simp [hr]
  cases glitch_pair with
  | none =>
    simp only [glitchCheckOk, true_and, bind_ok]
    exact htail
  | some p =>
    rcases p with ⟨d1, d2⟩
    dsimp only
    simp only [glitchCheckOk, lift, bind_ok]
    obtain ⟨b, hb_eq, hb_spec⟩ := h_wp_eq _ _ (host_ct_eq_bytes_spec (Array.to_slice d1) (Array.to_slice d2))
    have hs1 : sliceToList (Array.to_slice d1) = bytesToList d1 := by
      unfold sliceToList bytesToList; simp [Array.to_slice]
    have hs2 : sliceToList (Array.to_slice d2) = bytesToList d2 := by
      unfold sliceToList bytesToList; simp [Array.to_slice]
    rw [hs1, hs2] at hb_spec
    have hpre :
        (do
          let b' ← BlincsHost.blincs.params.ct_eq_bytes d1.to_slice d2.to_slice
          if b' = true then ok () else do let _ ← (fail .panic : Result Never); ok ()
          ok (some (d1, d2))) =
        if bytesToList d1 = bytesToList d2 then ok (some (d1, d2)) else fail .panic := by
      rw [hb_eq, hb_spec]
      by_cases heq : bytesToList d1 = bytesToList d2 <;> simp [heq]
    refine (congrArg (fun m => Std.bind m (fun _ => _)) hpre).trans ?_
    by_cases heq : bytesToList d1 = bytesToList d2
    · simp only [heq, decide_true, ↓reduceIte, bind_ok, true_and]
      exact htail
    · simp [heq]

/-- Pure mathematical reconstruction lemma for ANY selector `x` and ANY valid Option 3 shape:
    any signature matching the canonical wire sections parses to `{ shape := sh, p, r }` and
    reconstructs `topRoot` under `reconstructRootSpec`! -/
theorem blincs_spec_any_shape_parse_and_reconstruct
    (s : blincs_verify.shape.Shape) (hshape : ShapeValid s)
    (hcan : shapeFromBytes (bytesToList s.raw) = some (shapeToSpec s))
    (skTree p r x sig : List UInt8)
    (hsig_len : sig.length = (shapeToSpec s).sigLen) :
    let sh := shapeToSpec s
    let top_l := s.d.val - 1
    let h_top := sh.heights.getD top_l 0
    let topRoot := htNodeSpec skTree p top_l 0 h_top h_top 0
    let sel := parseSelectorSpec x sh
    let xs := sel.1
    let j := sel.2
    let forsRoot := forsRootSpec skTree p j
    sig.take 4 = sh.raw →
    (sig.drop 4).take 32 = p →
    (sig.drop 36).take 32 = r →
    (∀ i (_hi : i < 11),
      (sig.drop (68 + i * 16)).take 16 = forsSecretSpec skTree j i (xs.getD i 0)) →
    (∀ i h (_hi : i < 11) (_hh : h < 12),
      (sig.drop (68 + ((h + 1) * 11 + i) * 16)).take 16 =
        forsTreeNodeSpec skTree p j i h ((xs.getD i 0 / 2 ^ h) ^^^ 1)) →
    (∀ l (_hl : l < s.d.val),
      let h_l := sh.heights.getD l 0
      let off_l := 2356 + htLayerOff sh l
      let rem_l := htRemAt sh j l
      let leaf_l := rem_l % 2 ^ h_l
      let tree_l := rem_l / 2 ^ h_l
      (∀ c (_hc : c < 64),
        (sig.drop (off_l + c * 16)).take 16 =
          wotsSignElemSpec skTree p l (tree_l * 2 ^ h_l + leaf_l)
            (htDigestAt skTree p forsRoot sh j l) c) ∧
      (∀ k (_hk : k < h_l),
        (sig.drop (off_l + 1024 + k * 16)).take 16 =
          htNodeSpec skTree p l tree_l h_l k ((leaf_l / 2 ^ k) ^^^ 1))) →
    parseHeaderSpec sig = some { shape := sh, p := p, r := r } ∧
    reconstructRootSpec { shape := sh, p := p, r := r } x sig = topRoot := by
  intro sh top_l h_top topRoot sel xs j forsRoot hsh hp hr hfors_sec hfors_auth hht_all
  have ⟨hd1, hd4, htot8, htot46, _, _⟩ := hshape
  have htot_sum : htSumH sh s.d.val = s.total_height.val := by
    rcases hshape with ⟨hd1, hd4, _, _, _, htot_eq⟩
    have hd_cases : s.d.val = 1 ∨ s.d.val = 2 ∨ s.d.val = 3 ∨ s.d.val = 4 := by omega
    rcases hd_cases with h | h | h | h <;>
      simp [htSumH, sh, shapeToSpec, h, List.getD] at htot_eq ⊢ <;> omega
  have hsig_ge : 68 ≤ sh.sigLen := by unfold sh ShapeSpec.sigLen ShapeSpec.headerLen; omega
  have hparse : parseHeaderSpec sig = some { shape := sh, p := p, r := r } := by
    unfold parseHeaderSpec
    have hnot_lt : ¬ (sig.length < 68) := by rw [hsig_len]; exact Nat.not_lt.mpr hsig_ge
    simp only [hnot_lt, ↓reduceIte, hsh]
    change (match shapeFromBytes (bytesToList s.raw) with
      | none => none
      | some sh' => if sig.length ≠ sh'.sigLen then none
        else some ({ shape := sh', p := (sig.drop 4).take 32, r := (sig.drop 36).take 32 } : ParsedHeaderSpec)) =
      some ({ shape := sh, p := p, r := r } : ParsedHeaderSpec)
    rw [hcan]
    simp only [hsig_len, ne_eq, not_true_eq_false, ↓reduceIte, hp, hr]
    rfl
  have hxs_lt : ∀ i, i < 11 → xs.getD i 0 < 4096 := by
    intro i hi
    have hdef : xs = (List.range 11).map (fun k => loadLE16 x (2 * k) % 4096) := rfl
    rw [hdef]
    simp only [List.getD, List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]
    exact Nat.mod_lt _ (by decide)
  have hj_lt : j < 2 ^ s.total_height.val := by
    change loadLE64 x 24 % 2 ^ sh.totalHeight < 2 ^ s.total_height.val
    exact Nat.mod_lt _ (Nat.pow_pos (by decide))
  have hclimb : ∀ l (_hl : l ≤ s.d.val),
      reconstructRootSpec.climbLayers { shape := sh, p := p, r := r } sig l
        (htDigestAt skTree p forsRoot sh j l) (htRemAt sh j l) (2356 + htLayerOff sh l) =
      htDigestAt skTree p forsRoot sh j s.d.val := by
    intro l
    have haux : ∀ k, ∀ l, l + k = s.d.val →
        reconstructRootSpec.climbLayers { shape := sh, p := p, r := r } sig l
          (htDigestAt skTree p forsRoot sh j l) (htRemAt sh j l) (2356 + htLayerOff sh l) =
        htDigestAt skTree p forsRoot sh j s.d.val := by
      intro k
      induction k with
      | zero =>
        intro l hl
        have hld : l = s.d.val := by omega
        subst hld
        unfold reconstructRootSpec.climbLayers
        simp only [show s.d.val ≥ sh.d by exact Nat.le_refl _, ↓reduceIte]
      | succ k ih =>
        intro l hl
        have hl_lt : l < s.d.val := by omega
        unfold reconstructRootSpec.climbLayers
        simp only [show ¬ (l ≥ sh.d) by change ¬ (l ≥ s.d.val); omega, ↓reduceIte]
        have hlayer := hht_all l hl_lt
        have hw := wots_sign_verify_complete skTree p (htDigestAt skTree p forsRoot sh j l) sig
          (2356 + htLayerOff sh l) l
          (htRemAt sh j l / 2 ^ sh.heights.getD l 0 * 2 ^ sh.heights.getD l 0 +
            htRemAt sh j l % 2 ^ sh.heights.getD l 0) hlayer.1
        have hwalk := walkHtPathSpec_complete skTree p sig (2356 + htLayerOff sh l + 1024)
          l (htRemAt sh j l / 2 ^ sh.heights.getD l 0) (sh.heights.getD l 0)
          (htRemAt sh j l % 2 ^ sh.heights.getD l 0)
          (Nat.mod_lt _ (Nat.pow_pos (by decide))) hlayer.2
        rw [hw, hwalk]
        have hnext_dig : htNodeSpec skTree p l (htRemAt sh j l / 2 ^ sh.heights.getD l 0)
            (sh.heights.getD l 0) (sh.heights.getD l 0) 0 =
            htDigestAt skTree p forsRoot sh j (l + 1) := rfl
        have hnext_rem : htRemAt sh j l / 2 ^ sh.heights.getD l 0 = htRemAt sh j (l + 1) :=
          (htRemAt_succ sh j l).symm
        have hnext_off : 2356 + htLayerOff sh l + 1024 + sh.heights.getD l 0 * 16 =
            2356 + htLayerOff sh (l + 1) := by
          simp only [htLayerOff]; omega
        rw [hnext_dig, hnext_rem, hnext_off]
        exact ih (l + 1) (by omega)
    intro hl
    exact haux (s.d.val - l) l (by omega)
  have htop_dig : htDigestAt skTree p forsRoot sh j s.d.val = topRoot := by
    have h1 : s.d.val = top_l + 1 := by omega
    conv_lhs => rw [h1]
    simp only [htDigestAt]
    have hrem_top_lt : htRemAt sh j top_l < 2 ^ h_top := by
      rw [htRemAt, Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))]
      have hsum : htSumH sh top_l + h_top = s.total_height.val := by
        rw [← htot_sum, h1, htSumH]
      rw [← Nat.pow_add, Nat.add_comm, hsum]
      exact hj_lt
    have hdiv0 : htRemAt sh j top_l / 2 ^ h_top = 0 := Nat.div_eq_of_lt hrem_top_lt
    exact congrArg (fun t => htNodeSpec skTree p top_l t h_top h_top 0) hdiv0
  refine ⟨hparse, ?_⟩
  unfold reconstructRootSpec
  have hsel_eq : parseSelectorSpec x sh = (xs, j) := rfl
  rw [hsel_eq]; dsimp only
  have hhdr_len : sh.headerLen = 68 := rfl
  rw [hhdr_len]
  rw [fors_sign_verify_complete skTree p sig j 68 xs hxs_lt hfors_sec hfors_auth]
  have h0 : 68 + 2288 = 2356 + htLayerOff sh 0 := by simp [htLayerOff]
  rw [h0]
  simpa [htDigestAt, htRemAt, htSumH] using (hclimb 0 (by omega)).trans htop_dig

/-- `host::SigningKey::assemble_and_verify` allocates the canonical `sig_len` output buffer,
    runs `assemble_once`, passes the pre-release `ct_eq_bytes(&out[36..68], r)` salt guard,
    passes `finalize_and_verify_sig_with`, and returns `(sig, ws')` with `WorkspaceValid ws'`
    and every canonical BLINCS signature section! -/
theorem host_assemble_and_verify_spec [host : Blake3CoreHost] (hCore : Blake3CoreHostSound)
    (hsk : BlincsHost.blincs.host.SigningKey) (hvalid : HostSigningKeyValid hsk)
    (ws : BlincsHost.blincs.params.SigningWorkspace) (hws : WorkspaceValid ws)
    (r x : Array Std.U8 32#usize) :
    let sh := shapeToSpec hsk.sk.shape
    let sel := parseSelectorSpec (bytesToList x) sh
    let xs := sel.1
    let j := sel.2
    let forsRoot := forsRootSpec (bytesToList hsk.sk.sk_tree) (bytesToList hsk.sk.p) j
    BlincsHost.blincs.host.SigningKey.assemble_and_verify hsk ws r x ⦃ res =>
      let (sig, ws') := res
      WorkspaceValid ws' ∧
      sig.val.length = sh.sigLen ∧
      (sliceToList sig).take 4 = bytesToList hsk.sk.shape.raw ∧
      ((sliceToList sig).drop 4).take 32 = bytesToList hsk.sk.p ∧
      ((sliceToList sig).drop 36).take 32 = bytesToList r ∧
      (∀ i (_hi : i < 11),
        ((sliceToList sig).drop (68 + i * 16)).take 16 =
          forsSecretSpec (bytesToList hsk.sk.sk_tree) j i (xs.getD i 0)) ∧
      (∀ i h (_hi : i < 11) (_hh : h < 12),
        ((sliceToList sig).drop (68 + ((h + 1) * 11 + i) * 16)).take 16 =
          forsTreeNodeSpec (bytesToList hsk.sk.sk_tree) (bytesToList hsk.sk.p) j i h
            ((xs.getD i 0 / 2 ^ h) ^^^ 1)) ∧
      (∀ l (_hl : l < hsk.sk.shape.d.val),
        let h_l := sh.heights.getD l 0
        let off_l := 2356 + htLayerOff sh l
        let rem_l := htRemAt sh j l
        let leaf_l := rem_l % 2 ^ h_l
        let tree_l := rem_l / 2 ^ h_l
        (∀ c (_hc : c < 64),
          ((sliceToList sig).drop (off_l + c * 16)).take 16 =
            wotsSignElemSpec (bytesToList hsk.sk.sk_tree) (bytesToList hsk.sk.p) l
              (tree_l * 2 ^ h_l + leaf_l)
              (htDigestAt (bytesToList hsk.sk.sk_tree) (bytesToList hsk.sk.p) forsRoot sh j l) c) ∧
        (∀ k (_hk : k < h_l),
          ((sliceToList sig).drop (off_l + 1024 + k * 16)).take 16 =
            htNodeSpec (bytesToList hsk.sk.sk_tree) (bytesToList hsk.sk.p) l tree_l h_l k
              ((leaf_l / 2 ^ k) ^^^ 1))) ⦄ := by
  intro sh sel xs j forsRoot
  have hsv := hvalid.shape_valid
  have hmax := host_usize_max_ge
  have hsig_len_bd : sh.sigLen ≤ 7200 := by
    rcases hsv with ⟨hd1, hd4, htot8, htot46, _, _⟩
    unfold sh BlincsSpec.ShapeSpec.sigLen BlincsSpec.ShapeSpec.headerLen shapeToSpec; simp; omega
  unfold BlincsHost.blincs.host.SigningKey.assemble_and_verify
    BlincsHost.blincs.params.SecretKey.impl.shape
    BlincsHost.blincs.alloc.vec.Vec.into_boxed_slice
    BlincsHost.blincs.blincs_verify.shape.SALT_LEN
  step with rust_shape_sig_len_spec hsk.sk.shape hsv as ⟨slen, hslen⟩
  step as ⟨v, hv_len, _⟩
  let out0 : Slice Std.U8 := Slice.from v.val v.property
  have hout0_len : out0.val.length = sh.sigLen := by
    simp [out0, Slice.from_val, hv_len, hslen, sh]
  refine res_bind (host_assemble_once_spec hCore hsk hvalid ws hws r x out0 hout0_len) ?_
  rintro ⟨ws1, out1⟩ ⟨hws1, hout1_len, hsh4, hp32, hr32, hfors_sec, hfors_auth, hht_all⟩
  step with host_top_cache_root_spec _ _ _ _ hsk.top_cache hvalid.top_cache_valid as ⟨root, hroot⟩
  have hsalt_val : (_root_.blincs_verify.shape.SALT_LEN).val = 32 := by
    unfold _root_.blincs_verify.shape.SALT_LEN; rfl
  have hsig_ge68 : 68 ≤ out1.val.length := by
    rw [hout1_len]
    unfold BlincsSpec.ShapeSpec.sigLen BlincsSpec.ShapeSpec.headerLen; omega
  step as ⟨i2, hi2⟩
  have hi2_val : i2.val = 68 := by omega
  step with core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
    { start := 36#usize, «end» := i2 } out1 (by simp; omega) (by simp; omega)
    as ⟨s1, hs1_eq, _⟩
  step as ⟨s2, hs2⟩
  step with host_ct_eq_bytes_spec s1 s2 as ⟨b, hb⟩
  have hs1_eq_r : sliceToList s1 = bytesToList r := by
    have h1 : sliceToList s1 = ((sliceToList out1).drop 36).take 32 := by
      unfold sliceToList
      rw [hs1_eq, hi2_val]
      simp [List.slice, List.map_take, List.map_drop]
    rw [h1, hr32]
  have hs2_eq_r : sliceToList s2 = bytesToList r := by
    unfold sliceToList bytesToList; rw [hs2]; simp [Array.to_slice]
  have hb_true : b = true := by
    rw [hb, hs1_eq_r, hs2_eq_r]; simp
  simp only [hb_true, ↓reduceIte, bind_ok]
  rw [host_finalize_and_verify_sig_spec hCore hsk.vk root x out1 none]
  have ⟨hparse, hrec⟩ := blincs_spec_any_shape_parse_and_reconstruct
    hsk.sk.shape hsv hvalid.shape_canonical
    (bytesToList hsk.sk.sk_tree) (bytesToList hsk.sk.p) (bytesToList r) (bytesToList x)
    (sliceToList out1) (by rw [sliceToList_length, hout1_len])
    hsh4 hp32 hr32 hfors_sec hfors_auth hht_all
  have hroot_eq : BlincsSpec.reconstructRootSpec { shape := shapeToSpec hsk.sk.shape, p := bytesToList hsk.sk.p, r := bytesToList r }
      (bytesToList x) (sliceToList out1) = bytesToList root := by
    rw [hrec, hroot]
  have hvk_eq : BlincsSpec.vkCommit24 (bytesToList hsk.sk.p) (bytesToList root) (shapeToSpec hsk.sk.shape).raw = bytesToList hsk.vk := by
    rw [hroot]
    exact hvalid.vk_valid.symm
  simp only [glitchCheckOk, hparse, hroot_eq, hvk_eq, decide_true, Bool.and_self, true_and, ↓reduceIte, bind_ok]
  apply wp_ok
  exact ⟨hws1, hout1_len, hsh4, hp32, hr32, hfors_sec, hfors_auth, hht_all⟩

/-- **CROWN JEWEL #5 — Full Zero-Gap Host Public-API Signing -> Verifier & Streaming Verifier Round-Trip:**
    Starting ONLY from raw `core_secret` (36 B), `verifying_key` (24 B), canonical `cache_bytes`,
    `fresh_entropy` (32 B), `ctx` (`≤ 255` B), `msg`, and any streaming chunk partition `chunks`
    with `chunks.flatMap sliceToList = sliceToList msg` — with **ZERO** external
    `WorkspaceValid`, `HostSigningKeyValid`, or `hx_eq` hypotheses:
    composes live Rust:
      1. `params::SigningWorkspace::new`
      2. `host::SigningKey::from_core_secret_and_cache`
      3. `content::prepare_sign_slice_with` (hedged salt `r`, `k_msg`, `d_msg`, `x`)
      4. `host::SigningKey::assemble_and_verify` (`assemble_once` + pre-release `ct_eq_bytes`
         salt check + `finalize_and_verify_sig_with` self-verification!)
      5. `blincs_verify::VerifyingKey::verify` (one-shot verifier)
      6. `blincs_verify::VerifyingKey::verifier` -> `Verifier::update*` -> `Verifier::verify`
         (streaming verifier)
    and proves BOTH verifiers ALWAYS return `Ok(())` across ALL valid Option 3 + Design X shapes
    (`1 ≤ d ≤ 4`, `1 ≤ h_l ≤ 40`, `8 ≤ H ≤ 46`)! -/
theorem rust_host_full_pipeline_verify_and_stream_verify_roundtrip
    [hHost : Blake3CoreHost] (hCoreHost : Blake3CoreHostSound)
    (core_secret : Array Std.U8 36#usize)
    (verifying_key : blincs_verify.VerifyingKey)
    (cache_bytes : Slice Std.U8)
    (fresh_entropy : Array Std.U8 32#usize)
    (ctx msg : Slice Std.U8) (chunks : List (Slice Std.U8))
    (sh : BlincsSpec.ShapeSpec)
    (hshape : BlincsSpec.shapeFromBytes ((bytesToList core_secret).take 4) = some sh)
    (hcache_len :
      let h_top := sh.heights.getD (sh.d - 1) 0
      let p_cut := if h_top > 6 then h_top - min (h_top - 6) 14 else h_top
      cache_bytes.val.length = 2 ^ (h_top - p_cut) * 16)
    (hcache_front :
      let raw4 := (bytesToList core_secret).take 4
      let ent := (bytesToList core_secret).drop 4
      let p := derivePSpec ent raw4
      let sk_tree := deriveSkTreeSpec ent raw4
      let top_l := sh.d - 1
      let h_top := sh.heights.getD top_l 0
      let p_cut := if h_top > 6 then h_top - min (h_top - 6) 14 else h_top
      ∀ u (_hu : u < 2 ^ (h_top - p_cut)),
        ((sliceToList cache_bytes).drop (u * 16)).take 16 =
          htNodeSpec sk_tree p top_l 0 h_top p_cut u)
    (hvk_valid :
      let raw4 := (bytesToList core_secret).take 4
      let ent := (bytesToList core_secret).drop 4
      let p := derivePSpec ent raw4
      let sk_tree := deriveSkTreeSpec ent raw4
      let top_l := sh.d - 1
      let h_top := sh.heights.getD top_l 0
      bytesToList verifying_key =
        vkCommit24 p (htNodeSpec sk_tree p top_l 0 h_top h_top 0) raw4)
    (hctx : ctx.val.length ≤ 255)
    (htot : 10 + ctx.val.length + msg.val.length ≤ Usize.max)
    (hchunks : chunks.flatMap sliceToList = sliceToList msg)
    (hlen : 2 + ctx.val.length + (chunks.flatMap sliceToList).length ≤ 1024 * (2 ^ 54 - 1)) :
    (do
      let ws ← BlincsHost.blincs.params.SigningWorkspace.new
      let hsk_res ← BlincsHost.blincs.host.SigningKey.from_core_secret_and_cache
        core_secret verifying_key cache_bytes
      match hsk_res with
      | .Err _ => fail .panic
      | .Ok hsk =>
        let (r, _, x) ← BlincsHost.blincs.content.prepare_sign_slice_with
          BlincsHost.blincs.blincs_verify.backend.Blake3ServilBackend.Insts.BlincsBackendSignBackend
          hsk.sk hsk.vk fresh_entropy ctx msg
        let (sig, _) ← BlincsHost.blincs.host.SigningKey.assemble_and_verify hsk ws r x
        let v_oneshot ← blincs_verify.VerifyingKey.verify verifying_key ctx msg sig
        let v_stream ← (do
          let init ← blincs_verify.VerifyingKey.verifier verifying_key ctx sig
          match init with
          | .Err e => ok (core.result.Result.Err e)
          | .Ok v =>
            let v1 ← BlincsStreamingProof.feedVerifier v chunks
            blincs_verify.Verifier.verify v1)
        ok (v_oneshot, v_stream)) ⦃ res =>
      res = (core.result.Result.Ok (), core.result.Result.Ok ()) ⦄ := by
  refine res_bind host_signing_workspace_new_spec ?_
  intro ws hws
  refine res_bind (host_signing_key_from_core_secret_and_cache_spec
    hCoreHost core_secret verifying_key cache_bytes) ?_
  intro hsk_res hhsk_res
  simp only [hshape] at hhsk_res
  have hhsk_ok := hhsk_res.2 hcache_len hcache_front
  simp only [hvk_valid, ↓reduceIte] at hhsk_ok
  rcases hhsk_ok with ⟨hsk, rfl, hvalid, _, _, _, _, hvk_hsk⟩
  refine res_bind (host_prepare_sign_slice_spec hCoreHost hsk.sk hsk.vk fresh_entropy ctx msg hctx htot) ?_
  rintro ⟨r, d_msg, x⟩ ⟨_, hd_msg, hx⟩
  refine res_bind (host_assemble_and_verify_spec hCoreHost hsk hvalid ws hws r x) ?_
  rintro ⟨sig, ws'⟩ ⟨_, hsig_l, hsh, hp, hr, hfors_sec, hfors_auth, hht_all⟩
  have hvk_eq_bytes : bytesToList verifying_key =
      vkCommit24 (bytesToList hsk.sk.p)
        (htNodeSpec (bytesToList hsk.sk.sk_tree) (bytesToList hsk.sk.p)
          (hsk.sk.shape.d.val - 1) 0
          ((shapeToSpec hsk.sk.shape).heights.getD (hsk.sk.shape.d.val - 1) 0)
          ((shapeToSpec hsk.sk.shape).heights.getD (hsk.sk.shape.d.val - 1) 0) 0)
        (bytesToList hsk.sk.shape.raw) := by
    rw [hvk_valid, ← hvk_hsk, hvalid.vk_valid]
  have hverify_true :
      BlincsSpec.verifySpec (bytesToList verifying_key) (sliceToList ctx) (sliceToList msg)
        (sliceToList sig) = true := by
    have hspec := blincs_spec_any_shape_roundtrip_complete
      hsk.sk.shape hvalid.shape_valid hvalid.shape_canonical
      (bytesToList hsk.sk.sk_tree) (bytesToList hsk.sk.p) (bytesToList r)
      (sliceToList ctx) (sliceToList msg) (sliceToList sig)
      (by rw [sliceToList_length]; exact hctx)
      (by unfold bytesToList; simp [hsk.sk.p.property])
      (by unfold bytesToList; simp [r.property])
      (by unfold sliceToList; simp [hsig_l])
    have hx_match : bytesToList x =
        deriveXSpec (bytesToList hsk.sk.p)
          (blake3Keyed
            (deriveKMsgSpec (bytesToList hsk.sk.p)
              (vkCommit24 (bytesToList hsk.sk.p)
                (htNodeSpec (bytesToList hsk.sk.sk_tree) (bytesToList hsk.sk.p)
                  (hsk.sk.shape.d.val - 1) 0
                  ((shapeToSpec hsk.sk.shape).heights.getD (hsk.sk.shape.d.val - 1) 0)
                  ((shapeToSpec hsk.sk.shape).heights.getD (hsk.sk.shape.d.val - 1) 0) 0)
                (shapeToSpec hsk.sk.shape).raw)
              (bytesToList r) (shapeToSpec hsk.sk.shape).raw)
            (ctxFrame (sliceToList ctx) (sliceToList msg)))
          (bytesToList r) := by
      rw [hx, hd_msg, hvalid.vk_valid]; rfl
    rw [hvk_eq_bytes]
    apply hspec hsh hp hr
    · intro i hi; rw [← hx_match]; exact hfors_sec i hi
    · intro i h hi hh; rw [← hx_match]; exact hfors_auth i h hi hh
    · intro l hl; rw [← hx_match]; exact hht_all l hl
  refine res_bind (BlincsEndToEndProof.rust_verifying_key_verify_iff_spec hCoreHost.sign.verify verifying_key ctx msg sig (by omega)) ?_
  intro v_oneshot hv_oneshot
  have hv1_ok : v_oneshot = core.result.Result.Ok () := hv_oneshot.mpr hverify_true
  refine res_bind (BlincsStreamingProof.rust_verifying_key_streaming_verifier_iff_spec
      hCoreHost.sign.verify verifying_key ctx sig chunks hlen) ?_
  intro v_stream hv_stream
  have hv2_ok : v_stream = core.result.Result.Ok () := by
    apply hv_stream.mpr
    rw [hchunks]
    exact hverify_true
  apply wp_ok
  rw [hv1_ok, hv2_ok]

end BlincsHostPipelineProof
