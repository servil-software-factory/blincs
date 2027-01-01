/-
  HostForsProof.lean — Formal verification of the live-extracted host wide-SIMD binary FORS
  signer `BlincsHost.blincs.few_time.fors_sign_host` (`src/few_time.rs` under `--features std`):
    - Phase 1: L2-hot per-tree PRF + LEAF + `h = 1..=5` (`4,096 -> 128`)
    - Phase 2: Fused cross-tree SIMD waves across all 11 trees for `h = 6..=12`
      (`704 -> 352 -> 176 -> 88 -> 44 -> 22 -> 11`)
    - Final 4-call `Fold11` returning `forsRootSpec (bytesToList sk.sk_tree) (bytesToList sk.p) j.val`
      and producing the exact `2,288`-byte FORS wire section verified by `forsVerifyPKSpec`.

  Zero custom axioms, zero `opaque`, zero `sorry`.
-/
import Aeneas
import BlincsFlagshipVerify
import BlincsHostVerify
import BlincsSpec
import SignerSpec
import BackendContract
import ShapeAndTweaksProof
import ServilVerifyProof
import EndToEndFlagshipProof
import HostContract

open Aeneas Aeneas.Std Result ControlFlow Error
open BlincsSpec BlincsSignerSpec BlincsFlagshipProof BlincsShapeProof
open BlincsServilVerifyProof BlincsHostProof

set_option linter.concreteInstances false
set_option warn.classDefReducibility false
set_option maxHeartbeats 2400000

namespace BlincsHostForsProof

/-! ### 1. Helper Lemmas for FORS Bitwise / Tweak Arithmetic -/

private theorem usize_and_one_val (x : Std.Usize) : (x &&& 1#usize).val = x.val % 2 := by
  rw [UScalar.val_and]
  have h1 : (1#usize).val = 2 ^ 1 - 1 := rfl
  rw [h1, Nat.and_two_pow_sub_one_eq_mod]

private theorem usize_numBits_ge32 : 32 ≤ System.Platform.numBits := by
  rcases System.Platform.numBits_eq with h | h <;> omega

private theorem usize_shr_val (x s : Std.Usize) (hs : s.val < 32) :
    (x >>> s) ⦃ r => r.val = x.val / 2 ^ s.val ⦄ := by
  have hlt : s.val < System.Platform.numBits := by have := usize_numBits_ge32; omega
  step as ⟨r, hr⟩
  rw [hr, Nat.shiftRight_eq_div_pow]

private theorem usize_xor_one_val (x : Std.Usize) : (x ^^^ 1#usize).val = x.val ^^^ 1 := by
  rw [UScalar.val_xor]; rfl

private theorem fors_node_tweak_add (j tree h u : Nat) :
    tForsNode j tree h 0 + u = tForsNode j tree h u := by
  unfold tForsNode tFors; omega

private theorem fors_leaf_tweak_add (j tree k : Nat) :
    tForsLeaf j tree 0 + k = tForsLeaf j tree k := by
  unfold tForsLeaf tFors; omega

private theorem fors_t_eq [Blake3CoreHost] :
    BlincsHost.blincs.blincs_verify.shape.FORS_T ⦃ r => r = 4096#usize ⦄ := by
  unfold BlincsHost.blincs.blincs_verify.shape.FORS_T
    BlincsHost.blincs.blincs_verify.shape.FORS_A _root_.blincs_verify.shape.FORS_A
  simp only [bind_ok]
  have h12 : (12#usize).val < System.Platform.numBits := by
    have := usize_numBits_ge32; have : (12#usize).val = 12 := rfl; omega
  step as ⟨r, hr⟩
  apply UScalar.eq_of_val_eq
  have : (4096#usize).val = 4096 := rfl
  rw [hr, Nat.shiftLeft_eq]
  have hsz : 1 * 2 ^ 12 < Usize.size := by scalar_tac
  rw [Nat.mod_eq_of_lt hsz]; decide

private theorem fors_section_len_eq [Blake3CoreHost] :
    BlincsHost.blincs.blincs_verify.shape.FORS_SECTION_LEN ⦃ r => r = 2288#usize ⦄ := by
  unfold BlincsHost.blincs.blincs_verify.shape.FORS_SECTION_LEN
    _root_.blincs_verify.shape.FORS_SECTION_LEN
    _root_.blincs_verify.shape.FORS_K _root_.blincs_verify.shape.FORS_A
    _root_.blincs_verify.shape.N
  step*

/-- Single-level step for `fors_sign_host_loop0_loop0` (used symmetrically for odd & even `h_parent`). -/
private theorem fors_p1_step [host : Blake3CoreHost] (hCore : Blake3CoreHostSound)
    (pub_bulk : _root_.blake3_servil_core.throughput.Compressor) (p skTree : List UInt8)
    (hpub : hCore.sign.verify.CompSpec pub_bulk (.keyed p))
    (j : Std.U64) (hj : j.val < 2 ^ 46) (tree : Nat) (htree : tree < 11)
    (h_parent : Nat) (hhp : 1 ≤ h_parent ∧ h_parent ≤ 5)
    (base_ctr : Std.U64) (hbase : base_ctr.val = tForsNode j.val tree h_parent 0)
    (fors_out : Slice Std.U8) (hfout_len : fors_out.val.length = 2288)
    (src dst : Slice (Array Std.U8 16#usize))
    (hsrc_len : src.val.length = 4096) (hdst_len : dst.val.length = 4096)
    (stride np auth_off sib_idx : Std.Usize)
    (hstride : stride.val = 2 ^ (13 - h_parent))
    (hnp : np.val = 2 ^ (12 - h_parent))
    (hauth : auth_off.val = (h_parent * 11 + tree) * 16)
    (hsib : sib_idx.val < stride.val)
    (hsrc_spec : ∀ u (hu : u < stride.val),
      bytesToList (src.val[u]'(by
        have h13 : 2 ^ (13 - h_parent) ≤ 4096 := by
          have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 13 - h_parent ≤ 12 by omega)
          simpa using this
        omega)) = forsTreeNodeSpec skTree p j.val tree (h_parent - 1) u)
    (dstFirst : Bool) :
    (do
      let i10 ← auth_off + 16#usize
      let (s, index_mut_back) ←
        core.slice.index.Slice.index_mut
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) fors_out
          { start := auth_off, «end» := i10 }
      let a ← Slice.index_usize src sib_idx
      let s1 ← lift (Array.to_slice a)
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
      let s3 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice (Array Std.U8 16#usize))
          src { «end» := stride }
      let s4 ← BlincsHost.blincs.core.slice.SliceArray.as_flattened s3
      let (pairs, _) ← BlincsHost.blincs.core.slice.Slice.as_chunks 32#usize s4
      let (s5, index_mut_back1) ←
        core.slice.index.Slice.index_mut
          (core.slice.index.SliceIndexRangeToUsizeSlice (Array Std.U8 16#usize))
          dst { «end» := np }
      let s6 ←
        BlincsHost.blincs.blake3_servil_core.throughput.Compressor.compress_many_32_sequential_trunc16
          pub_bulk pairs base_ctr s5
      let dst2 := index_mut_back1 s6
      let fors_out2 := index_mut_back s2
      ok (if dstFirst then (fors_out2, dst2, src) else (fors_out2, src, dst2))) ⦃ res =>
      ∃ (_h1 : res.1.val.length = 2288) (_h2 : res.2.1.val.length = 4096) (_h3 : res.2.2.val.length = 4096),
      ((sliceToList res.1).drop auth_off.val).take 16 =
        forsTreeNodeSpec skTree p j.val tree (h_parent - 1) sib_idx.val ∧
      (∀ q, q + 16 ≤ 2288 → (q + 16 ≤ auth_off.val ∨ auth_off.val + 16 ≤ q) →
        ((sliceToList res.1).drop q).take 16 = ((sliceToList fors_out).drop q).take 16) ∧
      (∀ u (hu : u < np.val),
        bytesToList ((if dstFirst then res.2.1 else res.2.2).val[u]'(by
          have h12 : 2 ^ (12 - h_parent) ≤ 2048 := by
            have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 12 - h_parent ≤ 11 by omega)
            simpa using this
          cases dstFirst <;> simp <;> omega)) = forsTreeNodeSpec skTree p j.val tree h_parent u) ⦄ := by
  have hauth_le : auth_off.val + 16 ≤ 2288 := by omega
  have h16v : (16#usize).val = 16 := rfl
  step as ⟨i10, hi10⟩
  step as ⟨s, iback, _hs_eq, hs_len, hiback⟩
  step as ⟨a, ha_eq⟩
  simp only [Std.lift, bind_ok]
  have hs_l : s.val.length = 16 := by simpa [Slice.length, hi10, h16v] using hs_len
  step as ⟨s2, hs2_eq⟩
  have hstr_le : stride.val ≤ 4096 := by
    have : 13 - h_parent ≤ 12 := by omega
    have := Nat.pow_le_pow_right (by decide : 0 < 2) this
    omega
  step as ⟨s3, hs3_eq, hs3_len⟩
  have hs3_l : s3.val.length = 2 * np.val := by
    have hpow : 2 ^ (13 - h_parent) = 2 * 2 ^ (12 - h_parent) := by
      rw [show 13 - h_parent = (12 - h_parent) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    simpa [Slice.length, hstride, hnp, hpow] using hs3_len
  have hnp_le : np.val ≤ 2048 := by
    have : 12 - h_parent ≤ 11 := by omega
    have := Nat.pow_le_pow_right (by decide : 0 < 2) this
    omega
  step with host_as_flattened16_spec s3 (by scalar_tac) as ⟨s4, hs4⟩
  step with host_as_chunks32_flat_spec s3 s4 np.val hs4 hs3_l as ⟨pairs, _rem, hp_len, hp_elem⟩
  step as ⟨s5, iback1, _hs5_eq, hs5_len, hiback1⟩
  have hctr_bd : base_ctr.val + pairs.val.length ≤ 2 ^ 64 := by
    rw [hbase, hp_len]; unfold tForsNode tFors hi6 lo40
    have : 12 - h_parent ≤ 11 := by omega
    have := Nat.pow_le_pow_right (by decide : 0 < 2) this
    omega
  step with hCore.compressor_compress_many_32_sequential_trunc16_keyed
    pub_bulk p pairs base_ctr s5 hpub (by simpa [Slice.length, hp_len] using hs5_len) hctr_bd
    as ⟨s6, hs6_len, hs6_elem⟩
  -- Assemble postconditions for `fors_out2` and `dst2`
  have hfout2_val : (iback s2).val = fors_out.val.setSlice! auth_off.val a.val := by
    rw [hiback s2, hs2_eq]; simp [Slice.setSlice!]
  have hcopy := slice_take16_of_setSlice16 fors_out (iback s2) a auth_off.val (by omega) hfout2_val
  have hdst2_val : (iback1 s6).val = dst.val.setSlice! 0 s6.val := hiback1 s6
  have hdst2_len : (iback1 s6).val.length = 4096 := by
    rw [hdst2_val, List.length_setSlice!, hdst_len]
  have hmain : ∀ u (hu : u < np.val),
      bytesToList ((iback1 s6).val[u]'(by
        have h12 : 2 ^ (12 - h_parent) ≤ 2048 := by
          have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 12 - h_parent ≤ 11 by omega)
          simpa using this
        omega)) = forsTreeNodeSpec skTree p j.val tree h_parent u := by
    intro u hu
    have hget : (iback1 s6).val[u]'(by omega) = s6.val[u]'(by omega) := by
      have hg := List.getElem_setSlice!_middle dst.val s6.val 0 u ⟨Nat.zero_le u, by omega, by omega⟩
      have h1 : (iback1 s6).val[u]'(by omega) = (dst.val.setSlice! 0 s6.val)[u]'(by rw [List.length_setSlice!]; omega) := by
        simp [hdst2_val]
      simpa using h1.trans hg
    rw [hget, hs6_elem u (by omega), hp_elem u (by omega), hbase, fors_node_tweak_add]
    have hstr2np : stride.val = 2 * np.val := by simpa [Slice.length, hs3_len] using hs3_l
    have hs3_l_get : ∀ idx (hidx : idx < stride.val), s3.val[idx]'(by omega) = src.val[idx]'(by omega) := by
      intro idx hidx
      have h1 : s3.val[idx]'(by omega) = (List.slice 0 stride.val src.val)[idx]'(by rw [← hs3_eq]; omega) := by
        simp [hs3_eq]
      rw [h1]; simp [List.slice]
    have h2u : 2 * u < stride.val := by omega
    have h2u1 : 2 * u + 1 < stride.val := by omega
    rw [hs3_l_get (2 * u) h2u, hs3_l_get (2 * u + 1) h2u1,
        hsrc_spec (2 * u) h2u, hsrc_spec (2 * u + 1) h2u1]
    have hhp_eq : h_parent = (h_parent - 1) + 1 := by omega
    conv_rhs => rw [hhp_eq]; unfold forsTreeNodeSpec merkleNode forsNodeHash
    rw [← hhp_eq]; rfl
  cases dstFirst
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨by rw [hcopy.1, hfout_len], hsrc_len, hdst2_len,
      by rw [hcopy.2.1, ha_eq]; exact hsrc_spec sib_idx.val hsib,
      fun q hq hdisj => hcopy.2.2 q (by omega) hdisj, hmain⟩
  · simp only [↓reduceIte]
    exact ⟨by rw [hcopy.1, hfout_len], hdst2_len, hsrc_len,
      by rw [hcopy.2.1, ha_eq]; exact hsrc_spec sib_idx.val hsib,
      fun q hq hdisj => hcopy.2.2 q (by omega) hdisj, hmain⟩

/-! ### 2. Phase 1 Inner Loop (`h_parent = 1..=5`) & Outer Loop (`i = 0..11`) -/

private theorem fors_p1_inner_spec [host : Blake3CoreHost] (hCore : Blake3CoreHostSound)
    (pub_bulk : _root_.blake3_servil_core.throughput.Compressor) (p skTree : List UInt8)
    (hpub : hCore.sign.verify.CompSpec pub_bulk (.keyed p))
    (j : Std.U64) (hj : j.val < 2 ^ 46)
    (i2 : Std.Usize) (hi2 : i2.val < 11) (i_u8 : Std.U8) (hiu8 : i_u8.val = i2.val)
    (target : Std.Usize) (htarget : target.val < 4096)
    (fors_out : Slice Std.U8) (raw_buf cur_buf : Slice (Array Std.U8 16#usize))
    (hfout_len : fors_out.val.length = 2288)
    (hraw_len : raw_buf.val.length = 4096) (hcur_len : cur_buf.val.length = 4096)
    (hcur_init : ∀ u (hu : u < 4096),
      bytesToList (cur_buf.val[u]'(by omega)) = forsTreeNodeSpec skTree p j.val i2.val 0 u) :
    BlincsHost.blincs.few_time.fors_sign_host_loop0_loop0
      11#usize 16#usize j fors_out pub_bulk raw_buf cur_buf i2 i_u8 target 4096#usize 1#usize ⦃ res =>
      ∃ (_h1 : res.1.val.length = 2288) (_h2 : res.2.1.val.length = 4096) (_h3 : res.2.2.val.length = 4096),
      (∀ u (hu : u < 128),
        bytesToList (res.2.1.val[u]'(by omega)) = forsTreeNodeSpec skTree p j.val i2.val 5 u) ∧
      (∀ h, h < 5 →
        ((sliceToList res.1).drop (((h + 1) * 11 + i2.val) * 16)).take 16 =
          forsTreeNodeSpec skTree p j.val i2.val h ((target.val / 2 ^ h) ^^^ 1)) ∧
      (∀ t, t < 11 →
        ((sliceToList res.1).drop (t * 16)).take 16 = ((sliceToList fors_out).drop (t * 16)).take 16) ∧
      (∀ t h, t < 11 → t ≠ i2.val → h < 5 →
        ((sliceToList res.1).drop (((h + 1) * 11 + t) * 16)).take 16 =
          ((sliceToList fors_out).drop (((h + 1) * 11 + t) * 16)).take 16) ⦄ := by
  unfold BlincsHost.blincs.few_time.fors_sign_host_loop0_loop0
  apply loop.spec
    (measure := fun st => 6 - st.2.2.2.2.val)
    (inv := fun st =>
      let fout := st.1
      let rbuf := st.2.1
      let cbuf := st.2.2.1
      let stride := st.2.2.2.1
      let hp := st.2.2.2.2
      ∃ (_hhp1 : 1 ≤ hp.val) (_hhp6 : hp.val ≤ 6)
        (_hstr : stride.val = 2 ^ (13 - hp.val))
        (_hfl : fout.val.length = 2288) (_hrl : rbuf.val.length = 4096) (_hcl : cbuf.val.length = 4096),
      (hp.val % 2 = 1 → ∀ u (hu : u < stride.val),
        bytesToList (cbuf.val[u]'(by
          have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 13 - hp.val ≤ 12 by omega)
          omega)) = forsTreeNodeSpec skTree p j.val i2.val (hp.val - 1) u) ∧
      (hp.val % 2 = 0 → ∀ u (hu : u < stride.val),
        bytesToList (rbuf.val[u]'(by
          have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 13 - hp.val ≤ 12 by omega)
          omega)) = forsTreeNodeSpec skTree p j.val i2.val (hp.val - 1) u) ∧
      (∀ h, h < hp.val - 1 →
        ((sliceToList fout).drop (((h + 1) * 11 + i2.val) * 16)).take 16 =
          forsTreeNodeSpec skTree p j.val i2.val h ((target.val / 2 ^ h) ^^^ 1)) ∧
      (∀ t, t < 11 →
        ((sliceToList fout).drop (t * 16)).take 16 = ((sliceToList fors_out).drop (t * 16)).take 16) ∧
      (∀ t h, t < 11 → t ≠ i2.val → h < 5 →
        ((sliceToList fout).drop (((h + 1) * 11 + t) * 16)).take 16 =
          ((sliceToList fors_out).drop (((h + 1) * 11 + t) * 16)).take 16))
  · intro ⟨fout, rbuf, cbuf, stride, hp⟩
      ⟨hhp1, hhp6, hstr, hfl, hrl, hcl, hodd, heven, hauth_prev, hsec_pres, hother_pres⟩
    dsimp only at hhp1 hhp6 hstr hfl hrl hcl hodd heven hauth_prev hsec_pres hother_pres
    unfold BlincsHost.blincs.few_time.fors_sign_host_loop0_loop0.body
    by_cases hle5 : hp ≤ 5#usize
    · simp only [hle5, ↓reduceIte]
      have hhp5 : hp.val ≤ 5 := by scalar_tac
      have hstr_pos : stride.val = 2 ^ (13 - hp.val) := hstr
      step as ⟨np, hnp⟩
      have hnp_eq : np.val = 2 ^ (12 - hp.val) := by
        have h2 : (2#usize).val = 2 := rfl
        have hpow : 2 ^ (13 - hp.val) = 2 ^ (12 - hp.val) * 2 := by
          rw [show 13 - hp.val = (12 - hp.val) + 1 by omega, Nat.pow_succ]
        rw [hnp, hstr_pos, hpow]; exact Nat.mul_div_cancel _ (by decide)
      step as ⟨shift, hshift⟩
      step with usize_shr_val target shift (by omega) as ⟨i3, hi3⟩
      simp only [Std.lift, bind_ok]
      step as ⟨i4, hi4⟩
      step as ⟨i5, hi5⟩
      step as ⟨i6, hi6⟩
      step as ⟨i7, hi7⟩
      step as ⟨auth_off, hauth_off⟩
      have hauth_eq : auth_off.val = (hp.val * 11 + i2.val) * 16 := by
        have h11 : (11#usize).val = 11 := rfl
        have h16 : (16#usize).val = 16 := rfl
        omega
      have hi8_val : (UScalar.cast .U8 hp).val = hp.val := by
        rw [UScalar.cast_val_eq]; have : UScalarTy.U8.numBits = 8 := rfl; rw [this]; omega
      step with rust_shape_t_fors_node_spec j i_u8 (UScalar.cast .U8 hp) 0#u16
        hj (by omega) (by rw [hi8_val]; omega) (by rw [hi8_val]; omega)
        (by rw [hi8_val]; exact Nat.two_pow_pos _)
        as ⟨base_ctr, _, hbase_val⟩
      rw [hiu8, hi8_val] at hbase_val
      have hsib_val : (i3 ^^^ 1#usize).val = (target.val / 2 ^ (hp.val - 1)) ^^^ 1 := by
        rw [usize_xor_one_val, hi3, hshift]
      have hsib_lt : (i3 ^^^ 1#usize).val < stride.val := by
        rw [hsib_val, hstr_pos]
        have hpow : 4096 = 2 ^ (hp.val - 1) * 2 ^ (13 - hp.val) := by
          rw [← Nat.pow_add, show hp.val - 1 + (13 - hp.val) = 12 by omega]
        have hdiv_lt : target.val / 2 ^ (hp.val - 1) < 2 ^ (13 - hp.val) :=
          Nat.div_lt_of_lt_mul (by omega)
        by_cases he : (target.val / 2 ^ (hp.val - 1)) % 2 = 0
        · rw [nat_xor_one_even _ he]
          have h2e : 2 ^ (13 - hp.val) % 2 = 0 := by
            rw [show 13 - hp.val = (12 - hp.val) + 1 by omega, Nat.pow_succ]; omega
          omega
        · have hodd_q : (target.val / 2 ^ (hp.val - 1)) % 2 = 1 := by omega
          have hpos_q : 1 ≤ target.val / 2 ^ (hp.val - 1) :=
            Nat.pos_of_ne_zero (fun h0 => by rw [h0] at hodd_q; simp at hodd_q)
          rw [nat_xor_one_odd _ hodd_q]; omega
      have hpar : (hp &&& 1#usize = 1#usize) ↔ hp.val % 2 = 1 := by
        constructor
        · intro h; have := congrArg UScalar.val h; rw [usize_and_one_val] at this; exact this
        · intro h; apply UScalar.eq_of_val_eq; rw [usize_and_one_val]; exact h
      have hnp_le2048 : np.val ≤ 2048 := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 12 - hp.val ≤ 11 by omega)
        omega
      -- Dispatch directly on parity of `hp` using `fors_p1_step` + `res_bind`!
      by_cases hodd_c : (hp &&& 1#usize) = 1#usize
      · simp only [hodd_c, ↓reduceIte]
        have hpar1 : hp.val % 2 = 1 := hpar.mp hodd_c
        have hst := fors_p1_step hCore pub_bulk p skTree hpub j hj i2.val hi2 hp.val ⟨hhp1, hhp5⟩
          base_ctr hbase_val fout hfl cbuf rbuf hcl hrl stride np auth_off (i3 ^^^ 1#usize)
          hstr_pos hnp_eq hauth_eq hsib_lt (hodd hpar1) true
        refine res_bind_eq (f := fun (fors_out1, raw_buf1, cur_buf1) => do
            let h_parent1 ← hp + 1#usize
            ok (cont (fors_out1, raw_buf1, cur_buf1, np, h_parent1)))
          (by simp only [Std.lift, bind_ok, Std.bind_assoc, ↓reduceIte]; rfl) hst ?_
        rintro ⟨fout1, rbuf1, cbuf1⟩ ⟨hfl1, hrl1, hcl1, ha1, hpres1, hdst1⟩
        step as ⟨hp1, hhp1_val⟩
        refine ⟨⟨by omega, by omega, by rw [hnp_eq, hhp1_val]; congr 1; omega, hfl1, hrl1, hcl1,
          fun hc => by omega,
          fun _ u hu => by
            have h1 : hp1.val - 1 = hp.val := by omega
            rw [h1]; simpa using hdst1 u hu,
          ?_, ?_, ?_⟩, show 6 - hp1.val < 6 - hp.val by omega⟩
        · intro h hh
          by_cases heq : h = hp.val - 1
          · subst heq
            have : ((hp.val - 1 + 1) * 11 + i2.val) * 16 = auth_off.val := by omega
            rw [this, ← hsib_val]; exact ha1
          · rw [hpres1 (((h + 1) * 11 + i2.val) * 16) (by omega) (by omega)]
            exact hauth_prev h (by omega)
        · intro t ht
          rw [hpres1 (t * 16) (by omega) (by omega)]; exact hsec_pres t ht
        · intro t h ht hne hh5
          rw [hpres1 (((h + 1) * 11 + t) * 16) (by omega) (by omega)]; exact hother_pres t h ht hne hh5
      · simp only [hodd_c, ↓reduceIte]
        have hpar0 : hp.val % 2 = 0 := by have := mt hpar.mpr hodd_c; omega
        have hst := fors_p1_step hCore pub_bulk p skTree hpub j hj i2.val hi2 hp.val ⟨hhp1, hhp5⟩
          base_ctr hbase_val fout hfl rbuf cbuf hrl hcl stride np auth_off (i3 ^^^ 1#usize)
          hstr_pos hnp_eq hauth_eq hsib_lt (heven hpar0) false
        refine res_bind_eq (f := fun (fors_out1, raw_buf1, cur_buf1) => do
            let h_parent1 ← hp + 1#usize
            ok (cont (fors_out1, raw_buf1, cur_buf1, np, h_parent1)))
          (by simp only [Std.lift, bind_ok, Std.bind_assoc, Bool.false_eq_true, ↓reduceIte]; rfl) hst ?_
        rintro ⟨fout1, rbuf1, cbuf1⟩ ⟨hfl1, hrl1, hcl1, ha1, hpres1, hdst1⟩
        step as ⟨hp1, hhp1_val⟩
        refine ⟨⟨by omega, by omega, by rw [hnp_eq, hhp1_val]; congr 1; omega, hfl1, hrl1, hcl1,
          fun _ u hu => by
            have h1 : hp1.val - 1 = hp.val := by omega
            rw [h1]; simpa using hdst1 u hu,
          fun hc => by omega, ?_, ?_, ?_⟩, show 6 - hp1.val < 6 - hp.val by omega⟩
        · intro h hh
          by_cases heq : h = hp.val - 1
          · subst heq
            have : ((hp.val - 1 + 1) * 11 + i2.val) * 16 = auth_off.val := by omega
            rw [this, ← hsib_val]; exact ha1
          · rw [hpres1 (((h + 1) * 11 + i2.val) * 16) (by omega) (by omega)]
            exact hauth_prev h (by omega)
        · intro t ht
          rw [hpres1 (t * 16) (by omega) (by omega)]; exact hsec_pres t ht
        · intro t h ht hne hh5
          rw [hpres1 (((h + 1) * 11 + t) * 16) (by omega) (by omega)]; exact hother_pres t h ht hne hh5
    · simp only [hle5, ↓reduceIte]
      have hhp_eq6 : hp.val = 6 := by scalar_tac
      have hstr128 : stride.val = 128 := by rw [hstr, hhp_eq6]; decide
      apply wp_ok
      refine ⟨hfl, hrl, hcl, ?_, ?_, hsec_pres, hother_pres⟩
      · intro u hu
        have h := heven (by omega) u (by omega)
        simpa [hhp_eq6] using h
      · intro h hh; exact hauth_prev h (by omega)
  · dsimp only
    refine ⟨by scalar_tac, by scalar_tac, by
        have h1 : (1#usize).val = 1 := rfl
        have h4 : (4096#usize).val = 4096 := rfl
        have hpow : (4096 : Nat) = 2 ^ 12 := by decide
        rw [h1, h4]; omega,
      hfout_len, hraw_len, hcur_len,
      fun _ u hu => by
        have h1 : (1#usize).val = 1 := rfl
        have h4 : (4096#usize).val = 4096 := rfl
        simp only [h1]
        exact hcur_init u (by omega),
      fun hc => by have h1 : (1#usize).val = 1 := rfl; omega,
      fun _ hh => by have h1 : (1#usize).val = 1 := rfl; omega,
      fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩

/-- Phase 1 outer loop (`i = 0..11`): computes PRF + LEAF + `h = 1..=5` for all 11 FORS trees,
    writing all 11 leaf secrets + all `h ∈ 0..5` auth nodes into `fors_out` and all `11 * 128`
    `h = 5` subtree roots into `top_a`. -/
private theorem fors_p1_outer_spec [host : Blake3CoreHost] (hCore : Blake3CoreHostSound)
    (sk : BlincsHost.blincs.params.SecretKey)
    (pub_bulk : _root_.blake3_servil_core.throughput.Compressor)
    (hpub : hCore.sign.verify.CompSpec pub_bulk (.keyed (bytesToList sk.p)))
    (j : Std.U64) (hj : j.val < 2 ^ 46)
    (fors_idx : Array Std.U16 11#usize)
    (hidx : ∀ t (ht : t < 11), (fors_idx.val[t]'(by rw [Array.property]; exact ht)).val < 4096)
    (fors_out : Slice Std.U8) (raw_buf top_a cur_buf : Slice (Array Std.U8 16#usize))
    (hfout_len : fors_out.val.length = 2288)
    (hraw_len : raw_buf.val.length = 4096)
    (htopa_len : top_a.val.length = 1408)
    (hcur_len : cur_buf.val.length = 4096) :
    BlincsHost.blincs.few_time.fors_sign_host_loop0
      4096#usize 11#usize sk j fors_idx fors_out pub_bulk raw_buf top_a cur_buf 0#usize ⦃ res =>
      ∃ (_h1 : res.1.val.length = 2288) (_h2 : res.2.1.val.length = 4096)
        (_h3 : res.2.2.1.val.length = 1408) (_h4 : res.2.2.2.val.length = 4096),
      (∀ t (ht : t < 11),
        ((sliceToList res.1).drop (t * 16)).take 16 =
          forsSecretSpec (bytesToList sk.sk_tree) j.val t
            (fors_idx.val[t]'(by rw [Array.property]; exact ht)).val) ∧
      (∀ t h (ht : t < 11) (_hh : h < 5),
        ((sliceToList res.1).drop (((h + 1) * 11 + t) * 16)).take 16 =
          forsTreeNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) j.val t h
            (((fors_idx.val[t]'(by rw [Array.property]; exact ht)).val / 2 ^ h) ^^^ 1)) ∧
      (∀ t u (ht : t < 11) (_hu : u < 128),
        bytesToList (res.2.2.1.val[t * 128 + u]'(by omega)) =
          forsTreeNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) j.val t 5 u) ⦄ := by
  unfold BlincsHost.blincs.few_time.fors_sign_host_loop0
  apply loop.spec
    (measure := fun st => 11 - st.2.2.2.2.val)
    (inv := fun st =>
      let fout := st.1
      let rbuf := st.2.1
      let ta := st.2.2.1
      let cbuf := st.2.2.2.1
      let i2 := st.2.2.2.2
      ∃ (_hi2 : i2.val ≤ 11) (_hfl : fout.val.length = 2288) (_hrl : rbuf.val.length = 4096)
        (_htal : ta.val.length = 1408) (_hcl : cbuf.val.length = 4096),
      (∀ t (ht : t < i2.val),
        ((sliceToList fout).drop (t * 16)).take 16 =
          forsSecretSpec (bytesToList sk.sk_tree) j.val t
            (fors_idx.val[t]'(by rw [Array.property]; have : (11#usize).val = 11 := rfl; omega)).val) ∧
      (∀ t h (ht : t < i2.val) (_hh : h < 5),
        ((sliceToList fout).drop (((h + 1) * 11 + t) * 16)).take 16 =
          forsTreeNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) j.val t h
            (((fors_idx.val[t]'(by rw [Array.property]; have : (11#usize).val = 11 := rfl; omega)).val / 2 ^ h) ^^^ 1)) ∧
      (∀ t u (ht : t < i2.val) (_hu : u < 128),
        bytesToList (ta.val[t * 128 + u]'(by omega)) =
          forsTreeNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) j.val t 5 u))
  · intro ⟨fout, rbuf, ta, cbuf, i2⟩ ⟨hi2_le, hfl, hrl, htal, hcl, hsec_prev, hauth_prev, hta_prev⟩
    dsimp only at hi2_le hfl hrl htal hcl hsec_prev hauth_prev hta_prev
    unfold BlincsHost.blincs.few_time.fors_sign_host_loop0.body
    by_cases hlt11 : i2 < 11#usize
    · simp only [hlt11, ↓reduceIte]
      have hi2_lt : i2.val < 11 := by scalar_tac
      simp only [Std.lift, bind_ok]
      have hiu8 : (UScalar.cast .U8 i2).val = i2.val := by
        rw [UScalar.cast_val_eq]; have : UScalarTy.U8.numBits = 8 := rfl; rw [this]; omega
      step as ⟨i3, hi3⟩
      have htarget_val : (core.convert.num.FromUsizeU16.from i3).val = i3.val := by
        unfold core.convert.num.FromUsizeU16.from
        have h16 : i3.val < 2 ^ System.Platform.numBits := by
          have hb := i3.hBounds
          have hnb16 : UScalarTy.U16.numBits = 16 := rfl
          rw [hnb16] at hb
          have := usize_numBits_ge32
          have : 2 ^ 16 ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        simp only [UScalar.val, BitVec.toNat_setWidth]
        exact Nat.mod_eq_of_lt h16
      have htarget_lt : (core.convert.num.FromUsizeU16.from i3).val < 4096 := by
        rw [htarget_val, hi3]; exact hidx i2.val hi2_lt
      step with host_fors_prf_range_spec hCore sk true j (UScalar.cast .U8 i2) rbuf
        hj (by omega) hrl as ⟨rbuf1, hrl1, hrbuf1⟩
      step with rust_shape_t_fors_leaf_spec j (UScalar.cast .U8 i2) 0#u16
        hj (by omega) (by decide) as ⟨leaf_ctr, _, hleaf_ctr⟩
      rw [hiu8] at hleaf_ctr
      have hleaf_bd : ∀ k, k < rbuf1.val.length → leaf_ctr.val + k * (1#u32).val + (1#u32).val ≤ 2 ^ 64 := by
        intro k hk
        have h1 : (1#u32).val = 1 := rfl
        rw [hleaf_ctr, h1]; unfold tForsLeaf tFors hi6 lo40; omega
      step with hCore.sign.compressor_compress_chains_16_strided_trunc16_keyed
        pub_bulk (bytesToList sk.p) rbuf1 leaf_ctr 1#u32 1#u32 cbuf
        hpub (by omega) hleaf_bd as ⟨cbuf1, hcl1, hcbuf1⟩
      have hcur_init : ∀ u (hu : u < 4096),
          bytesToList (cbuf1.val[u]'(by omega)) =
            forsTreeNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) j.val i2.val 0 u := by
        intro u hu
        have hc := hcbuf1 u (by omega)
        rw [hc, hleaf_ctr, Nat.mul_one, fors_leaf_tweak_add, hrbuf1 u hu]
        simp [BlincsServilSignerProof.chainIter16, forsTreeNodeSpec, merkleNode, forsLeafSpec, hiu8]
      unfold _root_.blincs_verify.shape.N
      step as ⟨i6, hi6⟩
      step as ⟨i7, hi7⟩
      step as ⟨i8, hi8⟩
      step as ⟨s, iback, _hs_eq, hs_len, hiback⟩
      step as ⟨a, ha_eq⟩
      have hs_l : s.val.length = 16 := by
        have : s.val.length = i8.val - i6.val := hs_len
        omega
      step as ⟨s2, hs2_eq⟩
      have hfout1_val : (iback s2).val = fout.val.setSlice! i6.val a.val := by
        rw [hiback s2, hs2_eq]; simp [Slice.setSlice!]
      have hcopy1 := slice_take16_of_setSlice16 fout (iback s2) a i6.val (by omega) hfout1_val
      have hfl1 : (iback s2).val.length = 2288 := by rw [hcopy1.1, hfl]
      step with fors_p1_inner_spec hCore pub_bulk (bytesToList sk.p) (bytesToList sk.sk_tree)
        hpub j hj i2 hi2_lt (UScalar.cast .U8 i2) hiu8 (core.convert.num.FromUsizeU16.from i3)
        htarget_lt (iback s2) rbuf1 cbuf1 hfl1 hrl1 (by omega) hcur_init
        as ⟨fout2, rbuf2, cbuf2, hfl2, hrl2, hcl2, hrbuf2, hauth2, hsec2, hother2⟩
      step as ⟨i9, hi9⟩
      step as ⟨i10, hi10⟩
      step as ⟨i11, hi11⟩
      step as ⟨s3, iback1, _hs3_eq, hs3_len, hiback1⟩
      step as ⟨s4, hs4_eq, hs4_len⟩
      have hs3_l : s3.val.length = 128 := by
        have : s3.val.length = i11.val - i9.val := hs3_len
        omega
      have hs4_l : s4.val.length = 128 := by simpa [Slice.length] using hs4_len
      step as ⟨s5, hs5_eq⟩
      have hta1_val : (iback1 s5).val = ta.val.setSlice! i9.val s4.val := by
        rw [hiback1 s5, hs5_eq]; simp [Slice.setSlice!]
      have htal1 : (iback1 s5).val.length = 1408 := by
        rw [hta1_val, List.length_setSlice!, htal]
      refine ⟨⟨by omega, hfl2, hrl2, htal1, hcl2, ?_, ?_, ?_⟩, show 11 - i10.val < 11 - i2.val by omega⟩
      · intro t ht
        rw [hsec2 t (by omega)]
        by_cases heq : t = i2.val
        · have hi6_eq : i6.val = i2.val * 16 := hi6
          simp only [heq]
          rw [← hi6_eq, hcopy1.2.1, ha_eq, hrbuf1 _ htarget_lt, htarget_val, hi3, hiu8]
        · rw [hcopy1.2.2 (t * 16) (by omega) (by omega)]
          exact hsec_prev t (by omega)
      · intro t h ht hh
        by_cases heq : t = i2.val
        · have h1 := hauth2 h hh
          simp only [heq]
          rwa [htarget_val, hi3] at h1
        · rw [hother2 t h (by omega) heq hh,
              hcopy1.2.2 (((h + 1) * 11 + t) * 16) (by omega) (by omega)]
          exact hauth_prev t h (by omega) hh
      · intro t u ht hu
        by_cases heq : t = i2.val
        · have hget : (iback1 s5).val[t * 128 + u]'(by omega) = s4.val[u]'(by omega) := by
            have hg := List.getElem_setSlice!_middle ta.val s4.val i9.val (t * 128 + u)
              ⟨by omega, by omega, by omega⟩
            have h1 : (iback1 s5).val[t * 128 + u]'(by omega) =
                (ta.val.setSlice! i9.val s4.val)[t * 128 + u]'(by rw [List.length_setSlice!]; omega) := by
              simp [hta1_val]
            rw [h1, hg]; congr 1; omega
          have hs4_get : s4.val[u]'(by omega) = rbuf2.val[u]'(by omega) := by
            have h1 : s4.val[u]'(by omega) = (List.slice 0 128 rbuf2.val)[u]'(by rw [← hs4_eq]; omega) := by
              simp [hs4_eq]
            rw [h1]; simp [List.slice]
          rw [hget, hs4_get, heq]; exact hrbuf2 u hu
        · have hget : (iback1 s5).val[t * 128 + u]'(by omega) = ta.val[t * 128 + u]'(by omega) := by
            have h1 : (iback1 s5).val[t * 128 + u]'(by omega) =
                (ta.val.setSlice! i9.val s4.val)[t * 128 + u]'(by rw [List.length_setSlice!]; omega) := by
              simp [hta1_val]
            rw [h1]
            exact List.getElem_setSlice!_prefix ta.val s4.val i9.val (t * 128 + u) ⟨by omega, by omega⟩
          rw [hget]; exact hta_prev t u (by omega) hu
    · simp only [hlt11, ↓reduceIte]
      have hi2_11 : i2.val = 11 := by scalar_tac
      apply wp_ok
      exact ⟨hfl, hrl, htal, hcl,
        fun t ht => hsec_prev t (by omega),
        fun t h ht hh => hauth_prev t h (by omega) hh,
        fun t u ht hu => hta_prev t u (by omega) hu⟩
  · dsimp only
    refine ⟨by scalar_tac, hfout_len, hraw_len, htopa_len, hcur_len,
      fun _ ht => by have : (0#usize).val = 0 := rfl; omega,
      fun _ _ ht _ => by have : (0#usize).val = 0 := rfl; omega,
      fun _ _ ht _ => by have : (0#usize).val = 0 := rfl; omega⟩

/-- Helper: `a ^^^ 1 < b` whenever `a < b` and `b` is even. -/
private theorem xor_one_lt_of_lt_even (a b : Nat) (hab : a < b) (heven : b % 2 = 0) :
    (a ^^^ 1) < b := by
  have h1 : (a ^^^ 1) / 2 = a / 2 := by
    apply Nat.eq_of_testBit_eq; intro k
    have hbit : Nat.testBit 1 (k + 1) = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have : 1 / 2 ^ (k + 1) = 0 := Nat.div_eq_of_lt (by
        have : 2 ≤ 2 ^ (k + 1) := by
          calc 2 = 2 ^ 1 := rfl
            _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega)
      simp [this]
    simp [Nat.testBit_div_two, Nat.testBit_xor, hbit]
  omega

/-- Phase 2 innermost loop (`u = 0..np`): writes `top_ctrs[k + u] = base_ctr + u`. -/
private theorem fors_p2_ctrs_spec
    (top_ctrs : Slice Std.U64) (np k : Std.Usize) (base_ctr : Std.U64)
    (h_len : k.val + np.val ≤ top_ctrs.val.length)
    (h_ctr_bd : base_ctr.val + np.val ≤ 2 ^ 64) :
    BlincsHost.blincs.few_time.fors_sign_host_loop1_loop0_loop0 top_ctrs np k base_ctr 0#usize ⦃ res =>
      ∃ (_hl : res.1.val.length = top_ctrs.val.length),
      res.2.val = k.val + np.val ∧
      (∀ idx (hidx : idx < k.val),
        res.1.val[idx]'(by omega) = top_ctrs.val[idx]'(by omega)) ∧
      (∀ u (hu : u < np.val),
        (res.1.val[k.val + u]'(by omega)).val = base_ctr.val + u) ⦄ := by
  unfold BlincsHost.blincs.few_time.fors_sign_host_loop1_loop0_loop0
  apply loop.spec
    (measure := fun st => np.val - st.2.2.val)
    (inv := fun st =>
      let tc := st.1
      let k1 := st.2.1
      let u1 := st.2.2
      ∃ (_hu : u1.val ≤ np.val) (_htl : tc.val.length = top_ctrs.val.length),
      k1.val = k.val + u1.val ∧
      (∀ idx (hidx : idx < k.val),
        tc.val[idx]'(by omega) = top_ctrs.val[idx]'(by omega)) ∧
      (∀ u (hu : u < u1.val),
        (tc.val[k.val + u]'(by omega)).val = base_ctr.val + u))
  · intro ⟨tc, k1, u1⟩ ⟨hu_le, htl, hk1, hprev, hwr⟩
    dsimp only at hu_le htl hk1 hprev hwr
    unfold BlincsHost.blincs.few_time.fors_sign_host_loop1_loop0_loop0.body
    by_cases hlt : u1 < np
    · simp only [hlt, ↓reduceIte, Std.lift, bind_ok]
      have hu_lt : u1.val < np.val := by scalar_tac
      have hu64 : (UScalar.cast .U64 u1).val = u1.val := by
        rw [UScalar.cast_val_eq]
        have h64 : UScalarTy.U64.numBits = 64 := rfl
        rw [h64]
        exact Nat.mod_eq_of_lt (by omega)
      step as ⟨i1, hi1⟩
      step as ⟨s, hs⟩
      step as ⟨k2, hk2⟩
      step as ⟨u2, hu2⟩
      have hs_val : s.val = tc.val.set k1.val i1 := by rw [hs]; simp [Slice.set, Slice.setAtNat]
      have hsl : s.val.length = top_ctrs.val.length := by rw [hs_val, List.length_set, htl]
      refine ⟨⟨by omega, hsl, by omega, ?_, ?_⟩, show np.val - u2.val < np.val - u1.val by omega⟩
      · intro idx hidx
        have h1 : s.val[idx]'(by omega) = (tc.val.set k1.val i1)[idx]'(by rw [List.length_set]; omega) := by
          simp [hs_val]
        rw [h1, List.getElem_set_ne (by omega)]
        exact hprev idx hidx
      · intro u hu
        have h1 : s.val[k.val + u]'(by omega) =
            (tc.val.set k1.val i1)[k.val + u]'(by rw [List.length_set]; omega) := by
          simp [hs_val]
        rw [h1]
        by_cases heq : u = u1.val
        · have hk_eq : k1.val = k.val + u := by omega
          simp only [hk_eq, List.getElem_set_self]
          omega
        · rw [List.getElem_set_ne (by omega)]
          exact hwr u (by omega)
    · simp only [hlt, ↓reduceIte]
      have hu_eq : u1.val = np.val := by scalar_tac
      apply wp_ok
      exact ⟨htl, by dsimp only; omega, hprev, fun u hu => hwr u (by omega)⟩
  · dsimp only
    exact ⟨by scalar_tac, rfl, by scalar_tac, fun _ _ => rfl,
      fun _ hu => by have : (0#usize).val = 0 := rfl; omega⟩

/-- Phase 2 middle loop (`ti = 0..11`): extracts sibling auth nodes at height `shift = h_parent - 1`
    from `top_a` (if `from_a`) or `top_b` (if `!from_a`) into `fors_out`, and populates
    `top_ctrs[ti * np + u] = tForsNode(j, ti, h_parent, u)`. -/
private theorem fors_p2_prep_spec
    (sk_tree p : List UInt8)
    (j : Std.U64) (hj : j.val < 2 ^ 46)
    (fors_idx : Array Std.U16 11#usize)
    (hidx : ∀ t (ht : t < 11), (fors_idx.val[t]'(by rw [Array.property]; exact ht)).val < 4096)
    (fors_out : Slice Std.U8) (top_ctrs : Slice Std.U64)
    (top_a top_b : Slice (Array Std.U8 16#usize))
    (per_tree h_parent np shift : Std.Usize) (from_a : Bool)
    (hfl : fors_out.val.length = 2288)
    (htcl : top_ctrs.val.length ≥ 704)
    (htal : top_a.val.length = 1408)
    (htbl : top_b.val.length = 704)
    (hhp_lo : 6 ≤ h_parent.val) (hhp_hi : h_parent.val ≤ 12)
    (hshift : shift.val = h_parent.val - 1)
    (hpt : per_tree.val = 2 ^ (12 - shift.val))
    (hnp : np.val = per_tree.val / 2)
    (hpt_b_bd : from_a = false → per_tree.val ≤ 64)
    (hsrc_a : from_a = true → ∀ t u (ht : t < 11) (_hu : u < per_tree.val),
      bytesToList (top_a.val[t * per_tree.val + u]'(by
        have hle : per_tree.val ≤ 128 := by
          rw [hpt]; exact Nat.pow_le_pow_right (by omega : 0 < 2) (show 12 - shift.val ≤ 7 by omega)
        have hm : t * per_tree.val ≤ 10 * 128 := Nat.mul_le_mul (by omega) hle
        omega)) =
        forsTreeNodeSpec sk_tree p j.val t shift.val u)
    (hsrc_b : ∀ (hfa : from_a = false), ∀ t u (ht : t < 11) (_hu : u < per_tree.val),
      bytesToList (top_b.val[t * per_tree.val + u]'(by
        have hle := hpt_b_bd hfa
        have hm : t * per_tree.val ≤ 10 * 64 := Nat.mul_le_mul (by omega) hle
        omega)) =
        forsTreeNodeSpec sk_tree p j.val t shift.val u) :
    BlincsHost.blincs.few_time.fors_sign_host_loop1_loop0
      11#usize j fors_idx fors_out top_ctrs top_a per_tree top_b h_parent np shift from_a
      0#usize 0#usize ⦃ res =>
      ∃ (_hfl' : res.1.val.length = 2288) (_htcl' : res.2.val.length = top_ctrs.val.length),
      (∀ t (ht : t < 11),
        ((sliceToList res.1).drop (((shift.val + 1) * 11 + t) * 16)).take 16 =
          forsTreeNodeSpec sk_tree p j.val t shift.val
            (((fors_idx.val[t]'(by rw [Array.property]; exact ht)).val / 2 ^ shift.val) ^^^ 1)) ∧
      (∀ t (_ht : t < 11),
        ((sliceToList res.1).drop (t * 16)).take 16 =
          ((sliceToList fors_out).drop (t * 16)).take 16) ∧
      (∀ t h (ht : t < 11) (_hh : h < 12) (_hne : h ≠ shift.val),
        ((sliceToList res.1).drop (((h + 1) * 11 + t) * 16)).take 16 =
          ((sliceToList fors_out).drop (((h + 1) * 11 + t) * 16)).take 16) ∧
      (∀ t u (ht : t < 11) (_hu : u < np.val),
        (res.2.val[t * np.val + u]'(by
          have hle : np.val ≤ 64 := by
            rw [hnp, hpt]
            have : 2 ^ (12 - shift.val) ≤ 128 := Nat.pow_le_pow_right (by omega : 0 < 2) (show 12 - shift.val ≤ 7 by omega)
            omega
          have hm : t * np.val ≤ 10 * 64 := Nat.mul_le_mul (by omega) hle
          omega)).val = tForsNode j.val t h_parent.val u) ⦄ := by
  have hpt_le128 : per_tree.val ≤ 128 := by
    rw [hpt]; exact Nat.pow_le_pow_right (by omega : 0 < 2) (show 12 - shift.val ≤ 7 by omega)
  have hpt_pos : 2 ≤ per_tree.val := by
    rw [hpt]; exact Nat.pow_le_pow_right (by omega : 0 < 2) (show 1 ≤ 12 - shift.val by omega)
  have hnp_le64 : np.val ≤ 64 := by omega
  unfold BlincsHost.blincs.few_time.fors_sign_host_loop1_loop0
  apply loop.spec
    (measure := fun st => 11 - st.2.2.2.val)
    (inv := fun st =>
      let fout := st.1
      let tc := st.2.1
      let k1 := st.2.2.1
      let ti := st.2.2.2
      ∃ (_hti : ti.val ≤ 11) (_hfl1 : fout.val.length = 2288) (_htcl1 : tc.val.length = top_ctrs.val.length),
      k1.val = ti.val * np.val ∧
      (∀ t (ht : t < ti.val),
        ((sliceToList fout).drop (((shift.val + 1) * 11 + t) * 16)).take 16 =
          forsTreeNodeSpec sk_tree p j.val t shift.val
            (((fors_idx.val[t]'(by rw [Array.property]; have : (11#usize).val = 11 := rfl; omega)).val / 2 ^ shift.val) ^^^ 1)) ∧
      (∀ t (ht : t < 11),
        ((sliceToList fout).drop (t * 16)).take 16 =
          ((sliceToList fors_out).drop (t * 16)).take 16) ∧
      (∀ t h (ht : t < 11) (_hh : h < 12) (_hne : h ≠ shift.val),
        ((sliceToList fout).drop (((h + 1) * 11 + t) * 16)).take 16 =
          ((sliceToList fors_out).drop (((h + 1) * 11 + t) * 16)).take 16) ∧
      (∀ t u (ht : t < ti.val) (_hu : u < np.val),
        (tc.val[t * np.val + u]'(by
          have hm : t * np.val ≤ 10 * 64 := Nat.mul_le_mul (by omega) hnp_le64
          omega)).val = tForsNode j.val t h_parent.val u))
  · intro ⟨fout, tc, k1, ti⟩ ⟨hti_le, hfl1, htcl1, hk1, hauth_prev, hsec_pres, hother_pres, htc_prev⟩
    dsimp only at hti_le hfl1 htcl1 hk1 hauth_prev hsec_pres hother_pres htc_prev
    unfold BlincsHost.blincs.few_time.fors_sign_host_loop1_loop0.body
    by_cases hlt11 : ti < 11#usize
    · simp only [hlt11, ↓reduceIte]
      have hti_lt : ti.val < 11 := by scalar_tac
      step as ⟨i1, hi1⟩
      simp only [Std.lift, bind_ok]
      have htarget_val : (core.convert.num.FromUsizeU16.from i1).val = i1.val := by
        unfold core.convert.num.FromUsizeU16.from
        have h16 : i1.val < 2 ^ System.Platform.numBits := by
          have hb := i1.hBounds
          have hnb16 : UScalarTy.U16.numBits = 16 := rfl
          rw [hnb16] at hb
          have := usize_numBits_ge32
          have : 2 ^ 16 ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        simp only [UScalar.val, BitVec.toNat_setWidth]
        exact Nat.mod_eq_of_lt h16
      have htarget_lt : (core.convert.num.FromUsizeU16.from i1).val < 4096 := by
        rw [htarget_val, hi1]; exact hidx ti.val hti_lt
      have hshift_lt_bits : shift.val < System.Platform.numBits := by
        have := usize_numBits_ge32; omega
      step as ⟨i2, hi2⟩
      have hi2_val : i2.val = (core.convert.num.FromUsizeU16.from i1).val / 2 ^ shift.val := by
        simpa [Nat.shiftRight_eq_div_pow] using hi2
      have hsib_val : (i2 ^^^ 1#usize).val = i2.val ^^^ 1 := by
        have h1 : (1#usize).val = 1 := rfl
        have hx : (i2 ^^^ 1#usize).val = i2.val ^^^ (1#usize).val := by simp [UScalar.val_xor]
        rw [hx, h1]
      have hi2_lt : i2.val < per_tree.val := by
        rw [hi2_val, hpt]
        have h4096 : (4096 : Nat) = 2 ^ (12 - shift.val) * 2 ^ shift.val := by
          rw [← Nat.pow_add, show 12 - shift.val + shift.val = 12 by omega]
        have hpos : 0 < 2 ^ shift.val := Nat.pow_pos (by decide)
        exact (Nat.div_lt_iff_lt_mul hpos).2 (by rw [← h4096]; exact htarget_lt)
      have hsib_lt : (i2 ^^^ 1#usize).val < per_tree.val := by
        rw [hsib_val]
        have heven : per_tree.val % 2 = 0 := by
          rw [hpt]
          have hsub : 12 - shift.val = (12 - shift.val - 1) + 1 := by omega
          rw [hsub, Nat.pow_succ]; omega
        exact xor_one_lt_of_lt_even i2.val per_tree.val hi2_lt heven
      unfold _root_.blincs_verify.shape.N
      step as ⟨i4, hi4⟩
      step as ⟨i5, hi5⟩
      step as ⟨i6, hi6⟩
      step as ⟨i7, hi7⟩
      step as ⟨auth_off, hauth_off⟩
      have hauth_eq : auth_off.val = ((shift.val + 1) * 11 + ti.val) * 16 := by
        have h11 : (11#usize).val = 11 := rfl
        have h16 : (16#usize).val = 16 := rfl
        omega
      -- Helper for writing the 16-byte sibling node from either `top_a` or `top_b`
      have hcopy_branch :
          (if from_a = true then do
              let i8 ← auth_off + 16#usize
              let (s, index_mut_back) ←
                core.slice.index.SliceIndexRangeUsizeSlice.index_mut
                  { start := auth_off, «end» := i8 } fout
              let i9 ← ti * per_tree
              let i10 ← i9 + (i2 ^^^ 1#usize)
              let a ← Slice.index_usize top_a i10
              let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s a.to_slice
              ok (index_mut_back s2)
            else do
              let i8 ← auth_off + 16#usize
              let (s, index_mut_back) ←
                core.slice.index.SliceIndexRangeUsizeSlice.index_mut
                  { start := auth_off, «end» := i8 } fout
              let i9 ← ti * per_tree
              let i10 ← i9 + (i2 ^^^ 1#usize)
              let a ← Slice.index_usize top_b i10
              let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s a.to_slice
              ok (index_mut_back s2)) ⦃ fout1 =>
            fout1.val.length = 2288 ∧
            ((sliceToList fout1).drop auth_off.val).take 16 =
              forsTreeNodeSpec sk_tree p j.val ti.val shift.val (i2.val ^^^ 1) ∧
            (∀ q, q + 16 ≤ 2288 → (q + 16 ≤ auth_off.val ∨ auth_off.val + 16 ≤ q) →
              ((sliceToList fout1).drop q).take 16 = ((sliceToList fout).drop q).take 16) ⦄ := by
        cases hfa : from_a
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hpt_b := hpt_b_bd hfa
          step as ⟨i8, hi8⟩
          step as ⟨s, iback, _hs_eq, hs_len, hiback⟩
          step as ⟨i9, hi9⟩
          have hi9_bd : i9.val ≤ 10 * 64 := by
            rw [hi9]; exact Nat.mul_le_mul (by omega) hpt_b
          step as ⟨i10, hi10⟩
          step as ⟨a, ha_eq⟩
          have hs_l : s.val.length = 16 := by
            have : s.val.length = i8.val - auth_off.val := hs_len; omega
          step as ⟨s2, hs2_eq⟩
          have hf1_val : (iback s2).val = fout.val.setSlice! auth_off.val a.val := by
            rw [hiback s2, hs2_eq]; simp [Slice.setSlice!]
          have hc := slice_take16_of_setSlice16 fout (iback s2) a auth_off.val (by omega) hf1_val
          refine ⟨by omega, ?_, fun q hq hdisj => hc.2.2 q (by omega) hdisj⟩
          rw [hc.2.1, ha_eq]
          have hidx_eq : i10.val = ti.val * per_tree.val + (i2 ^^^ 1#usize).val := by omega
          have := hsrc_b hfa ti.val (i2 ^^^ 1#usize).val hti_lt hsib_lt
          simpa [hidx_eq, hsib_val] using this
        · simp only [↓reduceIte]
          step as ⟨i8, hi8⟩
          step as ⟨s, iback, _hs_eq, hs_len, hiback⟩
          step as ⟨i9, hi9⟩
          have hi9_bd : i9.val ≤ 10 * 128 := by
            rw [hi9]; exact Nat.mul_le_mul (by omega) hpt_le128
          step as ⟨i10, hi10⟩
          step as ⟨a, ha_eq⟩
          have hs_l : s.val.length = 16 := by
            have : s.val.length = i8.val - auth_off.val := hs_len; omega
          step as ⟨s2, hs2_eq⟩
          have hf1_val : (iback s2).val = fout.val.setSlice! auth_off.val a.val := by
            rw [hiback s2, hs2_eq]; simp [Slice.setSlice!]
          have hc := slice_take16_of_setSlice16 fout (iback s2) a auth_off.val (by omega) hf1_val
          refine ⟨by omega, ?_, fun q hq hdisj => hc.2.2 q (by omega) hdisj⟩
          rw [hc.2.1, ha_eq]
          have hidx_eq : i10.val = ti.val * per_tree.val + (i2 ^^^ 1#usize).val := by omega
          have := hsrc_a hfa ti.val (i2 ^^^ 1#usize).val hti_lt hsib_lt
          simpa [hidx_eq, hsib_val] using this
      refine res_bind hcopy_branch ?_
      intro fout1 ⟨hfl2, hwr_auth, hpres_auth⟩
      have hti_u8 : (UScalar.cast .U8 ti).val = ti.val := by
        rw [UScalar.cast_val_eq]; have : UScalarTy.U8.numBits = 8 := rfl; rw [this]; omega
      have hhp_u8 : (UScalar.cast .U8 h_parent).val = h_parent.val := by
        rw [UScalar.cast_val_eq]; have : UScalarTy.U8.numBits = 8 := rfl; rw [this]; omega
      step with rust_shape_t_fors_node_spec j (UScalar.cast .U8 ti) (UScalar.cast .U8 h_parent) 0#u16
        hj (by omega) (by omega) (by omega) (by rw [show (0#u16).val = 0 from rfl]; exact Nat.pow_pos (by decide)) as ⟨base_ctr, _, hbase_ctr⟩
      rw [hti_u8, hhp_u8] at hbase_ctr
      have hctr_bd : base_ctr.val + np.val ≤ 2 ^ 64 := by
        have hpow : 2 ^ (12 - h_parent.val) ≤ 64 :=
          Nat.pow_le_pow_right (by omega : 0 < 2) (show 12 - h_parent.val ≤ 6 by omega)
        rw [hbase_ctr]; unfold tForsNode tFors BlincsSpec.hi6 BlincsSpec.lo40; omega
      have hk_len : k1.val + np.val ≤ tc.val.length := by
        have h1 : k1.val + np.val = (ti.val + 1) * np.val := by rw [hk1, Nat.add_mul, Nat.one_mul]
        have h2 : (ti.val + 1) * np.val ≤ 11 * 64 := Nat.mul_le_mul (by omega) hnp_le64
        omega
      step with fors_p2_ctrs_spec tc np k1 base_ctr hk_len hctr_bd
        as ⟨tc1, k2, htcl2, hk2, htc_keep, htc_new⟩
      step as ⟨ti1, hti1⟩
      have hk2_eq : k2.val = ti1.val * np.val := by
        rw [hk2, hk1, hti1, Nat.add_mul, Nat.one_mul]
      refine ⟨⟨by omega, hfl2, by omega, hk2_eq, ?_, ?_, ?_, ?_⟩,
        show 11 - ti1.val < 11 - ti.val by omega⟩
      · intro t ht
        by_cases heq : t = ti.val
        · simp only [heq]
          rw [← hauth_eq, hwr_auth, hi2_val, htarget_val, hi1]
        · rw [hpres_auth (((shift.val + 1) * 11 + t) * 16) (by omega) (by omega)]
          exact hauth_prev t (by omega)
      · intro t ht
        rw [hpres_auth (t * 16) (by omega) (by omega)]
        exact hsec_pres t ht
      · intro t h ht hh hne
        have hdisj : ((h + 1) * 11 + t) * 16 + 16 ≤ auth_off.val ∨
            auth_off.val + 16 ≤ ((h + 1) * 11 + t) * 16 := by
          by_cases hlt_h : h < shift.val
          · left; omega
          · right; omega
        rw [hpres_auth (((h + 1) * 11 + t) * 16) (by omega) hdisj]
        exact hother_pres t h ht hh hne
      · intro t u ht hu
        by_cases heq : t = ti.val
        · simp only [heq]
          have h1 := htc_new u hu
          have hk_eq : k1.val + u = ti.val * np.val + u := by omega
          simp only [hk_eq] at h1
          rw [h1, hbase_ctr]
          exact fors_node_tweak_add j.val ti.val h_parent.val u
        · have hidx_lt : t * np.val + u < k1.val := by
            have h1 : t * np.val + np.val = (t + 1) * np.val := by rw [Nat.succ_mul]
            have h2 : (t + 1) * np.val ≤ ti.val * np.val := Nat.mul_le_mul_right np.val (by omega)
            omega
          rw [htc_keep (t * np.val + u) hidx_lt]
          exact htc_prev t u (by omega) hu
    · simp only [hlt11, ↓reduceIte]
      have hti_11 : ti.val = 11 := by scalar_tac
      apply wp_ok
      exact ⟨hfl1, htcl1,
        fun t ht => hauth_prev t (by omega),
        hsec_pres, hother_pres,
        fun t u ht hu => htc_prev t u (by omega) hu⟩
  · dsimp only
    exact ⟨by scalar_tac, hfl, rfl, by scalar_tac,
      fun _ ht => by have : (0#usize).val = 0 := rfl; omega,
      fun _ _ => rfl, fun _ _ _ _ _ => rfl,
      fun _ _ ht _ => by have : (0#usize).val = 0 := rfl; omega⟩

/-- Helper for one Phase 2 cross-tree compression step (`src[0..11*per_tree] -> dst[0..11*np]`). -/
private theorem fors_p2_compress_step [host : Blake3CoreHost] (hCore : Blake3CoreHostSound)
    {α : Type _} (wrap : Slice (Array Std.U8 16#usize) → α)
    (sk_tree p : List UInt8)
    (th : _root_.blake3_servil_core.throughput.Compressor)
    (hth : hCore.sign.verify.CompSpec th (.keyed p))
    (j : Std.U64) (per_tree h_parent np shift tot : Std.Usize)
    (top_ctrs : Slice Std.U64) (src dst : Slice (Array Std.U8 16#usize))
    (hhp_lo : 6 ≤ h_parent.val) (hhp_hi : h_parent.val ≤ 12)
    (hshift : shift.val = h_parent.val - 1)
    (hpt : per_tree.val = 2 ^ (12 - shift.val))
    (hnp : np.val = per_tree.val / 2)
    (htot : tot.val = 11 * np.val)
    (htcl : top_ctrs.val.length ≥ 704)
    (hsrc_len : 11 * per_tree.val ≤ src.val.length)
    (hdst_len : 11 * np.val ≤ dst.val.length)
    (hsrc : ∀ t u (ht : t < 11) (_hu : u < per_tree.val),
      bytesToList (src.val[t * per_tree.val + u]'(by
        have hm : t * per_tree.val + per_tree.val ≤ 11 * per_tree.val := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
        omega)) = forsTreeNodeSpec sk_tree p j.val t shift.val u)
    (hctrs : ∀ t u (ht : t < 11) (_hu : u < np.val),
      (top_ctrs.val[t * np.val + u]'(by
        have hle : np.val ≤ 64 := by
          rw [hnp, hpt]
          have : 2 ^ (12 - shift.val) ≤ 128 := Nat.pow_le_pow_right (by omega : 0 < 2) (show 12 - shift.val ≤ 7 by omega)
          omega
        have hm : t * np.val ≤ 10 * 64 := Nat.mul_le_mul (by omega) hle
        omega)).val = tForsNode j.val t h_parent.val u) :
    (do
      let i3 ← 11#usize * per_tree
      let s ←
        core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := i3 } src
      let s1 ← BlincsHost.blincs.core.slice.SliceArray.as_flattened s
      let (pairs, _) ← BlincsHost.blincs.core.slice.Slice.as_chunks 32#usize s1
      let s2 ←
        core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := tot } top_ctrs
      let (s3, index_mut_back) ←
        core.slice.index.SliceIndexRangeToUsizeSlice.index_mut { «end» := tot } dst
      let s4 ←
        BlincsHost.blincs.blake3_servil_core.throughput.Compressor.compress_many_at_trunc16 th
          pairs s2 s3
      ok (wrap (index_mut_back s4))) ⦃ out =>
      ∃ (dst1 : Slice (Array Std.U8 16#usize)), out = wrap dst1 ∧
      ∃ (_hl : dst1.val.length = dst.val.length),
      ∀ t u (ht : t < 11) (_hu : u < np.val),
        bytesToList (dst1.val[t * np.val + u]'(by
          have hm : t * np.val + np.val ≤ 11 * np.val := by
            rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
          omega)) = forsTreeNodeSpec sk_tree p j.val t h_parent.val u ⦄ := by
  have hpt_le128 : per_tree.val ≤ 128 := by
    rw [hpt]; exact Nat.pow_le_pow_right (by omega : 0 < 2) (show 12 - shift.val ≤ 7 by omega)
  have hpt_even : per_tree.val = 2 * np.val := by
    rw [hnp, hpt]
    have hsub : 12 - shift.val = (12 - shift.val - 1) + 1 := by omega
    rw [hsub, Nat.pow_succ]; omega
  have hnp_le64 : np.val ≤ 64 := by omega
  have hnp_pos : 0 < np.val := by
    have : 2 ≤ per_tree.val := by
      rw [hpt]; exact Nat.pow_le_pow_right (by omega : 0 < 2) (show 1 ≤ 12 - shift.val by omega)
    omega
  step as ⟨i3, hi3⟩
  step as ⟨s, hs_eq, hs_len⟩
  have hs_l : s.val.length = 2 * tot.val := by
    have : s.val.length = i3.val := by simpa [Slice.length] using hs_len
    omega
  have hs_bd : s.val.length * 16 ≤ Usize.max := by
    have hle : s.val.length ≤ 1408 := by omega
    have h32 : (32 : Nat) ≤ System.Platform.numBits := usize_numBits_ge32
    have hpow : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by omega : 0 < 2) h32
    have hmax : Usize.max = 2 ^ System.Platform.numBits - 1 := by
      simp [Usize.max, Usize.numBits]
    omega
  step with host_as_flattened16_spec s hs_bd as ⟨s1, hs1⟩
  step with host_as_chunks32_flat_spec s s1 tot.val hs1 hs_l as ⟨pairs, _rem, hpairs_len, hpairs_get⟩
  step as ⟨s2, hs2_eq, hs2_len⟩
  step as ⟨s3, iback, _hs3_eq, hs3_len, hiback⟩
  have hs2_l : s2.val.length = tot.val := by simpa [Slice.length] using hs2_len
  have hs3_l : s3.val.length = tot.val := by simpa [Slice.length] using hs3_len
  step with hCore.sign.verify.compressor_compress_many_at_trunc16_keyed th p pairs s2 s3 hth
    (by decide) (by omega) (by omega) as ⟨s4, hs4_len, hs4_get⟩
  have hdst1_val : (iback s4).val = dst.val.setSlice! 0 s4.val := hiback s4
  have hdst1_len : (iback s4).val.length = dst.val.length := by
    rw [hdst1_val, List.length_setSlice!]
  refine ⟨iback s4, rfl, hdst1_len, ?_⟩
  intro t u ht hu
  have hidx_lt : t * np.val + u < tot.val := by
    have hm : t * np.val + np.val ≤ 11 * np.val := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  have hget : (iback s4).val[t * np.val + u]'(by omega) = s4.val[t * np.val + u]'(by omega) := by
    have h1 : (iback s4).val[t * np.val + u]'(by omega) =
        (dst.val.setSlice! 0 s4.val)[t * np.val + u]'(by rw [List.length_setSlice!]; omega) := by
      simp [hdst1_val]
    rw [h1]
    exact List.getElem_setSlice!_middle dst.val s4.val 0 (t * np.val + u) ⟨by omega, by omega, by omega⟩
  rw [hget, hs4_get (t * np.val + u) (by omega)]
  have hpair_eq : bytesToList (pairs.val[t * np.val + u]'(by omega)) =
      forsTreeNodeSpec sk_tree p j.val t shift.val (2 * u) ++
      forsTreeNodeSpec sk_tree p j.val t shift.val (2 * u + 1) := by
    rw [hpairs_get (t * np.val + u) (by omega)]
    have h_even_idx : 2 * (t * np.val + u) = t * per_tree.val + 2 * u := by rw [hpt_even]; ring
    have h_odd_idx : 2 * (t * np.val + u) + 1 = t * per_tree.val + (2 * u + 1) := by rw [hpt_even]; ring
    have hs_get : ∀ m (hm : m < 11 * per_tree.val),
        s.val[m]'(by omega) = src.val[m]'(by omega) := by
      intro m hm
      have h1 : s.val[m]'(by omega) = (List.slice 0 i3.val src.val)[m]'(by rw [← hs_eq]; omega) := by
        simp [hs_eq]
      rw [h1]; simp [List.slice]
    have hl : s.val[2 * (t * np.val + u)]'(by omega) = src.val[t * per_tree.val + 2 * u]'(by omega) := by
      rw [hs_get _ (by omega)]; simp only [h_even_idx]
    have hr : s.val[2 * (t * np.val + u) + 1]'(by omega) = src.val[t * per_tree.val + (2 * u + 1)]'(by omega) := by
      rw [hs_get _ (by omega)]; simp only [h_odd_idx]
    rw [hl, hr, hsrc t (2 * u) ht (by omega), hsrc t (2 * u + 1) ht (by omega)]
  have hctr_eq : u64ToUInt64 (s2.val[t * np.val + u]'(by omega)) =
      UInt64.ofNat (tForsNode j.val t h_parent.val u) := by
    have hget2 : s2.val[t * np.val + u]'(by omega) = top_ctrs.val[t * np.val + u]'(by omega) := by
      have h1 : s2.val[t * np.val + u]'(by omega) =
          (List.slice 0 tot.val top_ctrs.val)[t * np.val + u]'(by rw [← hs2_eq]; omega) := by
        simp [hs2_eq]
      rw [h1]; simp [List.slice]
    have hcast : u64ToUInt64 (top_ctrs.val[t * np.val + u]'(by omega)) =
        UInt64.ofNat (top_ctrs.val[t * np.val + u]'(by omega)).val := by
      unfold u64ToUInt64; apply UInt64.eq_of_toBitVec_eq
      change (top_ctrs.val[t * np.val + u]'(by omega)).bv =
        BitVec.ofNat 64 (top_ctrs.val[t * np.val + u]'(by omega)).bv.toNat
      rw [BitVec.ofNat_toNat]; simp
    rw [hget2, hcast, hctrs t u ht hu]
  rw [hpair_eq, hctr_eq]
  have hsucc : h_parent.val = shift.val + 1 := by omega
  rw [hsucc]
  simp [forsTreeNodeSpec, merkleNode, forsNodeHash]

/-- Phase 2 outer loop (`h_parent = 6..=12`): reduces all 11 FORS trees cross-tree from `h = 5`
    (in `top_a[0..1408]`) up to `h = 12` (roots in `top_b[0..11]`), capturing auth nodes for
    heights `5..11` across all 11 trees into `fors_out`. -/
private theorem fors_p2_outer_spec [host : Blake3CoreHost] (hCore : Blake3CoreHostSound)
    (sk_tree p : List UInt8)
    (pub_bulk pub_oc : _root_.blake3_servil_core.throughput.Compressor)
    (hpub_bulk : hCore.sign.verify.CompSpec pub_bulk (.keyed p))
    (hpub_oc : hCore.sign.verify.CompSpec pub_oc (.keyed p))
    (j : Std.U64) (hj : j.val < 2 ^ 46)
    (fors_idx : Array Std.U16 11#usize)
    (hidx : ∀ t (ht : t < 11), (fors_idx.val[t]'(by rw [Array.property]; exact ht)).val < 4096)
    (fors_out : Slice Std.U8) (top_ctrs : Slice Std.U64)
    (top_a top_b : Slice (Array Std.U8 16#usize))
    (hfl : fors_out.val.length = 2288)
    (htcl : top_ctrs.val.length ≥ 704)
    (htal : top_a.val.length = 1408)
    (htbl : top_b.val.length = 704)
    (htopa_init : ∀ t u (_ht : t < 11) (_hu : u < 128),
      bytesToList (top_a.val[t * 128 + u]'(by omega)) = forsTreeNodeSpec sk_tree p j.val t 5 u) :
    BlincsHost.blincs.few_time.fors_sign_host_loop1
      11#usize j fors_idx fors_out pub_bulk pub_oc top_ctrs top_a 128#usize top_b 6#usize ⦃ res =>
      ∃ (_hfl' : res.1.val.length = 2288) (_htcl' : res.2.1.val.length = top_ctrs.val.length)
        (_htal' : res.2.2.1.val.length = 1408) (_htbl' : res.2.2.2.val.length = 704),
      (∀ t (ht : t < 11),
        bytesToList (res.2.2.2.val[t]'(by omega)) = forsTreeNodeSpec sk_tree p j.val t 12 0) ∧
      (∀ t (_ht : t < 11),
        ((sliceToList res.1).drop (t * 16)).take 16 =
          ((sliceToList fors_out).drop (t * 16)).take 16) ∧
      (∀ t h (_ht : t < 11) (_hh : h < 5),
        ((sliceToList res.1).drop (((h + 1) * 11 + t) * 16)).take 16 =
          ((sliceToList fors_out).drop (((h + 1) * 11 + t) * 16)).take 16) ∧
      (∀ t h (ht : t < 11) (_hh_lo : 5 ≤ h) (_hh_hi : h < 12),
        ((sliceToList res.1).drop (((h + 1) * 11 + t) * 16)).take 16 =
          forsTreeNodeSpec sk_tree p j.val t h
            (((fors_idx.val[t]'(by rw [Array.property]; exact ht)).val / 2 ^ h) ^^^ 1)) ⦄ := by
  unfold BlincsHost.blincs.few_time.fors_sign_host_loop1
  apply loop.spec
    (measure := fun st => 13 - st.2.2.2.2.2.val)
    (inv := fun st =>
      let fout := st.1
      let tc := st.2.1
      let ta := st.2.2.1
      let pt := st.2.2.2.1
      let tb := st.2.2.2.2.1
      let hp := st.2.2.2.2.2
      ∃ (_hhp_lo : 6 ≤ hp.val) (_hhp_hi : hp.val ≤ 13)
        (_hfl1 : fout.val.length = 2288) (_htcl1 : tc.val.length = top_ctrs.val.length)
        (_htal1 : ta.val.length = 1408) (_htbl1 : tb.val.length = 704)
        (_hpt : pt.val = 2 ^ (13 - hp.val)),
      (hp.val % 2 = 0 → ∀ t u (_ht : t < 11) (_hu : u < pt.val),
        bytesToList (ta.val[t * pt.val + u]'(by
          have hle : pt.val ≤ 128 := by
            rw [_hpt]; exact Nat.pow_le_pow_right (by omega : 0 < 2) (show 13 - hp.val ≤ 7 by omega)
          have hm : t * pt.val ≤ 10 * 128 := Nat.mul_le_mul (by omega) hle
          omega)) = forsTreeNodeSpec sk_tree p j.val t (hp.val - 1) u) ∧
      (∀ (_hodd_p : hp.val % 2 = 1), ∀ t u (_ht : t < 11) (_hu : u < pt.val),
        bytesToList (tb.val[t * pt.val + u]'(by
          have hle : pt.val ≤ 64 := by
            rw [_hpt]; exact Nat.pow_le_pow_right (by omega : 0 < 2) (show 13 - hp.val ≤ 6 by omega)
          have hm : t * pt.val ≤ 10 * 64 := Nat.mul_le_mul (by omega) hle
          omega)) = forsTreeNodeSpec sk_tree p j.val t (hp.val - 1) u) ∧
      (∀ t (_ht : t < 11),
        ((sliceToList fout).drop (t * 16)).take 16 =
          ((sliceToList fors_out).drop (t * 16)).take 16) ∧
      (∀ t h (_ht : t < 11) (_hh : h < 5),
        ((sliceToList fout).drop (((h + 1) * 11 + t) * 16)).take 16 =
          ((sliceToList fors_out).drop (((h + 1) * 11 + t) * 16)).take 16) ∧
      (∀ t h (ht : t < 11) (_hh_lo : 5 ≤ h) (_hh_hi : h < hp.val - 1),
        ((sliceToList fout).drop (((h + 1) * 11 + t) * 16)).take 16 =
          forsTreeNodeSpec sk_tree p j.val t h
            (((fors_idx.val[t]'(by rw [Array.property]; exact ht)).val / 2 ^ h) ^^^ 1)))
  · intro ⟨fout, tc, ta, pt, tb, hp⟩
      ⟨hhp_lo, hhp_hi, hfl1, htcl1, htal1, htbl1, hpt, heven, hodd, hsec_pres, hlow_pres, hhi_prev⟩
    dsimp only at hhp_lo hhp_hi hfl1 htcl1 htal1 htbl1 hpt heven hodd hsec_pres hlow_pres hhi_prev
    unfold BlincsHost.blincs.few_time.fors_sign_host_loop1.body
    unfold BlincsHost.blincs.blincs_verify.shape.FORS_A _root_.blincs_verify.shape.FORS_A
    simp only [bind_ok]
    by_cases hle12 : hp ≤ 12#usize
    · simp only [hle12, ↓reduceIte]
      have hhp_le12 : hp.val ≤ 12 := by scalar_tac
      have hpt_le128 : pt.val ≤ 128 := by
        rw [hpt]; exact Nat.pow_le_pow_right (by omega : 0 < 2) (show 13 - hp.val ≤ 7 by omega)
      step as ⟨np, hnp⟩
      step as ⟨shift, hshift⟩
      simp only [Std.lift, bind_ok]
      have hband_val : (hp &&& 1#usize).val = hp.val % 2 := by
        have h1 : (1#usize).val = 1 := rfl
        have ha : (hp &&& 1#usize).val = hp.val &&& (1#usize).val := by simp [UScalar.val_and]
        rw [ha, h1, Nat.and_one_is_mod]
      have hfa_iff : decide (hp &&& 1#usize = 0#usize) = true ↔ hp.val % 2 = 0 := by
        simp only [decide_eq_true_eq]
        constructor
        · intro h; rw [← hband_val, h]; rfl
        · intro h; apply UScalar.eq_of_val_eq; rw [hband_val, h]; rfl
      have hfa_false_iff : decide (hp &&& 1#usize = 0#usize) = false ↔ hp.val % 2 = 1 := by
        cases h : decide (hp &&& 1#usize = 0#usize)
        · have hne : hp.val % 2 ≠ 0 := fun h0 => by have := hfa_iff.2 h0; rw [h] at this; exact Bool.noConfusion this
          exact ⟨fun _ => by omega, fun _ => rfl⟩
        · have h0 := hfa_iff.1 h
          exact ⟨fun hc => Bool.noConfusion hc, fun h1 => by omega⟩
      have hpt_shift : pt.val = 2 ^ (12 - shift.val) := by
        rw [hpt]; congr 1; omega
      have hpt_b_bd : decide (hp &&& 1#usize = 0#usize) = false → pt.val ≤ 64 := by
        intro hfa
        have h1 := hfa_false_iff.1 hfa
        rw [hpt]; exact Nat.pow_le_pow_right (by omega : 0 < 2) (show 13 - hp.val ≤ 6 by omega)
      step with fors_p2_prep_spec sk_tree p j hj fors_idx hidx fout tc ta tb pt hp np shift
        (decide (hp &&& 1#usize = 0#usize)) hfl1 (by omega) htal1 htbl1 hhp_lo hhp_le12
        hshift hpt_shift hnp hpt_b_bd
        (fun hfa t u ht hu => by
          have := heven (hfa_iff.1 hfa) t u ht hu
          simpa [hshift] using this)
        (fun hfa t u ht hu => by
          have := hodd (hfa_false_iff.1 hfa) t u ht hu
          simpa [hshift] using this)
        as ⟨fout1, tc1, hfl2, htcl2, hauth_new, hsec_keep, hother_keep, hctrs_new⟩
      step as ⟨tot, htot⟩
      have hth_branch :
          (if tot ≥ 128#usize then ok pub_bulk else ok pub_oc) ⦃ th =>
            hCore.sign.verify.CompSpec th (.keyed p) ⦄ := by
        by_cases hge : tot ≥ 128#usize
        · simp only [hge, ↓reduceIte]; apply wp_ok; exact hpub_bulk
        · simp only [hge, ↓reduceIte]; apply wp_ok; exact hpub_oc
      refine res_bind hth_branch ?_
      intro th hth_spec
      have hnp_pow : np.val = 2 ^ (13 - (hp.val + 1)) := by
        rw [hnp, hpt]
        have hsub : 13 - hp.val = (13 - (hp.val + 1)) + 1 := by omega
        rw [hsub, Nat.pow_succ]; omega
      by_cases hpar : hp &&& 1#usize = 0#usize
      · simp only [hpar, ↓reduceIte]
        have hpar0 : hp.val % 2 = 0 := by rw [← hband_val, hpar]; rfl
        refine res_bind (fors_p2_compress_step hCore (fun tb1 => (ta, tb1)) sk_tree p th hth_spec j pt hp np shift tot
          tc1 ta tb hhp_lo hhp_le12 hshift hpt_shift hnp htot (by omega) (by omega) (by omega)
          (fun t u ht hu => by simpa [hshift] using heven hpar0 t u ht hu) hctrs_new) ?_
        rintro ⟨ta1, tb1⟩ ⟨tb1', hpair_eq, htbl2, htb1_spec⟩
        injection hpair_eq with hta_eq htb_eq
        subst hta_eq; subst htb_eq
        step as ⟨hp1, hhp1⟩
        refine ⟨⟨by omega, by omega, hfl2, by omega, htal1, by omega, by rw [hhp1]; exact hnp_pow,
          fun hev => by omega,
          fun _ t u ht hu => by simpa [hhp1] using htb1_spec t u ht hu,
          fun t ht => by rw [hsec_keep t ht, hsec_pres t ht],
          fun t h ht hh => by rw [hother_keep t h ht (by omega) (by omega), hlow_pres t h ht hh],
          ?_⟩, show 13 - hp1.val < 13 - hp.val by omega⟩
        intro t h ht hh_lo hh_hi
        by_cases heq : h = shift.val
        · rw [heq]; exact hauth_new t ht
        · rw [hother_keep t h ht (by omega) heq]
          exact hhi_prev t h ht hh_lo (by omega)
      · simp only [hpar, ↓reduceIte]
        have hpar1 : hp.val % 2 = 1 := by
          have : hp.val % 2 ≠ 0 := fun h0 => hpar (UScalar.eq_of_val_eq (by rw [hband_val, h0]; rfl))
          omega
        have hpt_le64 : pt.val ≤ 64 := by
          rw [hpt]; exact Nat.pow_le_pow_right (by omega : 0 < 2) (show 13 - hp.val ≤ 6 by omega)
        refine res_bind (fors_p2_compress_step hCore (fun ta1 => (ta1, tb)) sk_tree p th hth_spec j pt hp np shift tot
          tc1 tb ta hhp_lo hhp_le12 hshift hpt_shift hnp htot (by omega) (by omega) (by omega)
          (fun t u ht hu => by simpa [hshift] using hodd hpar1 t u ht hu) hctrs_new) ?_
        rintro ⟨ta1, tb1⟩ ⟨ta1', hpair_eq, htal2, hta1_spec⟩
        injection hpair_eq with hta_eq htb_eq
        subst hta_eq; subst htb_eq
        step as ⟨hp1, hhp1⟩
        refine ⟨⟨by omega, by omega, hfl2, by omega, by omega, htbl1, by rw [hhp1]; exact hnp_pow,
          fun _ t u ht hu => by simpa [hhp1] using hta1_spec t u ht hu,
          fun hod => by omega,
          fun t ht => by rw [hsec_keep t ht, hsec_pres t ht],
          fun t h ht hh => by rw [hother_keep t h ht (by omega) (by omega), hlow_pres t h ht hh],
          ?_⟩, show 13 - hp1.val < 13 - hp.val by omega⟩
        intro t h ht hh_lo hh_hi
        by_cases heq : h = shift.val
        · rw [heq]; exact hauth_new t ht
        · rw [hother_keep t h ht (by omega) heq]
          exact hhi_prev t h ht hh_lo (by omega)
    · simp only [hle12, ↓reduceIte]
      have hhp_13 : hp.val = 13 := by scalar_tac
      have hpt_1 : pt.val = 1 := by rw [hpt, hhp_13]; rfl
      apply wp_ok
      refine ⟨hfl1, htcl1, htal1, htbl1, ?_, hsec_pres, hlow_pres,
        fun t h ht hh_lo hh_hi => hhi_prev t h ht hh_lo (by omega)⟩
      intro t ht
      have h1 := hodd (by omega) t 0 ht (by omega)
      simpa [hpt_1, hhp_13] using h1
  · dsimp only
    refine ⟨by scalar_tac, by scalar_tac, hfl, rfl, htal, htbl,
      by rw [show (128#usize).val = 128 from rfl, show (6#usize).val = 6 from rfl]; rfl,
      fun _ t u ht hu => by simpa using htopa_init t u ht hu,
      fun h => by have : (6#usize).val = 6 := rfl; omega,
      fun _ _ => rfl, fun _ _ _ _ => rfl,
      fun _ _ _ hh_lo hh_hi => by have : (6#usize).val = 6 := rfl; omega⟩

/-- **Main Host FORS Signer Theorem:**
    Live-extracted `BlincsHost.blincs.few_time.fors_sign_host` on any valid workspace `ws`,
    secret key `sk`, leaf index `j < 2^46`, 11 valid FORS indices `fors_idx[t] < 4096`,
    and `2,288`-byte output buffer `fors_out`:
    1. Returns `pk_fors` equal to `forsRootSpec (bytesToList sk.sk_tree) (bytesToList sk.p) j.val`;
    2. Preserves `WorkspaceValid ws'`;
    3. Writes all 11 leaf secrets and all `12 * 11` Merkle authentication path nodes into `fors_out'`
       in the exact `2,288`-byte BLINCS FORS wire layout verified by `forsVerifyPKSpec`. -/
theorem rust_fors_sign_host_spec [host : Blake3CoreHost] (hCore : Blake3CoreHostSound)
    (ws : BlincsHost.blincs.params.SigningWorkspace) (hws : WorkspaceValid ws)
    (sk : BlincsHost.blincs.params.SecretKey)
    (j : Std.U64) (hj : j.val < 2 ^ 46)
    (fors_idx : Array Std.U16 11#usize)
    (hidx : ∀ t (ht : t < 11), (fors_idx.val[t]'(by rw [Array.property]; exact ht)).val < 4096)
    (fors_out : Slice Std.U8) (hfout_len : fors_out.val.length = 2288) :
    BlincsHost.blincs.few_time.fors_sign_host ws sk j fors_idx fors_out ⦃ res =>
      let pk_fors := res.1
      let ws' := res.2.1
      let fors_out' := res.2.2
      bytesToList pk_fors = forsRootSpec (bytesToList sk.sk_tree) (bytesToList sk.p) j.val ∧
      WorkspaceValid ws' ∧
      fors_out'.val.length = 2288 ∧
      (∀ t (ht : t < 11),
        ((sliceToList fors_out').drop (t * 16)).take 16 =
          forsSecretSpec (bytesToList sk.sk_tree) j.val t
            (fors_idx.val[t]'(by rw [Array.property]; exact ht)).val) ∧
      (∀ t h (ht : t < 11) (_hh : h < 12),
        ((sliceToList fors_out').drop (((h + 1) * 11 + t) * 16)).take 16 =
          forsTreeNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) j.val t h
            (((fors_idx.val[t]'(by rw [Array.property]; exact ht)).val / 2 ^ h) ^^^ 1)) ⦄ := by
  unfold BlincsHost.blincs.few_time.fors_sign_host
  have hflen_eq : Slice.len fors_out = 2288#usize := by
    apply UScalar.eq_of_val_eq; simpa [Slice.len] using hfout_len
  step with fors_section_len_eq as ⟨i_sec, hi_sec⟩
  rw [hi_sec, hflen_eq]
  simp only [massert, ↓reduceIte, bind_ok]
  step with host_pub_bulk_spec hCore sk as ⟨pub_bulk, hpub_bulk⟩
  step with host_pub_on_core_spec hCore sk as ⟨pub_oc, hpub_oc⟩
  step with host_split_halves_spec ws hws as ⟨buf_a, buf_b, top_ctrs, split_back, _hba_eq, _hbb_eq, _htc_eq, hba_l, hbb_l, htc_l, hsb⟩
  step with fors_t_eq as ⟨i1, hi1⟩
  rw [hi1]
  have hba_ge : (4096#usize).val ≤ buf_a.val.length := by
    rw [show (4096#usize).val = 4096 from rfl]; omega
  refine res_bind (core.slice.Slice.split_at_mut.spec buf_a 4096#usize (by simpa [Slice.length] using hba_ge)) ?_
  rintro ⟨⟨raw_buf, top_a⟩, split_at_back⟩ ⟨hraw_l, htopa_l, _hraw_eq, _htopa_eq, hsat⟩
  clear hba_ge
  simp only [_root_.blincs_verify.shape.FORS_K]
  change (do
    let i3 ← 11#usize * 128#usize
    let (top_a1, index_mut_back) ← core.slice.index.SliceIndexRangeToUsizeSlice.index_mut { «end» := i3 } top_a
    let (cur_buf, index_mut_back1) ← core.slice.index.SliceIndexRangeToUsizeSlice.index_mut { «end» := 4096#usize } buf_b
    let (fors_out1, raw_buf1, top_a2, cur_buf1) ←
      BlincsHost.blincs.few_time.fors_sign_host_loop0 4096#usize 11#usize sk j fors_idx fors_out
        pub_bulk raw_buf top_a1 cur_buf 0#usize
    let i4 ← 11#usize * 64#usize
    let (top_b, index_mut_back2) ← core.slice.index.SliceIndexRangeToUsizeSlice.index_mut { «end» := i4 } raw_buf1
    let (fors_out2, top_ctrs1, top_a3, top_b1) ←
      BlincsHost.blincs.few_time.fors_sign_host_loop1 11#usize j fors_idx fors_out1 pub_bulk pub_oc
        top_ctrs top_a2 128#usize top_b 6#usize
    let (s, to_slice_mut_back) ← lift (Array.repeat 11#usize (Array.repeat 16#usize 0#u8)).to_slice_mut
    let s1 ← core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := 11#usize } top_b1
    let s2 ← core.slice.Slice.copy_from_slice (Array.Insts.CoreMarkerCopy 16#usize core.marker.CopyU8) s s1
    let a1 ← sk.public_seed
    let a2 ←
      BlincsHost.blincs.blincs_verify.verified_path.fold11_with
        BlincsHost.blincs.blincs_verify.backend.Blake3ServilBackend.Insts.Blincs_verifyBackendVerifyBackend a1 j
        (to_slice_mut_back s2)
    ok
      (a2,
        split_back
          (split_at_back (index_mut_back2 top_b1, index_mut_back top_a3), index_mut_back1 cur_buf1, top_ctrs1),
        fors_out2)) ⦃ _ ⦄
  have htopa_ge : 1408 ≤ top_a.val.length := by
    have : top_a.val.length = buf_a.val.length - 4096 := by simpa [Slice.length] using htopa_l
    omega
  have hmax_ge : 2 ^ 32 - 1 ≤ UScalar.max UScalarTy.Usize := by
    have h32 := usize_numBits_ge32
    have hpow : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by omega : 0 < 2) h32
    have hmax : UScalar.max UScalarTy.Usize = 2 ^ System.Platform.numBits - 1 := by
      simp [UScalar.max, UScalarTy.numBits]
    omega
  step with UScalar.mul_spec (x := 11#usize) (y := 128#usize) (by
    rw [show (11#usize).val = 11 from rfl, show (128#usize).val = 128 from rfl]; omega) as ⟨i3, hi3⟩
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := i3 } top_a
    (by simp [Slice.length]; omega) as ⟨top_a1, iback_ta, _hta1_eq, hta1_l, hiback_ta⟩
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := 4096#usize } buf_b
    (by simp [Slice.length]; omega) as ⟨cur_buf, iback_cb, _hcb_eq, hcb_l, hiback_cb⟩
  have hraw_4096 : raw_buf.val.length = 4096 := by simpa [Slice.length] using hraw_l
  have hta1_1408 : top_a1.val.length = 1408 := by simpa [Slice.length, hi3] using hta1_l
  have hcb_4096 : cur_buf.val.length = 4096 := by simpa [Slice.length] using hcb_l
  step with fors_p1_outer_spec hCore sk pub_bulk hpub_bulk j hj fors_idx hidx fors_out
    raw_buf top_a1 cur_buf hfout_len hraw_4096 hta1_1408 hcb_4096
    as ⟨fors_out1, raw_buf1, top_a2, cur_buf1, hfl1, hrl1, htal2, hcl1, hsec1, hauth_lo1, hta2⟩
  step with UScalar.mul_spec (x := 11#usize) (y := 64#usize) (by
    rw [show (11#usize).val = 11 from rfl, show (64#usize).val = 64 from rfl]; omega) as ⟨i4, hi4⟩
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := i4 } raw_buf1
    (by simp [Slice.length]; omega) as ⟨top_b, iback_tb, _htb_eq, htb_l, hiback_tb⟩
  have htb_704 : top_b.val.length = 704 := by simpa [Slice.length, hi4] using htb_l
  step with fors_p2_outer_spec hCore (bytesToList sk.sk_tree) (bytesToList sk.p)
    pub_bulk pub_oc hpub_bulk hpub_oc j hj fors_idx hidx fors_out1 top_ctrs top_a2 top_b
    hfl1 (by omega) htal2 htb_704 hta2
    as ⟨fors_out2, top_ctrs1, top_a3, top_b1, hfl2, htcl1, htal3, htbl1, hroots_b1, hsec2, hlow2, hhi2⟩
  simp only [Std.lift, bind_ok]
  change (do
    let s1 ← core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := 11#usize } top_b1
    let s2 ← core.slice.Slice.copy_from_slice (Array.Insts.CoreMarkerCopy 16#usize core.marker.CopyU8)
      (Array.repeat 11#usize (Array.repeat 16#usize 0#u8)).to_slice_mut.1 s1
    let a1 ← sk.public_seed
    let a2 ←
      BlincsHost.blincs.blincs_verify.verified_path.fold11_with
        BlincsHost.blincs.blincs_verify.backend.Blake3ServilBackend.Insts.Blincs_verifyBackendVerifyBackend a1 j
        ((Array.repeat 11#usize (Array.repeat 16#usize 0#u8)).to_slice_mut.2 s2)
    ok (a2, split_back (split_at_back (iback_tb top_b1, iback_ta top_a3), iback_cb cur_buf1, top_ctrs1), fors_out2)) ⦃ _ ⦄
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := 11#usize } top_b1
    (by simp [Slice.length]; omega) as ⟨s1, hs1_eq, hs1_len⟩
  have hs1_l : s1.val.length = 11 := by simpa [Slice.length] using hs1_len
  step with core.slice.Slice.copy_from_slice.step_spec
    (Array.Insts.CoreMarkerCopy 16#usize core.marker.CopyU8)
    (Array.repeat 11#usize (Array.repeat 16#usize 0#u8)).to_slice_mut.1 s1
    (by simp [Slice.length, Array.to_slice_mut, hs1_l]) as ⟨s2, hs2_eq⟩
  unfold BlincsHost.blincs.params.SecretKey.public_seed
  simp only [bind_ok]
  have hroots1_get : ∀ t (ht : t < 11),
      bytesToList ((((Array.to_slice_mut (Array.repeat 11#usize (Array.repeat 16#usize 0#u8))).2 s2).val)[t]'(by
        have hlen := ((Array.to_slice_mut (Array.repeat 11#usize (Array.repeat 16#usize 0#u8))).2 s2).property
        have : (11#usize).val = 11 := rfl
        omega)) = forsTreeNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) j.val t 12 0 := by
    intro t ht
    have hback_val : ((Array.to_slice_mut (Array.repeat 11#usize (Array.repeat 16#usize 0#u8))).2 s2).val = s2.val := by
      simp only [Array.to_slice_mut]
      exact Array.from_slice_val _ s2 (by rw [hs2_eq]; exact hs1_l)
    have hs1_get : s1.val[t]'(by omega) = top_b1.val[t]'(by omega) := by
      have h1 : s1.val[t]'(by omega) = (List.slice 0 11 top_b1.val)[t]'(by rw [← hs1_eq]; omega) := by
        simp [hs1_eq]
      rw [h1]; simp [List.slice]
    have heq : (((Array.to_slice_mut (Array.repeat 11#usize (Array.repeat 16#usize 0#u8))).2 s2).val)[t]'(by
        rw [hback_val, hs2_eq]; omega) = top_b1.val[t]'(by omega) := by
      have h1 : (((Array.to_slice_mut (Array.repeat 11#usize (Array.repeat 16#usize 0#u8))).2 s2).val)[t]'(by
          rw [hback_val, hs2_eq]; omega) = s2.val[t]'(by rw [hs2_eq]; omega) := by
        simp [hback_val]
      rw [h1]; simp only [hs2_eq, hs1_get]
    rw [heq]; exact hroots_b1 t ht
  have hvb : BlincsHost.blincs.toVerifyBackend
      BlincsHost.blincs.blincs_verify.backend.Blake3ServilBackend.Insts.Blincs_verifyBackendVerifyBackend =
      _root_.blincs_verify.backend.Blake3ServilBackend.Insts.Blincs_verifyBackendVerifyBackend := rfl
  unfold BlincsHost.blincs.blincs_verify.verified_path.fold11_with
  rw [hvb]
  step with BlincsEndToEndProof.rust_fold11_with_spec _ (rust_servil_verify_backend_sound hCore.sign.verify)
    sk.p j hj _ as ⟨pk_fors, hpk_fors⟩
  have hws1 : WorkspaceValid (split_back (split_at_back (iback_tb top_b1, iback_ta top_a3), iback_cb cur_buf1, top_ctrs1)) := by
    have hsat_len : (split_at_back (iback_tb top_b1, iback_ta top_a3)).val.length = buf_a.val.length := by
      have h1 := (hsat (iback_tb top_b1) (iback_ta top_a3)
        (by simp [Slice.length, hiback_tb, List.length_setSlice!, hrl1])
        (by simp [Slice.length, hiback_ta, List.length_setSlice!, htopa_l])).2
      simpa [Slice.length] using h1
    exact (hsb _ _ _ (by omega)
      (by simp [hiback_cb, List.length_setSlice!, hbb_l]) (by omega)).2.2
  refine ⟨?_, hws1, hfl2, ?_, ?_⟩
  · rw [hpk_fors]
    unfold forsRootSpec fold11Spec
    simp only [Nat.reduceLT, ↓reduceDIte, hroots1_get]
  · intro t ht
    rw [hsec2 t ht, hsec1 t ht]
  · intro t h ht hh
    by_cases hlt5 : h < 5
    · rw [hlow2 t h ht hlt5, hauth_lo1 t h ht hlt5]
    · exact hhi2 t h ht (by omega) hh

end BlincsHostForsProof
