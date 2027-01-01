/-
  HostWotsTileProof.lean — Formal verification of the host wide-SIMD WOTS leaf generation,
  chain advancing/capture, QuadFold64 folding, and in-place Merkle level reduction in
  `src/one_time.rs` (`--features std`):
    - `one_time.reduce_one_level`
    - `one_time.reduce_levels_in_place`
    - `one_time.fill_wots_fold_ctrs`
    - `one_time.wots_advance_and_capture`
    - `one_time.gen_wots_leaves_tile`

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
import ServilSignerProof
import SignerCoreProof
import HostContract

open Aeneas Aeneas.Std Result ControlFlow Error
open BlincsSpec BlincsSignerSpec BlincsFlagshipProof BlincsShapeProof
open BlincsServilVerifyProof BlincsServilSignerProof BlincsHostProof

set_option linter.concreteInstances false
set_option warn.classDefReducibility false
set_option maxHeartbeats 1600000

namespace BlincsHostWotsTileProof

/-- `32 ≤ System.Platform.numBits`. -/
theorem host_usize_numBits_ge32 : 32 ≤ System.Platform.numBits := by
  have := System.Platform.numBits_eq; omega

/-- `2^32 - 1 ≤ Usize.max`. -/
theorem host_usize_max_ge : 2 ^ 32 - 1 ≤ Usize.max := by
  have h32 := host_usize_numBits_ge32
  have hpow : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by omega : 0 < 2) h32
  have hmax : Usize.max = 2 ^ System.Platform.numBits - 1 := by
    simp [Usize.max, Usize.numBits]
  omega

/-- Validity invariant for a host `TreeCtx` (`src/one_time.rs`). -/
structure TreeCtxValid [host : Blake3CoreHost] (hCore : Blake3CoreHostSound)
    (ctx : BlincsHost.blincs.one_time.TreeCtx) (p : List UInt8) : Prop where
  pub_bulk_spec : hCore.sign.verify.CompSpec ctx.pub_bulk (.keyed p)
  pub_oc_spec : hCore.sign.verify.CompSpec ctx.pub_oc (.keyed p)
  layer_lt : ctx.layer.val < 4
  hl_pos : 1 ≤ ctx.full_hl.val
  hl_le : ctx.full_hl.val ≤ 40
  tree_bd : (ctx.tree.val + 1) * 2 ^ ctx.full_hl.val ≤ 2 ^ 46

/-- `one_time.HOST_WOTS_TILE = ok 256#usize`. -/
theorem host_wots_tile_eq :
    BlincsHost.blincs.one_time.HOST_WOTS_TILE ⦃ x => x = 256#usize ⦄ := by
  unfold BlincsHost.blincs.one_time.HOST_WOTS_TILE BlincsHost.blincs.one_time.HOST_WOTS_TILE_H
  have hlt : (8#usize).val < System.Platform.numBits := by
    have := host_usize_numBits_ge32; have : (8#usize).val = 8 := rfl; omega
  step as ⟨x, hx⟩
  apply UScalar.eq_of_val_eq
  rw [hx]
  have hsz : 2 ^ 32 ≤ Usize.size := by
    have h32 := host_usize_numBits_ge32
    have := Nat.pow_le_pow_right (by omega : 0 < 2) h32
    simpa [Usize.size, Usize.numBits] using this
  have h1 : (1 <<< 8 : Nat) = 256 := rfl
  have h2 : (256#usize).val = 256 := rfl
  rw [h1, h2, Nat.mod_eq_of_lt (by omega)]

/-- `blincs_verify.shape.WOTS_LEN = ok 64#usize`. -/
theorem host_wots_len_eq :
    BlincsHost.blincs.blincs_verify.shape.WOTS_LEN ⦃ x => x = 64#usize ⦄ := by
  unfold BlincsHost.blincs.blincs_verify.shape.WOTS_LEN _root_.blincs_verify.shape.WOTS_LEN
  apply wp_ok; rfl

/-- `blincs_verify.shape.WOTS_LAYER_LEN = ok 1024#usize`. -/
theorem host_wots_layer_len_eq :
    BlincsHost.blincs.blincs_verify.shape.WOTS_LAYER_LEN ⦃ x => x = 1024#usize ⦄ := by
  unfold BlincsHost.blincs.blincs_verify.shape.WOTS_LAYER_LEN _root_.blincs_verify.shape.WOTS_LAYER_LEN
    _root_.blincs_verify.shape.WOTS_LEN _root_.blincs_verify.shape.N
  have hmax : 2 ^ 32 - 1 ≤ UScalar.max UScalarTy.Usize := by
    have h32 := host_usize_numBits_ge32
    have hpow : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by omega : 0 < 2) h32
    have hm : UScalar.max UScalarTy.Usize = 2 ^ System.Platform.numBits - 1 := by
      simp [UScalar.max, UScalarTy.numBits]
    omega
  step with UScalar.mul_spec (x := 64#usize) (y := 16#usize) (by
    rw [show (64#usize).val = 64 from rfl, show (16#usize).val = 16 from rfl]; omega) as ⟨x, hx⟩
  apply UScalar.eq_of_val_eq
  rw [hx]; rfl

/-- `tWotsChain` arithmetic across contiguous positions not crossing a `2^40` boundary. -/
theorem tWotsChain_add_offset (l pos0 rel c step : Nat)
    (h_no_carry : pos0 % 2 ^ 40 + rel < 2 ^ 40) :
    tWotsChain l pos0 0 0 + (rel * 64 + c) * 4 + step = tWotsChain l (pos0 + rel) c step := by
  have hdiv : (pos0 + rel) / 2 ^ 40 = pos0 / 2 ^ 40 := by omega
  have hmod : (pos0 + rel) % 2 ^ 40 = pos0 % 2 ^ 40 + rel := by omega
  unfold tWotsChain hi6 lo40
  rw [hdiv, hmod]; omega

/-- `tWotsChain` arithmetic for advancing chain `c` at step `step` within a single leaf. -/
theorem tWotsChain_single_leaf (l pos c step : Nat) :
    tWotsChain l pos 0 step + c * 4 = tWotsChain l pos c step := by
  unfold tWotsChain; omega

/-- `tWotsFold` OR with `q < per_leaf` equals addition when `fold_off` is aligned (`0` with `q < 16`,
    `16` with `q < 4`, or `20` with `q < 1`). -/
theorem tWotsFold_or_eq (l pos fold_off q : Nat)
    (h_aligned : (fold_off = 0 ∧ q < 16) ∨ (fold_off = 16 ∧ q < 4) ∨ (fold_off = 20 ∧ q < 1)) :
    (tWotsFold l pos fold_off ||| q) = tWotsFold l pos (fold_off + q) := by
  have hor_eq : (tWotsFold l pos fold_off ||| q) = tWotsFold l pos fold_off + q := by
    have hlow : ∀ (a b k : Nat), a % 2 ^ k = 0 → b < 2 ^ k → (a ||| b) = a + b := by
      intro a b k ha hb
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_or]
      have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
      have ha_eq : a = 2 ^ k * (a / 2 ^ k) := by
        have := Nat.div_add_mod a (2 ^ k); omega
      have hdiv_add : (a + b) / 2 ^ k = a / 2 ^ k := by
        rw [ha_eq, Nat.mul_add_div hpos, Nat.div_eq_of_lt hb, Nat.add_zero]
        rw [Nat.mul_div_right _ hpos]
      have hmod_add : (a + b) % 2 ^ k = b := by
        rw [ha_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
      by_cases hik : i < k
      · have ha0 : a.testBit i = false := by
          have := Nat.testBit_mod_two_pow a k i
          rw [ha, Nat.zero_testBit, decide_eq_true hik, Bool.true_and] at this
          exact this.symm
        have hab : (a + b).testBit i = b.testBit i := by
          have := Nat.testBit_mod_two_pow (a + b) k i
          rw [hmod_add, decide_eq_true hik, Bool.true_and] at this
          exact this.symm
        rw [ha0, Bool.false_or, hab]
      · have hb0 : b.testBit i = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]
          have hpow : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
          have : b / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
          simp [this]
        have hab : (a + b).testBit i = a.testBit i := by
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hsub : i = k + (i - k) := by omega
          rw [hsub, Nat.pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv_add]
        rw [hb0, Bool.or_false, hab]
    rcases h_aligned with ⟨rfl, hq⟩ | ⟨rfl, hq⟩ | ⟨rfl, hq⟩
    · exact hlow _ _ 4 (by unfold tWotsFold hi6 lo40; omega) hq
    · exact hlow _ _ 2 (by unfold tWotsFold hi6 lo40; omega) hq
    · have hq0 : q = 0 := by omega
      subst hq0; simp
  rw [hor_eq]; unfold tWotsFold; omega

/-- `tHtNode` never carries across bit 40 for any `1 ≤ h ≤ hl ≤ 40` and `u_base + k < 2^(hl - h)`. -/
theorem tHtNode_add_offset (l tree hl h u_base k : Nat)
    (hh_pos : 1 ≤ h) (hh_le : h ≤ hl) (hhl_le : hl ≤ 40)
    (hu_lt : u_base + k < 2 ^ (hl - h)) :
    tHtNode l tree hl h u_base + k = tHtNode l tree hl h (u_base + k) := by
  have hpow_le : 2 ^ (hl - h) + (u_base + k) < 2 ^ hl := by
    have h2 : 2 ^ (hl - h) + 2 ^ (hl - h) = 2 ^ (hl - h + 1) := by
      rw [Nat.pow_succ]; omega
    have hle : 2 ^ (hl - h + 1) ≤ 2 ^ hl := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hdvd : 2 ^ hl ∣ 2 ^ 40 := Nat.pow_dvd_pow 2 hhl_le
  rcases hdvd with ⟨M, hM⟩
  have hpos_hl : 0 < 2 ^ hl := Nat.pow_pos (by decide)
  have hmod_mul : (tree * 2 ^ hl) % 2 ^ 40 + 2 ^ hl ≤ 2 ^ 40 := by
    rw [hM, Nat.mul_comm (2 ^ hl) M]
    have h1 : (tree * 2 ^ hl) % (M * 2 ^ hl) = (tree % M) * 2 ^ hl := by
      rw [Nat.mul_mod_mul_right]
    rw [h1]
    have hM_pos : 0 < M := by
      rcases Nat.eq_zero_or_pos M with rfl | hp
      · simp at hM
      · exact hp
    have hlt : tree % M + 1 ≤ M := Nat.mod_lt tree hM_pos
    calc (tree % M) * 2 ^ hl + 2 ^ hl = (tree % M + 1) * 2 ^ hl := by rw [Nat.succ_mul]
      _ ≤ M * 2 ^ hl := Nat.mul_le_mul_right _ hlt
  have hq1_lt : (tree * 2 ^ hl) % 2 ^ 40 + (2 ^ (hl - h) + u_base) + k < 2 ^ 40 := by omega
  have hdiv1 : (tree * 2 ^ hl + (2 ^ (hl - h) + u_base)) / 2 ^ 40 = (tree * 2 ^ hl) / 2 ^ 40 := by omega
  have hdiv2 : (tree * 2 ^ hl + (2 ^ (hl - h) + (u_base + k))) / 2 ^ 40 = (tree * 2 ^ hl) / 2 ^ 40 := by omega
  have hmod1 : (tree * 2 ^ hl + (2 ^ (hl - h) + u_base)) % 2 ^ 40 =
      (tree * 2 ^ hl) % 2 ^ 40 + (2 ^ (hl - h) + u_base) := by omega
  have hmod2 : (tree * 2 ^ hl + (2 ^ (hl - h) + (u_base + k))) % 2 ^ 40 =
      (tree * 2 ^ hl) % 2 ^ 40 + (2 ^ (hl - h) + (u_base + k)) := by omega
  unfold tHtNode hi6 lo40
  dsimp only
  rw [hdiv1, hdiv2, hmod1, hmod2]; omega

/-- `chainIter16` with `4` steps matches `wotsChainWalk` at `0..4`. -/
theorem chainIter16_eq_wotsChainWalk (p : List UInt8) (l pos c : Nat) (x : List UInt8) (steps : Nat) :
    chainIter16 p x (tWotsChain l pos c 0) steps = wotsChainWalk p l pos c x 0 steps := by
  have hgen : ∀ s k (y : List UInt8),
      chainIter16 p y (tWotsChain l pos c s) k = wotsChainWalk p l pos c y s k := by
    intro s k
    induction k generalizing s with
    | zero => intro y; rfl
    | succ m ih =>
      intro y
      simp only [chainIter16, wotsChainWalk]
      have hsucc : tWotsChain l pos c s + 1 = tWotsChain l pos c (s + 1) := by
        unfold tWotsChain; omega
      rw [hsucc]; exact ih (s + 1) _
  exact hgen 0 steps x

/-- `one_time.reduce_one_level` compresses `src[0..2*np]` sequentially into `dst[0..np]` under
    `base_ctr + u` and (when `capture = true`) copies `src[sib]` to `auth_out[auth_off..auth_off+16]`. -/
theorem host_reduce_one_level_spec [host : Blake3CoreHost] (hCore : Blake3CoreHostSound)
    (ctx : BlincsHost.blincs.one_time.TreeCtx) (p : List UInt8)
    (hctx : TreeCtxValid hCore ctx p)
    (src dst : Slice (Array Std.U8 16#usize)) (base_ctr : Std.U64)
    (capture : Bool) (sib auth_off : Std.Usize) (auth_out : Slice Std.U8)
    (hsrc_len : src.val.length = 2 * dst.val.length)
    (hdst_bd : dst.val.length ≤ 16384)
    (hctr_bd : base_ctr.val + dst.val.length ≤ 2 ^ 64)
    (hcap_sib : capture = true → sib.val < src.val.length)
    (hcap_auth : capture = true → auth_off.val + 16 ≤ auth_out.val.length) :
    BlincsHost.blincs.one_time.reduce_one_level ctx src dst base_ctr capture sib auth_off auth_out ⦃ res =>
      ∃ (_hdst' : res.1.val.length = dst.val.length) (_hauth' : res.2.val.length = auth_out.val.length),
      (∀ u (hu : u < dst.val.length),
        bytesToList (res.1.val[u]'(by omega)) =
          thash16 p
            (bytesToList (src.val[2 * u]'(by omega)) ++ bytesToList (src.val[2 * u + 1]'(by omega)))
            32 (UInt64.ofNat (base_ctr.val + u))) ∧
      (∀ (hc : capture = true),
        ((sliceToList res.2).drop auth_off.val).take 16 =
          bytesToList (src.val[sib.val]'(hcap_sib hc))) ∧
      (capture = true → ∀ q, q + 16 ≤ auth_out.val.length →
        (q + 16 ≤ auth_off.val ∨ auth_off.val + 16 ≤ q) →
        ((sliceToList res.2).drop q).take 16 = ((sliceToList auth_out).drop q).take 16) ∧
      (capture = false → res.2 = auth_out) ⦄ := by
  unfold BlincsHost.blincs.one_time.reduce_one_level
  have hcap_branch :
      (if capture = true then do
          let i ← BlincsHost.blincs.blincs_verify.shape.N
          let i1 ← auth_off + i
          let (s, index_mut_back) ←
            core.slice.index.Slice.index_mut
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) auth_out
              { start := auth_off, «end» := i1 }
          let a ← Slice.index_usize src sib
          let s1 ← lift (Array.to_slice a)
          let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
          ok (index_mut_back s2)
        else ok auth_out) ⦃ auth_out1 =>
        auth_out1.val.length = auth_out.val.length ∧
        (∀ (hc : capture = true),
          ((sliceToList auth_out1).drop auth_off.val).take 16 =
            bytesToList (src.val[sib.val]'(hcap_sib hc))) ∧
        (capture = true → ∀ q, q + 16 ≤ auth_out.val.length →
          (q + 16 ≤ auth_off.val ∨ auth_off.val + 16 ≤ q) →
          ((sliceToList auth_out1).drop q).take 16 = ((sliceToList auth_out).drop q).take 16) ∧
        (capture = false → auth_out1 = auth_out) ⦄ := by
    by_cases hcap : capture = true
    · simp only [hcap, ↓reduceIte]
      unfold BlincsHost.blincs.blincs_verify.shape.N _root_.blincs_verify.shape.N
      simp only [bind_ok]
      have hauth_le : auth_off.val + 16 ≤ auth_out.val.length := hcap_auth hcap
      have hsib_lt : sib.val < src.val.length := hcap_sib hcap
      step as ⟨i1, hi1⟩
      step as ⟨s, iback, _hs_eq, hs_len, hiback⟩
      step as ⟨a, ha_eq⟩
      simp only [Std.lift, bind_ok]
      have hs_l : s.val.length = 16 := by
        have : s.val.length = i1.val - auth_off.val := hs_len; omega
      step as ⟨s2, hs2_eq⟩
      have ha1_val : (iback s2).val = auth_out.val.setSlice! auth_off.val a.val := by
        rw [hiback s2, hs2_eq]; simp [Slice.setSlice!]
      have hc := slice_take16_of_setSlice16 auth_out (iback s2) a auth_off.val hauth_le ha1_val
      exact ⟨hc.1, fun _ => by rw [hc.2.1, ha_eq], hc.2.2, fun hf => Bool.noConfusion hf⟩
    · simp only [hcap, Bool.not_eq_true] at *
      apply wp_ok
      exact ⟨rfl, fun ht => by simp at ht, fun ht => by simp at ht, fun _ => rfl⟩
  refine res_bind hcap_branch ?_
  intro auth_out1 ⟨hauth1_len, hauth1_wr, hauth1_pres, hauth1_nc⟩
  have hsrc_bd : src.val.length * 16 ≤ Usize.max := by
    have hmax := host_usize_max_ge
    omega
  step with host_as_flattened16_spec src hsrc_bd as ⟨s, hs⟩
  step with host_as_chunks32_flat_spec src s dst.val.length hs hsrc_len as ⟨pairs, _rem, hp_len, hp_elem⟩
  by_cases hge : Slice.len dst ≥ 64#usize
  · simp only [hge, ↓reduceIte]
    step with hCore.compressor_compress_many_32_sequential_trunc16_keyed
      ctx.pub_bulk p pairs base_ctr dst hctx.pub_bulk_spec (by omega) (by omega)
      as ⟨dst1, hdst1_len, hdst1_elem⟩
    refine ⟨by omega, hauth1_len, ?_, hauth1_wr, hauth1_pres, hauth1_nc⟩
    intro u hu
    rw [hdst1_elem u (by omega), hp_elem u hu]
  · simp only [hge, ↓reduceIte]
    step with hCore.compressor_compress_many_32_sequential_trunc16_keyed
      ctx.pub_oc p pairs base_ctr dst hctx.pub_oc_spec (by omega) (by omega)
      as ⟨dst1, hdst1_len, hdst1_elem⟩
    refine ⟨by omega, hauth1_len, ?_, hauth1_wr, hauth1_pres, hauth1_nc⟩
    intro u hu
    rw [hdst1_elem u (by omega), hp_elem u hu]

/-- Helper: `a ^^^ 1 < b` whenever `a < b` and `b` is even. -/
private theorem host_xor_one_lt_even (a b : Nat) (hab : a < b) (heven : b % 2 = 0) :
    (a ^^^ 1) < b := by
  have h1 : (a ^^^ 1) / 2 = a / 2 := by
    apply Nat.eq_of_testBit_eq; intro k
    have hbit : Nat.testBit 1 (k + 1) = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have : 2 ≤ 2 ^ (k + 1) := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have : 1 / 2 ^ (k + 1) = 0 := Nat.div_eq_of_lt (by omega)
      simp [this]
    simp [Nat.testBit_div_two, Nat.testBit_xor, hbit]
  omega

/-- `one_time.reduce_levels_in_place` reduces `roots_out.len * 2^levels` leaves in `ws.nodes[0..stride]`
    across `levels` Merkle levels (`1 ≤ levels ≤ 8`) into `roots_out`, capturing `levels` auth-path
    nodes into `auth_out[0..levels*16]` when `capture = true`. -/
theorem host_reduce_levels_in_place_spec [host : Blake3CoreHost] (hCore : Blake3CoreHostSound)
    (ws : BlincsHost.blincs.params.SigningWorkspace) (hws : WorkspaceValid ws)
    (ctx : BlincsHost.blincs.one_time.TreeCtx) (skTree p : List UInt8)
    (hctx : TreeCtxValid hCore ctx p)
    (levels : Std.Usize) (start_root_idx : Std.U64)
    (capture : Bool) (capture_target : Std.Usize)
    (auth_out : Slice Std.U8) (roots_out : Slice (Array Std.U8 16#usize))
    (hlev_pos : 1 ≤ levels.val) (hlev_le8 : levels.val ≤ 8) (hlev_le_hl : levels.val ≤ ctx.full_hl.val)
    (hroots_pos : 1 ≤ roots_out.val.length)
    (hstride_le : roots_out.val.length * 2 ^ levels.val ≤ 16384)
    (hstart_bd : (start_root_idx.val + roots_out.val.length) * 2 ^ levels.val ≤ 2 ^ ctx.full_hl.val)
    (hcap_target : capture = true → capture_target.val < roots_out.val.length * 2 ^ levels.val)
    (hcap_auth : capture = true → levels.val * 16 ≤ auth_out.val.length)
    (hleaves : ∀ u (hu : u < roots_out.val.length * 2 ^ levels.val),
      bytesToList (ws.nodes.val[u]'(by have := hws.1; omega)) =
        htNodeSpec skTree p ctx.layer.val ctx.tree.val ctx.full_hl.val 0
          (start_root_idx.val * 2 ^ levels.val + u)) :
    BlincsHost.blincs.one_time.reduce_levels_in_place ws ctx levels start_root_idx
      capture capture_target auth_out roots_out ⦃ res =>
      let ws' := res.1
      let auth_out' := res.2.1
      let roots_out' := res.2.2
      WorkspaceValid ws' ∧
      auth_out'.val.length = auth_out.val.length ∧
      ∃ (_hro : roots_out'.val.length = roots_out.val.length),
      (∀ u (hu : u < roots_out.val.length),
        bytesToList (roots_out'.val[u]'(by omega)) =
          htNodeSpec skTree p ctx.layer.val ctx.tree.val ctx.full_hl.val levels.val
            (start_root_idx.val + u)) ∧
      (capture = true → ∀ h (_hh : h < levels.val),
        ((sliceToList auth_out').drop (h * 16)).take 16 =
          htNodeSpec skTree p ctx.layer.val ctx.tree.val ctx.full_hl.val h
            (start_root_idx.val * 2 ^ (levels.val - h) + ((capture_target.val / 2 ^ h) ^^^ 1))) ∧
      (capture = true → ∀ q, q + 16 ≤ auth_out.val.length → levels.val * 16 ≤ q →
        ((sliceToList auth_out').drop q).take 16 = ((sliceToList auth_out).drop q).take 16) ∧
      (capture = false → auth_out' = auth_out) ⦄ := by
  -- Helper for one loop iteration (even vs odd `h`)
  have hmax := host_usize_max_ge
  have hbits := host_usize_numBits_ge32
  have hro_le16384 : roots_out.val.length ≤ 16384 := by
    have h1 : 1 ≤ 2 ^ levels.val := Nat.one_le_two_pow
    have h2 : roots_out.val.length * 1 ≤ roots_out.val.length * 2 ^ levels.val := Nat.mul_le_mul_left _ h1
    omega
  have hloop :
      ∀ (stride0 : Std.Usize),
        stride0.val = roots_out.val.length * 2 ^ levels.val →
        BlincsHost.blincs.one_time.reduce_levels_in_place_loop ws ctx levels start_root_idx
          capture capture_target auth_out stride0 1#usize ⦃ res =>
          ∃ (hws1 : WorkspaceValid res.1),
          res.2.1.val.length = auth_out.val.length ∧
          res.2.2.val = roots_out.val.length ∧
          (levels.val % 2 = 1 → ∀ u (_hu : u < roots_out.val.length),
            bytesToList (res.1.nodes.val[16384 + u]'(by have := hws1.1; omega)) =
              htNodeSpec skTree p ctx.layer.val ctx.tree.val ctx.full_hl.val levels.val
                (start_root_idx.val + u)) ∧
          (levels.val % 2 = 0 → ∀ u (_hu : u < roots_out.val.length),
            bytesToList (res.1.nodes.val[u]'(by have := hws1.1; omega)) =
              htNodeSpec skTree p ctx.layer.val ctx.tree.val ctx.full_hl.val levels.val
                (start_root_idx.val + u)) ∧
          (capture = true → ∀ h (_hh : h < levels.val),
            ((sliceToList res.2.1).drop (h * 16)).take 16 =
              htNodeSpec skTree p ctx.layer.val ctx.tree.val ctx.full_hl.val h
                (start_root_idx.val * 2 ^ (levels.val - h) + ((capture_target.val / 2 ^ h) ^^^ 1))) ∧
          (capture = true → ∀ q, q + 16 ≤ auth_out.val.length → levels.val * 16 ≤ q →
            ((sliceToList res.2.1).drop q).take 16 = ((sliceToList auth_out).drop q).take 16) ∧
          (capture = false → res.2.1 = auth_out) ⦄ := by
    intro stride0 hstr0
    unfold BlincsHost.blincs.one_time.reduce_levels_in_place_loop
    apply loop.spec
      (measure := fun st => levels.val + 1 - st.2.2.2.val)
      (inv := fun st =>
        let ws1 := st.1
        let auth1 := st.2.1
        let str1 := st.2.2.1
        let h := st.2.2.2
        ∃ (hws1 : WorkspaceValid ws1) (_hh_lo : 1 ≤ h.val) (_hh_hi : h.val ≤ levels.val + 1)
          (_hstr : str1.val = roots_out.val.length * 2 ^ (levels.val + 1 - h.val)),
        auth1.val.length = auth_out.val.length ∧
        (h.val % 2 = 1 → ∀ u (_hu : u < str1.val),
          bytesToList (ws1.nodes.val[u]'(by
            have hpow : 2 ^ (levels.val + 1 - h.val) ≤ 2 ^ levels.val :=
              Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
            have hm : roots_out.val.length * 2 ^ (levels.val + 1 - h.val) ≤
                roots_out.val.length * 2 ^ levels.val := Nat.mul_le_mul_left _ hpow
            have := hws1.1; omega)) =
            htNodeSpec skTree p ctx.layer.val ctx.tree.val ctx.full_hl.val (h.val - 1)
              (start_root_idx.val * 2 ^ (levels.val + 1 - h.val) + u)) ∧
        (h.val % 2 = 0 → ∀ u (_hu : u < str1.val),
          bytesToList (ws1.nodes.val[16384 + u]'(by
            have hpow : 2 ^ (levels.val + 1 - h.val) ≤ 2 ^ levels.val :=
              Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
            have hm : roots_out.val.length * 2 ^ (levels.val + 1 - h.val) ≤
                roots_out.val.length * 2 ^ levels.val := Nat.mul_le_mul_left _ hpow
            have := hws1.1; omega)) =
            htNodeSpec skTree p ctx.layer.val ctx.tree.val ctx.full_hl.val (h.val - 1)
              (start_root_idx.val * 2 ^ (levels.val + 1 - h.val) + u)) ∧
        (capture = true → ∀ lv (_hlv : lv < h.val - 1),
          ((sliceToList auth1).drop (lv * 16)).take 16 =
            htNodeSpec skTree p ctx.layer.val ctx.tree.val ctx.full_hl.val lv
              (start_root_idx.val * 2 ^ (levels.val - lv) + ((capture_target.val / 2 ^ lv) ^^^ 1))) ∧
        (capture = true → ∀ q, q + 16 ≤ auth_out.val.length → (h.val - 1) * 16 ≤ q →
          ((sliceToList auth1).drop q).take 16 = ((sliceToList auth_out).drop q).take 16) ∧
        (capture = false → auth1 = auth_out))
    · intro ⟨ws1, auth1, str1, h⟩ ⟨hws1, hh_lo, hh_hi, hstr, hauth1_l, hodd, heven, hauth_prev, hauth_tail, hauth_nc⟩
      dsimp only at hws1 hh_lo hh_hi hstr hauth1_l hodd heven hauth_prev hauth_tail hauth_nc
      unfold BlincsHost.blincs.one_time.reduce_levels_in_place_loop.body
      by_cases hle : h ≤ levels
      · simp only [hle, ↓reduceIte]
        have hh_le : h.val ≤ levels.val := by scalar_tac
        have hpow_le : 2 ^ (levels.val + 1 - h.val) ≤ 2 ^ levels.val :=
          Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
        have hstr_le16384 : str1.val ≤ 16384 := by
          have := Nat.mul_le_mul_left roots_out.val.length hpow_le; omega
        step as ⟨np, hnp⟩
        have hnp_eq : np.val = roots_out.val.length * 2 ^ (levels.val - h.val) := by
          rw [hnp, hstr]
          have hsub : levels.val + 1 - h.val = (levels.val - h.val) + 1 := by omega
          rw [hsub, Nat.pow_succ, ← Nat.mul_assoc]; omega
        have hstr_2np : str1.val = 2 * np.val := by
          rw [hstr, hnp_eq]
          have hsub : levels.val + 1 - h.val = (levels.val - h.val) + 1 := by omega
          rw [hsub, Nat.pow_succ]; ring
        step as ⟨ish, hish⟩
        have hish_lt : ish.val < 64 := by omega
        step as ⟨u_base, hu_base⟩
        have hu_base_eq : u_base.val = start_root_idx.val * 2 ^ (levels.val - h.val) := by
          have hsh : start_root_idx.val <<< (levels.val - h.val) =
              start_root_idx.val * 2 ^ (levels.val - h.val) := Nat.shiftLeft_eq _ _
          have hmul_le : start_root_idx.val * 2 ^ (levels.val - h.val) < 2 ^ 64 := by
            have h1 : start_root_idx.val * 2 ^ (levels.val - h.val) ≤
                (start_root_idx.val + roots_out.val.length) * 2 ^ levels.val := by
              exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega))
            have h2 : 2 ^ ctx.full_hl.val ≤ 2 ^ 40 := Nat.pow_le_pow_right (by omega : 0 < 2) hctx.hl_le
            omega
          have h64 : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
          rw [hu_base, hish, hsh, h64, Nat.mod_eq_of_lt hmul_le]
        have hu_add_lt : u_base.val + np.val ≤ 2 ^ (ctx.full_hl.val - h.val) := by
          rw [hu_base_eq, hnp_eq, ← Nat.add_mul]
          have hsplit : 2 ^ ctx.full_hl.val = 2 ^ (ctx.full_hl.val - h.val) * 2 ^ h.val := by
            rw [← Nat.pow_add, show ctx.full_hl.val - h.val + h.val = ctx.full_hl.val by omega]
          have hsplit2 : 2 ^ levels.val = 2 ^ (levels.val - h.val) * 2 ^ h.val := by
            rw [← Nat.pow_add, show levels.val - h.val + h.val = levels.val by omega]
          have hpos_h : 0 < 2 ^ h.val := Nat.pow_pos (by decide)
          have hmul : (start_root_idx.val + roots_out.val.length) * 2 ^ (levels.val - h.val) * 2 ^ h.val ≤
              2 ^ (ctx.full_hl.val - h.val) * 2 ^ h.val := by
            rw [Nat.mul_assoc, ← hsplit2, ← hsplit]; exact hstart_bd
          exact Nat.le_of_mul_le_mul_right hmul hpos_h
        have hnp_pos : 0 < np.val := by
          have : 0 < 2 ^ (levels.val - h.val) := Nat.pow_pos (by decide)
          rw [hnp_eq]; exact Nat.mul_pos (by omega) this
        simp only [Std.lift, bind_ok]
        have hhu8 : (UScalar.cast .U8 h).val = h.val := by
          rw [UScalar.cast_val_eq]; have : UScalarTy.U8.numBits = 8 := rfl; rw [this]; omega
        have hq_bd : ctx.tree.val * 2 ^ ctx.full_hl.val + (2 ^ (ctx.full_hl.val - (UScalar.cast .U8 h).val) + u_base.val) < 2 ^ 46 := by
          rw [hhu8]
          have hpow2 : 2 ^ (ctx.full_hl.val - h.val) + 2 ^ (ctx.full_hl.val - h.val) = 2 ^ (ctx.full_hl.val - h.val + 1) := by
            rw [Nat.pow_succ]; omega
          have hle_hl : 2 ^ (ctx.full_hl.val - h.val + 1) ≤ 2 ^ ctx.full_hl.val :=
            Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
          have htb : ctx.tree.val * 2 ^ ctx.full_hl.val + 2 ^ ctx.full_hl.val ≤ 2 ^ 46 := by
            have := hctx.tree_bd; rw [Nat.succ_mul] at this; exact this
          omega
        step with rust_shape_t_ht_node_spec ctx.layer ctx.tree ctx.full_hl (UScalar.cast .U8 h) u_base
          hctx.layer_lt hctx.hl_le (by omega) (by omega) (by rw [hhu8]; omega) hq_bd
          as ⟨base_ctr, _, hbase_ctr⟩
        rw [hhu8] at hbase_ctr
        have hctr_bd : base_ctr.val + np.val ≤ 2 ^ 64 := by
          have hhl_le := hctx.hl_le
          have hlay := hctx.layer_lt
          have hq46 : ctx.tree.val * 2 ^ ctx.full_hl.val + (2 ^ (ctx.full_hl.val - h.val) + u_base.val) < 2 ^ 46 := by
            rwa [hhu8] at hq_bd
          rw [hbase_ctr]; unfold tHtNode hi6 lo40; dsimp only; omega
        step as ⟨i2, hi2⟩
        have hi2_lt_bits : i2.val < System.Platform.numBits := by omega
        step as ⟨i3, hi3⟩
        have hi3_val : i3.val = capture_target.val / 2 ^ i2.val := by
          simpa [Nat.shiftRight_eq_div_pow] using hi3
        have hsib_val : (i3 ^^^ 1#usize).val = i3.val ^^^ 1 := by
          have h1 : (1#usize).val = 1 := rfl
          have hx : (i3 ^^^ 1#usize).val = i3.val ^^^ (1#usize).val := by simp [UScalar.val_xor]
          rw [hx, h1]
        have hcap_sib : capture = true → (i3 ^^^ 1#usize).val < str1.val := by
          intro hcap
          have ht_lt := hcap_target hcap
          have hi3_lt : i3.val < str1.val := by
            rw [hi3_val, hstr]
            have hpow_mul : 2 ^ (levels.val + 1 - h.val) * 2 ^ i2.val = 2 ^ levels.val := by
              rw [← Nat.pow_add]; congr 1; omega
            have hpos_i2 : 0 < 2 ^ i2.val := Nat.pow_pos (by decide)
            exact (Nat.div_lt_iff_lt_mul hpos_i2).2 (by rw [Nat.mul_assoc, hpow_mul]; exact ht_lt)
          rw [hsib_val]
          exact host_xor_one_lt_even i3.val str1.val hi3_lt (by omega)
        unfold _root_.blincs_verify.shape.N
        step as ⟨auth_off, hauth_off⟩
        have hcap_auth_off : capture = true → auth_off.val + 16 ≤ auth1.val.length := by
          intro hcap; have := hcap_auth hcap; omega
        have hband : (h &&& 1#usize).val = h.val % 2 := by
          have h1 : (1#usize).val = 1 := rfl
          have ha : (h &&& 1#usize).val = h.val &&& (1#usize).val := by simp [UScalar.val_and]
          rw [ha, h1, Nat.and_one_is_mod]
        have hstep_branch :
            (if h &&& 1#usize = 1#usize then do
                let ((buf_a, buf_b, s), split_halves_back) ← BlincsHost.blincs.params.SigningWorkspace.split_halves ws1
                let s1 ← core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := str1 } buf_a
                let (s2, index_mut_back) ← core.slice.index.SliceIndexRangeToUsizeSlice.index_mut { «end» := np } buf_b
                let (s3, auth_out2) ←
                  BlincsHost.blincs.one_time.reduce_one_level ctx s1 s2 base_ctr capture (i3 ^^^ 1#usize) auth_off auth1
                ok (split_halves_back (buf_a, index_mut_back s3, s), auth_out2)
              else do
                let ((buf_a, buf_b, s), split_halves_back) ← BlincsHost.blincs.params.SigningWorkspace.split_halves ws1
                let s1 ← core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := str1 } buf_b
                let (s2, index_mut_back) ← core.slice.index.SliceIndexRangeToUsizeSlice.index_mut { «end» := np } buf_a
                let (s3, auth_out2) ←
                  BlincsHost.blincs.one_time.reduce_one_level ctx s1 s2 base_ctr capture (i3 ^^^ 1#usize) auth_off auth1
                ok (split_halves_back (index_mut_back s3, buf_b, s), auth_out2)) ⦃ p2 =>
              ∃ (hws2 : WorkspaceValid p2.1),
              p2.2.val.length = auth_out.val.length ∧
              (h.val % 2 = 1 → ∀ u (_hu : u < np.val),
                bytesToList (p2.1.nodes.val[16384 + u]'(by have := hws2.1; omega)) =
                  htNodeSpec skTree p ctx.layer.val ctx.tree.val ctx.full_hl.val h.val (u_base.val + u)) ∧
              (h.val % 2 = 0 → ∀ u (_hu : u < np.val),
                bytesToList (p2.1.nodes.val[u]'(by have := hws2.1; omega)) =
                  htNodeSpec skTree p ctx.layer.val ctx.tree.val ctx.full_hl.val h.val (u_base.val + u)) ∧
              (capture = true →
                ((sliceToList p2.2).drop (i2.val * 16)).take 16 =
                  htNodeSpec skTree p ctx.layer.val ctx.tree.val ctx.full_hl.val i2.val
                    (start_root_idx.val * 2 ^ (levels.val - i2.val) + ((capture_target.val / 2 ^ i2.val) ^^^ 1))) ∧
              (capture = true → ∀ q, q + 16 ≤ auth_out.val.length →
                (q + 16 ≤ i2.val * 16 ∨ (i2.val + 1) * 16 ≤ q) →
                ((sliceToList p2.2).drop q).take 16 = ((sliceToList auth1).drop q).take 16) ∧
              (capture = false → p2.2 = auth1) ⦄ := by
          by_cases hpar : h &&& 1#usize = 1#usize
          · simp only [hpar, ↓reduceIte]
            have hpar1 : h.val % 2 = 1 := by rw [← hband, hpar]; rfl
            step with host_split_halves_spec ws1 hws1 as ⟨buf_a, buf_b, s_ctrs, split_back, hba_eq, hbb_eq, _htc_eq, hba_l, hbb_l, htc_l, hsb⟩
            step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := str1 } buf_a
              (by simp [Slice.length]; omega) as ⟨s1, hs1_eq, hs1_len⟩
            step with core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := np } buf_b
              (by simp [Slice.length]; omega) as ⟨s2, iback, _hs2_eq, hs2_len, hiback⟩
            have hs1_l : s1.val.length = 2 * s2.val.length := by
              have h1 : s1.val.length = str1.val := by simpa [Slice.length] using hs1_len
              have h2 : s2.val.length = np.val := by simpa [Slice.length] using hs2_len
              omega
            have hs2_l : s2.val.length = np.val := by simpa [Slice.length] using hs2_len
            step with host_reduce_one_level_spec hCore ctx p hctx s1 s2 base_ctr capture (i3 ^^^ 1#usize) auth_off auth1
              hs1_l (by omega) (by omega) (fun hc => by have := hcap_sib hc; omega) hcap_auth_off
              as ⟨s3, auth2, hs3_l, hauth2_l, hs3_elem, hauth2_wr, hauth2_pres, hauth2_nc⟩
            have hsb_res := hsb buf_a (iback s3) s_ctrs hba_l
              (by rw [hiback s3, List.length_setSlice!, hbb_l]) htc_l
            have hs1_get : ∀ m (hm : m < str1.val),
                bytesToList (s1.val[m]'(by omega)) =
                  htNodeSpec skTree p ctx.layer.val ctx.tree.val ctx.full_hl.val (h.val - 1)
                    (start_root_idx.val * 2 ^ (levels.val + 1 - h.val) + m) := by
              intro m hm
              have hget1 : s1.val[m]'(by omega) = ws1.nodes.val[m]'(by have := hws1.1; omega) := by
                have ha : s1.val[m]'(by omega) = (List.slice 0 str1.val buf_a.val)[m]'(by rw [← hs1_eq]; omega) := by
                  simp [hs1_eq]
                rw [ha]; simp [List.slice, hba_eq, List.getElem_take]
              rw [hget1]; exact hodd hpar1 m hm
            refine ⟨hsb_res.2.2, by omega, ?_, fun h0 => by omega, ?_, ?_, hauth2_nc⟩
            · intro _ u hu
              have hget_dst : (split_back (buf_a, iback s3, s_ctrs)).nodes.val[16384 + u]'(by
                  have := hsb_res.2.2.1; omega) = s3.val[u]'(by omega) := by
                have h1 : (split_back (buf_a, iback s3, s_ctrs)).nodes.val[16384 + u]'(by
                    have := hsb_res.2.2.1; omega) =
                    (buf_a.val ++ (iback s3).val)[16384 + u]'(by rw [← hsb_res.1]; have := hsb_res.2.2.1; omega) := by
                  simp [hsb_res.1]
                rw [h1, List.getElem_append_right (by omega)]
                have hsub : 16384 + u - buf_a.val.length = u := by omega
                simp only [hsub, hiback s3]
                exact List.getElem_setSlice!_middle buf_b.val s3.val 0 u ⟨by omega, by omega, by omega⟩
              rw [hget_dst, hs3_elem u (by omega), hs1_get (2 * u) (by omega), hs1_get (2 * u + 1) (by omega),
                  hbase_ctr, tHtNode_add_offset ctx.layer.val ctx.tree.val ctx.full_hl.val h.val u_base.val u
                    hh_lo (by omega) hctx.hl_le (by omega)]
              have hev : start_root_idx.val * 2 ^ (levels.val + 1 - h.val) + 2 * u = 2 * (u_base.val + u) := by
                rw [hu_base_eq, show levels.val + 1 - h.val = (levels.val - h.val) + 1 by omega, Nat.pow_succ]; ring
              have hod : start_root_idx.val * 2 ^ (levels.val + 1 - h.val) + (2 * u + 1) = 2 * (u_base.val + u) + 1 := by
                omega
              rw [hev, hod, show h.val = (h.val - 1) + 1 by omega]
              simp [htNodeSpec, merkleNode, htNodeHash]
            · intro hcap
              have h1 := hauth2_wr hcap
              rw [hauth_off] at h1
              rw [h1, hs1_get (i3 ^^^ 1#usize).val (hcap_sib hcap)]
              simp only [hsib_val, hi3_val, hi2, show levels.val + 1 - h.val = levels.val - (h.val - 1) by omega]
            · intro hcap q hq hdisj
              exact hauth2_pres hcap q (by omega) (by omega)
          · simp only [hpar, ↓reduceIte]
            have hpar0 : h.val % 2 = 0 := by
              have : h.val % 2 ≠ 1 := fun h1 => hpar (UScalar.eq_of_val_eq (by rw [hband, h1]; rfl))
              omega
            step with host_split_halves_spec ws1 hws1 as ⟨buf_a, buf_b, s_ctrs, split_back, hba_eq, hbb_eq, _htc_eq, hba_l, hbb_l, htc_l, hsb⟩
            step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := str1 } buf_b
              (by simp [Slice.length]; omega) as ⟨s1, hs1_eq, hs1_len⟩
            step with core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := np } buf_a
              (by simp [Slice.length]; omega) as ⟨s2, iback, _hs2_eq, hs2_len, hiback⟩
            have hs1_l : s1.val.length = 2 * s2.val.length := by
              have h1 : s1.val.length = str1.val := by simpa [Slice.length] using hs1_len
              have h2 : s2.val.length = np.val := by simpa [Slice.length] using hs2_len
              omega
            have hs2_l : s2.val.length = np.val := by simpa [Slice.length] using hs2_len
            step with host_reduce_one_level_spec hCore ctx p hctx s1 s2 base_ctr capture (i3 ^^^ 1#usize) auth_off auth1
              hs1_l (by omega) (by omega) (fun hc => by have := hcap_sib hc; omega) hcap_auth_off
              as ⟨s3, auth2, hs3_l, hauth2_l, hs3_elem, hauth2_wr, hauth2_pres, hauth2_nc⟩
            have hsb_res := hsb (iback s3) buf_b s_ctrs
              (by rw [hiback s3, List.length_setSlice!, hba_l]) hbb_l htc_l
            have hs1_get : ∀ m (hm : m < str1.val),
                bytesToList (s1.val[m]'(by omega)) =
                  htNodeSpec skTree p ctx.layer.val ctx.tree.val ctx.full_hl.val (h.val - 1)
                    (start_root_idx.val * 2 ^ (levels.val + 1 - h.val) + m) := by
              intro m hm
              have hget1 : s1.val[m]'(by omega) = ws1.nodes.val[16384 + m]'(by have := hws1.1; omega) := by
                have ha : s1.val[m]'(by omega) = (List.slice 0 str1.val buf_b.val)[m]'(by rw [← hs1_eq]; omega) := by
                  simp [hs1_eq]
                rw [ha]; simp [List.slice, hbb_eq, List.getElem_drop]
              rw [hget1]; exact heven hpar0 m hm
            refine ⟨hsb_res.2.2, by omega, fun h1 => by omega, ?_, ?_, ?_, hauth2_nc⟩
            · intro _ u hu
              have hget_dst : (split_back (iback s3, buf_b, s_ctrs)).nodes.val[u]'(by
                  have := hsb_res.2.2.1; omega) = s3.val[u]'(by omega) := by
                have h1 : (split_back (iback s3, buf_b, s_ctrs)).nodes.val[u]'(by
                    have := hsb_res.2.2.1; omega) =
                    ((iback s3).val ++ buf_b.val)[u]'(by rw [← hsb_res.1]; have := hsb_res.2.2.1; omega) := by
                  simp [hsb_res.1]
                rw [h1, List.getElem_append_left (by rw [hiback s3, List.length_setSlice!, hba_l]; omega)]
                simp only [hiback s3]
                exact List.getElem_setSlice!_middle buf_a.val s3.val 0 u ⟨by omega, by omega, by omega⟩
              rw [hget_dst, hs3_elem u (by omega), hs1_get (2 * u) (by omega), hs1_get (2 * u + 1) (by omega),
                  hbase_ctr, tHtNode_add_offset ctx.layer.val ctx.tree.val ctx.full_hl.val h.val u_base.val u
                    hh_lo (by omega) hctx.hl_le (by omega)]
              have hev : start_root_idx.val * 2 ^ (levels.val + 1 - h.val) + 2 * u = 2 * (u_base.val + u) := by
                rw [hu_base_eq, show levels.val + 1 - h.val = (levels.val - h.val) + 1 by omega, Nat.pow_succ]; ring
              have hod : start_root_idx.val * 2 ^ (levels.val + 1 - h.val) + (2 * u + 1) = 2 * (u_base.val + u) + 1 := by
                omega
              rw [hev, hod, show h.val = (h.val - 1) + 1 by omega]
              simp [htNodeSpec, merkleNode, htNodeHash]
            · intro hcap
              have h1 := hauth2_wr hcap
              rw [hauth_off] at h1
              rw [h1, hs1_get (i3 ^^^ 1#usize).val (hcap_sib hcap)]
              simp only [hsib_val, hi3_val, hi2, show levels.val + 1 - h.val = levels.val - (h.val - 1) by omega]
            · intro hcap q hq hdisj
              exact hauth2_pres hcap q (by omega) (by omega)
        refine res_bind hstep_branch ?_
        rintro ⟨ws2, auth2⟩ ⟨hws2, hauth2_l, hdst_odd, hdst_even, hwr_auth, hpres_auth, hnc_auth⟩
        dsimp only at hws2 hauth2_l hdst_odd hdst_even hwr_auth hpres_auth hnc_auth
        step as ⟨h1, hh1⟩
        have hstr_next : np.val = roots_out.val.length * 2 ^ (levels.val + 1 - h1.val) := by
          rw [hnp_eq, hh1]; congr 2; omega
        refine ⟨⟨hws2, by omega, by omega, hstr_next, hauth2_l, ?_, ?_, ?_, ?_, fun hf => by rw [hnc_auth hf, hauth_nc hf]⟩,
          show levels.val + 1 - h1.val < levels.val + 1 - h.val by omega⟩
        · intro h1_odd u hu
          have h0 : h.val % 2 = 0 := by omega
          have h2 := hdst_even h0 u hu
          simpa [hh1, hu_base_eq, show levels.val + 1 - (h.val + 1) = levels.val - h.val by omega] using h2
        · intro h1_even u hu
          have h0 : h.val % 2 = 1 := by omega
          have h2 := hdst_odd h0 u hu
          simpa [hh1, hu_base_eq, show levels.val + 1 - (h.val + 1) = levels.val - h.val by omega] using h2
        · intro hcap lv hlv
          by_cases heq : lv = i2.val
          · rw [heq]; exact hwr_auth hcap
          · rw [hpres_auth hcap (lv * 16) (by have := hcap_auth hcap; omega) (by left; omega)]
            exact hauth_prev hcap lv (by omega)
        · intro hcap q hq hq_ge
          rw [hpres_auth hcap q hq (by right; omega)]
          exact hauth_tail hcap q hq (by omega)
      · simp only [hle, ↓reduceIte]
        have hh_eq : h.val = levels.val + 1 := by scalar_tac
        have hstr_fin : str1.val = roots_out.val.length := by
          rw [hstr, hh_eq]; simp
        apply wp_ok
        refine ⟨hws1, hauth1_l, hstr_fin, ?_, ?_, ?_, ?_, hauth_nc⟩
        · intro hlev_odd u hu
          have h2 := heven (by omega) u (by omega)
          simpa [hh_eq] using h2
        · intro hlev_even u hu
          have h2 := hodd (by omega) u (by omega)
          simpa [hh_eq] using h2
        · intro hcap lv hlv
          exact hauth_prev hcap lv (by omega)
        · intro hcap q hq hq_ge
          exact hauth_tail hcap q hq (by omega)
    · dsimp only
      refine ⟨hws, by scalar_tac, by scalar_tac, by rw [hstr0]; simp, rfl,
        fun _ u hu => by simpa [show (1#usize).val = 1 from rfl] using hleaves u (by omega),
        fun h => by have : (1#usize).val = 1 := rfl; omega,
        fun _ _ hlv => by have : (1#usize).val = 1 := rfl; omega,
        fun _ _ _ _ => rfl, fun _ => rfl⟩
  -- Finish outer `reduce_levels_in_place`
  unfold BlincsHost.blincs.one_time.reduce_levels_in_place
    BlincsHost.blincs.one_time.HOST_WOTS_TILE_H
  have hge1 : levels ≥ 1#usize := by scalar_tac
  have hle8 : levels ≤ 8#usize := by scalar_tac
  simp only [massert, hge1, hle8, ↓reduceIte, bind_ok]
  have hlev_lt_bits : levels.val < System.Platform.numBits := by omega
  step as ⟨stride0, hstr0⟩
  have hstr0_eq : stride0.val = roots_out.val.length * 2 ^ levels.val := by
    have hlen_val : (Slice.len roots_out).val = roots_out.val.length := by simp [Slice.len]
    have hsh : roots_out.val.length <<< levels.val = roots_out.val.length * 2 ^ levels.val :=
      Nat.shiftLeft_eq _ _
    have hsz : 2 ^ 32 ≤ Usize.size := by
      have := Nat.pow_le_pow_right (by omega : 0 < 2) hbits
      simpa [Usize.size, Usize.numBits] using this
    rw [hstr0, hlen_val, hsh, Nat.mod_eq_of_lt (by omega)]
  step with hloop stride0 hstr0_eq
    as ⟨ws1, auth1, str1, hws1, hauth1_l, hstr1_eq, hws1_odd, hws1_even, hauth1_wr, hauth1_tail, hauth1_nc⟩
  have hstr1_len : str1 = Slice.len roots_out := by
    apply UScalar.eq_of_val_eq; simpa [Slice.len] using hstr1_eq
  simp only [hstr1_len, ↓reduceIte, Std.lift, bind_ok]
  have hband : (levels &&& 1#usize).val = levels.val % 2 := by
    have h1 : (1#usize).val = 1 := rfl
    have ha : (levels &&& 1#usize).val = levels.val &&& (1#usize).val := by simp [UScalar.val_and]
    rw [ha, h1, Nat.and_one_is_mod]
  by_cases hpar : levels &&& 1#usize = 1#usize
  · simp only [hpar, ↓reduceIte]
    have hpar1 : levels.val % 2 = 1 := by rw [← hband, hpar]; rfl
    step with host_split_halves_spec ws1 hws1 as ⟨buf_a, buf_b, s_ctrs, split_back, _hba_eq, hbb_eq, _htc_eq, hba_l, hbb_l, htc_l, hsb⟩
    step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := Slice.len roots_out } buf_b
      (by simp [Slice.length, Slice.len]; omega) as ⟨s2, hs2_eq, hs2_len⟩
    have hs2_l : s2.val.length = roots_out.val.length := by simpa [Slice.length, Slice.len] using hs2_len
    step with core.slice.Slice.copy_from_slice.step_spec
      (Array.Insts.CoreMarkerCopy 16#usize core.marker.CopyU8) roots_out s2
      (by simp [Slice.length, hs2_l]) as ⟨roots_out1, hro1_eq⟩
    refine ⟨(hsb buf_a buf_b s_ctrs hba_l hbb_l htc_l).2.2, hauth1_l,
      by rw [hro1_eq]; exact hs2_l, ?_, hauth1_wr, hauth1_tail, hauth1_nc⟩
    intro u hu
    have hget : roots_out1.val[u]'(by rw [hro1_eq]; omega) = ws1.nodes.val[16384 + u]'(by have := hws1.1; omega) := by
      have h1 : roots_out1.val[u]'(by rw [hro1_eq]; omega) = (List.slice 0 (Slice.len roots_out).val buf_b.val)[u]'(by rw [← hs2_eq]; omega) := by
        simp [hro1_eq, hs2_eq]
      rw [h1]; simp [List.slice, hbb_eq, List.getElem_drop]
    rw [hget]; exact hws1_odd hpar1 u hu
  · simp only [hpar, ↓reduceIte]
    have hpar0 : levels.val % 2 = 0 := by
      have : levels.val % 2 ≠ 1 := fun h1 => hpar (UScalar.eq_of_val_eq (by rw [hband, h1]; rfl))
      omega
    step with host_split_halves_spec ws1 hws1 as ⟨buf_a, buf_b, s_ctrs, split_back, hba_eq, _hbb_eq, _htc_eq, hba_l, hbb_l, htc_l, hsb⟩
    step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := Slice.len roots_out } buf_a
      (by simp [Slice.length, Slice.len]; omega) as ⟨s2, hs2_eq, hs2_len⟩
    have hs2_l : s2.val.length = roots_out.val.length := by simpa [Slice.length, Slice.len] using hs2_len
    step with core.slice.Slice.copy_from_slice.step_spec
      (Array.Insts.CoreMarkerCopy 16#usize core.marker.CopyU8) roots_out s2
      (by simp [Slice.length, hs2_l]) as ⟨roots_out1, hro1_eq⟩
    refine ⟨(hsb buf_a buf_b s_ctrs hba_l hbb_l htc_l).2.2, hauth1_l,
      by rw [hro1_eq]; exact hs2_l, ?_, hauth1_wr, hauth1_tail, hauth1_nc⟩
    intro u hu
    have hget : roots_out1.val[u]'(by rw [hro1_eq]; omega) = ws1.nodes.val[u]'(by have := hws1.1; omega) := by
      have h1 : roots_out1.val[u]'(by rw [hro1_eq]; omega) = (List.slice 0 (Slice.len roots_out).val buf_a.val)[u]'(by rw [← hs2_eq]; omega) := by
        simp [hro1_eq, hs2_eq]
      rw [h1]; simp [List.slice, hba_eq, List.getElem_take]
    rw [hget]; exact hws1_even hpar0 u hu

/-- `one_time.fill_wots_fold_ctrs` populates `ctrs[l * per_leaf + q] = tWotsFold(layer, pos_start + l, fold_off + q)`
    for all `l < count, q < per_leaf`. -/
theorem host_fill_wots_fold_ctrs_spec
    (ctrs : Slice Std.U64) (layer : Std.U8) (pos_start : Std.U64)
    (count per_leaf : Std.Usize) (fold_off : Std.U8)
    (hlay : layer.val < 4)
    (hcount_le : count.val ≤ 256)
    (hpos_bd : pos_start.val + count.val ≤ 2 ^ 46)
    (halign : (fold_off.val = 0 ∧ per_leaf.val = 16) ∨
              (fold_off.val = 16 ∧ per_leaf.val = 4) ∨
              (fold_off.val = 20 ∧ per_leaf.val = 1))
    (hctrs_len : count.val * per_leaf.val ≤ ctrs.val.length) :
    BlincsHost.blincs.one_time.fill_wots_fold_ctrs ctrs layer pos_start count per_leaf fold_off ⦃ ctrs' =>
      ∃ (_hl : ctrs'.val.length = ctrs.val.length),
      ∀ l q (_hl : l < count.val) (_hq : q < per_leaf.val),
        (ctrs'.val[l * per_leaf.val + q]'(by
          have h1 : l * per_leaf.val + per_leaf.val = (l + 1) * per_leaf.val := by rw [Nat.succ_mul]
          have h2 : (l + 1) * per_leaf.val ≤ count.val * per_leaf.val := Nat.mul_le_mul_right _ (by omega)
          omega)).val = tWotsFold layer.val (pos_start.val + l) (fold_off.val + q) ⦄ := by
  have hpl_le16 : per_leaf.val ≤ 16 := by rcases halign with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hfo_le20 : fold_off.val ≤ 20 := by rcases halign with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hmax := host_usize_max_ge
  -- Inner loop over `q = 0..per_leaf`
  have hinner :
      ∀ (tc : Slice Std.U64) (l : Std.Usize) (base : Std.U64)
        (_htcl : tc.val.length = ctrs.val.length)
        (_hl_lt : l.val < count.val),
        base.val = tWotsFold layer.val (pos_start.val + l.val) fold_off.val →
        BlincsHost.blincs.one_time.fill_wots_fold_ctrs_loop0_loop0 tc per_leaf l base 0#usize ⦃ tc' =>
          ∃ (_hl : tc'.val.length = ctrs.val.length),
          (∀ idx (hidx : idx < l.val * per_leaf.val),
            tc'.val[idx]'(by
              have hm : l.val * per_leaf.val ≤ count.val * per_leaf.val := Nat.mul_le_mul_right _ (by omega)
              omega) = tc.val[idx]'(by
              have hm : l.val * per_leaf.val ≤ count.val * per_leaf.val := Nat.mul_le_mul_right _ (by omega)
              omega)) ∧
          (∀ q (_hq : q < per_leaf.val),
            (tc'.val[l.val * per_leaf.val + q]'(by
              have h1 : l.val * per_leaf.val + per_leaf.val = (l.val + 1) * per_leaf.val := by rw [Nat.succ_mul]
              have h2 : (l.val + 1) * per_leaf.val ≤ count.val * per_leaf.val := Nat.mul_le_mul_right _ (by omega)
              omega)).val = tWotsFold layer.val (pos_start.val + l.val) (fold_off.val + q)) ⦄ := by
    intro tc l base htcl hl_lt hbase
    unfold BlincsHost.blincs.one_time.fill_wots_fold_ctrs_loop0_loop0
    apply loop.spec
      (measure := fun st => per_leaf.val - st.2.val)
      (inv := fun st =>
        let cur := st.1
        let q := st.2
        ∃ (_hq : q.val ≤ per_leaf.val) (_hl : cur.val.length = ctrs.val.length),
        (∀ idx (hidx : idx < l.val * per_leaf.val),
          cur.val[idx]'(by
            have hm : l.val * per_leaf.val ≤ count.val * per_leaf.val := Nat.mul_le_mul_right _ (by omega)
            omega) = tc.val[idx]'(by
            have hm : l.val * per_leaf.val ≤ count.val * per_leaf.val := Nat.mul_le_mul_right _ (by omega)
            omega)) ∧
        (∀ m (_hm : m < q.val),
          (cur.val[l.val * per_leaf.val + m]'(by
            have h1 : l.val * per_leaf.val + per_leaf.val = (l.val + 1) * per_leaf.val := by rw [Nat.succ_mul]
            have h2 : (l.val + 1) * per_leaf.val ≤ count.val * per_leaf.val := Nat.mul_le_mul_right _ (by omega)
            omega)).val = tWotsFold layer.val (pos_start.val + l.val) (fold_off.val + m)))
    · intro ⟨cur, q⟩ ⟨hq_le, hcl, hprev, hwr⟩
      dsimp only at hq_le hcl hprev hwr
      unfold BlincsHost.blincs.one_time.fill_wots_fold_ctrs_loop0_loop0.body
      by_cases hlt : q < per_leaf
      · simp only [hlt, ↓reduceIte, Std.lift, bind_ok]
        have hq_lt : q.val < per_leaf.val := by scalar_tac
        have hq64 : (UScalar.cast .U64 q).val = q.val := by
          rw [UScalar.cast_val_eq]; have : UScalarTy.U64.numBits = 64 := rfl; rw [this]; omega
        have hl_mul_le : l.val * per_leaf.val + per_leaf.val ≤ count.val * per_leaf.val := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
        have hprod_le : l.val * per_leaf.val ≤ 256 * 16 := Nat.mul_le_mul (by omega) hpl_le16
        step as ⟨i1, hi1⟩
        step as ⟨i2, hi2⟩
        step as ⟨s, hs⟩
        step as ⟨q1, hq1⟩
        have hs_val : s.val = cur.val.set i2.val (base ||| UScalar.cast .U64 q) := by
          rw [hs]; simp [Slice.set, Slice.setAtNat]
        have hsl : s.val.length = ctrs.val.length := by rw [hs_val, List.length_set, hcl]
        have hor_val : (base ||| UScalar.cast .U64 q).val = tWotsFold layer.val (pos_start.val + l.val) (fold_off.val + q.val) := by
          have ho : (base ||| UScalar.cast .U64 q).val = base.val ||| (UScalar.cast .U64 q).val := by
            simp [UScalar.val_or]
          rw [ho, hbase, hq64]
          apply tWotsFold_or_eq
          rcases halign with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; exact ⟨h1, by omega⟩
          · right; left; exact ⟨h1, by omega⟩
          · right; right; exact ⟨h1, by omega⟩
        refine ⟨⟨by omega, hsl, ?_, ?_⟩, show per_leaf.val - q1.val < per_leaf.val - q.val by omega⟩
        · intro idx hidx
          have h1 : s.val[idx]'(by omega) = (cur.val.set i2.val (base ||| UScalar.cast .U64 q))[idx]'(by rw [List.length_set]; omega) := by
            simp [hs_val]
          rw [h1, List.getElem_set_ne (by omega)]
          exact hprev idx hidx
        · intro m hm
          have h1 : s.val[l.val * per_leaf.val + m]'(by omega) =
              (cur.val.set i2.val (base ||| UScalar.cast .U64 q))[l.val * per_leaf.val + m]'(by rw [List.length_set]; omega) := by
            simp [hs_val]
          rw [h1]
          by_cases heq : m = q.val
          · have hi2_eq : i2.val = l.val * per_leaf.val + m := by omega
            simp only [hi2_eq, List.getElem_set_self, heq, hor_val]
          · rw [List.getElem_set_ne (by omega)]
            exact hwr m (by omega)
      · simp only [hlt, ↓reduceIte]
        have hq_eq : q.val = per_leaf.val := by scalar_tac
        apply wp_ok
        exact ⟨hcl, hprev, fun m hm => hwr m (by omega)⟩
    · dsimp only
      exact ⟨by scalar_tac, htcl, fun _ _ => rfl, fun _ hm => by have : (0#usize).val = 0 := rfl; omega⟩
  -- Outer loop over `l = 0..count`
  unfold BlincsHost.blincs.one_time.fill_wots_fold_ctrs BlincsHost.blincs.one_time.fill_wots_fold_ctrs_loop0
  apply loop.spec
    (measure := fun st => count.val - st.2.val)
    (inv := fun st =>
      let tc := st.1
      let l := st.2
      ∃ (_hl_le : l.val ≤ count.val) (_htcl : tc.val.length = ctrs.val.length),
      ∀ li q (_hli : li < l.val) (_hq : q < per_leaf.val),
        (tc.val[li * per_leaf.val + q]'(by
          have h1 : li * per_leaf.val + per_leaf.val = (li + 1) * per_leaf.val := by rw [Nat.succ_mul]
          have h2 : (li + 1) * per_leaf.val ≤ count.val * per_leaf.val := Nat.mul_le_mul_right _ (by omega)
          omega)).val = tWotsFold layer.val (pos_start.val + li) (fold_off.val + q))
  · intro ⟨tc, l⟩ ⟨hl_le, htcl, hprev⟩
    dsimp only at hl_le htcl hprev
    unfold BlincsHost.blincs.one_time.fill_wots_fold_ctrs_loop0.body
    by_cases hlt : l < count
    · simp only [hlt, ↓reduceIte, Std.lift, bind_ok]
      have hl_lt : l.val < count.val := by scalar_tac
      have hl64 : (UScalar.cast .U64 l).val = l.val := by
        rw [UScalar.cast_val_eq]; have : UScalarTy.U64.numBits = 64 := rfl; rw [this]; omega
      step as ⟨i1, hi1⟩
      step with rust_shape_t_wots_fold_spec layer i1 fold_off hlay (by omega) (by omega)
        as ⟨base, _, hbase⟩
      step with hinner tc l base htcl hl_lt (by rw [hbase, hi1, hl64])
        as ⟨tc1, htcl1, hkeep, hnew⟩
      step as ⟨l1, hl1⟩
      refine ⟨⟨by omega, htcl1, ?_⟩, show count.val - l1.val < count.val - l.val by omega⟩
      intro li q hli hq
      by_cases heq : li = l.val
      · simp only [heq]; exact hnew q hq
      · have hidx_lt : li * per_leaf.val + q < l.val * per_leaf.val := by
          have h1 : li * per_leaf.val + per_leaf.val = (li + 1) * per_leaf.val := by rw [Nat.succ_mul]
          have h2 : (li + 1) * per_leaf.val ≤ l.val * per_leaf.val := Nat.mul_le_mul_right _ (by omega)
          omega
        rw [hkeep (li * per_leaf.val + q) hidx_lt]
        exact hprev li q (by omega) hq
    · simp only [hlt, ↓reduceIte]
      have hl_eq : l.val = count.val := by scalar_tac
      apply wp_ok
      exact ⟨htcl, fun li q hli hq => hprev li q (by omega) hq⟩
  · dsimp only
    exact ⟨by scalar_tac, rfl, fun _ _ hli _ => by have : (0#usize).val = 0 := rfl; omega⟩

/-- `one_time.wots_advance_and_capture` advances all 64 chains of one WOTS leaf from step `0` to
    step `4` (`cur'[c] = wotsChainWalk(..., 0, 4)`) while capturing each signature element
    `sig_out'[c*16..+16] = wotsSignElemSpec(skTree, p, layer, pos, digest, c)` at step `4 - v[c]`. -/
theorem host_wots_advance_and_capture_spec [host : Blake3CoreHost] (hCore : Blake3CoreHostSound)
    (pub_oc : _root_.blake3_servil_core.throughput.Compressor) (skTree p : List UInt8)
    (hpub : hCore.sign.verify.CompSpec pub_oc (.keyed p))
    (layer : Std.U8) (pos : Std.U64) (digest : Array Std.U8 16#usize)
    (cur : Slice (Array Std.U8 16#usize)) (sig_out : Slice Std.U8)
    (hlay : layer.val < 4) (hpos : pos.val < 2 ^ 46)
    (hcur_len : cur.val.length = 64) (hsig_len : sig_out.val.length = 1024)
    (hcur_init : ∀ c (hc : c < 64),
      bytesToList (cur.val[c]'(by omega)) = wotsStartSpec skTree layer.val pos.val c) :
    BlincsHost.blincs.one_time.wots_advance_and_capture pub_oc layer pos digest cur sig_out ⦃ res =>
      ∃ (_hcur' : res.1.val.length = 64) (_hsig' : res.2.val.length = 1024),
      (∀ c (hc : c < 64),
        bytesToList (res.1.val[c]'(by omega)) =
          wotsChainWalk p layer.val pos.val c (wotsStartSpec skTree layer.val pos.val c) 0 4) ∧
      (∀ c (_hc : c < 64),
        ((sliceToList res.2).drop (c * 16)).take 16 =
          wotsSignElemSpec skTree p layer.val pos.val (bytesToList digest) c) ⦄ := by
  have hmax := host_usize_max_ge
  -- Helper for capture loop0 (captures chains with `v[c] = 4`, i.e., `4 - v[c] = 0`)
  have hcap0 :
      ∀ (v : Array Std.U8 64#usize),
        (∀ c (hc : c < 64), (v.val[c]'(by rw [v.property]; exact hc)).val = wotsDigitsSpec (bytesToList digest) c) →
        BlincsHost.blincs.one_time.wots_advance_and_capture_loop0 64#usize cur sig_out v 0#usize ⦃ sig1 =>
          sig1.val.length = 1024 ∧
          ∀ c (hc : c < 64), wotsDigitsSpec (bytesToList digest) c = 4 →
            ((sliceToList sig1).drop (c * 16)).take 16 =
              wotsSignElemSpec skTree p layer.val pos.val (bytesToList digest) c ⦄ := by
    intro v hv
    unfold BlincsHost.blincs.one_time.wots_advance_and_capture_loop0
    apply loop.spec
      (measure := fun st => 64 - st.2.val)
      (inv := fun st =>
        st.2.val ≤ 64 ∧
        st.1.val.length = 1024 ∧
        ∀ c (hc : c < st.2.val), wotsDigitsSpec (bytesToList digest) c = 4 →
          ((sliceToList st.1).drop (c * 16)).take 16 =
            wotsSignElemSpec skTree p layer.val pos.val (bytesToList digest) c)
    · intro ⟨s_out, c0⟩ ⟨hc0_le, hsl, hprev⟩
      dsimp only at hc0_le hsl hprev
      unfold BlincsHost.blincs.one_time.wots_advance_and_capture_loop0.body
      by_cases hlt : c0 < 64#usize
      · simp only [hlt, ↓reduceIte]
        have hc0_lt : c0.val < 64 := by scalar_tac
        step as ⟨i1, hi1⟩
        have hbr :
            (if i1 = 4#u8 then do
                let i3 ← c0 * _root_.blincs_verify.shape.N
                let i4 ← c0 + 1#usize
                let i5 ← i4 * _root_.blincs_verify.shape.N
                let (s, index_mut_back) ←
                  core.slice.index.SliceIndexRangeUsizeSlice.index_mut
                    { start := i3, «end» := i5 } s_out
                let a ← Slice.index_usize cur c0
                let s1 ← lift (Array.to_slice a)
                let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
                ok (index_mut_back s2)
              else ok s_out) ⦃ s_out1 =>
              s_out1.val.length = 1024 ∧
              (wotsDigitsSpec (bytesToList digest) c0.val = 4 →
                ((sliceToList s_out1).drop (c0.val * 16)).take 16 =
                  wotsSignElemSpec skTree p layer.val pos.val (bytesToList digest) c0.val) ∧
              (∀ c, c < c0.val →
                ((sliceToList s_out1).drop (c * 16)).take 16 = ((sliceToList s_out).drop (c * 16)).take 16) ⦄ := by
          by_cases heq4 : i1 = 4#u8
          · simp only [heq4, ↓reduceIte]
            unfold _root_.blincs_verify.shape.N
            step as ⟨i3, hi3⟩
            step as ⟨i4, hi4⟩
            step as ⟨i5, hi5⟩
            step as ⟨s, iback, _hs_eq, hs_len, hiback⟩
            step as ⟨a, ha_eq⟩
            simp only [Std.lift, bind_ok]
            have hs_l : s.val.length = 16 := by have : s.val.length = i5.val - i3.val := hs_len; omega
            step as ⟨s2, hs2_eq⟩
            have hs1_val : (iback s2).val = s_out.val.setSlice! i3.val a.val := by
              rw [hiback s2, hs2_eq]; simp [Slice.setSlice!]
            have hc := slice_take16_of_setSlice16 s_out (iback s2) a i3.val (by omega) hs1_val
            refine ⟨by omega, ?_, fun c hlt_c => hc.2.2 (c * 16) (by omega) (by left; omega)⟩
            intro hdig4
            rw [← hi3, hc.2.1, ha_eq, hcur_init c0.val hc0_lt]
            simp [wotsSignElemSpec, hdig4, wotsChainWalk]
          · simp only [heq4, ↓reduceIte]
            apply wp_ok
            refine ⟨hsl, ?_, fun _ _ => rfl⟩
            intro hdig4
            exfalso; apply heq4; apply UScalar.eq_of_val_eq
            rw [hi1, hv c0.val hc0_lt, hdig4]; rfl
        refine res_bind hbr ?_
        intro s_out1 ⟨hsl1, hwr_c0, hpres_c0⟩
        step as ⟨c01, hc01⟩
        refine ⟨by omega, hsl1, ?_, show 64 - c01.val < 64 - c0.val by omega⟩
        intro c hc hdig4
        by_cases heq : c = c0.val
        · rw [heq]; exact hwr_c0 (heq ▸ hdig4)
        · rw [hpres_c0 c (by omega)]; exact hprev c (by omega) hdig4
      · simp only [hlt, ↓reduceIte]
        have hc0_64 : c0.val = 64 := by scalar_tac
        apply wp_ok
        exact ⟨hsl, fun c hc hdig4 => hprev c (by omega) hdig4⟩
    · dsimp only
      exact ⟨by scalar_tac, hsig_len, fun _ hc _ => by have : (0#usize).val = 0 := rfl; omega⟩
  -- Helper for capture loop1_loop0 (captures chains with `4 - v[c] = done_steps`)
  have hcap_step :
      ∀ (v : Array Std.U8 64#usize) (cur_s : Slice (Array Std.U8 16#usize)) (s_out : Slice Std.U8) (done_steps : Std.U8),
        (∀ c (hc : c < 64), (v.val[c]'(by rw [v.property]; exact hc)).val = wotsDigitsSpec (bytesToList digest) c) →
        (_hcs_l : cur_s.val.length = 64) → s_out.val.length = 1024 →
        1 ≤ done_steps.val → done_steps.val ≤ 4 →
        (∀ c (hc : c < 64),
          bytesToList (cur_s.val[c]'(by omega)) =
            wotsChainWalk p layer.val pos.val c (wotsStartSpec skTree layer.val pos.val c) 0 done_steps.val) →
        BlincsHost.blincs.one_time.wots_advance_and_capture_loop1_loop0 64#usize cur_s s_out v done_steps 0#usize ⦃ s_out' =>
          s_out'.val.length = 1024 ∧
          (∀ c (hc : c < 64), 4 - wotsDigitsSpec (bytesToList digest) c = done_steps.val →
            ((sliceToList s_out').drop (c * 16)).take 16 =
              wotsSignElemSpec skTree p layer.val pos.val (bytesToList digest) c) ∧
          (∀ c (hc : c < 64), 4 - wotsDigitsSpec (bytesToList digest) c ≠ done_steps.val →
            ((sliceToList s_out').drop (c * 16)).take 16 = ((sliceToList s_out).drop (c * 16)).take 16) ⦄ := by
    intro v cur_s s_out done_steps hv hcs_l hso_l hds_lo hds_hi hcs_val
    unfold BlincsHost.blincs.one_time.wots_advance_and_capture_loop1_loop0
    apply loop.spec
      (measure := fun st => 64 - st.2.val)
      (inv := fun st =>
        st.2.val ≤ 64 ∧
        st.1.val.length = 1024 ∧
        (∀ c (hc : c < st.2.val), 4 - wotsDigitsSpec (bytesToList digest) c = done_steps.val →
          ((sliceToList st.1).drop (c * 16)).take 16 =
            wotsSignElemSpec skTree p layer.val pos.val (bytesToList digest) c) ∧
        (∀ c (hc : c < 64), (c ≥ st.2.val ∨ 4 - wotsDigitsSpec (bytesToList digest) c ≠ done_steps.val) →
          ((sliceToList st.1).drop (c * 16)).take 16 = ((sliceToList s_out).drop (c * 16)).take 16))
    · intro ⟨so, c⟩ ⟨hc_le, hsol, hprev, hpres⟩
      dsimp only at hc_le hsol hprev hpres
      unfold BlincsHost.blincs.one_time.wots_advance_and_capture_loop1_loop0.body
      by_cases hlt : c < 64#usize
      · simp only [hlt, ↓reduceIte]
        have hc_lt : c.val < 64 := by scalar_tac
        step as ⟨i1, hi1⟩
        have hi1_le4 : i1.val ≤ 4 := by
          rw [hi1, hv c.val hc_lt]; exact wotsDigitsSpec_le_four (bytesToList digest) c.val
        step as ⟨i2, hi2⟩
        have hbr :
            (if i2 = done_steps then do
                let i4 ← c * _root_.blincs_verify.shape.N
                let i5 ← c + 1#usize
                let i6 ← i5 * _root_.blincs_verify.shape.N
                let (s, index_mut_back) ←
                  core.slice.index.SliceIndexRangeUsizeSlice.index_mut
                    { start := i4, «end» := i6 } so
                let a ← Slice.index_usize cur_s c
                let s1 ← lift (Array.to_slice a)
                let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
                ok (index_mut_back s2)
              else ok so) ⦃ so1 =>
              so1.val.length = 1024 ∧
              (4 - wotsDigitsSpec (bytesToList digest) c.val = done_steps.val →
                ((sliceToList so1).drop (c.val * 16)).take 16 =
                  wotsSignElemSpec skTree p layer.val pos.val (bytesToList digest) c.val) ∧
              (∀ c', c' < 64 → (c' ≠ c.val ∨ 4 - wotsDigitsSpec (bytesToList digest) c.val ≠ done_steps.val) →
                ((sliceToList so1).drop (c' * 16)).take 16 = ((sliceToList so).drop (c' * 16)).take 16) ⦄ := by
          by_cases heqd : i2 = done_steps
          · simp only [heqd, ↓reduceIte]
            unfold _root_.blincs_verify.shape.N
            step as ⟨i4, hi4⟩
            step as ⟨i5, hi5⟩
            step as ⟨i6, hi6⟩
            step as ⟨s, iback, _hs_eq, hs_len, hiback⟩
            step as ⟨a, ha_eq⟩
            simp only [Std.lift, bind_ok]
            have hs_l : s.val.length = 16 := by have : s.val.length = i6.val - i4.val := hs_len; omega
            step as ⟨s2, hs2_eq⟩
            have hso1_val : (iback s2).val = so.val.setSlice! i4.val a.val := by
              rw [hiback s2, hs2_eq]; simp [Slice.setSlice!]
            have hc := slice_take16_of_setSlice16 so (iback s2) a i4.val (by omega) hso1_val
            have hdig_eq : 4 - wotsDigitsSpec (bytesToList digest) c.val = done_steps.val := by
              rw [← hv c.val hc_lt, ← hi1, ← hi2, heqd]
            refine ⟨by omega, ?_, ?_⟩
            · intro _
              rw [← hi4, hc.2.1, ha_eq, hcs_val c.val hc_lt]
              unfold wotsSignElemSpec; rw [hdig_eq]
            · intro c' hc' hcond
              rcases hcond with hne | hne_d
              · exact hc.2.2 (c' * 16) (by omega) (by omega)
              · exact absurd hdig_eq hne_d
          · simp only [heqd, ↓reduceIte]
            apply wp_ok
            refine ⟨hsol, ?_, fun _ _ _ => rfl⟩
            intro hdig_eq
            exfalso; apply heqd; apply UScalar.eq_of_val_eq
            rw [hi2, hi1, hv c.val hc_lt, hdig_eq]
        refine res_bind hbr ?_
        intro so1 ⟨hsol1, hwr_c, hpres_c⟩
        step as ⟨c1, hc1⟩
        refine ⟨by omega, hsol1, ?_, ?_, show 64 - c1.val < 64 - c.val by omega⟩
        · intro c' hc' hdig
          by_cases heq : c' = c.val
          · rw [heq]; exact hwr_c (heq ▸ hdig)
          · rw [hpres_c c' (by omega) (Or.inl heq)]; exact hprev c' (by omega) hdig
        · intro c' hc' hcond
          by_cases heq : c' = c.val
          · rcases hcond with hge | hne_d
            · omega
            · rw [hpres_c c' hc' (Or.inr (heq ▸ hne_d)), hpres c' hc' (Or.inr hne_d)]
          · rw [hpres_c c' hc' (Or.inl heq)]
            rcases hcond with hge | hne_d
            · exact hpres c' hc' (Or.inl (by omega))
            · exact hpres c' hc' (Or.inr hne_d)
      · simp only [hlt, ↓reduceIte]
        have hc_64 : c.val = 64 := by scalar_tac
        apply wp_ok
        exact ⟨hsol, fun c hc hd => hprev c (by omega) hd, fun c hc hne => hpres c hc (Or.inr hne)⟩
    · dsimp only
      exact ⟨by scalar_tac, hso_l, fun _ hc _ => by have : (0#usize).val = 0 := rfl; omega, fun _ _ _ => rfl⟩
  -- Main body + outer 4-step chain loop
  unfold BlincsHost.blincs.one_time.wots_advance_and_capture
    BlincsHost.blincs.blincs_verify.shape.WOTS_LEN _root_.blincs_verify.shape.WOTS_LEN
  have hcur_eq64 : Slice.len cur = 64#usize := by
    apply UScalar.eq_of_val_eq; simpa [Slice.len] using hcur_len
  rw [hcur_eq64]
  simp only [massert, ↓reduceIte, bind_ok]
  step with host_wots_layer_len_eq as ⟨i_wll, hi_wll⟩
  have hsig_eq1024 : Slice.len sig_out = 1024#usize := by
    apply UScalar.eq_of_val_eq; simpa [Slice.len] using hsig_len
  rw [hi_wll, hsig_eq1024]
  simp only [↓reduceIte, bind_ok]
  unfold BlincsHost.blincs.blincs_verify.coding.wots_mt_unrank
  step with BlincsSignerProof.rust_wots_mt_unrank_spec digest as ⟨v, hv⟩
  step with hcap0 v hv as ⟨sig1, hsig1_l, hsig1_4⟩
  unfold BlincsHost.blincs.one_time.wots_advance_and_capture_loop1
  apply loop.spec
    (measure := fun st => 4 - st.2.2.2.val)
    (inv := fun st =>
      let cur_s := st.1
      let so := st.2.1
      let stp := st.2.2.2
      ∃ (_hstp : stp.val ≤ 4) (_hcs_l : cur_s.val.length = 64),
      so.val.length = 1024 ∧
      (∀ c (hc : c < 64),
        bytesToList (cur_s.val[c]'(by omega)) =
          wotsChainWalk p layer.val pos.val c (wotsStartSpec skTree layer.val pos.val c) 0 stp.val) ∧
      (∀ c (hc : c < 64), 4 - wotsDigitsSpec (bytesToList digest) c ≤ stp.val →
        ((sliceToList so).drop (c * 16)).take 16 =
          wotsSignElemSpec skTree p layer.val pos.val (bytesToList digest) c))
  · intro ⟨cur_s, so, step_tmp, stp⟩ ⟨hstp_le, hcs_l, hso_l, hcs_val, hso_prev⟩
    dsimp only at hstp_le hcs_l hso_l hcs_val hso_prev
    unfold BlincsHost.blincs.one_time.wots_advance_and_capture_loop1.body
      BlincsHost.blincs.blincs_verify.shape.WOTS_STEPS
    by_cases hlt4 : stp < 4#u8
    · simp only [hlt4, ↓reduceIte]
      have hstp_lt : stp.val < 4 := by scalar_tac
      step with rust_shape_t_wots_chain_spec layer pos 0#u8 stp hlay hpos (by decide) hstp_lt
        as ⟨ctr0, _, hctr0⟩
      simp only [Std.lift, bind_ok]
      change (do
        let s1 ← BlincsHost.blincs.blake3_servil_core.throughput.Compressor.compress_chains_16_strided_trunc16
          pub_oc cur_s ctr0 4#u32 1#u32 step_tmp.to_slice_mut.1
        let cur1 ← core.slice.Slice.copy_from_slice (Array.Insts.CoreMarkerCopy 16#usize core.marker.CopyU8)
          cur_s (step_tmp.to_slice_mut.2 s1).to_slice
        let done_steps ← stp + 1#u8
        let sig_out1 ← BlincsHost.blincs.one_time.wots_advance_and_capture_loop1_loop0 64#usize cur1 so v done_steps 0#usize
        let step1 ← stp + 1#u8
        ok (cont (cur1, sig_out1, step_tmp.to_slice_mut.2 s1, step1))) ⦃ _ ⦄
      have hctr_bd : ∀ k, k < cur_s.val.length → ctr0.val + k * (4#u32).val + (1#u32).val ≤ 2 ^ 64 := by
        intro k hk
        have h4 : (4#u32).val = 4 := rfl
        have h1 : (1#u32).val = 1 := rfl
        rw [hctr0, h4, h1]; unfold tWotsChain hi6 lo40; omega
      step with hCore.sign.compressor_compress_chains_16_strided_trunc16_keyed
        pub_oc p cur_s ctr0 4#u32 1#u32 step_tmp.to_slice_mut.1 hpub
        (by simp [Array.to_slice_mut, hcs_l]) hctr_bd as ⟨s1, hs1_l, hs1_elem⟩
      have htmp1_val : (step_tmp.to_slice_mut.2 s1).val = s1.val := by
        simp only [Array.to_slice_mut]
        exact Array.from_slice_val _ s1 (by rw [hs1_l, hcs_l]; rfl)
      step with core.slice.Slice.copy_from_slice.step_spec
        (Array.Insts.CoreMarkerCopy 16#usize core.marker.CopyU8) cur_s (step_tmp.to_slice_mut.2 s1).to_slice
        (by simp [Slice.length, hcs_l, Array.to_slice, htmp1_val, hs1_l]) as ⟨cur1, hcur1_eq⟩
      have hcur1_l : cur1.val.length = 64 := by rw [hcur1_eq]; simp [Array.to_slice, htmp1_val, hs1_l, hcs_l]
      step as ⟨done_steps, hds⟩
      have hcur1_val : ∀ c (hc : c < 64),
          bytesToList (cur1.val[c]'(by omega)) =
            wotsChainWalk p layer.val pos.val c (wotsStartSpec skTree layer.val pos.val c) 0 done_steps.val := by
        intro c hc
        have hget : cur1.val[c]'(by omega) = s1.val[c]'(by omega) := by
          simp [hcur1_eq, Array.to_slice, htmp1_val]
        rw [hget, hs1_elem c (by omega), hcs_val c hc, hctr0, tWotsChain_single_leaf, hds]
        have h1 : chainIter16 p
            (wotsChainWalk p layer.val pos.val c (wotsStartSpec skTree layer.val pos.val c) 0 stp.val)
            (tWotsChain layer.val pos.val c stp.val) 1 =
            wotsChainWalk p layer.val pos.val c
              (wotsChainWalk p layer.val pos.val c (wotsStartSpec skTree layer.val pos.val c) 0 stp.val)
              stp.val 1 := by
          simp [chainIter16, wotsChainWalk]
        rw [h1]
        have h2 := wotsChainWalk_add p layer.val pos.val c (wotsStartSpec skTree layer.val pos.val c) 0 stp.val 1
        simpa [Nat.zero_add] using h2
      step with hcap_step v cur1 so done_steps hv hcur1_l hso_l (by omega) (by omega) hcur1_val
        as ⟨so1, hso1_l, hso1_wr, hso1_pres⟩
      step as ⟨stp1, hstp1⟩
      refine ⟨⟨by omega, hcur1_l, hso1_l, fun c hc => by rw [hstp1, ← hds]; exact hcur1_val c hc, ?_⟩,
        show 4 - stp1.val < 4 - stp.val by omega⟩
      intro c hc hle_s
      by_cases heq : 4 - wotsDigitsSpec (bytesToList digest) c = done_steps.val
      · exact hso1_wr c hc heq
      · rw [hso1_pres c hc heq]
        exact hso_prev c hc (by omega)
    · simp only [hlt4, ↓reduceIte]
      have hstp4 : stp.val = 4 := by scalar_tac
      apply wp_ok
      refine ⟨hcs_l, hso_l, fun c hc => by rw [← hstp4]; exact hcs_val c hc, fun c hc => ?_⟩
      exact hso_prev c hc (by omega)
  · dsimp only
    refine ⟨by scalar_tac, hcur_len, hsig1_l,
      fun c hc => by rw [show (0#u8).val = 0 from rfl]; simpa [wotsChainWalk] using hcur_init c hc,
      fun c hc hle0 => ?_⟩
    have h4 : wotsDigitsSpec (bytesToList digest) c = 4 := by
      have := wotsDigitsSpec_le_four (bytesToList digest) c
      have : (0#u8).val = 0 := rfl; omega
    exact hsig1_4 c hc h4

/-- Reusable helper for one `QuadFold64` compression dispatch (`blocks[0..tot] -> dst[0..tot]`),
    parameterized by result wrapper `wrap`. -/
private theorem host_quadfold_dispatch_spec [host : Blake3CoreHost] (hCore : Blake3CoreHostSound)
    {α : Type _} (wrap : Slice (Array Std.U8 16#usize) → α)
    (ctx : BlincsHost.blincs.one_time.TreeCtx) (p : List UInt8)
    (hctx : TreeCtxValid hCore ctx p)
    (blocks : Slice (Array Std.U8 64#usize))
    (dst : Slice (Array Std.U8 16#usize)) (ctrs : Slice Std.U64) (tot : Std.Usize)
    (hbl : blocks.val.length = tot.val)
    (hdst_ge : tot.val ≤ dst.val.length) (hctrs_ge : tot.val ≤ ctrs.val.length)
    (f : Nat → List UInt8) (g : Nat → Nat)
    (hbe : ∀ k (_hk : k < tot.val),
      bytesToList (blocks.val[k]'(by omega)) =
        f (4 * k) ++ f (4 * k + 1) ++ f (4 * k + 2) ++ f (4 * k + 3))
    (hg : ∀ k (_hk : k < tot.val), (ctrs.val[k]'(by omega)).val = g k) :
    (if tot ≥ 64#usize then do
        let sc ← core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := tot } ctrs
        let (sd, iback) ← core.slice.index.SliceIndexRangeToUsizeSlice.index_mut { «end» := tot } dst
        let s_out ← BlincsHost.blincs.blake3_servil_core.throughput.Compressor.compress_many_at_trunc16
          ctx.pub_bulk blocks sc sd
        ok (wrap (iback s_out))
      else do
        let sc ← core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := tot } ctrs
        let (sd, iback) ← core.slice.index.SliceIndexRangeToUsizeSlice.index_mut { «end» := tot } dst
        let s_out ← BlincsHost.blincs.blake3_servil_core.throughput.Compressor.compress_many_at_trunc16
          ctx.pub_oc blocks sc sd
        ok (wrap (iback s_out))) ⦃ out =>
      ∃ (dst' : Slice (Array Std.U8 16#usize)), out = wrap dst' ∧
      ∃ (_hl : dst'.val.length = dst.val.length),
      ∀ k (_hk : k < tot.val),
        bytesToList (dst'.val[k]'(by omega)) =
          thash16 p (f (4 * k) ++ f (4 * k + 1) ++ f (4 * k + 2) ++ f (4 * k + 3))
            64 (UInt64.ofNat (g k)) ⦄ := by
  have h1 : ∀ (c : _root_.blake3_servil_core.throughput.Compressor),
      hCore.sign.verify.CompSpec c (.keyed p) →
      (do
        let sc ← core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := tot } ctrs
        let (sd, iback) ← core.slice.index.SliceIndexRangeToUsizeSlice.index_mut { «end» := tot } dst
        let s_out ← BlincsHost.blincs.blake3_servil_core.throughput.Compressor.compress_many_at_trunc16
          c blocks sc sd
        ok (wrap (iback s_out))) ⦃ out =>
        ∃ (dst' : Slice (Array Std.U8 16#usize)), out = wrap dst' ∧
        ∃ (_hl : dst'.val.length = dst.val.length),
        ∀ k (_hk : k < tot.val),
          bytesToList (dst'.val[k]'(by omega)) =
            thash16 p (f (4 * k) ++ f (4 * k + 1) ++ f (4 * k + 2) ++ f (4 * k + 3))
              64 (UInt64.ofNat (g k)) ⦄ := by
    intro c hc
    step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := tot } ctrs
      (by simp [Slice.length]; omega) as ⟨sc, hsc_eq, hsc_len⟩
    step with core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := tot } dst
      (by simp [Slice.length]; omega) as ⟨sd, iback, _hsd_eq, hsd_len, hiback⟩
    have hsc_l : sc.val.length = tot.val := by simpa [Slice.length] using hsc_len
    have hsd_l : sd.val.length = tot.val := by simpa [Slice.length] using hsd_len
    step with hCore.sign.verify.compressor_compress_many_at_trunc16_keyed c p blocks sc sd hc
      (by decide) (by omega) (by omega) as ⟨s_out, hsout_l, hsout_elem⟩
    have hdst'_l : (iback s_out).val.length = dst.val.length := by
      rw [hiback s_out, List.length_setSlice!]
    refine ⟨iback s_out, rfl, hdst'_l, fun k hk => ?_⟩
    have hget : (iback s_out).val[k]'(by omega) = s_out.val[k]'(by omega) := by
      have ha : (iback s_out).val[k]'(by omega) =
          (dst.val.setSlice! 0 s_out.val)[k]'(by rw [List.length_setSlice!]; omega) := by
        simp [hiback s_out]
      rw [ha]
      exact List.getElem_setSlice!_middle dst.val s_out.val 0 k ⟨by omega, by omega, by omega⟩
    have hget_c : sc.val[k]'(by omega) = ctrs.val[k]'(by omega) := by
      have ha : sc.val[k]'(by omega) = (List.slice 0 tot.val ctrs.val)[k]'(by rw [← hsc_eq]; omega) := by
        simp [hsc_eq]
      rw [ha]; simp [List.slice]
    have hcast : u64ToUInt64 (ctrs.val[k]'(by omega)) = UInt64.ofNat (ctrs.val[k]'(by omega)).val := by
      unfold u64ToUInt64; apply UInt64.eq_of_toBitVec_eq
      change (ctrs.val[k]'(by omega)).bv = BitVec.ofNat 64 (ctrs.val[k]'(by omega)).bv.toNat
      rw [BitVec.ofNat_toNat]; simp
    rw [hget, hsout_elem k (by omega), hbe k hk, hget_c, hcast, hg k hk]
    rfl
  by_cases hge : tot ≥ 64#usize
  · simp only [hge, ↓reduceIte]
    exact h1 ctx.pub_bulk hctx.pub_bulk_spec
  · simp only [hge, ↓reduceIte]
    exact h1 ctx.pub_oc hctx.pub_oc_spec

/-- **Main Host WOTS Tile Theorem (`one_time.gen_wots_leaves_tile`):**
    Generates `count` (`1 ≤ count ≤ 256`) consecutive WOTS+ public-key leaves starting at
    `pos_start` into `ws'.nodes[0..count]` (`= wotsPkSpec (bytesToList sk.sk_tree) (bytesToList sk.p)
    ctx.layer (pos_start + l)`), preserving `WorkspaceValid ws'`. When `capture = true` and
    `rel < count`, also captures all 64 signature elements for `pos_start + rel` and `digest` into
    `sig_out'[0..1024]`. -/
theorem host_gen_wots_leaves_tile_spec [host : Blake3CoreHost] (hCore : Blake3CoreHostSound)
    (ws : BlincsHost.blincs.params.SigningWorkspace) (hws : WorkspaceValid ws)
    (sk : BlincsHost.blincs.params.SecretKey)
    (ctx : BlincsHost.blincs.one_time.TreeCtx)
    (hctx : TreeCtxValid hCore ctx (bytesToList sk.p))
    (pos_start : Std.U64) (count : Std.Usize)
    (capture : Bool) (rel : Std.Usize) (digest : Array Std.U8 16#usize) (sig_out : Slice Std.U8)
    (hcount_pos : 1 ≤ count.val) (hcount_le : count.val ≤ 256)
    (hpos_bd : pos_start.val + count.val ≤ 2 ^ 46)
    (halign : pos_start.val % 2 ^ 40 + count.val ≤ 2 ^ 40)
    (hcap_rel : capture = true → rel.val < count.val)
    (hcap_sig : capture = true → sig_out.val.length = 1024) :
    BlincsHost.blincs.one_time.gen_wots_leaves_tile ws sk ctx pos_start count capture rel digest sig_out ⦃ res =>
      let ws' := res.1
      let sig_out' := res.2
      ∃ (hws' : WorkspaceValid ws'),
      sig_out'.val.length = sig_out.val.length ∧
      (∀ l (_hl : l < count.val),
        bytesToList (ws'.nodes.val[l]'(by have := hws'.1; omega)) =
          wotsPkSpec (bytesToList sk.sk_tree) (bytesToList sk.p) ctx.layer.val (pos_start.val + l)) ∧
      (capture = true → ∀ c (_hc : c < 64),
        ((sliceToList sig_out').drop (c * 16)).take 16 =
          wotsSignElemSpec (bytesToList sk.sk_tree) (bytesToList sk.p) ctx.layer.val
            (pos_start.val + rel.val) (bytesToList digest) c) ∧
      (capture = false → sig_out' = sig_out) ⦄ := by
  have hmax := host_usize_max_ge
  have hlay := hctx.layer_lt
  unfold BlincsHost.blincs.one_time.gen_wots_leaves_tile
  step with host_wots_tile_eq as ⟨i_tile, hi_tile⟩
  have hle256 : count ≤ i_tile := by rw [hi_tile]; scalar_tac
  simp only [massert, hle256, ↓reduceIte, bind_ok]
  unfold _root_.blincs_verify.shape.WOTS_LEN
  step as ⟨n_chains, hn_chains⟩
  step with host_split_halves_spec ws hws as ⟨buf_a, buf_b, ctrs, split_back, _hba_eq, _hbb_eq, _htc_eq, hba_l, hbb_l, htc_l, hsb⟩
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := n_chains } buf_a
    (by simp [Slice.length]; omega) as ⟨s, iback_a, _hs_eq, hs_len, hiback_a⟩
  have hs_l : s.val.length = count.val * 64 := by simpa [Slice.length, hn_chains] using hs_len
  step with host_wots_prf_range_spec hCore sk true ctx.layer pos_start s count.val
    hlay hcount_le (by omega) halign hs_l as ⟨s1, hs1_l, hs1_elem⟩
  have hba_full_l : (iback_a s1).val.length = 16384 := by rw [hiback_a s1, List.length_setSlice!, hba_l]
  have hba_full_elem : ∀ l (_hl : l < count.val) c (_hc : c < 64),
      bytesToList ((iback_a s1).val[l * 64 + c]'(by omega)) =
        wotsStartSpec (bytesToList sk.sk_tree) ctx.layer.val (pos_start.val + l) c := by
    intro l hl c hc
    have hget : (iback_a s1).val[l * 64 + c]'(by omega) = s1.val[l * 64 + c]'(by omega) := by
      have ha : (iback_a s1).val[l * 64 + c]'(by omega) =
          (buf_a.val.setSlice! 0 s1.val)[l * 64 + c]'(by rw [List.length_setSlice!]; omega) := by
        simp [hiback_a s1]
      rw [ha]; exact List.getElem_setSlice!_middle buf_a.val s1.val 0 (l * 64 + c) ⟨by omega, by omega, by omega⟩
    rw [hget]; exact hs1_elem l hl c hc
  have hcond_ok : (decide (¬capture = true) || decide (rel < count)) = true := by
    by_cases hc : capture = true
    · have : rel < count := by have := hcap_rel hc; scalar_tac
      simp [hc, this]
    · simp [hc]
  simp only [hcond_ok, ↓reduceIte, bind_ok]
  -- Prove the `if capture` block produces all `count * 64` chain endpoints in `buf_b1` + optional sig
  have hchains_block :
      (if capture = true then do
            let i3 ← BlincsHost.blincs.blincs_verify.shape.WOTS_LAYER_LEN
            massert (sig_out.len = i3)
            let (buf_a2, buf_b2) ←
              if rel > 0#usize then do
                  let «prefix» ← rel * 64#usize
                  let s2 ← core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := «prefix» } (iback_a s1)
                  let i4 ← BlincsHost.blincs.blincs_verify.shape.t_wots_chain ctx.layer pos_start 0#u8 0#u8
                  let i5 ← lift (core.convert.num.FromU32U8.from BlincsHost.blincs.blincs_verify.shape.WOTS_STEPS)
                  let (s3, index_mut_back1) ←
                    core.slice.index.SliceIndexRangeToUsizeSlice.index_mut { «end» := «prefix» } buf_b
                  let s4 ← BlincsHost.blincs.blake3_servil_core.throughput.Compressor.compress_chains_16_strided_trunc16
                    ctx.pub_bulk s2 i4 4#u32 i5 s3
                  ok (iback_a s1, index_mut_back1 s4)
                else ok (iback_a s1, buf_b)
            let target_base ← rel * 64#usize
            let i4 ← lift (UScalar.cast .U64 rel)
            let target_pos ← pos_start + i4
            let i5 ← target_base + 64#usize
            let (s2, index_mut_back1) ←
              core.slice.index.SliceIndexRangeUsizeSlice.index_mut { start := target_base, «end» := i5 } buf_b2
            let i6 ← target_base + 64#usize
            let s3 ← core.slice.index.SliceIndexRangeUsizeSlice.index { start := target_base, «end» := i6 } buf_a2
            let s4 ← core.slice.Slice.copy_from_slice (Array.Insts.CoreMarkerCopy 16#usize core.marker.CopyU8) s2 s3
            let i7 ← target_base + 64#usize
            let (s5, index_mut_back2) ←
              core.slice.index.SliceIndexRangeUsizeSlice.index_mut { start := target_base, «end» := i7 } (index_mut_back1 s4)
            let (s6, sig_out2) ←
              BlincsHost.blincs.one_time.wots_advance_and_capture ctx.pub_oc ctx.layer target_pos digest s5 sig_out
            let i8 ← rel + 1#usize
            let s7 ←
              if i8 < count then do
                  let suffix_start ← i8 * 64#usize
                  let s8 ← core.slice.index.SliceIndexRangeUsizeSlice.index { start := suffix_start, «end» := n_chains } buf_a2
                  let i9 ← lift (UScalar.cast .U64 i8)
                  let i10 ← pos_start + i9
                  let i11 ← BlincsHost.blincs.blincs_verify.shape.t_wots_chain ctx.layer i10 0#u8 0#u8
                  let i12 ← lift (core.convert.num.FromU32U8.from BlincsHost.blincs.blincs_verify.shape.WOTS_STEPS)
                  let (s9, index_mut_back3) ←
                    core.slice.index.SliceIndexRangeUsizeSlice.index_mut { start := suffix_start, «end» := n_chains } (index_mut_back2 s6)
                  let s10 ← BlincsHost.blincs.blake3_servil_core.throughput.Compressor.compress_chains_16_strided_trunc16
                    ctx.pub_bulk s8 i11 4#u32 i12 s9
                  ok (index_mut_back3 s10)
                else ok (index_mut_back2 s6)
            ok (sig_out2, buf_a2, s7)
          else do
            let s2 ← core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := n_chains } (iback_a s1)
            let i2 ← BlincsHost.blincs.blincs_verify.shape.t_wots_chain ctx.layer pos_start 0#u8 0#u8
            let i3 ← lift (core.convert.num.FromU32U8.from BlincsHost.blincs.blincs_verify.shape.WOTS_STEPS)
            let (s3, index_mut_back1) ← core.slice.index.SliceIndexRangeToUsizeSlice.index_mut { «end» := n_chains } buf_b
            let s4 ← BlincsHost.blincs.blake3_servil_core.throughput.Compressor.compress_chains_16_strided_trunc16
              ctx.pub_bulk s2 i2 4#u32 i3 s3
            ok (sig_out, iback_a s1, index_mut_back1 s4)) ⦃ p3 =>
        ∃ (_hsig_l : p3.1.val.length = sig_out.val.length)
          (_hba1_l : p3.2.1.val.length = 16384)
          (_hbb1_l : p3.2.2.val.length = 16384),
        (∀ l (_hl : l < count.val) c (_hc : c < 64),
          bytesToList (p3.2.2.val[l * 64 + c]'(by omega)) =
            wotsChainWalk (bytesToList sk.p) ctx.layer.val (pos_start.val + l) c
              (wotsStartSpec (bytesToList sk.sk_tree) ctx.layer.val (pos_start.val + l) c) 0 4) ∧
        (capture = true → ∀ c (_hc : c < 64),
          ((sliceToList p3.1).drop (c * 16)).take 16 =
            wotsSignElemSpec (bytesToList sk.sk_tree) (bytesToList sk.p) ctx.layer.val
              (pos_start.val + rel.val) (bytesToList digest) c) ∧
        (capture = false → p3.1 = sig_out) ⦄ := by
    by_cases hcap : capture = true
    · have hrel_lt : rel.val < count.val := hcap_rel hcap
      have hsig_1024 : sig_out.val.length = 1024 := hcap_sig hcap
      simp only [hcap, ↓reduceIte]
      step with host_wots_layer_len_eq as ⟨i3, hi3⟩
      have hsig_eq : Slice.len sig_out = i3 := by
        rw [hi3]; apply UScalar.eq_of_val_eq; simpa [Slice.len] using hsig_1024
      simp only [massert, hsig_eq, ↓reduceIte, bind_ok]
      -- Prefix `0..rel` (if `rel > 0`)
      have hpref_br :
          (if rel > 0#usize then do
              let «prefix» ← rel * 64#usize
              let s2 ← core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := «prefix» } (iback_a s1)
              let i4 ← BlincsHost.blincs.blincs_verify.shape.t_wots_chain ctx.layer pos_start 0#u8 0#u8
              let i5 ← lift (core.convert.num.FromU32U8.from BlincsHost.blincs.blincs_verify.shape.WOTS_STEPS)
              let (s3, index_mut_back1) ← core.slice.index.SliceIndexRangeToUsizeSlice.index_mut { «end» := «prefix» } buf_b
              let s4 ← BlincsHost.blincs.blake3_servil_core.throughput.Compressor.compress_chains_16_strided_trunc16
                ctx.pub_bulk s2 i4 4#u32 i5 s3
              ok (iback_a s1, index_mut_back1 s4)
            else ok (iback_a s1, buf_b)) ⦃ p2 =>
            p2.1 = iback_a s1 ∧
            ∃ (_hl : p2.2.val.length = 16384),
            ∀ l (_hl : l < rel.val) c (_hc : c < 64),
              bytesToList (p2.2.val[l * 64 + c]'(by omega)) =
                wotsChainWalk (bytesToList sk.p) ctx.layer.val (pos_start.val + l) c
                  (wotsStartSpec (bytesToList sk.sk_tree) ctx.layer.val (pos_start.val + l) c) 0 4 ⦄ := by
        by_cases hgt0 : rel > 0#usize
        · simp only [hgt0, ↓reduceIte]
          step as ⟨pref, hpref⟩
          step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := pref } (iback_a s1)
            (by simp [Slice.length]; omega) as ⟨s2, hs2_eq, hs2_len⟩
          have hs2_l : s2.val.length = pref.val := by simpa [Slice.length] using hs2_len
          step with rust_shape_t_wots_chain_spec ctx.layer pos_start 0#u8 0#u8 hlay (by omega) (by decide) (by decide)
            as ⟨i4, _, hi4⟩
          simp only [Std.lift, bind_ok]
          have hst4 : core.convert.num.FromU32U8.from BlincsHost.blincs.blincs_verify.shape.WOTS_STEPS = 4#u32 := by
            apply UScalar.eq_of_val_eq; unfold core.convert.num.FromU32U8.from BlincsHost.blincs.blincs_verify.shape.WOTS_STEPS; rfl
          rw [hst4]
          step with core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := pref } buf_b
            (by simp [Slice.length]; omega) as ⟨s3, iback1, _hs3_eq, hs3_len, hiback1⟩
          have hs3_l : s3.val.length = pref.val := by simpa [Slice.length] using hs3_len
          have hctr_bd : ∀ k, k < s2.val.length → i4.val + k * (4#u32).val + (4#u32).val ≤ 2 ^ 64 := by
            intro k hk; have : (4#u32).val = 4 := rfl; rw [hi4, this]; unfold tWotsChain hi6 lo40; omega
          step with hCore.sign.compressor_compress_chains_16_strided_trunc16_keyed
            ctx.pub_bulk (bytesToList sk.p) s2 i4 4#u32 4#u32 s3 hctx.pub_bulk_spec (by omega) hctr_bd
            as ⟨s4, hs4_l, hs4_elem⟩
          refine ⟨by rw [hiback1 s4, List.length_setSlice!, hbb_l], fun l hl c hc => ?_⟩
          have hget : (iback1 s4).val[l * 64 + c]'(by rw [hiback1 s4, List.length_setSlice!, hbb_l]; omega) =
              s4.val[l * 64 + c]'(by omega) := by
            have ha : (iback1 s4).val[l * 64 + c]'(by rw [hiback1 s4, List.length_setSlice!, hbb_l]; omega) =
                (buf_b.val.setSlice! 0 s4.val)[l * 64 + c]'(by rw [List.length_setSlice!]; omega) := by
              simp [hiback1 s4]
            rw [ha]; exact List.getElem_setSlice!_middle buf_b.val s4.val 0 (l * 64 + c) ⟨by omega, by omega, by omega⟩
          have hs2_get : s2.val[l * 64 + c]'(by omega) = (iback_a s1).val[l * 64 + c]'(by omega) := by
            have ha : s2.val[l * 64 + c]'(by omega) = (List.slice 0 pref.val (iback_a s1).val)[l * 64 + c]'(by rw [← hs2_eq]; omega) := by
              simp [hs2_eq]
            rw [ha]; simp [List.slice]
          rw [hget, hs4_elem (l * 64 + c) (by omega), hs2_get, hba_full_elem l (by omega) c hc, hi4]
          have ht := tWotsChain_add_offset ctx.layer.val pos_start.val l c 0 (by omega)
          rw [Nat.add_zero] at ht; rw [ht]
          exact chainIter16_eq_wotsChainWalk (bytesToList sk.p) ctx.layer.val (pos_start.val + l) c _ 4
        · simp only [hgt0, ↓reduceIte]
          have hrel0 : rel.val = 0 := by scalar_tac
          apply wp_ok
          exact ⟨rfl, hbb_l, fun l hl => by omega⟩
      refine res_bind hpref_br ?_
      rintro ⟨buf_a2, buf_b2⟩ ⟨hba2_eq, hbb2_l, hbb2_pref⟩
      dsimp only at hba2_eq hbb2_l hbb2_pref
      subst hba2_eq
      step as ⟨tbase, htbase⟩
      simp only [Std.lift, bind_ok]
      have hrel64 : (UScalar.cast .U64 rel).val = rel.val := by
        rw [UScalar.cast_val_eq]; have : UScalarTy.U64.numBits = 64 := rfl; rw [this]; omega
      step as ⟨tpos, htpos⟩
      step as ⟨i5, hi5⟩
      step as ⟨s2, iback1, _hs2_eq, hs2_len, hiback1⟩
      step as ⟨i6, hi6⟩
      step as ⟨s3, hs3_eq, hs3_len⟩
      have hs2_l : s2.val.length = 64 := by have : s2.val.length = i5.val - tbase.val := hs2_len; omega
      have hs3_l : s3.val.length = 64 := by have : s3.val.length = i6.val - tbase.val := hs3_len; omega
      step with core.slice.Slice.copy_from_slice.step_spec
        (Array.Insts.CoreMarkerCopy 16#usize core.marker.CopyU8) s2 s3
        (by simp [Slice.length, hs2_l, hs3_l]) as ⟨s4, hs4_eq⟩
      have hbb3_val : (iback1 s4).val = buf_b2.val.setSlice! tbase.val s3.val := by
        rw [hiback1 s4, hs4_eq]; simp [Slice.setSlice!]
      have hbb3_l : (iback1 s4).val.length = 16384 := by rw [hbb3_val, List.length_setSlice!, hbb2_l]
      step as ⟨i7, hi7⟩
      step as ⟨s5, iback2, hs5_eq, hs5_len, hiback2⟩
      have hs5_l : s5.val.length = 64 := by have : s5.val.length = i7.val - tbase.val := hs5_len; omega
      have hs5_init : ∀ c (hc : c < 64),
          bytesToList (s5.val[c]'(by omega)) =
            wotsStartSpec (bytesToList sk.sk_tree) ctx.layer.val tpos.val c := by
        intro c hc
        have hget5 : s5.val[c]'(by omega) = (iback1 s4).val[tbase.val + c]'(by omega) := by
          have ha : s5.val[c]'(by omega) = (List.slice tbase.val i7.val (iback1 s4).val)[c]'(by rw [← hs5_eq]; omega) := by
            simp [hs5_eq]
          rw [ha]; simp [List.slice]
        have hget3 : (iback1 s4).val[tbase.val + c]'(by omega) = s3.val[c]'(by omega) := by
          have ha : (iback1 s4).val[tbase.val + c]'(by omega) =
              (buf_b2.val.setSlice! tbase.val s3.val)[tbase.val + c]'(by rw [List.length_setSlice!]; omega) := by
            simp [hbb3_val]
          rw [ha]
          have hm := List.getElem_setSlice!_middle buf_b2.val s3.val tbase.val (tbase.val + c)
            ⟨by omega, by omega, by omega⟩
          rw [hm]; congr 1; omega
        have hgeta : s3.val[c]'(by omega) = (iback_a s1).val[rel.val * 64 + c]'(by omega) := by
          have ha : s3.val[c]'(by omega) = (List.slice tbase.val i6.val (iback_a s1).val)[c]'(by rw [← hs3_eq]; omega) := by
            simp [hs3_eq]
          rw [ha]; simp [List.slice]; congr 1; omega
        rw [hget5, hget3, hgeta, hba_full_elem rel.val hrel_lt c hc, htpos, hrel64]
      step with host_wots_advance_and_capture_spec hCore ctx.pub_oc (bytesToList sk.sk_tree) (bytesToList sk.p)
        hctx.pub_oc_spec ctx.layer tpos digest s5 sig_out hlay (by omega) hs5_l hsig_1024 hs5_init
        as ⟨s6, sig_out2, hs6_l, hsig2_l, hs6_elem, hsig2_elem⟩
      have hbb4_val : (iback2 s6).val = (iback1 s4).val.setSlice! tbase.val s6.val := by
        rw [hiback2 s6]; simp [Slice.setSlice!]
      have hbb4_l : (iback2 s6).val.length = 16384 := by rw [hbb4_val, List.length_setSlice!, hbb3_l]
      have hbb4_le : ∀ l (_hl : l ≤ rel.val) c (_hc : c < 64),
          bytesToList ((iback2 s6).val[l * 64 + c]'(by omega)) =
            wotsChainWalk (bytesToList sk.p) ctx.layer.val (pos_start.val + l) c
              (wotsStartSpec (bytesToList sk.sk_tree) ctx.layer.val (pos_start.val + l) c) 0 4 := by
        intro l hl c hc
        by_cases heq : l = rel.val
        · have hget : (iback2 s6).val[l * 64 + c]'(by omega) = s6.val[c]'(by omega) := by
            have ha : (iback2 s6).val[l * 64 + c]'(by omega) =
                ((iback1 s4).val.setSlice! tbase.val s6.val)[l * 64 + c]'(by rw [List.length_setSlice!]; omega) := by
              simp [hbb4_val]
            rw [ha]
            have hm := List.getElem_setSlice!_middle (iback1 s4).val s6.val tbase.val (l * 64 + c)
              ⟨by omega, by omega, by omega⟩
            rw [hm]; congr 1; omega
          rw [hget, hs6_elem c hc, htpos, hrel64, heq]
        · have hget1 : (iback2 s6).val[l * 64 + c]'(by omega) = (iback1 s4).val[l * 64 + c]'(by omega) := by
            have ha : (iback2 s6).val[l * 64 + c]'(by omega) =
                ((iback1 s4).val.setSlice! tbase.val s6.val)[l * 64 + c]'(by rw [List.length_setSlice!]; omega) := by
              simp [hbb4_val]
            rw [ha]; exact List.getElem_setSlice!_prefix (iback1 s4).val s6.val tbase.val (l * 64 + c) ⟨by omega, by omega⟩
          have hget2 : (iback1 s4).val[l * 64 + c]'(by omega) = buf_b2.val[l * 64 + c]'(by omega) := by
            have ha : (iback1 s4).val[l * 64 + c]'(by omega) =
                (buf_b2.val.setSlice! tbase.val s3.val)[l * 64 + c]'(by rw [List.length_setSlice!]; omega) := by
              simp [hbb3_val]
            rw [ha]; exact List.getElem_setSlice!_prefix buf_b2.val s3.val tbase.val (l * 64 + c) ⟨by omega, by omega⟩
          rw [hget1, hget2]; exact hbb2_pref l (by omega) c hc
      step as ⟨i8, hi8⟩
      -- Suffix `rel+1 .. count`
      have hsuf_br :
          (if i8 < count then do
              let suffix_start ← i8 * 64#usize
              let s8 ← core.slice.index.SliceIndexRangeUsizeSlice.index { start := suffix_start, «end» := n_chains } (iback_a s1)
              let i10 ← pos_start + UScalar.cast .U64 i8
              let i11 ← BlincsHost.blincs.blincs_verify.shape.t_wots_chain ctx.layer i10 0#u8 0#u8
              let (s9, index_mut_back3) ←
                core.slice.index.SliceIndexRangeUsizeSlice.index_mut { start := suffix_start, «end» := n_chains } (iback2 s6)
              let s10 ← BlincsHost.blincs.blake3_servil_core.throughput.Compressor.compress_chains_16_strided_trunc16
                ctx.pub_bulk s8 i11 4#u32 (core.convert.num.FromU32U8.from BlincsHost.blincs.blincs_verify.shape.WOTS_STEPS) s9
              ok (index_mut_back3 s10)
            else ok (iback2 s6)) ⦃ s7 =>
            ∃ (_hl : s7.val.length = 16384),
            ∀ l (_hl : l < count.val) c (_hc : c < 64),
              bytesToList (s7.val[l * 64 + c]'(by omega)) =
                wotsChainWalk (bytesToList sk.p) ctx.layer.val (pos_start.val + l) c
                  (wotsStartSpec (bytesToList sk.sk_tree) ctx.layer.val (pos_start.val + l) c) 0 4 ⦄ := by
        by_cases hlt_c : i8 < count
        · simp only [hlt_c, ↓reduceIte]
          have hi8_lt : i8.val < count.val := by scalar_tac
          step as ⟨suf_st, hsuf_st⟩
          step as ⟨s8, hs8_eq, hs8_len⟩
          have hi8_64 : (UScalar.cast .U64 i8).val = i8.val := by
            rw [UScalar.cast_val_eq]; have : UScalarTy.U64.numBits = 64 := rfl; rw [this]; omega
          step as ⟨i10, hi10⟩
          step with rust_shape_t_wots_chain_spec ctx.layer i10 0#u8 0#u8 hlay (by omega) (by decide) (by decide)
            as ⟨i11, _, hi11⟩
          have hst4 : core.convert.num.FromU32U8.from BlincsHost.blincs.blincs_verify.shape.WOTS_STEPS = 4#u32 := by
            apply UScalar.eq_of_val_eq; unfold core.convert.num.FromU32U8.from BlincsHost.blincs.blincs_verify.shape.WOTS_STEPS; rfl
          rw [hst4]
          step as ⟨s9, iback3, _hs9_eq, hs9_len, hiback3⟩
          have hs8_l : s8.val.length = n_chains.val - suf_st.val := hs8_len
          have hs9_l : s9.val.length = n_chains.val - suf_st.val := hs9_len
          have hctr_bd : ∀ k, k < s8.val.length → i11.val + k * (4#u32).val + (4#u32).val ≤ 2 ^ 64 := by
            intro k hk; have : (4#u32).val = 4 := rfl; rw [hi11, this]; unfold tWotsChain BlincsSpec.hi6 BlincsSpec.lo40; omega
          step with hCore.sign.compressor_compress_chains_16_strided_trunc16_keyed
            ctx.pub_bulk (bytesToList sk.p) s8 i11 4#u32 4#u32 s9 hctx.pub_bulk_spec (by omega) hctr_bd
            as ⟨s10, hs10_l, hs10_elem⟩
          have hbb5_val : (iback3 s10).val = (iback2 s6).val.setSlice! suf_st.val s10.val := by
            rw [hiback3 s10]; simp [Slice.setSlice!]
          refine ⟨by rw [hbb5_val, List.length_setSlice!, hbb4_l], fun l hl c hc => ?_⟩
          by_cases hle_r : l ≤ rel.val
          · have hget : (iback3 s10).val[l * 64 + c]'(by rw [hbb5_val, List.length_setSlice!, hbb4_l]; omega) =
                (iback2 s6).val[l * 64 + c]'(by omega) := by
              have ha : (iback3 s10).val[l * 64 + c]'(by rw [hbb5_val, List.length_setSlice!, hbb4_l]; omega) =
                  ((iback2 s6).val.setSlice! suf_st.val s10.val)[l * 64 + c]'(by rw [List.length_setSlice!]; omega) := by
                simp [hbb5_val]
              rw [ha]; exact List.getElem_setSlice!_prefix (iback2 s6).val s10.val suf_st.val (l * 64 + c) ⟨by omega, by omega⟩
            rw [hget]; exact hbb4_le l hle_r c hc
          · have hget : (iback3 s10).val[l * 64 + c]'(by rw [hbb5_val, List.length_setSlice!, hbb4_l]; omega) =
                s10.val[(l - i8.val) * 64 + c]'(by omega) := by
              have ha : (iback3 s10).val[l * 64 + c]'(by rw [hbb5_val, List.length_setSlice!, hbb4_l]; omega) =
                  ((iback2 s6).val.setSlice! suf_st.val s10.val)[l * 64 + c]'(by rw [List.length_setSlice!]; omega) := by
                simp [hbb5_val]
              rw [ha]
              have hm := List.getElem_setSlice!_middle (iback2 s6).val s10.val suf_st.val (l * 64 + c)
                ⟨by omega, by omega, by omega⟩
              rw [hm]; congr 1; omega
            have hs8_get : s8.val[(l - i8.val) * 64 + c]'(by omega) = (iback_a s1).val[l * 64 + c]'(by omega) := by
              have ha : s8.val[(l - i8.val) * 64 + c]'(by omega) =
                  (List.slice suf_st.val n_chains.val (iback_a s1).val)[(l - i8.val) * 64 + c]'(by rw [← hs8_eq]; omega) := by
                simp [hs8_eq]
              rw [ha]; simp [List.slice]; congr 1; omega
            rw [hget, hs10_elem ((l - i8.val) * 64 + c) (by omega), hs8_get, hba_full_elem l hl c hc, hi11]
            have hno_carry : i10.val % 2 ^ 40 + (l - i8.val) < 2 ^ 40 := by omega
            have ht := tWotsChain_add_offset ctx.layer.val i10.val (l - i8.val) c 0 hno_carry
            have hpos_eq : i10.val + (l - i8.val) = pos_start.val + l := by omega
            rw [Nat.add_zero, hpos_eq] at ht; rw [ht]
            exact chainIter16_eq_wotsChainWalk (bytesToList sk.p) ctx.layer.val (pos_start.val + l) c _ 4
        · simp only [hlt_c, ↓reduceIte]
          have hi8_ge : count.val ≤ i8.val := by scalar_tac
          apply wp_ok
          exact ⟨hbb4_l, fun l hl c hc => hbb4_le l (by omega) c hc⟩
      refine res_bind hsuf_br ?_
      intro s7 ⟨hs7_l, hs7_elem⟩
      apply wp_ok
      dsimp only
      refine ⟨by omega, hba_full_l, hs7_l, hs7_elem, ?_, fun hf => Bool.noConfusion hf⟩
      intro c hc
      have h1 := hsig2_elem c hc
      rwa [htpos, hrel64] at h1
    · have hcap_f : capture = false := Bool.eq_false_iff.2 hcap
      simp only [hcap_f, Bool.false_eq_true, ↓reduceIte]
      step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := n_chains } (iback_a s1)
        (by simp [Slice.length]; omega) as ⟨s2, hs2_eq, hs2_len⟩
      have hs2_l : s2.val.length = n_chains.val := by simpa [Slice.length] using hs2_len
      step with rust_shape_t_wots_chain_spec ctx.layer pos_start 0#u8 0#u8 hlay (by omega) (by decide) (by decide)
        as ⟨i2, _, hi2⟩
      simp only [Std.lift, bind_ok]
      have hst4 : core.convert.num.FromU32U8.from BlincsHost.blincs.blincs_verify.shape.WOTS_STEPS = 4#u32 := by
        apply UScalar.eq_of_val_eq; unfold core.convert.num.FromU32U8.from BlincsHost.blincs.blincs_verify.shape.WOTS_STEPS; rfl
      rw [hst4]
      step with core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := n_chains } buf_b
        (by simp [Slice.length]; omega) as ⟨s3, iback1, _hs3_eq, hs3_len, hiback1⟩
      have hs3_l : s3.val.length = n_chains.val := by simpa [Slice.length] using hs3_len
      have hctr_bd : ∀ k, k < s2.val.length → i2.val + k * (4#u32).val + (4#u32).val ≤ 2 ^ 64 := by
        intro k hk; have : (4#u32).val = 4 := rfl; rw [hi2, this]; unfold tWotsChain hi6 lo40; omega
      step with hCore.sign.compressor_compress_chains_16_strided_trunc16_keyed
        ctx.pub_bulk (bytesToList sk.p) s2 i2 4#u32 4#u32 s3 hctx.pub_bulk_spec (by omega) hctr_bd
        as ⟨s4, hs4_l, hs4_elem⟩
      refine ⟨trivial, hba_full_l, by rw [hiback1 s4, List.length_setSlice!, hbb_l], ?_,
        fun hf => False.elim hf⟩
      intro l hl c hc
      have hget : (iback1 s4).val[l * 64 + c]'(by rw [hiback1 s4, List.length_setSlice!, hbb_l]; omega) =
          s4.val[l * 64 + c]'(by omega) := by
        have ha : (iback1 s4).val[l * 64 + c]'(by rw [hiback1 s4, List.length_setSlice!, hbb_l]; omega) =
            (buf_b.val.setSlice! 0 s4.val)[l * 64 + c]'(by rw [List.length_setSlice!]; omega) := by
          simp [hiback1 s4]
        rw [ha]; exact List.getElem_setSlice!_middle buf_b.val s4.val 0 (l * 64 + c) ⟨by omega, by omega, by omega⟩
      have hs2_get : s2.val[l * 64 + c]'(by omega) = (iback_a s1).val[l * 64 + c]'(by omega) := by
        have ha : s2.val[l * 64 + c]'(by omega) = (List.slice 0 n_chains.val (iback_a s1).val)[l * 64 + c]'(by rw [← hs2_eq]; omega) := by
          simp [hs2_eq]
        rw [ha]; simp [List.slice]
      rw [hget, hs4_elem (l * 64 + c) (by omega), hs2_get, hba_full_elem l hl c hc, hi2]
      have ht := tWotsChain_add_offset ctx.layer.val pos_start.val l c 0 (by omega)
      rw [Nat.add_zero] at ht; rw [ht]
      exact chainIter16_eq_wotsChainWalk (bytesToList sk.p) ctx.layer.val (pos_start.val + l) c _ 4
  refine res_bind hchains_block ?_
  rintro ⟨sig_out1, buf_a1, buf_b1⟩ ⟨hsig1_l, hba1_l, hbb1_l, hbb1_elem, hsig1_wr, hsig1_nc⟩
  dsimp only at hsig1_l hba1_l hbb1_l hbb1_elem hsig1_wr hsig1_nc
  -- Stage 1: 64 -> 16 per leaf (`tot1 = count * 16`, `fold_off = 0`)
  step as ⟨tot1, htot1⟩
  step with host_fill_wots_fold_ctrs_spec ctrs ctx.layer pos_start count 16#usize 0#u8
    hlay hcount_le hpos_bd (Or.inl ⟨rfl, rfl⟩) (by rw [show (16#usize).val = 16 from rfl]; omega) as ⟨ctrs1, hctrs1_l, hctrs1_elem⟩
  step as ⟨i2, hi2⟩
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := i2 } buf_b1
    (by simp [Slice.length]; omega) as ⟨s2_1, hs2_1_eq, hs2_1_len⟩
  have hs2_1_l : s2_1.val.length = 4 * tot1.val := by
    have : s2_1.val.length = i2.val := by simpa [Slice.length] using hs2_1_len
    omega
  step with host_as_flattened16_spec s2_1 (by omega) as ⟨s3_1, hs3_1⟩
  step with host_as_chunks64_flat_spec s2_1 s3_1 tot1.val hs3_1 hs2_1_l as ⟨blocks1, _rem1, hbl1, hbe1⟩
  let f0 : Nat → List UInt8 := fun m =>
    wotsChainWalk (bytesToList sk.p) ctx.layer.val (pos_start.val + m / 64) (m % 64)
      (wotsStartSpec (bytesToList sk.sk_tree) ctx.layer.val (pos_start.val + m / 64) (m % 64)) 0 4
  let g1 : Nat → Nat := fun k => tWotsFold ctx.layer.val (pos_start.val + k / 16) (k % 16)
  have hbe1' : ∀ k (_hk : k < tot1.val),
      bytesToList (blocks1.val[k]'(by omega)) =
        f0 (4 * k) ++ f0 (4 * k + 1) ++ f0 (4 * k + 2) ++ f0 (4 * k + 3) := by
    intro k hk
    have hget_s2 : ∀ m (hm : m < 4 * tot1.val), bytesToList (s2_1.val[m]'(by omega)) = f0 m := by
      intro m hm
      have ha : s2_1.val[m]'(by omega) = (List.slice 0 i2.val buf_b1.val)[m]'(by rw [← hs2_1_eq]; omega) := by
        simp [hs2_1_eq]
      rw [ha]; simp only [List.slice, List.getElem_take, List.getElem_drop, Nat.zero_add]
      have hdiv : m / 64 < count.val := by omega
      have hmod : m % 64 < 64 := Nat.mod_lt m (by decide)
      have h1 := hbb1_elem (m / 64) hdiv (m % 64) hmod
      have hidx : (m / 64) * 64 + m % 64 = m := by omega
      simpa [hidx, f0] using h1
    rw [hbe1 k hk, hget_s2 (4 * k) (by omega), hget_s2 (4 * k + 1) (by omega),
        hget_s2 (4 * k + 2) (by omega), hget_s2 (4 * k + 3) (by omega)]
  refine res_bind (host_quadfold_dispatch_spec hCore id ctx (bytesToList sk.p) hctx blocks1 buf_a1 ctrs1 tot1
    hbl1 (by omega) (by omega) f0 g1 hbe1'
    (fun k hk => by
      have hdiv : k / 16 < count.val := by omega
      have hmod : k % 16 < 16 := Nat.mod_lt k (by decide)
      have h1 := hctrs1_elem (k / 16) (k % 16) hdiv hmod
      have hidx : (k / 16) * 16 + k % 16 = k := by omega
      simpa [hidx, g1, show (16#usize).val = 16 from rfl, show (0#u8).val = 0 from rfl] using h1)) ?_
  rintro buf_a2 ⟨buf_a2', heq_a2, hba2_l, hba2_elem⟩
  have heq_a2' : buf_a2 = buf_a2' := heq_a2
  subst heq_a2'
  -- Stage 2: 16 -> 4 per leaf (`tot2 = count * 4`, `fold_off = 16`)
  step as ⟨tot2, htot2⟩
  step with host_fill_wots_fold_ctrs_spec ctrs1 ctx.layer pos_start count 4#usize 16#u8
    hlay hcount_le hpos_bd (Or.inr (Or.inl ⟨rfl, rfl⟩)) (by rw [show (4#usize).val = 4 from rfl]; omega) as ⟨ctrs2, hctrs2_l, hctrs2_elem⟩
  step as ⟨i3, hi3⟩
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := i3 } buf_a2
    (by simp [Slice.length]; omega) as ⟨s4_2, hs4_2_eq, hs4_2_len⟩
  have hs4_2_l : s4_2.val.length = 4 * tot2.val := by
    have : s4_2.val.length = i3.val := by simpa [Slice.length] using hs4_2_len
    omega
  step with host_as_flattened16_spec s4_2 (by omega) as ⟨s5_2, hs5_2⟩
  step with host_as_chunks64_flat_spec s4_2 s5_2 tot2.val hs5_2 hs4_2_l as ⟨blocks2, _rem2, hbl2, hbe2⟩
  let f1 : Nat → List UInt8 := fun k =>
    thash16 (bytesToList sk.p) (f0 (4 * k) ++ f0 (4 * k + 1) ++ f0 (4 * k + 2) ++ f0 (4 * k + 3))
      64 (UInt64.ofNat (g1 k))
  let g2 : Nat → Nat := fun k => tWotsFold ctx.layer.val (pos_start.val + k / 4) (16 + k % 4)
  have hbe2' : ∀ k (_hk : k < tot2.val),
      bytesToList (blocks2.val[k]'(by omega)) =
        f1 (4 * k) ++ f1 (4 * k + 1) ++ f1 (4 * k + 2) ++ f1 (4 * k + 3) := by
    intro k hk
    have hget_s4 : ∀ m (hm : m < 4 * tot2.val), bytesToList (s4_2.val[m]'(by omega)) = f1 m := by
      intro m hm
      have ha : s4_2.val[m]'(by omega) = (List.slice 0 i3.val buf_a2.val)[m]'(by rw [← hs4_2_eq]; omega) := by
        simp [hs4_2_eq]
      rw [ha]; simp only [List.slice, List.getElem_take, List.getElem_drop, Nat.zero_add]
      exact hba2_elem m (by omega)
    rw [hbe2 k hk, hget_s4 (4 * k) (by omega), hget_s4 (4 * k + 1) (by omega),
        hget_s4 (4 * k + 2) (by omega), hget_s4 (4 * k + 3) (by omega)]
  refine res_bind (host_quadfold_dispatch_spec hCore id ctx (bytesToList sk.p) hctx blocks2 buf_b1 ctrs2 tot2
    hbl2 (by omega) (by omega) f1 g2 hbe2'
    (fun k hk => by
      have hdiv : k / 4 < count.val := by omega
      have hmod : k % 4 < 4 := Nat.mod_lt k (by decide)
      have h1 := hctrs2_elem (k / 4) (k % 4) hdiv hmod
      have hidx : (k / 4) * 4 + k % 4 = k := by omega
      simpa [hidx, g2, show (4#usize).val = 4 from rfl, show (16#u8).val = 16 from rfl] using h1)) ?_
  rintro buf_b2 ⟨buf_b2', heq_b2, hbb2_l, hbb2_elem⟩
  have heq_b2' : buf_b2 = buf_b2' := heq_b2
  subst heq_b2'
  -- Stage 3: 4 -> 1 per leaf (`tot = count`, `fold_off = 20`)
  step with host_fill_wots_fold_ctrs_spec ctrs2 ctx.layer pos_start count 1#usize 20#u8
    hlay hcount_le hpos_bd (Or.inr (Or.inr ⟨rfl, rfl⟩)) (by rw [show (1#usize).val = 1 from rfl]; omega) as ⟨ctrs3, hctrs3_l, hctrs3_elem⟩
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := tot2 } buf_b2
    (by simp [Slice.length]; omega) as ⟨s6_3, hs6_3_eq, hs6_3_len⟩
  have hs6_3_l : s6_3.val.length = 4 * count.val := by
    have : s6_3.val.length = tot2.val := by simpa [Slice.length] using hs6_3_len
    omega
  step with host_as_flattened16_spec s6_3 (by omega) as ⟨s7_3, hs7_3⟩
  step with host_as_chunks64_flat_spec s6_3 s7_3 count.val hs7_3 hs6_3_l as ⟨blocks3, _rem3, hbl3, hbe3⟩
  let f2 : Nat → List UInt8 := fun k =>
    thash16 (bytesToList sk.p) (f1 (4 * k) ++ f1 (4 * k + 1) ++ f1 (4 * k + 2) ++ f1 (4 * k + 3))
      64 (UInt64.ofNat (g2 k))
  let g3 : Nat → Nat := fun l => tWotsFold ctx.layer.val (pos_start.val + l) 20
  have hbe3' : ∀ k (_hk : k < count.val),
      bytesToList (blocks3.val[k]'(by omega)) =
        f2 (4 * k) ++ f2 (4 * k + 1) ++ f2 (4 * k + 2) ++ f2 (4 * k + 3) := by
    intro k hk
    have hget_s6 : ∀ m (hm : m < 4 * count.val), bytesToList (s6_3.val[m]'(by omega)) = f2 m := by
      intro m hm
      have ha : s6_3.val[m]'(by omega) = (List.slice 0 tot2.val buf_b2.val)[m]'(by rw [← hs6_3_eq]; omega) := by
        simp [hs6_3_eq]
      rw [ha]; simp only [List.slice, List.getElem_take, List.getElem_drop, Nat.zero_add]
      exact hbb2_elem m (by omega)
    rw [hbe3 k hk, hget_s6 (4 * k) (by omega), hget_s6 (4 * k + 1) (by omega),
        hget_s6 (4 * k + 2) (by omega), hget_s6 (4 * k + 3) (by omega)]
  refine res_mono (host_quadfold_dispatch_spec hCore (fun buf_a3 => (split_back (buf_a3, buf_b2, ctrs3), sig_out1))
    ctx (bytesToList sk.p) hctx blocks3 buf_a2 ctrs3 count hbl3 (by omega) (by omega) f2 g3 hbe3'
    (fun l hl => by
      have h1 := hctrs3_elem l 0 hl (by decide)
      simpa [g3, show (1#usize).val = 1 from rfl, show (20#u8).val = 20 from rfl] using h1)) ?_
  rintro ⟨ws_fin, sig_fin⟩ ⟨buf_a3, hpair_eq, hba3_l, hba3_elem⟩
  injection hpair_eq with hws_eq hsig_eq
  subst hws_eq; subst hsig_eq
  have hsb_res := hsb buf_a3 buf_b2 ctrs3 (by omega) (by omega) (by omega)
  refine ⟨hsb_res.2.2, hsig1_l, ?_, hsig1_wr, hsig1_nc⟩
  intro l hl
  have hget : (split_back (buf_a3, buf_b2, ctrs3)).nodes.val[l]'(by have := hsb_res.2.2.1; omega) =
      buf_a3.val[l]'(by omega) := by
    have h1 : (split_back (buf_a3, buf_b2, ctrs3)).nodes.val[l]'(by have := hsb_res.2.2.1; omega) =
        (buf_a3.val ++ buf_b2.val)[l]'(by rw [← hsb_res.1]; have := hsb_res.2.2.1; omega) := by
      simp [hsb_res.1]
    rw [h1, List.getElem_append_left (by omega)]
  rw [hget, hba3_elem l hl]
  unfold wotsPkSpec quadFold64Spec
  have hf0_at : ∀ c, c < 64 → f0 (64 * l + c) =
      wotsChainWalk (bytesToList sk.p) ctx.layer.val (pos_start.val + l) c
        (wotsStartSpec (bytesToList sk.sk_tree) ctx.layer.val (pos_start.val + l) c) 0 4 := by
    intro c hc
    have h1 : (64 * l + c) / 64 = l := by omega
    have h2 : (64 * l + c) % 64 = c := by omega
    simp only [f0, h1, h2]
  have hf1_at : ∀ q, q < 16 → f1 (16 * l + q) =
      thash16 (bytesToList sk.p)
        (wotsChainWalk (bytesToList sk.p) ctx.layer.val (pos_start.val + l) (4 * q)
            (wotsStartSpec (bytesToList sk.sk_tree) ctx.layer.val (pos_start.val + l) (4 * q)) 0 4 ++
         wotsChainWalk (bytesToList sk.p) ctx.layer.val (pos_start.val + l) (4 * q + 1)
            (wotsStartSpec (bytesToList sk.sk_tree) ctx.layer.val (pos_start.val + l) (4 * q + 1)) 0 4 ++
         wotsChainWalk (bytesToList sk.p) ctx.layer.val (pos_start.val + l) (4 * q + 2)
            (wotsStartSpec (bytesToList sk.sk_tree) ctx.layer.val (pos_start.val + l) (4 * q + 2)) 0 4 ++
         wotsChainWalk (bytesToList sk.p) ctx.layer.val (pos_start.val + l) (4 * q + 3)
            (wotsStartSpec (bytesToList sk.sk_tree) ctx.layer.val (pos_start.val + l) (4 * q + 3)) 0 4)
        64 (UInt64.ofNat (tWotsFold ctx.layer.val (pos_start.val + l) q)) := by
    intro q hq
    have h1 : (16 * l + q) / 16 = l := by omega
    have h2 : (16 * l + q) % 16 = q := by omega
    dsimp only [f1, g1]
    rw [h1, h2,
        show 4 * (16 * l + q) = 64 * l + 4 * q by omega,
        show 64 * l + 4 * q + 1 = 64 * l + (4 * q + 1) by omega,
        show 64 * l + 4 * q + 2 = 64 * l + (4 * q + 2) by omega,
        show 64 * l + 4 * q + 3 = 64 * l + (4 * q + 3) by omega,
        hf0_at (4 * q) (by omega), hf0_at (4 * q + 1) (by omega),
        hf0_at (4 * q + 2) (by omega), hf0_at (4 * q + 3) (by omega)]
  have hf2_at : ∀ r, r < 4 → f2 (4 * l + r) =
      thash16 (bytesToList sk.p)
        (f1 (16 * l + 4 * r) ++ f1 (16 * l + (4 * r + 1)) ++
         f1 (16 * l + (4 * r + 2)) ++ f1 (16 * l + (4 * r + 3)))
        64 (UInt64.ofNat (tWotsFold ctx.layer.val (pos_start.val + l) (16 + r))) := by
    intro r hr
    have h1 : (4 * l + r) / 4 = l := by omega
    have h2 : (4 * l + r) % 4 = r := by omega
    dsimp only [f2, g2]
    rw [h1, h2,
        show 4 * (4 * l + r) = 16 * l + 4 * r by omega,
        show 16 * l + 4 * r + 1 = 16 * l + (4 * r + 1) by omega,
        show 16 * l + 4 * r + 2 = 16 * l + (4 * r + 2) by omega,
        show 16 * l + 4 * r + 3 = 16 * l + (4 * r + 3) by omega]
  rw [show 4 * l = 4 * l + 0 from rfl,
      hf2_at 0 (by decide), hf2_at 1 (by decide), hf2_at 2 (by decide), hf2_at 3 (by decide)]
  simp only [hf1_at, Nat.reduceLT, Nat.reduceAdd, Nat.reduceMul, g3]

end BlincsHostWotsTileProof
