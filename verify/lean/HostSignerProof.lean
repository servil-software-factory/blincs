/-
  HostSignerProof.lean — Crown Jewel #4: End-to-End Host SIMD Signer -> Verifier & TopCache Proofs
  in Lean 4.36.0 (`-DwarningAsError=true`, strictly `[propext, Classical.choice, Quot.sound]`).

  Proves on the live Charon+Aeneas extracted Rust host signer (`BlincsHost` from `src/`):
    1. `host_assemble_once_spec`: `blincs::host::SigningKey::assemble_once` produces the exact
       BLINCS wire signature (header + FORS + all `d` hypertree layers) for ANY valid
       Option 3 + Design X shape (`1 ≤ d ≤ 4`, `1 ≤ h_l ≤ 40`, `8 ≤ H ≤ 46`).
    2. `blincs_spec_any_shape_roundtrip_complete`: pure mathematical completeness across ALL valid
       shapes (`verifySpec vk ctx msg sig = true`).
    3. **Crown Jewel #4a (`rust_host_assemble_once_then_verify_roundtrip`)**:
       live Rust `host::SigningKey::assemble_once` -> live Rust `blincs_verify::VerifyingKey::verify`
       (with `Blake3ServilBackend`) ALWAYS returns `Ok(())` across ALL valid shapes, with explicit
       instantiations for Default `[10, 22]` (`4,916` B) and Embedded `[9, 13]` (`4,756` B).
    4. **Crown Jewel #4b (`rust_host_assemble_once_then_stream_verify_roundtrip`)**:
       live Rust `host::SigningKey::assemble_once` -> live Rust `blincs_verify::VerifyingKey::verifier`
       -> arbitrary chunked `Verifier::update` -> `Verifier::verify` ALWAYS returns `Ok(())`.
    5. **TopCache Reload & Build Round-Trips**:
       - `rust_host_top_cache_export_then_reload_roundtrip`: `TopCache::export_frontier` ->
         `TopCache::from_frontier_bytes` succeeds and preserves `TopCacheValid` on valid VK, and
         fails closed with `InvalidCache` on wrong length or wrong VK.
       - `rust_host_compute_frontier_then_reduce_valid`: `compute_frontier_slice` +
         `reduce_top_cache_upper` builds a valid `TopCache` from scratch for any `1 ≤ h_top ≤ 40`.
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
import HostContract
import HostForsProof
import HostWotsTileProof
import HostHypertreeProof

set_option linter.concreteInstances false

open Aeneas Aeneas.Std Result
open BlincsFlagshipProof BlincsSpec BlincsSignerSpec BlincsShapeProof BlincsCodingProof
open BlincsHostProof BlincsHostForsProof BlincsHostWotsTileProof BlincsHostHypertreeProof

namespace BlincsHostSignerProof

/-- A `host::SigningKey` is well-formed when its `shape` is a canonical Option 3 shape
    (`ShapeValid` + `shapeFromBytes raw = some (shapeToSpec shape)`), its `top_cache` satisfies
    `TopCacheValid` for the top layer `d - 1`, and its 24-byte verifying key `vk` equals the
    canonical commitment `vkCommit24 p top_root shape.raw`. -/
structure HostSigningKeyValid (sk : BlincsHost.blincs.host.SigningKey) : Prop where
  shape_valid : ShapeValid sk.sk.shape
  shape_canonical : BlincsSpec.shapeFromBytes (bytesToList sk.sk.shape.raw) =
    some (shapeToSpec sk.sk.shape)
  top_cache_valid : TopCacheValid (bytesToList sk.sk.sk_tree) (bytesToList sk.sk.p)
    (sk.sk.shape.d.val - 1) ((shapeToSpec sk.sk.shape).heights.getD (sk.sk.shape.d.val - 1) 0)
    sk.top_cache
  vk_valid : bytesToList sk.vk =
    vkCommit24 (bytesToList sk.sk.p)
      (htNodeSpec (bytesToList sk.sk.sk_tree) (bytesToList sk.sk.p)
        (sk.sk.shape.d.val - 1) 0
        ((shapeToSpec sk.sk.shape).heights.getD (sk.sk.shape.d.val - 1) 0)
        ((shapeToSpec sk.sk.shape).heights.getD (sk.sk.shape.d.val - 1) 0) 0)
      (bytesToList sk.sk.shape.raw)

private theorem slice_copy_from_slice_range_bytes {n : Std.Usize}
    (out : Slice Std.U8) (a : Array Std.U8 n) (lo hi : Nat)
    (hlo : lo ≤ hi) (hhi : hi ≤ out.val.length) (hn : hi - lo = n.val) :
    let out' : Slice Std.U8 := out.setSlice! lo a.val
    out'.val.length = out.val.length ∧
    ((sliceToList out').drop lo).take n.val = bytesToList a ∧
    (∀ pos len, pos + len ≤ lo →
      ((sliceToList out').drop pos).take len = ((sliceToList out).drop pos).take len) ∧
    (∀ pos len, hi ≤ pos →
      ((sliceToList out').drop pos).take len = ((sliceToList out).drop pos).take len) := by
  intro out'
  have ha_len : a.val.length = n.val := a.property
  have hlen : out'.val.length = out.val.length := by simp [out']
  refine ⟨hlen, ?_, ?_, ?_⟩
  · unfold sliceToList bytesToList
    apply List.ext_getElem
    · simp [List.length_take, List.length_drop, hlen, ha_len]; omega
    · intro k hk1 hk2
      have hk_n : k < n.val := by simp [List.length_take, List.length_drop, hlen] at hk1; omega
      simp only [List.getElem_take, List.getElem_drop, List.getElem_map]
      congr 1
      have hget : out'.val[lo + k]'(by rw [hlen]; omega) =
          (out.val.setSlice! lo a.val)[lo + k]'(by rw [List.length_setSlice!]; omega) := by
        simp [out']
      rw [hget, List.getElem_setSlice!_middle out.val a.val lo (lo + k)
        ⟨by omega, by omega, by omega⟩]
      congr 1; omega
  · intro pos len hpre
    unfold sliceToList
    apply List.ext_getElem
    · simp [List.length_take, List.length_drop, hlen]
    · intro k hk1 hk2
      have hk_l : k < len := by simp [List.length_take, List.length_drop, hlen] at hk1; omega
      simp only [List.getElem_take, List.getElem_drop, List.getElem_map]
      congr 1
      have hget : out'.val[pos + k]'(by rw [hlen]; omega) =
          (out.val.setSlice! lo a.val)[pos + k]'(by rw [List.length_setSlice!]; omega) := by
        simp [out']
      rw [hget, List.getElem_setSlice!_prefix out.val a.val lo (pos + k) ⟨by omega, by omega⟩]
  · intro pos len hpost
    unfold sliceToList
    apply List.ext_getElem
    · simp [List.length_take, List.length_drop, hlen]
    · intro k hk1 hk2
      have hk_l : k < len := by simp [List.length_take, List.length_drop, hlen] at hk1; omega
      have hpm : pos + k < out.val.length := by
        simp [List.length_take, List.length_drop, hlen] at hk1; omega
      simp only [List.getElem_take, List.getElem_drop, List.getElem_map]
      congr 1
      have hget : out'.val[pos + k]'(by rw [hlen]; omega) =
          (out.val.setSlice! lo a.val)[pos + k]'(by rw [List.length_setSlice!]; omega) := by
        simp [out']
      rw [hget, List.getElem_setSlice!_suffix out.val a.val lo (pos + k) ⟨by omega, hpm⟩]

private theorem slice_setSlice_mid_slice (out sub : Slice Std.U8) (lo : Nat)
    (hlo : lo + sub.val.length ≤ out.val.length) :
    let out' : Slice Std.U8 := out.setSlice! lo sub.val
    out'.val.length = out.val.length ∧
    (∀ pos len, pos + len ≤ lo →
      ((sliceToList out').drop pos).take len = ((sliceToList out).drop pos).take len) ∧
    (∀ pos len, lo ≤ pos → pos + len ≤ lo + sub.val.length →
      ((sliceToList out').drop pos).take len = ((sliceToList sub).drop (pos - lo)).take len) := by
  intro out'
  have hlen : out'.val.length = out.val.length := by simp [out']
  refine ⟨hlen, ?_, ?_⟩
  · intro pos len hpre
    unfold sliceToList
    apply List.ext_getElem
    · simp [List.length_take, List.length_drop, hlen]
    · intro k hk1 hk2
      have hk_l : k < len := by simp [List.length_take, List.length_drop, hlen] at hk1; omega
      simp only [List.getElem_take, List.getElem_drop, List.getElem_map]
      congr 1
      have hget : out'.val[pos + k]'(by rw [hlen]; omega) =
          (out.val.setSlice! lo sub.val)[pos + k]'(by rw [List.length_setSlice!]; omega) := by
        simp [out']
      rw [hget, List.getElem_setSlice!_prefix out.val sub.val lo (pos + k) ⟨by omega, by omega⟩]
  · intro pos len hge hhi
    unfold sliceToList
    apply List.ext_getElem
    · simp [List.length_take, List.length_drop, hlen]; omega
    · intro k hk1 hk2
      have hk_l : k < len := by simp [List.length_take, List.length_drop, hlen] at hk1; omega
      simp only [List.getElem_take, List.getElem_drop, List.getElem_map]
      congr 1
      have hget : out'.val[pos + k]'(by rw [hlen]; omega) =
          (out.val.setSlice! lo sub.val)[pos + k]'(by rw [List.length_setSlice!]; omega) := by
        simp [out']
      rw [hget, List.getElem_setSlice!_middle out.val sub.val lo (pos + k) ⟨by omega, by omega, by omega⟩]
      congr 1; omega

/-- **Exact Host `assemble_once` Specification (`blincs::host::SigningKey::assemble_once`):**
    For ANY valid `host::SigningKey`, ANY valid `SigningWorkspace`, ANY 32-byte salt `r`,
    ANY 32-byte selector `x`, and ANY output buffer `out` of exact length `shape.sigLen`:
    `assemble_once` succeeds, preserves `WorkspaceValid ws'`, and writes the exact canonical
    BLINCS signature bytes (shape `[0..4]`, `p` `[4..36]`, `r` `[36..68]`, FORS `[68..2356]`,
    and all `d` hypertree layers `[2356..sigLen]`). -/
theorem host_assemble_once_spec [host : Blake3CoreHost] (hCore : Blake3CoreHostSound)
    (self : BlincsHost.blincs.host.SigningKey) (hsk : HostSigningKeyValid self)
    (ws : BlincsHost.blincs.params.SigningWorkspace) (hws : WorkspaceValid ws)
    (r x : Array Std.U8 32#usize) (out : Slice Std.U8)
    (hout_len : out.val.length = (shapeToSpec self.sk.shape).sigLen) :
    let sh := shapeToSpec self.sk.shape
    let sel := parseSelectorSpec (bytesToList x) sh
    let xs := sel.1
    let j := sel.2
    let forsRoot := forsRootSpec (bytesToList self.sk.sk_tree) (bytesToList self.sk.p) j
    BlincsHost.blincs.host.SigningKey.assemble_once self ws r x out ⦃ res =>
      ∃ (_hws' : WorkspaceValid res.1),
      res.2.val.length = sh.sigLen ∧
      (sliceToList res.2).take 4 = bytesToList self.sk.shape.raw ∧
      ((sliceToList res.2).drop 4).take 32 = bytesToList self.sk.p ∧
      ((sliceToList res.2).drop 36).take 32 = bytesToList r ∧
      (∀ i (_hi : i < 11),
        ((sliceToList res.2).drop (68 + i * 16)).take 16 =
          forsSecretSpec (bytesToList self.sk.sk_tree) j i (xs.getD i 0)) ∧
      (∀ i h (_hi : i < 11) (_hh : h < 12),
        ((sliceToList res.2).drop (68 + ((h + 1) * 11 + i) * 16)).take 16 =
          forsTreeNodeSpec (bytesToList self.sk.sk_tree) (bytesToList self.sk.p) j i h
            ((xs.getD i 0 / 2 ^ h) ^^^ 1)) ∧
      (∀ l (_hl : l < self.sk.shape.d.val),
        let h_l := sh.heights.getD l 0
        let off_l := 2356 + htLayerOff sh l
        let rem_l := htRemAt sh j l
        let leaf_l := rem_l % 2 ^ h_l
        let tree_l := rem_l / 2 ^ h_l
        (∀ c (_hc : c < 64),
          ((sliceToList res.2).drop (off_l + c * 16)).take 16 =
            wotsSignElemSpec (bytesToList self.sk.sk_tree) (bytesToList self.sk.p) l
              (tree_l * 2 ^ h_l + leaf_l)
              (htDigestAt (bytesToList self.sk.sk_tree) (bytesToList self.sk.p) forsRoot sh j l) c) ∧
        (∀ k (_hk : k < h_l),
          ((sliceToList res.2).drop (off_l + 1024 + k * 16)).take 16 =
            htNodeSpec (bytesToList self.sk.sk_tree) (bytesToList self.sk.p) l tree_l h_l k
              ((leaf_l / 2 ^ k) ^^^ 1))) ⦄ := by
  intro sh sel xs j forsRoot
  have hmax := host_usize_max_ge
  have ⟨hd1, hd4, htot8, htot46, _, _⟩ := hsk.shape_valid
  have hsig_eq : sh.sigLen = 2356 + self.sk.shape.d.val * 1024 + self.sk.shape.total_height.val * 16 := by
    unfold sh ShapeSpec.sigLen ShapeSpec.headerLen shapeToSpec; dsimp only
  have hout_ge : 2356 ≤ out.val.length := by rw [hout_len, hsig_eq]; omega
  unfold BlincsHost.blincs.host.SigningKey.assemble_once
    BlincsHost.blincs.params.SecretKey.impl.shape
    BlincsHost.blincs.params.SecretKey.public_seed
  simp only [bind_ok]
  -- [0..4] := shape.to_bytes()
  step with core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
    { start := 0#usize, «end» := 4#usize } out (by simp)
    as ⟨s0, iback0, _hs0_eq, hs0_len, hiback0⟩
  unfold BlincsHost.blincs.blincs_verify.shape.Shape.to_bytes
    _root_.blincs_verify.shape.Shape.to_bytes
  simp only [Std.lift, bind_ok]
  step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s0
    (Array.to_slice self.sk.shape.raw) (by simp [Slice.length, hs0_len, self.sk.shape.raw.property])
    as ⟨s0', hs0'_eq⟩
  have hcp0 := slice_copy_from_slice_range_bytes out self.sk.shape.raw 0 4 (by omega) (by omega) (by decide)
  have hout1_eq : iback0 s0' = out.setSlice! 0 self.sk.shape.raw.val := by
    simp [hiback0, hs0'_eq]
  have hout1_len : (iback0 s0').val.length = out.val.length := by rw [hout1_eq]; exact hcp0.1
  -- [4..36] := sk.p
  step with core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
    { start := 4#usize, «end» := 36#usize } (iback0 s0') (by simp)
    as ⟨s1, iback1, _hs1_eq, hs1_len, hiback1⟩
  step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s1
    (Array.to_slice self.sk.p) (by simp [Slice.length, hs1_len, self.sk.p.property])
    as ⟨s1', hs1'_eq⟩
  have hcp1 := slice_copy_from_slice_range_bytes (iback0 s0') self.sk.p 4 36 (by omega) (by omega) (by decide)
  have hout2_eq : iback1 s1' = (iback0 s0').setSlice! 4 self.sk.p.val := by
    simp [hiback1, hs1'_eq]
  have hout2_len : (iback1 s1').val.length = out.val.length := by rw [hout2_eq, hcp1.1, hout1_len]
  -- [36..68] := r
  step with core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
    { start := 36#usize, «end» := 68#usize } (iback1 s1') (by simp)
    as ⟨s2, iback2, _hs2_eq, hs2_len, hiback2⟩
  step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s2
    (Array.to_slice r) (by simp [Slice.length, hs2_len, r.property])
    as ⟨s2', hs2'_eq⟩
  have hcp2 := slice_copy_from_slice_range_bytes (iback1 s1') r 36 68 (by omega) (by omega) (by decide)
  have hout3_eq : iback2 s2' = (iback1 s1').setSlice! 36 r.val := by
    simp [hiback2, hs2'_eq]
  have hout3_len : (iback2 s2').val.length = out.val.length := by rw [hout3_eq, hcp2.1, hout2_len]
  -- parse_selector(x, shape)
  unfold BlincsHost.blincs.blincs_verify.coding.parse_selector
  step with rust_parse_selector_spec x self.sk.shape hsk.shape_valid
    as ⟨fors_idx, j_u, hfors_map, hj_val, hj_lt46, hfors_lt⟩
  -- [68..2356] := fors_sign_host(...)
  have hbh_eq : _root_.blincs_verify.shape.BASE_HEADER_LEN = 68#usize := by
    unfold _root_.blincs_verify.shape.BASE_HEADER_LEN; rfl
  have hfsl_spec : BlincsHost.blincs.blincs_verify.shape.FORS_SECTION_LEN ⦃ v => v = 2288#usize ⦄ := by
    unfold BlincsHost.blincs.blincs_verify.shape.FORS_SECTION_LEN
      _root_.blincs_verify.shape.FORS_SECTION_LEN
      _root_.blincs_verify.shape.FORS_A _root_.blincs_verify.shape.FORS_K _root_.blincs_verify.shape.N
    step; step; step; apply UScalar.eq_of_val_eq
    have : (2288#usize).val = 2288 := rfl; omega
  step with hfsl_spec as ⟨i1, hi1⟩
  subst hi1
  rw [hbh_eq]
  step as ⟨i2, hi2⟩
  have hi2_val : i2.val = 2356 := by
    have h68 : (68#usize).val = 68 := rfl
    have h2288 : (2288#usize).val = 2288 := rfl
    omega
  step with core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
    { start := 68#usize, «end» := i2 } (iback2 s2') (by simp; omega)
    as ⟨s9, iback3, _hs9_eq, hs9_len, hiback3⟩
  have hs9_l : s9.val.length = 2288 := by
    have : s9.val.length = i2.val - 68 := by simpa [Slice.length] using hs9_len
    omega
  refine res_bind (rust_fors_sign_host_spec hCore ws hws self.sk j_u hj_lt46 fors_idx hfors_lt s9 hs9_l) ?_
  rintro ⟨fors_root, ws1, s10⟩ ⟨hfr_eq, hws1, hs10_l, hfors_sec, hfors_auth⟩
  dsimp only at hws1 hfr_eq hs10_l hfors_sec hfors_auth
  have hout4_eq : iback3 s10 = (iback2 s2').setSlice! 68 s10.val := by
    simp [hiback3]
  have hcp3 := slice_setSlice_mid_slice (iback2 s2') s10 68 (by omega)
  have hout4_len : (iback3 s10).val.length = out.val.length := by rw [hout4_eq, hcp3.1, hout3_len]
  have hout4_tot : (iback3 s10).val.length = 2356 + self.sk.shape.d.val * 1024 + self.sk.shape.total_height.val * 16 := by
    rw [hout4_len, hout_len, hsig_eq]
  -- [2356..] := sign_hypertree_host(...)
  step as ⟨i3, hi3⟩
  have hi3_val : i3.val = 2356 := by
    have h68 : (68#usize).val = 68 := rfl
    have h2288 : (2288#usize).val = 2288 := rfl
    omega
  step with core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec
    { start := i3 } (iback3 s10) (by simp; omega)
    as ⟨s11, iback4, _hs11_eq, hs11_len, hiback4⟩
  have hs11_l : s11.val.length = self.sk.shape.d.val * 1024 + self.sk.shape.total_height.val * 16 := by
    have : s11.val.length = (iback3 s10).val.length - i3.val := by simpa [Slice.length] using hs11_len
    omega
  have hj_lt_H : j_u.val < 2 ^ self.sk.shape.total_height.val := by
    rw [hj_val]
    change (parseSelectorSpec (bytesToList x) sh).2 < 2 ^ self.sk.shape.total_height.val
    unfold parseSelectorSpec; exact Nat.mod_lt _ (Nat.pow_pos (by decide))
  refine res_bind (host_sign_hypertree_host_spec hCore ws1 hws1 self.sk hsk.shape_valid
    self.top_cache hsk.top_cache_valid j_u fors_root s11 hj_lt_H hs11_l) ?_
  rintro ⟨ws2, s12⟩ ⟨hws2, hs12_l, hht_all⟩
  dsimp only at hws2 hs12_l hht_all
  apply wp_ok; dsimp only
  have hout5_val : (iback4 s12).val = ((iback3 s10).setSlice! 2356 s12.val).val := by
    simp [hiback4, hi3_val]
  have hout5_sl : sliceToList (iback4 s12) = sliceToList ((iback3 s10).setSlice! 2356 s12.val) := by
    unfold sliceToList; rw [hout5_val]
  have hcp4 := slice_setSlice_mid_slice (iback3 s10) s12 2356 (by omega)
  have hout5_len : (iback4 s12).val.length = sh.sigLen := by rw [hout5_val, hcp4.1, hout4_len, hout_len]
  have hxs_getD : ∀ i (hi : i < 11),
      (fors_idx.val[i]'(by rw [fors_idx.property]; exact hi)).val = xs.getD i 0 := by
    intro i hi
    have hmap := congrArg (fun l => l[i]?) hfors_map
    have hlen_f : fors_idx.val.length = 11 := fors_idx.property
    have hxs_len : xs.length = 11 := by unfold xs sel parseSelectorSpec; simp
    simp only [List.getElem?_map, List.getElem?_eq_getElem (by omega : i < fors_idx.val.length),
      Option.map_some] at hmap
    rw [List.getD_eq_getElem _ _ (by omega)]
    have hget_xs : xs[i]? = some (xs[i]'(by omega)) := List.getElem?_eq_getElem (by omega)
    rw [hget_xs] at hmap
    exact Option.some.inj hmap
  refine ⟨hws2, hout5_len, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- [0..4] = shape.raw
    have h4 := hcp4.2.1 0 4 (by omega)
    have h3 := hcp3.2.1 0 4 (by omega)
    have h2 := hcp2.2.2.1 0 4 (by omega)
    have h1 := hcp1.2.2.1 0 4 (by omega)
    simp only [List.drop_zero] at h4 h3 h2 h1
    rw [hout5_sl, h4, hout4_eq, h3, hout3_eq, h2, hout2_eq, h1, hout1_eq]
    simpa [List.drop_zero] using hcp0.2.1
  · -- [4..36] = p
    have h4 := hcp4.2.1 4 32 (by omega)
    have h3 := hcp3.2.1 4 32 (by omega)
    have h2 := hcp2.2.2.1 4 32 (by omega)
    rw [hout5_sl, h4, hout4_eq, h3, hout3_eq, h2, hout2_eq]
    simpa using hcp1.2.1
  · -- [36..68] = r
    have h4 := hcp4.2.1 36 32 (by omega)
    have h3 := hcp3.2.1 36 32 (by omega)
    rw [hout5_sl, h4, hout4_eq, h3, hout3_eq]
    simpa using hcp2.2.1
  · -- FORS secrets [68 + i * 16]
    intro i hi
    have h4 := hcp4.2.1 (68 + i * 16) 16 (by omega)
    have h3 := hcp3.2.2 (68 + i * 16) 16 (by omega) (by omega)
    rw [hout5_sl, h4, hout4_eq, h3, Nat.add_sub_cancel_left]
    rw [hfors_sec i hi, hj_val, hxs_getD i hi]
  · -- FORS auth paths [68 + ((h + 1) * 11 + i) * 16]
    intro i h hi hh
    have h4 := hcp4.2.1 (68 + ((h + 1) * 11 + i) * 16) 16 (by omega)
    have h3 := hcp3.2.2 (68 + ((h + 1) * 11 + i) * 16) 16 (by omega) (by omega)
    rw [hout5_sl, h4, hout4_eq, h3, Nat.add_sub_cancel_left]
    rw [hfors_auth i h hi hh, hj_val, hxs_getD i hi]
  · -- All `d` hypertree layers `[2356 + htLayerOff sh l ..]`
    intro l hl
    have hlayer := hht_all l hl
    have hoff_l_hi : htLayerOff sh (l + 1) ≤ s12.val.length := by
      rw [hs12_l, hs11_l, ← htLayerOff_total self.sk.shape hsk.shape_valid]
      exact htLayerOff_mono sh (by omega)
    constructor
    · intro c hc
      have h4 := hcp4.2.2 (2356 + htLayerOff sh l + c * 16) 16 (by omega)
        (by simp only [htLayerOff] at hoff_l_hi; omega)
      rw [hout5_sl, h4, show 2356 + htLayerOff sh l + c * 16 - 2356 = htLayerOff sh l + c * 16 by omega]
      rw [hlayer.1 c hc, hj_val, hfr_eq, hj_val]
    · intro k hk
      have h4 := hcp4.2.2 (2356 + htLayerOff sh l + 1024 + k * 16) 16 (by omega)
        (by simp only [htLayerOff] at hoff_l_hi; omega)
      rw [hout5_sl, h4,
          show 2356 + htLayerOff sh l + 1024 + k * 16 - 2356 = htLayerOff sh l + 1024 + k * 16 by omega]
      rw [hlayer.2 k hk, hj_val]

/-- Pure mathematical end-to-end BLINCS completeness for ANY valid Option 3 + Design X shape
    (`1 ≤ d ≤ 4`, `1 ≤ h_l ≤ 40`, `8 ≤ H ≤ 46`):
    given ANY canonical shape `s`, public seed `p`, secret `skTree`, salt `r`, message `(ctx, msg)`
    with `ctx.length ≤ 255`, verifying key `vk = vkCommit24 p topRoot s.raw`, and selector
    `x = deriveXSpec p (blake3Keyed (deriveKMsgSpec p vk r s.raw) (ctxFrame ctx msg)) r`,
    every signature matching the canonical wire layout satisfies
    `BlincsSpec.verifySpec vk ctx msg sig = true`! -/
theorem blincs_spec_any_shape_roundtrip_complete
    (s : blincs_verify.shape.Shape) (hshape : ShapeValid s)
    (hcan : shapeFromBytes (bytesToList s.raw) = some (shapeToSpec s))
    (skTree p r ctx msg sig : List UInt8)
    (hctx : ctx.length ≤ 255) (_hp_len : p.length = 32) (hr_len : r.length = 32)
    (hsig_len : sig.length = (shapeToSpec s).sigLen) :
    let sh := shapeToSpec s
    let top_l := s.d.val - 1
    let h_top := sh.heights.getD top_l 0
    let topRoot := htNodeSpec skTree p top_l 0 h_top h_top 0
    let vk := vkCommit24 p topRoot sh.raw
    let kMsg := deriveKMsgSpec p vk r sh.raw
    let dMsg := blake3Keyed kMsg (ctxFrame ctx msg)
    let x := deriveXSpec p dMsg r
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
    verifySpec vk ctx msg sig = true := by
  intro sh top_l h_top topRoot vk kMsg dMsg x sel xs j forsRoot hsh hp hr hfors_sec hfors_auth hht_all
  have ⟨hd1, hd4, htot8, htot46, _, _⟩ := hshape
  have htot_sum : htSumH sh s.d.val = s.total_height.val := htSumH_eq_totalHeight s hshape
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
  have hroot : reconstructRootSpec { shape := sh, p := p, r := r } x sig = topRoot := by
    unfold reconstructRootSpec
    have hsel_eq : parseSelectorSpec x sh = (xs, j) := rfl
    rw [hsel_eq]; dsimp only
    have hhdr_len : sh.headerLen = 68 := rfl
    rw [hhdr_len]
    rw [fors_sign_verify_complete skTree p sig j 68 xs hxs_lt hfors_sec hfors_auth]
    have h0 : 68 + 2288 = 2356 + htLayerOff sh 0 := by simp [htLayerOff]
    rw [h0]
    simpa [htDigestAt, htRemAt, htSumH] using (hclimb 0 (by omega)).trans htop_dig
  have hvk_take : vk.take 24 = vk := List.take_of_length_le (Nat.le_of_eq (vkCommit24_length _ _ _))
  have hr_take : r.take 32 = r := List.take_of_length_le (Nat.le_of_eq hr_len)
  unfold verifySpec
  simp only [show ¬ (ctx.length > 255) by omega, ↓reduceIte, hparse]
  rw [hvk_take, hr_take]
  have hx_eq : thash32 p (blake3Keyed (thash32 p (r ++ vk ++ sh.raw) 60 (UInt64.ofNat (tKdf 12 0)))
      (ctxFrame ctx msg) ++ r) 64 (UInt64.ofNat (tKdf 1 0)) = x := by
    unfold x deriveXSpec dMsg kMsg deriveKMsgSpec
    rw [hr_take, hvk_take]
  rw [hx_eq, hroot]
  exact beq_self_eq_true vk

/-- **CROWN JEWEL #4a — Full End-to-End Host SIMD Signer -> Verifier Round-Trip Across ALL Shapes:**
    Composes the live Charon+Aeneas extracted Rust host SIMD signer
    (`blincs::host::SigningKey::assemble_once`, covering `fors_sign_host`,
    `gen_wots_leaves_tile`, `wots_advance_and_capture`, `fill_wots_fold_ctrs`,
    `reduce_one_level`, `reduce_levels_in_place`, `eval_subtree_host`, `TopCache`,
    and `sign_hypertree_host`) directly with the live extracted flagship Rust verifier
    (`blincs_verify::VerifyingKey::verify` with `Blake3ServilBackend`).

    For EVERY valid Option 3 + Design X shape (`1 ≤ d ≤ 4`, `1 ≤ h_l ≤ 40`, `8 ≤ H ≤ 46`),
    EVERY valid `host::SigningKey` and `SigningWorkspace`, EVERY salt `r` and message `(ctx, msg)`
    with `ctx.length ≤ 255` and selector `x` matching the spec's `deriveXSpec`:
    running `assemble_once` and then `VerifyingKey::verify` ALWAYS returns `Ok(())`! -/
theorem rust_host_assemble_once_then_verify_roundtrip
    [hHost : Blake3CoreHost] (hCoreHost : Blake3CoreHostSound)
    (self : BlincsHost.blincs.host.SigningKey) (hsk : HostSigningKeyValid self)
    (ws : BlincsHost.blincs.params.SigningWorkspace) (hws : WorkspaceValid ws)
    (r x : Array Std.U8 32#usize) (out ctx msg : Slice Std.U8)
    (hout_len : out.val.length = (shapeToSpec self.sk.shape).sigLen)
    (hctx : ctx.val.length ≤ 255)
    (htot : 2 + ctx.val.length + msg.val.length ≤ Usize.max)
    (hx_eq : bytesToList x =
      deriveXSpec (bytesToList self.sk.p)
        (blake3Keyed
          (deriveKMsgSpec (bytesToList self.sk.p) (bytesToList self.vk)
            (bytesToList r) (bytesToList self.sk.shape.raw))
          (ctxFrame (sliceToList ctx) (sliceToList msg)))
        (bytesToList r)) :
    (do
      let (_, sig) ← BlincsHost.blincs.host.SigningKey.assemble_once self ws r x out
      blincs_verify.VerifyingKey.verify self.vk ctx msg sig) ⦃ res =>
      res = core.result.Result.Ok () ⦄ := by
  refine res_bind (host_assemble_once_spec hCoreHost self hsk ws hws r x out hout_len) ?_
  rintro ⟨ws', sig⟩ ⟨_hws', hsig_l, hsh, hp, hr, hfors_sec, hfors_auth, hht_all⟩
  dsimp only at hsig_l hsh hp hr hfors_sec hfors_auth hht_all
  refine res_mono (BlincsEndToEndProof.rust_verifying_key_verify_iff_spec
    hCoreHost.sign.verify self.vk ctx msg sig htot) ?_
  intro res hiff
  apply hiff.mpr
  rw [hsk.vk_valid]
  have hp_len : (bytesToList self.sk.p).length = 32 := by
    unfold bytesToList; simp [self.sk.p.property]
  have hr_len : (bytesToList r).length = 32 := by
    unfold bytesToList; simp [r.property]
  have hsig_list_len : (sliceToList sig).length = (shapeToSpec self.sk.shape).sigLen := by
    unfold sliceToList; simp [hsig_l]
  have hx_eq' : bytesToList x =
      deriveXSpec (bytesToList self.sk.p)
        (blake3Keyed
          (deriveKMsgSpec (bytesToList self.sk.p)
            (vkCommit24 (bytesToList self.sk.p)
              (htNodeSpec (bytesToList self.sk.sk_tree) (bytesToList self.sk.p)
                (self.sk.shape.d.val - 1) 0
                ((shapeToSpec self.sk.shape).heights.getD (self.sk.shape.d.val - 1) 0)
                ((shapeToSpec self.sk.shape).heights.getD (self.sk.shape.d.val - 1) 0) 0)
              (bytesToList self.sk.shape.raw))
            (bytesToList r) (bytesToList self.sk.shape.raw))
          (ctxFrame (sliceToList ctx) (sliceToList msg)))
        (bytesToList r) := by rw [← hsk.vk_valid]; exact hx_eq
  rw [hx_eq'] at hfors_sec hfors_auth hht_all
  exact blincs_spec_any_shape_roundtrip_complete self.sk.shape hsk.shape_valid hsk.shape_canonical
    (bytesToList self.sk.sk_tree) (bytesToList self.sk.p) (bytesToList r)
    (sliceToList ctx) (sliceToList msg) (sliceToList sig)
    (by unfold sliceToList; simp [hctx]) hp_len hr_len hsig_list_len
    hsh hp hr hfors_sec hfors_auth hht_all

/-- **CROWN JEWEL #4b — Full End-to-End Host SIMD Signer -> Streaming Verifier Round-Trip:**
    Live Rust `host::SigningKey::assemble_once` -> live Rust `blincs_verify::VerifyingKey::verifier`
    -> arbitrary chunked `Verifier::update` -> `Verifier::verify` ALWAYS returns `Ok(())`
    across ALL valid Option 3 + Design X shapes (`1 ≤ d ≤ 4, 1 ≤ h_l ≤ 40, 8 ≤ H ≤ 46`)! -/
theorem rust_host_assemble_once_then_stream_verify_roundtrip
    [hHost : Blake3CoreHost] (hCoreHost : Blake3CoreHostSound)
    (self : BlincsHost.blincs.host.SigningKey) (hsk : HostSigningKeyValid self)
    (ws : BlincsHost.blincs.params.SigningWorkspace) (hws : WorkspaceValid ws)
    (r x : Array Std.U8 32#usize) (out ctx : Slice Std.U8) (chunks : List (Slice Std.U8))
    (hout_len : out.val.length = (shapeToSpec self.sk.shape).sigLen)
    (hctx : ctx.val.length ≤ 255)
    (hlen : 2 + ctx.val.length + (chunks.flatMap sliceToList).length ≤ 1024 * (2 ^ 54 - 1))
    (hx_eq : bytesToList x =
      deriveXSpec (bytesToList self.sk.p)
        (blake3Keyed
          (deriveKMsgSpec (bytesToList self.sk.p) (bytesToList self.vk)
            (bytesToList r) (bytesToList self.sk.shape.raw))
          (ctxFrame (sliceToList ctx) (chunks.flatMap sliceToList)))
        (bytesToList r)) :
    (do
      let (_, sig) ← BlincsHost.blincs.host.SigningKey.assemble_once self ws r x out
      let init ← blincs_verify.VerifyingKey.verifier self.vk ctx sig
      match init with
      | .Err e => ok (core.result.Result.Err e)
      | .Ok v =>
        let v1 ← BlincsStreamingProof.feedVerifier v chunks
        blincs_verify.Verifier.verify v1) ⦃ res =>
      res = core.result.Result.Ok () ⦄ := by
  refine res_bind (host_assemble_once_spec hCoreHost self hsk ws hws r x out hout_len) ?_
  rintro ⟨ws', sig⟩ ⟨_hws', hsig_l, hsh, hp, hr, hfors_sec, hfors_auth, hht_all⟩
  dsimp only at hsig_l hsh hp hr hfors_sec hfors_auth hht_all
  refine res_mono (BlincsStreamingProof.rust_verifying_key_streaming_verifier_iff_spec
    hCoreHost.sign.verify self.vk ctx sig chunks hlen) ?_
  intro res hiff
  apply hiff.mpr
  rw [hsk.vk_valid]
  have hp_len : (bytesToList self.sk.p).length = 32 := by
    unfold bytesToList; simp [self.sk.p.property]
  have hr_len : (bytesToList r).length = 32 := by
    unfold bytesToList; simp [r.property]
  have hsig_list_len : (sliceToList sig).length = (shapeToSpec self.sk.shape).sigLen := by
    unfold sliceToList; simp [hsig_l]
  have hx_eq' : bytesToList x =
      deriveXSpec (bytesToList self.sk.p)
        (blake3Keyed
          (deriveKMsgSpec (bytesToList self.sk.p)
            (vkCommit24 (bytesToList self.sk.p)
              (htNodeSpec (bytesToList self.sk.sk_tree) (bytesToList self.sk.p)
                (self.sk.shape.d.val - 1) 0
                ((shapeToSpec self.sk.shape).heights.getD (self.sk.shape.d.val - 1) 0)
                ((shapeToSpec self.sk.shape).heights.getD (self.sk.shape.d.val - 1) 0) 0)
              (bytesToList self.sk.shape.raw))
            (bytesToList r) (bytesToList self.sk.shape.raw))
          (ctxFrame (sliceToList ctx) (chunks.flatMap sliceToList)))
        (bytesToList r) := by rw [← hsk.vk_valid]; exact hx_eq
  rw [hx_eq'] at hfors_sec hfors_auth hht_all
  exact blincs_spec_any_shape_roundtrip_complete self.sk.shape hsk.shape_valid hsk.shape_canonical
    (bytesToList self.sk.sk_tree) (bytesToList self.sk.p) (bytesToList r)
    (sliceToList ctx) (chunks.flatMap sliceToList) (sliceToList sig)
    (by unfold sliceToList; simp [hctx]) hp_len hr_len hsig_list_len
    hsh hp hr hfors_sec hfors_auth hht_all

/-- Explicit Default `[10, 22]` (`4,916` B) instantiation of Crown Jewel #4a. -/
theorem rust_host_default_10_22_assemble_once_then_verify_roundtrip
    [hHost : Blake3CoreHost] (hCoreHost : Blake3CoreHostSound)
    (self : BlincsHost.blincs.host.SigningKey) (hsk : HostSigningKeyValid self)
    (hdef : bytesToList self.sk.shape.raw = [0x29, 0x16, 0x00, 0x08])
    (ws : BlincsHost.blincs.params.SigningWorkspace) (hws : WorkspaceValid ws)
    (r x : Array Std.U8 32#usize) (out ctx msg : Slice Std.U8)
    (hout_len : out.val.length = 4916)
    (hctx : ctx.val.length ≤ 255)
    (htot : 2 + ctx.val.length + msg.val.length ≤ Usize.max)
    (hx_eq : bytesToList x =
      deriveXSpec (bytesToList self.sk.p)
        (blake3Keyed
          (deriveKMsgSpec (bytesToList self.sk.p) (bytesToList self.vk)
            (bytesToList r) (bytesToList self.sk.shape.raw))
          (ctxFrame (sliceToList ctx) (sliceToList msg)))
        (bytesToList r)) :
    (do
      let (_, sig) ← BlincsHost.blincs.host.SigningKey.assemble_once self ws r x out
      blincs_verify.VerifyingKey.verify self.vk ctx msg sig) ⦃ res =>
      res = core.result.Result.Ok () ⦄ := by
  have hcan := hsk.shape_canonical
  rw [hdef] at hcan
  have hparse_def : shapeFromBytes [0x29, 0x16, 0x00, 0x08] =
      some { raw := [0x29, 0x16, 0x00, 0x08], d := 2, heights := [10, 22, 0, 0], totalHeight := 32 } := by
    decide
  rw [hparse_def] at hcan
  have hsh_eq : shapeToSpec self.sk.shape =
      { raw := [0x29, 0x16, 0x00, 0x08], d := 2, heights := [10, 22, 0, 0], totalHeight := 32 } :=
    (Option.some.inj hcan).symm
  have hsig_4916 : (shapeToSpec self.sk.shape).sigLen = 4916 := by rw [hsh_eq]; decide
  exact rust_host_assemble_once_then_verify_roundtrip hCoreHost self hsk ws hws r x
    out ctx msg (by omega) hctx htot hx_eq

/-- Explicit Embedded `[9, 13]` (`4,756` B) instantiation of Crown Jewel #4a. -/
theorem rust_host_embedded_9_13_assemble_once_then_verify_roundtrip
    [hHost : Blake3CoreHost] (hCoreHost : Blake3CoreHostSound)
    (self : BlincsHost.blincs.host.SigningKey) (hsk : HostSigningKeyValid self)
    (hemb : bytesToList self.sk.shape.raw = [0x25, 0x0D, 0x00, 0x08])
    (ws : BlincsHost.blincs.params.SigningWorkspace) (hws : WorkspaceValid ws)
    (r x : Array Std.U8 32#usize) (out ctx msg : Slice Std.U8)
    (hout_len : out.val.length = 4756)
    (hctx : ctx.val.length ≤ 255)
    (htot : 2 + ctx.val.length + msg.val.length ≤ Usize.max)
    (hx_eq : bytesToList x =
      deriveXSpec (bytesToList self.sk.p)
        (blake3Keyed
          (deriveKMsgSpec (bytesToList self.sk.p) (bytesToList self.vk)
            (bytesToList r) (bytesToList self.sk.shape.raw))
          (ctxFrame (sliceToList ctx) (sliceToList msg)))
        (bytesToList r)) :
    (do
      let (_, sig) ← BlincsHost.blincs.host.SigningKey.assemble_once self ws r x out
      blincs_verify.VerifyingKey.verify self.vk ctx msg sig) ⦃ res =>
      res = core.result.Result.Ok () ⦄ := by
  have hcan := hsk.shape_canonical
  rw [hemb] at hcan
  have hparse_emb : shapeFromBytes [0x25, 0x0D, 0x00, 0x08] =
      some { raw := [0x25, 0x0D, 0x00, 0x08], d := 2, heights := [9, 13, 0, 0], totalHeight := 22 } := by
    decide
  rw [hparse_emb] at hcan
  have hsh_eq : shapeToSpec self.sk.shape =
      { raw := [0x25, 0x0D, 0x00, 0x08], d := 2, heights := [9, 13, 0, 0], totalHeight := 22 } :=
    (Option.some.inj hcan).symm
  have hsig_4756 : (shapeToSpec self.sk.shape).sigLen = 4756 := by rw [hsh_eq]; decide
  exact rust_host_assemble_once_then_verify_roundtrip hCoreHost self hsk ws hws r x
    out ctx msg (by omega) hctx htot hx_eq

/-- **TopCache Export -> Reload Round-Trip (Valid VK succeeds + Preserves `TopCacheValid`;
    Wrong VK Fails Closed with `InvalidCache`):**
    Composes live Rust `TopCache::export_frontier` directly with `TopCache::from_frontier_bytes`! -/
theorem rust_host_top_cache_export_then_reload_roundtrip [host : Blake3CoreHost]
    (hCore : Blake3CoreHostSound)
    (sk : BlincsHost.blincs.params.SecretKey) (hshape : ShapeValid sk.shape)
    (tc : BlincsHost.blincs.one_time.TopCache)
    (htc : TopCacheValid (bytesToList sk.sk_tree) (bytesToList sk.p)
      (sk.shape.d.val - 1) ((shapeToSpec sk.shape).heights.getD (sk.shape.d.val - 1) 0) tc)
    (expected_vk : Array Std.U8 24#usize)
    (hpc_canonical : tc.p_cut.val =
      let h_top := (shapeToSpec sk.shape).heights.getD (sk.shape.d.val - 1) 0
      h_top - (if 6 < h_top then min (h_top - 6) 14 else 0)) :
    let top_l := sk.shape.d.val - 1
    let h_top := (shapeToSpec sk.shape).heights.getD top_l 0
    let true_vk := vkCommit24 (bytesToList sk.p)
      (htNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) top_l 0 h_top h_top 0)
      (bytesToList sk.shape.raw)
    (do
      let frontier_bytes ← BlincsHost.blincs.one_time.TopCache.export_frontier tc
      BlincsHost.blincs.one_time.TopCache.from_frontier_bytes sk expected_vk frontier_bytes) ⦃ res =>
      if bytesToList expected_vk = true_vk then
        ∃ tc', res = core.result.Result.Ok tc' ∧
          TopCacheValid (bytesToList sk.sk_tree) (bytesToList sk.p) top_l h_top tc'
      else
        res = core.result.Result.Err () ⦄ := by
  intro top_l h_top true_vk
  refine res_bind (host_top_cache_export_frontier_spec tc htc) ?_
  rintro fb ⟨hfb_len, hfb_elem⟩
  have hpc_eq : tc.p_cut.val = (if h_top > 6 then h_top - min (h_top - 6) 14 else h_top) := by
    have hpc0 : tc.p_cut.val = h_top - (if 6 < h_top then min (h_top - 6) 14 else 0) := hpc_canonical
    by_cases h6 : 6 < h_top
    · simp only [h6, ↓reduceIte] at hpc0 ⊢; exact hpc0
    · simp only [h6, ↓reduceIte, Nat.sub_zero] at hpc0 ⊢; exact hpc0
  have hlen_canon : fb.val.length =
      2 ^ (h_top - (if h_top > 6 then h_top - min (h_top - 6) 14 else h_top)) * 16 := by
    rw [hfb_len, hpc_eq]
  refine res_mono (host_top_cache_from_frontier_bytes_spec hCore sk hshape expected_vk fb) ?_
  intro res hspec
  have h2 := hspec.2 hlen_canon (by
    intro u hu
    have hu' : u < 2 ^ (h_top - tc.p_cut.val) := by rw [hpc_eq]; exact hu
    rw [hfb_elem u hu', hpc_eq])
  change (if bytesToList expected_vk = true_vk then _ else _) at h2
  by_cases hvk : bytesToList expected_vk = true_vk
  · simp only [hvk, ↓reduceIte] at h2 ⊢
    rcases h2 with ⟨tc', hok, _, htv⟩
    exact ⟨tc', hok, htv⟩
  · simp only [hvk, ↓reduceIte] at h2 ⊢
    exact h2

/-- **TopCache Build-From-Scratch Theorem:**
    Composing live Rust `TreeCtx::new` + `compute_frontier_slice` (for the full top-layer
    frontier `[0 .. 2^cache_h)`) + `reduce_top_cache_upper` produces a valid `TopCache`
    satisfying `TopCacheValid` for ANY top layer height `1 ≤ h_top ≤ 40`
    (covering both `p_cut < 8` and `p_cut ≥ 8`)! -/
theorem rust_host_compute_frontier_then_reduce_valid [host : Blake3CoreHost]
    (hCore : Blake3CoreHostSound)
    (ws : BlincsHost.blincs.params.SigningWorkspace) (hws : WorkspaceValid ws)
    (sk : BlincsHost.blincs.params.SecretKey)
    (top_layer : Std.U8) (h_top p_cut : Std.Usize)
    (nodes : Slice (Array Std.U8 16#usize))
    (hl_lt4 : top_layer.val < 4)
    (hht_pos : 1 ≤ h_top.val) (hht_le40 : h_top.val ≤ 40)
    (hpc_pos : 1 ≤ p_cut.val) (hpc_le : p_cut.val ≤ h_top.val)
    (hch_le14 : h_top.val - p_cut.val ≤ 14)
    (hnodes_len : nodes.val.length = 2 * 2 ^ (h_top.val - p_cut.val)) :
    (do
      let ch ← h_top - p_cut
      let n_front_u ← 1#usize <<< ch
      let (front_s, iback) ←
        core.slice.index.Slice.index_mut
          (core.slice.index.SliceIndexRangeFromUsizeSlice (Array Std.U8 16#usize))
          nodes { start := n_front_u }
      let ctx ← BlincsHost.blincs.one_time.TreeCtx.new sk top_layer 0#u64 (UScalar.cast .U8 h_top)
      let (_, front_s1) ←
        BlincsHost.blincs.one_time.compute_frontier_slice ws sk ctx p_cut 0#usize front_s
      let nodes1 := iback front_s1
      let nodes2 ← BlincsHost.blincs.one_time.reduce_top_cache_upper sk top_layer h_top p_cut nodes1
      ok { p_cut := p_cut, nodes := nodes2 : BlincsHost.blincs.one_time.TopCache }) ⦃ tc =>
      TopCacheValid (bytesToList sk.sk_tree) (bytesToList sk.p) top_layer.val h_top.val tc ⦄ := by
  have hmax := host_usize_max_ge
  have hbits := host_usize_numBits_ge32
  have hnf_le : 2 ^ (h_top.val - p_cut.val) ≤ 2 ^ 14 :=
    Nat.pow_le_pow_right (by omega : 0 < 2) hch_le14
  step as ⟨ch, hch⟩
  step as ⟨n_front_u, hnf_u⟩
  have hnf_val : n_front_u.val = 2 ^ (h_top.val - p_cut.val) := by
    have hsz : 2 ^ 32 ≤ Usize.size := by
      rw [Usize.size, Usize.numBits]
      exact Nat.pow_le_pow_right (by omega : 0 < 2) hbits
    rw [hnf_u, hch, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (by omega)]
  step with core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec
    { start := n_front_u } nodes (by simp; omega)
    as ⟨front_s, iback, _hf_eq, hf_len, hiback⟩
  have hf_l : front_s.val.length = 2 ^ (h_top.val - p_cut.val) := by
    have : front_s.val.length = nodes.val.length - n_front_u.val := by simpa [Slice.length] using hf_len
    omega
  have hht_u8 : (UScalar.cast .U8 h_top).val = h_top.val := by
    rw [UScalar.cast_val_eq]; have : UScalarTy.U8.numBits = 8 := rfl; rw [this]; omega
  step with host_tree_ctx_new_spec hCore sk top_layer 0#u64 (UScalar.cast .U8 h_top)
    hl_lt4 (by omega) (by omega)
    (by rw [hht_u8, show (0#u64).val = 0 from rfl, Nat.zero_add, Nat.one_mul]
        exact Nat.pow_le_pow_right (by omega : 0 < 2) (by omega))
    as ⟨ctx, hctx_l, hctx_t, hctx_hl, hctx_v⟩
  have hsub_bd : ((0#usize).val + front_s.val.length) * 2 ^ p_cut.val ≤ 2 ^ ctx.full_hl.val := by
    rw [hctx_hl, hht_u8, hf_l, show (0#usize).val = 0 from rfl, Nat.zero_add, ← Nat.pow_add,
        show h_top.val - p_cut.val + p_cut.val = h_top.val by omega]
  refine res_bind (host_compute_frontier_slice_spec hCore ws hws sk ctx hctx_v hctx_t p_cut
    0#usize front_s hpc_pos (by rw [hctx_hl, hht_u8]; exact hpc_le) hsub_bd
    (by rw [hf_l, show (0#usize).val = 0 from rfl, Nat.zero_add]; exact hnf_le)) ?_
  rintro ⟨ws1, front_s1⟩ ⟨_hws1, hf1_l, hf1_elem⟩
  dsimp only at hf1_l hf1_elem ⊢
  have hn1_l : (iback front_s1).val.length = 2 * 2 ^ (h_top.val - p_cut.val) := by
    simp [hiback _, hnodes_len]
  have hn1_front : ∀ u (hu : u < 2 ^ (h_top.val - p_cut.val)),
      bytesToList ((iback front_s1).val[2 ^ (h_top.val - p_cut.val) + u]'(by rw [hn1_l]; omega)) =
        htNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) top_layer.val 0 h_top.val p_cut.val u := by
    intro u hu
    have hget : (iback front_s1).val[2 ^ (h_top.val - p_cut.val) + u]'(by rw [hn1_l]; omega) =
        (nodes.val.setSlice! n_front_u.val front_s1.val)[n_front_u.val + u]'(by
          rw [List.length_setSlice!, hnodes_len]; omega) := by simp [hiback _, hnf_val]
    rw [hget, List.getElem_setSlice!_middle nodes.val front_s1.val n_front_u.val (n_front_u.val + u)
      ⟨by omega, by rw [hf1_l, hf_l]; omega, by rw [hnodes_len]; omega⟩]
    have h1 := hf1_elem u (by rw [hf_l]; exact hu)
    simpa [Nat.add_sub_cancel_left, hctx_l, hctx_hl, hht_u8] using h1
  refine res_bind (host_reduce_top_cache_upper_spec hCore sk top_layer h_top p_cut (iback front_s1)
    hl_lt4 hht_pos hht_le40 hpc_pos hpc_le hch_le14 hn1_l hn1_front) ?_
  rintro nodes2 ⟨hn2_l, hn2_e⟩
  apply wp_ok
  exact ⟨hpc_pos, hpc_le, hch_le14, hn2_l, hn2_e⟩

end BlincsHostSignerProof
