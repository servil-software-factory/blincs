/-
  HostContract.lean — Parametric `blake3-servil-core` (`0.21.0`) host SIMD contract
  (`Blake3CoreHostSound`), its constructive non-vacuity witness
  (`blake3_core_host_sound_inhabited`), and reusable workspace/slice/PRF lemmas for the
  live-extracted `--features std` host wide-SIMD signer (`BlincsHostVerify`).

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

open Aeneas Aeneas.Std Result ControlFlow Error
open BlincsSpec BlincsSignerSpec BlincsFlagshipProof BlincsShapeProof
open BlincsServilVerifyProof BlincsServilSignerProof

set_option linter.concreteInstances false
set_option warn.classDefReducibility false
set_option maxHeartbeats 1600000

namespace BlincsHostProof

/-! ### 1. Upstream `blake3-servil-core` Host SIMD Contract (`Blake3CoreHostSound`) -/

/-- Parametric functional soundness contract extending `Blake3CoreSignSound` with the 1
    additional public `blake3-servil-core` (`0.21.0`) batch API invoked by host wide-SIMD
    signing loops: `Compressor::compress_many_32_sequential_trunc16`. -/
structure Blake3CoreHostSound [host : Blake3CoreHost] where
  sign : @Blake3CoreSignSound host.toBlake3CoreSignHost
  compressor_compress_many_32_sequential_trunc16_keyed :
    ∀ c k (pairs : Slice (Array Std.U8 32#usize)) (base_ctr : Std.U64)
      (out : Slice (Array Std.U8 16#usize)),
      sign.verify.CompSpec c (.keyed k) →
      out.val.length = pairs.val.length →
      base_ctr.val + pairs.val.length ≤ 2 ^ 64 →
      host.compressor_compress_many_32_sequential_trunc16 c pairs base_ctr out ⦃ out' =>
        ∃ (hout : out'.val.length = pairs.val.length),
        ∀ i (hi : i < pairs.val.length),
          bytesToList (out'.val[i]'(by omega)) =
            thash16 k (bytesToList (pairs.val[i]'hi)) 32 (UInt64.ofNat (base_ctr.val + i)) ⦄

/-- Constructive non-vacuity witness: `Blake3CoreHostSound` is inhabited using strictly
    standard Lean axioms (`[propext, Classical.choice, Quot.sound]`). -/
theorem blake3_core_host_sound_inhabited :
    ∃ (host : Blake3CoreHost), Nonempty (@Blake3CoreHostSound host) := by
  obtain ⟨signHost, ⟨hSign⟩⟩ := blake3_core_sign_sound_inhabited
  let hostHost : Blake3CoreHost :=
    { toBlake3CoreSignHost := signHost
      compressor_compress_many_32_sequential_trunc16 := fun c pairs base_ctr out =>
        if hbd : base_ctr.val + pairs.val.length ≤ 2 ^ 64 then
          let ctrsList : List Std.U64 :=
            (List.finRange pairs.val.length).map fun i =>
              UScalar.ofNatCore (base_ctr.val + i.val) (by
                have hi := i.isLt
                have hnb : UScalarTy.U64.numBits = 64 := rfl
                rw [hnb]; omega)
          have hlen : ctrsList.length ≤ Usize.max := by
            have h1 : ctrsList.length = pairs.val.length := by simp [ctrsList]
            rw [h1]; exact pairs.property
          signHost.compressor_compress_many_at_trunc16 c pairs (Slice.from ctrsList hlen) out
        else
          fail .panic }
  refine ⟨hostHost, ⟨@Blake3CoreHostSound.mk hostHost hSign ?_⟩⟩
  intro c k pairs base_ctr out hc hout hbd
  change (if hbd' : base_ctr.val + pairs.val.length ≤ 2 ^ 64 then _ else fail .panic) ⦃ _ => _ ⦄
  simp only [hbd, ↓reduceDIte]
  let ctrsList : List Std.U64 :=
    (List.finRange pairs.val.length).map fun i =>
      UScalar.ofNatCore (base_ctr.val + i.val) (by
        have hi := i.isLt
        have hnb : UScalarTy.U64.numBits = 64 := rfl
        rw [hnb]; omega)
  have hlen : ctrsList.length ≤ Usize.max := by
    have h1 : ctrsList.length = pairs.val.length := by simp [ctrsList]
    rw [h1]; exact pairs.property
  have hspec := @hSign.verify.compressor_compress_many_at_trunc16_keyed 32#usize c k pairs
    (Slice.from ctrsList hlen) out hc (by decide) (by simp [ctrsList]) hout
  step with hspec as ⟨out', hout', helem⟩
  refine ⟨hout', fun i hi => ?_⟩
  have h1 := helem i hi
  have hctr_i : u64ToUInt64 ((Slice.from ctrsList hlen).val[i]'(by simp [ctrsList]; omega)) =
      UInt64.ofNat (base_ctr.val + i) := by
    simp only [Slice.from_val, ctrsList, List.getElem_map, List.getElem_finRange]
    apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (UScalar.ofNatCore (base_ctr.val + i) _).val = (base_ctr.val + i) % 2 ^ 64
    rw [UScalar.ofNatCore_val_eq]
    exact (Nat.mod_eq_of_lt (by omega)).symm
  rw [hctr_i] at h1
  exact h1

/-! ### 2. Reusable Slice / Flatten / Chunk / Workspace Lemmas -/

/-- Well-formed `SigningWorkspace` invariant (`32,768` node slots = `2 * 16,384`, `4,096` counter slots). -/
def WorkspaceValid (ws : BlincsHost.blincs.params.SigningWorkspace) : Prop :=
  ws.nodes.val.length = 32768 ∧ ws.ctrs.val.length = 4096

theorem flatMap_arr_len {N : Std.Usize} (xs : List (Array Std.U8 N)) :
    (xs.flatMap Array.val).length = xs.length * N.val := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Array.property, ih]
    rw [Nat.succ_mul, Nat.add_comm]

theorem flatMap_arr16_getElem (xs : List (Array Std.U8 16#usize)) (i : Nat)
    (hi : i < (xs.flatMap Array.val).length) :
    (xs.flatMap Array.val)[i]'hi =
      (xs[i / 16]'(by
        rw [flatMap_arr_len] at hi
        have h16 : (16#usize).val = 16 := rfl
        rw [h16] at hi; omega)).val[i % 16]'(by
        rw [Array.property]; have h16 : (16#usize).val = 16 := rfl; rw [h16]; omega) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    have ha : a.val.length = 16 := a.property
    simp only [List.flatMap_cons] at hi ⊢
    by_cases h16 : i < 16
    · have hlt : i < a.val.length := by omega
      rw [List.getElem_append_left hlt]
      have hd : i / 16 = 0 := Nat.div_eq_of_lt h16
      have hm : i % 16 = i := Nat.mod_eq_of_lt h16
      simp [hd, hm]
    · have hge : a.val.length ≤ i := by omega
      rw [List.getElem_append_right hge]
      have hhi' : i - a.val.length < (t.flatMap Array.val).length := by
        rw [List.length_append] at hi; omega
      rw [ih (i - a.val.length) hhi']
      have hsub_div : (i - a.val.length) / 16 + 1 = i / 16 := by omega
      have hsub_mod : (i - a.val.length) % 16 = i % 16 := by omega
      have hidx : i / 16 = (i - a.val.length) / 16 + 1 := hsub_div.symm
      simp only [hidx, List.getElem_cons_succ, ha]
      congr 1; omega

theorem flatMap_arr16_drop_take32 (xs : List (Array Std.U8 16#usize)) (k : Nat)
    (hk : 2 * k + 1 < xs.length) :
    ((xs.flatMap Array.val).drop (k * 32)).take 32 =
      (xs[2 * k]'(by omega)).val ++ (xs[2 * k + 1]'hk).val := by
  have hlen_f : (xs.flatMap Array.val).length = xs.length * 16 := by
    rw [flatMap_arr_len]; rfl
  apply List.ext_getElem
  · simp [List.length_take, List.length_drop, hlen_f, Array.property]; omega
  · intro j hj1 hj2
    have hj32 : j < 32 := by
      have : ((xs[2 * k]'(by omega)).val ++ (xs[2 * k + 1]'hk).val).length = 32 := by
        simp [Array.property]
      omega
    rw [List.getElem_take, List.getElem_drop, flatMap_arr16_getElem]
    by_cases hj16 : j < 16
    · have ha : (xs[2 * k]'(by omega)).val.length = 16 := (xs[2 * k]'(by omega)).property
      rw [List.getElem_append_left (by omega)]
      have hd : (k * 32 + j) / 16 = 2 * k := by omega
      have hm : (k * 32 + j) % 16 = j := by omega
      simp [hd, hm]
    · have ha : (xs[2 * k]'(by omega)).val.length = 16 := (xs[2 * k]'(by omega)).property
      rw [List.getElem_append_right (by omega)]
      have hd : (k * 32 + j) / 16 = 2 * k + 1 := by omega
      have hm : (k * 32 + j) % 16 = j - 16 := by omega
      simp [hd, hm, ha]

theorem flatMap_arr16_drop_take64 (xs : List (Array Std.U8 16#usize)) (k : Nat)
    (hk : 4 * k + 3 < xs.length) :
    ((xs.flatMap Array.val).drop (k * 64)).take 64 =
      (xs[4 * k]'(by omega)).val ++ (xs[4 * k + 1]'(by omega)).val ++
      (xs[4 * k + 2]'(by omega)).val ++ (xs[4 * k + 3]'hk).val := by
  have hlen_f : (xs.flatMap Array.val).length = xs.length * 16 := by
    rw [flatMap_arr_len]; rfl
  apply List.ext_getElem
  · simp [List.length_take, List.length_drop, hlen_f, Array.property]; omega
  · intro j hj1 hj2
    have h0 : (xs[4 * k]'(by omega)).val.length = 16 := (xs[4 * k]'(by omega)).property
    have h1 : (xs[4 * k + 1]'(by omega)).val.length = 16 := (xs[4 * k + 1]'(by omega)).property
    have h2 : (xs[4 * k + 2]'(by omega)).val.length = 16 := (xs[4 * k + 2]'(by omega)).property
    have h3 : (xs[4 * k + 3]'hk).val.length = 16 := (xs[4 * k + 3]'hk).property
    have hj64 : j < 64 := by simp [List.length_append, h0, h1, h2, h3] at hj2; omega
    rw [List.getElem_take, List.getElem_drop, flatMap_arr16_getElem]
    by_cases hlt16 : j < 16
    · simp only [List.append_assoc]
      rw [List.getElem_append_left (by omega)]
      have hd : (k * 64 + j) / 16 = 4 * k := by omega
      have hm : (k * 64 + j) % 16 = j := by omega
      simp [hd, hm]
    · by_cases hlt32 : j < 32
      · simp only [List.append_assoc]
        rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
        have hd : (k * 64 + j) / 16 = 4 * k + 1 := by omega
        have hm : (k * 64 + j) % 16 = j - 16 := by omega
        simp [hd, hm, h0]
      · by_cases hlt48 : j < 48
        · simp only [List.append_assoc]
          rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
              List.getElem_append_left (by omega)]
          have hd : (k * 64 + j) / 16 = 4 * k + 2 := by omega
          have hm : (k * 64 + j) % 16 = j - 16 - 16 := by omega
          simp [hd, hm, h0, h1]
        · simp only [List.append_assoc]
          rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
              List.getElem_append_right (by omega)]
          have hd : (k * 64 + j) / 16 = 4 * k + 3 := by omega
          have hm : (k * 64 + j) % 16 = j - 16 - 16 - 16 := by omega
          simp [hd, hm, h0, h1, h2]

/-- Exact spec for `src.as_flattened().as_chunks::<32>()` on an even-length slice of 16-byte nodes. -/
theorem host_as_chunks32_spec (src : Slice (Array Std.U8 16#usize)) (np : Nat)
    (hlen : src.val.length = 2 * np) (hbound : np * 32 ≤ Usize.max) :
    (do
      let s ← BlincsHost.blincs.core.slice.SliceArray.as_flattened src
      BlincsHost.blincs.core.slice.Slice.as_chunks 32#usize s) ⦃ p =>
      ∃ (hp : p.1.val.length = np),
      ∀ k (hk : k < np),
        bytesToList (p.1.val[k]'(by omega)) =
          bytesToList (src.val[2 * k]'(by omega)) ++ bytesToList (src.val[2 * k + 1]'(by omega)) ⦄ := by
  have hfl_len : (src.val.flatMap Array.val).length = np * 32 := by
    rw [flatMap_arr_len, hlen]; have h16 : (16#usize).val = 16 := rfl; rw [h16]; omega
  have hfl_ok : BlincsHost.blincs.core.slice.SliceArray.as_flattened src ⦃ s =>
      s.val = src.val.flatMap Array.val ⦄ := by
    unfold BlincsHost.blincs.core.slice.SliceArray.as_flattened
      _root_.blincs_verify.core.slice.SliceArray.as_flattened
    have hle : (src.val.flatMap Array.val).length ≤ Usize.max := by omega
    simp only [hle, ↓reduceDIte]; apply wp_ok; simp [Slice.from_val]
  step with hfl_ok as ⟨s, hs⟩
  unfold BlincsHost.blincs.core.slice.Slice.as_chunks
    _root_.blincs_verify.core.slice.Slice.as_chunks
  have h32 : 0 < (32#usize).val := by decide
  simp only [h32, ↓reduceDIte]; apply wp_ok
  have hcl := BlincsVerifyCoreHelpers.chunkListAux_lengths 32#usize h32 s.val
  have h32v : (32#usize).val = 32 := rfl
  have hlen1 : (BlincsVerifyCoreHelpers.chunkListAux 32#usize h32 s.val).1.length = np := by
    rw [hcl.1, hs, hfl_len, h32v]; omega
  refine ⟨by simpa [Slice.from_val] using hlen1, fun k hk => ?_⟩
  have hg := BlincsVerifyCoreHelpers.chunkListAux_fst_getElem 32#usize h32 s.val k (by omega)
  have hval : ((BlincsVerifyCoreHelpers.chunkListAux 32#usize h32 s.val).1[k]'(by omega)).val =
      (src.val[2 * k]'(by omega)).val ++ (src.val[2 * k + 1]'(by omega)).val := by
    rw [hg, hs, h32v]; exact flatMap_arr16_drop_take32 src.val k (by omega)
  unfold bytesToList
  dsimp only
  simp only [Slice.from_val]
  rw [hval, List.map_append]

/-- Exact spec for `src.as_flattened().as_chunks::<64>()` on a 4-multiple slice of 16-byte nodes. -/
theorem host_as_chunks64_spec (src : Slice (Array Std.U8 16#usize)) (tot : Nat)
    (hlen : src.val.length = 4 * tot) (hbound : tot * 64 ≤ Usize.max) :
    (do
      let s ← BlincsHost.blincs.core.slice.SliceArray.as_flattened src
      BlincsHost.blincs.core.slice.Slice.as_chunks 64#usize s) ⦃ p =>
      ∃ (hp : p.1.val.length = tot),
      ∀ k (hk : k < tot),
        bytesToList (p.1.val[k]'(by omega)) =
          bytesToList (src.val[4 * k]'(by omega)) ++
          bytesToList (src.val[4 * k + 1]'(by omega)) ++
          bytesToList (src.val[4 * k + 2]'(by omega)) ++
          bytesToList (src.val[4 * k + 3]'(by omega)) ⦄ := by
  have hfl_len : (src.val.flatMap Array.val).length = tot * 64 := by
    rw [flatMap_arr_len, hlen]; have h16 : (16#usize).val = 16 := rfl; rw [h16]; omega
  have hfl_ok : BlincsHost.blincs.core.slice.SliceArray.as_flattened src ⦃ s =>
      s.val = src.val.flatMap Array.val ⦄ := by
    unfold BlincsHost.blincs.core.slice.SliceArray.as_flattened
      _root_.blincs_verify.core.slice.SliceArray.as_flattened
    have hle : (src.val.flatMap Array.val).length ≤ Usize.max := by omega
    simp only [hle, ↓reduceDIte]; apply wp_ok; simp [Slice.from_val]
  step with hfl_ok as ⟨s, hs⟩
  unfold BlincsHost.blincs.core.slice.Slice.as_chunks
    _root_.blincs_verify.core.slice.Slice.as_chunks
  have h64 : 0 < (64#usize).val := by decide
  simp only [h64, ↓reduceDIte]; apply wp_ok
  have hcl := BlincsVerifyCoreHelpers.chunkListAux_lengths 64#usize h64 s.val
  have h64v : (64#usize).val = 64 := rfl
  have hlen1 : (BlincsVerifyCoreHelpers.chunkListAux 64#usize h64 s.val).1.length = tot := by
    rw [hcl.1, hs, hfl_len, h64v]; omega
  refine ⟨by simpa [Slice.from_val] using hlen1, fun k hk => ?_⟩
  have hg := BlincsVerifyCoreHelpers.chunkListAux_fst_getElem 64#usize h64 s.val k (by omega)
  have hval : ((BlincsVerifyCoreHelpers.chunkListAux 64#usize h64 s.val).1[k]'(by omega)).val =
      (src.val[4 * k]'(by omega)).val ++ (src.val[4 * k + 1]'(by omega)).val ++
      (src.val[4 * k + 2]'(by omega)).val ++ (src.val[4 * k + 3]'(by omega)).val := by
    rw [hg, hs, h64v]; exact flatMap_arr16_drop_take64 src.val k (by omega)
  unfold bytesToList
  dsimp only
  simp only [Slice.from_val]
  rw [hval, List.map_append, List.map_append, List.map_append]

/-! ### 3. Compressor, Workspace `split_halves`, and Dual-PRF Range Lemmas -/

private theorem host_compressor_new_keyed_wp [host : Blake3CoreHost]
    (hCore : Blake3CoreHostSound) (k : Array Std.U8 32#usize) :
    BlincsHost.blincs.blake3_servil_core.throughput.Compressor.new
      (BlincsHost.blincs.blake3_servil_core.Mode.Keyed k) ⦃ c =>
      hCore.sign.verify.CompSpec c (.keyed (bytesToList k)) ⦄ :=
  hCore.sign.verify.compressor_new_keyed k

theorem host_pub_bulk_spec [host : Blake3CoreHost] (hCore : Blake3CoreHostSound)
    (sk : BlincsHost.blincs.params.SecretKey) :
    BlincsHost.blincs.params.SecretKey.pub_bulk sk ⦃ c =>
      hCore.sign.verify.CompSpec c (.keyed (bytesToList sk.p)) ⦄ := by
  unfold BlincsHost.blincs.params.SecretKey.pub_bulk
  exact host_compressor_new_keyed_wp hCore sk.p

theorem host_pub_on_core_spec [host : Blake3CoreHost] (hCore : Blake3CoreHostSound)
    (sk : BlincsHost.blincs.params.SecretKey) :
    BlincsHost.blincs.params.SecretKey.pub_on_core sk ⦃ c =>
      hCore.sign.verify.CompSpec c (.keyed (bytesToList sk.p)) ⦄ := by
  unfold BlincsHost.blincs.params.SecretKey.pub_on_core
  step with host_compressor_new_keyed_wp hCore sk.p as ⟨c, hc⟩
  exact hCore.sign.verify.compressor_on_this_core c _ hc

theorem host_sk_tree_hasher_spec [host : Blake3CoreHost] (hCore : Blake3CoreHostSound)
    (sk : BlincsHost.blincs.params.SecretKey) (bulk : Bool) :
    BlincsHost.blincs.params.SecretKey.sk_tree_hasher sk bulk ⦃ c =>
      hCore.sign.verify.CompSpec c (.keyed (bytesToList sk.sk_tree)) ⦄ := by
  unfold BlincsHost.blincs.params.SecretKey.sk_tree_hasher
  step with host_compressor_new_keyed_wp hCore sk.sk_tree as ⟨c, hc⟩
  cases bulk
  · exact hCore.sign.verify.compressor_on_this_core c _ hc
  · apply wp_ok; exact hc

theorem host_half_nodes_spec [Blake3CoreHost] :
    BlincsHost.blincs.params.SigningWorkspace.HALF_NODES ⦃ r => r = 16384#usize ⦄ := by
  unfold BlincsHost.blincs.params.SigningWorkspace.HALF_NODES
    BlincsHost.blincs.blincs_verify.shape.WOTS_LEN _root_.blincs_verify.shape.WOTS_LEN
  simp only [bind_ok]
  step as ⟨r, hr⟩
  apply UScalar.eq_of_val_eq
  have : (16384#usize).val = 16384 := rfl
  omega

theorem host_split_halves_spec [Blake3CoreHost]
    (ws : BlincsHost.blincs.params.SigningWorkspace) (hws : WorkspaceValid ws) :
    BlincsHost.blincs.params.SigningWorkspace.split_halves ws ⦃ p =>
      p.1.1.val = ws.nodes.val.take 16384 ∧
      p.1.2.1.val = ws.nodes.val.drop 16384 ∧
      p.1.2.2 = ws.ctrs ∧
      p.1.1.val.length = 16384 ∧
      p.1.2.1.val.length = 16384 ∧
      p.1.2.2.val.length = 4096 ∧
      ∀ a' b' c', a'.val.length = 16384 → b'.val.length = 16384 → c'.val.length = 4096 →
        (p.2 (a', b', c')).nodes.val = a'.val ++ b'.val ∧
        (p.2 (a', b', c')).ctrs = c' ∧
        WorkspaceValid (p.2 (a', b', c')) ⦄ := by
  unfold BlincsHost.blincs.params.SigningWorkspace.split_halves
  step with host_half_nodes_spec as ⟨hn, hhn⟩
  subst hhn
  have h16k : (16384#usize).val ≤ ws.nodes.val.length := by
    have : (16384#usize).val = 16384 := rfl; rw [hws.1]; omega
  step as ⟨a, b, split_back, ha_len, hb_len, ha_eq, hb_eq, hback⟩
  refine ⟨ha_eq, hb_eq, by simpa [Slice.length] using ha_len,
    by have : ws.nodes.length = 32768 := hws.1; simpa [Slice.length, this] using hb_len,
    hws.2, fun a' b' c' ha' hb' hc' => ?_⟩
  have hbn : (split_back (a', b')).val = a'.val ++ b'.val :=
    (hback a' b' (by simpa [Slice.length] using ha')
      (by have : ws.nodes.length = 32768 := hws.1; simpa [Slice.length, this] using hb')).1
  refine ⟨hbn, ?_, hc'⟩
  rw [hbn, List.length_append, ha', hb']

theorem flatMap_arr32_len_h (xs : List (Array Std.U8 32#usize)) :
    (xs.flatMap Array.val).length = xs.length * 32 := by
  rw [flatMap_arr_len]; rfl

theorem flatMap_arr32_getElem_h (xs : List (Array Std.U8 32#usize)) (i : Nat)
    (hi : i < (xs.flatMap Array.val).length) :
    (xs.flatMap Array.val)[i]'hi =
      (xs[i / 32]'(by rw [flatMap_arr32_len_h] at hi; omega)).val[i % 32]'(by
        rw [Array.property]; have : (32#usize).val = 32 := rfl; rw [this]; omega) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    have ha : a.val.length = 32 := a.property
    simp only [List.flatMap_cons] at hi ⊢
    by_cases h32 : i < 32
    · rw [List.getElem_append_left (by omega)]
      simp [Nat.div_eq_of_lt h32, Nat.mod_eq_of_lt h32]
    · rw [List.getElem_append_right (by omega)]
      have hhi' : i - a.val.length < (t.flatMap Array.val).length := by
        rw [List.length_append] at hi; omega
      rw [ih (i - a.val.length) hhi']
      have hidx : i / 32 = (i - a.val.length) / 32 + 1 := by omega
      simp only [hidx, List.getElem_cons_succ, ha]
      congr 1; omega

theorem flatMap_arr32_drop_take16_h (xs : List (Array Std.U8 32#usize)) (k : Nat)
    (hk : k / 2 < xs.length) :
    ((xs.flatMap Array.val).drop (k * 16)).take 16 =
      if k % 2 = 0 then (xs[k / 2]'hk).val.take 16 else (xs[k / 2]'hk).val.drop 16 := by
  have hlen_f : (xs.flatMap Array.val).length = xs.length * 32 := flatMap_arr32_len_h xs
  have ha : (xs[k / 2]'hk).val.length = 32 := (xs[k / 2]'hk).property
  by_cases hev : k % 2 = 0
  · simp only [hev, ↓reduceIte]
    apply List.ext_getElem
    · simp [List.length_take, List.length_drop, hlen_f, ha]; omega
    · intro j hj1 hj2
      have hj16 : j < 16 := by simp [List.length_take, ha] at hj2; omega
      rw [List.getElem_take, List.getElem_drop, flatMap_arr32_getElem_h, List.getElem_take]
      have hd : (k * 16 + j) / 32 = k / 2 := by omega
      have hm : (k * 16 + j) % 32 = j := by omega
      simp [hd, hm]
  · simp only [hev, ↓reduceIte]
    apply List.ext_getElem
    · simp [List.length_take, List.length_drop, hlen_f, ha]; omega
    · intro j hj1 hj2
      have hj16 : j < 16 := by simp [List.length_drop, ha] at hj2; omega
      rw [List.getElem_take, List.getElem_drop, flatMap_arr32_getElem_h, List.getElem_drop]
      have hd : (k * 16 + j) / 32 = k / 2 := by omega
      have hm : (k * 16 + j) % 32 = 16 + j := by omega
      simp [hd, hm]

/-- Shared specification for `as_flattened_mut` + `as_chunks_mut::<32>` + `compress_counter_range`
    used identically by `SecretKey::fors_prf_range` and `SecretKey::wots_prf_range`. -/
theorem host_prf_range_core_spec [host : Blake3CoreHost] (hCore : Blake3CoreHostSound)
    (sk : BlincsHost.blincs.params.SecretKey) (bulk : Bool) (ctr_m : Result Std.U64)
    (base_nat : Nat)
    (hctr_m : ctr_m ⦃ c => c.val = base_nat ⦄)
    (out : Slice (Array Std.U8 16#usize)) (M : Nat)
    (hlen : out.val.length = 2 * M) (hM_le : 32 * M ≤ Usize.max)
    (hctr_bd : base_nat + M ≤ 2 ^ 64) :
    (do
      let i := Slice.len out
      let left_val ← i % 2#usize
      massert (left_val = 0#usize)
      let (s, as_flattened_mut_back) ← BlincsHost.blincs.core.slice.SliceArray.as_flattened_mut out
      let ((pairs, rem), as_chunks_mut_back) ←
        BlincsHost.blincs.core.slice.Slice.as_chunks_mut 32#usize s
      let b ← core.slice.Slice.is_empty rem
      massert b
      let c ← BlincsHost.blincs.params.SecretKey.sk_tree_hasher sk bulk
      let s1 ← lift (Array.to_slice (Std.Array.empty Std.U8))
      let base_ctr ← ctr_m
      let pairs1 ←
        BlincsHost.blincs.blake3_servil_core.throughput.Compressor.compress_counter_range
          c s1 base_ctr pairs
      let s2 := as_chunks_mut_back (pairs1, rem)
      ok (as_flattened_mut_back s2)) ⦃ out' =>
      ∃ (hout' : out'.val.length = 2 * M),
      ∀ k (hk : k < 2 * M),
        bytesToList (out'.val[k]'(by omega)) =
          if k % 2 == 0 then prfPairLo (bytesToList sk.sk_tree) (base_nat + k / 2)
          else prfPairHi (bytesToList sk.sk_tree) (base_nat + k / 2) ⦄ := by
  dsimp only
  step as ⟨left_val, hlv_eq⟩
  have hlv0 : left_val = 0#usize := by
    apply UScalar.eq_of_val_eq
    have hlen_i : (Slice.len out).val = 2 * M := by simpa [Slice.length] using hlen
    rw [hlv_eq, hlen_i]; simp
  simp only [hlv0, massert, ↓reduceIte, bind_ok]
  have hfl_len : (out.val.flatMap Array.val).length = 32 * M := by
    rw [flatMap_arr_len, hlen]; have h16 : (16#usize).val = 16 := rfl; rw [h16]; omega
  have hflat_ok : BlincsHost.blincs.core.slice.SliceArray.as_flattened_mut out ⦃ p =>
      p.1.val.length = 32 * M ∧
      ∀ flat' : Slice Std.U8, flat'.val.length = 32 * M →
        ∃ (_ : (p.2 flat').val.length = 2 * M),
        ∀ k (hk : k < 2 * M),
          ((p.2 flat').val[k]'(by omega)).val = (flat'.val.drop (k * 16)).take 16 ⦄ := by
    unfold BlincsHost.blincs.core.slice.SliceArray.as_flattened_mut
      _root_.blincs.core.slice.SliceArray.as_flattened_mut
    have hle : (out.val.flatMap Array.val).length ≤ Usize.max := by omega
    simp only [hle, ↓reduceDIte]; apply wp_ok
    refine ⟨by simpa [Slice.from_val] using hfl_len, fun flat' hfl' => ?_⟩
    have h16 : 0 < (16#usize).val := by decide
    simp only [h16, ↓reduceDIte, Slice.from_val]
    have hcl := (BlincsVerifyCoreHelpers.chunkListAux_lengths 16#usize h16 flat'.val).1
    have h16v : (16#usize).val = 16 := rfl
    have hcl_m : (BlincsVerifyCoreHelpers.chunkListAux 16#usize h16 flat'.val).1.length = 2 * M := by
      rw [hcl, hfl', h16v]; omega
    refine ⟨hcl_m, fun k hk => ?_⟩
    have hg := BlincsVerifyCoreHelpers.chunkListAux_fst_getElem 16#usize h16 flat'.val k (by omega)
    simpa [h16v] using hg
  step with hflat_ok as ⟨s, flat_back, hs_len, hflat_back⟩
  have hchunks_ok : BlincsHost.blincs.core.slice.Slice.as_chunks_mut 32#usize s ⦃ p =>
      p.1.1.val.length = M ∧ p.1.2.val = [] ∧
      ∀ (pairs' : Slice (Array Std.U8 32#usize)), pairs'.val.length = M →
        (p.2 (pairs', p.1.2)).val = pairs'.val.flatMap Array.val ⦄ := by
    unfold BlincsHost.blincs.core.slice.Slice.as_chunks_mut
      _root_.blincs.core.slice.Slice.as_chunks_mut
    have h32 : 0 < (32#usize).val := by decide
    simp only [h32, ↓reduceDIte]; apply wp_ok
    have hcl := BlincsVerifyCoreHelpers.chunkListAux_lengths 32#usize h32 s.val
    have h32v : (32#usize).val = 32 := rfl
    have hrem0 : (BlincsVerifyCoreHelpers.chunkListAux 32#usize h32 s.val).2.length = 0 := by
      rw [hcl.2, hs_len, h32v]; omega
    have hrem_nil : (BlincsVerifyCoreHelpers.chunkListAux 32#usize h32 s.val).2 = [] :=
      List.eq_nil_of_length_eq_zero hrem0
    refine ⟨by simp [Slice.from_val, hcl.1, hs_len, h32v], by simp [Slice.from_val, hrem_nil], fun pairs' hp' => ?_⟩
    dsimp only
    split
    · simp [Slice.from_val, hrem_nil]
    · next hnot =>
      exfalso; apply hnot
      simp only [Slice.from_val, hrem_nil, List.append_nil, flatMap_arr32_len_h, hp']
      omega
  step with hchunks_ok as ⟨pairs, rem, chunks_back, hp_len, hrem_nil, hchunks_back⟩
  have hemp_ok : core.slice.Slice.is_empty rem = ok true := by
    unfold core.slice.Slice.is_empty
    simp [hrem_nil]
  rw [hemp_ok, bind_ok]
  simp only [↓reduceIte, bind_ok]
  step with host_sk_tree_hasher_spec hCore sk bulk as ⟨c, hc⟩
  simp only [Std.lift, bind_ok]
  step with hctr_m as ⟨base_ctr, hbase_eq⟩
  step with hCore.sign.compressor_compress_counter_range_keyed c _
    (Std.Array.empty Std.U8).to_slice base_ctr pairs hc (by simp) (by omega) as ⟨pairs1, hp1_len, hp1_elem⟩
  have hs2_val : (chunks_back (pairs1, rem)).val = pairs1.val.flatMap Array.val :=
    hchunks_back pairs1 (by omega)
  have hs2_len : (chunks_back (pairs1, rem)).val.length = 32 * M := by
    rw [hs2_val, flatMap_arr32_len_h]; omega
  obtain ⟨hout_len, hout_elem⟩ := hflat_back (chunks_back (pairs1, rem)) hs2_len
  refine ⟨hout_len, fun k hk => ?_⟩
  have h1 := hout_elem k hk
  rw [hs2_val, flatMap_arr32_drop_take16_h pairs1.val k (by omega)] at h1
  have h2 := hp1_elem (k / 2) (by omega)
  have hemp_val : (Std.Array.empty Std.U8).val = [] :=
    List.eq_nil_of_length_eq_zero (Std.Array.empty Std.U8).property
  have hemp : sliceToList (Std.Array.empty Std.U8).to_slice = [] := by simp [sliceToList, hemp_val]
  have hemp_len : (Std.Array.empty Std.U8).to_slice.val.length = 0 := by simp [hemp_val]
  rw [hemp, hemp_len, hbase_eq] at h2
  unfold bytesToList at h2 ⊢
  rw [h1]
  by_cases hev : k % 2 = 0
  · simp only [hev, beq_self_eq_true, ↓reduceIte, List.map_take, prfPairLo]
    rw [h2]; rfl
  · simp only [hev, beq_iff_eq, ↓reduceIte, List.map_drop, prfPairHi]
    rw [h2]; rfl

theorem rust_host_t_fors_prf_spec (j : Std.U64) (tree : Std.U8) (pair_idx : Std.U16)
    (hj : j.val < 2 ^ 46) (ht : tree.val < 11) (hp : pair_idx.val < 2048) :
    _root_.blincs_verify.shape.t_fors_prf j tree pair_idx ⦃ out =>
      out.val = tForsPrf j.val tree.val pair_idx.val ⦄ := by
  unfold _root_.blincs_verify.shape.t_fors_prf
  have h := rust_shape_t_fors_spec 1#u8 j tree pair_idx (by decide) hj (by omega) (by omega)
  step with h as ⟨out, _, hout⟩
  rw [hout]; rfl

private theorem nat_or_mul_pow2 (q b k : Nat) (hb : b < 2 ^ k) :
    (q * 2 ^ k) ||| b = q * 2 ^ k + b := by
  induction k generalizing b with
  | zero =>
    have hb0 : b = 0 := by omega
    subst hb0; simp
  | succ k ih =>
    have hdiv : (q * 2 ^ (k + 1)) / 2 = q * 2 ^ k := by
      rw [Nat.pow_succ, ← Nat.mul_assoc]; exact Nat.mul_div_cancel _ (by decide)
    have hmod : (q * 2 ^ (k + 1)) % 2 = 0 := by
      rw [Nat.pow_succ, ← Nat.mul_assoc]; exact Nat.mul_mod_left _ 2
    have hb_div : b / 2 < 2 ^ k := by rw [Nat.pow_succ] at hb; omega
    have hrec := ih (b / 2) hb_div
    have hor_div : ((q * 2 ^ (k + 1)) ||| b) / 2 = (q * 2 ^ (k + 1)) / 2 ||| b / 2 := Nat.or_div_two
    have hor_mod : ((q * 2 ^ (k + 1)) ||| b) % 2 = (q * 2 ^ (k + 1)) % 2 ||| b % 2 := Nat.or_mod_two
    have h0or : (0 : Nat) ||| (b % 2) = b % 2 := Nat.zero_or _
    rw [hdiv] at hor_div
    rw [hmod, h0or] at hor_mod
    omega

private theorem or_val_disj_h (a b : Std.U64) (q k : Nat)
    (ha : a.val = q * 2 ^ k) (hb : b.val < 2 ^ k) :
    (a ||| b).val = a.val + b.val := by
  rw [UScalar.val_or, ha]; exact nat_or_mul_pow2 q b.val k hb

theorem res_mono {α : Type _} {m : Result α} {P Q : α → Prop}
    (h : m ⦃ P ⦄) (hpq : ∀ x, P x → Q x) : m ⦃ Q ⦄ := by
  have h1 : (do let x ← m; ok x) ⦃ Q ⦄ := by
    step with h as ⟨x, hx⟩
    exact hpq x hx
  simpa using h1

theorem res_bind {α β : Type _} {m : Result α} {f : α → Result β} {P : α → Prop} {Q : β → Prop}
    (hm : m ⦃ P ⦄) (hf : ∀ a, P a → f a ⦃ Q ⦄) : (do let a ← m; f a) ⦃ Q ⦄ := by
  step with hm as ⟨a, ha⟩
  exact hf a ha

theorem res_bind_eq {α β : Type _} {m1 : Result β} {m : Result α} {f : α → Result β}
    {P : α → Prop} {Q : β → Prop}
    (heq : m1 = (do let a ← m; f a)) (hm : m ⦃ P ⦄) (hf : ∀ a, P a → f a ⦃ Q ⦄) : m1 ⦃ Q ⦄ := by
  rw [heq]; exact res_bind hm hf

theorem std_prod_bind {α β γ δ : Type _} (p : α × β) (f : α → β → Result γ) (g : γ → Result δ) :
    (do let c ← (match p with | (a, b) => f a b); g c) =
    (match p with | (a, b) => do let c ← f a b; g c) := by
  cases p; rfl

theorem rust_host_t_wots_prf_spec (layer : Std.U8) (pos : Std.U64) (pair_idx : Std.U8)
    (hl : layer.val < 4) (hpos : pos.val < 2 ^ 46) (hp : pair_idx.val < 32) :
    _root_.blincs_verify.shape.t_wots_prf layer pos pair_idx ⦃ out =>
      out.val = tWotsPrf layer.val pos.val pair_idx.val ⦄ := by
  unfold _root_.blincs_verify.shape.t_wots_prf BlincsSpec.tWotsPrf
  step*
  have hu64s : U64.size = 2 ^ 64 := by scalar_tac
  have hi1_v : i1.val = 2 ^ 54 := by
    rw [i1_post, hu64s, Nat.shiftLeft_eq]; decide
  have hi2_v : i2.val = hi6 pos.val + 2 ^ 54 := by
    have h := or_val_disj_h i i1 (pos.val / 2 ^ 40) 58 (by rw [i_post]; rfl) (by rw [hi1_v]; decide)
    rw [i2_post, h, i_post, hi1_v]
  have hi3_v : i3.val = 2 ^ 51 := by
    rw [i3_post, hu64s, Nat.shiftLeft_eq]; decide
  have hi4_v : i4.val = hi6 pos.val + 2 ^ 54 + 2 ^ 51 := by
    have hm2 : i2.val = (pos.val / 2 ^ 40 * 16 + 1) * 2 ^ 54 := by
      rw [hi2_v]; unfold hi6; omega
    have h := or_val_disj_h i2 i3 (pos.val / 2 ^ 40 * 16 + 1) 54 hm2 (by rw [hi3_v]; decide)
    rw [i4_post, h, hi2_v, hi3_v]
  have hi5_v : i5.val = layer.val := by
    rw [i5_post, UScalar.cast_val_eq]
    have hnb : UScalarTy.U64.numBits = 64 := rfl
    rw [hnb]; exact Nat.mod_eq_of_lt (by omega)
  have hi6_v : i6.val = layer.val * 2 ^ 49 := by
    rw [i6_post, hi5_v, hu64s, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  have hi7_v : i7.val = hi6 pos.val + 2 ^ 54 + 2 ^ 51 + layer.val * 2 ^ 49 := by
    have hm4 : i4.val = ((pos.val / 2 ^ 40 * 16 + 1) * 8 + 1) * 2 ^ 51 := by
      rw [hi4_v]; unfold hi6; omega
    have h := or_val_disj_h i4 i6 ((pos.val / 2 ^ 40 * 16 + 1) * 8 + 1) 51 hm4 (by rw [hi6_v]; omega)
    rw [i7_post, h, hi4_v, hi6_v]
  have hi9_v : i9.val = lo40 pos.val := by
    rw [i9_post, UScalar.val_and, i8_post, Nat.and_two_pow_sub_one_eq_mod]; rfl
  have hi10_v : i10.val = lo40 pos.val * 2 ^ 5 := by
    rw [i10_post, hi9_v, hu64s, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by unfold lo40; omega)
  have hi11_v : i11.val = hi6 pos.val + 2 ^ 54 + 2 ^ 51 + layer.val * 2 ^ 49 + lo40 pos.val * 2 ^ 5 := by
    have hm7 : i7.val = (((pos.val / 2 ^ 40 * 16 + 1) * 8 + 1) * 4 + layer.val) * 2 ^ 49 := by
      rw [hi7_v]; unfold hi6; omega
    have h := or_val_disj_h i7 i10 (((pos.val / 2 ^ 40 * 16 + 1) * 8 + 1) * 4 + layer.val) 49 hm7
      (by rw [hi10_v]; unfold lo40; omega)
    rw [i11_post, h, hi7_v, hi10_v]
  have hi12_v : i12.val = pair_idx.val := by
    rw [i12_post, UScalar.cast_val_eq]
    have hnb : UScalarTy.U64.numBits = 64 := rfl
    rw [hnb]; exact Nat.mod_eq_of_lt (by omega)
  have hm11 : i11.val = (((((pos.val / 2 ^ 40 * 16 + 1) * 8 + 1) * 4 + layer.val) * 2 ^ 44) + lo40 pos.val) * 2 ^ 5 := by
    rw [hi11_v]; unfold hi6; omega
  have h := or_val_disj_h i11 i12
    (((((pos.val / 2 ^ 40 * 16 + 1) * 8 + 1) * 4 + layer.val) * 2 ^ 44) + lo40 pos.val) 5 hm11
    (by rw [hi12_v]; omega)
  rw [h, hi11_v, hi12_v]; omega

/-- Exact spec for `SecretKey::fors_prf_range` on a `4096`-node buffer (`start_pair = 0`). -/
theorem host_fors_prf_range_spec [host : Blake3CoreHost] (hCore : Blake3CoreHostSound)
    (sk : BlincsHost.blincs.params.SecretKey) (bulk : Bool)
    (j : Std.U64) (tree : Std.U8) (out : Slice (Array Std.U8 16#usize))
    (hj : j.val < 2 ^ 46) (ht : tree.val < 11) (hlen : out.val.length = 4096) :
    BlincsHost.blincs.params.SecretKey.fors_prf_range sk bulk j tree 0#u16 out ⦃ out' =>
      ∃ (hout' : out'.val.length = 4096),
      ∀ k (hk : k < 4096),
        bytesToList (out'.val[k]'(by omega)) =
          forsSecretSpec (bytesToList sk.sk_tree) j.val tree.val k ⦄ := by
  unfold BlincsHost.blincs.params.SecretKey.fors_prf_range
  have hcore := host_prf_range_core_spec hCore sk bulk
    (BlincsHost.blincs.blincs_verify.shape.t_fors_prf j tree 0#u16) (tForsPrf j.val tree.val 0)
    (rust_host_t_fors_prf_spec j tree 0#u16 hj ht (by decide))
    out 2048 hlen (by scalar_tac) (by unfold tForsPrf tFors hi6 lo40; omega)
  exact res_mono hcore fun out' ⟨hout', helem⟩ => by
    refine ⟨hout', fun k hk => ?_⟩
    rw [helem k hk]
    unfold forsSecretSpec
    have hadd : tForsPrf j.val tree.val 0 + k / 2 = tForsPrf j.val tree.val (k / 2) := by
      unfold tForsPrf tFors; omega
    rw [hadd]

/-- Exact spec for `SecretKey::wots_prf_range` on a `count * 64`-node buffer (`start_pair = 0`)
    where `pos_start` is aligned so `pos_start % 2^40 + count ≤ 2^40` (always true for
    aligned power-of-2 tiles `count ≤ 256` since `count ∣ 2^40`). -/
theorem host_wots_prf_range_spec [host : Blake3CoreHost] (hCore : Blake3CoreHostSound)
    (sk : BlincsHost.blincs.params.SecretKey) (bulk : Bool)
    (layer : Std.U8) (pos_start : Std.U64) (out : Slice (Array Std.U8 16#usize)) (count : Nat)
    (hl : layer.val < 4) (hcount : count ≤ 256)
    (hpos_lt : pos_start.val < 2 ^ 46)
    (halign : pos_start.val % 2 ^ 40 + count ≤ 2 ^ 40)
    (hlen : out.val.length = count * 64) :
    BlincsHost.blincs.params.SecretKey.wots_prf_range sk bulk layer pos_start 0#u8 out ⦃ out' =>
      ∃ (hout' : out'.val.length = count * 64),
      ∀ l (hl_lt : l < count) c (hc : c < 64),
        bytesToList (out'.val[l * 64 + c]'(by omega)) =
          wotsStartSpec (bytesToList sk.sk_tree) layer.val (pos_start.val + l) c ⦄ := by
  unfold BlincsHost.blincs.params.SecretKey.wots_prf_range
  have hcore := host_prf_range_core_spec hCore sk bulk
    (BlincsHost.blincs.blincs_verify.shape.t_wots_prf layer pos_start 0#u8) (tWotsPrf layer.val pos_start.val 0)
    (rust_host_t_wots_prf_spec layer pos_start 0#u8 hl hpos_lt (by decide))
    out (count * 32) (by omega) (by scalar_tac) (by unfold tWotsPrf hi6 lo40; omega)
  exact res_mono hcore fun out' ⟨hout', helem⟩ => by
    refine ⟨by omega, fun l hl_lt c hc => ?_⟩
    rw [helem (l * 64 + c) (by omega)]
    unfold wotsStartSpec
    have hmod2 : (l * 64 + c) % 2 = c % 2 := by omega
    have hdiv2 : (l * 64 + c) / 2 = l * 32 + c / 2 := by omega
    have hhi_eq : hi6 (pos_start.val + l) = hi6 pos_start.val := by
      unfold hi6; congr 1; omega
    have hlo_eq : lo40 (pos_start.val + l) = lo40 pos_start.val + l := by
      unfold lo40; omega
    have hadd : tWotsPrf layer.val pos_start.val 0 + (l * 64 + c) / 2 =
        tWotsPrf layer.val (pos_start.val + l) (c / 2) := by
      rw [hdiv2]; unfold tWotsPrf; rw [hhi_eq, hlo_eq]; omega
    simp only [hmod2, hadd]

/-! ### 4. Generic Slice-Copy Helpers (`copy_from_slice` on byte ranges and node ranges) -/

/-- Exact element-wise characterization of `dst[off..off+len].copy_from_slice(src)` on `Slice T`. -/
theorem host_copy_slice_range_spec {T : Type _} (copyInst : core.marker.Copy T)
    (dst src : Slice T) (off len : Std.Usize)
    (hoff : off.val + len.val ≤ dst.val.length) (hsrc : src.val.length = len.val) :
    (do
      let end_ ← off + len
      let (s, iback) ← core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice T) dst { start := off, «end» := end_ }
      let s1 ← core.slice.Slice.copy_from_slice copyInst s src
      ok (iback s1)) ⦃ dst' =>
      ∃ (hdst' : dst'.val.length = dst.val.length),
      (∀ i (hi : i < len.val),
        dst'.val[off.val + i]'(by omega) = src.val[i]'(by omega)) ∧
      (∀ k (hk : k < dst.val.length), (k < off.val ∨ off.val + len.val ≤ k) →
        dst'.val[k]'(by omega) = dst.val[k]'hk) ⦄ := by
  step as ⟨end_, hend⟩
  have hle1 : off.val ≤ end_.val := by omega
  have hle2 : end_.val ≤ dst.val.length := by omega
  step as ⟨s, iback, _hs_eq, hs_len, hiback⟩
  have hs_l : s.val.length = len.val := by simpa [Slice.length, hend] using hs_len
  step as ⟨s1, hs1_eq⟩
  have hback_val : (iback s1).val = dst.val.setSlice! off.val s1.val := by
    rw [hiback s1]; simp [Slice.setSlice!]
  refine ⟨by rw [hback_val, List.length_setSlice!], fun i hi => ?_, fun k hk hout => ?_⟩
  · simp only [hback_val]
    have hget := List.getElem_setSlice!_middle dst.val s1.val off.val (off.val + i)
      ⟨by omega, by rw [hs1_eq, hsrc]; omega, by omega⟩
    rw [hget]; subst hs1_eq; congr 1; omega
  · simp only [hback_val]
    cases hout with
    | inl hlt =>
      exact List.getElem_setSlice!_prefix dst.val s1.val off.val k ⟨hlt, hk⟩
    | inr hge =>
      exact List.getElem_setSlice!_suffix dst.val s1.val off.val k ⟨by rw [hs1_eq, hsrc]; omega, hk⟩

/-- Convenience corollary in terms of `sliceToList` 16-byte chunks. -/
theorem slice_take16_after_copy16 (dst dst' : Slice Std.U8) (node : Array Std.U8 16#usize) (off : Nat)
    (hoff : off + 16 ≤ dst.val.length)
    (hlen : dst'.val.length = dst.val.length)
    (hin : ∀ i (hi : i < 16), dst'.val[off + i]'(by omega) = node.val[i]'(by rw [Array.property]; exact hi))
    (hout : ∀ k (hk : k < dst.val.length), (k < off ∨ off + 16 ≤ k) →
      dst'.val[k]'(by omega) = dst.val[k]'hk) :
    ((sliceToList dst').drop off).take 16 = bytesToList node ∧
    (∀ p, p + 16 ≤ dst.val.length → (p + 16 ≤ off ∨ off + 16 ≤ p) →
      ((sliceToList dst').drop p).take 16 = ((sliceToList dst).drop p).take 16) := by
  constructor
  · apply List.ext_getElem
    · simp [sliceToList, bytesToList, Array.property, hlen]; omega
    · intro i hi1 hi2
      have hi16 : i < 16 := by simp [bytesToList, Array.property] at hi2; exact hi2
      simp only [sliceToList, bytesToList, List.getElem_take, List.getElem_drop, List.getElem_map]
      exact congrArg u8ToUInt8 (hin i hi16)
  · intro p hp hdisj
    apply List.ext_getElem
    · simp [sliceToList, hlen]
    · intro i hi1 hi2
      have hi16 : i < 16 := by simp [sliceToList] at hi2; exact hi2.1
      simp only [sliceToList, List.getElem_take, List.getElem_drop, List.getElem_map]
      exact congrArg u8ToUInt8 (hout (p + i) (by omega) (by omega))

/-- Exact 1-step spec for `src.as_flattened()` on `Slice (Array Std.U8 16#usize)`. -/
theorem host_as_flattened16_spec (src : Slice (Array Std.U8 16#usize))
    (hbound : src.val.length * 16 ≤ Usize.max) :
    BlincsHost.blincs.core.slice.SliceArray.as_flattened src ⦃ s =>
      s.val = src.val.flatMap Array.val ⦄ := by
  unfold BlincsHost.blincs.core.slice.SliceArray.as_flattened
    _root_.blincs_verify.core.slice.SliceArray.as_flattened
  have hle : (src.val.flatMap Array.val).length ≤ Usize.max := by
    rw [flatMap_arr_len]; have h16 : (16#usize).val = 16 := rfl; rw [h16]; omega
  simp only [hle, ↓reduceDIte]; apply wp_ok; simp [Slice.from_val]

/-- Exact 1-step spec for `s.as_chunks::<32>()` when `s.val = src.val.flatMap Array.val`. -/
theorem host_as_chunks32_flat_spec (src : Slice (Array Std.U8 16#usize)) (s : Slice Std.U8) (np : Nat)
    (hs : s.val = src.val.flatMap Array.val) (hlen : src.val.length = 2 * np) :
    BlincsHost.blincs.core.slice.Slice.as_chunks 32#usize s ⦃ p =>
      ∃ (hp : p.1.val.length = np),
      ∀ k (hk : k < np),
        bytesToList (p.1.val[k]'(by omega)) =
          bytesToList (src.val[2 * k]'(by omega)) ++ bytesToList (src.val[2 * k + 1]'(by omega)) ⦄ := by
  have hfl_len : (src.val.flatMap Array.val).length = np * 32 := by
    rw [flatMap_arr_len, hlen]; have h16 : (16#usize).val = 16 := rfl; rw [h16]; omega
  unfold BlincsHost.blincs.core.slice.Slice.as_chunks
    _root_.blincs_verify.core.slice.Slice.as_chunks
  have h32 : 0 < (32#usize).val := by decide
  simp only [h32, ↓reduceDIte]; apply wp_ok
  have hcl := BlincsVerifyCoreHelpers.chunkListAux_lengths 32#usize h32 s.val
  have h32v : (32#usize).val = 32 := rfl
  have hlen1 : (BlincsVerifyCoreHelpers.chunkListAux 32#usize h32 s.val).1.length = np := by
    rw [hcl.1, hs, hfl_len, h32v]; omega
  refine ⟨by simpa [Slice.from_val] using hlen1, fun k hk => ?_⟩
  have hg := BlincsVerifyCoreHelpers.chunkListAux_fst_getElem 32#usize h32 s.val k (by omega)
  have hval : ((BlincsVerifyCoreHelpers.chunkListAux 32#usize h32 s.val).1[k]'(by omega)).val =
      (src.val[2 * k]'(by omega)).val ++ (src.val[2 * k + 1]'(by omega)).val := by
    rw [hg, hs, h32v]; exact flatMap_arr16_drop_take32 src.val k (by omega)
  unfold bytesToList; dsimp only; simp only [Slice.from_val]; rw [hval, List.map_append]

/-- Exact 1-step spec for `s.as_chunks::<64>()` when `s.val = src.val.flatMap Array.val`. -/
theorem host_as_chunks64_flat_spec (src : Slice (Array Std.U8 16#usize)) (s : Slice Std.U8) (tot : Nat)
    (hs : s.val = src.val.flatMap Array.val) (hlen : src.val.length = 4 * tot) :
    BlincsHost.blincs.core.slice.Slice.as_chunks 64#usize s ⦃ p =>
      ∃ (hp : p.1.val.length = tot),
      ∀ k (hk : k < tot),
        bytesToList (p.1.val[k]'(by omega)) =
          bytesToList (src.val[4 * k]'(by omega)) ++
          bytesToList (src.val[4 * k + 1]'(by omega)) ++
          bytesToList (src.val[4 * k + 2]'(by omega)) ++
          bytesToList (src.val[4 * k + 3]'(by omega)) ⦄ := by
  have hfl_len : (src.val.flatMap Array.val).length = tot * 64 := by
    rw [flatMap_arr_len, hlen]; have h16 : (16#usize).val = 16 := rfl; rw [h16]; omega
  unfold BlincsHost.blincs.core.slice.Slice.as_chunks
    _root_.blincs_verify.core.slice.Slice.as_chunks
  have h64 : 0 < (64#usize).val := by decide
  simp only [h64, ↓reduceDIte]; apply wp_ok
  have hcl := BlincsVerifyCoreHelpers.chunkListAux_lengths 64#usize h64 s.val
  have h64v : (64#usize).val = 64 := rfl
  have hlen1 : (BlincsVerifyCoreHelpers.chunkListAux 64#usize h64 s.val).1.length = tot := by
    rw [hcl.1, hs, hfl_len, h64v]; omega
  refine ⟨by simpa [Slice.from_val] using hlen1, fun k hk => ?_⟩
  have hg := BlincsVerifyCoreHelpers.chunkListAux_fst_getElem 64#usize h64 s.val k (by omega)
  have hval : ((BlincsVerifyCoreHelpers.chunkListAux 64#usize h64 s.val).1[k]'(by omega)).val =
      (src.val[4 * k]'(by omega)).val ++ (src.val[4 * k + 1]'(by omega)).val ++
      (src.val[4 * k + 2]'(by omega)).val ++ (src.val[4 * k + 3]'(by omega)).val := by
    rw [hg, hs, h64v]; exact flatMap_arr16_drop_take64 src.val k (by omega)
  unfold bytesToList; dsimp only; simp only [Slice.from_val]
  rw [hval, List.map_append, List.map_append, List.map_append]

/-- Direct 1-line corollary for `dst'.val = dst.val.setSlice! off node.val`. -/
theorem slice_take16_of_setSlice16 (dst dst' : Slice Std.U8) (node : Array Std.U8 16#usize) (off : Nat)
    (hoff : off + 16 ≤ dst.val.length)
    (hval : dst'.val = dst.val.setSlice! off node.val) :
    dst'.val.length = dst.val.length ∧
    ((sliceToList dst').drop off).take 16 = bytesToList node ∧
    (∀ p, p + 16 ≤ dst.val.length → (p + 16 ≤ off ∨ off + 16 ≤ p) →
      ((sliceToList dst').drop p).take 16 = ((sliceToList dst).drop p).take 16) := by
  have hlen : dst'.val.length = dst.val.length := by rw [hval, List.length_setSlice!]
  have hnod : node.val.length = 16 := node.property
  refine ⟨hlen, slice_take16_after_copy16 dst dst' node off hoff hlen ?_ ?_⟩
  · intro i hi
    have hg := List.getElem_setSlice!_middle dst.val node.val off (off + i)
      ⟨by omega, by omega, by omega⟩
    have h1 : dst'.val[off + i]'(by omega) = (dst.val.setSlice! off node.val)[off + i]'(by rw [List.length_setSlice!]; omega) := by
      simp [hval]
    rw [h1, hg]; congr 1; omega
  · intro k hk hout
    have h1 : dst'.val[k]'(by omega) = (dst.val.setSlice! off node.val)[k]'(by rw [List.length_setSlice!]; exact hk) := by
      simp [hval]
    rw [h1]
    cases hout with
    | inl hlt => exact List.getElem_setSlice!_prefix dst.val node.val off k ⟨hlt, hk⟩
    | inr hge => exact List.getElem_setSlice!_suffix dst.val node.val off k ⟨by omega, hk⟩

end BlincsHostProof
