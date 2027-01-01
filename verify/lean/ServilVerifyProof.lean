/-
  ServilVerifyProof.lean — End-to-end Lean 4.36.0 proof closing the `backend.rs` adapter
  seam for `crates/blincs-verify/src/backend.rs` (verifier path).

  Proves that the LIVE-EXTRACTED `Blake3ServilBackend` (`VerifyBackend`, all 15 methods)
  satisfies `VerifyBackendSound` for EVERY `Blake3CoreVerifyHost` satisfying
  `Blake3CoreVerifySound` (the 12-hook functional contract for the pinned
  `blake3-servil-core 0.21.0` public API), plus the constructive non-vacuity
  witness `blake3_core_verify_sound_inhabited`.

  Initialization boundary: in Aeneas's stateless `Result` monad, `initialize() -> ()` has
  type `Result Unit` and carries no global mutable state token. Accordingly `init_ok`
  asserts termination (`⦃ _ => True ⦄`), while runtime initialize-before-use is a
  cross-crate assumption checked by inspecting `backend.rs` and the Rust test suite.
-/
import Aeneas
import BlincsFlagshipVerify
import BlincsSpec
import BackendContract

open Aeneas Aeneas.Std Result ControlFlow Error
open blincs_verify BlincsFlagshipProof

set_option linter.concreteInstances false
set_option warn.classDefReducibility false
set_option maxHeartbeats 1600000

namespace BlincsServilVerifyProof

/-! ### 1. Upstream `blake3-servil-core` Public API Contract (`Blake3CoreVerifySound`) -/

/-- Mathematical BLAKE3 mode tracked by `Blake3CoreVerifySound`. -/
inductive Blake3CoreMode where
  | plain : Blake3CoreMode
  | keyed : List UInt8 → Blake3CoreMode

/-- Parametric functional soundness contract for the 12 public `blake3-servil-core` (`0.21.0`)
    APIs called by `crates/blincs-verify/src/backend.rs` (verifier path).
    In Aeneas's stateless `Result` monad, `init_core : Result Unit` carries no mutable state
    token, so `init_ok` asserts termination (`⦃ _ => True ⦄`) and initialize-before-use is
    an explicit cross-crate assumption on the pinned `blake3-servil-core 0.21.0` boundary
    (see `verify/README.md`). -/
structure Blake3CoreVerifySound [host : Blake3CoreVerifyHost] where
  HashSpec : blake3_servil_core.Hash → List UInt8 → Prop
  CompSpec : blake3_servil_core.throughput.Compressor → Blake3CoreMode → Prop
  TreeSpec : blake3_servil_core.throughput.TreeHasher → Blake3CoreMode → Prop
  HasherSpec : blake3_servil_core.incremental.Hasher → List UInt8 → List UInt8 → Prop
  init_ok : host.init_core ⦃ _ => True ⦄
  hash_as_bytes_spec : ∀ h bs,
    HashSpec h bs → bs.length = 32 →
    host.hash_as_bytes h ⦃ out => bytesToList out = bs ⦄
  compressor_new_plain :
    host.compressor_new blake3_servil_core.Mode.Plain ⦃ c => CompSpec c .plain ⦄
  compressor_new_keyed : ∀ (k : Array Std.U8 32#usize),
    host.compressor_new (blake3_servil_core.Mode.Keyed k) ⦃ c => CompSpec c (.keyed (bytesToList k)) ⦄
  compressor_on_this_core : ∀ c m,
    CompSpec c m → host.compressor_on_this_core c ⦃ c' => CompSpec c' m ⦄
  compressor_compress_at_plain : ∀ c (s : Slice Std.U8) (ctr : Std.U64),
    CompSpec c .plain → s.val.length ≤ 64 →
    host.compressor_compress_at c s ctr ⦃ h =>
      HashSpec h (BlincsSpec.wordsToBytes (BlincsSpec.blake3CompressCV
        BlincsSpec.IV (BlincsSpec.padBlock64 (sliceToList s))
        (UInt32.ofNat s.val.length) (u64ToUInt64 ctr) 11)) ⦄
  compressor_compress_at_keyed : ∀ c k (s : Slice Std.U8) (ctr : Std.U64),
    CompSpec c (.keyed k) → s.val.length ≤ 64 →
    host.compressor_compress_at c s ctr ⦃ h =>
      HashSpec h (BlincsSpec.thash32 k (sliceToList s)
        (UInt32.ofNat s.val.length) (u64ToUInt64 ctr)) ⦄
  compressor_compress_many_at_trunc16_keyed :
    ∀ {N : Std.Usize} c k (inps : Slice (Array Std.U8 N)) (ctrs : Slice Std.U64)
      (out : Slice (Array Std.U8 16#usize)),
      CompSpec c (.keyed k) → (N.val = 16 ∨ N.val = 32 ∨ N.val = 64) →
      (hctrs : inps.val.length = ctrs.val.length) → out.val.length = inps.val.length →
      host.compressor_compress_many_at_trunc16 c inps ctrs out ⦃ out' =>
        ∃ (hout : out'.val.length = inps.val.length),
        ∀ i (hi : i < inps.val.length),
          bytesToList (out'.val[i]'(by omega)) =
            BlincsSpec.thash16 k (bytesToList (inps.val[i]'hi))
              (UInt32.ofNat N.val) (u64ToUInt64 (ctrs.val[i]'(by omega))) ⦄
  tree_hasher_new_keyed : ∀ (k : Array Std.U8 32#usize),
    host.tree_hasher_new (blake3_servil_core.Mode.Keyed k) ⦃ th => TreeSpec th (.keyed (bytesToList k)) ⦄
  tree_hasher_on_this_core : ∀ th m,
    TreeSpec th m → host.tree_hasher_on_this_core th ⦃ th' => TreeSpec th' m ⦄
  tree_hasher_hash_keyed : ∀ th k (s : Slice Std.U8),
    TreeSpec th (.keyed k) →
    host.tree_hasher_hash th s ⦃ h => HashSpec h (BlincsSpec.blake3Keyed k (sliceToList s)) ⦄
  hasher_new_keyed : ∀ (k : Array Std.U8 32#usize) (hint : Option Std.U64),
    host.hasher_new (blake3_servil_core.Mode.Keyed k) hint ⦃ h => HasherSpec h (bytesToList k) [] ⦄
  hasher_update_keyed : ∀ k bs h (inp : Slice Std.U8),
    HasherSpec h k bs → bs.length + inp.val.length < 2 ^ 64 →
    host.hasher_update h inp ⦃ p => HasherSpec (p.2 p.1) k (bs ++ sliceToList inp) ⦄
  hasher_finalize_keyed : ∀ k bs h,
    HasherSpec h k bs →
    host.hasher_finalize h ⦃ out => HashSpec out (BlincsSpec.blake3Keyed k bs) ⦄

/-! ### 2. Constructive Non-Vacuity Witness (`Blake3CoreVerifySound` is Inhabited) -/

private def modeToTag : blake3_servil_core.Mode → blake3_servil_core.ModeTag
  | .Plain => .plain
  | .Keyed k => .keyed (bytesToList k)
  | .DeriveKey _ => .other
  | .DeriveKeyWith _ => .other

private def coreModeToTag : Blake3CoreMode → blake3_servil_core.ModeTag
  | .plain => .plain
  | .keyed k => .keyed k

private def witnessHashAsBytes (h : blake3_servil_core.Hash) : Result (Array Std.U8 32#usize) :=
  if hlen : h.bytes.length = 32 then ok (listToByteArray 32#usize h.bytes hlen) else fail .panic

private def witnessCompressAt (c : blake3_servil_core.throughput.Compressor)
    (s : Slice Std.U8) (ctr : Std.U64) : Result blake3_servil_core.Hash :=
  match c.mode with
  | .plain =>
    ok { bytes := BlincsSpec.wordsToBytes (BlincsSpec.blake3CompressCV
           BlincsSpec.IV (BlincsSpec.padBlock64 (sliceToList s))
           (UInt32.ofNat s.val.length) (u64ToUInt64 ctr) 11) }
  | .keyed k =>
    ok { bytes := BlincsSpec.thash32 k (sliceToList s)
           (UInt32.ofNat s.val.length) (u64ToUInt64 ctr) }
  | .other => fail .panic

private def witnessCompressMany {N : Std.Usize} (c : blake3_servil_core.throughput.Compressor)
    (inps : Slice (Array Std.U8 N)) (ctrs : Slice Std.U64)
    (_out : Slice (Array Std.U8 16#usize)) : Result (Slice (Array Std.U8 16#usize)) :=
  match c.mode with
  | .keyed k =>
    if hlen : inps.val.length = ctrs.val.length then
      let xs : List (Array Std.U8 16#usize) :=
        (List.finRange inps.val.length).map fun i =>
          listToByteArray 16#usize
            (BlincsSpec.thash16 k (bytesToList (inps.val[i.val]'i.isLt))
              (UInt32.ofNat N.val) (u64ToUInt64 (ctrs.val[i.val]'(by omega))))
            (thash16_length _ _ _ _)
      have hxs_len : xs.length ≤ Usize.max := by
        have h1 : xs.length = inps.val.length := by simp [xs]
        rw [h1]; exact inps.property
      ok (Slice.from xs hxs_len)
    else fail .panic
  | _ => fail .panic

private theorem witnessCompressMany_spec {N : Std.Usize}
    (c : blake3_servil_core.throughput.Compressor) (k : List UInt8)
    (inps : Slice (Array Std.U8 N)) (ctrs : Slice Std.U64)
    (out : Slice (Array Std.U8 16#usize))
    (hc : c.mode = coreModeToTag (.keyed k))
    (hlen : inps.val.length = ctrs.val.length) :
    witnessCompressMany c inps ctrs out ⦃ out' =>
      ∃ (hout : out'.val.length = inps.val.length),
      ∀ i (hi : i < inps.val.length),
        bytesToList (out'.val[i]'(by omega)) =
          BlincsSpec.thash16 k (bytesToList (inps.val[i]'hi))
            (UInt32.ofNat N.val) (u64ToUInt64 (ctrs.val[i]'(by omega))) ⦄ := by
  unfold witnessCompressMany
  rw [hc]
  simp only [coreModeToTag]
  split
  · apply wp_ok
    refine ⟨by simp only [Slice.from_val, List.length_map, List.length_finRange], fun i hi => ?_⟩
    simp only [Slice.from_val, List.getElem_map, List.getElem_finRange]
    exact bytesToList_listToByteArray _ _ _
  · contradiction

private def witnessTreeHash (th : blake3_servil_core.throughput.TreeHasher)
    (s : Slice Std.U8) : Result blake3_servil_core.Hash :=
  match th.mode with
  | .keyed k => ok { bytes := BlincsSpec.blake3Keyed k (sliceToList s) }
  | _ => fail .panic

private def witnessHasherFinalize (h : blake3_servil_core.incremental.Hasher) :
    Result blake3_servil_core.Hash :=
  match h.mode with
  | .keyed k => ok { bytes := BlincsSpec.blake3Keyed k h.absorbed }
  | _ => fail .panic

private def witnessHost : Blake3CoreVerifyHost := {
  init_core := ok ()
  hash_as_bytes := witnessHashAsBytes
  hasher_new := fun m _ => ok { mode := modeToTag m, absorbed := [] }
  hasher_update := fun h inp =>
    let h' := { h with absorbed := h.absorbed ++ sliceToList inp }
    ok (h', fun x => x)
  hasher_finalize := witnessHasherFinalize
  compressor_new := fun m => ok { mode := modeToTag m }
  compressor_on_this_core := fun c => ok c
  compressor_compress_at := witnessCompressAt
  compressor_compress_many_at_trunc16 := @witnessCompressMany
  tree_hasher_new := fun m => ok { mode := modeToTag m }
  tree_hasher_on_this_core := fun th => ok th
  tree_hasher_hash := witnessTreeHash
}

/-- Constructive proof that `Blake3CoreVerifySound` is consistent and inhabited
    (strictly standard Lean axioms). -/
theorem blake3_core_verify_sound_inhabited :
    ∃ (host : Blake3CoreVerifyHost), Nonempty (@Blake3CoreVerifySound host) := by
  refine ⟨witnessHost, ⟨@Blake3CoreVerifySound.mk witnessHost
    (fun h bs => h.bytes = bs)
    (fun c m => c.mode = coreModeToTag m)
    (fun th m => th.mode = coreModeToTag m)
    (fun h k bs => h.mode = .keyed k ∧ h.absorbed = bs)
    (by apply wp_ok; trivial)
    (fun h bs hspec hlen => by
      change witnessHashAsBytes h ⦃ _ => _ ⦄
      unfold witnessHashAsBytes
      have hlen' : h.bytes.length = 32 := by rw [hspec]; exact hlen
      simp only [hlen', ↓reduceDIte]
      apply wp_ok
      rw [bytesToList_listToByteArray, hspec])
    (by apply wp_ok; rfl)
    (fun _ => by apply wp_ok; rfl)
    (fun _ _ hc => by apply wp_ok; exact hc)
    (fun c s ctr hc _ => by
      change witnessCompressAt c s ctr ⦃ _ => _ ⦄
      unfold witnessCompressAt; rw [hc]; apply wp_ok; rfl)
    (fun c k s ctr hc _ => by
      change witnessCompressAt c s ctr ⦃ _ => _ ⦄
      unfold witnessCompressAt; rw [hc]; apply wp_ok; rfl)
    (fun {N} c k inps ctrs out hc _ hlen _ =>
      witnessCompressMany_spec c k inps ctrs out hc hlen)
    (fun _ => by apply wp_ok; rfl)
    (fun _ _ hth => by apply wp_ok; exact hth)
    (fun th k s hth => by
      change witnessTreeHash th s ⦃ _ => _ ⦄
      unfold witnessTreeHash; rw [hth]; apply wp_ok; rfl)
    (fun _ _ => by apply wp_ok; exact ⟨rfl, rfl⟩)
    (fun k bs h inp hinv _ => by
      apply wp_ok; exact ⟨hinv.1, by simp [hinv.2]⟩)
    (fun k bs h hinv => by
      change witnessHasherFinalize h ⦃ _ => _ ⦄
      unfold witnessHasherFinalize; rw [hinv.1]; apply wp_ok; simp [hinv.2])⟩⟩

/-! ### 3. Algebraic & Slice/Array Helpers -/

/-- Branch-1 identity: for messages `≤ 64` bytes, full keyed BLAKE3 equals single-block `thash32`
    at counter `0` (`flagKeyed ||| flagChunkStart ||| flagChunkEnd ||| flagRoot = 27`). -/
theorem blake3Keyed_le64_eq_thash32 (key msg : List UInt8) (hlen : msg.length ≤ 64) :
    BlincsSpec.blake3Keyed key msg =
      BlincsSpec.thash32 key msg (UInt32.ofNat msg.length) 0 := by
  unfold BlincsSpec.blake3Keyed BlincsSpec.splitChunks1024
  have hle1024 : msg.length ≤ 1024 := by omega
  simp only [hle1024, ↓reduceIte]
  unfold BlincsSpec.blake3TreeCV
  simp only [List.length_singleton, Nat.le_refl, ↓reduceDIte, List.headD_cons, ↓reduceIte]
  unfold BlincsSpec.blake3ChunkCV BlincsSpec.blake3ChunkBlocks BlincsSpec.thash32
  simp only [hlen, ↓reduceIte]
  have hflags : (BlincsSpec.flagKeyed ||| BlincsSpec.flagChunkStart ||| BlincsSpec.flagChunkEnd ||| BlincsSpec.flagRoot) = 27 := by
    decide
  rw [hflags]
  rfl

private theorem blake3CompressCV_wordsToBytes_len (cv : List UInt32) (blk : List UInt8)
    (blen : UInt32) (ctr : UInt64) (flags : UInt32) :
    (BlincsSpec.wordsToBytes (BlincsSpec.blake3CompressCV cv blk blen ctr flags)).length = 32 := by
  have h1 : ∀ ws : List UInt32, (BlincsSpec.wordsToBytes ws).length = 4 * ws.length := by
    intro ws
    induction ws with
    | nil => rfl
    | cons w rest ih => simp [BlincsSpec.wordsToBytes, BlincsSpec.storeLE32]; omega
  rw [h1]
  unfold BlincsSpec.blake3CompressCV
  simp only [List.length_map, List.length_range]

private theorem sliceToList_to_slice {n : Std.Usize} (a : Array Std.U8 n) :
    sliceToList (Array.to_slice a) = bytesToList a := by
  simp [sliceToList, bytesToList]

private theorem copy_from_slice_wp {T : Type _} (inst : core.marker.Copy T) (dst src : Slice T)
    (hlen : dst.val.length = src.val.length) :
    core.slice.Slice.copy_from_slice inst dst src ⦃ r => r = src ⦄ := by
  have heq : dst.len = src.len := UScalar.eq_of_val_eq (by simp [Slice.len, hlen])
  simp [core.slice.Slice.copy_from_slice, heq]

/-! ### 4. Proofs of All 15 Live-Extracted `VerifyBackend` Methods in `backend.rs` + `initialize()` -/

theorem rust_initialize_spec [host : Blake3CoreVerifyHost] (hCore : Blake3CoreVerifySound) :
    backend.initialize ⦃ _ => True ⦄ :=
  hCore.init_ok

private theorem slice_index_range_to_raw_wp {T : Type _}
    (s : Slice T) (hi : Std.Usize) (hhi : hi.val ≤ s.val.length) :
    core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := hi } s ⦃ sub =>
      sub.val = s.val.take hi.val ⦄ := by
  have hspec := core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
    { «end» := hi } s hhi
  step with hspec as ⟨sub, hsub⟩
  rw [hsub]
  simp [List.slice]

private theorem array_index_mut_range_wp {T : Type _} {n : Std.Usize} [Inhabited T]
    (a : Array T n) (lo hi : Std.Usize) (hlo : lo.val ≤ hi.val) (hhi : hi.val ≤ n.val) :
    core.array.Array.index_mut
      (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice T))
      a { start := lo, «end» := hi } ⦃ p =>
        p.1.val.length = hi.val - lo.val ∧
        ∀ s' : Slice T, (p.2 s').val = a.val.setSlice! lo.val s'.val ⦄ := by
  have hspec := Array.index_mut_SliceIndexRangeUsizeSlice.step a { start := lo, «end» := hi }
    hlo (by simpa [a.property] using hhi)
  step with hspec as ⟨p, _, hlen, hback⟩
  exact ⟨hlen, hback⟩

private theorem to_slice_mut_back_take_bytes {n m : Std.Usize}
    (full : Array Std.U8 n) (s3 : Slice Std.U8) (hs3 : s3.val = full.val.take m.val)
    (hm : m.val ≤ n.val) :
    bytesToList ((Array.to_slice_mut (Array.repeat m 0#u8)).2 s3) =
      (bytesToList full).take m.val := by
  have hlen : s3.val.length = m.val := by rw [hs3, List.length_take, full.property]; omega
  have hval : ((Array.to_slice_mut (Array.repeat m 0#u8)).2 s3).val = s3.val :=
    Array.from_slice_val (Array.repeat m 0#u8) s3 hlen
  unfold bytesToList
  rw [hval, hs3, List.map_take]

private theorem trunc_copy_wp (m : Std.Usize) (hm : m.val ≤ 32) (full : Array Std.U8 32#usize) :
    (do
      let s2 ← core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := m } full.to_slice
      let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 (Array.repeat m 0#u8).to_slice s2
      ok ((Array.repeat m 0#u8).from_slice s3)) ⦃ out => bytesToList out = (bytesToList full).take m.val ⦄ := by
  step with slice_index_range_to_raw_wp full.to_slice m (by simpa using hm) as ⟨s2, hs2⟩
  step with copy_from_slice_wp core.marker.CopyU8 (Array.repeat m 0#u8).to_slice s2
    (by simp [hs2, List.length_take]; omega) as ⟨s3, hs3⟩
  rw [hs3]
  exact to_slice_mut_back_take_bytes full s2 (by simpa using hs2) hm

private theorem servil_thash16_spec [host : Blake3CoreVerifyHost] (hCore : Blake3CoreVerifySound)
    (k : Array Std.U8 32#usize) (inp : Slice Std.U8) (ctr : Std.U64) (hlen : inp.val.length ≤ 64) :
    backend.thash16 k inp ctr ⦃ out =>
      bytesToList out = BlincsSpec.thash16 (bytesToList k) (sliceToList inp) (UInt32.ofNat inp.val.length) (u64ToUInt64 ctr) ⦄ := by
  unfold backend.thash16
  step with hCore.compressor_new_keyed k as ⟨c, hc⟩
  step with hCore.compressor_on_this_core c _ hc as ⟨c1, hc1⟩
  step with hCore.compressor_compress_at_keyed c1 _ inp ctr hc1 hlen as ⟨h, hh⟩
  step with hCore.hash_as_bytes_spec h _ hh (thash32_length _ _ _ _) as ⟨full, hfull⟩
  simp only [Std.lift, bind_ok]
  refine Std.WP.spec_mono (trunc_copy_wp 16#usize (by decide) full) fun out hout => ?_
  rw [hout, hfull]; rfl

private theorem servil_thash16_in16_spec [host : Blake3CoreVerifyHost] (hCore : Blake3CoreVerifySound)
    (k : Array Std.U8 32#usize) (inp : Array Std.U8 16#usize) (ctr : Std.U64) :
    backend.Blake3ServilBackend.Insts.Blincs_verifyBackendVerifyBackend.thash16_in16 k inp ctr ⦃ out =>
      bytesToList out = BlincsSpec.thash16 (bytesToList k) (bytesToList inp) 16 (u64ToUInt64 ctr) ⦄ := by
  unfold backend.Blake3ServilBackend.Insts.Blincs_verifyBackendVerifyBackend.thash16_in16
  simp only [Std.lift, bind_ok]
  refine Std.WP.spec_mono (servil_thash16_spec hCore k inp.to_slice ctr (by simp)) fun out hout => ?_
  have hlen : inp.to_slice.val.length = 16 := by simp
  rw [hout, sliceToList_to_slice, hlen]; rfl

private theorem servil_thash16_in32_spec [host : Blake3CoreVerifyHost] (hCore : Blake3CoreVerifySound)
    (k : Array Std.U8 32#usize) (inp : Array Std.U8 32#usize) (ctr : Std.U64) :
    backend.Blake3ServilBackend.Insts.Blincs_verifyBackendVerifyBackend.thash16_in32 k inp ctr ⦃ out =>
      bytesToList out = BlincsSpec.thash16 (bytesToList k) (bytesToList inp) 32 (u64ToUInt64 ctr) ⦄ := by
  unfold backend.Blake3ServilBackend.Insts.Blincs_verifyBackendVerifyBackend.thash16_in32
  simp only [Std.lift, bind_ok]
  refine Std.WP.spec_mono (servil_thash16_spec hCore k inp.to_slice ctr (by simp)) fun out hout => ?_
  have hlen : inp.to_slice.val.length = 32 := by simp
  rw [hout, sliceToList_to_slice, hlen]; rfl

private theorem servil_thash16_in48_spec [host : Blake3CoreVerifyHost] (hCore : Blake3CoreVerifySound)
    (k : Array Std.U8 32#usize) (inp : Array Std.U8 48#usize) (ctr : Std.U64) :
    backend.Blake3ServilBackend.Insts.Blincs_verifyBackendVerifyBackend.thash16_in48 k inp ctr ⦃ out =>
      bytesToList out = BlincsSpec.thash16 (bytesToList k) (bytesToList inp) 48 (u64ToUInt64 ctr) ⦄ := by
  unfold backend.Blake3ServilBackend.Insts.Blincs_verifyBackendVerifyBackend.thash16_in48
  simp only [Std.lift, bind_ok]
  refine Std.WP.spec_mono (servil_thash16_spec hCore k inp.to_slice ctr (by simp)) fun out hout => ?_
  have hlen : inp.to_slice.val.length = 48 := by simp
  rw [hout, sliceToList_to_slice, hlen]; rfl

private theorem servil_thash16_in64_spec [host : Blake3CoreVerifyHost] (hCore : Blake3CoreVerifySound)
    (k : Array Std.U8 32#usize) (inp : Array Std.U8 64#usize) (ctr : Std.U64) :
    backend.Blake3ServilBackend.Insts.Blincs_verifyBackendVerifyBackend.thash16_in64 k inp ctr ⦃ out =>
      bytesToList out = BlincsSpec.thash16 (bytesToList k) (bytesToList inp) 64 (u64ToUInt64 ctr) ⦄ := by
  unfold backend.Blake3ServilBackend.Insts.Blincs_verifyBackendVerifyBackend.thash16_in64
  simp only [Std.lift, bind_ok]
  refine Std.WP.spec_mono (servil_thash16_spec hCore k inp.to_slice ctr (by simp)) fun out hout => ?_
  have hlen : inp.to_slice.val.length = 64 := by simp
  rw [hout, sliceToList_to_slice, hlen]; rfl

private theorem servil_thash32_in60_spec [host : Blake3CoreVerifyHost] (hCore : Blake3CoreVerifySound)
    (k : Array Std.U8 32#usize) (inp : Array Std.U8 60#usize) (ctr : Std.U64) :
    backend.Blake3ServilBackend.Insts.Blincs_verifyBackendVerifyBackend.thash32_in60 k inp ctr ⦃ out =>
      bytesToList out = BlincsSpec.thash32 (bytesToList k) (bytesToList inp) 60 (u64ToUInt64 ctr) ⦄ := by
  unfold backend.Blake3ServilBackend.Insts.Blincs_verifyBackendVerifyBackend.thash32_in60
  step with hCore.compressor_new_keyed k as ⟨c, hc⟩
  step with hCore.compressor_on_this_core c _ hc as ⟨c1, hc1⟩
  simp only [Std.lift, bind_ok]
  step with hCore.compressor_compress_at_keyed c1 _ (Array.to_slice inp) ctr hc1 (by simp) as ⟨h, hh⟩
  step with hCore.hash_as_bytes_spec h _ hh (thash32_length _ _ _ _) as ⟨out, hout⟩
  rw [hout, sliceToList_to_slice]
  have hlen : (Array.to_slice inp).val.length = 60 := by simp
  rw [hlen]; rfl

private theorem servil_thash32_in64_spec [host : Blake3CoreVerifyHost] (hCore : Blake3CoreVerifySound)
    (k : Array Std.U8 32#usize) (inp : Array Std.U8 64#usize) (ctr : Std.U64) :
    backend.Blake3ServilBackend.Insts.Blincs_verifyBackendVerifyBackend.thash32_in64 k inp ctr ⦃ out =>
      bytesToList out = BlincsSpec.thash32 (bytesToList k) (bytesToList inp) 64 (u64ToUInt64 ctr) ⦄ := by
  unfold backend.Blake3ServilBackend.Insts.Blincs_verifyBackendVerifyBackend.thash32_in64
  step with hCore.compressor_new_keyed k as ⟨c, hc⟩
  step with hCore.compressor_on_this_core c _ hc as ⟨c1, hc1⟩
  simp only [Std.lift, bind_ok]
  step with hCore.compressor_compress_at_keyed c1 _ (Array.to_slice inp) ctr hc1 (by simp) as ⟨h, hh⟩
  step with hCore.hash_as_bytes_spec h _ hh (thash32_length _ _ _ _) as ⟨out, hout⟩
  rw [hout, sliceToList_to_slice]
  have hlen : (Array.to_slice inp).val.length = 64 := by simp
  rw [hlen]; rfl

private theorem vk_domain_bytes_eq :
    bytesToList backend.VK_DOMAIN = BlincsSpec.vkDomainBytes := by
  unfold backend.VK_DOMAIN bytesToList BlincsSpec.vkDomainBytes u8ToUInt8
  simp

private theorem setSlice_at_eq {α : Type _} (base patch : List α) (off : Nat)
    (hfit : off + patch.length ≤ base.length) :
    base.setSlice! off patch = base.take off ++ patch ++ base.drop (off + patch.length) := by
  apply List.ext_getElem
  · rw [List.length_setSlice!, List.length_append, List.length_append, List.length_take, List.length_drop]
    omega
  · intro i hi1 hi2
    have hi : i < base.length := by rw [List.length_setSlice!] at hi1; exact hi1
    by_cases h1 : i < off
    · rw [List.getElem_setSlice!_prefix base patch off i ⟨h1, hi⟩]
      rw [List.getElem_append_left (by rw [List.length_append, List.length_take]; omega),
          List.getElem_append_left (by rw [List.length_take]; omega), List.getElem_take]
    · by_cases h2 : i < off + patch.length
      · rw [List.getElem_setSlice!_middle base patch off i ⟨by omega, by omega, hi⟩]
        rw [List.getElem_append_left (by rw [List.length_append, List.length_take]; omega),
            List.getElem_append_right (by rw [List.length_take]; omega)]
        congr 1; rw [List.length_take]; omega
      · rw [List.getElem_setSlice!_suffix base patch off i ⟨by omega, hi⟩]
        rw [List.getElem_append_right (by rw [List.length_append, List.length_take]; omega),
            List.getElem_drop]
        congr 1; rw [List.length_append, List.length_take]; omega

private theorem servil_vk_commit_24_spec [host : Blake3CoreVerifyHost] (hCore : Blake3CoreVerifySound)
    (p : Array Std.U8 32#usize) (root : Array Std.U8 16#usize) (s4 : Array Std.U8 4#usize) :
    backend.Blake3ServilBackend.Insts.Blincs_verifyBackendVerifyBackend.vk_commit_24 p root s4 ⦃ out =>
      bytesToList out = BlincsSpec.vkCommit24 (bytesToList p) (bytesToList root) (bytesToList s4) ⦄ := by
  unfold backend.Blake3ServilBackend.Insts.Blincs_verifyBackendVerifyBackend.vk_commit_24
  step with array_index_mut_range_wp (Array.repeat 64#usize 0#u8) 0#usize 12#usize (by decide) (by decide) as ⟨r0, r0_back, hr0_len, hr0_back⟩
  simp only [Std.lift, bind_ok]
  step with copy_from_slice_wp core.marker.CopyU8 r0 backend.VK_DOMAIN.to_slice (by simp [hr0_len]) as ⟨c0, hc0⟩
  subst hc0
  have hblk1 : (r0_back backend.VK_DOMAIN.to_slice).val =
      (Array.repeat 64#usize 0#u8).val.setSlice! 0 backend.VK_DOMAIN.val :=
    by simpa using hr0_back backend.VK_DOMAIN.to_slice
  step with array_index_mut_range_wp (r0_back _) 12#usize 44#usize (by decide) (by decide) as ⟨r1, r1_back, hr1_len, hr1_back⟩
  step with copy_from_slice_wp core.marker.CopyU8 r1 p.to_slice (by simp [hr1_len]) as ⟨c1, hc1⟩
  subst hc1
  have hblk2 : (r1_back p.to_slice).val = (r0_back backend.VK_DOMAIN.to_slice).val.setSlice! 12 p.val :=
    by simpa using hr1_back p.to_slice
  step with array_index_mut_range_wp (r1_back p.to_slice) 44#usize 60#usize (by decide) (by decide) as ⟨r2, r2_back, hr2_len, hr2_back⟩
  step with copy_from_slice_wp core.marker.CopyU8 r2 root.to_slice (by simp [hr2_len]) as ⟨c2, hc2⟩
  subst hc2
  have hblk3 : (r2_back root.to_slice).val = (r1_back p.to_slice).val.setSlice! 44 root.val :=
    by simpa using hr2_back root.to_slice
  step with array_index_mut_range_wp (r2_back root.to_slice) 60#usize 64#usize (by decide) (by decide) as ⟨r3, r3_back, hr3_len, hr3_back⟩
  step with copy_from_slice_wp core.marker.CopyU8 r3 s4.to_slice (by simp [hr3_len]) as ⟨c3, hc3⟩
  subst hc3
  have hblk4 : (r3_back s4.to_slice).val = (r2_back root.to_slice).val.setSlice! 60 s4.val :=
    by simpa using hr3_back s4.to_slice
  have hcp := hCore.compressor_new_plain
  step with hcp as ⟨comp, hcomp⟩
  step with hCore.compressor_on_this_core comp _ hcomp as ⟨comp1, hcomp1⟩
  step with hCore.compressor_compress_at_plain comp1 (r3_back s4.to_slice).to_slice 0#u64 hcomp1 (by simp) as ⟨h, hh⟩
  step with hCore.hash_as_bytes_spec h _ hh (blake3CompressCV_wordsToBytes_len _ _ _ _ _) as ⟨full, hfull⟩
  refine Std.WP.spec_mono (trunc_copy_wp 24#usize (by decide) full) fun out hout => ?_
  have hblk_val : (r3_back s4.to_slice).val =
      backend.VK_DOMAIN.val ++ p.val ++ root.val ++ s4.val := by
    have h0 : (Array.repeat 64#usize 0#u8).val.length = 64 := Array.property _
    have h12 : backend.VK_DOMAIN.val.length = 12 := Array.property _
    have h32 : p.val.length = 32 := Array.property _
    have h16 : root.val.length = 16 := Array.property _
    have h4 : s4.val.length = 4 := Array.property _
    rw [hblk4, setSlice_at_eq _ _ 60 (by rw [hblk3, hblk2, hblk1]; simp [List.length_setSlice!, h4])]
    rw [hblk3, setSlice_at_eq _ _ 44 (by rw [hblk2, hblk1]; simp [List.length_setSlice!, h16])]
    rw [hblk2, setSlice_at_eq _ _ 12 (by rw [hblk1]; simp [List.length_setSlice!, h32])]
    rw [hblk1, setSlice_at_eq _ _ 0 (by simp [h12])]
    simp only [List.take_zero, List.nil_append, List.take_append_of_le_length,
      List.drop_of_length_le, List.append_nil, List.length_append, List.length_drop,
      h0, h12, h32, h16, h4, Nat.le_refl, List.take_of_length_le]
  have hblk_eq : bytesToList (r3_back s4.to_slice) =
      BlincsSpec.vkDomainBytes ++ bytesToList p ++ bytesToList root ++ bytesToList s4 := by
    rw [← vk_domain_bytes_eq]
    unfold bytesToList
    rw [hblk_val]
    simp [List.map_append, List.append_assoc]
  have hlen64 : (r3_back s4.to_slice).to_slice.val.length = 64 := by simp
  have hpad : BlincsSpec.padBlock64 (BlincsSpec.vkDomainBytes ++ bytesToList p ++ bytesToList root ++ bytesToList s4) =
      BlincsSpec.vkDomainBytes ++ bytesToList p ++ bytesToList root ++ bytesToList s4 := by
    unfold BlincsSpec.padBlock64
    have hl : (BlincsSpec.vkDomainBytes ++ bytesToList p ++ bytesToList root ++ bytesToList s4).length = 64 := by
      simp [BlincsSpec.vkDomainBytes, bytesToList]
    rw [List.take_of_length_le (by omega), hl]; simp
  have htp : (bytesToList p).take 32 = bytesToList p := List.take_of_length_le (by rw [bytesToList_len32])
  have htr : (bytesToList root).take 16 = bytesToList root := List.take_of_length_le (by rw [bytesToList_len16])
  have hts : (bytesToList s4).take 4 = bytesToList s4 := List.take_of_length_le (by rw [bytesToList_len4])
  rw [hout, hfull, sliceToList_to_slice, hlen64, hblk_eq, hpad]
  unfold BlincsSpec.vkCommit24
  rw [htp, htr, hts]
  rfl

private theorem u8_or_xor_eq_zero_iff (d x y : Std.U8) :
    (d ||| (x ^^^ y)) = 0#u8 ↔ d = 0#u8 ∧ x = y := by
  constructor
  · intro h
    have hbv : (d.bv ||| (x.bv ^^^ y.bv)) = 0#8 := congrArg UScalar.bv h
    have hd : d.bv = 0#8 := by bv_decide
    have hxy : x.bv = y.bv := by bv_decide
    exact ⟨by cases d; exact congrArg UScalar.mk hd, by cases x; cases y; exact congrArg UScalar.mk hxy⟩
  · rintro ⟨hd, hxy⟩
    subst hd; subst hxy
    have hbv : ∀ b : BitVec 8, (0#8 ||| (b ^^^ b)) = 0#8 := by bv_decide
    cases x with
    | mk bv => exact congrArg UScalar.mk (hbv bv)

private theorem servil_ct_eq_24_spec [Blake3CoreVerifyHost]
    (a b : Array Std.U8 24#usize) :
    backend.Blake3ServilBackend.Insts.Blincs_verifyBackendVerifyBackend.ct_eq_24 a b ⦃ eq =>
      eq = (bytesToList a == bytesToList b) ⦄ := by
  unfold backend.Blake3ServilBackend.Insts.Blincs_verifyBackendVerifyBackend.ct_eq_24
  have hloop :
      backend.Blake3ServilBackend.Insts.Blincs_verifyBackendVerifyBackend.ct_eq_24_loop
        a b 0#u8 0#usize ⦃ diff => (diff = 0#u8 ↔ bytesToList a = bytesToList b) ⦄ := by
    unfold backend.Blake3ServilBackend.Insts.Blincs_verifyBackendVerifyBackend.ct_eq_24_loop
    apply loop.spec (measure := fun p => 24 - p.2.val)
      (inv := fun p => ∃ (_ : p.2.val ≤ 24),
        (p.1 = 0#u8 ↔ ∀ k (hk : k < p.2.val),
          a.val[k]'(by have := a.property; have h24 : (24#usize).val = 24 := rfl; omega) =
          b.val[k]'(by have := b.property; have h24 : (24#usize).val = 24 := rfl; omega)))
    · intro ⟨diff, i⟩ ⟨hi_le, hiff⟩
      unfold backend.Blake3ServilBackend.Insts.Blincs_verifyBackendVerifyBackend.ct_eq_24_loop.body
      by_cases hlt : i < 24#usize
      · simp only [hlt, ↓reduceIte]
        have hi_lt : i.val < 24 := by scalar_tac
        step as ⟨x, hx⟩
        step as ⟨y, hy⟩
        simp only [Std.lift, bind_ok]
        step as ⟨i1, hi1⟩
        refine ⟨⟨by omega, ?_⟩, by show 24 - i1.val < 24 - i.val; omega⟩
        rw [u8_or_xor_eq_zero_iff, hiff]
        constructor
        · rintro ⟨hprev, hcur⟩ k hk
          by_cases hki : k = i.val
          · subst hki; rw [← hx, ← hy, hcur]
          · exact hprev k (by show k < i.val; omega)
        · intro hall
          exact ⟨fun k hk => hall k (by have : k < i.val := hk; omega), by rw [hx, hy]; exact hall i.val (by omega)⟩
      · simp only [hlt, ↓reduceIte]; apply wp_ok
        show diff = 0#u8 ↔ bytesToList a = bytesToList b
        have hieq : i.val = 24 := by scalar_tac
        rw [hiff]
        constructor
        · intro hall
          apply List.ext_getElem
          · simp [bytesToList]
          · intro k hk1 _
            have hk : k < 24 := by simp [bytesToList] at hk1; exact hk1
            simp only [bytesToList, List.getElem_map]
            exact congrArg u8ToUInt8 (hall k (by show k < i.val; omega))
        · intro heq k hk
          have hk24 : k < 24 := by have : k < i.val := hk; omega
          have hk1 : k < (bytesToList a).length := by rw [bytesToList_len24]; omega
          have hk2 : k < (bytesToList b).length := by rw [bytesToList_len24]; omega
          have h1 := congrArg (fun l => l[k]?) heq
          rw [List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2, Option.some.injEq] at h1
          simp only [bytesToList, List.getElem_map] at h1
          exact UScalar.eq_of_val_eq (congrArg UInt8.toNat h1)
    · exact ⟨by scalar_tac, ⟨fun _ _ hk => by scalar_tac, fun _ => rfl⟩⟩
  step with hloop as ⟨diff, hdiff⟩
  have hbb : core.hint.black_box diff ⦃ d => d = diff ⦄ := by
    unfold core.hint.black_box; apply wp_ok; rfl
  step with hbb as ⟨diff1, hdiff1⟩
  subst hdiff1
  by_cases heq : bytesToList a = bytesToList b
  · simp [heq, hdiff.mpr heq]
  · have hne : diff1 ≠ 0#u8 := fun hz => heq (hdiff.mp hz)
    simp [heq, hne]

private theorem batch_copy_back_wp {M N : Std.Usize} [host : Blake3CoreVerifyHost]
    (hCore : Blake3CoreVerifySound)
    (k : Array Std.U8 32#usize) (inps : Array (Array Std.U8 N) M) (ctrs : Array Std.U64 M)
    (hN : N.val = 16 ∨ N.val = 32 ∨ N.val = 64) :
    (do
      let c ← blake3_servil_core.throughput.Compressor.new (blake3_servil_core.Mode.Keyed k)
      let c1 ← blake3_servil_core.throughput.Compressor.on_this_core c
      let s ← lift (Array.to_slice inps)
      let s1 ← lift (Array.to_slice ctrs)
      let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut (Array.repeat M (Array.repeat 16#usize 0#u8)))
      let s3 ← blake3_servil_core.throughput.Compressor.compress_many_at_trunc16 c1 s s1 s2
      ok (to_slice_mut_back s3)) ⦃ out =>
        ∀ i (hi : i < M.val),
          bytesToList (out.val[i]'(by rw [out.property]; exact hi)) =
            BlincsSpec.thash16 (bytesToList k)
              (bytesToList (inps.val[i]'(by rw [inps.property]; exact hi)))
              (UInt32.ofNat N.val)
              (u64ToUInt64 (ctrs.val[i]'(by rw [ctrs.property]; exact hi))) ⦄ := by
  step with hCore.compressor_new_keyed k as ⟨c, hc⟩
  step with hCore.compressor_on_this_core c _ hc as ⟨c1, hc1⟩
  simp only [Std.lift, bind_ok]
  change (do
    let s3 ← host.compressor_compress_many_at_trunc16 c1 inps.to_slice ctrs.to_slice
      (Array.repeat M (Array.repeat 16#usize 0#u8)).to_slice
    ok ((Array.repeat M (Array.repeat 16#usize 0#u8)).from_slice s3)) ⦃ _ => _ ⦄
  step with hCore.compressor_compress_many_at_trunc16_keyed c1 _ inps.to_slice ctrs.to_slice
    (Array.repeat M (Array.repeat 16#usize 0#u8)).to_slice hc1 hN (by simp) (by simp) as ⟨s3, hs3_len, hs3_elem⟩
  intro i hi
  have hs3_m : s3.val.length = M.val := by simpa using hs3_len
  have hval := Array.from_slice_val (Array.repeat M (Array.repeat 16#usize 0#u8)) s3 hs3_m
  have hi_s : i < inps.to_slice.val.length := by simpa using hi
  simpa [hval] using hs3_elem i hi_s

private theorem flatMap_arr16_len (xs : List (Array Std.U8 16#usize)) :
    (xs.flatMap Array.val).length = 16 * xs.length := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.length_append, a.property, ih, List.length_cons]
    have h16 : (16#usize).val = 16 := rfl
    omega

private theorem flatMap_arr16_drop (xs : List (Array Std.U8 16#usize)) (k : Nat) :
    (xs.flatMap Array.val).drop (16 * k) = (xs.drop k).flatMap Array.val := by
  induction xs generalizing k with
  | nil => simp
  | cons a rest ih =>
    cases k with
    | zero => simp
    | succ k' =>
      have h16 : a.val.length = 16 := a.property
      simp only [List.flatMap_cons, List.drop_succ_cons]
      rw [show 16 * (k' + 1) = a.val.length + 16 * k' by omega, List.drop_append,
          List.drop_of_length_le (by omega), List.nil_append, Nat.add_sub_cancel_left]
      exact ih k'

private theorem flatMap_arr16_drop_take64 (xs : List (Array Std.U8 16#usize)) (q : Nat)
    (hq : 4 * q + 3 < xs.length) :
    ((xs.flatMap Array.val).drop (q * 64)).take 64 =
      (xs[4 * q]'(by omega)).val ++ (xs[4 * q + 1]'(by omega)).val ++
      (xs[4 * q + 2]'(by omega)).val ++ (xs[4 * q + 3]'(by omega)).val := by
  rw [show q * 64 = 16 * (4 * q) by omega, flatMap_arr16_drop]
  have hd : xs.drop (4 * q) =
      xs[4 * q] :: xs[4 * q + 1] :: xs[4 * q + 2] :: xs[4 * q + 3] :: xs.drop (4 * q + 4) := by
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
        List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
  rw [hd]
  simp only [List.flatMap_cons]
  have hl0 : (xs[4 * q]'(by omega)).val.length = 16 := Array.property _
  have hl1 : (xs[4 * q + 1]'(by omega)).val.length = 16 := Array.property _
  have hl2 : (xs[4 * q + 2]'(by omega)).val.length = 16 := Array.property _
  have hl3 : (xs[4 * q + 3]'(by omega)).val.length = 16 := Array.property _
  have hlen : ((xs[4 * q]'(by omega)).val ++ (xs[4 * q + 1]'(by omega)).val ++
               (xs[4 * q + 2]'(by omega)).val ++ (xs[4 * q + 3]'(by omega)).val).length = 64 := by
    simp [hl0, hl1, hl2, hl3]
  have hassoc : (xs[4 * q]'(by omega)).val ++ ((xs[4 * q + 1]'(by omega)).val ++
      ((xs[4 * q + 2]'(by omega)).val ++ ((xs[4 * q + 3]'(by omega)).val ++
        (xs.drop (4 * q + 4)).flatMap Array.val))) =
      ((xs[4 * q]'(by omega)).val ++ (xs[4 * q + 1]'(by omega)).val ++
       (xs[4 * q + 2]'(by omega)).val ++ (xs[4 * q + 3]'(by omega)).val) ++
      (xs.drop (4 * q + 4)).flatMap Array.val := by
    simp [List.append_assoc]
  rw [hassoc, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

private theorem quad_pack_wp {M4 M : Std.Usize} [host : Blake3CoreVerifyHost]
    (hCore : Blake3CoreVerifySound)
    (k : Array Std.U8 32#usize) (arr : Array (Array Std.U8 16#usize) M4) (ctrs : Array Std.U64 M)
    (hM4 : M4.val = 4 * M.val) (hM_le : 64 * M.val ≤ Usize.max) :
    (do
      let s ← lift (Array.to_slice arr)
      let s1 ← core.slice.SliceArray.as_flattened s
      let (quads, _) ← core.slice.Slice.as_chunks 64#usize s1
      let a := Array.repeat 16#usize 0#u8
      let out := Array.repeat M a
      let c ← blake3_servil_core.throughput.Compressor.new (blake3_servil_core.Mode.Keyed k)
      let c1 ← blake3_servil_core.throughput.Compressor.on_this_core c
      let s2 ← core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice (Array Std.U8 64#usize))
        quads { «end» := M }
      let s3 ← lift (Array.to_slice ctrs)
      let (s4, to_slice_mut_back) ← lift (Array.to_slice_mut out)
      let s5 ← blake3_servil_core.throughput.Compressor.compress_many_at_trunc16 c1 s2 s3 s4
      ok (to_slice_mut_back s5)) ⦃ out =>
        ∀ q (hq : q < M.val),
          bytesToList (out.val[q]'(by rw [out.property]; exact hq)) =
            BlincsSpec.thash16 (bytesToList k)
              (bytesToList (arr.val[4 * q]'(by rw [arr.property]; omega)) ++
               bytesToList (arr.val[4 * q + 1]'(by rw [arr.property]; omega)) ++
               bytesToList (arr.val[4 * q + 2]'(by rw [arr.property]; omega)) ++
               bytesToList (arr.val[4 * q + 3]'(by rw [arr.property]; omega)))
              64 (u64ToUInt64 (ctrs.val[q]'(by rw [ctrs.property]; exact hq))) ⦄ := by
  simp only [Std.lift, bind_ok]
  have hflat_len : (arr.to_slice.val.flatMap Array.val).length = 64 * M.val := by
    have hv : arr.to_slice.val = arr.val := by simp
    rw [hv, flatMap_arr16_len, arr.property, hM4]; omega
  have hflat_ok : core.slice.SliceArray.as_flattened arr.to_slice ⦃ s1 =>
      s1.val = arr.val.flatMap Array.val ∧ s1.val.length = 64 * M.val ⦄ := by
    unfold core.slice.SliceArray.as_flattened
    have hle : (arr.to_slice.val.flatMap Array.val).length ≤ Usize.max := by rw [hflat_len]; exact hM_le
    simp only [hle, ↓reduceDIte]
    apply wp_ok; exact ⟨by simp, by simpa using hflat_len⟩
  step with hflat_ok as ⟨s1, hs1_val, hs1_len⟩
  have hchunks_ok : core.slice.Slice.as_chunks 64#usize s1 ⦃ p =>
      ∃ (_ : p.1.val.length = M.val),
      ∀ q (hq : q < M.val),
        (p.1.val[q]'(by omega)).val = (s1.val.drop (q * 64)).take 64 ⦄ := by
    unfold core.slice.Slice.as_chunks
    have h64 : 0 < (64#usize).val := by decide
    simp only [h64, ↓reduceDIte]
    apply wp_ok
    have hlen := (BlincsVerifyCoreHelpers.chunkListAux_lengths 64#usize h64 s1.val).1
    have hq_len : (BlincsVerifyCoreHelpers.chunkListAux 64#usize h64 s1.val).1.length = M.val := by
      rw [hlen, hs1_len]; have : (64#usize).val = 64 := rfl; rw [this]; omega
    refine ⟨by simpa using hq_len, fun q hq => ?_⟩
    have hget := BlincsVerifyCoreHelpers.chunkListAux_fst_getElem 64#usize h64 s1.val q (by omega)
    simpa [Slice.from_val] using hget
  step with hchunks_ok as ⟨quads, rem, hq_len, hq_elem⟩
  step with hCore.compressor_new_keyed k as ⟨c, hc⟩
  step with hCore.compressor_on_this_core c _ hc as ⟨c1, hc1⟩
  step with slice_index_range_to_raw_wp quads M (by omega) as ⟨s2, hs2⟩
  change (do
    let s5 ← host.compressor_compress_many_at_trunc16 c1 s2 ctrs.to_slice
      (Array.repeat M (Array.repeat 16#usize 0#u8)).to_slice
    ok ((Array.repeat M (Array.repeat 16#usize 0#u8)).from_slice s5)) ⦃ _ => _ ⦄
  have hs2_len : s2.val.length = M.val := by rw [hs2, List.length_take, hq_len]; omega
  step with hCore.compressor_compress_many_at_trunc16_keyed c1 _ s2 ctrs.to_slice
    (Array.repeat M (Array.repeat 16#usize 0#u8)).to_slice hc1 (by decide) (by simp [hs2_len]) (by simp [hs2_len])
    as ⟨s5, hs5_len, hs5_elem⟩
  intro q hq
  have hs5_m : s5.val.length = M.val := by rw [hs5_len, hs2_len]
  have hval := Array.from_slice_val (Array.repeat M (Array.repeat 16#usize 0#u8)) s5 hs5_m
  have hq_s2 : q < s2.val.length := by omega
  have hspec := hs5_elem q hq_s2
  have hs2_q : (s2.val[q]'hq_s2).val =
      (arr.val[4 * q]'(by rw [arr.property]; omega)).val ++
      (arr.val[4 * q + 1]'(by rw [arr.property]; omega)).val ++
      (arr.val[4 * q + 2]'(by rw [arr.property]; omega)).val ++
      (arr.val[4 * q + 3]'(by rw [arr.property]; omega)).val := by
    simp only [hs2, List.getElem_take]
    rw [hq_elem q hq, hs1_val]
    exact flatMap_arr16_drop_take64 arr.val q (by rw [arr.property]; omega)
  have hbytes_q : bytesToList (s2.val[q]'hq_s2) =
      bytesToList (arr.val[4 * q]'(by rw [arr.property]; omega)) ++
      bytesToList (arr.val[4 * q + 1]'(by rw [arr.property]; omega)) ++
      bytesToList (arr.val[4 * q + 2]'(by rw [arr.property]; omega)) ++
      bytesToList (arr.val[4 * q + 3]'(by rw [arr.property]; omega)) := by
    unfold bytesToList; rw [hs2_q]; simp [List.map_append]
  have hres : bytesToList ((Array.repeat M (Array.repeat 16#usize 0#u8)).from_slice s5 |>.val[q]'(by rw [Array.property]; exact hq)) =
      bytesToList (s5.val[q]'(by omega)) := by simp [hval]
  have hctr_q : ctrs.to_slice.val[q]'(by simp; omega) = ctrs.val[q]'(by rw [ctrs.property]; exact hq) := by simp
  rw [hres, hspec, hbytes_q, hctr_q]
  rfl

private theorem u8ToUInt8_cast_usize (n : Std.Usize) (hn : n.val ≤ 255) :
    u8ToUInt8 (UScalar.cast .U8 n) = UInt8.ofNat n.val := by
  have hv : (UScalar.cast .U8 n).val = n.val := by
    rw [UScalar.cast_val_eq]; change n.val % 256 = n.val; omega
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change (UScalar.cast .U8 n).val = n.val % 256
  rw [hv]; omega

private theorem array_index_mut_range_to_wp {T : Type _} {n : Std.Usize} [Inhabited T]
    (a : Array T n) (hi : Std.Usize) (hhi : hi.val ≤ n.val) :
    core.array.Array.index_mut
      (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeToUsizeSlice T))
      a { «end» := hi } ⦃ p =>
        p.1.val.length = hi.val ∧
        ∀ s' : Slice T, (p.2 s').val = a.val.setSlice! 0 s'.val ⦄ := by
  have hspec := Array.index_mut_SliceIndexRangeToUsizeSlice a { «end» := hi } (by scalar_tac)
  step with hspec as ⟨p, _, hlen, hback⟩
  exact ⟨hlen, hback⟩

private theorem framed_buf_take_eq (N : Std.Usize)
    (pfx ctx msg : Slice Std.U8) (prefix_len tot : Std.Usize)
    (hpref : prefix_len.val = pfx.val.length + ctx.val.length)
    (htot : tot.val = prefix_len.val + msg.val.length)
    (htot_le : tot.val ≤ N.val)
    (buf1 buf2 buf3 : Array Std.U8 N)
    (hb1 : buf1.val = (Array.repeat N 0#u8).val.setSlice! 0 pfx.val)
    (hb2 : buf2.val = buf1.val.setSlice! pfx.val.length ctx.val)
    (hb3 : buf3.val = buf2.val.setSlice! prefix_len.val msg.val) :
    (buf3.val.take tot.val).map u8ToUInt8 = sliceToList pfx ++ sliceToList ctx ++ sliceToList msg := by
  have hlen0 : (Array.repeat N 0#u8).val.length = N.val := Array.property _
  have hlen1 : buf1.val.length = N.val := by rw [hb1, List.length_setSlice!, hlen0]
  have hlen2 : buf2.val.length = N.val := by rw [hb2, List.length_setSlice!, hlen1]
  have htake1 : buf1.val.take pfx.val.length = pfx.val := by
    rw [hb1, setSlice_at_eq _ pfx.val 0 (by omega)]
    simp only [List.take_zero, List.nil_append]
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hbuf3 : buf3.val.take tot.val = pfx.val ++ ctx.val ++ msg.val := by
    rw [hb3, setSlice_at_eq buf2.val msg.val prefix_len.val (by omega)]
    rw [hb2, setSlice_at_eq buf1.val ctx.val pfx.val.length (by omega)]
    have h2 : (buf1.val.take pfx.val.length ++ ctx.val ++ buf1.val.drop (pfx.val.length + ctx.val.length)).take prefix_len.val =
        pfx.val ++ ctx.val := by
      rw [htake1, List.take_append_of_le_length (by simp; omega),
          List.take_of_length_le (by simp; omega)]
    rw [h2, List.take_append_of_le_length (by simp; omega),
        List.take_of_length_le (by simp; omega)]
  rw [hbuf3, List.map_append, List.map_append]; rfl

/-- Shared 3-tier framed keyed-BLAKE3 soundness theorem for `backend.hash_framed`
    (`<= 64 B` Compressor, `<= 1024 B` TreeHasher, `> 1024 B` incremental Hasher). -/
theorem rust_backend_hash_framed_spec [host : Blake3CoreVerifyHost]
    (hCore : Blake3CoreVerifySound)
    (key : Array Std.U8 32#usize) (pfx ctx msg : Slice Std.U8)
    (hctx : ctx.val.length ≤ 255)
    (htot_u : pfx.val.length + ctx.val.length + msg.val.length ≤ Usize.max) :
    backend.hash_framed key pfx ctx msg ⦃ out =>
      bytesToList out = BlincsSpec.blake3Keyed (bytesToList key)
        (sliceToList pfx ++ sliceToList ctx ++ sliceToList msg) ⦄ := by
  unfold backend.hash_framed
  have hle255 : Slice.len ctx <= 255#usize := by
    have : (Slice.len ctx).val = ctx.val.length := rfl; scalar_tac
  simp only [hle255, massert, ↓reduceIte, bind_ok]
  step as ⟨prefix_len, hpref⟩
  step as ⟨tot, htot⟩
  have hp_val : (Slice.len pfx).val = pfx.val.length := rfl
  have hc_val : (Slice.len ctx).val = ctx.val.length := rfl
  have hm_val : (Slice.len msg).val = msg.val.length := rfl
  have hpref_eq : prefix_len.val = pfx.val.length + ctx.val.length := by omega
  have htot_eq : tot.val = pfx.val.length + ctx.val.length + msg.val.length := by omega
  by_cases h64 : tot <= 64#usize
  · simp only [h64, ↓reduceIte]
    have htot64 : tot.val ≤ 64 := by scalar_tac
    have h64v : (64#usize).val = 64 := rfl
    step with array_index_mut_range_to_wp (Array.repeat 64#usize 0#u8) (Slice.len pfx) (by omega)
      as ⟨r0, r0_back, hr0_len, hr0_back⟩
    step with copy_from_slice_wp core.marker.CopyU8 r0 pfx (by omega) as ⟨c0, hc0⟩
    rw [hc0]
    step with array_index_mut_range_wp (r0_back pfx) (Slice.len pfx) prefix_len (by omega) (by omega)
      as ⟨r1, r1_back, hr1_len, hr1_back⟩
    step with copy_from_slice_wp core.marker.CopyU8 r1 ctx (by omega) as ⟨c1, hc1⟩
    rw [hc1]
    step with array_index_mut_range_wp (r1_back ctx) prefix_len tot (by omega) (by omega)
      as ⟨r2, r2_back, hr2_len, hr2_back⟩
    step with copy_from_slice_wp core.marker.CopyU8 r2 msg (by omega) as ⟨c2, hc2⟩
    rw [hc2]
    step with hCore.compressor_new_keyed key as ⟨comp, hcomp⟩
    step with hCore.compressor_on_this_core comp _ hcomp as ⟨comp1, hcomp1⟩
    step with slice_index_range_to_raw_wp (r2_back msg).to_slice tot (by simp; omega) as ⟨s6, hs6⟩
    have hs6_len : s6.val.length = tot.val := by rw [hs6, List.length_take]; simp; omega
    step with hCore.compressor_compress_at_keyed comp1 _ s6 0#u64 hcomp1 (by omega) as ⟨h, hh⟩
    step with hCore.hash_as_bytes_spec h _ hh (thash32_length _ _ _ _) as ⟨out, hout⟩
    have hs6_frame : sliceToList s6 = sliceToList pfx ++ sliceToList ctx ++ sliceToList msg := by
      unfold sliceToList
      have hs6' : s6.val = (r2_back msg).val.take tot.val := by simpa using hs6
      rw [hs6']
      exact framed_buf_take_eq 64#usize pfx ctx msg prefix_len tot hpref_eq (by omega) htot64
        (r0_back pfx) (r1_back ctx) (r2_back msg)
        (hr0_back pfx) (by simpa [hp_val] using hr1_back ctx) (hr2_back msg)
    have hflen : (sliceToList pfx ++ sliceToList ctx ++ sliceToList msg).length = s6.val.length := by
      rw [← hs6_frame, sliceToList_length]
    rw [hout, hs6_frame, ← hflen, blake3Keyed_le64_eq_thash32 _ _ (by omega)]
    rfl
  · simp only [h64, ↓reduceIte]
    by_cases h1024 : tot <= 1024#usize
    · simp only [h1024, ↓reduceIte]
      have htot1024 : tot.val ≤ 1024 := by scalar_tac
      have h1024v : (1024#usize).val = 1024 := rfl
      step with array_index_mut_range_to_wp (Array.repeat 1024#usize 0#u8) (Slice.len pfx) (by omega)
        as ⟨r0, r0_back, hr0_len, hr0_back⟩
      step with copy_from_slice_wp core.marker.CopyU8 r0 pfx (by omega) as ⟨c0, hc0⟩
      rw [hc0]
      step with array_index_mut_range_wp (r0_back pfx) (Slice.len pfx) prefix_len (by omega) (by omega)
        as ⟨r1, r1_back, hr1_len, hr1_back⟩
      step with copy_from_slice_wp core.marker.CopyU8 r1 ctx (by omega) as ⟨c1, hc1⟩
      rw [hc1]
      step with array_index_mut_range_wp (r1_back ctx) prefix_len tot (by omega) (by omega)
        as ⟨r2, r2_back, hr2_len, hr2_back⟩
      step with copy_from_slice_wp core.marker.CopyU8 r2 msg (by omega) as ⟨c2, hc2⟩
      rw [hc2]
      step with hCore.tree_hasher_new_keyed key as ⟨th, hth⟩
      step with hCore.tree_hasher_on_this_core th _ hth as ⟨th1, hth1⟩
      step with slice_index_range_to_raw_wp (r2_back msg).to_slice tot (by simp; omega) as ⟨s6, hs6⟩
      step with hCore.tree_hasher_hash_keyed th1 _ s6 hth1 as ⟨h, hh⟩
      step with hCore.hash_as_bytes_spec h _ hh (blake3Keyed_length _ _) as ⟨out, hout⟩
      have hs6_frame : sliceToList s6 = sliceToList pfx ++ sliceToList ctx ++ sliceToList msg := by
        unfold sliceToList
        have hs6' : s6.val = (r2_back msg).val.take tot.val := by simpa using hs6
        rw [hs6']
        exact framed_buf_take_eq 1024#usize pfx ctx msg prefix_len tot hpref_eq (by omega) htot1024
          (r0_back pfx) (r1_back ctx) (r2_back msg)
          (hr0_back pfx) (by simpa [hp_val] using hr1_back ctx) (hr2_back msg)
      rw [hout, hs6_frame]
    · simp only [h1024, ↓reduceIte, Std.lift, bind_ok]
      have htot_lt64 : tot.val < 2 ^ 64 := by
        have hmax : Usize.max ≤ 2 ^ 64 - 1 := by
          have hb := Usize.cMax_bound.2
          rcases System.Platform.numBits_eq with hbits | hbits <;>
            simp [Usize.max, Usize.numBits, hbits]
        omega
      step with hCore.hasher_new_keyed key (some (UScalar.cast .U64 tot)) as ⟨h0, hh0⟩
      step with hCore.hasher_update_keyed (bytesToList key) [] h0 pfx hh0
        (by simp; omega) as ⟨h1, hb1, hh1⟩
      step with hCore.hasher_update_keyed (bytesToList key) _ (hb1 h1) ctx hh1
        (by simp [sliceToList]; omega) as ⟨h3, hb3, hh3⟩
      step with hCore.hasher_update_keyed (bytesToList key) _ (hb3 h3) msg hh3
        (by simp [sliceToList]; omega) as ⟨h5, hb5, hh5⟩
      step with hCore.hasher_finalize_keyed (bytesToList key) _ (hb5 h5) hh5 as ⟨h7, hh7⟩
      step with hCore.hash_as_bytes_spec h7 _ hh7 (blake3Keyed_length _ _) as ⟨out, hout⟩
      rw [hout]; simp only [List.nil_append]

private theorem servil_hash_d_msg_framed_spec [host : Blake3CoreVerifyHost]
    (hCore : Blake3CoreVerifySound)
    (k_msg : Array Std.U8 32#usize) (ctx msg : Slice Std.U8)
    (hctx : ctx.val.length ≤ 255)
    (htot_u : 2 + ctx.val.length + msg.val.length ≤ Usize.max) :
    backend.Blake3ServilBackend.Insts.Blincs_verifyBackendVerifyBackend.hash_d_msg_framed
      k_msg ctx msg ⦃ out =>
        bytesToList out = BlincsSpec.blake3Keyed (bytesToList k_msg)
          (BlincsSpec.ctxFrame (sliceToList ctx) (sliceToList msg)) ⦄ := by
  unfold backend.Blake3ServilBackend.Insts.Blincs_verifyBackendVerifyBackend.hash_d_msg_framed
  simp only [Std.lift, bind_ok]
  let pfx := (Array.make 2#usize [0#u8, UScalar.cast .U8 (Slice.len ctx)]).to_slice
  refine Std.WP.spec_mono (rust_backend_hash_framed_spec hCore k_msg pfx ctx msg hctx (by simpa [pfx] using htot_u)) fun out hout => ?_
  have hpfx : sliceToList pfx = [0, UInt8.ofNat (sliceToList ctx).length] := by
    unfold pfx sliceToList
    simp only [Array.to_slice, Slice.from_val, Array.make, Array.from_val,
      List.map_cons, List.map_nil, List.length_map]
    have h0 : u8ToUInt8 0#u8 = 0 := rfl
    rw [h0, u8ToUInt8_cast_usize (Slice.len ctx) (by simpa [Slice.len] using hctx)]
    rfl
  rw [hout, hpfx]; rfl

/-! ### 5. Main Seam-Closure Theorem (`rust_servil_verify_backend_sound`) -/

/-- **Main Verifier Seam-Closure Theorem:** For EVERY `Blake3CoreVerifyHost` satisfying
    `Blake3CoreVerifySound` (the 12-hook functional contract for `blake3-servil-core 0.21.0`),
    the LIVE-EXTRACTED `crates/blincs-verify/src/backend.rs` (`Blake3ServilBackend`)
    provably satisfies the complete 15-method `VerifyBackendSound` contract. -/
theorem rust_servil_verify_backend_sound [host : Blake3CoreVerifyHost]
    (hCore : Blake3CoreVerifySound) :
    VerifyBackendSound backend.Blake3ServilBackend.Insts.Blincs_verifyBackendVerifyBackend :=
  { thash16_in16_spec := servil_thash16_in16_spec hCore
    thash16_in32_spec := servil_thash16_in32_spec hCore
    thash16_in48_spec := servil_thash16_in48_spec hCore
    thash16_in64_spec := servil_thash16_in64_spec hCore
    thash32_in60_spec := servil_thash32_in60_spec hCore
    thash32_in64_spec := servil_thash32_in64_spec hCore
    vk_commit_24_spec := servil_vk_commit_24_spec hCore
    ct_eq_24_spec := servil_ct_eq_24_spec
    thash16_in16_x11_spec := fun k inps ctrs => batch_copy_back_wp hCore k inps ctrs (by decide)
    thash16_in32_x11_spec := fun k inps ctrs => batch_copy_back_wp hCore k inps ctrs (by decide)
    thash16_in16_x22_spec := fun k inps ctrs => batch_copy_back_wp hCore k inps ctrs (by decide)
    thash16_in16_x23_spec := fun k inps ctrs => batch_copy_back_wp hCore k inps ctrs (by decide)
    thash16_quad64_x16_spec := fun k ends ctrs => quad_pack_wp hCore k ends ctrs (by decide)
      (by have := usize_max_ge; have h16 : (16#usize).val = 16 := rfl; omega)
    thash16_quad16_x4_spec := fun k mid ctrs => quad_pack_wp hCore k mid ctrs (by decide)
      (by have := usize_max_ge; have h4 : (4#usize).val = 4 := rfl; omega)
    hash_d_msg_framed_spec := servil_hash_d_msg_framed_spec hCore }

end BlincsServilVerifyProof
