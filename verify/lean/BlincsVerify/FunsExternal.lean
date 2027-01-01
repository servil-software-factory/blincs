/-
  BlincsVerify/FunsExternal.lean — Universally quantified `blake3_servil_core` (`0.21.0`)
  public API hooks (`Blake3CoreVerifyHost`) + constructive Rust `core` slice/hint primitives.

  Zero custom axioms and zero `opaque` declarations:
  - `crates/blincs-verify/src/backend.rs` is live-extracted transparently into
    `BlincsVerify/Funs.lean`.
  - The external boundary consists of the 12 public `blake3_servil_core` (`0.21.0`) API
    functions (universally quantified through `Blake3CoreVerifyHost` and specified in
    `ServilVerifyProof.lean`) plus constructive models of `core::hint::black_box`,
    `core::slice::as_chunks`, and `core::slice::as_flattened`.
-/
import Aeneas
import BlincsVerify.Types
open Aeneas Aeneas.Std Result ControlFlow Error
open blincs_verify

namespace BlincsVerifyCoreHelpers

/-- Constructive exact list chunking matching Rust `core::slice::as_chunks::<N>`. -/
def chunkListAux {T : Type _} (N : Std.Usize) (hN : 0 < N.val) (xs : List T) :
    List (Array T N) × List T :=
  if h : N.val ≤ xs.length then
    let head : Array T N := Array.from (xs.take N.val) (by rw [List.length_take]; omega)
    let recRes := chunkListAux N hN (xs.drop N.val)
    (head :: recRes.1, recRes.2)
  else
    ([], xs)
termination_by xs.length
decreasing_by
  simp only [List.length_drop]; omega

theorem chunkListAux_lengths {T : Type _} (N : Std.Usize) (hN : 0 < N.val) (xs : List T) :
    (chunkListAux N hN xs).1.length = xs.length / N.val ∧
    (chunkListAux N hN xs).2.length = xs.length % N.val := by
  unfold chunkListAux
  split
  · next h =>
    have ih := chunkListAux_lengths N hN (xs.drop N.val)
    simp only [List.length_cons, List.length_drop] at ih ⊢
    constructor
    · rw [ih.1, Nat.div_eq_sub_div hN h]
    · rw [ih.2, Nat.mod_eq_sub_mod h]
  · next h =>
    simp only [List.length_nil]
    have hlt : xs.length < N.val := by omega
    exact ⟨(Nat.div_eq_of_lt hlt).symm, (Nat.mod_eq_of_lt hlt).symm⟩
termination_by xs.length
decreasing_by
  simp only [List.length_drop]; omega

theorem chunkListAux_fst_getElem {T : Type _} (N : Std.Usize) (hN : 0 < N.val) (xs : List T)
    (i : Nat) (hi : i < (chunkListAux N hN xs).1.length) :
    ((chunkListAux N hN xs).1[i]'hi).val = (xs.drop (i * N.val)).take N.val := by
  unfold chunkListAux at hi ⊢
  split at hi
  · next h =>
    simp only [h, ↓reduceDIte]
    cases i with
    | zero =>
      simp [Array.from_val]
    | succ i' =>
      have hi' : i' < (chunkListAux N hN (xs.drop N.val)).1.length := by
        simpa using hi
      have ih := chunkListAux_fst_getElem N hN (xs.drop N.val) i' hi'
      simpa [List.drop_drop, Nat.succ_mul, Nat.add_comm] using ih
  · next h =>
    simp at hi
termination_by xs.length
decreasing_by
  simp only [List.length_drop]; omega

end BlincsVerifyCoreHelpers

/-- Universally quantified host interface for the 12 public `blake3_servil_core` functions
    invoked by `crates/blincs-verify-kernels/src/servil.rs` (verifier path). -/
class Blake3CoreVerifyHost where
  init_core : Result Unit
  hash_as_bytes : blake3_servil_core.Hash → Result (Array Std.U8 32#usize)
  hasher_new : blake3_servil_core.Mode → Option Std.U64 → Result blake3_servil_core.incremental.Hasher
  hasher_update :
    blake3_servil_core.incremental.Hasher → Slice Std.U8 →
    Result (blake3_servil_core.incremental.Hasher ×
      (blake3_servil_core.incremental.Hasher → blake3_servil_core.incremental.Hasher))
  hasher_finalize : blake3_servil_core.incremental.Hasher → Result blake3_servil_core.Hash
  compressor_new : blake3_servil_core.Mode → Result blake3_servil_core.throughput.Compressor
  compressor_on_this_core :
    blake3_servil_core.throughput.Compressor → Result blake3_servil_core.throughput.Compressor
  compressor_compress_at :
    blake3_servil_core.throughput.Compressor → Slice Std.U8 → Std.U64 → Result blake3_servil_core.Hash
  compressor_compress_many_at_trunc16 :
    ∀ {N : Std.Usize},
      blake3_servil_core.throughput.Compressor → Slice (Array Std.U8 N) → Slice Std.U64 →
      Slice (Array Std.U8 16#usize) → Result (Slice (Array Std.U8 16#usize))
  tree_hasher_new : blake3_servil_core.Mode → Result blake3_servil_core.throughput.TreeHasher
  tree_hasher_on_this_core :
    blake3_servil_core.throughput.TreeHasher → Result blake3_servil_core.throughput.TreeHasher
  tree_hasher_hash :
    blake3_servil_core.throughput.TreeHasher → Slice Std.U8 → Result blake3_servil_core.Hash

namespace blincs_verify

/-- Exact mathematical identity for `core::hint::black_box` (optimization barrier only). -/
def core.hint.black_box {T : Type _} (x : T) : Result T := ok x

/-- Constructive exact model of `core::slice::as_flattened` (`&[[T; N]] -> &[T]`). -/
def core.slice.SliceArray.as_flattened {T : Type _} {N : Std.Usize}
    (s : Slice (Array T N)) : Result (Slice T) :=
  let flat := s.val.flatMap (fun a => a.val)
  if h : flat.length ≤ Usize.max then ok (Slice.from flat h) else fail .panic

/-- Constructive exact model of `core::slice::as_chunks::<N>` (`&[T] -> (&[[T; N]], &[T])`). -/
def core.slice.Slice.as_chunks {T : Type _} (N : Std.Usize)
    (s : Slice T) : Result ((Slice (Array T N)) × (Slice T)) :=
  if hN : 0 < N.val then
    let res := BlincsVerifyCoreHelpers.chunkListAux N hN s.val
    have hlen := BlincsVerifyCoreHelpers.chunkListAux_lengths N hN s.val
    have h1 : res.1.length ≤ Usize.max := by
      have hs := s.property
      have hdiv : s.val.length / N.val ≤ s.val.length := Nat.div_le_self _ _
      have hr1 : res.1.length = s.val.length / N.val := hlen.1
      omega
    have h2 : res.2.length ≤ Usize.max := by
      have hs := s.property
      have hmod : s.val.length % N.val ≤ s.val.length := Nat.mod_le _ _
      have hr2 : res.2.length = s.val.length % N.val := hlen.2
      omega
    ok (Slice.from res.1 h1, Slice.from res.2 h2)
  else
    fail .panic

section
set_option linter.concreteInstances false
variable [host : Blake3CoreVerifyHost]

abbrev blake3_servil_core.initialize := host.init_core
abbrev blake3_servil_core.Hash.as_bytes := host.hash_as_bytes
abbrev blake3_servil_core.incremental.Hasher.new := host.hasher_new
abbrev blake3_servil_core.incremental.Hasher.update := host.hasher_update
abbrev blake3_servil_core.incremental.Hasher.finalize := host.hasher_finalize
abbrev blake3_servil_core.throughput.Compressor.new := host.compressor_new
abbrev blake3_servil_core.throughput.Compressor.on_this_core := host.compressor_on_this_core
abbrev blake3_servil_core.throughput.Compressor.compress_at := host.compressor_compress_at
abbrev blake3_servil_core.throughput.Compressor.compress_many_at_trunc16 {N : Std.Usize} :=
  @host.compressor_compress_many_at_trunc16 N
abbrev blake3_servil_core.throughput.TreeHasher.new := host.tree_hasher_new
abbrev blake3_servil_core.throughput.TreeHasher.on_this_core := host.tree_hasher_on_this_core
abbrev blake3_servil_core.throughput.TreeHasher.hash := host.tree_hasher_hash

end

end blincs_verify
