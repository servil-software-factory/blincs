/-
  BlincsSigner/FunsExternal.lean — Universally quantified `blake3_servil_core` (`0.21.0`)
  public API hooks (`Blake3CoreSignHost extends Blake3CoreVerifyHost`) + constructive Rust
  `core` slice/hint primitives on the `#![no_std]` signer extraction.

  Zero custom axioms and zero `opaque` declarations:
  - `crates/blincs-verify/src/backend.rs` and `src/backend.rs` (all 15 `VerifyBackend` +
    3 `StreamHasher` + 10 `SignBackend` methods) are live-extracted transparently into
    `BlincsSigner/Funs.lean`.
  - The external boundary consists of the 14 public `blake3_servil_core` (`0.21.0`) API
    functions (specified in `ServilVerifyProof.lean` / `ServilSignerProof.lean`) plus
    constructive models of `core::hint::black_box`, `as_chunks{,_mut}`, and `as_flattened{,_mut}`.
-/
import Aeneas
import BlincsVerify.FunsExternal
import BlincsSigner.Types
open Aeneas Aeneas.Std Result ControlFlow Error
open blincs

/-- Exact namespace transport from signer `blake3_servil_core.Mode` to verifier `Mode`. -/
def blincsToVerifyMode :
    blincs.blake3_servil_core.Mode → blincs_verify.blake3_servil_core.Mode
  | .Plain => .Plain
  | .Keyed k => .Keyed k
  | .DeriveKey s => .DeriveKey s
  | .DeriveKeyWith ck => .DeriveKeyWith ck

/-- Universally quantified host interface for all 14 public `blake3_servil_core` functions
    invoked by `crates/blincs-verify-kernels/src/servil.rs` (verifier + `#![no_std]` signer). -/
class Blake3CoreSignHost extends Blake3CoreVerifyHost where
  compressor_compress_counter_range :
    blake3_servil_core.throughput.Compressor → Slice Std.U8 → Std.U64 →
    Slice (Array Std.U8 32#usize) → Result (Slice (Array Std.U8 32#usize))
  compressor_compress_chains_16_strided_trunc16 :
    blake3_servil_core.throughput.Compressor → Slice (Array Std.U8 16#usize) →
    Std.U64 → Std.U32 → Std.U32 → Slice (Array Std.U8 16#usize) →
    Result (Slice (Array Std.U8 16#usize))

namespace blincs

/-- Exact mathematical identity for `core::hint::black_box` (optimization barrier only). -/
def core.hint.black_box {T : Type _} (x : T) : Result T := ok x

/-- Constructive exact model of `core::slice::as_flattened` (`&[[T; N]] -> &[T]`). -/
def core.slice.SliceArray.as_flattened {T : Type _} {N : Std.Usize}
    (s : Slice (Array T N)) : Result (Slice T) :=
  blincs_verify.core.slice.SliceArray.as_flattened s

/-- Constructive exact model of `core::slice::as_chunks::<N>` (`&[T] -> (&[[T; N]], &[T])`). -/
def core.slice.Slice.as_chunks {T : Type _} (N : Std.Usize)
    (s : Slice T) : Result ((Slice (Array T N)) × (Slice T)) :=
  blincs_verify.core.slice.Slice.as_chunks N s

/-- Constructive model of `core::slice::as_chunks_mut::<N>`:
    forward splits `s` identically to `as_chunks::<N>`; backward reassembles the
    mutated chunk slice and remainder slice back into a flat `Slice T` (faithful for
    length-preserving mutable borrows; the unreachable `else s` guard is only for Lean's
    `Slice` length invariant). -/
def core.slice.Slice.as_chunks_mut {T : Type _} (N : Std.Usize)
    (s : Slice T) :
    Result (((Slice (Array T N)) × (Slice T)) ×
      (((Slice (Array T N)) × (Slice T)) → Slice T)) :=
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
    let back : (Slice (Array T N) × Slice T) → Slice T := fun p =>
      let flat := p.1.val.flatMap Array.val ++ p.2.val
      if h : flat.length ≤ Usize.max then Slice.from flat h else s
    ok ((Slice.from res.1 h1, Slice.from res.2 h2), back)
  else
    fail .panic

/-- Constructive model of `core::slice::as_flattened_mut`:
    forward flattens `&mut [[T; N]] -> &mut [T]`; backward re-chunks the mutated
    flat slice back into `Slice (Array T N)` (faithful for length-preserving writes when
    `N > 0`; `else s` handles zero-length `N = 0` where forward already returned empty). -/
def core.slice.SliceArray.as_flattened_mut {T : Type _} {N : Std.Usize}
    (s : Slice (Array T N)) : Result ((Slice T) × (Slice T → Slice (Array T N))) :=
  let flat := s.val.flatMap Array.val
  if h : flat.length ≤ Usize.max then
    let back : Slice T → Slice (Array T N) := fun flat' =>
      if hN : 0 < N.val then
        let res := BlincsVerifyCoreHelpers.chunkListAux N hN flat'.val
        have hlen := BlincsVerifyCoreHelpers.chunkListAux_lengths N hN flat'.val
        have h1 : res.1.length ≤ Usize.max := by
          have hs := flat'.property
          have hdiv : flat'.val.length / N.val ≤ flat'.val.length := Nat.div_le_self _ _
          have hr1 : res.1.length = flat'.val.length / N.val := hlen.1
          omega
        Slice.from res.1 h1
      else
        s
    ok (Slice.from flat h, back)
  else
    fail .panic

section
set_option linter.concreteInstances false
variable [host : Blake3CoreSignHost]

abbrev blake3_servil_core.initialize := host.init_core
abbrev blake3_servil_core.Hash.as_bytes := host.hash_as_bytes
abbrev blake3_servil_core.incremental.Hasher.new (m : blake3_servil_core.Mode) (hint : Option Std.U64) :=
  host.hasher_new (blincsToVerifyMode m) hint
abbrev blake3_servil_core.incremental.Hasher.update := host.hasher_update
abbrev blake3_servil_core.incremental.Hasher.finalize := host.hasher_finalize
abbrev blake3_servil_core.throughput.Compressor.new (m : blake3_servil_core.Mode) :=
  host.compressor_new (blincsToVerifyMode m)
abbrev blake3_servil_core.throughput.Compressor.on_this_core := host.compressor_on_this_core
abbrev blake3_servil_core.throughput.Compressor.compress_at := host.compressor_compress_at
abbrev blake3_servil_core.throughput.Compressor.compress_many_at_trunc16 {N : Std.Usize} :=
  @host.compressor_compress_many_at_trunc16 N
abbrev blake3_servil_core.throughput.Compressor.compress_counter_range :=
  host.compressor_compress_counter_range
abbrev blake3_servil_core.throughput.Compressor.compress_chains_16_strided_trunc16 :=
  host.compressor_compress_chains_16_strided_trunc16
abbrev blake3_servil_core.throughput.TreeHasher.new (m : blake3_servil_core.Mode) :=
  host.tree_hasher_new (blincsToVerifyMode m)
abbrev blake3_servil_core.throughput.TreeHasher.on_this_core := host.tree_hasher_on_this_core
abbrev blake3_servil_core.throughput.TreeHasher.hash := host.tree_hasher_hash

end

end blincs
