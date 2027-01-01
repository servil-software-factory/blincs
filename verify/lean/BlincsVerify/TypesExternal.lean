/-
  BlincsVerify/TypesExternal.lean — Standard-axiom carrier types for the 5 public
  `blake3_servil_core` (`0.21.0`) types referenced by live-extracted
  `crates/blincs-verify/src/backend.rs` and `src/backend.rs`.

  Every transition on these carriers (`initialize`, `Compressor::*`, `TreeHasher::*`,
  `incremental::Hasher::*`, `Hash::as_bytes`) is universally quantified through
  `Blake3CoreVerifyHost` in `BlincsVerify/FunsExternal.lean` (no custom axioms and no
  `opaque` declarations). Their fields exist solely for the constructive non-vacuity
  witnesses (`blake3_core_verify_sound_inhabited`, `blake3_core_sign_sound_inhabited`);
  proofs over `Blake3CoreVerifyHost` / `Blake3CoreSignHost` treat them purely through
  abstract state predicates and never inspect carrier fields.
-/
import Aeneas
open Aeneas Aeneas.Std Result ControlFlow Error

/-- Mode tag carrier used solely by the constructive non-vacuity witness
    `blake3_core_verify_sound_inhabited`. Proofs over `Blake3CoreVerifyHost`
    are universally quantified over abstract state predicates and never inspect
    this representation. -/
inductive blake3_servil_core.ModeTag where
  | plain : blake3_servil_core.ModeTag
  | keyed : List UInt8 → blake3_servil_core.ModeTag
  | other : blake3_servil_core.ModeTag

/-- Carrier type for `blake3_servil_core::ContextKey` (fields used only by constructive witnesses). -/
structure blake3_servil_core.ContextKey where
  raw : List UInt8

/-- Carrier type for `blake3_servil_core::Hash` (fields used only by constructive witnesses). -/
structure blake3_servil_core.Hash where
  bytes : List UInt8

/-- Carrier type for `blake3_servil_core::throughput::Compressor` (fields used only by constructive witnesses). -/
structure blake3_servil_core.throughput.Compressor where
  mode : blake3_servil_core.ModeTag

/-- Carrier type for `blake3_servil_core::throughput::TreeHasher` (fields used only by constructive witnesses). -/
structure blake3_servil_core.throughput.TreeHasher where
  mode : blake3_servil_core.ModeTag

/-- Carrier type for `blake3_servil_core::incremental::Hasher` (fields used only by constructive witnesses). -/
structure blake3_servil_core.incremental.Hasher where
  mode : blake3_servil_core.ModeTag
  absorbed : List UInt8
