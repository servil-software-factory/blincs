/-
  BlincsHost/TypesExternal.lean — Reuses the standard-axiom carrier types from
  `BlincsVerify.TypesExternal` and the live-extracted `blincs_verify.shape.Shape`
  from `BlincsVerify.Types` (0 axioms, 0 opaques).
-/
import BlincsVerify.TypesExternal
import BlincsVerify.Types

namespace BlincsHost

abbrev blake3_servil_core.Hash := _root_.blake3_servil_core.Hash
abbrev blake3_servil_core.ContextKey := _root_.blake3_servil_core.ContextKey
abbrev blake3_servil_core.throughput.Compressor := _root_.blake3_servil_core.throughput.Compressor
abbrev blincs_verify.backend.Blake3ServilBackend := _root_.blincs_verify.backend.Blake3ServilBackend
abbrev blincs_verify.shape.Shape := _root_.blincs_verify.shape.Shape
abbrev blincs_verify.shape.InvalidShape := _root_.blincs_verify.shape.InvalidShape
abbrev blincs_verify.VerifyingKey := _root_.blincs_verify.VerifyingKey

end BlincsHost
