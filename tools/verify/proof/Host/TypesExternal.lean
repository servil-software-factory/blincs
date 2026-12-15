module
public import BlincsVerify.FunsExternal
public import Blincs.Funs
@[expose] public section
open Aeneas Aeneas.Std

/- The blake3_servil_core carriers are shared with the standalone verifier.
   The Rust call makes exactly one external draw. Model the *response* including
   failure, not generation or independence of the random words. -/
abbrev randomness.Randomness := Result (Std.Array U8 32#usize)
