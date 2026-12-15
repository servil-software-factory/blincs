module
public import Compare.Types
public import DigestBlock
@[expose] public section
open Aeneas Aeneas.Std

/-- Functional interpretation of the pinned 13-instruction template; not a
    verified assembler, ISA, ABI, memory-safety or timing model. -/
def rust_compare.blake3_servil_core.ct.eq_32 (a b : Std.Array U8 32#usize) : Result Bool :=
  .ok (Source.Digest.eq32 a b)
