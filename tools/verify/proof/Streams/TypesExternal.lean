module
-- Order the generated Mode / Dispatch discriminants after the slice gates.
public import QuickVerify.Types
public import Wave.FunsExternal
@[expose] public section
open Aeneas Aeneas.Std
namespace rust_streams

/-- Value boundary for keyed incremental BLAKE3. Record only the key and
    bytes absorbed so far. The actual digest service is parameterized below;
    no assertion about internal storage, chunk scheduling, allocation or time. -/
structure blake3_servil_core.incremental.Hasher where
  key : blincs_verify.K
  seen : List U8

structure core.slice.iter.Chunks (T : Type u) where
  rest : Slice T
  width : Usize

end rust_streams
