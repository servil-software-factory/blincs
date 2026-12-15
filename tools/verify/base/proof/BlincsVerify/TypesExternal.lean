module
public import Adapters
@[expose] public section
open Aeneas Aeneas.Std
/- Abstract library carriers for the keyed path. Observe hash bytes and the
   current key, not the CPU dispatch configuration. ContextKey is unused. -/
namespace blake3_servil_core
abbrev ContextKey := Std.Array U8 32#usize
abbrev Hash := Std.Array U8 32#usize
abbrev throughput.TreeHasher := Std.Array U8 32#usize
end blake3_servil_core
