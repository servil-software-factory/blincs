module
public import Host.Funs
@[expose] public section
open Aeneas Aeneas.Std
namespace rust_issue

/- Only an abstract tag for the returned io::Error; generate propagates it
   without inspecting or formatting it. No assumption on the draw process. -/
abbrev core.io.error.Error := Nat
abbrev randomness.Randomness := Result (core.result.Result (Std.Array U8 64#usize) core.io.error.Error)
end rust_issue
