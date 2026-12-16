module
public import Issue.FunsExternal
public import Rel.Host
@[expose] public section
open Aeneas Aeneas.Std
namespace rust_issue.release

variable [lib : blincs_verify.Engine] [ops : rust_host.Workers]

def Signet.from_seed (bytes : Std.Array U8 64#usize) : Result Signet := do
  let s ← rust_host.release.Signet.from_seed bytes
  .ok (wrap s)

end rust_issue.release
