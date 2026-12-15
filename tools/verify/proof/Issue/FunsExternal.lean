module
public import Issue.Types
@[expose] public section
open Aeneas Aeneas.Std
namespace rust_issue

def randomness.Randomness.draw_for_keygen_64 (answer : randomness.Randomness) := answer

def wrap (s : rust_host.Signet) : Signet := {
  seed := s.seed
  sk := { sk_seed := s.sk.sk_seed, sk_prf := s.sk.sk_prf }
  pk := { p := s.pk.p, root := s.pk.root }
  top_cache := { nodes := s.top_cache.nodes } }

def unpack (s : Signet) : rust_host.Signet := {
  seed := s.seed
  sk := { sk_seed := s.sk.sk_seed, sk_prf := s.sk.sk_prf }
  pk := { p := s.pk.p, root := s.pk.root }
  top_cache := { nodes := s.top_cache.nodes } }

variable [lib : blincs_verify.Engine] [ops : rust_host.Workers]
abbrev blake3_servil_core.«initialize» := lib.init

def Signet.from_seed (bytes : Std.Array U8 64#usize) : Result Signet := do
  let s ← rust_host.Signet.from_seed bytes
  .ok (wrap s)
end rust_issue
