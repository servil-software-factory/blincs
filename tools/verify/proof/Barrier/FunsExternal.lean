module
public import Barrier.Types
@[expose] public section
open Aeneas Aeneas.Std
namespace rust_barrier

def toHost (s : Signet) : rust_host.Signet :=
  ⟨s.seed,⟨s.sk.sk_seed,s.sk.sk_prf⟩,⟨s.pk.p,s.pk.root⟩,⟨s.top_cache.nodes⟩⟩

def randomness.Randomness.draw (answer : _root_.randomness.Randomness) := answer

def blake3_servil_core.throughput.TreeHasher.new (mode : blake3_servil_core.Mode) : Result blincs_verify.K :=
  match mode with
  | .Keyed k => .ok k
  | _ => .fail .panic
abbrev blake3_servil_core.throughput.TreeHasher.on_this_core :=
  blincs_verify.blake3_servil_core.throughput.TreeHasher.on_this_core

variable [gate : ReleaseOps]
def content.derive_r_x_from_slice (sk : params.SecretKey) (pk : params.PublicKey) :=
  gate.derive ⟨sk.sk_seed,sk.sk_prf⟩ ⟨pk.p,pk.root⟩
def Signet.sign_once (s : Signet) := gate.sign (toHost s)
def one_time.verify_core (eng : engine.HashEngine) := gate.check ⟨eng.hasher⟩
end rust_barrier
