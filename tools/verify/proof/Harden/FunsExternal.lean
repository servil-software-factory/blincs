module
public import Harden.Types
@[expose] public section
open Aeneas Aeneas.Std
namespace rust_harden

/- Value semantics of Rust `black_box`. No assumption that any given
   compiler will preserve an instruction sequence or a timing property. -/
def core.hint.black_box {T : Type _} (x : T) : Result T := .ok x

def ordinary (s : Signet) : rust_barrier.Signet :=
  ⟨s.seed,⟨s.sk.sk_seed,s.sk.sk_prf⟩,⟨s.pk.p,s.pk.root⟩,⟨s.top_cache.nodes⟩⟩

abbrev randomness.Randomness.draw := rust_barrier.randomness.Randomness.draw
def blake3_servil_core.throughput.TreeHasher.new (mode : blake3_servil_core.Mode) : Result blincs_verify.K :=
  match mode with
  | .Keyed k => .ok k
  | _ => .fail .panic
abbrev blake3_servil_core.throughput.TreeHasher.on_this_core :=
  rust_barrier.blake3_servil_core.throughput.TreeHasher.on_this_core

variable [gate : ReleaseOps]
def content.derive_r_x_from_slice (sk : params.SecretKey) (pk : params.PublicKey) :=
  gate.derive ⟨sk.sk_seed,sk.sk_prf⟩ ⟨pk.p,pk.root⟩
def Signet.sign_once (s : Signet) := gate.sign (rust_barrier.toHost (ordinary s))
def one_time.verify_core (eng : engine.HashEngine) := gate.check ⟨eng.hasher⟩
end rust_harden
