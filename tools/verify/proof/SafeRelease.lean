import Completion
import HardenProof

open Aeneas Aeneas.Std Result
namespace Source.Guards
open rust_barrier

/-- Install the dev workers separately from the guard proofs: neither
    `Guards` nor `HardenProof` needs correct callee implementations. -/
@[instance_reducible] def extracted (lib : blincs_verify.Engine) (w : rust_host.Workers) : ReleaseOps where
  derive := @rust_host.content.derive_r_x_from_slice lib
  sign := @rust_host.Signet.sign_once w
  check := @rust_host.one_time.verify_core lib

def wrap (s : rust_host.Signet) : Signet :=
  ⟨s.seed,⟨s.sk.sk_seed,s.sk.sk_prf⟩,⟨s.pk.p,s.pk.root⟩,⟨s.top_cache.nodes⟩⟩

theorem host_gate (lib : blincs_verify.Engine) (w : rust_host.Workers)
    (s : rust_host.Signet) (draw : Result Key) (m : S U8) :
    @rust_host.Signet.imprint lib w s draw m =
      @Signet.imprint (extracted lib w) (wrap s) draw m := by
  simp only [rust_host.Signet.imprint,Signet.imprint,rust_host.Signet.imprint_with_opt_rand,
    Signet.imprint_with_opt_rand,rust_host.Signet.sign_from_r_x,Signet.sign_from_r_x,
    rust_host.params.PublicKey.engine,rust_host.engine.HashEngine.new,
    rust_host.blake3_servil_core.throughput.TreeHasher.new,
    rust_host.blake3_servil_core.throughput.TreeHasher.on_this_core,
    params.PublicKey.engine,engine.HashEngine.new,blake3_servil_core.throughput.TreeHasher.new,
    blake3_servil_core.throughput.TreeHasher.on_this_core,
    blincs_verify.blake3_servil_core.throughput.TreeHasher.on_this_core,bind_ok,
    params.PublicKey.impl.root,rust_host.params.PublicKey.impl.root]
  rfl'
end Source.Guards

namespace Source.Hardware
open Optimized

def hardened (s : rust_host.Signet) : rust_harden.Signet :=
  ⟨s.seed,⟨s.sk.sk_seed,s.sk.sk_prf⟩,⟨s.pk.p,s.pk.root⟩,⟨s.top_cache.nodes⟩⟩

/-- Install the dev workers in the two-pass gate. This also covers failures;
    it does not require well-formed keys, successful draws or good hashes. -/
theorem both_gates (B : blincs_verify.Engine) (w : rust_host.Workers) (s : rust_host.Signet)
    (draw : Result Key) (m : S U8) :
    @rust_harden.Signet.imprint (Guards.extracted B w) (hardened s) draw m =
      @rust_host.Signet.imprint B w s draw m := by
  exact (@Hardening.public_result (Guards.extracted B w) (hardened s) draw m).trans
    (Guards.host_gate B w s draw m).symm

/-- With successful seed and hedge replies and the lower service contract,
    even the two-pass gate yields the specified signature, accepted by both
    in-memory clients. Only the *gate*, not the installed workers, is also
    extracted under `--release --features glitch-hardening`. -/
theorem gated_roundtrip {g : rust_office.Gears} (h : Lower g) (b : Policy)
    (x : Block64) (o : Key) (m : S U8) :
    let e := linked g b; let B := host e.base; let w := signer e fresh
    let seed := Blincs.B3.buffer (bytes x).val; let coin := Blincs.B3.buffer (bytes o).val
    ∃ (s : rust_host.Signet) (id : rust_host.SignetId) (y : Signature),
      @rust_host.Signet.from_seed B w x = ok s ∧ @rust_host.Signet.id B s = ok id ∧
      @rust_harden.Signet.imprint (Guards.extracted B w) (hardened s) (ok o) m = ok y ∧
      Blincs.sign seed (Blincs.B3.buffer (bytes id.bytes).val) (Blincs.B3.buffer (msg m).val) (some coin) =
        some (Blincs.B3.buffer (bytes y).val) ∧
      @rust_intake.host (board e) id.bytes.to_slice m y.to_slice = ok true ∧
      @rust_intake.standalone (board e) id.bytes.to_slice m y.to_slice = ok true := by
  obtain ⟨s,id,y,_,setup,_,ident,output,_,spec,_,clients⟩ := exchange h b x o m
  exact ⟨s,id,y,setup,ident,(both_gates ..).trans output,spec,clients⟩

end Source.Hardware
#print axioms Source.Guards.host_gate
#print axioms Source.Hardware.both_gates
#print axioms Source.Hardware.gated_roundtrip
