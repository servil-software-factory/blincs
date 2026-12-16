import ProfileHost
import Rel.Issue
import SafeRelease

/-! The release key and challenge computations. Reconnect both ordinary
    and hardened return gates to the release workers, not dev workers. -/
open Aeneas Aeneas.Std Result rust_host
namespace Source.Profile.Signing
open Optimized

set_option maxRecDepth 16000
set_option maxHeartbeats 1700000

private theorem sk : Keeps params.t_sk_prf release.params.t_sk_prf := by
  simp only [params.t_sk_prf,release.params.t_sk_prf,global_simps]
  exact Keeps.shli ..

private theorem salt : Keeps params.t_kdf_salt release.params.t_kdf_salt := by
  simp only [params.t_kdf_salt,release.params.t_kdf_salt,global_simps]
  exact Keeps.shli ..

section
variable [b : blincs_verify.Engine]

theorem expand (x) : Keeps (params.SecretKey.from_keypair_seed x) (release.params.SecretKey.from_keypair_seed x) := by
  simp only [params.SecretKey.from_keypair_seed,release.params.SecretKey.from_keypair_seed,global_simps]
  follow_profile
  all_goals first | with_reducible apply sk | exact Keeps.same _

theorem derive (s p o m) : Keeps (content.derive_r_x_from_slice s p o m)
    (release.content.derive_r_x_from_slice s p o m) := by
  simp only [content.derive_r_x_from_slice,release.content.derive_r_x_from_slice,
    params.SecretKey.derive_k_salt,release.params.SecretKey.derive_k_salt,
    params.PublicKey.derive_k_msg,release.params.PublicKey.derive_k_msg,
    params.PublicKey.finalize_h_msg,release.params.PublicKey.finalize_h_msg]
  follow_profile
  all_goals first
    | with_reducible apply salt
    | with_reducible apply Host.kmsg
    | with_reducible apply Host.fin
    | with_unfolding_all exact Keeps.same _
end

theorem core {e : Services} (h : Matches e) (p r x s) :
    @release.one_time.verify_core (Rapid.install e.base) p r x s =
      @one_time.verify_core (host e.base) p r x s := by
  cases p with
  | mk k =>
    rw [Desktop.root (B := host e.base) h.lib.toHashLaw h.wots]
    exact (@Host.core (Rapid.install e.base) _ r x s).ret
      (Desktop.root (B := Rapid.install e.base) (Rapid.lib h).toHashLaw (Rapid.wots h) k r x s)

@[instance_reducible] def gate (b : blincs_verify.Engine) (w : Workers) : ReleaseOps where
  derive := @release.content.derive_r_x_from_slice b
  sign := @release.Signet.sign_once w
  check := @release.one_time.verify_core b

private theorem finish (b : blincs_verify.Engine) (w : Workers) (s : Signet) (r x : Key) :
    @release.Signet.sign_from_r_x b w s r x =
      @rust_barrier.Signet.sign_from_r_x (gate b w) (Guards.wrap s) r x := by
  simp +instances only [release.Signet.sign_from_r_x,rust_barrier.Signet.sign_from_r_x,
    release.params.PublicKey.engine,release.engine.HashEngine.new,
    blake3_servil_core.throughput.TreeHasher.new,blake3_servil_core.throughput.TreeHasher.on_this_core,
    rust_barrier.params.PublicKey.engine,rust_barrier.engine.HashEngine.new,
    rust_barrier.blake3_servil_core.throughput.TreeHasher.new,
    rust_barrier.blake3_servil_core.throughput.TreeHasher.on_this_core,
    blincs_verify.blake3_servil_core.throughput.TreeHasher.on_this_core,bind_ok,
    rust_barrier.params.PublicKey.impl.root,release.params.PublicKey.impl.root,
    Guards.wrap,gate,rust_barrier.toHost,rust_barrier.Signet.sign_once,rust_barrier.one_time.verify_core]

theorem ordinary (b : blincs_verify.Engine) (w : Workers) (s : Signet) (draw : Result Key) (m : S U8) :
    @release.Signet.imprint b w s draw m =
      @rust_barrier.Signet.imprint (gate b w) (Guards.wrap s) draw m := by
  simp only [release.Signet.imprint,rust_barrier.Signet.imprint,release.Signet.imprint_with_opt_rand,
    rust_barrier.Signet.imprint_with_opt_rand,finish]
  rfl'

/-- Equality in deterministic value semantics. The separate comparison
    theorem still covers arbitrary *different* candidate signatures. -/
theorem hardened (b : blincs_verify.Engine) (w : Workers) (s : Signet) (draw : Result Key) (m : S U8) :
    @rust_harden.Signet.imprint (gate b w) (Hardware.hardened s) draw m =
      @release.Signet.imprint b w s draw m :=
  (@Hardening.public_result (gate b w) (Hardware.hardened s) draw m).trans (ordinary b w s draw m).symm

end Source.Profile.Signing
#print axioms Source.Profile.Signing.expand
#print axioms Source.Profile.Signing.derive
#print axioms Source.Profile.Signing.core
#print axioms Source.Profile.Signing.ordinary
#print axioms Source.Profile.Signing.hardened
