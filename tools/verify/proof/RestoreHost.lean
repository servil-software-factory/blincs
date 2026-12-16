import RestoreId
import ProfileEnd

/-! The no-default-features load path and a persisted pair from the host
    release signer. No copying of the host's 512 KiB cache is involved. -/
open Aeneas Aeneas.Std Result rust_restore
namespace Source.Compact

set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

def withoutCache (s : rust_host.Signet) : Handle :=
  ⟨s.seed,⟨s.sk.sk_seed,s.sk.sk_prf⟩,⟨s.pk.p,s.pk.root⟩⟩

section
variable [lib : blincs_verify.Engine]

private theorem host_expand (x : Block64) :
    rust_host.release.params.SecretKey.from_keypair_seed x = (do
      let (sk,p) ← release.params.SecretKey.from_keypair_seed x
      ok (⟨sk.sk_seed,sk.sk_prf⟩,p)) := by
  have desktop (k : Key) : rust_host.release.engine.HashEngine.new k .OnCore = ok ⟨k⟩ :=
    Desktop.make k .OnCore
  simp only [rust_host.release.params.SecretKey.from_keypair_seed,
    release.params.SecretKey.from_keypair_seed,Std.lift,Std.Array.to_slice_mut,
    Std.bind_assoc,bind_ok,uncurry_apply_pair,desktop,keyed]
  rfl'

/-- Same library replies, any host cache builder. If the host created
    this signer and published this ID, the compact import recovers the
    same four fields, including the internal derived key and the root. -/
theorem from_host [rust_host.Workers] (x : Block64) (s : rust_host.Signet) (id : rust_host.SignetId)
    (made : rust_host.release.Signet.from_seed x = ok s) (published : rust_host.release.Signet.id s = ok id) :
    release.compact.CompactSignet.try_from_seed_and_id x ⟨id.bytes⟩ = ok (.Ok (withoutCache s)) := by
  have raw : rust_host.release.params.PublicKey.pk_bytes s.pk = ok (identifier s.pk.p s.pk.root) := by
    have same : rust_host.release.params.PublicKey.pk_bytes s.pk =
        release.params.PublicKey.pk_bytes ⟨s.pk.p,s.pk.root⟩ := by rfl'
    rw [same,encode]
  simp only [rust_host.release.Signet.id,raw,bind_ok,rust_host.release.SignetId.from_bytes,
    Guards.finishes,ok.injEq] at published
  obtain ⟨_,_,rfl⟩ := published
  simp only [rust_host.release.Signet.from_seed,host_expand,expand,Std.bind_assoc,uncurry_apply_pair,
    rust_host.release.params.PublicKey.new,rust_host.release.params.ensure_init,
    rust_host.blake3_servil_core.initialize,bind_ok,Guards.finishes,ok.injEq] at made
  obtain ⟨_,init,_,_,f,run,c,_,r,_,_,_,rfl⟩ := made
  rw [loaded]
  simp only [withoutCache,halves,handle,true_and]
  exact ⟨init,f,run,rfl⟩
end

open Profile Optimized in
/-- Under the same lower-service contracts as the host proof, obtain
    the saved pair from the actual constructor. This is not a claim that
    restoring an unauthenticated pair will detect a changed root. -/
theorem transfer {g : rust_office.Gears} (h : Hardware.Lower g) (policy : Hardware.Policy)
    (x : Block64) :
    let e := Office.linked g policy
    let b := Rapid.install e.base
    ∃ (s : rust_host.Signet) (id : rust_host.SignetId),
      @rust_host.release.Signet.from_seed b (Carry.workers e Loans.start) x = ok s ∧
      @rust_host.release.Signet.id b s = ok id ∧
      @release.compact.CompactSignet.try_from_seed_and_id b x ⟨id.bytes⟩ = ok (.Ok (withoutCache s)) ∧
      release.compact.CompactSignet.impl.seed (withoutCache s) = ok x ∧
      @release.compact.CompactSignet.id b (withoutCache s) = ok ⟨id.bytes⟩ := by
  intro e b
  have law := Office.law h policy
  obtain ⟨k,p,rfl⟩ := all_material x
  obtain ⟨s,_,_,_,_,made,rep⟩ := End.boot law Loans.start Loans.live_start k p
  obtain ⟨id,hi,_⟩ := End.identifier law s k p rep
  have load := @from_host b (Carry.workers e Loans.start) _ s id made hi
  have back := @roundtrip b _ _ _ load
  exact ⟨s,id,made,hi,load,back.2.1,back.2.2.1⟩

end Source.Compact
#print axioms Source.Compact.from_host
#print axioms Source.Compact.transfer
