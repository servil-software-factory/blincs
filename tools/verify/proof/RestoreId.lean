import RestoreKey

/-! Check re-encoding rather than assuming the public accessors return
    what a caller supplied. In particular no part of the 16-byte root is
    recovered from the seed by either restoration constructor. -/
open Aeneas Aeneas.Std Result rust_restore
namespace Source.Compact

set_option maxRecDepth 8000

theorem encode (p : Key) (r : Leaf) :
    release.params.PublicKey.pk_bytes ⟨p,r⟩ = ok (identifier p r) := by
  obtain ⟨s,a,left,l,first⟩ := write0 (Std.Array.repeat 48#usize 0#u8) 32#usize (by simp)
  obtain ⟨t,b,right,k,second⟩ := Desktop.writeFrom (a p.to_slice) 32#usize (by simp)
  have put : b r.to_slice = identifier p r := by
    apply Std.Array.ext
    rw [second,first,valLit]
    simp [identifier,List.setSlice!,List.take_of_length_le]
  simp only [release.params.PublicKey.pk_bytes,release.params.KEY_LEN,left,bind_ok,uncurry_apply_pair,
    Std.lift,cp s p.to_slice (by simp [l]),right,cp t r.to_slice (by simp [k]),put]

variable [lib : blincs_verify.Engine]

/-- Only the PRF tweak uses wrapping arithmetic on this route.
    Both profiles agree on returned errors, startup and service failures. -/
theorem profiles (x : Block64) (id : SignetId) (s : Handle) :
    compact.CompactSignet.try_from_seed_and_id x id = release.compact.CompactSignet.try_from_seed_and_id x id ∧
    compact.CompactSignet.from_seed_and_id x id = release.compact.CompactSignet.from_seed_and_id x id ∧
    compact.CompactSignet.impl.seed s = release.compact.CompactSignet.impl.seed s ∧
    compact.CompactSignet.id s = release.compact.CompactSignet.id s := by
  have tweak : params.t_sk_prf = release.params.t_sk_prf := by rfl'
  have same : params.SecretKey.from_keypair_seed x = release.params.SecretKey.from_keypair_seed x := by
    simp only [params.SecretKey.from_keypair_seed,release.params.SecretKey.from_keypair_seed,tweak]; rfl'
  have attempt : compact.CompactSignet.try_from_seed_and_id x id =
      release.compact.CompactSignet.try_from_seed_and_id x id := by
    simp only [compact.CompactSignet.try_from_seed_and_id,release.compact.CompactSignet.try_from_seed_and_id,same]; rfl'
  refine ⟨attempt,?_,rfl,?_⟩
  · rw [compact.CompactSignet.from_seed_and_id,release.compact.CompactSignet.from_seed_and_id,attempt]; rfl'
  · rfl'

/-- This holds for every input pair that actually returns a compact
    signer. It does not require the supplied identity to be genuine. -/
theorem roundtrip (x : Block64) (id : SignetId) (s : Handle)
    (made : release.compact.CompactSignet.try_from_seed_and_id x id = ok (.Ok s)) :
    release.compact.CompactSignet.from_seed_and_id x id = ok s ∧
    release.compact.CompactSignet.impl.seed s = ok x ∧
    release.compact.CompactSignet.id s = ok id ∧ s.sk.sk_seed = privatePart x ∧
    s.pk.p = publicPart x ∧ s.pk.root = vk1 id.bytes := by
  have fast : release.compact.CompactSignet.from_seed_and_id x id = ok s := by
    simp only [release.compact.CompactSignet.from_seed_and_id,made,bind_ok,core.result.Result.expect]
  obtain ⟨init,matchP,f,_,rfl⟩ := (loaded x id s).mp made
  refine ⟨fast,rfl,?_,rfl,rfl,rfl⟩
  simp only [release.compact.CompactSignet.id,handle,encode,release.SignetId.from_bytes,
    release.params.ensure_init,blake3_servil_core.initialize,init,bind_ok,matchP,join]

/-- Holding *every* seed byte fixed, vary only the root. The constructor
    accepts **any** such root once the services reply. This is why a caller
    must authenticate the stored identifier, not use this test as a pin. -/
theorem any_root (x : Block64) (f : Key) (ready : lib.init = ok ()) (call : derived x = ok f) :
    ∀ root : Leaf, let id : SignetId := ⟨identifier (publicPart x) root⟩
      release.compact.CompactSignet.try_from_seed_and_id x id = ok (.Ok (handle x f root)) ∧
      release.compact.CompactSignet.id (handle x f root) = ok id := by
  intro root id
  have made : release.compact.CompactSignet.try_from_seed_and_id x id = ok (.Ok (handle x f root)) := by
    rw [loaded]
    exact ⟨ready,(halves ..).1.symm,f,call,by rw [show vk1 id.bytes = root from (halves ..).2]⟩
  exact ⟨made,(roundtrip x id _ made).2.2.1⟩

end Source.Compact
#print axioms Source.Compact.encode
#print axioms Source.Compact.profiles
#print axioms Source.Compact.roundtrip
#print axioms Source.Compact.any_root
