import MeshWrap
import Relay.Funs
import Rel.Relay

/-! Why checking the challenge internally also verifies the caller's
    actual message. Same deterministic library replies on both calls;
    no hash, cache, proof-of-possession or signature-validity law yet. -/
open Aeneas Aeneas.Std Result rust_relay
namespace Source.Compact.Bare

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

/-- This profile has only the on-core dispatcher. -/
theorem select (k : Key) : release.engine.HashEngine.new k .OnCore = ok ⟨k⟩ := by
  simp only [release.engine.HashEngine.new,blake3_servil_core.throughput.TreeHasher.new,
    blake3_servil_core.throughput.TreeHasher.on_this_core,
    blincs_verify.blake3_servil_core.throughput.TreeHasher.on_this_core,bind_ok]

theorem fields (id : SignetId) : release.SignetId.split id = ok (vk0 id.bytes,vk1 id.bytes) :=
  Eq.trans (show _ = rust_host.SignetId.split id by rfl') (Desktop.split id)

variable [lib : blincs_verify.Engine]

/-- Cold keyed message call, including the initialization effect. -/
theorem cold (p : Key) (m : S U8) : release.content.hash_message_slice p m =
    (do let _ ← lib.init; lib.hash p m) := by
  simp only [release.content.hash_message_slice,release.params.ensure_init,blake3_servil_core.initialize,
    blake3_servil_core.convenience.hash_with,blake3_servil_core.Hash.as_bytes,
    blincs_verify.blake3_servil_core.Hash.as_bytes,Std.bind_pure]

/-- Keep the exact key and digest replies from signing. They are what
    the public verifier computes when the prefix is that salt. -/
theorem challenge {sk : params.SecretKey} {pk : params.PublicKey} {o r x : Key} {m : S U8}
    (derive : release.content.derive_r_x_from_slice sk pk o m = ok (r,x)) :
    ∃ k d, release.params.PublicKey.derive_k_msg pk r = ok k ∧
      release.content.hash_message_slice k m = ok d ∧ release.params.PublicKey.finalize_h_msg pk d = ok x := by
  simp only [release.content.derive_r_x_from_slice,Guards.finishes,ok.injEq,Prod.mk.injEq] at derive
  obtain ⟨_,_,_,_,k,first,d,second,_,third,rfl,rfl⟩ := derive
  exact ⟨k,d,first,second,third⟩

/-- No-default verification, not just the Boolean returned by the
    internal `verify_core`. Recover both fields of the same identifier,
    read back the first 32 signature bytes and hash this message again. -/
theorem checked {sk : params.SecretKey} {pk : params.PublicKey} {o r x : Key} {m : S U8} {y : Signature}
    (derive : release.content.derive_r_x_from_slice sk pk o m = ok (r,x)) (stored : salt32 y = r)
    (pass : release.one_time.verify_core ⟨pk.p⟩ pk.root x y = ok true) :
    release.SignetId.verify_bytes ⟨identifier pk.p pk.root⟩ m y = ok (.Ok ()) := by
  obtain ⟨k,d,first,second,third⟩ := challenge derive
  have add : Usize.wrapping_add release.params.WIRE_SALT_OFF release.params.SALT_LEN = 32#usize := by
    unfold release.params.WIRE_SALT_OFF release.params.SALT_LEN
    exact ok_injective ((Profile.Keeps.add ..).ret (size_add _ _ _ rfl))
  have fetch : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice U8)) y ⟨release.params.WIRE_SALT_OFF,32#usize⟩ =
      ok (part y.to_slice 0 32) := by
    unfold release.params.WIRE_SALT_OFF; rw [sectionA _ _ _ (by simp) (by simp)]; rfl
  have copy := cp (Std.Array.repeat 32#usize 0#u8).to_slice (part y.to_slice 0 32) (by simp)
  simp only [release.params.PublicKey.derive_k_msg,release.params.PublicKey.engine,select,
    Std.lift,bind_ok,Guards.finishes] at first
  simp only [release.params.PublicKey.finalize_h_msg,release.params.PublicKey.engine,select,
    Std.lift,bind_ok,Guards.finishes] at third
  obtain ⟨_,km,compressed⟩ := first
  obtain ⟨_,fin,finalized⟩ := third
  simp only [release.SignetId.verify_bytes,fields,halves,select,bind_ok,uncurry_apply_pair,
    Std.lift,Std.Array.to_slice_mut,add,fetch,copy,salt,stored,km,compressed,second,
    fin,finalized,pass,↓reduceIte]
end Source.Compact.Bare
#print axioms Source.Compact.Bare.checked
