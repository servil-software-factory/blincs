import RelayCheck

/-! Compare the two sets of *actual* bodies under a common value
    interpretation of keyed hashing. The outer link selects the bare
    `hash_with` route, not an assumption that std dispatches that way. -/
open Aeneas Aeneas.Std Result rust_relay
namespace Source.Compact.Bare
open Profile

set_option maxRecDepth 20000
set_option maxHeartbeats 2500000

variable [lib : blincs_verify.Engine]

/-- Entire Rust tree verification, including both loops and the selector
    callback to the separately checked mutable iterator capture. -/
theorem trees : one_time.verify_core = rust_host.one_time.verify_core ∧
    release.one_time.verify_core = rust_host.release.one_time.verify_core := by
  constructor <;> rfl'

private theorem keyedReply (p : Key) (m : S U8) :
    release.content.hash_message_slice p m = rust_host.release.content.hash_message_slice p m := by
  rw [cold]
  simp only [rust_host.release.content.hash_message_slice,rust_host.release.params.ensure_init,
    rust_host.blake3_servil_core.initialize,rust_host.blake3_servil_core.throughput.TreeHasher.new,
    rust_host.blake3_servil_core.throughput.TreeHasher.on_this_core,
    blincs_verify.blake3_servil_core.throughput.TreeHasher.on_this_core,bind_ok,
    rust_host.blake3_servil_core.throughput.TreeHasher.hash,rust_host.blake3_servil_core.Hash.as_bytes,
    blincs_verify.blake3_servil_core.Hash.as_bytes,Std.bind_pure,ite_self]

private theorem keyedDev : content.hash_message_slice = rust_host.content.hash_message_slice := by
  rw [show content.hash_message_slice = release.content.hash_message_slice by rfl',
    show rust_host.content.hash_message_slice = rust_host.release.content.hash_message_slice by rfl']
  funext p m; exact keyedReply p m

theorem derive : content.derive_r_x_from_slice = rust_host.content.derive_r_x_from_slice ∧
    release.content.derive_r_x_from_slice = rust_host.release.content.derive_r_x_from_slice := by
  constructor <;> funext sk pk o m
  · simp only [content.derive_r_x_from_slice,rust_host.content.derive_r_x_from_slice,keyedDev]; rfl'
  · simp only [release.content.derive_r_x_from_slice,rust_host.release.content.derive_r_x_from_slice,
      keyedReply]; rfl'

theorem judge : SignetId.verify_bytes = rust_host.SignetId.verify_bytes ∧
    release.SignetId.verify_bytes = rust_host.release.SignetId.verify_bytes := by
  constructor <;> funext id m s
  · simp only [SignetId.verify_bytes,rust_host.SignetId.verify_bytes,keyedDev,trees.1]; rfl'
  · simp only [release.SignetId.verify_bytes,rust_host.release.SignetId.verify_bytes,
      keyedReply,trees.2]; rfl'

theorem preserveInputs (sk pk o m) : Keeps (content.derive_r_x_from_slice sk pk o m)
    (release.content.derive_r_x_from_slice sk pk o m) := by
  rw [derive.1,derive.2]; exact Signing.derive ..

theorem preserveCheck (p r x sig) : Keeps (one_time.verify_core p r x sig)
    (release.one_time.verify_core p r x sig) := by
  rw [trees.1,trees.2]; exact Host.core ..
end Source.Compact.Bare
#print axioms Source.Compact.Bare.trees
#print axioms Source.Compact.Bare.derive
#print axioms Source.Compact.Bare.judge
