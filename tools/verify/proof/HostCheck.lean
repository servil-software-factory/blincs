import HostRoot
open Aeneas Aeneas.Std Result rust_host
open SlincsV2EndToEnd SlincsV2S1 SlincsV2Prob.Sample SlincsV2Prob.Capped
namespace Source.Desktop

/-- The std path calls TreeHasher.hash even on messages of length at most
    64. Dispatch on_this_core vs Bulk is observed at the keyed function only. -/
structure Library (B : blincs_verify.Engine) (H : Short) (D : Long) : Prop extends HashLaw B H D where
  all : ∀ (p : Key) (z : S U8), B.hash p z = ok (buffer (n := 32#usize) (D (bytes p) (msg z).val))

theorem make (p : Key) (dispatch : engine.Dispatch) :
    engine.HashEngine.new p dispatch = ok ⟨p⟩ := by
  cases dispatch <;> simp only [engine.HashEngine.new,blake3_servil_core.throughput.TreeHasher.new,
    blake3_servil_core.throughput.TreeHasher.on_this_core,
    blincs_verify.blake3_servil_core.throughput.TreeHasher.on_this_core,bind_ok]

theorem split (id : SignetId) : id.split = ok (vk0 id.bytes,vk1 id.bytes) := by
  have h : id.split = blincs_verify.SignetId.split ⟨id.bytes⟩ := by rfl'
  rw [h,split_pk]

theorem km : params.t_k_msg = ok (word tKMsg) := by rfl'
theorem hf : params.t_h_msg_fin = ok (word tHMsgFin) := by rfl'
theorem kd : params.t_kdf_salt = ok (word tKdfSalt) := by rfl'
theorem prf : params.t_sk_prf = ok (word tSkPrf) := by rfl'
theorem salt_add : params.WIRE_SALT_OFF + params.SALT_LEN = ok 32#usize := by
  unfold params.WIRE_SALT_OFF params.SALT_LEN; exact size_add _ _ _ rfl

variable {H : Short} {D : Long} [B : blincs_verify.Engine]

theorem entire (lib : Library B H D) (p : Key) (z : S U8) :
    content.hash_message_slice p z = ok (buffer (n := 32#usize) (D (bytes p) (msg z).val)) := by
  unfold content.hash_message_slice params.ensure_init
  simp only [blake3_servil_core.initialize,lib.init,bind_ok,
    blake3_servil_core.throughput.TreeHasher.new,blake3_servil_core.throughput.TreeHasher.on_this_core,
    blincs_verify.blake3_servil_core.throughput.TreeHasher.on_this_core,
    blake3_servil_core.throughput.TreeHasher.hash,lib.all,blake3_servil_core.Hash.as_bytes,
    blincs_verify.blake3_servil_core.Hash.as_bytes,ite_self]

theorem call (lib : Library B H D) {run : Result U64} {n : Nat} (h : Addresses.At run n)
    (p x : Key) : engine.HashEngine.compress_at ⟨p⟩ x.to_slice (word n) =
      ok (buffer (n := 32#usize) (H (bytes p) (bytes x).val n)) := by
  unfold engine.HashEngine.compress_at blake3_servil_core.throughput.TreeHasher.compress_at
  rw [lib.block p x.to_slice _ (by simp) (by rw [h.2.1];exact h.2.2.2),bind_ok,h.2.1]
  simp [blake3_servil_core.Hash.as_bytes,blincs_verify.blake3_servil_core.Hash.as_bytes]

/-- The desktop candidate's unchanged `verify_bytes` entry point, both branch outcomes and all typed inputs. -/
theorem byBytes (lib : Library B H D) (ots : WotsLaw B H D) (k : SignetId) (m : S U8) (s : Signature) :
    k.verify_bytes m s = ok (if verifyRoot (packed H D) (bytes (vk0 k.bytes)) (msg m) (Layout.view s)
        = bytes (vk1 k.bytes) then .Ok () else .Err ()) := by
  have e : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice U8)) s ⟨params.WIRE_SALT_OFF,32#usize⟩ =
      ok (part s.to_slice 0 32) := by
    unfold params.WIRE_SALT_OFF; rw [sectionA _ _ _ (by simp) (by simp)]; rfl
  have c := cp (Std.Array.repeat 32#usize 0#u8).to_slice (part s.to_slice 0 32) (by simp)
  have hr := rooted H D (vk0 k.bytes) m s
  unfold challenge at hr
  simp only [SignetId.verify_bytes,split,make,bind_ok,uncurry_apply_pair,Std.lift,
    Std.Array.to_slice_mut,salt_add,e,c,salt,km,hf,call lib Addresses.simple.1,
    entire lib,bytes_buffer,call lib Addresses.simple.2.1,
    root lib.toHashLaw ots,hr,decide_eq_true_eq]
  split <;> rfl

abbrev run (k : Public) (m : S U8) (s : Signature) := do
  let id ← SignetId.from_bytes k
  let imprint ← Imprint.from_bytes s
  id.verify m imprint

theorem verify (lib : Library B H D) (ots : WotsLaw B H D) (k : Public) (m : S U8) (s : Signature) :
    let valid := verifyBytes (packed H D) concreteDecVK concreteDecSig (bytes k).val (msg m) (bytes s).val
    (run k m s = ok (.Ok ()) ↔ valid) ∧ (run k m s = ok (.Err ()) ↔ ¬valid) ∧
    (run k m s = ok (.Ok ()) ∨ run k m s = ok (.Err ())) := by
  intro valid
  have e : valid ↔ verifyRoot (packed H D) (bytes (vk0 k)) (msg m) (Layout.view s) = bytes (vk1 k) := by
    unfold valid verifyBytes; rw [decode_pk,Layout.view_dec]; simp [slincsVerify,Layout.view_wf]
  rw [e]
  simp only [run,SignetId.from_bytes,params.ensure_init,blake3_servil_core.initialize,lib.init,bind_ok,
    bind_tc_ok,Imprint.from_bytes,SignetId.verify,byBytes lib ots]
  split <;> rename_i h <;> simp [h]
end Source.Desktop
#print axioms Source.Desktop.entire
#print axioms Source.Desktop.byBytes
#print axioms Source.Desktop.verify
