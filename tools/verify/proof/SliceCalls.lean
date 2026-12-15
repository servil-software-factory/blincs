import ShortHost.Funs
import BlockRoute

open Aeneas Aeneas.Std Result rust_short_host
namespace Source.SliceCalls

/-- The std host initializes even for the empty message. On a short
    slice the entire reply comes from that check and the one-block root. -/
theorem digest (ops : Calls) (p : Key) (m : S U8) (short : m.val.length ≤ 64) :
    @content.hash_message_slice ops p m =
      Std.bind ops.worker.ready (fun _ => ops.worker.root m (Hardware.cv p) 16#u8) := by
  have small : m.len ≤ content.SMALL_SLICE_LIMIT := by
    rw [UScalar.le_equiv,Slice.len_val,content.SMALL_SLICE_LIMIT,valLit]
    exact Nat.le_trans short (by decide)
  simp only [content.hash_message_slice,params.ensure_init,blake3_servil_core.initialize,
    rust_blockgate.initialize,rust_blockgate.self_test.ensure,small,↓reduceIte,
    blake3_servil_core.throughput.TreeHasher.new,BlockRoute.prepared,bind_ok,
    blake3_servil_core.throughput.TreeHasher.on_this_core,BlockRoute.pinned,
    blake3_servil_core.throughput.TreeHasher.hash,BlockRoute.hash,short,
    blake3_servil_core.Hash.as_bytes,rust_blockgate.Hash.as_bytes,Std.bind_pure]
  rfl

/-- Both uses of the original message, with their respective keys. No
    agreement, termination or cryptographic premise on the five workers. -/
theorem derive (ops : Calls) (sk : params.SecretKey) (pk : params.PublicKey) (o : Key)
    (m : S U8) (short : m.val.length ≤ 64) :
    @content.derive_r_x_from_slice ops sk pk o m = (do
      let a ← ops.salt sk o
      ops.worker.ready
      let r ← ops.worker.root m (Hardware.cv a) 16#u8
      let k ← ops.message pk r
      ops.worker.ready
      let d ← ops.worker.root m (Hardware.cv k) 16#u8
      let x ← ops.final pk d
      ok (r, x)) := by
  simp only [content.derive_r_x_from_slice,params.SecretKey.derive_k_salt,
    params.PublicKey.derive_k_msg,params.PublicKey.finalize_h_msg,digest ops _ m short,Std.bind_assoc]

end Source.SliceCalls
#print axioms Source.SliceCalls.digest
#print axioms Source.SliceCalls.derive
