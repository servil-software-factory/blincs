import StreamErrors
import StreamVerify
import Rel.Host
import HostCheck

/-! Use the release BLINCS implementations of key derivation, the signing
    gate and verification, not hypothetical implementations of those calls.
    The incremental digest remains an explicit service. -/
open Aeneas Aeneas.Std Result rust_streams
namespace Source.Stream

set_option maxRecDepth 16000
set_option maxHeartbeats 1100000

@[instance_reducible] def link (B : blincs_verify.Engine) (w : rust_host.Workers)
    (d : rust_streams.Digest) : Calls where
  init := B.init
  digest := d
  salt := @rust_host.release.params.SecretKey.derive_k_salt B
  message := @rust_host.release.params.PublicKey.derive_k_msg B
  final := @rust_host.release.params.PublicKey.finalize_h_msg B
  sign := @rust_host.release.Signet.sign_from_r_x B w
  split := rust_host.release.SignetId.split
  first := rust_host.release.params.t_k_msg
  last := rust_host.release.params.t_h_msg_fin
  compress := B.compress
  check := @rust_host.release.one_time.verify_core B

def wrap (s : rust_host.Signet) : Signet :=
  ⟨s.seed,⟨s.sk.sk_seed,s.sk.sk_prf⟩,⟨s.pk.p,s.pk.root⟩,⟨s.top_cache.nodes⟩⟩

theorem allFields (s : rust_host.Signet) : toHost (wrap s) = s := rfl

/-- Rechunking is allowed. This relation is on the concatenated bytes,
    not the identity of a reader, file descriptor, closure or pathname. -/
def Complete {E} (t : Trace E) (m : Piece) := t.result = .Ok () ∧ t.bytes = m.val

variable {E : Type u} {F : Type v}

/-- Both actual extractions under the same replies. The one different
    operation here is salt-end addition. No substitution of operators. -/
theorem profiles (svc : Calls) (cb : Producer F E) (reader : Reader F E) (f : F)
    (s : Signet) (draw : Result Key) (id : SignetId) (sig : Signature) (z : content.Sink) (p : Piece) :
    release.content.Sink.update z p = content.Sink.update z p ∧
    @release.Signet.imprint_with svc E F cb s draw f = @Signet.imprint_with svc E F cb s draw f ∧
    @release.SignetId.verify_with svc E F reader id sig f = @SignetId.verify_with svc E F reader id sig f := by
  have start : params.WIRE_SALT_OFF + params.SALT_LEN = ok 32#usize := by
    unfold params.WIRE_SALT_OFF params.SALT_LEN; exact size_add _ _ _ rfl
  refine ⟨by rfl',by rfl',?_⟩
  simp only [release.SignetId.verify_with,SignetId.verify_with,wrapped,start,Std.lift]
  rw [release.params.WIRE_SALT_OFF,params.WIRE_SALT_OFF]
  rfl'

variable (B : blincs_verify.Engine) (w : rust_host.Workers) (d : rust_streams.Digest)

open rust_host in
private theorem raw (k : Key) (m : Piece) :
    @rust_host.release.content.hash_message_slice B k m = Std.bind B.init (fun _ => B.hash k m) := by
  simp only [rust_host.release.content.hash_message_slice,rust_host.release.params.ensure_init,
    rust_host.blake3_servil_core.initialize,rust_host.blake3_servil_core.throughput.TreeHasher.new,
    rust_host.blake3_servil_core.throughput.TreeHasher.on_this_core,
    blincs_verify.blake3_servil_core.throughput.TreeHasher.on_this_core,bind_ok,
    rust_host.blake3_servil_core.throughput.TreeHasher.hash,rust_host.blake3_servil_core.Hash.as_bytes,
    blincs_verify.blake3_servil_core.Hash.as_bytes,Std.bind_pure,ite_self]

/-- Same successful signatures as the slice API. The two passes need
    not deliver the same updates. The incremental digest need only agree
    with the slice digest on *this message*. -/
theorem stable {cb : Producer F E} {feed : F} {a b : Trace E} (seen : Twice cb feed a b)
    (s : rust_host.Signet) (m : Piece) (draw : Result Key) (y : Signature)
    (left : Complete a m) (right : Complete b m) (same : ∀ k, d k m.val = B.hash k m) :
    @release.Signet.imprint_with (link B w d) E F cb (wrap s) draw feed = ok (.Ok y) ↔
      @rust_host.release.Signet.imprint B w s draw m = ok y := by
  have bound : m.val.length < 2^64 := ubnd m.len
  rw [accepted (svc := link B w d) seen]
  simp +instances only [link,allFields,left.1,left.2,right.1,right.2,bound,same,true_and,
    rust_host.release.Signet.imprint,rust_host.randomness.Randomness.draw,
    rust_host.release.Signet.imprint_with_opt_rand,rust_host.release.content.derive_r_x_from_slice,
    raw B,Std.bind_assoc,bind_ok,uncurry_apply_pair,Guards.finishes]
  constructor
  · rintro ⟨start,o,ks,r,k,mh,x,coin,salt,hashed,_,msg,digest,challenge,signature⟩
    exact ⟨o,coin,ks,salt,(),start,r,hashed,k,msg,(),start,mh,digest,x,challenge,signature⟩
  · rintro ⟨o,coin,ks,salt,_,start,r,hashed,k,msg,_,_,mh,digest,x,challenge,signature⟩
    exact ⟨start,o,ks,r,k,mh,x,coin,salt,hashed,hashed,msg,digest,challenge,signature⟩

/-- The signature has its own fixed-size wire type. Producer errors and
    overlength streams have distinct tags and cannot arise in this lift. -/
def liftVerdict (v : Reply Unit Unit) : Result (Verdict E) :=
  match v with
  | .Ok _ => ok (.Ok ())
  | .Err _ => ok (.Err .InvalidImprint)

/-- Positive *and negative* answers on arbitrary typed signatures and
    verifying keys, conditional only on the same digest response for this
    input. Includes a left-hand failure or divergence of a shared worker. -/
theorem sameVerdict {cb : Reader F E} {feed : F} {t : Trace E} (seen : Once cb feed t)
    (id : rust_host.SignetId) (m : Piece) (sig : Signature)
    (read : Complete t m) (same : ∀ k, d k m.val = B.hash k m) :
    @release.SignetId.verify_with (link B w d) E F cb ⟨id.bytes⟩ sig feed =
      Std.bind (@rust_host.release.SignetId.verify_bytes B id m sig) liftVerdict := by
  have bound : m.val.length < 2^64 := ubnd m.len
  have stop : Usize.wrapping_add rust_host.release.params.WIRE_SALT_OFF rust_host.release.params.SALT_LEN =
      32#usize := by
    unfold rust_host.release.params.WIRE_SALT_OFF rust_host.release.params.SALT_LEN
    apply UScalar.eq_of_val_eq
    rw [Usize.wrapping_add_val_eq,UScalar.size,valLit,valLit]
    exact Nat.mod_eq_of_lt (small (by decide))
  have e : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice U8)) sig ⟨rust_host.release.params.WIRE_SALT_OFF,32#usize⟩ =
      ok (part sig.to_slice 0 32) := by
    unfold rust_host.release.params.WIRE_SALT_OFF; rw [sectionA _ _ _ (by simp) (by simp)]; rfl
  have c := cp (Std.Array.repeat 32#usize 0#u8).to_slice (part sig.to_slice 0 32) (by simp)
  rw [verify (svc := link B w d) seen]
  simp +instances only [verdict,first,collect,link,read.1,read.2,bound,↓reduceIte,same,
    rust_host.release.SignetId.verify_bytes,rust_host.release.engine.HashEngine.new,
    rust_host.blake3_servil_core.throughput.TreeHasher.new,rust_host.blake3_servil_core.throughput.TreeHasher.on_this_core,
    blincs_verify.blake3_servil_core.throughput.TreeHasher.on_this_core,bind_ok,uncurry_apply_pair,
    Std.lift,Std.Array.to_slice_mut,stop,e,c,salt,raw B,
    rust_host.release.engine.HashEngine.compress_at,rust_host.blake3_servil_core.throughput.TreeHasher.compress_at,
    rust_host.blake3_servil_core.Hash.as_bytes,blincs_verify.blake3_servil_core.Hash.as_bytes,
    Std.bind_pure,Std.bind_assoc]
  have promote (v : Bool) :
      Std.bind (if v then ok (.Ok ()) else ok (.Err ())) (liftVerdict (E := E)) =
        if v then ok (.Ok ()) else ok (.Err .InvalidImprint) := by
    cases v <;> simp [liftVerdict]
  apply congrArg (Std.bind _); funext p; obtain ⟨k,r⟩ := p
  simp only [uncurry_apply_pair,Std.bind_assoc,promote]

end Source.Stream
#print axioms Source.Stream.profiles
#print axioms Source.Stream.stable
#print axioms Source.Stream.sameVerdict
