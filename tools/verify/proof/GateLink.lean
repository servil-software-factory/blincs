import SliceCalls
import QuickRoute
import ShortSpec

/-! Use the small gates with the real dev implementations of their
    callees, rather than new oracles for salt, message key, selector,
    verifier or signature. Equality below includes failing calls. -/
open Aeneas Aeneas.Std Result
namespace Source.GateLink
open Hardware

variable (r : rust_blockgate.Routes) (B : blincs_verify.Engine)

@[instance_reducible] def hostOps : rust_short_host.Calls where
  worker := r
  salt sk := @rust_host.params.SecretKey.derive_k_salt B ⟨sk.sk_seed,sk.sk_prf⟩
  message pk := @rust_host.params.PublicKey.derive_k_msg B ⟨pk.p,pk.root⟩
  final pk := @rust_host.params.PublicKey.finalize_h_msg B ⟨pk.p,pk.root⟩

def derive (sk : rust_host.params.SecretKey) (pk : rust_host.params.PublicKey) :=
  @rust_short_host.content.derive_r_x_from_slice (hostOps r B) ⟨sk.sk_seed,sk.sk_prf⟩ ⟨pk.p,pk.root⟩

theorem same_pair (sk : rust_host.params.SecretKey) (pk : rust_host.params.PublicKey)
    (o : Key) (m : S U8) (h : m.val.length ≤ 64) (init : r.ready = B.init)
    (root : ∀ p, r.root m (cv p) 16#u8 = B.hash p m) :
    derive r B sk pk o m = @rust_host.content.derive_r_x_from_slice B sk pk o m := by
  rw [derive,SliceCalls.derive _ _ _ _ _ h]
  simp +instances only [hostOps,init,root,rust_host.content.derive_r_x_from_slice,Locality.entire,Std.bind_assoc]

@[instance_reducible] def gates (w : rust_host.Workers) : ReleaseOps :=
  {Guards.extracted B w with derive := derive r B}

/-- Plug the dual-profile short derivation into the dual-profile release
    barrier. Its `sign_once` and `verify_core` remain dev calls. -/
theorem same_signer (w : rust_host.Workers) (s : rust_host.Signet) (draw : Result Key)
    (m : S U8) (h : m.val.length ≤ 64) (init : r.ready = B.init)
    (root : ∀ p, r.root m (cv p) 16#u8 = B.hash p m) :
    @rust_barrier.Signet.imprint (gates r B w) (Guards.wrap s) draw m =
      @rust_host.Signet.imprint B w s draw m := by
  rw [Guards.host_gate]
  simp +instances only [rust_barrier.Signet.imprint,rust_barrier.Signet.imprint_with_opt_rand,
    rust_barrier.content.derive_r_x_from_slice,rust_barrier.Signet.sign_from_r_x,
    rust_barrier.Signet.sign_once,rust_barrier.one_time.verify_core,gates,Guards.extracted,
    same_pair r B _ _ _ m h init root]

/-- No cold hash service is provided. The two domain words, splitting
    and FORS/WOTS-MT/hypertree verifier are those of `blincs-verify`. -/
@[instance_reducible] def standaloneOps : rust_quick.Calls where
  worker := r
  cold _ _ := fail .panic
  split id := blincs_verify.SignetId.split ⟨id.bytes⟩
  first := blincs_verify.t_k_msg
  last := blincs_verify.t_h_msg_fin
  finish t := @blincs_verify.verify_slice_from_x B (key t.domain.key)

open blincs_verify in
theorem same_verifier (id : rust_quick.SignetId) (m : S U8) (s : Signature) (h : m.val.length ≤ 64)
    (one : ∀ p x t, r.one 32#usize x t (cv p) 16#u8 .NEON = B.compress p x t) :
    @rust_quick.release.SignetId.verify (standaloneOps r B) id m s =
      @SignetId.verify B ⟨id.bytes⟩ m s := by
  have a : WIRE_SALT_OFF + SALT_LEN = ok 32#usize := by
    unfold WIRE_SALT_OFF SALT_LEN; exact size_add _ _ _ rfl
  have e : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice U8)) s ⟨WIRE_SALT_OFF,32#usize⟩ =
      ok (part s.to_slice 0 32) := by
    unfold WIRE_SALT_OFF; rw [sectionA _ _ _ (by simp) (by simp)]; rfl
  have c := cp (Std.Array.repeat 32#usize 0#u8).to_slice (part s.to_slice 0 32) (by simp)
  have le : m.len ≤ 64#usize := (UScalar.le_equiv ..).mpr h
  rw [QuickRoute.short _ _ _ _ h]
  simp +instances only [QuickRoute.body,QuickRoute.one,standaloneOps,one,BlockRoute.keyed,key_cv,
    SignetId.verify,bind_ok,uncurry_apply_pair,Std.lift,Std.Array.to_slice_mut,a,e,c,salt,le,↓reduceIte,
    blake3_servil_core.throughput.TreeHasher.new,blake3_servil_core.throughput.TreeHasher.on_this_core,
    blake3_servil_core.throughput.TreeHasher.compress_at,blake3_servil_core.Hash.as_bytes,Std.bind_pure]

end Source.GateLink
#print axioms Source.GateLink.same_pair
#print axioms Source.GateLink.same_signer
#print axioms Source.GateLink.same_verifier
