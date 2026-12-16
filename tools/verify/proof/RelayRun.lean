import RelayShared

/-! No compact-signature worker contracts. Install the actual source
    slices and leave the three stream-subtree calls entirely arbitrary. -/
open Aeneas Aeneas.Std Result rust_restore
namespace Source.Compact.Bare

set_option maxRecDepth 16000
set_option maxHeartbeats 1700000

abbrev Segment := (h : Usize) → params.SecretKey → engine.HashEngine → U8 → U32 → Usize → Usize →
  Leaf → S U8 → Result ((Leaf × A Leaf h) × S U8)

variable (lib : blincs_verify.Engine) (io : rust_mesh.Operations) (sub : Segment)

@[instance_reducible] def workers : Workers where
  derive sk pk := @rust_relay.release.content.derive_r_x_from_slice lib
    ⟨sk.sk_seed,sk.sk_prf⟩ ⟨pk.p,pk.root⟩
  fors sk pk := @rust_mesh.release.few_time.fors_sign_compact io
    ⟨sk.sk_seed,sk.sk_prf⟩ ⟨pk.p,pk.root⟩
  subtree := sub
  verify e := @rust_relay.release.one_time.verify_core lib ⟨e.hasher⟩

@[instance_reducible] def dev : Workers where
  derive sk pk := @rust_relay.content.derive_r_x_from_slice lib ⟨sk.sk_seed,sk.sk_prf⟩ ⟨pk.p,pk.root⟩
  fors sk pk := @rust_mesh.few_time.fors_sign_compact io ⟨sk.sk_seed,sk.sk_prf⟩ ⟨pk.p,pk.root⟩
  subtree := sub
  verify e := @rust_relay.one_time.verify_core lib ⟨e.hasher⟩

variable {F : Type} (d : Reader F) (read : F) (s : Handle) (o : Key) (m : S U8) (start y : Signature)

/-- With the actual compact FORS worker, recover the salt itself from
    the final output. Keep the C1-C3 receipt for this very challenge. -/
theorem issued
    (run : @release.compact.CompactSignet.imprint_into lib (workers lib io sub) F d s o m read start = ok y) :
    ∃ x, @rust_relay.release.content.derive_r_x_from_slice lib ⟨s.sk.sk_seed,s.sk.sk_prf⟩
      ⟨s.pk.p,s.pk.root⟩ o m = ok (salt32 y,x) ∧
      @rust_relay.release.one_time.verify_core lib ⟨s.pk.p⟩ s.pk.root x y = ok true ∧
      @Auth lib (workers lib io sub) s (d.call read) x y := by
  obtain ⟨r,x,der,once,v⟩ := (@imprint lib (workers lib io sub) F d read s o m start y).mp run
  obtain ⟨_,_,_,_,_,fors,put,keep⟩ := @carried lib (workers lib io sub) F d s r x read start y once
  have saved : salt32 y = r := by
    apply Std.Array.ext
    simp only [salt32,take_val,valLit,List.drop_zero]
    exact keep.trans ((@Mesh.kept io _ _ _ _ _ _ _ fors).trans put)
  rw [saved]
  exact ⟨x,der,v,@checks lib (workers lib io sub) F d s r x read start y once⟩

/-- An observer with the same lower replies can verify the same message
    and output array via the public no-default `SignetId::verify_bytes`.
    This result holds even when those replies are wrong. -/
theorem recheck
    (run : @release.compact.CompactSignet.imprint_into lib (workers lib io sub) F d s o m read start = ok y) :
    @rust_relay.release.SignetId.verify_bytes lib ⟨identifier s.pk.p s.pk.root⟩ m y = ok (.Ok ()) := by
  obtain ⟨x,der,pass,_⟩ := issued lib io sub d read s o m start y run
  exact @checked lib ⟨s.sk.sk_seed,s.sk.sk_prf⟩ ⟨s.pk.p,s.pk.root⟩ o (salt32 y) x m y der rfl pass

/-- Also a successful *dev* signature under these same replies can be
    verified by the release verifier. No assumption of dev termination. -/
theorem replay
    (run : @compact.CompactSignet.imprint_into lib (dev lib io sub) F d s o m read start = ok y) :
    @rust_relay.release.SignetId.verify_bytes lib ⟨identifier s.pk.p s.pk.root⟩ m y = ok (.Ok ()) := by
  let w := dev lib io sub
  have gate := (@preserve lib F d w s o m read start).ret run
  obtain ⟨r,x,derive,once,v⟩ := (@imprint lib w F d read s o m start y).mp gate
  obtain ⟨j,idx,b,node,a,fors,put,keep⟩ := @carried lib w F d s r x read start y once
  have step := (@Mesh.same io ⟨s.sk.sk_seed,s.sk.sk_prf⟩ ⟨s.pk.p,s.pk.root⟩ j idx b).ret fors
  have saved : salt32 y = r := by
    apply Std.Array.ext
    simp only [salt32,take_val,valLit,List.drop_zero]
    exact keep.trans ((@Mesh.kept io _ _ _ _ _ _ _ step).trans put)
  have h := (@preserveInputs lib ⟨s.sk.sk_seed,s.sk.sk_prf⟩ ⟨s.pk.p,s.pk.root⟩ o m).ret derive
  exact @checked lib ⟨s.sk.sk_seed,s.sk.sk_prf⟩ ⟨s.pk.p,s.pk.root⟩ o r x m y h saved
    ((@preserveCheck lib ⟨s.pk.p⟩ s.pk.root x y).ret v)
end Source.Compact.Bare
#print axioms Source.Compact.Bare.issued
#print axioms Source.Compact.Bare.recheck
#print axioms Source.Compact.Bare.replay
