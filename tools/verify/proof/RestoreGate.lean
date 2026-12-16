import RestoreId

/-! What is checked before a compact signature can be returned? Preserve
    the caller's initial output buffer and the actual worker replies.
    Arbitrary replies include errors, wrong bytes and a bad cache. -/
open Aeneas Aeneas.Std Result rust_restore
namespace Source.Compact

abbrev Reader (F : Type u) := core.ops.function.Fn F Usize Leaf

theorem compare16 (x y : Leaf) : release.params.ct_eq_16 x y = ok (decide (x = y)) := by
  have same : release.params.ct_eq_16 = blincs_verify.ct_eq_16 := by rfl'
  rw [same,equal16]; simp only [bytes_inj]

variable [lib : blincs_verify.Engine] [ops : Workers] {F : Type} (d : Reader F) (read : F)

/-- Cache C1 rejects a wrong root without asking for a successful
    subtree, hash or verifier service. This is a modeled assertion failure,
    not a guarantee about restoring mutable storage after a panic. -/
theorem wrong_root (s : Handle) (r x : Key) (start : Signature) (other : Leaf)
    (hit : d.call read 1#usize = ok other) (bad : other ≠ s.pk.root) :
    release.compact.CompactSignet.sign_once d s r x read start = fail .assertionFailure := by
  simp only [release.compact.CompactSignet.sign_once,hit,bind_ok,release.params.PublicKey.impl.root,
    compare16,massert,decide_eq_true_eq,bad,↓reduceIte,bind_fail]

/-- The very candidate that is written back is verified under the stored
    identity and the original challenge. No fresh verifier or output oracle. -/
theorem submitted (s : Handle) (r x : Key) (start : Signature) :
    release.compact.CompactSignet.sign_from_r_x d s r x read start = (do
      let candidate ← release.compact.CompactSignet.sign_once d s r x read start
      let yes ← ops.verify ⟨s.pk.p⟩ s.pk.root x candidate
      massert yes
      ok candidate) := by
  simp only [release.compact.CompactSignet.sign_from_r_x,release.params.PublicKey.engine,keyed,
    release.params.PublicKey.impl.root,bind_ok,one_time.verify_core]

theorem checked (s : Handle) (r x : Key) (start y : Signature) :
    release.compact.CompactSignet.sign_from_r_x d s r x read start = ok y ↔
      release.compact.CompactSignet.sign_once d s r x read start = ok y ∧
      ops.verify ⟨s.pk.p⟩ s.pk.root x y = ok true := by
  rw [submitted,Guards.finishes]
  constructor
  · rintro ⟨z,run,next⟩
    obtain ⟨b,v,gate⟩ := Guards.finishes.mp next
    cases b
    · simp [massert] at gate
    · have eq : z = y := by simpa [massert] using gate
      subst z; exact ⟨run,v⟩
  · rintro ⟨run,v⟩
    exact ⟨y,run,by simp [v,massert]⟩

/-- Check the public slice entry point, with the *supplied* hedge and
    message. No claim about how the caller obtained that hedge. -/
theorem imprint (s : Handle) (hedge : Key) (msg : S U8) (start y : Signature) :
    release.compact.CompactSignet.imprint_into d s hedge msg read start = ok y ↔
      ∃ r x, ops.derive s.sk s.pk hedge msg = ok (r,x) ∧
        release.compact.CompactSignet.sign_once d s r x read start = ok y ∧
        ops.verify ⟨s.pk.p⟩ s.pk.root x y = ok true := by
  simp only [release.compact.CompactSignet.imprint_into,content.derive_r_x_from_slice,Guards.finishes]
  constructor
  · rintro ⟨⟨r,x⟩,der,run⟩
    exact ⟨r,x,der,(checked d read s r x start y).mp run⟩
  · rintro ⟨r,x,der,run⟩
    exact ⟨(r,x),der,(checked d read s r x start y).mpr run⟩

end Source.Compact
#print axioms Source.Compact.compare16
#print axioms Source.Compact.wrong_root
#print axioms Source.Compact.submitted
#print axioms Source.Compact.checked
#print axioms Source.Compact.imprint
