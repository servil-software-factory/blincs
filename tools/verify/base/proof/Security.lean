import Satisfiable
open Aeneas Aeneas.Std Result blincs_verify
open SlincsV2EndToEnd SlincsV2Prob SlincsV2Prob.Sample SlincsV2Prob.Capped
namespace Source

/-! ## End-to-End Length-Checked Wrapper & Security-Bound Transfer

    Connects the candidate's Charon/Aeneas-extracted verifier entry points
    (`blincs_verify.SignetId.from_bytes` + `blincs_verify.SignetId.verify`)
    directly to `Review.Transfer.Refines` and `Review.Transfer.implementation_bound`
    (the published nine-gap capped multi-user security theorem
    `SlincsV2Prob.Capped.slincs128_packed_capped_mu_suf_cma`). -/

/-- Length-checked raw-byte verification wrapper matching `SignetId::try_from`
    (48-byte verifying key) and 6,656-byte wire signature decoding, delegating
    directly to the extracted Rust `SignetId::from_bytes` and `SignetId::verify`. -/
def verifyRaw [B : Engine] (k : List UInt8) (m : S U8) (s : List UInt8) :
    Result (core.result.Result Unit Unit) :=
  if hk : k.length = 48 then
    if hs : s.length = 6656 then
      run (buffer (n := 48#usize) ⟨k, hk⟩) m (buffer (n := 6656#usize) ⟨s, hs⟩)
    else ok (.Err ())
  else ok (.Err ())

theorem verifyRaw_iff {H : Short} {D : Long} [B : Engine]
    (law : HashLaw B H D) (ots : WotsLaw B H D)
    (k : List UInt8) (m : S U8) (s : List UInt8) :
    let valid := verifyBytes (packed H D) concreteDecVK concreteDecSig k (msg m) s
    (verifyRaw k m s = ok (.Ok ()) ↔ valid) ∧
    (verifyRaw k m s = ok (.Err ()) ↔ ¬valid) ∧
    (verifyRaw k m s = ok (.Ok ()) ∨ verifyRaw k m s = ok (.Err ())) := by
  intro valid
  unfold verifyRaw
  by_cases hk : k.length = 48
  · rw [dite_eq_left hk]
    by_cases hs : s.length = 6656
    · rw [dite_eq_left hs]
      have hv := verify law ots (buffer (n := 48#usize) ⟨k, hk⟩) m (buffer (n := 6656#usize) ⟨s, hs⟩)
      simpa only [bytes_buffer] using hv
    · rw [dite_eq_right hs]
      have hnv : ¬valid := by
        unfold valid verifyBytes concreteDecSig
        rw [dite_eq_right hs]
        cases concreteDecVK k <;> simp
      refine ⟨?_, ?_, Or.inr rfl⟩
      · constructor
        · intro h; simp only [Result.ok.injEq] at h; cases h
        · intro h; exact False.elim (hnv h)
      · exact ⟨fun _ => hnv, fun _ => rfl⟩
  · rw [dite_eq_right hk]
    have hnv : ¬valid := by
      unfold valid verifyBytes concreteDecVK
      rw [dite_eq_right hk]
      simp
    refine ⟨?_, ?_, Or.inr rfl⟩
    · constructor
      · intro h; simp only [Result.ok.injEq] at h; cases h
      · intro h; exact False.elim (hnv h)
    · exact ⟨fun _ => hnv, fun _ => rfl⟩

/-- Lossless conversion from any spec message `m : Msg` (`m.val.length < 2^64`)
    into an Aeneas byte slice `S U8` on any 64-bit target (`usize = 64` bits). -/
def mSlice (h64 : System.Platform.numBits = 64) (m : Msg) : S U8 :=
  .from (m.val.map octet) (by
    rw [List.length_map, Usize.max_def, Usize.numBits_eq, h64]
    have := m.property; omega)

theorem msg_mSlice (h64 : System.Platform.numBits = 64) (m : Msg) :
    msg (mSlice h64 m) = m := by
  apply Subtype.ext
  simp [msg, mSlice, Function.comp_def]

/-- Raw-byte acceptance predicate of the extracted Rust verifier on 64-bit targets. -/
def rustAccepts (B : Engine) (h64 : System.Platform.numBits = 64)
    (k : Review.Transfer.Raw) (m : Msg) (s : Review.Transfer.Raw) : Prop :=
  @verifyRaw B k (mSlice h64 m) s = ok (.Ok ())

theorem rustAccepts_iff {H : Short} {D : Long} [B : Engine]
    (law : HashLaw B H D) (ots : WotsLaw B H D)
    (h64 : System.Platform.numBits = 64)
    (k : Review.Transfer.Raw) (m : Msg) (s : Review.Transfer.Raw) :
    rustAccepts B h64 k m s ↔ Review.Transfer.valid (packed H D) k m s := by
  have h := (verifyRaw_iff law ots k (mSlice h64 m) s).1
  rw [msg_mSlice] at h
  exact h

/-- Replace any API's verifier with the extracted Rust verifier `rustAccepts B h64`. -/
def withRustVerifier {S : Type} (I : Review.Transfer.API S) (B : Engine)
    (h64 : System.Platform.numBits = 64) : Review.Transfer.API S where
  boot := I.boot
  vk := I.vk
  issue := I.issue
  accepts := rustAccepts B h64

/-- Any signer refinement composes directly with the extracted Rust verifier to
    yield a full `Review.Transfer.Refines` witness. -/
theorem refines_withRustVerifier {S : Type} {H : Short} {D : Long} [B : Engine]
    {I : Review.Transfer.API S} {R : Seed → Seed → S → Prop}
    (law : HashLaw B H D) (ots : WotsLaw B H D)
    (h64 : System.Platform.numBits = 64)
    (hboot : ∀ sk p, ∃ z, I.boot sk p = some z ∧ R sk p z)
    (hvk : ∀ sk p z, R sk p z → I.vk z = Review.Transfer.pk (packed H D) sk p)
    (hissue : ∀ sk p z o m, R sk p z → ∃ z', I.issue z o m = some (z', Review.Transfer.sig (packed H D) sk p o m) ∧ R sk p z') :
    Review.Transfer.Refines (packed H D) (withRustVerifier I B h64) R where
  boot := hboot
  vk := hvk
  issue := hissue
  accept := rustAccepts_iff law ots h64

/-- Hybrid API pairing the reference keygen/signer with the actual extracted
    Rust verifier (`blincs_verify.SignetId.from_bytes` + `SignetId.verify`). -/
def hybridAPI (B : Engine) (H : Short) (D : Long) (h64 : System.Platform.numBits = 64) :
    Review.Transfer.API (Seed × Seed) :=
  withRustVerifier (Review.Transfer.reference (packed H D)) B h64

theorem hybrid_refines {H : Short} {D : Long} [B : Engine]
    (law : HashLaw B H D) (ots : WotsLaw B H D) (h64 : System.Platform.numBits = 64) :
    Review.Transfer.Refines (packed H D) (hybridAPI B H D h64) (fun sk k x => x = (sk, k)) :=
  refines_withRustVerifier law ots h64
    (Review.Transfer.reference_ok (packed H D)).boot
    (Review.Transfer.reference_ok (packed H D)).vk
    (Review.Transfer.reference_ok (packed H D)).issue

/-- Direct transport of the published nine-gap capped `MU-SUF-CMA` / `MU-EUF-CMA`
    security theorem (`SlincsV2Prob.Capped.slincs128_packed_capped_mu_suf_cma`)
    onto the extracted Rust verifier `blincs_verify.SignetId.verify` (paired with
    any refining signer, or the reference signer in `hybridAPI`). -/
theorem rust_verifier_bound {S : Type} {U n per : Nat} {H : Short} {D : Long} [B : Engine]
    {I : Review.Transfer.API S} {R : Seed → Seed → S → Prop}
    (law : HashLaw B H D) (ots : WotsLaw B H D) (h64 : System.Platform.numBits = 64)
    (hboot : ∀ sk p, ∃ z, I.boot sk p = some z ∧ R sk p z)
    (hvk : ∀ sk p z, R sk p z → I.vk z = Review.Transfer.pk (packed H D) sk p)
    (hissue : ∀ sk p z o m, R sk p z → ∃ z', I.issue z o m = some (z', Review.Transfer.sig (packed H D) sk p o m) ∧ R sk p z')
    (c : FinDist (Player U Msg n per)) (cap : Cap)
    (hu : U ≤ 10^15) (hc : 0 < totalW c) :
    let d := runs alphabet c; let p := packed H D
    let T := totalW d; let G := mass d (good cap); let Den := denominator cap
    0 < G ∧ mass d (Review.Transfer.wins (withRustVerifier I B h64)) * G * Den ≤
      numerator U cap * T * G + prfs p d * G * Den + post p d cap * T * Den :=
  Review.Transfer.implementation_bound H D (refines_withRustVerifier law ots h64 hboot hvk hissue) c cap hu hc

theorem hybrid_security_bound {U n per : Nat} {H : Short} {D : Long} [B : Engine]
    (law : HashLaw B H D) (ots : WotsLaw B H D) (h64 : System.Platform.numBits = 64)
    (c : FinDist (Player U Msg n per)) (cap : Cap)
    (hu : U ≤ 10^15) (hc : 0 < totalW c) :
    let d := runs alphabet c; let p := packed H D
    let T := totalW d; let G := mass d (good cap); let Den := denominator cap
    0 < G ∧ mass d (Review.Transfer.wins (hybridAPI B H D h64)) * G * Den ≤
      numerator U cap * T * G + prfs p d * G * Den + post p d cap * T * Den :=
  Review.Transfer.implementation_bound H D (hybrid_refines law ots h64) c cap hu hc

/-- Unconditional link from the unmodified extracted Rust function
    `rust_active.wots_mt_unrank_active` directly to all four verified WOTS-MT
    schedules (`wotsVerifyAarch64`, `wotsVerifyX86_64`, `wotsVerifyLowStack`,
    `wotsVerifyStreaming`) and `verifyWotsPk (packed H D)`. -/
theorem active_schedules (H : Short) (D : Long) (p : Seed) (l : Fin 3) (t u : Nat)
    (ht : t < 2^22) (hu : u < 2^14) (m : Leaf) (wire : Fin 64 → Node) :
    ∃ (out : A U8 41#usize) (h64 : ∀ i : Fin 41, (elt out i).val < 64),
      rust_active.wots_mt_unrank_active m = ok out ∧
      let dst : Fin 41 → Fin 64 := fun i => ⟨(elt out i).val, h64 i⟩
      let a := Review.Wots.lane16 H p; let c := Review.Wots.lane64 H p
      let expected := verifyWotsPk (packed H D) p l t u (bytes m) wire
      BlincsVerifyImpl.wotsVerifyAarch64 a c l.val t u dst wire = expected ∧
      BlincsVerifyImpl.wotsVerifyX86_64 a c l.val t u dst wire = expected ∧
      BlincsVerifyImpl.wotsVerifyLowStack a c l.val t u (verStepOf (packed H D) (bytes m)) wire = expected ∧
      BlincsVerifyImpl.wotsVerifyStreaming a c l.val t u (verStepOf (packed H D) (bytes m)) wire = expected := by
  obtain ⟨out, h64, heval, hvalid⟩ := Active.active_valid H D m
  exact ⟨out, h64, heval, Review.Wots.all_paths H D p l t u ht hu (bytes m) wire _ hvalid⟩

end Source

#print axioms Source.verifyRaw_iff
#print axioms Source.rustAccepts_iff
#print axioms Source.refines_withRustVerifier
#print axioms Source.hybrid_refines
#print axioms Source.rust_verifier_bound
#print axioms Source.hybrid_security_bound
#print axioms Source.active_schedules
