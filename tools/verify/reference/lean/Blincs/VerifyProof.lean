import Blincs.NodeProof

/-! Total acceptance *and rejection*. In particular the theorem is not
restricted to a key or a signature produced by our signer. -/
namespace Blincs
open SlincsV2EndToEnd SlincsV2Prob Sample Capped B3 Blincs.Wire Blincs.Spec
namespace Proof

theorem recoverForest (p : CV) (j : Nat) (idx : Core.Indices) (s : Core.Signature) :
    node (Core.recoverForest p j idx s) = verifyForsPk P (seed p) j idx (view s) := by
  have up (i : Nat) := climb (forsNode p j i)
  simp only [Core.recoverForest, fold16 (forsQuad p j), List.map_ofFn, Function.comp_def,
    up, fLeaf, verifyForsPk, view]

theorem recoverLayer (p : CV) (j : Nat) (l : Core.Level) (x : Row) (s : Core.Signature) :
    node (Core.recoverLayer p j l x s) = verifyHtLayer P (seed p) j l (node x) (view s) := by
  simp only [Core.recoverLayer, climb (htNode p l (htTree j l)), recoverWots, verifyHtLayer, view]

theorem recover (p : CV) (m : Msg) (s : Core.Signature) :
    node (Core.recover p (buffer m.val) s) = verifyRoot P (seed p) m (view s) := by
  -- Match the published Fin constructors explicitly before the three
  -- nested layer expressions reach conversion in a proof checker.
  have rand : (view s).rand = seed s.rand := rfl
  have l0 : (⟨0,by decide⟩ : Fin 3) = 0 := rfl
  have l1 : (⟨1,by decide⟩ : Fin 3) = 1 := rfl
  have l2 : (⟨2,by decide⟩ : Fin 3) = 2 := rfl
  simp only [Core.recover, verifyRoot, rand, ← challenge, recoverLayer, recoverForest, l0, l1, l2]

theorem decoded_wf (bs : List UInt8) (s : Wire.Sig) (h : concreteDecSig bs = some s) :
    s.wellFormed := by
  unfold concreteDecSig at h
  split at h <;> cases h
  constructor
  · intro i; exact List.length_ofFn
  · rintro ⟨l,hl⟩; have : l=0 ∨ l=1 ∨ l=2 := by omega
    rcases this with rfl|rfl|rfl <;> exact List.length_ofFn

private theorem vk_canon (bs : List UInt8) (k : Seed × Node) (h : concreteDecVK bs = some k) :
    concreteEncVK k = bs := by
  unfold concreteDecVK at h
  split at h <;> cases h
  rename_i hn
  simp only [concreteEncVK, sliceBytes, List.drop_zero]
  rw [List.take_of_length_le (show (bs.drop 32).length ≤ 16 by simp [hn]), List.take_append_drop]

theorem key_match (s : Signer) (pk : ByteArray) : s.matchesKey pk = true ↔ pk = s.publicKey := by
  constructor
  · unfold Signer.matchesKey
    cases h : concreteDecVK pk.data.toList with
    | none => simp
    | some k =>
      rcases k with ⟨p,r⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, same_iff, node_readNode]
      rintro ⟨rfl, e⟩
      rw [← e] at h
      rw [Signer.publicKey, vk_canon _ _ h, buffer_data]
  · rintro rfl
    simp [Signer.matchesKey, Signer.publicKey, concrete_vk_rt, same_iff]

/-- Exact equivalence with the byte verifier of the published game. -/
theorem verify_iff (pk : ByteArray) (m : Msg) (sig : ByteArray) :
    verify pk (buffer m.val) sig = true ↔ valid pk.data.toList m sig.data.toList := by
  unfold verify valid Review.Transfer.valid verifyBytes
  have hm := m.property
  by_cases hp : pk.size = 48
  · by_cases hs : sig.size = 6656
    · rw [ite_eq_left ⟨hp,hs,by simpa using hm⟩]
      cases concreteDecVK pk.data.toList with
      | none => simp
      | some k =>
        rcases k with ⟨p,r⟩
        cases h : concreteDecSig sig.data.toList with
        | none => simp
        | some s =>
          simp only [same_iff, recover _ m, seed_readSeed, view_readSig, node_readNode,
            slincsVerify, decoded_wf _ _ h, true_and]
    · simp [hs, concreteDecSig]
  · simp [hp, concreteDecVK]

end Proof

/-- The predicate seen by users, including the protocol's strict length cap. -/
def Spec.accepts (pk msg sig : ByteArray) : Prop :=
  ∃ h : msg.data.toList.length < 2^64, valid pk.data.toList ⟨msg.data.toList,h⟩ sig.data.toList

theorem verify_exact (pk msg sig : ByteArray) :
    verify pk msg sig = true ↔ Spec.accepts pk msg sig := by
  unfold Spec.accepts
  by_cases h : msg.data.toList.length < 2^64
  · have e := Proof.verify_iff pk ⟨msg.data.toList,h⟩ sig
    rw [buffer_data] at e
    exact e.trans ⟨fun v => ⟨h,v⟩,fun ⟨_,v⟩ => v⟩
  · have hs : ¬msg.size < 2^64 := by simpa using h
    simp [verify, hs]

end Blincs
