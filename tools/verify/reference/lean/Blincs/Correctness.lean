import Blincs.VerifyProof
import Blincs.SignProof

/-! Complete functional specification of the executable interface. The target
uses the original wire encoders and `verifyBytes`, instantiated with the
independent BLAKE3 specification, not our compression or tree code. -/
namespace Blincs
open SlincsV2EndToEnd SlincsV2Prob Sample Capped B3 Blincs.Wire

namespace Spec

/-- Only an indivisible 64-byte seed is a valid input. -/
def parse (raw : ByteArray) : Option (Seed × Seed) :=
  if h : raw.size = 64 then some
    (⟨raw.data.toList.take 32, by simp [h]⟩, ⟨raw.data.toList.drop 32, by simp [h]⟩)
  else none

def derive (raw : ByteArray) : Option ByteArray :=
  (parse raw).map fun (k,p) => buffer (pk k p)

/-- Abort exactly for an entropy error, a length error or a mismatched key. -/
def issue (raw vk msg : ByteArray) (entropy : Option ByteArray) : Option ByteArray :=
  match parse raw, entropy with
  | some (k,p), some e =>
    if h : e.size = 32 ∧ msg.size < 2^64 ∧ vk = buffer (pk k p) then
      some (buffer (sig k p ⟨e.data.toList, by simpa using h.1⟩
        ⟨msg.data.toList, by simpa using h.2.1⟩))
    else none
  | _, _ => none

open scoped Classical in
noncomputable def answer (q : Request) (entropy : Option ByteArray) : Reply :=
  match q with
  | .keygen => match entropy with
    | none => .abort
    | some raw => match derive raw with
      | some vk => .keypair raw vk
      | none => .abort
  | .publicKey raw => ((derive raw).map Reply.bytes).getD .abort
  | .sign raw vk msg => ((issue raw vk msg entropy).map Reply.bytes).getD .abort
  | .verify vk msg s => .checked (decide (accepts vk msg s))

@[simp] theorem pk_length (k p : Seed) : (pk k p).length = 48 := concreteEncVK_len _

/-- Honest signatures verify and have the fixed wire length. Pass through
the published full-hypertree result, not just an assumed self-check. -/
theorem honest (k p o : Seed) (m : Msg) :
    valid (pk k p) m (sig k p o m) ∧ (sig k p o m).length = 6656 := by
  let w := P.prfWots k
  let v : UserCoins Node := ⟨P.prfFors k, w, w, w, w⟩
  let r := P.prfMsg (P.prfSkPrf k p) o m
  change verifyBytes P concreteDecVK concreteDecSig (concreteEncVK (p, keyGenTopG0 P p v.wotsSk)) m
    (concreteEncSig (signLazyG0 P p v.forsSk v.wotsSk r m)) ∧
    (concreteEncSig (signLazyG0 P p v.forsSk v.wotsSk r m)).length = 6656
  rw [keyGenTopG0_eq_full, signLazyG0_eq_full]
  have hf := (signHybrid_verify_true P p v 0 r m).1
  exact ⟨SlincsV2Prob.Wire.honest_bytes P p v 0 r m, concreteEncSig_len _ hf.1 (hf.2 0) (hf.2 1) (hf.2 2)⟩

end Spec

namespace Proof

@[simp] theorem fixed_buffer {n : Nat} (x : Bytes n) : fixed n (buffer x.val) = some x := by
  simp [fixed, x.property]

theorem parse (raw : ByteArray) : Spec.parse raw = (fixed 64 raw).map splitSeed := by
  by_cases h : raw.size = 64
  · simp only [Spec.parse, fixed, h, ↓reduceDIte, Option.map_some, splitSeed, sliceBytes, List.drop_zero]
    apply congrArg some; apply Prod.ext
    · rfl
    · apply Subtype.ext
      exact (List.take_of_length_le (show (raw.data.toList.drop 32).length ≤ 32 by simp [h])).symm
  · simp [Spec.parse, fixed, h]

theorem signer_public (s : Signer) :
    s.publicKey = buffer (Spec.pk (seed s.sk) (seed s.p)) := by
  rw [Signer.publicKey, s.computed, topRoot]; rfl

theorem honest_verify (k p o : Seed) (m : Msg) :
    verify (buffer (Spec.pk k p)) (buffer m.val) (buffer (Spec.sig k p o m)) = true := by
  have h := verify_iff (buffer (Spec.pk k p)) m (buffer (Spec.sig k p o m))
  rw [buffer_list, buffer_list] at h
  have e := Spec.honest k p o m
  rw [← h] at e
  exact e.1

theorem signer_issue (s : Signer) (m : Msg) (o : Seed) :
    s.issue (buffer m.val) o = some (buffer (Spec.sig (seed s.sk) (seed s.p) o m)) := by
  have ok : verify s.publicKey (buffer m.val)
      (buffer (Spec.sig (seed s.sk) (seed s.p) o m)) = true := by
    rw [signer_public, honest_verify]
  have he : concreteEncSig (view (Core.sign s.sk s.p s.top (readSeed o) (buffer m.val))) =
      Spec.sig (seed s.sk) (seed s.p) o m := by
    rw [s.computed, sign s.sk s.p (readSeed o) m, seed_readSeed]; rfl
  simp only [Signer.issue, buffer_size, m.property, ↓reduceIte, he, ok]

theorem prepared_sk (x : Bytes 64) : seed (Signer.prepare x).sk = (splitSeed x).1 := by
  simp [Signer.prepare]

theorem prepared_p (x : Bytes 64) : seed (Signer.prepare x).p = (splitSeed x).2 := by
  simp [Signer.prepare]

end Proof

open Proof in
theorem public_exact (raw : ByteArray) : publicKey raw = Spec.derive raw := by
  unfold publicKey Signer.ofSeed Spec.derive
  rw [parse]
  cases fixed 64 raw <;> simp [signer_public, prepared_sk, prepared_p]

theorem keygen_exact (entropy : Option ByteArray) : keygen entropy =
    entropy.bind (fun raw => (Spec.derive raw).map (fun vk => (raw,vk))) := by
  cases entropy with
  | none => rfl
  | some raw => cases h : Spec.derive raw <;> simp [keygen, public_exact, h]

/-- All lengths, all alleged public keys, and all entropy outcomes. -/
theorem sign_exact (raw pk msg : ByteArray) (entropy : Option ByteArray) :
    sign raw pk msg entropy = Spec.issue raw pk msg entropy := by
  unfold sign Spec.issue Signer.ofSeed
  rw [Proof.parse]
  cases entropy with
  | none => cases fixed 64 raw <;> rfl
  | some e =>
    cases fixed 64 raw with
    | none => simp [guard]
    | some x =>
      let a := (splitSeed x).1
      let b := (splitSeed x).2
      by_cases he : e.size = 32
      · by_cases hm : msg.size < 2^64
        · have hpk : (Signer.prepare x).publicKey = buffer (Spec.pk a b) := by
            rw [Proof.signer_public, Proof.prepared_sk, Proof.prepared_p]
          by_cases hv : pk = buffer (Spec.pk a b)
          · have hs := Proof.signer_issue (Signer.prepare x) ⟨msg.data.toList, by simpa using hm⟩
              ⟨e.data.toList, by simpa using he⟩
            simp only [buffer_data, Proof.prepared_sk, Proof.prepared_p] at hs
            simp [fixed, guard, he, hm, Proof.key_match, hpk, hv, hs, a, b]
          · simp [fixed, guard, he, hm, Proof.key_match, hpk, hv, a, b] <;> split <;> simp_all
        · simp [fixed, guard, he, hm]
      · simp [fixed, he]

/-- The command interpreter returns exactly the answer specified for its
inputs. No assumptions about the key, signer, verifier, hash or entropy. -/
theorem run_exact (q : Request) (entropy : Option ByteArray) : run q entropy = Spec.answer q entropy := by
  cases q with
  | keygen =>
    rw [run, keygen_exact, Spec.answer.eq_def]
    cases entropy with
    | none => rfl
    | some raw => cases h : Spec.derive raw <;> simp [h]
  | publicKey raw => rw [run, Spec.answer, public_exact]
  | sign raw pk msg => rw [run, Spec.answer, sign_exact]
  | verify pk msg sig =>
    rw [run, Spec.answer]
    apply congrArg Reply.checked
    exact Bool.eq_iff_iff.mpr (by simp only [verify_exact, decide_eq_true_eq])

end Blincs
