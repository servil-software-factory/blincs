import RelayClients

/-! A single explicit composition from the stored 64 and 48 bytes to
    the packet a caller is allowed to release. No recovery of a partial
    output on panic and no claim that a matching prefix suffices to sign. -/
open Aeneas Aeneas.Std Result rust_restore SlincsV2S1 SlincsV2Prob.Sample
namespace Source.Compact.Bare
open Profile

variable (io : rust_mesh.Operations) (sub : Segment) {F : Type} (d : Reader F) (read : F)
    (seed : Block64) (k : Public) (o : Key) (m : S U8) (start : Signature)

noncomputable def send (g : rust_office.Gears) : Result (core.result.Result Signature compact.SeedIdMismatch) := do
  let B := service g
  let id ← @release.SignetId.from_bytes B k
  let restored ← @release.compact.CompactSignet.try_from_seed_and_id B seed id
  match restored with
  | .Err mismatch => ok (.Err mismatch)
  | .Ok s =>
    let y ← @release.compact.CompactSignet.imprint_into B (workers B io sub) F d s o m read start
    ok (.Ok y)

variable {g : rust_office.Gears} (h : Hardware.Lower g)
include h

/-- Exact typed-error boundary. A signer failure after restoration does
    not turn into `SeedIdMismatch`. -/
theorem rejected : send io sub d read seed k o m start g = ok (.Err ()) ↔ publicPart seed ≠ vk0 k := by
  have law := Rapid.lib (Office.law h localOnly)
  have atKey := Addresses.simple.2.2.2
  have call := law.block (privatePart seed) (publicPart seed).to_slice (word tSkPrf)
    (by simp) (by rw [atKey.2.1];exact atKey.2.2.2)
  by_cases eq : publicPart seed = vk0 k
  · have load := (@loaded (service g) seed ⟨k⟩ (handle seed _ (vk1 k))).mpr
      ⟨law.init,eq,_,call,rfl⟩
    simp only [send,opened h,load,bind_ok,Guards.finishes,ok.injEq,eq]
    simp
  · have fail := (@mismatch (service g) seed ⟨k⟩ _ law.init call eq).1
    simp only [send,opened h,fail,bind_ok,eq,ne_eq,not_false_eq_true]

/-- Any successful composed call delivers an independently verifiable
    message, and an exact canonical 32-byte header. No private sender
    state, cache or worker replies cross the receiver boundary. -/
theorem sent (y : Signature) (ok' : send io sub d read seed k o m start g = ok (.Ok y)) :
    publicPart seed = vk0 k ∧
    (bytes y).val.take 32 = (Blincs.Spec.sig (bytes (privatePart seed)) (bytes (publicPart seed))
      (bytes o) (msg m)).take 32 ∧ Portable k m y := by
  simp only [send,opened h,bind_ok] at ok'
  obtain ⟨result,load,next⟩ := Guards.finishes.mp ok'
  cases result with
  | Err _ => cases ok_injective next
  | Ok s =>
    obtain ⟨z,run,eq⟩ := Guards.finishes.mp next
    cases ok_injective eq
    have out := exchange io sub d read seed ⟨k⟩ s o m start y h load run
    exact ⟨((@loaded (service g) seed ⟨k⟩ s).mp load).2.1,out.1,out.2.2⟩
end Source.Compact.Bare
#print axioms Source.Compact.Bare.rejected
#print axioms Source.Compact.Bare.sent
