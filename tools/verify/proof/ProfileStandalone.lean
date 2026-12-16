import ProfileVerifier
import ProfileWave
import Concrete

/-! Install release WOTS behind the release verifier. There is no
    high-level signature decision or WOTS oracle in `Fast.Backend`. -/
open Aeneas Aeneas.Std Result blincs_verify SlincsV2Prob.Capped
namespace Source.Profile.Standalone
open Fast

@[instance_reducible] def install (b : Backend) : Engine := { raw b with
  wots := fun sc p l t u m v => do
    let (x,d) ← @rust_wave.release.verify_wots_slice_with (raw b) (openScratch sc) p l t u m v
    ok (x,closeScratch d) }

variable {b : Backend} {H : Short} {D : Long}

theorem primitive (h : Law b H D) : HashLaw (install b) H D where
  init := h.base.init
  block := h.base.block
  message := h.base.message
  short := h.base.short
  many := h.base.many
  ascend := h.base.ascend
  forest := h.base.forest

theorem wots (h : Law b H D) : WotsLaw (install b) H D := by
  intro sc p l t u m v hv ht hu
  obtain ⟨z,hz⟩ := kernel_ok (B := raw b) h.base h.batch (openScratch sc) p l t u m v hv ht hu
  have run := (@Wave.kernel (raw b) (openScratch sc) p (word l.val) (word t) (word u) m v).ret hz
  refine ⟨closeScratch z,?_⟩
  change (do
    let (x,d) ← @rust_wave.release.verify_wots_slice_with (raw b) (openScratch sc) p
      (word l.val) (word t) (word u) m v
    ok (x,closeScratch d)) = _
  rw [run,bind_tc_ok]

/-- This is total correctness: no premise that the checked verifier
    terminates or that the candidate is genuine. -/
theorem result (h : Law b H D) (k : SignetId) (m : S U8) (s : Signature) :
    @release.SignetId.verify (install b) k m s = @SignetId.verify (link b) k m s := by
  rw [Source.result (B := link b) h.hash h.derive]
  exact (@Verifier.check (install b) k m s).ret (Source.result (B := install b) (primitive h) (wots h) k m s)

theorem decision (h : Concrete.Matches b) (id : SignetId) (m : S U8) (s : Signature) :
    let a := Blincs.verify (Blincs.B3.buffer (bytes id.bytes).val) (Blincs.B3.buffer (msg m).val)
      (Blincs.B3.buffer (bytes s).val)
    @release.SignetId.verify (install b) id m s = ok (if a then .Ok () else .Err ()) := by
  rw [result h]
  have hdev := Concrete.fixed h id.bytes m s
  simp only [Source.run,SignetId.from_bytes,blake3_servil_core.initialize,h.hash.init,bind_ok,bind_tc_ok] at hdev
  exact hdev

end Source.Profile.Standalone
#print axioms Source.Profile.Standalone.wots
#print axioms Source.Profile.Standalone.result
#print axioms Source.Profile.Standalone.decision
