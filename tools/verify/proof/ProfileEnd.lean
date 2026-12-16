import ProfileCarry
import ProfileOffice
import ProfileIntake
import ProfileMemory

/-! Return the actual release handles, bytes and verification results in
    the model. No success premise for a BLINCS method or worker. -/
open Aeneas Aeneas.Std Result SlincsV2Prob.Sample
namespace Source.Profile.End
open Optimized
open Optimized.Loans (Thread Live)

set_option maxRecDepth 17000
set_option maxHeartbeats 1700000

variable {e : Services}

theorem generate_error (h : Matches e) (q : Thread) (err : rust_issue.core.io.error.Error) :
    @rust_issue.release.Signet.generate (Rapid.install e.base) (Carry.workers e q) (ok (.Err err)) =
      ok (.Err err) := by
  have ready : @rust_issue.release.params.ensure_init (Rapid.install e.base) = ok () := (Rapid.lib h).init
  simp only [rust_issue.release.Signet.generate,ready,rust_issue.randomness.Randomness.draw_for_keygen_64,
    core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,bind_tc_ok,core.convert.FromSame.from]

/-- The creation draw and the deterministic seed constructor yield the
    same fields. Pass the actual returned tile to subsequent use. -/
theorem boot (h : Matches e) (q : Thread) (hq : Live q) (k p : Seed) :
    let b := Rapid.install e.base; let w := Carry.workers e q; let x := Desktop.material k p
    ∃ s u, Carry.generate e q x = ok (rust_issue.wrap s,u) ∧ Live u ∧
      @rust_issue.release.Signet.generate b w (ok (.Ok x)) = ok (.Ok (rust_issue.wrap s)) ∧
      @rust_host.release.Signet.from_seed b w x = ok s ∧ Desktop.Represents Blincs.Spec.P k p s := by
  intro b w x
  obtain ⟨s,u,call,live,rep⟩ := Loans.preserve_boot h q hq k p
  have same := (Carry.load e q x).ret call
  have ready : @rust_issue.release.params.ensure_init b = ok () := (Rapid.lib h).init
  have gen : Carry.generate e q x = ok (rust_issue.wrap s,u) := by
    simp only [Carry.generate,show @rust_issue.release.params.ensure_init (Rapid.install e.base) = ok () from ready,
      same,bind_ok]
  refine ⟨s,u,gen,live,?_,?_,rep⟩
  · rw [Carry.erase_generate,Loans.erase,gen,bind_ok,bind_ok]
  · rw [← Carry.erase_boot,Loans.erase,same,bind_ok]

theorem identifier (h : Matches e) (s : rust_host.Signet) (k p : Seed)
    (rep : Desktop.Represents Blincs.Spec.P k p s) :
    ∃ id, @rust_host.release.Signet.id (Rapid.install e.base) s = ok id ∧
      (bytes id.bytes).val = Blincs.Spec.pk k p := by
  obtain ⟨id,hi,ei⟩ := Desktop.identifier (B := Rapid.install e.base) (Rapid.lib h) s
  rw [rep.root_eq,rep.pub,rep.secret] at ei
  have eq : @rust_host.release.Signet.id = @rust_host.Signet.id := by rfl'
  exact ⟨id,by rw [eq,hi],ei⟩

/-- Exact 6,656 bytes, not just an accepting signature. The additional
    hardening gate here uses the default-feature release workers under its two
    simulated calls, not a second independent implementation. -/
theorem imprint (h : Matches e) (q : Thread) (hq : Live q) (s : rust_host.Signet)
    (rep : Desktop.Bound Blincs.Spec.P s) (o : Key) (m : S U8) :
    let b := Rapid.install e.base; let w := Carry.workers e q
    ∃ y u, Carry.imprint e q s (ok o) m = ok (y,u) ∧ Live u ∧
      @rust_host.release.Signet.imprint b w s (ok o) m = ok y ∧
      @rust_harden.Signet.imprint (Signing.gate b w) (Hardware.hardened s) (ok o) m = ok y ∧
      (bytes y).val = Blincs.Spec.sig (bytes s.sk.sk_seed) (bytes s.pk.p) (bytes o) (msg m) := by
  intro b w
  obtain ⟨y,u,call,live,wire⟩ := Loans.preserve_imprint h q hq s rep o m
  have same := (Carry.issue h q s (ok o) m).ret call
  have out : @rust_host.release.Signet.imprint b w s (ok o) m = ok y := by
    rw [← Carry.erase_imprint,Loans.erase,same,bind_ok]
  exact ⟨y,u,same,live,out,(Signing.hardened ..).trans out,wire⟩

/-- **End to end, release.** The seed and hedge are supplied, not
    generated in Lean. Neither the initial thread state nor the state
    after generating the key is a free premise. -/
theorem exchange {g : rust_office.Gears} (h : Hardware.Lower g) (policy : Hardware.Policy)
    (x : Block64) (o : Key) (m : S U8) :
    let e := Office.linked g policy; let B := Rapid.install e.base
    let seed := Blincs.B3.buffer (bytes x).val; let coin := Blincs.B3.buffer (bytes o).val
    ∃ (s : rust_host.Signet) (id : rust_host.SignetId) (y : Signature) (q u : Thread),
      Memory.prepare = ok (Loans.pool Loans.start) ∧
      Carry.generate e Loans.start x = ok (rust_issue.wrap s,q) ∧ Live q ∧
      @rust_issue.release.Signet.generate B (Carry.workers e Loans.start) (ok (.Ok x)) = ok (.Ok (rust_issue.wrap s)) ∧
      @rust_host.release.Signet.from_seed B (Carry.workers e Loans.start) x = ok s ∧
      rust_host.release.Signet.impl.seed s = ok x ∧ @rust_host.release.Signet.id B s = ok id ∧
      Carry.imprint e q s (ok o) m = ok (y,u) ∧ Live u ∧
      @rust_host.release.Signet.imprint B (Carry.workers e q) s (ok o) m = ok y ∧
      @rust_harden.Signet.imprint (Signing.gate B (Carry.workers e q)) (Hardware.hardened s) (ok o) m = ok y ∧
      Blincs.keygen (some seed) = some (seed,Blincs.B3.buffer (bytes id.bytes).val) ∧
      Blincs.sign seed (Blincs.B3.buffer (bytes id.bytes).val) (Blincs.B3.buffer (msg m).val) (some coin) =
        some (Blincs.B3.buffer (bytes y).val) ∧
      @rust_host.release.SignetId.verify_bytes B id m y = ok (.Ok ()) ∧
      @rust_intake.release.host (Intake.install e) id.bytes.to_slice m y.to_slice = ok true ∧
      @rust_intake.release.standalone (Intake.install e) id.bytes.to_slice m y.to_slice = ok true := by
  have law := Office.law h policy
  obtain ⟨k,p,rfl⟩ := all_material x
  obtain ⟨s,q,generation,hq,made,loaded,rep⟩ := boot law Loans.start Loans.live_start k p
  obtain ⟨id,hi,ei⟩ := identifier law s k p rep
  obtain ⟨y,u,call,hu,signed,twice,ey⟩ := imprint law q hq s rep.toBound o m
  rw [rep.pub,rep.secret] at ey
  have accepted : Wire.answer (bytes id.bytes).val (msg m) (bytes y).val = true := by
    rw [ei,ey];exact Blincs.Proof.honest_verify ..
  have both := Intake.agreement law id.bytes.to_slice m y.to_slice
  have raw : Blincs.B3.buffer (bytes (Desktop.material k p)).val = Blincs.material k p := by
    simp [Desktop.material,Blincs.material,Function.comp_def]
  refine ⟨s,id,y,q,u,Memory.start,generation,hq,made,loaded,?_,hi,call,hu,signed,twice,?_,?_,?_,?_⟩
  · rw [rust_host.release.Signet.impl.seed,rep.saved]
  · rw [raw,ei]; exact Blincs.keygen_ok ..
  · rw [raw,ei,ey]; exact Blincs.sign_ok ..
  · have pass := Host.decision law id m y
    unfold Wire.answer at accepted
    simp only [accepted,ite_true] at pass
    exact pass
  · unfold Wire.answer at accepted
    simp only [bytes_val,msg] at accepted
    simp only [Std.Array.val_to_slice,accepted] at both
    exact both

end Source.Profile.End
#print axioms Source.Profile.End.generate_error
#print axioms Source.Profile.End.boot
#print axioms Source.Profile.End.imprint
#print axioms Source.Profile.End.exchange
