import ProfilePinGate
import ProfileEnd

/-! Use an authenticated 48-byte anchor and arbitrary wire inputs. This
    proves neither the origin of that anchor nor a key-distribution scheme. -/
open Aeneas Aeneas.Std Result
namespace Source.Profile.Pin
open Optimized rust_intake

/-- The independently translated dev clients use the same exact
    comparison. The release versions call the release verifiers. -/
theorem comparisons (a b : Public) :
    blincs.SignetId.Insts.CoreCmpPartialEqSignetId.eq ⟨a⟩ ⟨b⟩ = ok (decide (a = b)) ∧
    rust_intake.blincs_verify.SignetId.Insts.CoreCmpPartialEqSignetId.eq ⟨a⟩ ⟨b⟩ = ok (decide (a = b)) := by
  constructor
  · exact (show _ = release.blincs.SignetId.Insts.CoreCmpPartialEqSignetId.eq ⟨a⟩ ⟨b⟩ by rfl').trans
      (host_eq ⟨a⟩ ⟨b⟩)
  · exact (show _ = release.blincs_verify.SignetId.Insts.CoreCmpPartialEqSignetId.eq ⟨a⟩ ⟨b⟩ by rfl').trans
      (standalone_eq ⟨a⟩ ⟨b⟩)

theorem profiles {e : Services} (h : Matches e) :
    @release.pinned_host (Intake.install e) = @pinned_host (board e) ∧
    @release.pinned_standalone (Intake.install e) = @pinned_standalone (board e) := by
  have root (k m s) : @release.blincs.SignetId.verify (Intake.install e) k m s =
      @rust_intake.blincs.SignetId.verify (board e) k m s := Host.result h ⟨k.bytes⟩ m s
  have small (k m s) : @release.blincs_verify.SignetId.verify (Intake.install e) k m s =
      @rust_intake.blincs_verify.SignetId.verify (board e) k m s := Standalone.result h.verifier ⟨k.bytes⟩ m s
  constructor <;> funext a k m s
  · simp only [release.pinned_host,pinned_host,root]; rfl'
  · simp only [release.pinned_standalone,pinned_standalone,small]; rfl'

def expected (anchor : Public) (k m s : S U8) : Bool :=
  decide (k.val = anchor.val) && Blincs.verify (Blincs.B3.buffer (bytes anchor).val)
    (Blincs.B3.buffer (m.val.map byte)) (Blincs.B3.buffer (s.val.map byte))

theorem agreement {e : Services} (h : Matches e) (a : Public) (k m s : S U8) :
    @release.pinned_host (Intake.install e) ⟨a⟩ k m s = ok (expected a k m s) ∧
    @release.pinned_standalone (Intake.install e) ⟨a⟩ k m s = ok (expected a k m s) := by
  have init : (Intake.install e).main.init = ok () := (Rapid.lib h).init
  obtain ⟨first,second⟩ := Intake.agreement h k m s
  by_cases hit : k.val = a.val <;>
    simp only [host_gate,standalone_gate,filterKey,hit,↓reduceIte,expected,first,second,
      init,bind_ok,ite_self,bytes_val,decide_true,decide_false,Bool.true_and,Bool.false_and,and_self]

/-- Construct the anchor through the public API before presenting the
    packet. These are explicit compositions of the extracted calls. -/
noncomputable def desktop (api : Board) (anchor : Public) (k m s : S U8) : Result Bool := do
  let id ← @release.blincs.SignetId.from_bytes api anchor
  @release.pinned_host api id k m s

noncomputable def standalone (api : Board) (anchor : Public) (k m s : S U8) : Result Bool := do
  let id ← @release.blincs_verify.SignetId.from_bytes api anchor
  @release.pinned_standalone api id k m s

/-- Both clients verify against the *trusted* key. Even a signature
    valid for the presented key must be refused if the pin differs. -/
theorem decision {g : rust_office.Gears} (h : Hardware.Lower g) (policy : Hardware.Policy)
    (anchor : Public) (k m s : S U8) :
    let e := Office.linked g policy; let api := Intake.install e
    desktop api anchor k m s = ok (expected anchor k m s) ∧
    standalone api anchor k m s = ok (expected anchor k m s) ∧
    @pinned_host (board e) ⟨anchor⟩ k m s = ok (expected anchor k m s) ∧
    @pinned_standalone (board e) ⟨anchor⟩ k m s = ok (expected anchor k m s) := by
  intro e api
  have law : Matches e := Office.law h policy
  have ready : api.main.init = ok () := (Rapid.lib law).init
  have start : @release.blincs.SignetId.from_bytes api anchor = ok ⟨anchor⟩ := by
    simp only [release.blincs.SignetId.from_bytes,release.blincs.params.ensure_init,
      rust_intake.blake3_servil_core.initialize,ready,bind_ok]
  have start' : @release.blincs_verify.SignetId.from_bytes api anchor = ok ⟨anchor⟩ := by
    simp only [release.blincs_verify.SignetId.from_bytes,rust_intake.blake3_servil_core.initialize,ready,bind_ok]
  have both := agreement law anchor k m s
  rw [desktop,start,bind_ok,standalone,start',bind_ok,← (profiles law).1,← (profiles law).2]
  exact ⟨both.1,both.2,both⟩

/-- Generate the handle and sign once. Keep the entire wire packet
    fixed, and vary *only* the authenticated anchor. Both clients now
    return true for exactly one anchor: the generated identifier. -/
theorem exchange {g : rust_office.Gears} (h : Hardware.Lower g) (policy : Hardware.Policy)
    (x : Block64) (o : Key) (m : S U8) :
    let e := Office.linked g policy; let api := Intake.install e
    ∃ (s : rust_host.Signet) (id : rust_host.SignetId) (y : Signature) (q : Loans.Thread),
      @rust_host.release.Signet.from_seed (Rapid.install e.base) (Carry.workers e Loans.start) x = ok s ∧
      @rust_host.release.Signet.id (Rapid.install e.base) s = ok id ∧
      Carry.generate e Loans.start x = ok (rust_issue.wrap s,q) ∧ Loans.Live q ∧
      @rust_host.release.Signet.imprint (Rapid.install e.base) (Carry.workers e q) s (ok o) m = ok y ∧
      ∀ a : Public, desktop api a id.bytes.to_slice m y.to_slice = ok (decide (id.bytes = a)) ∧
        standalone api a id.bytes.to_slice m y.to_slice = ok (decide (id.bytes = a)) := by
  intro e api
  obtain ⟨s,id,y,q,_,_,gen,live,_,made,_,identifier,_,_,signed,_,_,_,_,pass,_⟩ := End.exchange h policy x o m
  refine ⟨s,id,y,q,made,identifier,gen,live,signed,?_⟩
  have good := (Intake.agreement (Office.law h policy) id.bytes.to_slice m y.to_slice).1
  rw [pass] at good
  have valid := (ok_injective good).symm
  intro a
  have both := decision h policy a id.bytes.to_slice m y.to_slice
  have reply : expected a id.bytes.to_slice m y.to_slice = decide (id.bytes = a) := by
    simp only [expected,Std.Array.val_to_slice,bytes_val,Std.Array.eq_iff]
    by_cases hit : id.bytes.val = a.val
    · simp only [Std.Array.val_to_slice] at valid
      simp [← hit,valid]
    · simp [hit]
  rw [reply] at both
  exact ⟨both.1,both.2.1⟩

end Source.Profile.Pin
#print axioms Source.Profile.Pin.comparisons
#print axioms Source.Profile.Pin.profiles
#print axioms Source.Profile.Pin.agreement
#print axioms Source.Profile.Pin.decision
#print axioms Source.Profile.Pin.exchange
