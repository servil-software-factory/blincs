import RelayHeader
import ProfilePinned

/-! A returned compact signature is portable. Allow a different set of
    conforming primitive replies at the receiver. Restoration checks the
    prefix but does not authenticate the supplied key; compare the full
    48 bytes against a trusted pin. No assertion that signing succeeds. -/
open Aeneas Aeneas.Std Result rust_restore
namespace Source.Compact.Bare
open Profile Optimized

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def localOnly : Hardware.Policy := { Hardware.uniform true with message := fun _ _ => none }

abbrev service (g : rust_office.Gears) := Rapid.install (Office.linked g localOnly).base

/-- This statement needs no hash law. The bare profile actually calls
    the keyed convenience function, not `TreeHasher::hash`. -/
theorem message (g : rust_office.Gears) (p : Key) (m : S U8) :
    @rust_relay.release.content.hash_message_slice (service g) p m = (do
      let _ ← @rust_office.release.initialize g
      Office.read (@rust_office.release.convenience.hash_with g (.Keyed p) m)) := by
  exact @cold (service g) p m

/-- All candidates, not only those produced by this signer. -/
theorem decision {e : Services} (h : Matches e) (k : Public) (m : S U8) (y : Signature) :
    @rust_relay.release.SignetId.verify_bytes (Rapid.install e.base) ⟨k⟩ m y =
      ok (if Wire.answer (bytes k).val (msg m) (bytes y).val then .Ok () else .Err ()) := by
  rw [(@judge (Rapid.install e.base)).2]
  exact Host.decision h ⟨k⟩ m y

theorem decision_dev {e : Services} (h : Matches e) (k : Public) (m : S U8) (y : Signature) :
    let a := Wire.answer (bytes k).val (msg m) (bytes y).val
    @rust_relay.SignetId.verify_bytes (host e.base) ⟨k⟩ m y = ok (if a then .Ok () else .Err ()) ∧
    @rust_relay.release.SignetId.verify_bytes (host e.base) ⟨k⟩ m y = ok (if a then .Ok () else .Err ()) := by
  rw [(@judge (host e.base)).1,(@judge (host e.base)).2]
  have dev := verify_bytes h ⟨k⟩ m y
  exact ⟨dev,(@Host.check (host e.base) ⟨k⟩ m y).ret dev⟩

/-- A bare receiver starts from the public 48 bytes. Link the two
    no-default captures by the sole byte field of `SignetId`. -/
noncomputable def receive (g : rust_office.Gears) (k : Public) (m : S U8) (y : Signature) := do
  let id ← @release.SignetId.from_bytes (service g) k
  @rust_relay.release.SignetId.verify_bytes (service g) ⟨id.bytes⟩ m y

theorem opened {g : rust_office.Gears} (h : Hardware.Lower g) (k : Public) :
    @release.SignetId.from_bytes (service g) k = ok ⟨k⟩ := by
  have init : (service g).init = ok () := (Rapid.lib (Office.law h localOnly)).init
  simp only [release.SignetId.from_bytes,release.params.ensure_init,
    blake3_servil_core.initialize,init,bind_ok]

theorem receives {g : rust_office.Gears} (h : Hardware.Lower g) (k : Public) (m : S U8) (y : Signature) :
    receive g k m y = ok (if Wire.answer (bytes k).val (msg m) (bytes y).val then .Ok () else .Err ()) := by
  rw [receive,opened h,bind_tc_ok]
  exact decision (Office.law h localOnly) k m y

/-- Verify the actual public slice API without any sender-specific
    information. Both extracted consuming clients see exactly this same
    Boolean and both pinned clients accept exactly the matching pin. -/
def Portable (k : Public) (m : S U8) (y : Signature) : Prop :=
  ∀ (g : rust_office.Gears), Hardware.Lower g → ∀ policy : Hardware.Policy,
    let e := Office.linked g policy; let api := Intake.install e
    receive g k m y = ok (.Ok ()) ∧
    @rust_intake.release.host api k.to_slice m y.to_slice = ok true ∧
    @rust_intake.release.standalone api k.to_slice m y.to_slice = ok true ∧
    ∀ a : Public, Pin.desktop api a k.to_slice m y.to_slice = ok (decide (k = a)) ∧
      Pin.standalone api a k.to_slice m y.to_slice = ok (decide (k = a))

theorem deliver (k : Public) (m : S U8) (y : Signature)
    (valid : Wire.answer (bytes k).val (msg m) (bytes y).val = true) : Portable k m y := by
  intro g h policy e api
  have bare := receives h k m y
  rw [valid,ite_eq_left rfl] at bare
  have clients := Intake.agreement (Office.law h policy) k.to_slice m y.to_slice
  unfold Wire.answer at valid
  simp only [bytes_val,msg] at valid
  simp only [Std.Array.val_to_slice,valid] at clients
  refine ⟨bare,clients.1,clients.2,?_⟩
  intro a
  have both := Pin.decision h policy a k.to_slice m y.to_slice
  have value : Pin.expected a k.to_slice m y.to_slice = decide (k = a) := by
    simp only [Pin.expected,Std.Array.val_to_slice,bytes_val,Std.Array.eq_iff]
    by_cases hit : k.val = a.val
    · simp [← hit,valid]
    · simp [hit]
  rw [value] at both
  exact ⟨both.1,both.2.1⟩

variable (io : rust_mesh.Operations) (sub : Segment) {F : Type} (d : Reader F) (read : F)
    (seed : Block64) (id : SignetId) (s : Handle) (o : Key) (m : S U8) (start y : Signature)

/-- Any ID the loader actually accepted, and any responses from Flash,
    the compact signing primitives or subtrees. Only the 32-byte prefix is
    asserted canonical. The *entire* signature verifies for this exact
    key and message on an independently instantiated receiver. -/
theorem exchange {g : rust_office.Gears} (h : Hardware.Lower g) :
    let B := service g
    @release.compact.CompactSignet.try_from_seed_and_id B seed id = ok (.Ok s) →
    @release.compact.CompactSignet.imprint_into B (workers B io sub) F d s o m read start = ok y →
    (bytes y).val.take 32 = (Blincs.Spec.sig (bytes (privatePart seed)) (bytes (publicPart seed))
      (bytes o) (msg m)).take 32 ∧
    Blincs.verify (Blincs.B3.buffer (bytes id.bytes).val) (Blincs.B3.buffer (msg m).val)
      (Blincs.B3.buffer (bytes y).val) = true ∧ Portable id.bytes m y := by
  intro B load run
  have law := Office.law h localOnly
  have header := (bound law io sub d read seed id s o m start y load run).1
  have pass := recheck B io sub d read s o m start y run
  have canonical := (loadedKey law seed id s load).1
  rw [canonical,decision law] at pass
  have accepted : Wire.answer (bytes id.bytes).val (msg m) (bytes y).val = true := by
    split at pass
    · assumption
    · cases ok_injective pass
  exact ⟨header,accepted,deliver id.bytes m y accepted⟩

/-- Checked arithmetic at the sender, release arithmetic at the receiver.
    The dev binding here also uses the dev WOTS and selector captures. -/
theorem devValid {e : Services} (h : Matches e) :
    let B := host e.base
    @compact.CompactSignet.imprint_into B (dev B io sub) F d s o m read start = ok y →
    let k := identifier s.pk.p s.pk.root
    Wire.answer (bytes k).val (msg m) (bytes y).val = true ∧ Portable k m y := by
  intro B run k
  have pass := replay B io sub d read s o m start y run
  rw [(decision_dev h k m y).2] at pass
  have accepted : Wire.answer (bytes k).val (msg m) (bytes y).val = true := by
    split at pass
    · assumption
    · cases ok_injective pass
  exact ⟨accepted,deliver k m y accepted⟩
end Source.Compact.Bare
#print axioms Source.Compact.Bare.message
#print axioms Source.Compact.Bare.decision
#print axioms Source.Compact.Bare.decision_dev
#print axioms Source.Compact.Bare.opened
#print axioms Source.Compact.Bare.receives
#print axioms Source.Compact.Bare.deliver
#print axioms Source.Compact.Bare.exchange
#print axioms Source.Compact.Bare.devValid
