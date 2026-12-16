import ProfileEnd
import ShortMode

/-! Compare release executions directly, not by simulation of a
    successful dev call. Include failure and both scratch writebacks. -/
open Aeneas Aeneas.Std Result rust_office
namespace Source.Profile.Offline
open Hardware Optimized SingleBlock
open Optimized.Loans (Thread Live)

set_option maxHeartbeats 400000
set_option maxRecDepth 18000

/-- Model the host selecting the local-core keyed route for a short
    message. The bulk policy is arbitrary and may depend on its inputs. -/
def scope (g : Gears) (b : Policy) := Office.linked g (onCore b)

private theorem selected (g : Gears) (b : Policy) : scope g b = SingleBlock.use g b :=
  Office.same g (onCore b)

private theorem isolated (g other : Gears) (b : Policy) :
    scope (replaceLong g other) b =
      Locality.replace (scope g b) (scope (replaceLong g other) b).base.digest := by
  simp only [selected]; exact SingleBlock.isolated ..

private theorem same (g other : Gears) (b : Policy) (m : S U8) (h : m.val.length ≤ 64) (p : Key) :
    (scope (replaceLong g other) b).base.digest p m = (scope g b).base.digest p m := by
  rw [selected,selected,message _ _ _ _ h,message _ _ _ _ h]
  rfl

section
variable (B : blincs_verify.Engine) (d : Locality.Digest)

private theorem core : @rust_host.release.one_time.verify_core {B with hash := d} =
    @rust_host.release.one_time.verify_core B := by rfl'

private theorem inner : @blincs_verify.release.verify_slice_from_x {B with hash := d} =
    @blincs_verify.release.verify_slice_from_x B := by rfl'

private theorem entire (p : Key) (m : S U8) :
    @rust_host.release.content.hash_message_slice B p m = Std.bind B.init (fun _ => B.hash p m) := by
  have eq : @rust_host.release.content.hash_message_slice B = @rust_host.content.hash_message_slice B := by rfl'
  rw [eq,Locality.entire]

private theorem derive (m : S U8) (eq : ∀ p, d p m = B.hash p m) (sk pk o) :
    @rust_host.release.content.derive_r_x_from_slice {B with hash := d} sk pk o m =
      @rust_host.release.content.derive_r_x_from_slice B sk pk o m := by
  simp only [rust_host.release.content.derive_r_x_from_slice,entire,eq]
  rfl'

private theorem verify (id : rust_host.SignetId) (m : S U8) (s : Signature)
    (eq : ∀ p, d p m = B.hash p m) :
    @rust_host.release.SignetId.verify_bytes {B with hash := d} id m s =
      @rust_host.release.SignetId.verify_bytes B id m s := by
  simp only [rust_host.release.SignetId.verify_bytes,entire,core,eq]
  rfl'

private theorem standalone (id : blincs_verify.SignetId) (m : S U8) (s : Signature)
    (short : m.val.length ≤ 64) :
    @blincs_verify.release.SignetId.verify {B with hash := d} id m s =
      @blincs_verify.release.SignetId.verify B id m s := by
  have le : m.len ≤ 64#usize := (UScalar.le_equiv ..).mpr short
  simp only [blincs_verify.release.SignetId.verify,le,↓reduceIte,inner]
  rfl'
end

section
variable (e : Services) (alt : Locality.Digest)

private theorem engine : Rapid.install (Locality.replace e alt).base =
    {Rapid.install e.base with hash := alt} := by rfl'

private theorem keys (q : Thread) :
    let r := Locality.replace e alt
    Carry.generate r q = Carry.generate e q ∧
    @rust_host.release.Signet.from_seed (Rapid.install r.base) (Carry.workers r q) =
      @rust_host.release.Signet.from_seed (Rapid.install e.base) (Carry.workers e q) ∧
    @rust_host.release.Signet.id (Rapid.install r.base) = @rust_host.release.Signet.id (Rapid.install e.base) := by
  have make : Work.make (Locality.replace e alt) = Work.make e := by rfl'
  have load : Carry.boot (Locality.replace e alt) q = Carry.boot e q := by
    funext x
    simp only [Carry.boot,make]
    rfl'
  refine ⟨?_,?_,?_⟩
  · funext x; simp only [Carry.generate,load]; rfl'
  · funext x; rw [← Carry.erase_boot,← Carry.erase_boot,load]
  · rw [engine]; rfl'

private theorem unchanged : Carry.step (Locality.replace e alt) = Carry.step e := by
  have forest : Work.forest (Locality.replace e alt) = Work.forest e := by rfl'
  have trees : Work.trees (Locality.replace e alt) = Work.trees e := by rfl'
  funext q s r x out
  simp only [Carry.step,forest,trees]

private theorem carry (q : Thread) (s : rust_host.Signet) (draw : Result Key) (m : S U8)
    (eq : ∀ p, alt p m = e.base.digest p m) :
    Carry.imprint (Locality.replace e alt) q s draw m = Carry.imprint e q s draw m := by
  have deriv (o) : @rust_host.release.content.derive_r_x_from_slice (Rapid.install (Locality.replace e alt).base)
      s.sk s.pk o m = @rust_host.release.content.derive_r_x_from_slice (Rapid.install e.base) s.sk s.pk o m := by
    rw [engine]; exact derive (Rapid.install e.base) alt m eq ..
  have check : @rust_host.release.one_time.verify_core (Rapid.install (Locality.replace e alt).base) =
      @rust_host.release.one_time.verify_core (Rapid.install e.base) := by rw [engine]; exact core ..
  simp only [Carry.imprint,unchanged,deriv,check]

private theorem clients (k m s : S U8) (short : m.val.length ≤ 64) (eq : ∀ p, alt p m = e.base.digest p m) :
    @rust_intake.release.host (Intake.install (Locality.replace e alt)) k m s =
      @rust_intake.release.host (Intake.install e) k m s ∧
    @rust_intake.release.standalone (Intake.install (Locality.replace e alt)) k m s =
      @rust_intake.release.standalone (Intake.install e) k m s := by
  constructor
  · have host (id : rust_intake.blincs.SignetId) (y : Signature) :
        @rust_intake.release.blincs.SignetId.verify (Intake.install (Locality.replace e alt)) id m y =
          @rust_intake.release.blincs.SignetId.verify (Intake.install e) id m y := by
      change @rust_host.release.SignetId.verify_bytes (Rapid.install (Locality.replace e alt).base) ⟨id.bytes⟩ m y =
        @rust_host.release.SignetId.verify_bytes (Rapid.install e.base) ⟨id.bytes⟩ m y
      rw [engine]; exact verify (Rapid.install e.base) alt _ m y eq
    simp only [rust_intake.release.host,host]
    rfl'
  · have small (id : rust_intake.blincs_verify.SignetId) (y : Signature) :
        @rust_intake.release.blincs_verify.SignetId.verify (Intake.install (Locality.replace e alt)) id m y =
          @rust_intake.release.blincs_verify.SignetId.verify (Intake.install e) id m y := by
      have changeEngine : Standalone.install (Locality.replace e alt).base =
          {Standalone.install e.base with hash := alt} := by rfl'
      change @blincs_verify.release.SignetId.verify (Standalone.install (Locality.replace e alt).base) ⟨id.bytes⟩ m y =
        @blincs_verify.release.SignetId.verify (Standalone.install e.base) ⟨id.bytes⟩ m y
      rw [changeEngine]; exact standalone (Standalone.install e.base) alt _ m y short
    simp only [rust_intake.release.standalone,small]
    rfl'
end

/-- No premise on the two sets of replies. The draw itself may fail. -/
theorem signing (g other : Gears) (b : Policy) (q : Thread) (s : rust_host.Signet)
    (draw : Result Key) (m : S U8) (short : m.val.length ≤ 64) :
    let e := scope g b; let r := scope (replaceLong g other) b
    Carry.imprint r q s draw m = Carry.imprint e q s draw m ∧
    @rust_host.release.Signet.imprint (Rapid.install r.base) (Carry.workers r q) s draw m =
      @rust_host.release.Signet.imprint (Rapid.install e.base) (Carry.workers e q) s draw m ∧
    @rust_harden.Signet.imprint (Signing.gate (Rapid.install r.base) (Carry.workers r q)) (hardened s) draw m =
      @rust_harden.Signet.imprint (Signing.gate (Rapid.install e.base) (Carry.workers e q)) (hardened s) draw m := by
  intro e r
  have eq : Carry.imprint r q s draw m = Carry.imprint e q s draw m := by
    unfold r; rw [isolated]; exact carry _ _ q s draw m (same g other b m short)
  rw [Signing.hardened,Signing.hardened,← Carry.erase_imprint,← Carry.erase_imprint,eq]
  exact ⟨rfl,rfl,rfl⟩

theorem verification (g other : Gears) (b : Policy) (k m s : S U8) (short : m.val.length ≤ 64) :
    let e := scope g b; let r := scope (replaceLong g other) b
    @rust_intake.release.host (Intake.install r) k m s = @rust_intake.release.host (Intake.install e) k m s ∧
    @rust_intake.release.standalone (Intake.install r) k m s = @rust_intake.release.standalone (Intake.install e) k m s := by
  intro e r
  unfold r; rw [isolated]; exact clients _ _ k m s short (same g other b m short)

/-- There is no valid long-hash reply in this model, even one byte
    past the boundary. -/
theorem unavailable (g : Gears) (b : Policy) (p : Key) (m : S U8) (h : 64 < m.val.length) :
    (scope (failures g) b).base.digest p m = fail .panic := by
  rw [selected]; exact SingleBlock.unavailable g b p m h

/-- Complete verdicts including malformed candidates, with all five
    general services set to failure. -/
theorem candidate (a : Arch) (busy : Bool) (b : Policy) (k m s : S U8) (short : m.val.length ≤ 64) :
    let e := scope (failures (Values.model a busy)) b
    let expected := Blincs.verify (Blincs.B3.buffer (k.val.map byte)) (Blincs.B3.buffer (m.val.map byte))
      (Blincs.B3.buffer (s.val.map byte))
    @rust_intake.release.host (Intake.install e) k m s = ok expected ∧
      @rust_intake.release.standalone (Intake.install e) k m s = ok expected := by
  let g := Values.model a busy
  have eq := verification g (failures g) b k m s short
  have out := Intake.agreement (Office.law (Values.lower a busy) (onCore b)) k m s
  exact ⟨eq.1.trans out.1,eq.2.trans out.2⟩

/-- The release signer and both verifiers use only the remaining
    services. Pass the actual updated workspaces from keygen to signing. -/
theorem roundtrip (a : Arch) (busy : Bool) (b : Policy) (x : Block64) (o : Key)
    (m : S U8) (short : m.val.length ≤ 64) :
    let e := scope (failures (Values.model a busy)) b; let B := Rapid.install e.base
    let seed := Blincs.B3.buffer (bytes x).val; let coin := Blincs.B3.buffer (bytes o).val
    ∃ (s : rust_host.Signet) (id : rust_host.SignetId) (y : Signature) (q u : Thread),
      Memory.prepare = ok (Loans.pool Loans.start) ∧
      Carry.generate e Loans.start x = ok (rust_issue.wrap s,q) ∧ Live q ∧
      @rust_issue.release.Signet.generate B (Carry.workers e Loans.start) (ok (.Ok x)) = ok (.Ok (rust_issue.wrap s)) ∧
      @rust_host.release.Signet.from_seed B (Carry.workers e Loans.start) x = ok s ∧
      @rust_host.release.Signet.id B s = ok id ∧
      Carry.imprint e q s (ok o) m = ok (y,u) ∧ Live u ∧
      @rust_host.release.Signet.imprint B (Carry.workers e q) s (ok o) m = ok y ∧
      @rust_harden.Signet.imprint (Signing.gate B (Carry.workers e q)) (hardened s) (ok o) m = ok y ∧
      Blincs.keygen (some seed) = some (seed,Blincs.B3.buffer (bytes id.bytes).val) ∧
      Blincs.sign seed (Blincs.B3.buffer (bytes id.bytes).val) (Blincs.B3.buffer (msg m).val) (some coin) =
        some (Blincs.B3.buffer (bytes y).val) ∧
      @rust_intake.release.host (Intake.install e) id.bytes.to_slice m y.to_slice = ok true ∧
      @rust_intake.release.standalone (Intake.install e) id.bytes.to_slice m y.to_slice = ok true := by
  intro e B seed coin
  let g := Values.model a busy
  let live := scope g b
  have alt : e = Locality.replace live e.base.digest := isolated g (failures g) b
  obtain ⟨s,id,y,q,u,init,made,hq,_,start,_,named,carry,hu,signed,twice,pair,spec,_,first,second⟩ :=
    End.exchange (Values.lower a busy) (onCore b) x o m
  have setup := keys live e.base.digest Loans.start
  have gen : Carry.generate e Loans.start x = ok (rust_issue.wrap s,q) := by
    rw [alt,setup.1]; exact made
  have sigs := signing g (failures g) b q s (ok o) m short
  have both := verification g (failures g) b id.bytes.to_slice m y.to_slice short
  refine ⟨s,id,y,q,u,init,gen,hq,?_,?_,?_,sigs.1.trans carry,hu,sigs.2.1.trans signed,
    sigs.2.2.trans twice,pair,spec,both.1.trans first,both.2.trans second⟩
  · unfold B; rw [Carry.erase_generate,Loans.erase,gen,bind_ok,bind_ok]
  · unfold B; rw [alt,setup.2.1]; exact start
  · unfold B; rw [alt,setup.2.2]; exact named

end Source.Profile.Offline
#print axioms Source.Profile.Offline.signing
#print axioms Source.Profile.Offline.verification
#print axioms Source.Profile.Offline.unavailable
#print axioms Source.Profile.Offline.candidate
#print axioms Source.Profile.Offline.roundtrip
