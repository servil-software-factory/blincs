import Reuse
open Aeneas Aeneas.Std Result rust_host
open SlincsV2EndToEnd SlincsV2Prob Sample Capped
namespace Source.Optimized
open Desktop

/-- Every slice has a game message, and conversion back is exact too. -/
theorem slice_roundtrip (h64 : System.Platform.numBits = 64) (s : S U8) : mSlice h64 (msg s) = s := by
  apply Slice.ext;simp [mSlice,msg,Function.comp_def]

/-- The downstream inline and direct `from_bytes` bodies agree even when
    initialization is not assumed successful. -/
theorem imports (e : Services) (p : Public) :
    @rust_intake.blincs.params.ensure_init (board e) = @params.ensure_init (host e.base) ∧
    (@rust_intake.blincs.SignetId.from_bytes (board e) p = do
      let i ← @SignetId.from_bytes (host e.base) p
      ok {bytes := i.bytes}) ∧
    (@rust_intake.blincs_verify.SignetId.from_bytes (board e) p = do
      let i ← @blincs_verify.SignetId.from_bytes (Fast.link e.base) p
      ok {bytes := i.bytes}) := by
  refine ⟨rfl,?_,?_⟩
  · simp only [rust_intake.blincs.SignetId.from_bytes,SignetId.from_bytes,Std.bind_assoc,bind_ok];rfl
  · simp only [rust_intake.blincs_verify.SignetId.from_bytes,blincs_verify.SignetId.from_bytes,Std.bind_assoc,bind_ok];rfl

/-- In both cold-start clients the key-size check precedes initialization.
    For a sized key even a wrong-length signature cannot skip initialization. -/
theorem client_prefix (e : Services) (p : S U8) (hp : p.val.length = 48) (m s : S U8) :
    ∃ f g : Unit → Result Bool,
      @rust_intake.host (board e) p m s = Std.bind e.base.init f ∧
      @rust_intake.standalone (board e) p m s = Std.bind e.base.init g := by
  simp only [rust_intake.host,rust_intake.standalone,
    rust_intake.blincs.SignetId.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
    rust_intake.blincs_verify.SignetId.Insts.CoreConvertTryFromShared0SliceU8TryFromSliceError.try_from,
    Wire.read_ok p 48#usize hp,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
    rust_intake.blincs.SignetId.from_bytes,rust_intake.blincs_verify.SignetId.from_bytes,
    rust_intake.blincs.params.ensure_init,Std.bind_assoc]
  exact ⟨_,_,rfl,rfl⟩

theorem client_shortcut (e : Services) (p : S U8) (hp : p.val.length ≠ 48) (m s : S U8) :
    @rust_intake.host (board e) p m s = ok false ∧
    @rust_intake.standalone (board e) p m s = ok false := by
  obtain ⟨a,b⟩ := Wire.rejects e p hp
  unfold Wire.vk at a
  unfold Wire.vk2 at b
  simp only [rust_intake.host,rust_intake.standalone,a,b,bind_ok,and_self]

namespace Loans

/-- In each public key constructor initialization is the very first action.
    In particular this holds without any contract on later calls. -/
theorem first (e : Services) (q : Thread) (x : Block64) (draw : rust_issue.randomness.Randomness) :
    (∃ f, @Signet.from_seed (host e.base) (workers e q) x = Std.bind e.base.init f) ∧
    (∃ f, @rust_issue.Signet.generate (host e.base) (workers e q) draw = Std.bind e.base.init f) := by
  exact ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩

/-- Scratch-returning instrumentation of the *successful draw* branch of
    generate. The following projection includes the actual error-return type,
    the outer initialization, `?` and the precise `from_seed` invocation. -/
def generate (e : Services) (q : Thread) (x : Block64) : Result (rust_issue.Signet × Thread) := do
  @rust_issue.params.ensure_init (host e.base)
  let pair ← boot e q x
  ok (rust_issue.wrap pair.1, pair.2)

theorem erase_generate (e : Services) (q : Thread) (x : Block64) :
    @rust_issue.Signet.generate (host e.base) (workers e q) (ok (.Ok x)) =
      (do let s ← erase (generate e q x);ok (.Ok s)) := by
  simp only [rust_issue.Signet.generate,rust_issue.randomness.Randomness.draw_for_keygen_64,
    core.result.Result.Insts.CoreOpsTry.branch,rust_issue.Signet.from_seed,← erase_boot,
    generate,erase,Std.bind_assoc,bind_ok]

variable {e : Services}

theorem preserve_generate (h : Matches e) (q : Thread) (hq : Live q) (k p : Seed) :
    ∃ s v, generate e q (material k p) = ok (s,v) ∧
      @rust_issue.Signet.generate (host e.base) (workers e q) (ok (.Ok (material k p))) = ok (.Ok s) ∧
      Live v ∧ Represents Blincs.Spec.P k p (rust_issue.unpack s) := by
  obtain ⟨s,v,call,hv,hs⟩ := preserve_boot h q hq k p
  have gen : generate e q (material k p) = ok (rust_issue.wrap s,v) := by
    simp only [generate,rust_issue.params.ensure_init,rust_issue.blake3_servil_core.initialize,
      h.lib.init,bind_ok,call]
  refine ⟨rust_issue.wrap s,v,gen,?_,hv,by rw [issue_roundtrip];exact hs⟩
  simp only [erase_generate,erase,gen,bind_ok]

noncomputable section
/-- Byte replies in the event use the downstream inline accessors. -/
def published (e : Services) (s : Signet) : Review.Transfer.Raw :=
  match done? (do
    let i ← @Signet.id (host e.base) s
    rust_intake.blincs.SignetId.as_bytes {bytes := i.bytes}) with
  | some a => (bytes a).val
  | none => []

def issued (s : Signature) : Review.Transfer.Raw :=
  match done? (rust_intake.blincs.Imprint.as_bytes s) with
  | some a => (bytes a).val
  | none => []

theorem exported (h : Matches e) (s : Signet) (k p : Seed) (hs : Represents Blincs.Spec.P k p s) :
    published e s = Review.Transfer.pk Blincs.Spec.P k p := by
  obtain ⟨i,hid,wire⟩ := Desktop.identifier (B := host e.base) h.lib s
  simp only [published,hid,bind_ok,rust_intake.blincs.SignetId.as_bytes,success]
  rw [wire,hs.root_eq,hs.pub,hs.secret];rfl

theorem emitted (y : Signature) : issued y = (bytes y).val := by
  simp only [issued,rust_intake.blincs.Imprint.as_bytes,success]
end
end Loans
end Source.Optimized
#print axioms Source.Optimized.slice_roundtrip
#print axioms Source.Optimized.imports
#print axioms Source.Optimized.client_prefix
#print axioms Source.Optimized.client_shortcut
#print axioms Source.Optimized.Loans.first
#print axioms Source.Optimized.Loans.erase_generate
#print axioms Source.Optimized.Loans.preserve_generate
#print axioms Source.Optimized.Loans.exported
#print axioms Source.Optimized.Loans.emitted
