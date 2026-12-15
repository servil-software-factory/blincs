import Integrated
open Aeneas Aeneas.Std Result rust_office
open SlincsV2EndToEnd SlincsV2Prob Sample Capped
namespace Source.Hardware
open Optimized

variable {U n per : Nat} {g : Gears}

/-- The behavioral endpoint in the mathematical interpretation of the
    remaining 0.20 functions. No service, worker or memory premises. -/
theorem end_to_end (a : Arch) (busy : Bool) (b : Policy) (x : Block64) (o : Key) (m : S U8) :
    let e := linked (Values.model a busy) b; let B := host e.base; let w := signer e fresh
    let seed := Blincs.B3.buffer (bytes x).val; let coin := Blincs.B3.buffer (bytes o).val
    ∃ (s : rust_host.Signet) (id : rust_host.SignetId) (y : Signature),
      @rust_issue.Signet.generate B w (ok (.Ok x)) = ok (.Ok (rust_issue.wrap s)) ∧
      @rust_host.Signet.from_seed B w x = ok s ∧ rust_host.Signet.impl.seed s = ok x ∧
      @rust_host.Signet.id B s = ok id ∧ @rust_host.Signet.imprint B w s (ok o) m = ok y ∧
      Blincs.keygen (some seed) = some (seed,Blincs.B3.buffer (bytes id.bytes).val) ∧
      Blincs.sign seed (Blincs.B3.buffer (bytes id.bytes).val) (Blincs.B3.buffer (msg m).val) (some coin) =
        some (Blincs.B3.buffer (bytes y).val) ∧
      @rust_host.SignetId.verify_bytes B id m y = ok (.Ok ()) ∧
      @rust_intake.host (board e) id.bytes.to_slice m y.to_slice = ok true ∧
      @rust_intake.standalone (board e) id.bytes.to_slice m y.to_slice = ok true :=
  exchange (Values.lower a busy) b x o m

/-- Either Rust client agrees, on arbitrary byte slices, even rejections.
    No mathematical fixed-size pre-check. -/
theorem agreement (h : Lower g) (b : Policy) (c : Loans.Client) (k m s : S U8) :
    c.check (linked g b) k m s = ok (Blincs.verify (Blincs.B3.buffer (k.val.map byte))
      (Blincs.B3.buffer (m.val.map byte)) (Blincs.B3.buffer (s.val.map byte))) := by
  cases c
  · exact (slices (law h b) k m s).1
  · exact (slices (law h b) k m s).2

theorem same_event (h : Lower g) (b : Policy) (c : Loans.Client) (h64 : System.Platform.numBits = 64)
    (z : Trial U Msg n per) : Loans.forges c (linked g b) h64 Loans.start z ↔ Blincs.Game.forges z :=
  Loans.game c (law h b) h64 Loans.start Loans.live_start z

/-- Source-level reduction with successful scoped borrows, allocation, and
    explicit replies drawn by the capped byte experiment. Neither the 0.20
    native kernels nor a small value of the nine game terms is proved here. -/
theorem mu_euf (h : Lower g) (b : Policy) (c : Loans.Client) (h64 : System.Platform.numBits = 64)
    (coins : FinDist (Player U Msg n per)) (cap : Cap) (hu : U ≤ 10^15) (hc : 0 < totalW coins) :
    let d := runs alphabet coins; let T := totalW d; let G := mass d (good cap);let den := denominator cap
    0 < G ∧ mass d (Loans.forges c (linked g b) h64 Loans.start) * G * den ≤
      numerator U cap * T * G + prfs Blincs.Spec.P d * G * den + post Blincs.Spec.P d cap * T * den :=
  Loans.bound c (law h b) h64 Loans.start Loans.live_start coins cap hu hc

theorem deployment (a : Arch) (busy : Bool) (b : Policy) (c : Loans.Client) (h64 : System.Platform.numBits = 64)
    (coins : FinDist (Player U Msg (U * 10^9) (10^9))) (cap : Cap) (hu : U ≤ 10^15) (hc : 0 < totalW coins) :
    let d := runs alphabet coins; let T := totalW d; let G := mass d (good cap);let den := denominator cap
    0 < G ∧ mass d (Loans.forges c (linked (Values.model a busy) b) h64 Loans.start) * G * den ≤
      numerator U cap * T * G + prfs Blincs.Spec.P d * G * den + post Blincs.Spec.P d cap * T * den :=
  mu_euf (Values.lower a busy) b c h64 coins cap hu hc
end Source.Hardware
#print axioms Source.Hardware.end_to_end
#print axioms Source.Hardware.agreement
#print axioms Source.Hardware.same_event
#print axioms Source.Hardware.mu_euf
#print axioms Source.Hardware.deployment
