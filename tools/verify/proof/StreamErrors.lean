import StreamAccept

/-! End-user failure responses: hit the length bound even if the
    producer ignored a failed update, preserve producer errors, and
    refuse to sign if either half of the replay check disagrees. -/
open Aeneas Aeneas.Std Result rust_streams
namespace Source.Stream

variable {E : Type u} {F : Type v} {cb : Producer F E} {feed : F} {a b : Trace E}
variable [svc : Calls]

theorem drawFailure (cb : Producer F E) (s : Signet) (feed : F) (error : Error) :
    release.Signet.imprint_with cb s (fail error) feed = fail error := by
  simp only [release.Signet.imprint_with,randomness.Randomness.draw,bind_fail]

/-- Includes a producer that returns an error after exceeding the cap.
    In that case the Rust result reports overflow, not the producer error. -/
def Stops (t : Trace E) (error : ImprintError E) : Prop :=
  (2^64 ≤ t.bytes.length ∧ error = .StreamTooLong) ∨
  (t.bytes.length < 2^64 ∧ ∃ e, t.result = .Err e ∧ error = .Producer e)

variable (h : Twice cb feed a b) (s : Signet) {o ks : Key}
  (ready : svc.init = ok ()) (salt : svc.salt (toHost s).sk o = ok ks)
include h ready salt

theorem firstError {e : ImprintError E} (bad : Stops a e) :
    release.Signet.imprint_with cb s (ok o) feed = ok (.Err e) := by
  rw [signing h]
  rcases bad with ⟨long,rfl⟩|⟨room,e,err,rfl⟩
  · simp only [derive,salt,ready,first,collect,not_lt.mpr long,↓reduceIte,bind_ok,proceed]
  · simp only [derive,salt,ready,first,collect,room,err,↓reduceIte,bind_ok,proceed]

variable {r k : Key} (passed : a.result = .Ok ()) (fitsA : a.bytes.length < 2^64)
  (seen : svc.digest ks a.bytes = ok r) (key : svc.message (toHost s).pk r = ok k)
include passed fitsA seen key

theorem secondError {e : ImprintError E} (bad : Stops b e) :
    release.Signet.imprint_with cb s (ok o) feed = ok (.Err e) := by
  rw [signing h]
  simp only [derive,salt,ready,first,second,collect,fitsA,passed,seen,key,↓reduceIte,bind_ok,proceed]
  rcases bad with ⟨long,rfl⟩|⟨room,e,err,rfl⟩
  · simp only [not_lt.mpr long,↓reduceIte,bind_ok]
  · simp only [room,err,↓reduceIte,bind_ok]

/-- Full compare and length check, with no premise about the result
    of final challenge computation, signing or signature verification. -/
theorem changed {d r' : Key} (done : b.result = .Ok ()) (fitsB : b.bytes.length < 2^64)
    (digest : svc.digest k b.bytes = ok d) (again : svc.digest ks b.bytes = ok r')
    (disagree : a.bytes.length ≠ b.bytes.length ∨ r ≠ r') :
    release.Signet.imprint_with cb s (ok o) feed = ok (.Err .StreamChanged) := by
  have mismatch : ¬((word a.bytes.length : U64) = word b.bytes.length ∧ r = r') := by
    rintro ⟨len,e⟩
    have same := congrArg UScalar.val len
    rw [wval fitsA,wval fitsB] at same
    exact disagree.elim (· same) (· e)
  rw [signing h]
  simp only [derive,salt,ready,first,second,collect,fitsA,passed,seen,key,fitsB,done,
    digest,again,↓reduceIte,bind_ok,proceed,mismatch]

end Source.Stream
#print axioms Source.Stream.drawFailure
#print axioms Source.Stream.firstError
#print axioms Source.Stream.secondError
#print axioms Source.Stream.changed
