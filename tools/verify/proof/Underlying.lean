import Facade
open Aeneas Aeneas.Std Result rust_office
open SlincsV2EndToEnd SlincsV2Prob Sample Capped
namespace Source.Hardware
open throughput Optimized

variable {g : Gears}

theorem Lower.message (h : Lower g) (b : Policy) (p : Key) (x : S U8) :
    (routed g b).base.digest p x = ok (buffer (n := 32#usize) (Blincs.Spec.hash (bytes p) (msg x).val)) := by
  simp only [routed]
  cases b.message p x with
  | none => exact h.cold p x
  | some f => exact (h.each (choice g f x.len)).hash p x

/-- No implementation obligation for any of the published `0.20` wrappers
    is required. `Lower` concerns their callees, on each enabled platform. -/
theorem Lower.matches (h : Lower g) (b : Policy) : Matches (publicAPI g b) := by
  rw [forwarding]
  refine ⟨⟨⟨(h.each .NEON).verifier.base.init,?_,?_,Fast.Concrete.short,?_,?_,?_⟩,?_⟩,
    h.message b,?_,⟨?_,?_,?_,?_⟩⟩
  · intro p x t
    exact (h.each (selected g (b.one p x t))).verifier.base.block p x t
  · intro p x _;exact h.message b p x
  · intro p z ts out
    exact (h.each (selected g (b.many p z.to_slice ts.to_slice out.to_slice))).verifier.base.many p z ts out
  · intro p a x i t d
    exact (h.each (selected g (b.path p a x i t d))).verifier.base.ascend p a x i t d
  · intro p x hx i l t d out
    let a := selected g (b.paths p x 12#usize 11#usize i.to_slice (some l.to_slice) t.to_slice d out.to_slice)
    exact (h.each a).verifier.base.forest p x hx i l t d out
  · intro n p x ts out
    exact (h.each (selected g (b.many p x ts out))).verifier.batch p x ts out
  · intro n p x ts out
    exact (h.each (selected g (b.many p x ts out))).large p x ts out
  · intro p x t out
    exact (h.each (selected g (b.seq32 p x t out))).bulk.seq p x t out
  · intro p t out
    exact (h.each (selected g (b.range p (Std.Array.empty U8).to_slice t out))).bulk.prf p t out
  · intro p x t d s out
    exact (h.each (selected g (b.strided p x t d s out))).bulk.stride p x t d s out
  · intro p x c s out
    exact (h.each (selected g (b.chains p x c s out))).bulk.chains p x c s out

/-- Under the lower-level contract, not a proof of the packed code or machine code.
    The event has the actual decoder clients and the persistent single-thread pool. -/
theorem Lower.euf {U n per : Nat} (h : Lower g) (b : Policy) (client : Loans.Client)
    (h64 : System.Platform.numBits = 64) (coins : FinDist (Player U Msg n per)) (cap : Cap)
    (hu : U ≤ 10^15) (hc : 0 < totalW coins) :
    let d := runs alphabet coins; let T := totalW d; let G := mass d (good cap);let den := denominator cap
    0 < G ∧ mass d (Loans.forges client (publicAPI g b) h64 Loans.start) * G * den ≤
      numerator U cap * T * G + prfs Blincs.Spec.P d * G * den + post Blincs.Spec.P d cap * T * den :=
  Loans.bound client (h.matches b) h64 Loans.start Loans.live_start coins cap hu hc

/-- Key generation and signing commute with byte encoding, including the
    pre-release check, verification through both full kernels and all `id`
    bytes, with the library boundary moved down to its packed workers. -/
theorem Lower.calls (h : Lower g) (b : Policy) (x : Block64) (o : Key) (m : S U8) :
    let e := publicAPI g b
    ∃ (k p : Seed) (s : rust_host.Signet) (id : rust_host.SignetId) (y : Signature),
      x = Desktop.material k p ∧
      @rust_host.Signet.from_seed (host e.base) (signer e fresh) x = ok s ∧
      rust_host.Signet.impl.seed s = ok x ∧ Desktop.Represents Blincs.Spec.P k p s ∧
      @rust_host.Signet.id (host e.base) s = ok id ∧ (bytes id.bytes).val = Blincs.Spec.pk k p ∧
      @rust_host.Signet.imprint (host e.base) (signer e fresh) s (ok o) m = ok y ∧
      (bytes y).val = Blincs.Spec.sig k p (bytes o) (msg m) ∧
      @rust_host.SignetId.verify_bytes (host e.base) id m y = ok (.Ok ()) ∧
      @Source.run (Fast.link e.base) id.bytes m y = ok (.Ok ()) :=
  Optimized.calls (h.matches b) fresh fresh x o m
end Source.Hardware
#print axioms Source.Hardware.Lower.matches
#print axioms Source.Hardware.Lower.euf
#print axioms Source.Hardware.Lower.calls
