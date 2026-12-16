import RelayEnd

/-! Sending from the host does not require *any* successful compact
    signing call. A second implementation of the lower interface can
    reconstruct the signer fields and consume the very same packet. -/
open Aeneas Aeneas.Std Result rust_restore SlincsV2S1
namespace Source.Compact.Bare
open Profile Optimized

/-- There is a conforming receiver model. Universal portability cannot
    hold vacuously for an invalid signature. -/
theorem portable_iff (k : Public) (m : S U8) (y : Signature) :
    Portable k m y ↔ Wire.answer (bytes k).val (msg m) (bytes y).val = true := by
  refine ⟨?_,deliver k m y⟩
  intro passes
  have model := Hardware.Values.lower .NEON false
  have test := (passes _ model localOnly).1
  rw [receives model] at test
  split at test
  · assumption
  · cases ok_injective test

/-- Different conforming initialization and compression services recover
    the same fields, or both return the same mismatch. Neither checks that
    the supplied root belongs to the seed. -/
theorem sameLoad {a b : Services} (ha : Matches a) (hb : Matches b) (x : Block64) (id : SignetId) :
    @release.compact.CompactSignet.try_from_seed_and_id (Rapid.install a.base) x id =
      @release.compact.CompactSignet.try_from_seed_and_id (Rapid.install b.base) x id := by
  have atKey := Addresses.simple.2.2.2
  have size : (publicPart x).to_slice.val.length ≤ 64 := by simp
  have left := (Rapid.lib ha).block (privatePart x) (publicPart x).to_slice (word tSkPrf)
    size (by rw [atKey.2.1];exact atKey.2.2.2)
  have right := (Rapid.lib hb).block (privatePart x) (publicPart x).to_slice (word tSkPrf)
    size (by rw [atKey.2.1];exact atKey.2.2.2)
  have same : @derived (Rapid.install a.base) x = @derived (Rapid.install b.base) x := left.trans right.symm
  rw [@install (Rapid.install a.base),@install (Rapid.install b.base),
    (Rapid.lib ha).init,(Rapid.lib hb).init,same]

/-- For *every* fixed seed, hedge and message under the lower contracts,
    obtain the host output, accept it at any conforming receiver and load
    the saved pair on any conforming compact signer. No requirement that
    the compact device signed before it could receive. -/
theorem hostPacket {g : rust_office.Gears} (h : Hardware.Lower g) (policy : Hardware.Policy)
    (x : Block64) (o : Key) (m : S U8) :
    let e := Office.linked g policy; let B := Rapid.install e.base
    ∃ (s : rust_host.Signet) (id : rust_host.SignetId) (y : Signature) (q : Loans.Thread),
      @rust_host.release.Signet.from_seed B (Carry.workers e Loans.start) x = ok s ∧
      @rust_host.release.Signet.id B s = ok id ∧
      Carry.generate e Loans.start x = ok (rust_issue.wrap s,q) ∧ Loans.Live q ∧
      @rust_host.release.Signet.imprint B (Carry.workers e q) s (ok o) m = ok y ∧ Portable id.bytes m y ∧
      ∀ (other : rust_office.Gears), Hardware.Lower other →
        @release.compact.CompactSignet.try_from_seed_and_id (service other) x ⟨id.bytes⟩ = ok (.Ok (withoutCache s)) ∧
        @release.compact.CompactSignet.id (service other) (withoutCache s) = ok ⟨id.bytes⟩ := by
  intro e B
  obtain ⟨s,id,y,q,_,_,boot,live,_,made,_,published,_,_,out,_,_,_,_,pass,_⟩ := End.exchange h policy x o m
  have law := Office.law h policy
  have clients := (Intake.agreement law id.bytes.to_slice m y.to_slice).1
  rw [pass] at clients
  have yes := (ok_injective clients).symm
  simp only [Std.Array.val_to_slice] at yes
  refine ⟨s,id,y,q,made,published,boot,live,out,deliver _ _ _ yes,?_⟩
  intro other receiver
  have load := @from_host B (Carry.workers e Loans.start) x s id made published
  rw [sameLoad law (Office.law receiver localOnly)] at load
  exact ⟨load,(@roundtrip (service other) x ⟨id.bytes⟩ (withoutCache s) load).2.2.1⟩
end Source.Compact.Bare
#print axioms Source.Compact.Bare.portable_iff
#print axioms Source.Compact.Bare.sameLoad
#print axioms Source.Compact.Bare.hostPacket
