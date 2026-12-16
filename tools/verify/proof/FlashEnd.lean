import FlashStable
import RestoreHost

/-! Put the cache checks at the public slice entry, including a restored
    signer. Specialize the two-reader result to the release hash interface.
    These theorems do not assume correctness of any compact signing worker. -/
open Aeneas Aeneas.Std Result rust_restore SlincsV2S1 SlincsV2Prob.Sample SlincsV2Prob.Capped
namespace Source.Compact

section
variable [lib : blincs_verify.Engine] [ops : Workers] {F : Type} (d : Reader F) (read : F)

/-- Verification accepted these exact bytes, under this stored identity
    and the digest returned for this hedge and message. C1 through C3 hold
    for that very same digest. -/
theorem receipt (s : Handle) (hedge : Key) (msg : S U8) (start y : Signature)
    (run : release.compact.CompactSignet.imprint_into d s hedge msg read start = ok y) :
    ∃ r x, ops.derive s.sk s.pk hedge msg = ok (r,x) ∧
      ops.verify ⟨s.pk.p⟩ s.pk.root x y = ok true ∧ Auth s (d.call read) x y := by
  obtain ⟨r,x,der,one,pass⟩ := (imprint d read ..).mp run
  exact ⟨r,x,der,pass,checks d s r x read start y one⟩

/-- Either extraction profile, including a caller-provided identifier.
    The comparison is only on its prefix; it is the later cache guards
    and final verification which actually use the supplied root. -/
theorem restored (seed : Block64) (id : SignetId) (s : Handle) (hedge : Key) (msg : S U8)
    (start y : Signature)
    (load : compact.CompactSignet.try_from_seed_and_id seed id = ok (.Ok s) ∨
      release.compact.CompactSignet.try_from_seed_and_id seed id = ok (.Ok s))
    (run : compact.CompactSignet.imprint_into d s hedge msg read start = ok y ∨
      release.compact.CompactSignet.imprint_into d s hedge msg read start = ok y) :
    publicPart seed = vk0 id.bytes ∧ s.pk.root = vk1 id.bytes ∧
    ∃ r x, ops.derive s.sk s.pk hedge msg = ok (r,x) ∧
      ops.verify ⟨vk0 id.bytes⟩ (vk1 id.bytes) x y = ok true ∧ Auth s (d.call read) x y := by
  rw [(profiles seed id s).1,or_self] at load
  have pk := (roundtrip seed id s load).2.2.2.2
  obtain ⟨_,prefix_ok,_⟩ := (loaded ..).mp load
  have returned := run.elim (preserve d s hedge msg read start).ret (fun h => h)
  obtain ⟨r,x,der,pass,auth⟩ := receipt d read s hedge msg start y returned
  rw [pk.1,pk.2,prefix_ok] at pass
  exact ⟨prefix_ok,pk.2,r,x,der,pass,auth⟩
end

def SameParent (H : Short) (p : Key) : Prop :=
  ∃ (h j : Nat) (l r : Seed), 7 < h ∧ h ≤ 14 ∧ j < 2^(14-h) ∧ l ≠ r ∧
    trunc H (bytes p) l.val (tHtNode 2 0 h j) = trunc H (bytes p) r.val (tHtNode 2 0 h j)

private theorem parent {B : blincs_verify.Engine} {H : Short} {D : Long} (law : HashLaw B H D)
    (p : Key) (h : @Collision B p) : SameParent H p := by
  obtain ⟨k,j,l,r,x,y,above,below,slot,diff,a,b,same⟩ := h
  have jk : j < 2^14 := lt_of_lt_of_le slot (Nat.pow_le_pow_right (by decide) (by omega))
  have hw : (word k : U8).val = k := wval (by change k < 2^8;omega)
  have jw : (word j : U16).val = j := wval (by change j < 2^16;omega)
  have atNode := Addresses.ht 2#u8 0#u32 (word k) (word j) (by simp) (by simp)
    (by rw [hw]; omega) (by rwa [jw])
  rw [hw,jw,valLit,valLit] at atNode
  have image (u : Key) := law.block p u.to_slice (word (tHtNode 2 0 k j))
    (by simp) (by rw [atNode.2.1];exact atNode.2.2.2)
  rw [image,atNode.2.1] at a b
  cases ok_injective a
  cases ok_injective b
  have equal := congrArg bytes same
  simp only [low_eq,bytes_buffer,Std.Array.val_to_slice] at equal
  exact ⟨k,j,bytes l,bytes r,above,below,slot,fun eq => diff (bytes_inj.mp eq),equal⟩

open Profile in
/-- With the lower service contract, different normal returns would
    give distinct 32-byte inputs and an equal *truncated* output for the
    specified keyed BLAKE3 operation at the same valid address. -/
theorem linked {g : rust_office.Gears} (lower : Hardware.Lower g) (policy : Hardware.Policy)
    [ops : Workers] {F G : Type} (d : Reader F) (a : F) (e : Reader G) (b : G)
    (s : Handle) (o : Key) (m : S U8) (start y z : Signature) :
    let B := Rapid.install (Office.linked g policy).base
    @release.compact.CompactSignet.imprint_into B ops F d s o m a start = ok y →
    @release.compact.CompactSignet.imprint_into B ops G e s o m b start = ok z →
    y = z ∨ SameParent Blincs.Spec.xof s.pk.p := by
  intro B left right
  have lib := Rapid.lib (Office.law lower policy)
  exact (@stable B ops F G d a e b s o m start y z left right).imp_right (parent lib.toHashLaw _)

end Source.Compact
#print axioms Source.Compact.receipt
#print axioms Source.Compact.restored
#print axioms Source.Compact.linked
