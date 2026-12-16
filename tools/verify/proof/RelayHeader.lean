import RelayRun

/-! Equality of the **first 32** signature bytes with the independent
    specification. The rest is not claimed canonical. -/
open Aeneas Aeneas.Std Result rust_restore
open SlincsV2EndToEnd SlincsV2S1 SlincsV2Prob Sample Capped
namespace Source.Compact.Bare
open Profile Optimized

set_option maxRecDepth 19000
set_option maxHeartbeats 1800000

private theorem head (z : Sig128 (Bytes 16) (Bytes 32)) :
    (concreteEncSig z).take 32 = z.rand.val := by
  simp only [concreteEncSig,List.append_assoc,List.take_left' z.rand.property]

private theorem expected (k p o : Seed) (m : Msg) :
    (Blincs.Spec.sig k p o m).take 32 =
      (Blincs.Spec.P.prfMsg (Blincs.Spec.P.prfSkPrf k p) o m).val := by
  unfold Blincs.Spec.sig Review.Transfer.sig
  rw [head]; rfl

variable {e : Services}

theorem loadedKey (h : Matches e) (seed : Block64) (id : SignetId) (s : Handle)
    (load : @release.compact.CompactSignet.try_from_seed_and_id (Rapid.install e.base) seed id = ok (.Ok s)) :
    identifier s.pk.p s.pk.root = id.bytes ∧ s.pk.p = publicPart seed ∧
    bytes s.sk.sk_prf = Blincs.Spec.P.prfSkPrf (bytes (privatePart seed)) (bytes (publicPart seed)) := by
  obtain ⟨_,key,f,call,rfl⟩ := (@loaded (Rapid.install e.base) seed id s).mp load
  have loc := Addresses.simple.2.2.2
  have block := (Rapid.lib h).block (privatePart seed) (publicPart seed).to_slice (word tSkPrf)
    (by simp) (by rw [loc.2.1];exact loc.2.2.2)
  rw [loc.2.1,Std.Array.val_to_slice] at block
  unfold derived at call
  have actual := ok_injective (call.symm.trans block)
  refine ⟨?_,rfl,?_⟩
  · change identifier (publicPart seed) (vk1 id.bytes) = _
    rw [key,join]
  · change bytes f = _
    rw [actual,bytes_buffer]; rfl

/-- The lower value laws already suffice to prove that derivation
    returns for every supplied key, hedge and message slice. -/
theorem values (h : Matches e) (s : Handle) (o : Key) (m : S U8) :
    let r := Blincs.Spec.P.prfMsg (bytes s.sk.sk_prf) (bytes o) (msg m)
    @rust_relay.release.content.derive_r_x_from_slice (Rapid.install e.base)
      ⟨s.sk.sk_seed,s.sk.sk_prf⟩ ⟨s.pk.p,s.pk.root⟩ o m =
      ok (buffer (n := 32#usize) r,Desktop.digest Blincs.Spec.xof Blincs.Spec.hash (bytes s.pk.p) r (msg m)) := by
  rw [(@derive (Rapid.install e.base)).2]
  exact (@Signing.derive (Rapid.install e.base) _ _ o m).ret
    (Desktop.derive (B := Rapid.install e.base) (Rapid.lib h) _ _ o m)

/-- Identify the salt and cache challenge for this exact signed
    message, even if the stored root is not the one the seed generates. -/
theorem bound (h : Matches e) (io : rust_mesh.Operations) (sub : Segment) {F : Type} (d : Reader F)
    (read : F) (seed : Block64) (id : SignetId) (s : Handle) (o : Key) (m : S U8) (start y : Signature) :
    let B := Rapid.install e.base; let w := workers B io sub
    let k := bytes (privatePart seed); let p := bytes (publicPart seed)
    let r := Blincs.Spec.P.prfMsg (Blincs.Spec.P.prfSkPrf k p) (bytes o) (msg m)
    @release.compact.CompactSignet.try_from_seed_and_id B seed id = ok (.Ok s) →
    @release.compact.CompactSignet.imprint_into B w F d s o m read start = ok y →
      (bytes y).val.take 32 = (Blincs.Spec.sig k p (bytes o) (msg m)).take 32 ∧
      @Auth B w s (d.call read) (Desktop.digest Blincs.Spec.xof Blincs.Spec.hash p r (msg m)) y := by
  intro B w k p r load run
  obtain ⟨_,pub,prf⟩ := loadedKey h seed id s load
  obtain ⟨x,der,_,receipt⟩ := issued B io sub d read s o m start y run
  have fields := ok_injective (der.symm.trans (values h s o m))
  rw [prf,pub,Prod.mk.injEq] at fields
  refine ⟨?_,fields.2 ▸ receipt⟩
  rw [expected,show (bytes y).val.take 32 = (bytes (salt32 y)).val by simp [salt32,List.map_take],
    fields.1,bytes_buffer]
end Source.Compact.Bare
#print axioms Source.Compact.Bare.loadedKey
#print axioms Source.Compact.Bare.values
#print axioms Source.Compact.Bare.bound
