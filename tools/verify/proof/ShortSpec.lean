import ShortMode

/-! The general BLINCS byte specification still describes a short call
    when none of the long-message services is available. -/
open Aeneas Aeneas.Std Result rust_office SlincsV2Prob.Sample
namespace Source.SingleBlock
open Hardware Optimized

/-- A single compression with the real (unpadded) byte count, counter
    zero and KEYED_HASH | CHUNK_START | CHUNK_END | ROOT. -/
def raw (k : Seed) (m : List UInt8) : Seed :=
  let b := Blincs.B3.buffer m
  Blincs.Wire.seed (Blincs.B3.compress (Blincs.Wire.readSeed k) (Blincs.B3.blockAt b 0)
    (0 : Nat).toUInt64 b.size.toUInt32 27)

theorem raw_compatible (k : Seed) (m : List UInt8) (short : m.length ≤ 64) :
    Blincs.Spec.hash k m = raw k m := by
  have one (key : Blincs.B3.CV) :
      Blincs.Spec.xof (Blincs.Wire.seed key) m 0 = raw (Blincs.Wire.seed key) m := by
    have e := Blincs.B3.short_eq key (Blincs.B3.buffer m) 0 (by simp [short])
    unfold raw
    rw [Blincs.Wire.readSeed_seed]
    apply Subtype.ext
    simp only [Blincs.Spec.xof,Blincs.Wire.seed]
    rw [e]
  rw [Fast.Concrete.short _ _ short]
  simpa only [Blincs.Wire.seed_readSeed] using one (Blincs.Wire.readSeed k)

/-- Both host raw calls can be reduced to counter zero including lengths
    zero and 64. Nothing is required of the alternative general workers. -/
theorem raw_message (a : Arch) (busy : Bool) (other : Gears) (b : Policy)
    (p : Key) (m : S U8) (short : m.val.length ≤ 64) :
    let e := use (replaceLong (Values.model a busy) other) b
    @rust_host.content.hash_message_slice (host e.base) p m =
      ok (buffer (n := 32#usize) (raw (bytes p) (msg m).val)) := by
  intro e
  rw [Locality.entire]
  change Std.bind (ok ()) (fun _ => e.base.digest p m) = _
  rw [bind_ok];unfold e;rw [message _ _ _ _ short]
  change concrete.base.digest (key (cv p)) m = _
  rw [key_cv,matchesConcrete.hash,raw_compatible _ _ (by simp [msg,short])]

/-- Given a 64-byte seed and hedge reply (not the OS generator), the
    same signature is returned by both gates and accepted by both
    clients, even with all long-message workers unavailable. -/
theorem offline_roundtrip (g : Gears) (good : Lower g) (b : Policy) (seed : Block64)
    (o : Key) (m : S U8) (short : m.val.length ≤ 64) :
    let e := use (failures g) b
    let B := host e.base; let w := signer e fresh
    let keyBytes := Blincs.B3.buffer (bytes seed).val; let coin := Blincs.B3.buffer (bytes o).val
    ∃ (s : rust_host.Signet) (id : rust_host.SignetId) (y : Signature),
      @rust_host.Signet.from_seed B w seed = ok s ∧ @rust_host.Signet.id B s = ok id ∧
      @rust_host.Signet.imprint B w s (ok o) m = ok y ∧
      @rust_harden.Signet.imprint (Guards.extracted B w) (hardened s) (ok o) m = ok y ∧
      Blincs.keygen (some keyBytes) = some (keyBytes,Blincs.B3.buffer (bytes id.bytes).val) ∧
      Blincs.sign keyBytes (Blincs.B3.buffer (bytes id.bytes).val) (Blincs.B3.buffer (msg m).val) (some coin) =
        some (Blincs.B3.buffer (bytes y).val) ∧
      @rust_intake.host (board e) id.bytes.to_slice m y.to_slice = ok true ∧
      @rust_intake.standalone (board e) id.bytes.to_slice m y.to_slice = ok true := by
  intro e B w keyBytes coin
  let e0 := use g b
  have booted : @rust_host.Signet.from_seed B w =
      @rust_host.Signet.from_seed (host e0.base) (signer e0 fresh) := boot g (failures g) b fresh
  have same (s : rust_host.Signet) : @rust_host.Signet.imprint B w s (ok o) m =
      @rust_host.Signet.imprint (host e0.base) (signer e0 fresh) s (ok o) m :=
    signing g (failures g) b fresh s (ok o) m short
  have check (c : Loans.Client) (k s : S U8) : c.check e k m s = c.check e0 k m s :=
    verification g (failures g) b c k m s short
  have id_local (e : Services) (d : Locality.Digest) :
      @rust_host.Signet.id (host (Locality.replace e d).base) = @rust_host.Signet.id (host e.base) := by
    have h : host (Locality.replace e d).base = {host e.base with hash := d} := Locality.host_backend e.base d
    rw [h];rfl'
  have identEq : @rust_host.Signet.id B = @rust_host.Signet.id (host e0.base) := by
    have h : e = Locality.replace e0 e.base.digest := isolated g (failures g) b
    unfold B; rw [h]; exact id_local e0 _
  obtain ⟨s,id,y,_,started,_,ident,signed,keys,spec,_,one,two⟩ :=
    Hardware.exchange good (onCore b) seed o m
  refine ⟨s,id,y,?_,?_,?_,?_,keys,spec,?_,?_⟩
  · rw [booted]; exact started
  · rw [identEq]; exact ident
  · rw [same]; exact signed
  · rw [both_gates,same]; exact signed
  · exact (check .root id.bytes.to_slice y.to_slice).trans one
  · exact (check .standalone id.bytes.to_slice y.to_slice).trans two

end Source.SingleBlock
