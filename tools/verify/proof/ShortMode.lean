import Locality

/-! Single-block message dependence. This is a substitution result at
    the existing worker boundary, not a new signing API or key policy. -/
open Aeneas Aeneas.Std Result rust_office
namespace Source.SingleBlock
open Hardware Optimized

/-- The std host uses `TreeHasher::hash`, selecting `on_this_core` for
    these lengths. The standalone verifier instead uses `compress_at`
    on short inputs; its convenience hash is in the other branch. -/
def onCore (b : Policy) : Policy := {b with message := fun _ _ => some true}

def use (g : Gears) (b : Policy) := Hardware.linked g (onCore b)

/-- Arbitrarily change the services used by long messages, including the
    cold endpoint. Do not change initialization, packing or the one-block
    root. No correctness or totality premise on either set of services. -/
@[instance_reducible] def replaceLong (g other : Gears) : Gears := {g with
  cold := other.cold
  chunk := other.chunk
  children := other.children
  parent := other.parent
  serial := other.serial }

@[instance_reducible] def failures (g : Gears) : Gears := {g with
  cold _ _ _ := fail .panic
  chunk _ _ _ _ _ _ := fail .panic
  children _ _ _ _ := fail .panic
  parent _ _ _ _ _ := fail .panic
  serial _ _ _ _ := fail .panic }

/-- At most 64 bytes reach the single-block worker with exactly the
    original input and the eight key words. This bypasses `hash_long`. -/
theorem message (g : Gears) (b : Policy) (p : Key) (z : S U8) (short : z.val.length ≤ 64) :
    (use g b).base.digest p z = g.root z (cv p) 16#u8 := by
  rw [use,unpacking,forwarding]
  simp only [routed,onCore,abi,messageRoute,short,↓reduceIte]

/-- Non-vacuity check for the model with all the general routes removed:
    even a single byte past the boundary makes its raw digest call fail. -/
theorem unavailable (g : Gears) (b : Policy) (p : Key) (z : S U8) (long : 64 < z.val.length) :
    (use (failures g) b).base.digest p z = fail .panic := by
  rw [use,unpacking,forwarding]
  simp only [routed,onCore,abi,messageRoute,not_le.mpr long,↓reduceIte,failures,bind_fail,ite_self]

theorem isolated (g other : Gears) (b : Policy) :
    use (replaceLong g other) b =
      Locality.replace (use g b) (use (replaceLong g other) b).base.digest := by
  simp only [use,unpacking,forwarding]
  rfl'

theorem boot (g other : Gears) (b : Policy) (q : Memory) :
    let e := use g b; let r := use (replaceLong g other) b
    @rust_host.Signet.from_seed (host r.base) (signer r q) =
      @rust_host.Signet.from_seed (host e.base) (signer e q) := by
  intro e r
  unfold r; rw [isolated]; exact Locality.setup _ _ q

/-- Changing even *all* multi-block workers cannot change a signing
    result on a short slice. Quantifies over untrusted workers, arbitrary
    handle and scratch, and a supplied hedge response (including failure). -/
theorem signing (g other : Gears) (b : Policy) (q : Memory) (s : rust_host.Signet)
    (draw : Result Key) (m : S U8) (short : m.val.length ≤ 64) :
    let e := use g b; let r := use (replaceLong g other) b
    @rust_host.Signet.imprint (host r.base) (signer r q) s draw m =
      @rust_host.Signet.imprint (host e.base) (signer e q) s draw m := by
  intro e r
  have same (p : Key) : r.base.digest p m = e.base.digest p m := by
    unfold r e; rw [message _ _ _ _ short,message _ _ _ _ short];rfl
  have eq : r = Locality.replace e r.base.digest := isolated g other b
  conv => lhs; rw [eq]
  exact Locality.sign e _ _ _ _ _ same

theorem hardened_signing (g other : Gears) (b : Policy) (q : Memory) (s : rust_host.Signet)
    (draw : Result Key) (m : S U8) (short : m.val.length ≤ 64) :
    let e := use g b; let r := use (replaceLong g other) b
    @rust_harden.Signet.imprint (Guards.extracted (host r.base) (signer r q)) (hardened s) draw m =
      @rust_harden.Signet.imprint (Guards.extracted (host e.base) (signer e q)) (hardened s) draw m := by
  intro e r
  rw [both_gates,both_gates]; exact signing g other b q s draw m short

theorem verification (g other : Gears) (b : Policy) (c : Loans.Client) (k m s : S U8)
    (short : m.val.length ≤ 64) :
    c.check (use (replaceLong g other) b) k m s = c.check (use g b) k m s := by
  rw [isolated];apply Locality.clients _ _ _ short
  intro p;rw [message _ _ _ _ short,message _ _ _ _ short];rfl

/-- Even with the general services explicitly failing, all candidates,
    including malformed keys and signatures, get the specified verdict
    in the mathematical interpretation of the remaining services. -/
theorem offline_verify (a : Arch) (busy : Bool) (b : Policy) (c : Loans.Client) (k m s : S U8)
    (short : m.val.length ≤ 64) :
    c.check (use (failures (Values.model a busy)) b) k m s =
      ok (Blincs.verify (Blincs.B3.buffer (k.val.map byte)) (Blincs.B3.buffer (m.val.map byte))
        (Blincs.B3.buffer (s.val.map byte))) := by
  exact (verification (Values.model a busy) (failures (Values.model a busy)) b c k m s short).trans
    (Hardware.agreement (Values.lower a busy) (onCore b) c k m s)

end Source.SingleBlock
