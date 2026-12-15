import GateLink

/-! One installation shared by the two new message paths. Both are
    dual-profile *gates*. As with `SafeRelease`, the remaining Rust
    implementations come from the larger dev proof. -/
open Aeneas Aeneas.Std Result rust_office
namespace Source.SingleBlock
open Hardware Optimized GateLink

/-- `compress_at` is pinned to this core in the standalone branch. The
    policy for all bulk calls can still vary. -/
def here (b : Policy) : Policy := {b with one := fun _ _ _ => true}

def stack (g : Gears) (b : Policy) := use g (here b)

@[instance_reducible] def routes (g : Gears) : rust_blockgate.Routes where
  ready := g.ensure
  station := match g.detected with | .NEON => .NEON | .SME2 => .SME2
  root := g.root
  one n m t cv f arch := g.one n m t cv f (match arch with | .NEON => .NEON | .SME2 => .SME2)
  long _ _ := fail .panic

@[instance_reducible] def signingOps (g : Gears) (b : Policy) (q : Memory) :=
  gates (routes g) (host (stack g b).base) (signer (stack g b) q)

@[instance_reducible] def reader (g : Gears) (b : Policy) := standaloneOps (routes g) (Fast.link (stack g b).base)

theorem compression (g : Gears) (b : Policy) (p : Key) (x : S U8) (t : U64) :
    (routes g).one 32#usize x t (cv p) 16#u8 .NEON = (stack g b).base.compress p x t := by
  rw [stack,use,unpacking,forwarding]; rfl

theorem release_sign (g : Gears) (b : Policy) (q : Memory) (s : rust_host.Signet)
    (draw : Result Key) (m : S U8) (h : m.val.length ≤ 64) :
    let e := stack g b
    @rust_barrier.Signet.imprint (signingOps g b q) (Guards.wrap s) draw m =
      @rust_host.Signet.imprint (host e.base) (signer e q) s draw m := by
  intro e
  exact same_signer (routes g) (host e.base) (signer e q) s draw m h rfl
    (fun p => (message g (here b) p m h).symm)

theorem release_verify (g : Gears) (b : Policy) (k : Public) (m : S U8) (s : Signature)
    (h : m.val.length ≤ 64) :
    @rust_quick.release.SignetId.verify (reader g b) ⟨k⟩ m s =
      @blincs_verify.SignetId.verify (Fast.link (stack g b).base) ⟨k⟩ m s :=
  same_verifier (routes g) (Fast.link (stack g b).base) ⟨k⟩ m s h (compression g b)

/-- In the value model both ways of hashing a short message are exactly
    one compression. This discharges their agreement, not merely the
    compatibility of two postulated primitive interfaces. -/
theorem same_block (a : Arch) (busy : Bool) (b : Policy) (p : Key) (m : S U8) (h : m.val.length ≤ 64) :
    let g := failures (Values.model a busy)
    let o := hostOps (routes g) (host (stack g b).base)
    let reply := ok (buffer (n := 32#usize) (raw (bytes p) (msg m).val))
    @rust_short_host.content.hash_message_slice o p m = reply ∧
      QuickRoute.one (reader g b) p m 0#u64 = reply := by
  intro g o reply
  constructor
  · have first : @rust_short_host.content.hash_message_slice o p m =
        @rust_host.content.hash_message_slice (host (stack g b).base) p m := by
      rw [SliceCalls.digest _ _ _ h,Locality.entire]
      change Std.bind g.ensure (fun _ => g.root m (cv p) 16#u8) =
        Std.bind g.ensure (fun _ => (use g (here b)).base.digest p m)
      simp only [message _ _ _ _ h]
    exact first.trans (raw_message a busy g (here b) p m h)
  · have le : (msg m).val.length ≤ 64 := by simp [msg,h]
    have call := ((Values.lower a busy).each .NEON).verifier.base.block p m 0#u64 h (by simp)
    refine call.trans ?_
    change ok (buffer (n := 32#usize) (Blincs.Spec.xof (bytes p) (msg m).val 0)) = _
    unfold reply
    rw [← Fast.Concrete.short _ _ le,raw_compatible _ _ le]

/-- Release standalone entry point, with dev workers. Exact success
    *or rejection* on every typed candidate, even offline. -/
theorem candidate (a : Arch) (busy : Bool) (b : Policy) (k : Public) (m : S U8) (s : Signature)
    (h : m.val.length ≤ 64) :
    let g := failures (Values.model a busy)
    let pass := Blincs.verify (Blincs.B3.buffer (bytes k).val) (Blincs.B3.buffer (msg m).val)
      (Blincs.B3.buffer (bytes s).val)
    @rust_quick.release.SignetId.verify (reader g b) ⟨k⟩ m s = ok (if pass then .Ok () else .Err ()) := by
  intro g pass
  rw [release_verify _ _ _ _ _ h]
  let live := stack (Values.model a busy) b
  have eq : Fast.link (stack g b).base = {Fast.link live.base with hash := (stack g b).base.digest} := by
    have alt : stack g b = Locality.replace live (stack g b).base.digest := isolated _ g (here b)
    conv => lhs; rw [alt]
    exact Locality.small_backend _ _
  rw [eq,Locality.standalone _ _ _ _ _ h]
  have z := (law (Values.lower a busy) (onCore (here b))).verifier
  have out := Fast.Concrete.fixed z k m s
  simp only [Source.run,blincs_verify.SignetId.from_bytes,blincs_verify.blake3_servil_core.initialize,
    z.hash.init,bind_ok,bind_tc_ok] at out
  exact out

/-- Both composed release barriers produce the specified signature on
    short messages; both decoders and the composed release entry point
    accept it. No `Lower` premise on the installation with long workers
    missing. The seed and hedge are supplied, not generated here. -/
theorem roundtrip (a : Arch) (busy : Bool) (b : Policy) (seed : Block64) (o : Key)
    (m : S U8) (h : m.val.length ≤ 64) :
    let g := failures (Values.model a busy)
    let e := stack g b; let B := host e.base; let w := signer e fresh
    let x := Blincs.B3.buffer (bytes seed).val; let coin := Blincs.B3.buffer (bytes o).val
    ∃ (s : rust_host.Signet) (id : rust_host.SignetId) (y : Signature),
      @rust_host.Signet.from_seed B w seed = ok s ∧ @rust_host.Signet.id B s = ok id ∧
      @rust_host.Signet.imprint B w s (ok o) m = ok y ∧
      @rust_barrier.Signet.imprint (signingOps g b fresh) (Guards.wrap s) (ok o) m = ok y ∧
      @rust_harden.Signet.imprint (signingOps g b fresh) (hardened s) (ok o) m = ok y ∧
      Blincs.keygen (some x) = some (x,Blincs.B3.buffer (bytes id.bytes).val) ∧
      Blincs.sign x (Blincs.B3.buffer (bytes id.bytes).val) (Blincs.B3.buffer (msg m).val) (some coin) =
        some (Blincs.B3.buffer (bytes y).val) ∧
      @rust_intake.host (board e) id.bytes.to_slice m y.to_slice = ok true ∧
      @rust_intake.standalone (board e) id.bytes.to_slice m y.to_slice = ok true ∧
      @rust_quick.release.SignetId.verify (reader g b) ⟨id.bytes⟩ m y = ok (.Ok ()) := by
  intro g e B w x coin
  obtain ⟨s,id,y,booted,named,signed,_,keys,spec,main,other⟩ :=
    offline_roundtrip (Values.model a busy) (Values.lower a busy) (here b) seed o m h
  have returned := (release_sign g b fresh s (ok o) m h).trans signed
  have pass : Blincs.verify (Blincs.B3.buffer (bytes id.bytes).val) (Blincs.B3.buffer (msg m).val)
      (Blincs.B3.buffer (bytes y).val) = true := by
    have test := offline_verify a busy (here b) .standalone id.bytes.to_slice m y.to_slice h
    simpa only [Std.Array.val_to_slice,bytes_val,msg] using ok_injective (test.symm.trans other)
  refine ⟨s,id,y,booted,named,signed,returned,?_,keys,spec,main,other,?_⟩
  · exact (@Hardening.public_result (signingOps g b fresh) (hardened s) (ok o) m).trans returned
  · have out := candidate a busy b id.bytes m y h
    simp only [pass,ite_true] at out
    exact out

end Source.SingleBlock
#print axioms Source.SingleBlock.same_block
#print axioms Source.SingleBlock.candidate
#print axioms Source.SingleBlock.roundtrip
