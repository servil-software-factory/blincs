import StreamBridge
import ProfileEnd
import ProfileChecks

/-! Stream-visible guarantees at the same release workers as the byte API.
    The incremental hasher has independent, explicit value semantics. No
    assumption on the result of an imprint or verification operation. -/
open Aeneas Aeneas.Std Result rust_streams
namespace Source.Stream
open Optimized
open Optimized.Loans (Thread Live)

set_option maxRecDepth 17000
set_option maxHeartbeats 1700000

/-- Only legal byte histories require a digest. This is a contract for
    the core incremental hash, not an extraction of its implementation. -/
def Keyed (d : rust_streams.Digest) : Prop :=
  ∀ k xs, xs.length < 2^64 → d k xs = ok (buffer (n := 32#usize) (Blincs.Spec.hash (bytes k) (xs.map byte)))

theorem possibleDigest : ∃ d, Keyed d :=
  ⟨fun k xs => ok (buffer (Blincs.Spec.hash (bytes k) (xs.map byte))), fun _ _ _ => rfl⟩

@[instance_reducible] def services (e : Services) (q : Thread) (d : rust_streams.Digest) :=
  link (Profile.Rapid.install e.base) (Profile.Carry.workers e q) d

variable {E : Type u} {F : Type v}

noncomputable def issue (e : Services) (q : Thread) (d : rust_streams.Digest) (cb : Producer F E)
    (s : rust_host.Signet) (o : Key) (feed : F) : Result (Decision E Signature) :=
  @release.Signet.imprint_with (services e q d) E F cb (wrap s) (ok o) feed

noncomputable def inspect (e : Services) (q : Thread) (d : rust_streams.Digest) (cb : Reader F E)
    (id : rust_host.SignetId) (y : Signature) (feed : F) : Result (Verdict E) :=
  @release.SignetId.verify_with (services e q d) E F cb ⟨id.bytes⟩ y feed

variable {e : Services} {d : rust_streams.Digest} {cb : Producer F E} {feed : F} {a b : Trace E}

private theorem agree (h : Matches e) (exactD : Keyed d) (m : Piece) (k : Key) :
    d k m.val = (Profile.Rapid.install e.base).hash k m := by
  rw [exactD k m.val (ubnd m.len),(Profile.Rapid.lib h).all]; rfl

/-- Same concatenation, possibly three different partitions: the actual
    release seed constructor, signer's streamed API, and stream verifier
    return the specified bytes and verify successfully. -/
theorem exchange {g : rust_office.Gears} (lower : Hardware.Lower g) (policy : Hardware.Policy)
    (exactD : Keyed d) (seed : Block64) (o : Key) (m : Piece)
    (sent : Twice cb feed a b) (left : Complete a m) (right : Complete b m)
    {G : Type w} {R : Type z} {read : G} {reader : Reader G R} {t : Trace R}
    (seen : Once reader read t) (received : Complete t m) :
    let env := Profile.Office.linked g policy; let B := Profile.Rapid.install env.base
    ∃ (s : rust_host.Signet) (id : rust_host.SignetId) (y : Signature) (q : Thread),
      Profile.Memory.prepare = ok (Loans.pool Loans.start) ∧
      Profile.Carry.generate env Loans.start seed = ok (rust_issue.wrap s,q) ∧
      @rust_host.release.Signet.from_seed B (Profile.Carry.workers env Loans.start) seed = ok s ∧
      @rust_host.release.Signet.id B s = ok id ∧ Live q ∧
      issue env q d cb s o feed = ok (.Ok y) ∧ inspect env q d reader id y read = ok (.Ok ()) ∧
      Blincs.sign (Blincs.B3.buffer (bytes seed).val) (Blincs.B3.buffer (bytes id.bytes).val)
        (Blincs.B3.buffer (msg m).val) (some (Blincs.B3.buffer (bytes o).val)) =
          some (Blincs.B3.buffer (bytes y).val) := by
  intro env B
  have h := Profile.Office.law lower policy
  obtain ⟨s,id,y,q,u,init,generated,live,_,boot,_,pub,_,_,sign,_,_,spec,valid,_⟩ := Profile.End.exchange lower policy seed o m
  refine ⟨s,id,y,q,init,generated,boot,pub,live,?_,?_,spec⟩
  · exact (stable B (Profile.Carry.workers env q) d sent s m (ok o) y left right (agree h exactD m)).mpr sign
  · exact (sameVerdict B (Profile.Carry.workers env q) d seen id m y received (agree h exactD m)).trans
      (by rw [valid,bind_ok]; rfl)

/-- Complete feeds: both acceptance and rejection for *any* typed key
    and signature, not just ones returned together by the signer. -/
theorem decision (h : Matches e) (q : Thread) (exactD : Keyed d) (id : rust_host.SignetId) (sig : Signature)
    {r : Reader F E} {t : Trace E} (seen : Once r feed t) (m : Piece) (done : Complete t m) :
    let valid := Blincs.verify (Blincs.B3.buffer (bytes id.bytes).val) (Blincs.B3.buffer (msg m).val)
      (Blincs.B3.buffer (bytes sig).val)
    inspect e q d r id sig feed = ok (if valid then .Ok () else .Err .InvalidImprint) := by
  intro valid
  unfold inspect services
  rw [sameVerdict _ _ _ seen id m sig done (agree h exactD m),Profile.Host.decision h,bind_ok]
  unfold valid; split <;> rfl

/-- Every finite observation, including a producer that reports an
    error after exceeding the `u64` byte cap. The verdict is on all the
    bytes, not just the chunks accepted before overflow. -/
theorem everyReply (h : Matches e) (q : Thread) (exactD : Keyed d) (h64 : System.Platform.numBits = 64)
    (id : rust_host.SignetId) (sig : Signature) {r : Reader F E} {t : Trace E} (seen : Once r feed t) :
    inspect e q d r id sig feed = ok (
      if t.bytes.length < 2^64 then
        match t.result with
        | .Err err => .Err (.Producer err)
        | .Ok _ => if Blincs.verify (Blincs.B3.buffer (bytes id.bytes).val) (Blincs.B3.buffer (t.bytes.map byte))
            (Blincs.B3.buffer (bytes sig).val) then .Ok () else .Err .InvalidImprint
      else .Err .StreamTooLong) := by
  have split : rust_host.release.SignetId.split id = ok (vk0 id.bytes,vk1 id.bytes) := by
    have same : @rust_host.release.SignetId.split = @rust_host.SignetId.split := by rfl'
    rw [same,Desktop.split]
  have tag := Profile.Host.kmsg.ret Desktop.km
  have block := (Profile.Rapid.lib h).block (vk0 id.bytes) (salt32 sig).to_slice _ (by simp)
    (by rw [Addresses.simple.1.2.1]; exact Addresses.simple.1.2.2.2)
  by_cases room : t.bytes.length < 2^64
  · cases outcome : t.result with
    | Ok u =>
      cases u
      let m : Piece := .from t.bytes (by rw [Usize.max_def,Usize.numBits_eq,h64]; omega)
      rw [ite_eq_left room,decision h q exactD id sig seen m ⟨outcome,(Slice.from_val ..).symm⟩]
      simp only [msg,m,Slice.from_val]
    | Err err =>
      unfold inspect; rw [verify (svc := services e q d) seen]
      simp +instances only [verdict,services,link,split,tag,bind_ok,uncurry_apply_pair,block,
        (Profile.Rapid.lib h).init,first,collect,room,↓reduceIte,outcome]
  · unfold inspect; rw [verify (svc := services e q d) seen]
    simp +instances only [verdict,services,link,split,tag,bind_ok,uncurry_apply_pair,block,
      (Profile.Rapid.lib h).init,first,collect,room,↓reduceIte]

/-- Even if the streams differed but collided, success means the exact
    specified signature on the *second* observation. The constructed slice
    here is a mathematical witness, not a runtime allocation. -/
theorem secondBytes (h : Matches e) (q : Thread) (live : Live q) (exactD : Keyed d)
    (h64 : System.Platform.numBits = 64) (s : rust_host.Signet) (rep : Desktop.Bound Blincs.Spec.P s)
    (o : Key) (y : Signature) (seen : Twice cb feed a b) (issued : issue e q d cb s o feed = ok (.Ok y)) :
    ∃ m : Piece, b.bytes = m.val ∧
      (bytes y).val = Blincs.Spec.sig (bytes s.sk.sk_seed) (bytes s.pk.p) (bytes o) (msg m) ∧
      ∃ r x, @rust_host.release.Signet.sign_once (Profile.Carry.workers e q) s r x
          (Std.Array.repeat 6656#usize 0#u8) = ok y ∧
        @rust_host.release.one_time.verify_core (Profile.Rapid.install e.base) ⟨s.pk.p⟩ s.pk.root x y = ok true := by
  obtain ⟨reply,limit,run⟩ := replay (svc := services e q d) seen _ _ _ issued
  let m : Piece := .from b.bytes (by rw [Usize.max_def,Usize.numBits_eq,h64]; omega)
  have same : Complete b m := ⟨reply,(Slice.from_val ..).symm⟩
  have slice := (stable (Profile.Rapid.install e.base) (Profile.Carry.workers e q) d
    (arbitrary b b) s m (ok o) y same same (agree h exactD m)).mp run
  obtain ⟨_,r,x,_,_,sign,checked⟩ := (Profile.Checks.checked _ _ _ _ _ _).mp slice
  obtain ⟨z,_,_,_,ordinary,_,wire⟩ := Profile.End.imprint h q live s rep o m
  rw [slice,Result.ok.injEq] at ordinary
  exact ⟨m,same.2,ordinary ▸ wire,r,x,sign,checked⟩

/-- The salt key is the one actually derived by release BLINCS. A
    counterexample to stable bytes would give two equal-length inputs to
    C2SP keyed BLAKE3 with the same 32-byte output under that key. -/
theorem changedBytes (q : Thread) (exactD : Keyed d) (s : rust_host.Signet) (o : Key) (y : Signature)
    (seen : Twice cb feed a b) (issued : issue e q d cb s o feed = ok (.Ok y)) (diff : a.bytes ≠ b.bytes) :
    ∃ ks, @rust_host.release.params.SecretKey.derive_k_salt (Profile.Rapid.install e.base) s.sk o = ok ks ∧
      a.bytes.length = b.bytes.length ∧ a.bytes.length < 2^64 ∧ a.bytes.map byte ≠ b.bytes.map byte ∧
      Blincs.Spec.hash (bytes ks) (a.bytes.map byte) = Blincs.Spec.hash (bytes ks) (b.bytes.map byte) := by
  obtain ⟨_,_,_,lo,len,o',ks,r,_,_,_,ho,salt,ha,hb,_⟩ :=
    (accepted (svc := services e q d) seen (wrap s) (ok o) y).mp issued
  rw [Result.ok.injEq] at ho
  subst o'
  change d ks a.bytes = ok r at ha
  change d ks b.bytes = ok r at hb
  have same := ha.trans hb.symm
  rw [exactD _ _ lo,exactD _ _ (len ▸ lo),Result.ok.injEq] at same
  refine ⟨ks,salt,len,lo,?_,?_⟩
  · intro eq; apply diff; simpa [Function.comp_def] using congrArg (List.map octet) eq
  · simpa only [bytes_buffer] using congrArg bytes same

end Source.Stream
#print axioms Source.Stream.possibleDigest
#print axioms Source.Stream.exchange
#print axioms Source.Stream.decision
#print axioms Source.Stream.everyReply
#print axioms Source.Stream.secondBytes
#print axioms Source.Stream.changedBytes
