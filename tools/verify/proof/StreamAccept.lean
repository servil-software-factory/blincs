import StreamGate
import Guards

/-! An exact acceptance criterion. In particular success with unequal
    byte streams exhibits an equal-length collision under the derived
    salt key. Equality of digests is not identified with equality of data. -/
open Aeneas Aeneas.Std Result rust_streams
namespace Source.Stream
open Guards (finishes)

variable {E : Type u} {F : Type v} {cb : Producer F E} {feed : F} {a b : Trace E}

private theorem collected {A B : Type} (t : Trace E) (value : Result A)
    (next : A → Result (Decision E B)) (out : B) :
    (do let z ← collect t value; proceed z next) = ok (.Ok out) ↔
      t.bytes.length < 2^64 ∧ t.result = .Ok () ∧ ∃ x, value = ok x ∧ next x = ok (.Ok out) := by
  unfold collect
  by_cases room : t.bytes.length < 2^64
  · simp only [room,↓reduceIte,true_and]
    cases t.result with
    | Ok x => cases x; simp [Std.bind_assoc,proceed,finishes]
    | Err _ => simp [proceed]
  · simp only [room,↓reduceIte]; simp [proceed]

private theorem alone {A : Type} (d : rust_streams.Digest) (k : Key) (t : Trace E)
    (next : (Key × U64) → Result (Decision E A)) (y : A) :
    (do let z ← first d k t; proceed z next) = ok (.Ok y) ↔
      t.bytes.length < 2^64 ∧ t.result = .Ok () ∧
      ∃ r, d k t.bytes = ok r ∧ next (r,word t.bytes.length) = ok (.Ok y) := by
  rw [first,collected]
  simp only [finishes,Result.ok.injEq]
  constructor
  · rintro ⟨h,e,_,⟨r,hr,rfl⟩,accept⟩; exact ⟨h,e,r,hr,accept⟩
  · rintro ⟨h,e,r,hr,accept⟩; exact ⟨h,e,_,⟨r,hr,rfl⟩,accept⟩

private theorem together {A : Type} (d : rust_streams.Digest) (k ks : Key) (t : Trace E)
    (next : content.StreamRecheck → Result (Decision E A)) (y : A) :
    (do let z ← second d k ks t; proceed z next) = ok (.Ok y) ↔
      t.bytes.length < 2^64 ∧ t.result = .Ok () ∧
      ∃ m r, d k t.bytes = ok m ∧ d ks t.bytes = ok r ∧
        next ⟨m,r,word t.bytes.length⟩ = ok (.Ok y) := by
  rw [second,collected]
  simp only [finishes,Result.ok.injEq]
  constructor
  · rintro ⟨h,e,_,⟨m,hm,r,hr,rfl⟩,accept⟩; exact ⟨h,e,m,r,hm,hr,accept⟩
  · rintro ⟨h,e,m,r,hm,hr,accept⟩; exact ⟨h,e,_,⟨m,hm,r,hr,rfl⟩,accept⟩

variable [svc : Calls]

/-- All returned bytes must be the reply for the actual candidate salt
    and challenge. No correctness assumption on `digest` or `sign`.
    In particular the two producer errors cannot turn into success. -/
theorem accepted (h : Twice cb feed a b) (s : Signet) (draw : Result Key) (y : Signature) :
    release.Signet.imprint_with cb s draw feed = ok (.Ok y) ↔
      svc.init = ok () ∧ a.result = .Ok () ∧ b.result = .Ok () ∧
      a.bytes.length < 2^64 ∧ a.bytes.length = b.bytes.length ∧
      ∃ o ks r k d x, draw = ok o ∧ svc.salt (toHost s).sk o = ok ks ∧
        svc.digest ks a.bytes = ok r ∧ svc.digest ks b.bytes = ok r ∧
        svc.message (toHost s).pk r = ok k ∧ svc.digest k b.bytes = ok d ∧
        svc.final (toHost s).pk d = ok x ∧ svc.sign (toHost s) r x = ok y := by
  rw [signing h]
  constructor
  · intro result
    obtain ⟨o,ho,choice⟩ := finishes.mp result
    obtain ⟨z,hz,out⟩ := finishes.mp choice
    rcases z with ⟨r,x⟩|e
    case Err => simp at out
    rw [derive,finishes] at hz
    obtain ⟨ks,salt,rest⟩ := hz
    obtain ⟨_,ready,one⟩ := finishes.mp rest
    rw [alone] at one
    obtain ⟨lo,firstOk,r',aHash,tail⟩ := one
    obtain ⟨k,msg,tail⟩ := finishes.mp tail
    obtain ⟨_,_,two⟩ := finishes.mp tail
    rw [together] at two
    obtain ⟨hi,secondOk,d,r'',digest,bHash,test⟩ := two
    split at test
    · rename_i agree
      obtain ⟨n,same⟩ := agree
      have length : a.bytes.length = b.bytes.length := by
        have eq := congrArg UScalar.val (show (word a.bytes.length : U64) = word b.bytes.length from n)
        rwa [wval lo,wval hi] at eq
      obtain ⟨v,final,done⟩ := finishes.mp test
      simp only [Result.ok.injEq,core.result.Result.Ok.injEq,Prod.mk.injEq] at done
      obtain ⟨rfl,rfl⟩ := done
      obtain ⟨q,sign,wire⟩ := finishes.mp out
      simp only [Result.ok.injEq,core.result.Result.Ok.injEq] at wire
      exact ⟨ready,firstOk,secondOk,lo,length,o,ks,_,k,d,_,ho,salt,aHash,
        by rw [bHash]; exact congrArg ok same.symm,msg,digest,final,by rwa [← wire]⟩
    · simp at test
  · rintro ⟨ready,ea,eb,lo,len,o,ks,r,k,d,x,ho,salt,ha,hb,message,digest,final,sign⟩
    have hi : b.bytes.length < 2^64 := len ▸ lo
    simp only [ho,derive,salt,ready,first,second,collect,lo,hi,ea,eb,proceed,ha,hb,
      message,digest,bind_ok,↓reduceIte,final]
    simp [len,sign]

/-- A successful pair of passes gives the very same signature as
    replaying *only the second bytes* twice. Even a salt collision cannot
    make the challenge depend on a third message. -/
theorem replay (h : Twice cb feed a b) (s : Signet) (draw : Result Key) (y : Signature)
    (out : release.Signet.imprint_with cb s draw feed = ok (.Ok y)) :
    b.result = .Ok () ∧ b.bytes.length < 2^64 ∧
      release.Signet.imprint_with (model b b) s draw () = ok (.Ok y) := by
  obtain ⟨ready,_,done,lo,len,o,ks,r,k,d,x,ho,salt,_,hb,msg,digest,final,sign⟩ := (accepted h s draw y).mp out
  rw [accepted (arbitrary b b)]
  have room : b.bytes.length < 2^64 := len ▸ lo
  exact ⟨done,room,ready,done,done,room,rfl,o,ks,r,k,d,x,ho,salt,hb,hb,msg,digest,final,sign⟩

/-- A changed stream that nevertheless releases a signature supplies an
    explicit collision, not a proof that the physical file was stable. -/
theorem collision (h : Twice cb feed a b) (s : Signet) (draw : Result Key) (y : Signature)
    (okSign : release.Signet.imprint_with cb s draw feed = ok (.Ok y)) (changed : a.bytes ≠ b.bytes) :
    ∃ o ks r, draw = ok o ∧ svc.salt (toHost s).sk o = ok ks ∧
      a.bytes.length = b.bytes.length ∧ a.bytes ≠ b.bytes ∧
      svc.digest ks a.bytes = ok r ∧ svc.digest ks b.bytes = ok r := by
  obtain ⟨_,_,_,_,len,o,ks,r,_,_,_,ho,hk,ha,hb,_⟩ := (accepted h s draw y).mp okSign
  exact ⟨o,ks,r,ho,hk,len,changed,ha,hb⟩

end Source.Stream
#print axioms Source.Stream.accepted
#print axioms Source.Stream.replay
#print axioms Source.Stream.collision
