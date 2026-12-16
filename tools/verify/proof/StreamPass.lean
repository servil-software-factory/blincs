import StreamFeed

/-! Recover each pass's concrete success, overflow and producer-error
    behavior. The sticky bit wins even if the producer also returns Err.
    Digest answers are still arbitrary. -/
open Aeneas Aeneas.Std Result rust_streams
namespace Source.Stream
open content

variable {E : Type u} {F : Type v}

/-- Which reply survives the pass? The continuation need not succeed. -/
def collect {A : Type} (t : Trace E) (value : Result A) : Result (Reply (Option A) E) :=
  if t.bytes.length < 2^64 then
    match t.result with
    | .Err e => ok (.Err e)
    | .Ok _ => do let z ← value; ok (.Ok (some z))
  else ok (.Ok none)

def first (d : rust_streams.Digest) (k : Key) (t : Trace E) : Result (Reply (Option (Key × U64)) E) :=
  collect t do
    let r ← d k t.bytes
    ok (r,word t.bytes.length)

def second (d : rust_streams.Digest) (k r : Key) (t : Trace E) : Result (Reply (Option StreamRecheck) E) :=
  collect t do
    let x ← d k t.bytes
    let salt ← d r t.bytes
    ok ⟨x,salt,word t.bytes.length⟩

private theorem start (k : Key) :
    release.content.Sink.new ⟨k,[]⟩ none =
      ok (active k none [],fun s => (s.hasher,s.recheck_hasher)) := rfl

private theorem repeatPass (k r : Key) :
    release.content.Sink.new ⟨k,[]⟩ (some ⟨r,[]⟩) =
      ok (active k (some r) [],fun s => (s.hasher,s.recheck_hasher)) := rfl

variable [svc : Calls]

/-- One producer reply. On success the first pass returns the digest
    of exactly the bytes fed under the supplied key and their true length. -/
theorem pass {cb : Reader F E} {feed : F} {t : Trace E} (h : Once cb feed t) (k : Key) :
    release.content.hash_message_with cb k feed = Std.bind svc.init fun _ => first svc.digest k t := by
  obtain ⟨state,z,g,call,done⟩ := h k
  simp only [release.content.hash_message_with,release.params.ensure_init,blake3_servil_core.initialize,
    blake3_servil_core.incremental.Hasher.new,bind_ok,start,uncurry_apply_pair,call,first,collect,Trace.bytes]
  by_cases room : (data t.pieces).length < 2^64
  · obtain ⟨shape,main,other⟩ := written done room
    simp only [room,↓reduceIte,main,other,Option.map_none]
    cases t.result <;>
      simp only [shape,active,Bool.false_eq_true,↓reduceIte,
        core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,bind_tc_ok,core.convert.FromSame.from,
        blake3_servil_core.incremental.Hasher.finalize,blake3_servil_core.Hash.as_bytes,
        blincs_verify.blake3_servil_core.Hash.as_bytes,Std.bind_assoc]
  · simp only [tooLong done room,room,↓reduceIte]

/-- Second observation of the same shared producer. A single list of
    bytes determines *both* the message digest and the recomputed salt. -/
theorem recheck {cb : Producer F E} {feed : F} {a b : Trace E} (h : Twice cb feed a b) (k r : Key) :
    release.content.hash_message_with_recheck (release.Shared0F.Insts.CoreOpsFunctionFn cb) k r feed =
      Std.bind svc.init fun _ => second svc.digest k r b := by
  obtain ⟨z,g,call,done⟩ := h.second k r
  simp only [release.content.hash_message_with_recheck,release.params.ensure_init,blake3_servil_core.initialize,
    blake3_servil_core.incremental.Hasher.new,bind_ok,repeatPass,uncurry_apply_pair,
    Shared0F.Insts.CoreOpsFunctionFn.call,call,second,collect,Trace.bytes]
  by_cases room : (data b.pieces).length < 2^64
  · obtain ⟨shape,main,other⟩ := written done room
    simp only [room,↓reduceIte,main,other,Option.map_some]
    cases b.result <;>
      simp only [shape,active,Bool.false_eq_true,↓reduceIte,uncurry_apply_pair,
        core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,bind_tc_ok,core.convert.FromSame.from,
        blake3_servil_core.incremental.Hasher.finalize,blake3_servil_core.Hash.as_bytes,
        blincs_verify.blake3_servil_core.Hash.as_bytes,Std.bind_assoc]
  · simp only [tooLong done room,room,↓reduceIte]

end Source.Stream
#print axioms Source.Stream.pass
#print axioms Source.Stream.recheck
