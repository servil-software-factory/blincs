import StreamHistory

/-! Record producer replies, not a file or an assumption that repeated
    calls see the same bytes. The two callbacks may produce different
    pieces, messages and errors. Only the writeback projections actually
    used by the pass are observed. -/
open Aeneas Aeneas.Std Result rust_streams
namespace Source.Stream
open content

abbrev Reply := core.result.Result
structure Trace (E : Type u) where
  pieces : List Piece
  result : Reply Unit E

variable {E : Type u} {F : Type v}

abbrev Producer (F : Type v) (E : Type u) := FeedFn F Sink (Reply Unit E)
abbrev Reader (F : Type v) (E : Type u) := FeedMut F Sink (Reply Unit E)

def Trace.bytes (t : Trace E) := data t.pieces

/-- The public update sequence must produce this sink. No need to
    identify functions on impossible future loans. -/
def Applied (s : Sink) (ps : List Piece) (z : Sink) (g : Back) : Prop :=
  ∃ f, updates s ps = ok (z,f) ∧ (g z).hasher = (f z).hasher ∧ (g z).recheck_hasher = (f z).recheck_hasher

/-- One-pass mutable producer. The final closure state is not used by
    the Rust method and can be arbitrary. -/
def Once (cb : Reader F E) (feed : F) (t : Trace E) : Prop :=
  ∀ k, ∃ state z g, cb.call_mut feed (active k none []) = ok (t.result,state,z,g) ∧
    Applied (active k none []) t.pieces z g

/-- `a` records the first observation, `b` the second, if reached. The
    argument of the second call has a recheck loan, unlike the first. -/
structure Twice (cb : Producer F E) (feed : F) (a b : Trace E) : Prop where
  first : ∀ k, ∃ z g, cb.call feed (active k none []) = ok (a.result,z,g) ∧
    Applied (active k none []) a.pieces z g
  second : ∀ k r, ∃ z g, cb.call feed (active k (some r) []) = ok (b.result,z,g) ∧
    Applied (active k (some r) []) b.pieces z g

variable {cb : Producer F E} {feed : F} {a b : Trace E}

theorem Twice.once (h : Twice cb feed a b) :
    Once (release.Shared0F.Insts.CoreOpsFunctionFnMut cb) feed a := by
  intro k
  obtain ⟨z,g,out,steps⟩ := h.first k
  refine ⟨feed,z,g,?_,steps⟩
  simp only [Shared0F.Insts.CoreOpsFunctionFnMut.call_mut,out,bind_ok,uncurry_apply_pair]

theorem written {k : Key} {r : Option Key} {ps : List Piece} {z : Sink} {g : Back}
    (h : Applied (active k r []) ps z g) (room : (data ps).length < 2^64) :
    z = active k r (data ps) ∧ (g z).hasher = ⟨k,data ps⟩ ∧
    (g z).recheck_hasher = r.map (fun q => ⟨q,data ps⟩) := by
  obtain ⟨f,run,hp,hr⟩ := h
  obtain ⟨f',done,back⟩ := fits k r [] ps (by simpa using room)
  rw [List.nil_append,run,Result.ok.injEq,Prod.mk.injEq] at done
  obtain ⟨rfl,rfl⟩ := done
  obtain ⟨left,right⟩ := back _ (by simp [active] : (active k r (data ps)).recheck_hasher.isSome = _)
  exact ⟨rfl,hp.trans left,hr.trans right⟩

theorem tooLong {k : Key} {r : Option Key} {ps : List Piece} {z : Sink} {g : Back}
    (h : Applied (active k r []) ps z g) (bad : ¬ (data ps).length < 2^64) : z.overflowed = true := by
  obtain ⟨f,run,_⟩ := h
  obtain ⟨_,_,_,_,_,_,_,stopped,_⟩ := overflow k r [] ps (by decide) (by simpa using not_lt.mp bad)
  rw [run,Result.ok.injEq,Prod.mk.injEq] at stopped
  exact congrArg Sink.overflowed stopped.1

noncomputable def Trace.run (t : Trace E) (s : Sink) : Result (Reply Unit E × Sink × Back) := do
  let (z,f) ← updates s t.pieces
  ok (t.result,z,f)

/-- Witness in the reply model. This is not a claim that safe Rust
    can inspect the private fields of a Sink. It shows the hypotheses
    do not bake in equal messages, chunkings, lengths or success. -/
noncomputable def model (a b : Trace E) : Producer Unit E :=
  let invoke := fun (_ : Unit) (s : Sink) => if s.recheck_hasher.isSome then b.run s else a.run s
  { call := invoke
    FnMutInst := {
      FnOnceInst := {call_once := fun u s => do let (x,_,_) ← invoke u s; ok x}
      call_mut := fun u s => do let (x,z,f) ← invoke u s; ok (x,u,z,f) } }

private theorem possible (k : Key) (r : Option Key) (t : Trace E) :
    ∃ z g, t.run (active k r []) = ok (t.result,z,g) ∧ Applied (active k r []) t.pieces z g := by
  have totalRun : ∃ z g, updates (active k r []) t.pieces = ok (z,g) := by
    by_cases h : (data t.pieces).length < 2^64
    · obtain ⟨g,run,_⟩ := fits k r [] t.pieces (by simpa using h)
      exact ⟨_,_,run⟩
    · obtain ⟨_,_,_,_,_,_,_,run,_⟩ := overflow k r [] t.pieces (by decide) (by simpa using not_lt.mp h)
      exact ⟨_,_,run⟩
  obtain ⟨z,g,run⟩ := totalRun
  exact ⟨z,g,by simp only [Trace.run,run,bind_ok,uncurry_apply_pair],g,run,rfl,rfl⟩

theorem arbitrary (a b : Trace E) : Twice (model a b) () a b := by
  constructor
  · intro k; exact possible k none a
  · intro k r; exact possible k (some r) b

end Source.Stream
#print axioms Source.Stream.arbitrary
