import StreamSink

/-! A producer history is a finite series of actual `Sink::update` calls.
    Compose the inner writebacks in reverse loan order. Accepted pieces
    count whole, and no piece after the first overflowing one is credited. -/
open Aeneas Aeneas.Std Result rust_streams
namespace Source.Stream
open content

def data (pieces : List Piece) : List U8 := pieces.flatMap Slice.val

@[simp] theorem empty : data [] = [] := rfl
@[simp] theorem more (x : Piece) (xs : List Piece) : data (x::xs) = x.val ++ data xs := rfl

noncomputable def updates (s : Sink) : List Piece → Result (Sink × Back)
  | [] => ok (s,id)
  | x::xs => do
    let (mid,back) ← release.content.Sink.update s x
    let (last,returnLoan) ← updates mid xs
    ok (last,back ∘ returnLoan)

private theorem update {s t : Sink} {x : Piece} {salt : Option Key} {b : Bool}
    (done : ∃ f, release.content.Sink.push s x = ok (b,t,f) ∧ Returns salt f) :
    ∃ f, release.content.Sink.update s x = ok (t,f) ∧ Returns salt f := by
  obtain ⟨f,step,h⟩ := done
  simp only [release.content.Sink.update,step,bind_ok,uncurry_apply_pair]
  exact ⟨_,rfl,h⟩

private theorem join {salt : Option Key} {c d : Back} (a : Returns salt c) (b : Returns salt d) :
    Returns salt (c ∘ d) := by
  intro z h
  obtain ⟨dk,dr⟩ := b z h
  obtain ⟨ck,cr⟩ := a (d z) (by rw [dr,h])
  exact ⟨ck.trans dk,cr.trans dr⟩

/-- Up to 2^64-1 bytes, splitting the producer's writes differently,
    including inserting empty writes, changes neither accumulator. -/
theorem fits (k : Key) (salt : Option Key) (xs : List U8) (pieces : List Piece)
    (room : xs.length + (data pieces).length < 2^64) :
    ∃ f, updates (active k salt xs) pieces = ok (active k salt (xs ++ data pieces),f) ∧ Returns salt f := by
  induction pieces generalizing xs with
  | nil =>
    rw [updates,empty,List.append_nil]
    exact ⟨id,rfl,fun _ _ => ⟨rfl,rfl⟩⟩
  | cons p ps ih =>
    rw [more,List.length_append] at room
    obtain ⟨f,step,b⟩ := update (push k salt xs p (by omega))
    obtain ⟨g,rest,c⟩ := ih (xs ++ p.val) (by rw [List.length_append]; omega)
    refine ⟨_,?_,join b c⟩
    simp only [updates,step,bind_ok,uncurry_apply_pair,rest,more,List.append_assoc]

/-- Already sticky: even zero-length pushes fail. The public update
    discards the flag, but cannot change either accumulator or restart. -/
theorem ignored (s : Sink) (bad : s.overflowed) (salt : Option Key) (pieces : List Piece) :
    ∃ f, updates s pieces = ok (s,f) ∧ Returns salt f := by
  induction pieces with
  | nil => exact ⟨id,rfl,fun _ _ => ⟨rfl,rfl⟩⟩
  | cons p ps ih =>
    obtain ⟨f,step,b⟩ := update (refused s p salt (.inl bad))
    have same : {s with overflowed := true} = s := by cases s; simp_all
    rw [same] at step
    obtain ⟨g,rest,c⟩ := ih
    refine ⟨_,?_,join b c⟩
    simp only [updates,step,bind_ok,uncurry_apply_pair,rest]

/-- Exact failure boundary. Neither hasher receives even a prefix of
    the offending update. All previous updates still count. -/
theorem overflow (k : Key) (salt : Option Key) (xs : List U8) (ps : List Piece)
    (okStart : xs.length < 2^64) (bad : 2^64 ≤ xs.length + (data ps).length) :
    ∃ before x after f, ps = before ++ x::after ∧
      let saved := xs ++ data before
      saved.length < 2^64 ∧ 2^64 ≤ saved.length + x.val.length ∧
      updates (active k salt xs) ps = ok ({active k salt saved with overflowed := true},f) ∧ Returns salt f := by
  induction ps generalizing xs with
  | nil => simp only [empty,List.length_nil] at bad; omega
  | cons p ps ih =>
    by_cases room : xs.length + p.val.length < 2^64
    · obtain ⟨f,step,b⟩ := update (push k salt xs p room)
      rw [more,List.length_append] at bad
      obtain ⟨before,x,after,g,shape,lo,hi,rest,c⟩ := ih (xs ++ p.val)
        (by rwa [List.length_append]) (by rw [List.length_append]; omega)
      refine ⟨p::before,x,after,f ∘ g,by rw [shape,List.cons_append],?_⟩
      dsimp only [more]
      rw [← List.append_assoc]; refine ⟨lo,hi,?_,join b c⟩
      simp only [updates,step,bind_ok,uncurry_apply_pair,rest]
    · have len : (active k salt xs).total_bytes.val = xs.length := wval okStart
      obtain ⟨f,step,b⟩ := update (refused (active k salt xs) p salt (.inr (by rw [len]; omega)))
      obtain ⟨g,rest,c⟩ := ignored {active k salt xs with overflowed := true} rfl salt ps
      refine ⟨[],p,ps,f ∘ g,rfl,?_⟩
      simp only [empty,List.append_nil]
      exact ⟨okStart,not_lt.mp room,by simp only [updates,step,bind_ok,uncurry_apply_pair,rest],join b c⟩

end Source.Stream
#print axioms Source.Stream.fits
#print axioms Source.Stream.ignored
#print axioms Source.Stream.overflow
