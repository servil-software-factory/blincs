import Rel.Streams
import Streams.Funs
import Words

/-! BLINCS `Sink::push` and `update`. The total is the number of bytes,
    not the number of updates. A second hasher receives exactly the same
    pieces in the same order. Track the *inner* mutable loans as well as
    the return value: those are what reach finalize. -/
open Aeneas Aeneas.Std Result ControlFlow rust_streams
namespace Source.Stream
open content

abbrev Piece := S U8
abbrev Back := Sink → Sink

/-- Both hash states in an active sink represent the same byte history. -/
def active (k : Key) (salt : Option Key) (xs : List U8) : Sink :=
  ⟨⟨k,xs⟩,salt.map (fun r => ⟨r,xs⟩),word xs.length,false⟩

/-- Writeback of an outer loan returns both *hasher* values, not a
    snapshot from before the last call. The counters are local to Sink. -/
def Returns (salt : Option Key) (back : Back) :=
  ∀ z, z.recheck_hasher.isSome = salt.isSome →
    (back z).hasher = z.hasher ∧ (back z).recheck_hasher = z.recheck_hasher

private theorem narrow64 (x : Piece) :
    U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from x.len = ok (.Ok (word x.val.length)) := by
  rw [U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from,narrow _ (ubnd x.len)]
  rfl

/-- Conversion and checked addition include `u64::MAX` and refuse
    *strictly* greater totals, irrespective of the build profile. -/
theorem total (n : U64) (x : Piece) :
    U64.checked_add n (word x.val.length) =
      if n.val + x.val.length < 2^64 then some (word (n.val + x.val.length)) else none := by
  have size : (word x.val.length : U64).val = x.val.length := wval (ubnd x.len)
  have spec := U64.checked_add_bv_spec n (word x.val.length)
  cases h : U64.checked_add n (word x.val.length) with
  | none =>
    rw [h] at spec
    simp only [U64.max_eq,size] at spec
    rw [ite_eq_right (by omega)]
  | some z =>
    rw [h] at spec
    obtain ⟨fits,val,_⟩ := spec
    rw [size] at val
    rw [ite_eq_left (by have : z.val < 2^64 := z.hBounds; omega),asWord val]

private theorem pair (k r : Key) (xs : List U8) (x : Piece) (fit : xs.length + x.val.length < 2^64) :
    release.content.Sink.push_loop ⟨x,16384#usize⟩ ⟨k,xs⟩ ⟨r,xs⟩ =
      ok (⟨k,xs ++ x.val⟩,⟨r,xs ++ x.val⟩) := by
  unfold release.content.Sink.push_loop
  rw [loop.eq_1]
  by_cases done : x.val.length = 0
  · simp only [release.content.Sink.push_loop.body,
      core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next,
      done,↓reduceIte,bind_ok,uncurry_apply_pair]
    rw [List.length_eq_zero_iff.mp done,List.append_nil]
  · let head := front x 16384
    let rest := tail x 16384
    have val : head.val = x.val.take 16384 := Slice.from_val ..
    have rem : rest.val = x.val.drop 16384 := Slice.from_val ..
    have next : xs.length + head.val.length < 2^64 := by rw [val,List.length_take]; omega
    have small : (xs ++ head.val).length + rest.val.length < 2^64 := by
      rw [List.length_append,val,rem,List.length_take,List.length_drop]; omega
    have ih := pair k r (xs ++ head.val) rest small
    have joined : (xs ++ head.val) ++ rest.val = xs ++ x.val := by
      rw [List.append_assoc,val,rem,List.take_append_drop]
    rw [joined] at ih
    simp only [release.content.Sink.push_loop.body,
      core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next,
      done,↓reduceIte,bind_ok,uncurry_apply_pair,valLit,
      blake3_servil_core.incremental.Hasher.update,show xs.length + (front x 16384).val.length < 2^64 from next]
    exact ih
termination_by x.val.length
decreasing_by rw [tail,Slice.from_val,List.length_drop]; omega

/-- The optional branch that updates the second hasher uses the actual
    16 KiB loop, including the final partial piece. -/
theorem push (k : Key) (salt : Option Key) (xs : List U8) (x : Piece)
    (fits : xs.length + x.val.length < 2^64) :
    ∃ b, release.content.Sink.push (active k salt xs) x = ok (true,active k salt (xs ++ x.val),b) ∧
      Returns salt b := by
  have len : (word xs.length : U64).val = xs.length := wval (by change _ < 2^64; omega)
  simp only [release.content.Sink.push,active,Bool.false_eq_true,↓reduceIte,narrow64,bind_ok,
    core.result.Result.ok,core.option.Option.and_then,
    release.content.Sink.push.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64.call_once,
    total,len,fits,List.length_append]
  cases salt with
  | none =>
    simp only [Option.map_none,blake3_servil_core.incremental.Hasher.update,fits,↓reduceIte,
      bind_ok,uncurry_apply_pair,id_eq]
    refine ⟨_,rfl,?_⟩
    intro z h
    cases ez : z.recheck_hasher with
    | none => exact ⟨rfl,rfl⟩
    | some _ => simp [ez] at h
  | some r =>
    simp only [Option.map_some,core.slice.Slice.chunks,release.content.SMALL_SLICE_LIMIT,valLit,
      OfNat.ofNat_ne_zero,↓reduceIte,bind_ok,uncurry_apply_pair,pair k r xs x fits]
    refine ⟨_,rfl,?_⟩
    intro z h
    cases ez : z.recheck_hasher with
    | none => simp [ez] at h
    | some r' => simp only [ez,and_self]

/-- A rejected call changes no hash state, leaves the previous count
    intact and sets or preserves the sticky flag. This includes empty
    writes after a rejected write, with no invariant on the prior sink. -/
theorem refused (s : Sink) (x : Piece) (salt : Option Key)
    (bad : s.overflowed ∨ 2^64 ≤ s.total_bytes.val + x.val.length) :
    ∃ b, release.content.Sink.push s x = ok (false,{s with overflowed := true},b) ∧ Returns salt b := by
  by_cases h : s.overflowed = true
  · simp only [release.content.Sink.push,h,↓reduceIte]
    have same : {s with overflowed := true} = s := by cases s; simp_all
    rw [same]; exact ⟨_,rfl,fun _ _ => ⟨rfl,rfl⟩⟩
  · have full := not_lt.mpr (bad.resolve_left h)
    simp only [release.content.Sink.push,h,↓reduceIte,narrow64,bind_ok,
      core.result.Result.ok,core.option.Option.and_then,
      release.content.Sink.push.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64.call_once,
      total,full]
    exact ⟨_,rfl,fun _ _ => ⟨rfl,rfl⟩⟩

end Source.Stream
#print axioms Source.Stream.total
#print axioms Source.Stream.push
#print axioms Source.Stream.refused
