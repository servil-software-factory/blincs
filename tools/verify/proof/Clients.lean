import PublicCalls
open Aeneas Aeneas.Std Result
open SlincsV2EndToEnd SlincsV2Prob Sample Capped
namespace Source.Optimized
open Desktop Wire

variable {e : Services}

namespace Wire

abbrev answer (k : List UInt8) (m : Msg) (s : List UInt8) :=
  Blincs.verify (Blincs.B3.buffer k) (Blincs.B3.buffer m.val) (Blincs.B3.buffer s)

theorem bad (k : List UInt8) (m : Msg) (s : List UInt8)
    (l : k.length ≠ 48 ∨ s.length ≠ 6656) : answer k m s = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have ok : Review.Transfer.valid Blincs.Spec.P k m s := (Blincs.Game.refines.accept k m s).mp h
  unfold Review.Transfer.valid verifyBytes at ok
  rcases l with a|b
  · unfold concreteDecVK at ok;rw [dite_eq_right a] at ok;exact ok
  · unfold concreteDecSig at ok;rw [dite_eq_right b] at ok
    cases p : concreteDecVK k <;> rw [p] at ok <;> exact ok

theorem valid_slices (h : Matches e) (k m s : S U8) (a : k.val.length = 48) (b : s.val.length = 6656) :
    @rust_intake.host (board e) k m s = ok (answer (raw k) (msg m) (raw s)) ∧
    @rust_intake.standalone (board e) k m s = ok (answer (raw k) (msg m) (raw s)) := by
  obtain ⟨ha,hb⟩ := keys h k a
  unfold vk at ha
  unfold vk2 at hb
  have im := imprint s
  unfold sig at im
  rw [read_ok s 6656#usize b] at im
  let id := array k 48#usize a
  let y := array s 6656#usize b
  have a1 : rust_intake.blincs.SignetId.verify (api := board e) ⟨id⟩ m y =
      ok (if answer (raw k) (msg m) (raw s) then .Ok () else .Err ()) := by
    have left := verify_bytes h ⟨id⟩ m y
    simp only [bytes_val,id,y,array,Std.Array.from_val] at left
    exact left
  have a2 : rust_intake.blincs_verify.SignetId.verify (api := board e) ⟨id⟩ m y =
      ok (if answer (raw k) (msg m) (raw s) then .Ok () else .Err ()) := by
    have eq := (agreement h id m y).2
    simp only [Source.run,blincs_verify.SignetId.from_bytes,blincs_verify.blake3_servil_core.initialize,
      h.verifier.hash.init,bind_ok,bind_tc_ok,bytes_val,id,y,array,Std.Array.from_val] at eq
    exact eq
  dsimp only [id,y] at a1 a2
  simp only [rust_intake.host,rust_intake.standalone,ha,hb,im,read_ok s 6656#usize b,bind_ok,a1,a2]
  cases answer (raw k) (msg m) (raw s) <;> simp
end Wire

/-- The downstream Rust clients call the actual trait implementations on
    slices of arbitrary length. Wrong lengths are rejected *in Rust*, not by
    the former mathematical guard. This quantifies over all slice values. -/
theorem slices (h : Matches e) (k m s : S U8) :
    @rust_intake.host (board e) k m s = ok (answer (raw k) (msg m) (raw s)) ∧
    @rust_intake.standalone (board e) k m s = ok (answer (raw k) (msg m) (raw s)) := by
  by_cases hk : k.val.length = 48
  · by_cases hs : s.val.length = 6656
    · exact valid_slices h k m s hk hs
    obtain ⟨a,b⟩ := keys h k hk
    unfold vk at a
    unfold vk2 at b
    have im := Wire.imprint s
    unfold Wire.sig at im
    rw [read_err s 6656#usize hs] at im
    rw [bad _ _ _ (Or.inr (by simpa only [raw,List.length_map] using hs))]
    simp only [rust_intake.host,rust_intake.standalone,a,b,im,read_err s 6656#usize hs,bind_ok,and_self]
  · obtain ⟨a,b⟩ := rejects e k hk
    unfold vk at a
    unfold vk2 at b
    rw [bad _ _ _ (Or.inl (by simpa only [raw,List.length_map] using hk))]
    simp only [rust_intake.host,rust_intake.standalone,a,b,bind_ok,and_self]

/-- A mathematical list longer than usize::MAX cannot be presented as an
    Aeneas slice. This is the only remaining length guard in this interface. -/
def borrow (xs : List UInt8) (h : xs.length ≤ Usize.max) : S U8 :=
  .from (xs.map octet) (by simpa only [List.length_map] using h)

def present (check : S U8 → S U8 → S U8 → Result Bool) (h64 : System.Platform.numBits = 64)
    (k : List UInt8) (m : Msg) (s : List UInt8) : Prop :=
  if hk : k.length ≤ Usize.max then
    if hs : s.length ≤ Usize.max then check (borrow k hk) (mSlice h64 m) (borrow s hs) = ok true
    else False
  else False

theorem decoders (h : Matches e) (h64 : System.Platform.numBits = 64) :
    present (@rust_intake.host (board e)) h64 = (rust e fresh h64).accepts ∧
    present (@rust_intake.standalone (board e)) h64 = (rust e fresh h64).accepts := by
  suffices good : ∀ check : S U8 → S U8 → S U8 → Result Bool,
      (∀ k m s, check k m s = ok (answer (raw k) (msg m) (raw s))) →
      present check h64 = (rust e fresh h64).accepts from
    ⟨good _ (fun k m s => (slices h k m s).1),good _ (fun k m s => (slices h k m s).2)⟩
  intro check law
  funext k m s
  apply propext
  rw [(refines h fresh h64).accept]
  refine Iff.trans ?_ (Blincs.Game.refines.accept k m s)
  change present check h64 k m s ↔ answer k m s = true
  have lim : 6656 ≤ Usize.max := by rw [Usize.max_def,Usize.numBits_eq,h64];decide
  unfold present
  split
  · split
    · simp only [law,msg_mSlice,raw,borrow,Slice.from_val,List.map_map,Function.comp_def,to_from,
        Result.ok.injEq]
      simp
    · rw [bad k m s (Or.inr (by omega))];simp
  · rw [bad k m s (Or.inl (by omega))];simp
end Source.Optimized
#print axioms Source.Optimized.slices
#print axioms Source.Optimized.decoders
