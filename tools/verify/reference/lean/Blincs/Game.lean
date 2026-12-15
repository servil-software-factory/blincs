import Blincs.Correctness

/-! Success and interoperability on every legal input. Lift from one call
to adaptive sequences of calls, using the published capped byte game. -/
namespace Blincs
open B3 SlincsV2EndToEnd SlincsV2Prob Sample Capped

/-- Two independent 32-byte draws in the game form one 64-byte seed at the API. -/
def material (k p : Seed) := buffer (k.val ++ p.val)

theorem parse_material (k p : Seed) : Spec.parse (material k p) = some (k,p) := by
  have h : (material k p).size = 64 := by simp [material, k.property, p.property]
  rw [Spec.parse, dite_eq_left h]
  apply congrArg some; apply Prod.ext <;> apply Subtype.ext
  · simp only [material, buffer_list, List.take_left' k.property]
  · simp only [material, buffer_list, List.drop_left' k.property]

theorem keygen_ok (k p : Seed) :
    keygen (some (material k p)) = some (material k p, buffer (Spec.pk k p)) := by
  rw [keygen_exact]; simp [Spec.derive, parse_material]

theorem public_ok (k p : Seed) : publicKey (material k p) = some (buffer (Spec.pk k p)) := by
  rw [public_exact]; simp [Spec.derive, parse_material]

theorem sign_ok (k p o : Seed) (m : Msg) :
    sign (material k p) (buffer (Spec.pk k p)) (buffer m.val) (some (buffer o.val)) =
      some (buffer (Spec.sig k p o m)) := by
  rw [sign_exact]
  simp [Spec.issue, parse_material, o.property, m.property]

/-- The returned key and signature are the specified bytes, and verify.
There are no hash, correctness, termination, cache, linkage or boot hypotheses. -/
theorem end_to_end (k p o : Seed) (m : Msg) :
    let raw := material k p
    let vk := buffer (Spec.pk k p)
    let bs := buffer (Spec.sig k p o m)
    vk.size = 48 ∧ bs.size = 6656 ∧
    run .keygen (some raw) = .keypair raw vk ∧
    run (.publicKey raw) none = .bytes vk ∧
    run (.sign raw vk (buffer m.val)) (some (buffer o.val)) = .bytes bs ∧
    run (.verify vk (buffer m.val) bs) none = .checked true := by
  intro raw vk bs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (buffer_size _).trans (Spec.pk_length k p)
  · exact (buffer_size _).trans (Spec.honest k p o m).2
  · simp only [run, raw, keygen_ok, vk]
  · rw [run, public_ok]; rfl
  · rw [run, sign_ok]; rfl
  · rw [run, Proof.honest_verify]

namespace Game

/-- This is the one-shot executable interface, not the abstract reference
signer. Its state is just the wire-format keypair returned by `keygen`. -/
abbrev State := ByteArray × ByteArray

def api : Review.Transfer.API State where
  boot k p := keygen (some (material k p))
  vk s := s.2.data.toList
  issue s o m := (sign s.1 s.2 (buffer m.val) (some (buffer o.val))).map fun bs => (s,bs.data.toList)
  accepts pk m sig := verify (buffer pk) (buffer m.val) (buffer sig) = true

def represents (k p : Seed) (z : State) := z = (material k p, buffer (Spec.pk k p))

theorem refines : Review.Transfer.Refines Spec.P api represents where
  boot k p := ⟨_, keygen_ok k p, rfl⟩
  vk := by rintro k p _ rfl; exact buffer_list _
  issue := by
    rintro k p _ o m rfl
    refine ⟨_, ?_, rfl⟩
    simp only [api, sign_ok, Option.map_some, buffer_list, Spec.sig]
  accept pk m sig := by
    have h := Proof.verify_iff (buffer pk) m (buffer sig)
    rw [buffer_list, buffer_list] at h
    exact h

variable {U n per : Nat}

/-- Pointwise equality of winning events for every strategy and tape. -/
theorem wins (z : Trial U Msg n per) : Review.Transfer.wins api z ↔ byteWin Spec.P z :=
  Review.Transfer.wins_iff refines z

/-- The paper's nine-gap bound. This instantiates the implementation, not
the numerical hardness of the primitive games, and assumes the game's tape law. -/
theorem bound (c : FinDist (Player U Msg n per)) (cap : Cap)
    (hu : U ≤ 10^15) (hc : 0 < totalW c) :
    let d := runs alphabet c
    let T := totalW d
    let G := mass d (good cap)
    let B := denominator cap
    0 < G ∧ mass d (Review.Transfer.wins api) * G * B ≤
      numerator U cap * T * G + prfs Spec.P d * G * B + post Spec.P d cap * T * B :=
  Review.Transfer.implementation_bound Spec.xof Spec.hash refines c cap hu hc

/-- The deployment goal, stated with *message* freshness in the actual API
    log. A signature on the same message under a different user is allowed. -/
def forges : Event U Msg n per := fun (a,t,_) =>
  ∃ b : Fin U → State, (∀ u, api.boot (t.skSeed u) (t.P u) = some (b u)) ∧
    ∃ e, Review.Transfer.execute api t.opt b 0 [] (a.play (fun u => api.vk (b u))) = some e ∧
      api.accepts (api.vk (b e.2.1)) e.2.2.1 e.2.2.2 ∧
      ∀ reply, ((e.2.1, e.2.2.1), reply) ∉ e.1.2

theorem fresh_implies_win (z : Trial U Msg n per) (h : forges z) : Review.Transfer.wins api z := by
  rcases h with ⟨b, boot, e, trace, ok, fresh⟩
  refine ⟨b, boot, e, trace, ok, ?_⟩
  rintro ⟨m, s⟩ mem ⟨eq, _⟩
  change m = e.2.2.1 at eq
  subst m
  exact fresh s ((mem_userHistory_iff _ _ _ _).mp mem)

/-- Multi-user existential unforgeability for the executable byte API,
    with precisely the same right-hand side as the published bound. -/
theorem euf_bound (c : FinDist (Player U Msg n per)) (cap : Cap)
    (hu : U ≤ 10^15) (hc : 0 < totalW c) :
    let d := runs alphabet c
    let T := totalW d
    let G := mass d (good cap)
    let B := denominator cap
    0 < G ∧ mass d forges * G * B ≤
      numerator U cap * T * G + prfs Spec.P d * G * B + post Spec.P d cap * T * B := by
  intro d T G B
  obtain ⟨pos, h⟩ := bound c cap hu hc
  have sub := mass_mono d forges (Review.Transfer.wins api) fresh_implies_win
  exact ⟨pos, Nat.le_trans (Nat.mul_le_mul_right B (Nat.mul_le_mul_right G sub)) h⟩

end Game
end Blincs
