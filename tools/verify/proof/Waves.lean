import Chunks
open Aeneas Aeneas.Std Result rust_wave
open SlincsV2Prob.Capped
namespace Source.Fast

theorem r0 (n : Nat) h :
    ({start := 0#usize, «end» := @UScalar.ofNat .Usize n h} : Rng) = spanR 0 n := by
  unfold spanR;congr 1
  exact asWord (valLit _ _)

namespace Job
variable {H : Short} [B : blincs_verify.Engine] (j : Job)

/-- The equalities quantify over the remaining code. No initialization or
    invariant is needed for the incoming scratch. -/
theorem run1 (law : ManyLaw B H) (p : Key) (sc : WotsVerifyScratch) :
    ∃ (a : Lane) (c : Ctrs) (b : Lane), Counters c j.key1 ∧ Live b (j.b1 H p) ∧
      ∀ k, wave1 sc p (word j.l.val) (word j.t) (word j.u) j.w.to_slice j.a k = k a c b := by
  let q := j.prepare1 sc.w_a sc.w_ctr
  obtain ⟨ha,hc⟩ := j.prepares1 sc.w_a sc.w_ctr
  obtain ⟨s,f,y,e,em,ho⟩ := call law p 22#usize rfl (by decide) sc.w_b ha hc
    (fun i => by have := j.size1 i;omega)
  refine ⟨q.1,q.2,f y,hc,ho,?_⟩
  intro k
  simp only [valLit,prepare1,load] at em
  simp only [wave1,r0,load0 j,load1 j,load2 j,bind_ok,load,uncurry_apply_pair]
  simp (disch := decide) only [leftA,valLit,bind_ok,e,uncurry_apply_pair,q,prepare1,load,
    blake3_servil_core.throughput.TreeHasher.compress_many_at_trunc16,em]

theorem run2 (law : ManyLaw B H) (p : Key) (a : Lane) (c : Ctrs) (b : Lane)
    (hc : Counters c j.key1) (hb : Live b (j.b1 H p)) :
    ∃ (c2 : Ctrs) (a2 : Lane), Counters c2 j.key2 ∧ Live a2 (j.a2 H p) ∧
      ∀ k, wave2 p j.a j.w a c b k = k c2 a2 (j.send j.w a2 15 15 7) := by
  have hi := hc.bound (fun i => by have := j.size1 i;omega) le_rfl
  have hc2 := j.prepares2 hc
  obtain ⟨s,f,y,e,em,ho⟩ := call law p 22#usize rfl (by decide) a hb hc2
    (fun i => by have := j.size2 i;omega)
  refine ⟨incs c 22, f y, hc2, ho, ?_⟩
  intro k
  simp only [valLit] at em
  simp (disch := decide) only [wave2,r0,inc3 c hi,bind_ok,leftA,valLit,e,uncurry_apply_pair,
    blake3_servil_core.throughput.TreeHasher.compress_many_at_trunc16,em,send4 j]

theorem run3 (law : ManyLaw B H) (p : Key) (b : Lane) (c : Ctrs) (a : Lane) (ep : EP)
    (hc : Counters c j.key2) (ha : Live a (j.a2 H p)) :
    ∃ (a3 : Lane) (c3 : Ctrs) (b3 : Lane), Counters c3 j.key3 ∧ Live b3 (j.b3 H p) ∧
      ∀ k, wave3 p (word j.l.val) (word j.t) (word j.u) j.w.to_slice j.a b c a ep k =
        k a3 c3 b3 (j.send (j.send ep b3 6 6 9) b3 27 20 2) := by
  have hi := hc.bound (fun i => by have := j.size2 i;omega) (show 15 ≤ 22 by decide)
  obtain ⟨ha3,hc3⟩ := j.prepares3 ha hc
  obtain ⟨s,f,y,e,em,ho⟩ := call law p 22#usize rfl (by decide) b ha3 hc3
    (fun i => by have := j.size3 i;omega)
  refine ⟨(j.prepare3 a c).1,(j.prepare3 a c).2,f y,hc3,ho,?_⟩
  intro k
  simp only [valLit,prepare3,load] at em
  simp only [wave3,r0,inc5 c hi,bind_ok,load6 j,load7 j,uncurry_apply_pair,prepare3,load]
  simp (disch := decide) only [leftA,valLit,e,bind_ok,uncurry_apply_pair,
    blake3_servil_core.throughput.TreeHasher.compress_many_at_trunc16,em,send8 j,send9 j]

theorem run4 (law : ManyLaw B H) (p : Key) (a : Lane) (c : Ctrs) (b : Lane) (ep : EP)
    (hc : Counters c j.key3) (hb : Live b (j.b3 H p)) :
    ∃ (b4 : Lane) (c4 : Ctrs) (a4 : Lane), Live a4 (j.a4 H p) ∧
      ∀ k, wave4 p (word j.l.val) (word j.t) (word j.u) j.w.to_slice j.a a c b ep k =
        k b4 c4 a4 (j.send (j.send (j.send ep a4 0 0 6) a4 22 6 5) a4 29 11 12) := by
  have hh (i : Fin 22) : j.key3 i < 2^58 := by have := j.size3 i;omega
  have hi := hc.bound hh (show 6 ≤ 22 by decide)
  have hj : Bounded (incs c 6) 22 := by
    intro k hk
    have e := increases hc hh (by decide) 6 ⟨k,hk⟩
    change (get (incs c 6) k).val = _ at e
    rw [e];have := j.size3 ⟨k,hk⟩;split <;> omega
  obtain ⟨hb4,hc4⟩ := j.prepares4 hb hc
  obtain ⟨s,f,y,e,em,ho⟩ := call law p 23#usize rfl (by decide) a hb4 hc4 j.size4
  refine ⟨(j.prepare4 b c).1,(j.prepare4 b c).2,f y,ho,?_⟩
  intro k
  simp only [valLit,prepare4,move,load] at em
  simp only [wave4,r0,inc10 c hi,bind_ok,move11 b _ hj,load12 j,uncurry_apply_pair,prepare4,load,move]
  simp (disch := decide) only [leftA,valLit,e,bind_ok,uncurry_apply_pair,
    blake3_servil_core.throughput.TreeHasher.compress_many_at_trunc16,em,send13 j,send14 j,send15 j]
end Job
end Source.Fast
