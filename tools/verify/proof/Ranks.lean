import SpecCircuit
open Aeneas Aeneas.Std Result BlincsVerifyImpl
namespace Source.Const
open R

theorem down_ok {T : Type} (f : Stage T) (inv : Nat → T → Prop) (stop n : Nat)
    (step : ∀ x a k, stop ≤ x → x < stop+n → inv (x+1) a → ∃ b, inv x b ∧ f (x+1) a k = k b)
    (a : T) (ha : inv (stop+n) a) (k : K T) {out : Reply}
    (hk : ∀ b, inv stop b → k b = out) : down f stop n a k = out := by
  induction n generalizing a with
  | zero => exact hk a ha
  | succ n ih =>
    obtain ⟨b,hb,hf⟩ := step (stop+n) a (fun b => down f stop n b k) (by omega) (by omega) ha
    rw [down,hf]
    exact ih (fun x a k h1 h2 => step x a k h1 (by omega)) b hb

theorem flush_ok {t0 t1 t2 : Nat} {a b c : Reg}
    (ha : At t0 0 a) (hb : At t1 0 b) (hc : At t2 0 c) (r : Nat) (h : r < 4096) :
    flush (word r) (a,b,c) = unpack (word t0) (word t1) (word t2) (word (specCnsLoop 14 9 r 0)) := by
  obtain ⟨a0,a1,a2⟩ := a;obtain ⟨b0,b1,b2⟩ := b;obtain ⟨c0,c1,c2⟩ := c
  simp only [flush,Std.lift,bind_ok,endBit ha,endBit hb,endBit hc,rust_bin.coding.C15_9,getTail r h,widenTail r h]

theorem circuit_ok {t0 : Nat} {a : Reg} (ha : At t0 31 a) (b c r : Nat) (hb : b < 2^64) (hc : c < 2^64)
    (hr : r < 4096) :
    circuit a (word b) (word c) (word r) = unpack (word t0) (word (specCnsLoop 40 14 b 0))
      (word (specCnsLoop 26 12 c 0)) (word (specCnsLoop 14 9 r 0)) := by
  let t1 := specCnsLoop 40 14 b 0;let t2 := specCnsLoop 26 12 c 0
  have b1 : At t1 20 (14#usize,word b,0#u64) :=
    ⟨⟨14,b,0⟩,⟨by simp,hb,by simp⟩,by rw [words,sz (i := 14) (by decide)];rfl,rfl⟩
  have c2 : At t2 13 (12#usize,word c,0#u64) :=
    ⟨⟨12,c,0⟩,⟨by simp,hc,by simp⟩,by rw [words,sz (i := 12) (by decide)];rfl,rfl⟩
  unfold circuit
  refine down_ok one (At t0) 20 11 ?_ a ha _ ?_
  · intro i s k _ h hs
    obtain ⟨x,hx,ex⟩ := forward hs h
    exact ⟨x,ex,by simp only [one,hx,bind_ok];rfl⟩
  intro x hx
  refine down_ok two (fun i s => At t0 i s.1 ∧ At t1 i s.2) 13 7 ?_ _ ⟨hx,b1⟩ _ ?_
  · intro i s k _ h hs
    obtain ⟨y,hy,ey⟩ := forward hs.1 (by omega)
    obtain ⟨z,hz,ez⟩ := forward hs.2 (by omega)
    exact ⟨(y,z),⟨ey,ez⟩,by simp only [two,hy,hz,bind_ok];rfl⟩
  intro w hw
  refine down_ok three (fun i s => At t0 i s.1 ∧ At t1 i s.2.1 ∧ At t2 i s.2.2) 0 13 ?_ _
    ⟨hw.1,hw.2,c2⟩ _ ?_
  · intro i s k _ h hs
    obtain ⟨u,hu,eu⟩ := forward hs.1 (by omega)
    obtain ⟨y,hy,ey⟩ := forward hs.2.1 (by omega)
    obtain ⟨z,hz,ez⟩ := forward hs.2.2 (by omega)
    exact ⟨(u,y,z),⟨eu,ey,ez⟩,by simp only [three,hu,hy,hz,bind_ok];rfl⟩
  intro s hs
  exact flush_ok hs.1 hs.2.1 hs.2.2 r hr

theorem firstBit (r : Nat) (hr : r < 2^64) :
    ∃ (m : Usize) (a pm : U64),
      (if (word r : U64) >= word (choose 63 23) then do
        let r' ← (word r : U64) - (word (choose 63 23) : U64)
        let u ← 1#u64 <<< 63#i32
        ok (r',22#usize,u)
       else ok (word r,23#usize,0#u64)) = ok (a,m,pm) ∧ At (specCnsLoop 63 23 r 0) 31 (m,a,pm) := by
  let s : R := ⟨23,r,0⟩
  have hs : s.valid := ⟨by simp [s],hr,by simp [s]⟩
  have hv := safe hs (by decide : 63 < 64)
  have h := s.unfoldResult 62
  have val := wval (t := .U64) (fits 63 23 (by decide) (by decide))
  have wr := wval (t := .U64) hr
  have le : (word r : U64) ≥ word (choose 63 23) ↔ r ≥ choose 63 23 := by
    rw [ge_iff_le,UScalar.le_equiv,wr,val]
  by_cases e : r ≥ choose 63 23
  · refine ⟨22#usize,word (r-choose 63 23),word (1 <<< 63),?_,s.go 63,hv,?_,h.symm⟩
    · have sh : (1#u64 <<< 63#i32) = ok (word (1 <<< 63) : U64) := by rfl'
      rw [ite_eq_left (le.mpr e),subW _ _ (by rw [wr,val];exact e),wr,val,sh,bind_ok,bind_ok]
    · simp only [words,go,mark,take,s,e,show (23 : Nat) > 0 by decide,decide_true,Bool.and_self,
        ↓reduceIte,Nat.zero_or,Nat.reduceSub,sz (i := 22) (by decide)]
  · refine ⟨23#usize,word r,0#u64,?_,s.go 63,hv,?_,h.symm⟩
    · rw [ite_eq_right (mt le.mp e)]
    · simp only [words,go,mark,take,s,e,decide_false,Bool.and_false,Bool.false_eq_true,↓reduceIte,Nat.or_zero]
      rw [sz (i := 23) (by decide)];rfl

theorem launch_ok (a b c d : Nat) (ha : a < 2^64) (hb : b < 2^64) (hc : c < 2^64) (hd : d < 4096) :
    launch (word a) (word b) (word c) (word d) =
      unpack (word (specCnsLoop 63 23 a 0)) (word (specCnsLoop 40 14 b 0))
        (word (specCnsLoop 26 12 c 0)) (word (specCnsLoop 14 9 d 0)) := by
  obtain ⟨m,r,p,e,h⟩ := firstBit a ha
  have t := getRow 63 (by decide)
  have s := pickC 63 23 (by decide) (by decide)
  rw [sz (i := 63) (by decide)] at t
  rw [sz (i := 23) (by decide)] at s
  simp only [launch,rust_bin.coding.BINOM,t,s,e,bind_ok,uncurry_apply_pair]
  exact circuit_ok h b c d hb hc hd
end Source.Const
#print axioms Source.Const.circuit_ok
#print axioms Source.Const.launch_ok
