import Speculate
open Aeneas Aeneas.Std Result BlincsVerifyImpl
namespace Source.Const
namespace R
variable (s : R)

theorem predict (x : Nat) :
    (if s.take x then ok (word (choose (x-1) (s.m-1)) : U64)
      else ok (word (choose (x-1) s.m) : U64)) = ok (word (choose (x-1) (s.go x).m) : U64) := by
  unfold go;dsimp only;split <;> rfl

theorem pack (h : s.valid) (x : Nat) (hx : x < 64) :
    ((word s.pm : U64) ||| ((word (s.mark x) : U64) ||| (word ((s.go x).mark (x-1)) : U64))) =
      word ((s.go x).go (x-1)).pm := by
  apply asWord
  rw [UScalar.val_or,UScalar.val_or,wval h.2.2,wval (s.markSmall x hx),
    wval ((s.go x).markSmall (x-1) (by omega)),← Nat.or_assoc]
  rfl

/-- Two Pascal steps per iteration: even the non-selected speculative load,
    including saturating index zero, must be defined. No all-rows hypothesis. -/
theorem double (h : s.valid) (x : Nat) (lo : 2 ≤ x) (hi : x < 64) :
    @rust_bin.coding.step2_binom data (word x) (word s.m) (word s.r) (word s.pm) =
      ok (((s.go x).go (x-1)).words) := by
  have h1 := safe h hi
  have hx : x-1 < 64 := by omega
  simp only [rust_bin.coding.step2_binom,rust_bin.coding.BINOM,getRow x hi,
    minus x (by omega) hi,getRow (x-1) hx,pickC x s.m hi h.1,pickC (x-1) s.m hx h.1,
    sat s.m h.1,pickC (x-1) (s.m-1) hx (by have := h.1;omega),check h hi,rank h hi,
    amount x h,s.predict x,check h1 hx,rank h1 hx,amount (x-1) h1,s.mask x hi,
    (s.go x).mask (x-1) hx,s.pack h x hi,Std.lift,bind_ok]
  rfl

/-- State invariant: another `k` pairs of bits plus the bit-zero fixup
    suffice to compute `target` from these three actual machine registers. -/
def At (target k : Nat) (z : Reg) := ∃ s : R, s.valid ∧ z = s.words ∧ s.result (2*k) = target

def index (i : Nat) : Usize := if h : i ≤ UScalar.cMax .Usize then Usize.ofNat i h else 0#usize

theorem idx (i : Nat) (hi : i < 64) : index i = word i := by
  have e : i ≤ UScalar.cMax .Usize := le_trans (by omega : i ≤ 64) (by decide)
  rw [index,dite_eq_left e,sz e]

def applyPair (x : Nat) (z : Reg) :=
  @rust_bin.coding.step2_binom data (index (2*x)) z.1 z.2.1 z.2.2

theorem forward {target k : Nat} {z : Reg} (h : At target (k+1) z) (hk : k < 31) :
    ∃ z', applyPair (k+1) z = ok z' ∧ At target k z' := by
  obtain ⟨s,hs,rfl,e⟩ := h
  have hi : 2*(k+1) < 64 := by omega
  have fine := safe hs hi
  refine ⟨_,?_,(s.go (2*(k+1))).go (2*(k+1)-1),safe fine (by omega : 2*(k+1)-1 < 64),rfl,?_⟩
  · rw [applyPair,idx _ hi];exact s.double hs _ (by omega) hi
  · rw [show 2*(k+1) = 2*k+1+1 by omega,unfoldResult,unfoldResult] at e
    rw [show 2*(k+1) = 2*k+1+1 by omega];exact e

theorem endBit {target : Nat} {z : Reg} (h : At target 0 z) :
    z.2.2 ||| core.convert.num.FromU64Bool.from (z.1 > 0#usize) = word target := by
  obtain ⟨s,v,rfl,he⟩ := h
  have w := wval (t := .Usize) (n := s.m) (by have := v.1;apply small;omega)
  rw [← he];apply asWord
  simp only [words,UScalar.val_or,wval (t := .U64) v.2.2,core.convert.num.FromU64Bool.from,
    decide_eq_true_eq,gt_iff_lt,UScalar.lt_equiv,w,valLit,result,specCnsLoop]
  split <;> simp
end R
end Source.Const
#print axioms Source.Const.R.double
#print axioms Source.Const.R.forward
