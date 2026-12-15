import ROM
open BlincsVerifyImpl
namespace Source.Const
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000

/-- Each constant here is a raw compiler-evaluated byte string, independent
    of `choose` and `specCnsLoop`. All reductions are checked by Lean's kernel. -/
theorem pascal : ∀ n : Fin 64, ∀ k : Fin 24, bin n k = choose n k := by decide +kernel

def listed (b : Nat) := (List.range 8).filter fun i => b.testBit i

theorem scatter : ∀ b : Fin 256, ∀ i : Fin 8,
    pos b i = (listed b)[i.val]?.getD 0 := by decide +kernel

theorem direct : ∀ r : Fin 4096, last r = specCnsLoop 14 9 r 0 := by decide +kernel
end Source.Const
#print axioms Source.Const.pascal
#print axioms Source.Const.direct
#print axioms Source.Const.scatter
