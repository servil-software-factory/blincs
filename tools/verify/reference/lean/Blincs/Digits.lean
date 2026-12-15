import S1_Formal

/-! Table-free WOTS-MT. Pascal recursion in the mathematical definition of
`choose` is exponential when compiled. The decreasing product here computes
the same value, with *exact* divisions, in at most `k` steps. -/
namespace Blincs.Digits
open SlincsV2S1

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => (n+1) * binom n k / (k+1)

private theorem exactProduct (n k : Nat) :
    (n+1) * choose n k = (k+1) * choose (n+1) (k+1) := by
  induction n generalizing k with
  | zero => cases k <;> simp [choose]
  | succ n ih =>
    cases k with
    | zero =>
      have h : choose (n+1) 1 = n+1 := by simpa [choose] using (ih 0).symm
      rw [choose.eq_3 (n+1) 0, h, choose, Nat.one_mul, Nat.mul_one, Nat.add_comm 1]
    | succ k =>
      rw [choose.eq_3 (n+1) (k+1), Nat.mul_add, ← ih (k+1),
          Nat.succ_mul (n+1), Nat.succ_mul (k+1), ← ih k,
          choose.eq_3 n k, Nat.mul_add]
      omega

theorem binom_eq (n k : Nat) : binom n k = choose n k := by
  induction k generalizing n with
  | zero => simp [binom, choose]
  | succ k ih =>
    cases n with
    | zero => rfl
    | succ n => rw [binom, ih, exactProduct, Nat.mul_div_cancel_left _ (Nat.succ_pos _)]

private def find : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | x+1, k, r => if binom (x+1) k ≤ r then x+1 else find x k r

private theorem find_eq (x k r : Nat) : find x k r = cnsFindDigit x k r := by
  induction x <;> simp [find, cnsFindDigit, binom_eq, *]

private def picks : Nat → Nat → Nat → List Nat
  | _, 0, _ => []
  | 0, _+1, _ => []
  | top+1, j+1, r =>
    let d := find top (j+1) r
    d :: picks d j (r - binom d (j+1))

private theorem picks_eq (n k r : Nat) : picks n k r = cnsUnrankDesc n k r := by
  induction k generalizing n r with
  | zero => rfl
  | succ j ih => cases n <;> simp only [picks, cnsUnrankDesc, ih, find_eq, binom_eq]

def unrank (d : Nat) : List Nat :=
  let v4 := List.replicate 6 4
  let v3 := mergeBucketAt 3 0 15 (picks 15 9 (d / 2^116 % 2^12)).reverse v4
  let v2 := mergeBucketAt 2 0 27 (picks 27 12 (d / 2^92 % 2^24)).reverse v3
  let v1 := mergeBucketAt 1 0 41 (picks 41 14 (d / 2^57 % 2^35)).reverse v2
  mergeBucketAt 0 0 64 (picks 64 23 (d % 2^57)).reverse v1

theorem unrank_eq (d : Nat) : unrank d = wotsMtUnrank d := by
  simp only [unrank, picks_eq, wotsMtUnrank]

/-- Each invocation builds just one vector, not a fresh unranking per chain. -/
def steps (d : Nat) : Vector Nat 64 :=
  ⟨(unrank d).toArray, by rw [List.size_toArray, unrank_eq]; exact (wotsMtUnrank_props d).1⟩

end Blincs.Digits
