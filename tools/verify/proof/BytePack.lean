import CheckedROM
open Aeneas Aeneas.Std Result
namespace Source.Const

abbrev Octets := A U8 8#usize
def row8 (x : Nat) : Octets := table fun j => word (pos x j.val)

theorem get8 (x : Nat) (hx : x < 256) :
    Std.Array.index_usize data.scatter (word x) = ok (row8 x) := by
  rw [read_elt data.scatter (word x) ⟨x,hx⟩ (wval (small (by omega)))]
  change ok (elt (table (n := 256#usize) (fun n => row8 n.val)) ⟨x,hx⟩) = _
  rw [elt_table]

def placed (x k : Nat) : List U8 := (listed x).map fun i => word (k*8+i)
def block (x k : Nat) := (core.num.U64.from_le_bytes (row8 x)).val + k*8*72340172838076673

def written (x k : Nat) := core.num.U64.to_le_bytes (word (block x k))

/- The full 8-byte stores have overlapping dead tails. The prefix alone is
    retained; this simultaneous check also rules out carry into bit 64. -/
set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
theorem eight : ∀ b : Fin 256, ∀ k : Fin 8, block b k < 2^64 ∧
    (written b k).val.take (listed b).length = placed b k := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem pop8 : ∀ x : Fin 256, bitCount x 8 = (listed x).length := by decide +kernel

theorem cnt (x : Nat) : (listed x).length ≤ 8 :=
  le_trans (List.length_filter_le _ (List.range 8)) (by simp)
end Source.Const
#print axioms Source.Const.eight
#print axioms Source.Const.pop8
