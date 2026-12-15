import Select
open Aeneas Aeneas.Std Result
open SlincsV2EndToEnd SlincsV2Prob SlincsV2Prob.Sample SlincsV2Prob.Capped
namespace Source.Coord

def trees (j : Nat) : A U32 3#usize := .make _ [word (htTree j 0), word (htTree j 1), word (htTree j 2)]
def leaves (j : Nat) : A U16 3#usize := .make _ [word (htLeaf j 0), word (htLeaf j 1), word (htLeaf j 2)]

theorem room (j : Nat) (hj : j < 2^30) (l : Fin 3) :
    htTree j l < 2^22 ∧ htLeaf j l < 2^14 ∧ htLeaf j l < 2^(htHeight l) := by
  match l with
  | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ =>
    simp only [htTree, htLeaf, htHeight,Nat.shiftRight_eq_div_pow]; omega

theorem ti (j : Nat) (l : Fin 3) :
    (trees j).val[l.val]'(by simp) = word (htTree j l) := by
  match l with
  | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => simp only [trees, Std.Array.make_val]; rfl

theorem li (j : Nat) (l : Fin 3) :
    (leaves j).val[l.val]'(by simp) = word (htLeaf j l) := by
  match l with
  | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => simp only [leaves, Std.Array.make_val]; rfl

private theorem low (x : U32) :
    core.num.tryFromUScalar .U16 (x &&& 255#u32) = ok (.Ok (word (x.val%256))) := by
  have e : (x &&& 255#u32).val = x.val % 256 := Nat.and_two_pow_sub_one_eq_mod _ 8
  rw [narrow _ (by rw [e]; change _ < 2^16; omega),e]

theorem drop8 (j : U32) :
    (word (j.val >>> 8) : U32).val = j.val >>> 8 :=
  wval (Nat.lt_of_le_of_lt (Nat.shiftRight_le ..) j.hBounds)

private theorem high (x : U32) : core.num.tryFromUScalar .U16 (word (x.val >>> 16) : U32) =
    ok (.Ok (word (x.val >>> 16))) := by
  have lt : x.val < 2^32 := x.hBounds
  have h : x.val >>> 16 < 2^16 := by rw [Nat.shiftRight_eq_div_pow]; omega
  have e := wval (t := .U32) (n := x.val >>> 16) (by change _ < 2^32; omega)
  rw [narrow _ (by rw [e]; exact h),e]

private theorem two (j : Nat) : j >>> 8 >>> 8 = j >>> 16 := by
  simp only [Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul]

local macro "solve_coords" : tactic => `(tactic| (
  simp only [Std.lift, bind_ok,U16.Insts.CoreConvertTryFromU32TryFromIntError.try_from,
    low, core.result.Result.expect, shr _ 8#usize (by decide : 8#usize.val < UScalarTy.U32.numBits),
    valLit,drop8,two,high]
  rfl'))

theorem standalone (j : U32) :
    blincs_verify.ht_coords j = ok (trees j.val,leaves j.val) := by
  unfold blincs_verify.ht_coords blincs_verify.H_L0 blincs_verify.H_L1
  solve_coords

theorem host (j : U32) :
    let n := j.val % 2^30
    blincs.params.HtCoords.from_j j = ok ⟨word n,trees n,leaves n⟩ := by
  intro n
  have hi : (j &&& 1073741823#u32).val = n := Nat.and_two_pow_sub_one_eq_mod _ 30
  unfold blincs.params.HtCoords.from_j blincs.params.H_L0 blincs.params.H_L1
  rw [Select.host_mask,bind_ok, ← asWord hi,← hi]
  solve_coords

/-- One statement across both crates and the published message function. -/
theorem challenge (H : Short) (D : Seed → List UInt8 → Seed) (p r : Seed) (m : Msg) :
    let x : Key := buffer (H p (D (H p r.val SlincsV2S1.tKMsg) m.val).val SlincsV2S1.tHMsgFin)
    let y := (packed H D).hMsg p r m
    ∃ (f : A U16 16#usize) (j : U32),
      blincs.coding.parse_selector x = ok ⟨f,j⟩ ∧ blincs_verify.parse_selector x = ok (f,j) ∧
      j.val = y.1 ∧ (∀ i : Fin 16, (f.val[i.val]'(by simp)).val = y.2 i) ∧
      blincs.params.HtCoords.from_j j = ok ⟨j,trees y.1,leaves y.1⟩ ∧
      blincs_verify.ht_coords j = ok (trees y.1, leaves y.1) := by
  intro x y
  have e : Select.decode x = y := Select.hMsg H D p r m
  have ej : (word (Select.slot x) : U32).val = Select.slot x := by
    have := Select.slot_lt x; apply wval; change _ < 2^32; omega
  refine ⟨_,_,Select.host x,Select.standalone x,?_⟩
  rw [← e,host,standalone,ej,Nat.mod_eq_of_lt (Select.slot_lt x)]
  exact ⟨rfl,Select.indices_val x,rfl,rfl⟩
end Source.Coord

#print axioms Source.Coord.challenge
#print axioms Source.Coord.room
#print axioms Source.Coord.standalone
#print axioms Source.Coord.host
