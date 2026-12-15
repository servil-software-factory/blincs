import BytePack
import SamePrefix
open Aeneas Aeneas.Std Result BlincsVerifyImpl
open Source.Desktop.Unrank
namespace Source.Const

def survivors (m k : Nat) := (partitionByMask m (List.range (k*8))).2
def chunk (m k : Nat) := ((~~~(word m : U64)).val / 2^(k*8)) % 2^8

theorem smallByte (m k : Nat) : chunk m k < 256 := Nat.mod_lt _ (by decide)

theorem atChunk (m k i : Nat) (hm : m < 2^64) (hk : k < 8) (hi : i < 8) :
    (chunk m k).testBit i = !m.testBit (k*8+i) := by
  have b : k*8 + i < UScalarTy.U64.numBits := by change _ < 64;omega
  have e : (~~~(word m : U64)).val.testBit (k*8+i) =
      (~~~(word m : U64).bv).getLsbD (k*8+i) := by rw [← BitVec.testBit_toNat];rfl
  unfold chunk;rw [Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and,Nat.testBit_div_two_pow,Nat.add_comm,
    e,BitVec.getLsbD_not,decide_eq_true b,Bool.true_and,← BitVec.testBit_toNat]
  exact congrArg (fun a : Nat => !a.testBit (k*8+i)) (wval (t := .U64) hm)

theorem partRange (m n off : Nat) :
    (partitionByMask.go m off ((List.range n).map (fun i => off+i))).2 =
      ((List.range n).map (fun i => off+i)).filter (fun j => !m.testBit j) := by
  induction n generalizing off with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ_eq_map,List.map_cons,List.map_map,Nat.add_zero]
    have e : (fun i => off+i) ∘ Nat.succ = fun i => off+1+i := by funext i;dsimp;omega
    rw [e,partitionByMask.go,List.filter_cons,← ih (off+1)]
    cases m.testBit off <;> rfl

theorem nextChunk (m k : Nat) (hm : m < 2^64) (hk : k < 8) :
    survivors m (k+1) = survivors m k ++ (listed (chunk m k)).map (fun i => k*8+i) := by
  unfold survivors partitionByMask
  rw [Nat.succ_mul,List.range_add,partitionByMask_go_append,List.length_range,Nat.zero_add]
  simp only [partRange m 8 (k*8),List.filter_map]
  congr 2
  exact List.filter_congr (by intro i h;exact (atChunk m k i hm hk (List.mem_range.mp h)).symm)

theorem atEnd (m : Nat) (hp : maskPopcount m 64 = 23) : (survivors m 8).length = 41 := by
  have h := partitionByMask_spec m (List.range 64)
  simp only [List.length_range,hp] at h
  change (partitionByMask m (List.range 64)).2.length = 41;omega

theorem space (m k : Nat) (hp : maskPopcount m 64 = 23) (hk : k < 8) : (survivors m k).length ≤ 41 := by
  have le := (partition_take_le m (List.range 64) (k*8)).2
  rw [List.take_range,Nat.min_eq_left (by omega)] at le
  exact le.trans (atEnd m hp).le

theorem count (b : Nat) (hb : b < 256) :
    core.num.Usize.count_ones (word b) = ok (word (listed b).length) := by
  have stable (n : Nat) (hn : 8 ≤ n) : bitCount b n = bitCount b 8 := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      have e : b < 2^n := lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
      rw [bitCount, Nat.testBit_lt_two_pow e,ih];simp
  have h8 : 8 ≤ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq];rcases System.Platform.numBits_eq with e|e <;> omega
  have e : bitCount b 8 = (listed b).length := pop8 ⟨b,hb⟩
  rw [core.num.Usize.count_ones,wval (small (by omega)),stable _ h8,e];rfl

theorem selectByte (m k : Nat) (hk : k < 8) :
    ∃ z, (~~~(word m : U64)) >>> (word (k*8) : Usize) = ok z ∧
      (z &&& 255#u64) = word (chunk m k) := by
  let v := ~~~(word m : U64)
  have wk := wval (t := .Usize) (n := k*8) (small (by omega))
  refine ⟨word (v.val >>> (k*8)),?_,?_⟩
  · rw [shr _ _ (by rw [wk];change _ < 64;omega),wk]
  · have lt := Nat.lt_of_le_of_lt (Nat.shiftRight_le v.val (k*8)) v.hBounds
    rw [show 255#u64 = word (2^8-1) by rfl,and_mask_pow _ 8 (by decide),wval lt,Nat.shiftRight_eq_div_pow];rfl
end Source.Const
#print axioms Source.Const.nextChunk
#print axioms Source.Const.count
