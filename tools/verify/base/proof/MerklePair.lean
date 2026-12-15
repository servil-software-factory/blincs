import Slices
import CompareLaw
open Aeneas Aeneas.Std Result
namespace Source

theorem sz {i : Nat} (h : i ≤ UScalar.cMax .Usize) :
    (word i : Usize) = Usize.ofNat i h := (asWord (valLit (t := .Usize) i h)).symm

theorem size_add (x y z : Usize) (h : x.val+y.val = z.val) : x+y = ok z := by
  rw [addW _ _ (by rw [h]; exact z.hBounds),h,wordVal]
theorem size_mul (x y z : Usize) (h : x.val*y.val = z.val) : x*y = ok z := by
  rw [mulW _ _ (by rw [h]; exact z.hBounds),h,wordVal]
theorem size_sub (x y z : Usize) (hle : y.val ≤ x.val) (h : x.val-y.val = z.val) : x-y = ok z := by
  rw [subW _ _ hle,h,wordVal]
theorem size_div (x y z : Usize) (hy : 0 < y.val) (h : x.val/y.val = z.val) : x/y = ok z := by
  rw [divW _ _ (by omega),h,wordVal]

def pair (a b : Leaf) : Key := .from (a.val ++ b.val) (by simp)

private theorem overwrite (x : Key) (a : Leaf) :
    x.val.setSlice! 0 a.to_slice.val = a.val ++ x.val.drop 16 ∧
    x.val.setSlice! 16 a.to_slice.val = x.val.take 16 ++ a.val := by
  simp [List.setSlice!, List.take_of_length_le]

/-- The original destination bytes do not contribute. Both writes (and the
    continuation returning each sub-borrow) are included in the equation. -/
theorem ordered (x : Key) (a b : Leaf) (right : Bool) :
    blincs_verify.order_pair x a b right = ok (if right then pair b a else pair a b) := by
  have hl := size_add 0#usize 16#usize 16#usize rfl
  have hr := size_add 16#usize 16#usize 32#usize rfl
  have h0 := size_sub 16#usize 0#usize 16#usize (by simp) rfl
  have h1 := size_sub 16#usize 16#usize 0#usize (by simp) rfl
  have m0 := size_mul (core.convert.num.FromUsizeBool.from false) 16#usize 0#usize rfl
  have m1 := size_mul (core.convert.num.FromUsizeBool.from true) 16#usize 16#usize rfl
  cases right
  · obtain ⟨s,g,eg,hg,wg⟩ := write x 0#usize 16#usize (by simp) (by simp)
    obtain ⟨t,f,ef,hf,wf⟩ := write (g a.to_slice) 16#usize 32#usize (by simp) (by simp)
    simp only [blincs_verify.order_pair,Std.lift,bind_ok,uncurry_apply_pair,
      blincs_verify.N,m0,h0,hl,hr,eg,cp s a.to_slice (by simp [hg]),ef,
      cp t b.to_slice (by simp [hf]),Bool.false_eq_true, ↓reduceIte]
    apply congrArg ok; apply Std.Array.ext
    rw [wf, valLit, (overwrite _ _).2,wg,valLit,(overwrite _ _).1,
      List.take_append_of_le_length (by simp),List.take_of_length_le (by simp)]
    simp [pair]
  · obtain ⟨s,g,eg,hg,wg⟩ := write x 16#usize 32#usize (by simp) (by simp)
    obtain ⟨t,f,ef,hf,wf⟩ := write (g a.to_slice) 0#usize 16#usize (by simp) (by simp)
    simp only [blincs_verify.order_pair,Std.lift,bind_ok,uncurry_apply_pair,
      blincs_verify.N,m1,h1,hl,hr,eg,cp s a.to_slice (by simp [hg]),ef,
      cp t b.to_slice (by simp [hf]), ↓reduceIte]
    apply congrArg ok; apply Std.Array.ext
    rw [wf,valLit,(overwrite _ _).1,wg,valLit,(overwrite _ _).2]
    simp [pair]

theorem ordered_host (x : Key) (a b : Leaf) (bit : Usize) :
    blincs.one_time.pack_merkle_pair x a b bit =
      ok (if bit.val%2 = 0 then pair a b else pair b a) := by
  let right := decide (bit.val%2 ≠ 0)
  have he : bit &&& 1#usize = core.convert.num.FromUsizeBool.from right := by
    apply UScalar.eq_of_val_eq
    have h : (bit &&& 1#usize).val = bit.val%2 := Nat.and_two_pow_sub_one_eq_mod _ 1
    rw [h]; by_cases e : bit.val%2 = 0 <;> simp [right,e,core.convert.num.FromUsizeBool.from]; omega
  have eq : blincs.one_time.pack_merkle_pair x a b bit = blincs_verify.order_pair x a b right := by
    unfold blincs.one_time.pack_merkle_pair blincs_verify.order_pair; rw [he]; rfl'
  rw [eq,ordered]; by_cases e : bit.val%2 = 0 <;> simp [right,e]

theorem equal16 (a b : Leaf) :
    blincs_verify.ct_eq_16 a b = ok (decide (bytes a = bytes b)) := by
  obtain ⟨s,g,e,len,w⟩ := write0 (Std.Array.repeat 32#usize 0#u8) 16#usize (by simp)
  open blincs_verify.blake3_servil_core in
    simp only [blincs_verify.ct_eq_16,blincs_verify.N,e,bind_ok,uncurry_apply_pair,Std.lift,
      cp s a.to_slice (by simp [len]),cp s b.to_slice (by simp [len]),
      Hash.from_bytes,Digest.compared,Result.ok.injEq]
  have eq : (g a.to_slice = g b.to_slice) = (bytes a = bytes b) := by
    rw [eq_iff_iff,bytes_inj,Std.Array.eq_iff a b,Std.Array.eq_iff,w,w,
        (overwrite _ _).1,(overwrite _ _).1,List.append_cancel_right_eq]
  exact decide_eq_decide.mpr (Iff.of_eq eq)
end Source

#print axioms Source.ordered
#print axioms Source.ordered_host
#print axioms Source.equal16
