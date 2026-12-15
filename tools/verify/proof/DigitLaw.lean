import InPlace
open Aeneas Aeneas.Std Result ControlFlow BlincsVerifyImpl rust_digits.coding
open Source.Desktop.Farm SlincsV2EndToEnd SlincsV2Prob Sample Capped
namespace Source.Desktop.Unrank

theorem middleAll (v : U8) (m : Nat) (hm : m < 2^64) (xs : List Nat) (le : xs.length ≤ 64)
    (fit : ∀ x ∈ xs, x < 64) (a d : Digits) (ha : a.val.take xs.length = xs.map word) :
    ∃ d' a', color v ⟨0#usize,word xs.length⟩ (word m) d a 0#usize = ok (d',a') ∧
      a'.val.take (partitionByMask m xs).2.length = (partitionByMask m xs).2.map word ∧
      Painted d d' v (partitionByMask m xs).1 := by
  exact middle v m hm xs le fit d a d xs.length 0 (by omega) (unread a xs le ha)
    (by simp [keep,partitionByMask,partitionByMask.go]) (initial d m xs v)

theorem lastLoop (m : Nat) (hm : m < 2^64) (xs : List Nat) (len : xs.length = 15)
    (fit : ∀ x ∈ xs, x < 64) (a init d : Digits) (ua : Unread a xs 0) (n i : Nat) (hi : i+n = 15)
    (h : Painted init d 3#u8 (pick m xs i)) :
    ∃ z, wots_mt_unrank_loop3 ⟨iter a i,word n⟩ (word m) d = ok z ∧ Painted init z 3#u8 (partitionByMask m xs).1 := by
  induction n generalizing i d with
  | zero =>
    have eq : i = xs.length := by omega
    rw [eq,allPick] at h
    refine ⟨d,?_,h⟩
    unfold wots_mt_unrank_loop3;rw [loop.eq_1]
    simp only [wots_mt_unrank_loop3.body,take_next_end,bind_ok,uncurry_apply_pair]
  | succ n ih =>
    have lt : i < xs.length := by omega
    have bound : i < 64#usize.val := by rw [valLit];omega
    have hc := fit _ (List.getElem_mem lt)
    have read : elt a ⟨i,bound⟩ = word xs[i] := by
      have e := ua i (by omega) lt
      simpa only [Fast.get,Fast.pos,dite_eq_left bound] using e
    obtain ⟨u,shift,_,check⟩ := test m i hm bound
    obtain ⟨d',v,ev,e,h'⟩ := paint init d 3#u8 m xs i lt hc h
    obtain ⟨z,endEq,res⟩ := ih d' (i+1) (by omega) h'
    have step : wots_mt_unrank_loop3.body (word m) ⟨iter a i,word (n+1)⟩ d =
        ok (cont (⟨iter a (i+1),word n⟩,d')) := by
      simp only [wots_mt_unrank_loop3.body,take_next_lt a i (n+1) bound (by omega) (by omega),
        read,shift,check,Chain.cast8 _ (show xs[i] < 256 by omega),ev,e,Std.lift,bind_ok,
        uncurry_apply_pair,Nat.add_sub_cancel]
    refine ⟨z,?_,res⟩
    unfold wots_mt_unrank_loop3;rw [loop.eq_1];simp only [step,bind_ok];exact endEq

/-- End-to-end decoding of the signer's original std Rust body. Includes
    the unrolled mask computation, mixed IterMut/Iter and in-place compaction. -/
theorem digits (H : Short) (D : Long) (x : Leaf) :
    ∃ out, wots_mt_unrank x = ok out ∧ ∀ i : Fin 64, (elt out i).val = verStepOf (packed H D) (bytes x) i := by
  let d := bytes16ToNat (bytes x)
  let m0 := specCnsLoop 63 23 (d % 2^57) 0
  let m1 := specCnsLoop 40 14 (d / 2^57 % 2^35) 0
  let m2 := specCnsLoop 26 12 (d / 2^92 % 2^24) 0
  let m3 := specCnsLoop 14 9 (d / 2^116 % 2^12) 0
  let k0 := (partitionByMask m0 (List.range 64)).2
  let k1 := (partitionByMask m1 k0).2
  let k2 := (partitionByMask m2 k1).2
  obtain ⟨b0,b1,b2,b3,l0,l1,l2,f0,f1,f2,goal⟩ := labels H D x
  change k0.length = 41 at l0
  change k1.length = 27 at l1
  change k2.length = 15 at l2
  let init : Digits := .repeat _ 4#u8
  obtain ⟨a0,e,s0,x0,y0⟩ := firstDigit (.repeat _ 0#u8) init m0 b0
  let r0 := init.from_slice e.iter.slice
  obtain ⟨r1,a1,s1,x1,y1⟩ := middleAll 1#u8 m1 b1 k0 (by omega) f0 a0 r0 x0
  obtain ⟨r2,a2,s2,x2,y2⟩ := middleAll 2#u8 m2 b2 k1 (by omega) f1 a1 r1 x1
  obtain ⟨out,s3,y3⟩ := lastLoop m3 b3 k2 l2 f2 a2 r2 r2 (unread a2 k2 (by omega) x2) 15 0 rfl (initial r2 m3 k2 3#u8)
  refine ⟨out,?_,?_⟩
  · have mx : rust_digits.coding.wots_mt_unrank_masks x = ok (word m0,word m1,word m2,word m3) := by
      rw [rust_digits.coding.wots_mt_unrank_masks,masks];exact Cns.masks x
    rw [l0,sz (i := 41) (by decide)] at s1
    rw [l1,sz (i := 27) (by decide)] at s2
    rw [sz (i := 15) (by decide)] at s3
    dsimp only [r0,init] at s0 s1
    simp only [wots_mt_unrank,mx,Std.lift,Std.Array.to_slice_mut,core.slice.Slice.iter_mut,
      rust_digits.core.iter.traits.iterator.Iterator.enumerate.trait_default,s0,loop1,s1,loop2,s2,
      core.slice.Slice.iter,enumerate,core.iter.traits.iterator.Iterator.take.trait_default,
      core.iter.traits.iterator.Iterator.take.default,s3,bind_ok,uncurry_apply_pair]
  · intro i
    rw [y3 i,y2 i,y1 i]
    have base : (elt r0 i).val = _ := y0 i
    simp only [apply_ite UScalar.val,base,valLit]
    exact (goal i).symm
end Source.Desktop.Unrank
#print axioms Source.Desktop.Unrank.digits
