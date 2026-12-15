import LoadRanks
open Aeneas Aeneas.Std Result ControlFlow BlincsVerifyImpl rust_active
open Source.Desktop.Unrank
namespace Source.Const
private theorem range_next_lt (k n : Nat) (hk : k < n) (hn : n < 2^32) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize
      { start := word k, «end» := word n } =
    ok (some (word k), { start := word (k + 1), «end» := word n }) := by
  have wk : (word k : Usize).val = k := wval (small (by omega))
  have wn : (word n : Usize).val = n := wval (small (by omega))
  have hlt : core.cmp.impls.PartialOrdUsize.lt (word k) (word n) = true := by
    change decide ((word k : Usize) < word n) = true
    rw [decide_eq_true_iff, UScalar.lt_equiv, wk, wn]; exact hk
  have hsum : k + 1 ≤ UScalar.max .Usize := by
    rw [UScalar.max]; have := small (show k + 1 < 2^32 by omega); omega
  simp only [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
    core.iter.range.UScalarStep, core.cmp.PartialOrdUsize, core.clone.CloneUsize,
    core.iter.range.UScalarStep.forward_checked, liftFun2, liftFun1, hlt, ↓reduceIte, bind_ok]
  simp only [core.clone.impls.CloneUsize.clone, wk, valLit, hsum, ↓reduceDIte, bind_ok]
  congr 3
  exact UScalar.eq_of_val_eq (by rw [UScalar.ofNatCore_val_eq, wval (small (by omega))])

private theorem range_next_end (n : Nat) (hn : n < 2^32) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize
      { start := word n, «end» := word n } =
    ok (none, { start := word n, «end» := word n }) := by
  have wn : (word n : Usize).val = n := wval (small (by omega))
  have hlt : core.cmp.impls.PartialOrdUsize.lt (word n) (word n) = false := by
    change decide ((word n : Usize) < word n) = false
    rw [decide_eq_false_iff_not, UScalar.lt_equiv, wn]; omega
  simp only [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
    core.iter.range.UScalarStep, core.cmp.PartialOrdUsize, liftFun2, hlt, Bool.false_eq_true, ↓reduceIte, bind_ok]

theorem plainPrefix (pm0 : Nat) (hpm : pm0 < 2^64)
    (hpop : maskPopcount pm0 64 = 23) (fuel k : Nat) (hfk : k + fuel = 64)
    (a1 : A U8 42#usize)
    (ha : a1.val.take (partitionByMask pm0 ((List.range 64).take k)).2.length =
          (partitionByMask pm0 ((List.range 64).take k)).2.map word) :
    ∃ a1', wots_mt_unrank_active_loop0 { start := word k, «end» := 64#usize }
        (word pm0) a1 (word (partitionByMask pm0 ((List.range 64).take k)).2.length) =
      ok (a1', 41#usize) ∧
      a1'.val.take 41 = (partitionByMask pm0 (List.range 64)).2.map word := by
  have hspec := partitionByMask_spec pm0 (List.range 64)
  simp only [List.length_range, hpop] at hspec
  have hklen_full : (partitionByMask pm0 (List.range 64)).2.length = 41 := by omega
  induction fuel generalizing k a1 with
  | zero =>
    have hk : k = 64 := by omega
    subst hk
    rw [List.take_of_length_le (show (List.range 64).length ≤ 64 by simp)] at ha ⊢
    rw [hklen_full] at ha ⊢
    unfold wots_mt_unrank_active_loop0; rw [loop.eq_1]; dsimp only
    unfold wots_mt_unrank_active_loop0.body
    rw [← sz (i := 64) (by decide), range_next_end 64 (by decide), bind_ok]
    exact ⟨a1, by simp [sz (i := 41) (by decide)], ha⟩
  | succ fuel ih =>
    have hk : k < 64 := by omega
    have hle := (partition_take_le pm0 (List.range 64) k).2
    have hpos : (partitionByMask pm0 ((List.range 64).take k)).2.length < (42#usize : Usize).val := by
      rw [valLit]; omega
    obtain ⟨a1', hupd, hsame, hext⟩ := update_prefix a1 _ (word k) hpos
    have hnext := partition_take_succ pm0 (List.range 64) k (by simp [hk])
    have hget : (List.range 64)[k]'(by simp [hk]) = k := List.getElem_range hk
    rw [hget] at hnext
    obtain ⟨i1, hi1, hmask⟩ := mask_bit_eq pm0 k hpm hk
    have htry : U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from (word k) = ok (.Ok (word k)) :=
      try8 k (by omega)
    have hbody : wots_mt_unrank_active_loop0.body (word pm0)
        { start := word k, «end» := 64#usize } a1
        (word (partitionByMask pm0 ((List.range 64).take k)).2.length) =
        ok (cont ({ start := word (k + 1), «end» := 64#usize }, a1',
          word (partitionByMask pm0 ((List.range 64).take (k + 1))).2.length)) := by
      unfold wots_mt_unrank_active_loop0.body
      rw [← sz (i := 64) (by decide), range_next_lt k 64 hk (by decide), bind_ok]
      simp only [uncurry_apply_pair, hi1, hmask, htry, core.result.Result.expect, hupd, Std.lift, bind_ok, hnext]
      have wn : (word (partitionByMask pm0 ((List.range 64).take k)).2.length : Usize).val =
          (partitionByMask pm0 ((List.range 64).take k)).2.length := wval (small (by omega))
      cases hb : pm0.testBit k
      · simp only [Bool.false_eq_true, ↓reduceIte, decide_true, core.convert.num.FromUsizeBool.from,
          List.length_append, List.length_singleton]
        rw [addW _ _ (by rw [wn, valLit]; exact small (by omega)), wn, valLit, bind_ok]
      · simp only [↓reduceIte, show (1#u64 = 0#u64) = False by decide, decide_false,
          Bool.false_eq_true, core.convert.num.FromUsizeBool.from]
        rw [addW _ _ (by rw [wn, valLit]; exact small (by omega)), wn, valLit, Nat.add_zero, bind_ok]
    unfold wots_mt_unrank_active_loop0; rw [loop.eq_1]; simp only [hbody, bind_ok]
    apply ih (k + 1) (by omega) a1'
    rw [hnext]
    cases hb : pm0.testBit k
    · simp only [Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_singleton,
        List.map_append, List.map_singleton]
      rw [hext, ha]
    · simp only [↓reduceIte]
      rw [hsame, ha]

end Source.Const
#print axioms Source.Const.plainPrefix
