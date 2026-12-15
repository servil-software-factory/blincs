import Step
import Active.Funs
import For
import WotsBridge
open Aeneas Aeneas.Std Result ControlFlow rust_active BlincsVerifyImpl
namespace Source.Active

/-! Complete, unconditional proof of the unmodified extracted Rust function
    `rust_active.wots_mt_unrank_active` (including its call to
    `blincs_masks.wots_mt_unrank_masks`), proving:
    1. Total non-panicking evaluation to the exact 41-byte bucket list
       `(k3 ++ p3 ++ p2 ++ p1).map word` for every 16-byte digest `x : Leaf`.
    2. Every output byte is `< 64`, and the induced map `dst : Fin 41 → Fin 64`
       satisfies `BlincsVerifyImpl.ValidActivePartition (verStepOf (packed H D) (bytes x)) dst`. -/

/-! ## Part 1: Pure `partitionByMask` ↔ `mergeBucketAt` ↔ `wotsMtUnrank` bridge -/

private def maskList (pm idx : Nat) : Nat → List Nat
  | 0 => []
  | len + 1 =>
    if pm.testBit idx then idx :: maskList pm (idx + 1) len
    else maskList pm (idx + 1) len

private theorem maskList_gt (pm idx len : Nat) : ∀ y ∈ maskList pm idx len, idx ≤ y := by
  induction len generalizing idx with
  | zero => intro y hy; cases hy
  | succ len ih =>
    intro y hy
    unfold maskList at hy
    split at hy
    · rcases List.mem_cons.mp hy with rfl | hrest
      · exact Nat.le_refl _
      · exact Nat.le_of_succ_le (ih _ _ hrest)
    · exact Nat.le_of_succ_le (ih _ _ hy)

private theorem maskList_eq_filter (pm idx len : Nat) :
    maskList pm idx len = ((List.range len).map (· + idx)).filter (fun i => pm.testBit i) := by
  induction len generalizing idx with
  | zero => rfl
  | succ len ih =>
    have hr : (List.range (len + 1)).map (· + idx) = idx :: (List.range len).map (· + (idx + 1)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      · simp
      · apply List.map_congr_left; intro a _; dsimp only [Function.comp_def]; omega
    rw [hr, List.filter_cons, maskList, ih (idx + 1)]

private theorem maskList_zero (pm n : Nat) :
    maskList pm 0 n = (List.range n).filter (fun i => pm.testBit i) := by
  rw [maskList_eq_filter]
  have : (List.range n).map (· + 0) = List.range n := by simp
  rw [this]

private theorem partitionByMask_go_append (pm off : Nat) (xs ys : List Nat) :
    partitionByMask.go pm off (xs ++ ys) =
      ((partitionByMask.go pm off xs).1 ++ (partitionByMask.go pm (off + xs.length) ys).1,
       (partitionByMask.go pm off xs).2 ++ (partitionByMask.go pm (off + xs.length) ys).2) := by
  induction xs generalizing off with
  | nil => simp [partitionByMask.go]
  | cons a rest ih =>
    simp only [List.cons_append, partitionByMask.go, List.length_cons]
    have hrec := ih (off + 1)
    have hadd : off + 1 + rest.length = off + (rest.length + 1) := by omega
    rw [hadd] at hrec
    rw [hrec]
    split <;> simp

private theorem partitionByMask_go_mem (pm off : Nat) (xs : List Nat) :
    ∀ c, c ∈ xs ↔ c ∈ (partitionByMask.go pm off xs).1 ∨ c ∈ (partitionByMask.go pm off xs).2 := by
  induction xs generalizing off with
  | nil => simp [partitionByMask.go]
  | cons a rest ih =>
    intro c
    simp only [partitionByMask.go, List.mem_cons]
    have hrec := ih (off + 1) c
    split <;> simp only [List.mem_cons] <;> tauto

private theorem partitionByMask_go_len (pm off : Nat) (xs : List Nat) :
    (partitionByMask.go pm off xs).1.length + (partitionByMask.go pm off xs).2.length = xs.length := by
  induction xs generalizing off with
  | nil => rfl
  | cons a rest ih =>
    simp only [partitionByMask.go, List.length_cons]
    have := ih (off + 1)
    split <;> simp <;> omega

private theorem mergeBucketAt_partition (val pm idx : Nat) (xs : List Nat) (f : Nat → Nat)
    (hnd : xs.Nodup) :
    SlincsV2S1.mergeBucketAt val idx xs.length (maskList pm idx xs.length)
      ((partitionByMask.go pm idx xs).2.map f) =
    xs.map (fun c => if c ∈ (partitionByMask.go pm idx xs).1 then val else f c) := by
  induction xs generalizing idx with
  | nil => rfl
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨ha_not, hnd_rest⟩
    have hrec := ih (idx + 1) hnd_rest
    have ha_not_p : a ∉ (partitionByMask.go pm (idx + 1) rest).1 := fun hm =>
      ha_not ((partitionByMask_go_mem pm (idx + 1) rest a).mpr (Or.inl hm))
    simp only [List.length_cons, maskList, partitionByMask.go, List.map_cons]
    by_cases hbit : pm.testBit idx = true
    · simp only [hbit, ↓reduceIte, SlincsV2S1.mergeBucketAt, List.mem_cons, true_or]
      rw [hrec]
      congr 1
      apply List.map_congr_left
      intro c hc
      have hne : c ≠ a := fun heq => ha_not (heq ▸ hc)
      simp [hne]
    · have hbf : pm.testBit idx = false := Bool.eq_false_iff.mpr hbit
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, List.map_cons]
      have hmerge : SlincsV2S1.mergeBucketAt val idx (rest.length + 1) (maskList pm (idx + 1) rest.length)
          (f a :: (partitionByMask.go pm (idx + 1) rest).2.map f) =
          f a :: SlincsV2S1.mergeBucketAt val (idx + 1) rest.length (maskList pm (idx + 1) rest.length)
            ((partitionByMask.go pm (idx + 1) rest).2.map f) := by
        cases hml : maskList pm (idx + 1) rest.length with
        | nil => rfl
        | cons p ps =>
          have hgt : idx + 1 ≤ p := maskList_gt pm (idx + 1) rest.length p (hml ▸ List.mem_cons_self)
          have hne : p ≠ idx := by omega
          simp [SlincsV2S1.mergeBucketAt, hne]
      rw [hmerge, hrec, ite_eq_right ha_not_p]

private theorem specCnsLoop_lt64 (x m r pm : Nat) (hx : x ≤ 63) (hpm : pm < 2^64) :
    specCnsLoop x m r pm < 2^64 := by
  induction x generalizing m r pm with
  | zero =>
    unfold specCnsLoop; split
    · exact (u64_or_bit_toNat hpm (x := 0) (by omega)).2
    · exact hpm
  | succ x ih =>
    unfold specCnsLoop; dsimp only
    apply ih _ _ _ (by omega)
    split
    · exact (u64_or_bit_toNat hpm (x := x + 1) (by omega)).2
    · exact hpm

private theorem specCnsLoop_pop (x m r : Nat) (hm : m ≤ x + 1)
    (hr : r < choose (x + 1) m) :
    maskPopcount (specCnsLoop x m r 0) (x + 1) = m :=
  specCnsLoop_popcount x m r 0 hm hr (fun _ _ => Nat.zero_testBit _)

/-! ## Part 2: Rust iterator, bit-test, and array-update helpers -/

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

private theorem take_next_lt {n : Usize} (a : A U8 n) (k rem : Nat)
    (hk : k < n.val) (hrem : 0 < rem) (hrem_lt : rem < 2^32) :
    core.iter.adapters.take.IteratorTake.next
      (core.iter.traits.iterator.IteratorEnumerate (core.iter.traits.iterator.IteratorSliceIter U8))
      { iter := iter a k, n := word rem } =
    ok (some (word k, elt a ⟨k, hk⟩), { iter := iter a (k + 1), n := word (rem - 1) }) := by
  have wr : (word rem : Usize).val = rem := wval (small hrem_lt)
  have hne : (word rem : Usize).val ≠ 0 := by omega
  have hsub : (word rem : Usize) - 1#usize = ok (word (rem - 1) : Usize) := by
    rw [subW _ _ (by rw [wr, valLit]; omega), wr, valLit]
  simp only [core.iter.adapters.take.IteratorTake.next, hne, ↓reduceIte, hsub, bind_ok,
    advance a ⟨k, hk⟩, uncurry_apply_pair]

private theorem take_next_end {n : Usize} (a : A U8 n) (k : Nat) :
    core.iter.adapters.take.IteratorTake.next
      (core.iter.traits.iterator.IteratorEnumerate (core.iter.traits.iterator.IteratorSliceIter U8))
      { iter := iter a k, n := word 0 } =
    ok (none, { iter := iter a k, n := word 0 }) := by
  have w0 : (word 0 : Usize).val = 0 := wval (small (by decide))
  simp only [core.iter.adapters.take.IteratorTake.next, w0, ↓reduceIte]

private theorem mask_bit_eq (pm i : Nat) (hpm : pm < 2^64) (hi : i < 64) :
    ∃ i1 : U64, (word pm : U64) >>> (word i : Usize) = ok i1 ∧
      (i1 &&& 1#u64) = if pm.testBit i then 1#u64 else 0#u64 := by
  have wi : (word i : Usize).val = i := wval (small (by omega))
  have wp : (word pm : U64).val = pm := wval (show pm < 2^64 by omega)
  refine ⟨word (pm >>> i), ?_, ?_⟩
  · rw [shr _ _ (by rw [wi]; exact hi), wp, wi]
  · apply UScalar.eq_of_val_eq
    have hlt : pm >>> i < 2^64 := Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) hpm
    change (word (pm >>> i) : U64).val &&& (1#u64 : U64).val = _
    rw [wval (show pm >>> i < 2^64 by omega), valLit, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
    have htb : pm.testBit i = decide (pm / 2^i % 2 = 1) := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
      cases Nat.mod_two_eq_zero_or_one (pm / 2^i) with
      | inl h => rw [h]; rfl
      | inr h => rw [h]; rfl
    rw [htb]
    cases Nat.mod_two_eq_zero_or_one (pm / 2^i) with
    | inl h => rw [h]; rfl
    | inr h => rw [h]; rfl

private theorem update_prefix {n : Usize} (a : A U8 n) (pos : Nat) (v : U8)
    (hpos : pos < n.val) :
    ∃ a', Std.Array.update a (word pos) v = ok a' ∧
      a'.val.take pos = a.val.take pos ∧
      a'.val.take (pos + 1) = a.val.take pos ++ [v] := by
  have wp : (word pos : Usize).val = pos := wval (lt_trans hpos n.hBounds)
  have hlen : pos < a.val.length := by rw [a.property]; exact hpos
  let a' : A U8 n := .from (a.val.set pos v) (by simp)
  refine ⟨a', by simp [Std.Array.update, a', wp, hpos], ?_, ?_⟩
  · apply List.ext_getElem (by simp [a', a.property])
    intro j hj1 hj2
    simp only [a', Std.Array.from_val, List.getElem_take]
    have hne : pos ≠ j := by simp only [List.length_take, a', Std.Array.from_val, List.length_set, a.property] at hj1; omega
    exact List.getElem_set_ne hne _
  · apply List.ext_getElem (by simp [a', a.property]; omega)
    intro j hj1 hj2
    have hj_lt : j < pos + 1 := by
      simp only [List.length_take, a', Std.Array.from_val, List.length_set, a.property] at hj1; omega
    simp only [a', Std.Array.from_val, List.getElem_take]
    by_cases hjp : j < pos
    · rw [List.getElem_set_ne (by omega), List.getElem_append_left (by simp [a.property]; omega),
          List.getElem_take]
    · have hjeq : j = pos := by omega
      subst hjeq
      rw [List.getElem_set_self, List.getElem_append_right (by simp [a.property])]
      simp

private theorem setSlice_four (s0 s1 s2 s3 : List U8)
    (h0 : s0.length = 6) (h1 : s1.length = 9) (h2 : s2.length = 12) (h3 : s3.length = 14) :
    ((((List.replicate 41 (0#u8)).setSlice! 0 s0).setSlice! 6 s1).setSlice! 15 s2).setSlice! 27 s3 =
      s0 ++ s1 ++ s2 ++ s3 := by
  simp only [List.setSlice!, List.length_replicate, h0, h1, h2, h3]
  have l0 : (s0 ++ List.drop 6 (List.replicate 41 (0#u8))).length = 41 := by simp [h0]
  have l1 : (s0 ++ s1 ++ List.drop 15 (List.replicate 41 (0#u8))).length = 41 := by simp [h0, h1]
  have l2 : (s0 ++ s1 ++ s2 ++ List.drop 27 (List.replicate 41 (0#u8))).length = 41 := by simp [h0, h1, h2]
  have e0 : List.take 0 (List.replicate 41 (0#u8)) ++ List.take (min 6 41) s0 ++
      List.drop (0 + min 6 41) (List.replicate 41 (0#u8)) =
      s0 ++ List.drop 6 (List.replicate 41 (0#u8)) := by
    simp [List.take_of_length_le (show s0.length ≤ 6 by omega)]
  rw [e0, l0]
  have e1 : List.take 6 (s0 ++ List.drop 6 (List.replicate 41 (0#u8))) ++
      List.take (min 9 35) s1 ++
      List.drop (6 + min 9 35) (s0 ++ List.drop 6 (List.replicate 41 (0#u8))) =
      s0 ++ s1 ++ List.drop 15 (List.replicate 41 (0#u8)) := by
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
        List.take_of_length_le (show s1.length ≤ min 9 35 by omega),
        List.drop_append, List.drop_of_length_le (by omega), List.nil_append, List.drop_drop]
    simp [h0]
  rw [e1, l1]
  have e2 : List.take 15 (s0 ++ s1 ++ List.drop 15 (List.replicate 41 (0#u8))) ++
      List.take (min 12 26) s2 ++
      List.drop (15 + min 12 26) (s0 ++ s1 ++ List.drop 15 (List.replicate 41 (0#u8))) =
      s0 ++ s1 ++ s2 ++ List.drop 27 (List.replicate 41 (0#u8)) := by
    have h01 : (s0 ++ s1).length = 15 := by simp [h0, h1]
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
        List.take_of_length_le (show s2.length ≤ min 12 26 by omega),
        List.drop_append, List.drop_of_length_le (by omega), List.nil_append, List.drop_drop]
    simp [h01]
  rw [e2, l2]
  have h012 : (s0 ++ s1 ++ s2).length = 27 := by simp [h0, h1, h2]
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
      List.take_of_length_le (show s3.length ≤ min 14 14 by omega),
      List.drop_append, List.drop_of_length_le (by omega), List.nil_append, List.drop_drop]
  simp [h0, h1, h2]

/-! ## Part 3: Loops 0–3 of `rust_active.wots_mt_unrank_active` -/

private theorem partition_take_le (pm : Nat) (xs : List Nat) (k : Nat) :
    (partitionByMask pm (xs.take k)).1.length ≤ (partitionByMask pm xs).1.length ∧
    (partitionByMask pm (xs.take k)).2.length ≤ (partitionByMask pm xs).2.length := by
  have h := partitionByMask_go_append pm 0 (xs.take k) (xs.drop k)
  rw [List.take_append_drop] at h
  have h1 := congrArg (fun p => p.1.length) h
  have h2 := congrArg (fun p => p.2.length) h
  simp only [List.length_append] at h1 h2
  change (partitionByMask.go pm 0 xs).1.length = _ at h1
  change (partitionByMask.go pm 0 xs).2.length = _ at h2
  exact ⟨by unfold partitionByMask; omega, by unfold partitionByMask; omega⟩

private theorem partition_take_succ (pm : Nat) (xs : List Nat) (k : Nat) (hk : k < xs.length) :
    partitionByMask pm (xs.take (k + 1)) =
      let (p, r) := partitionByMask pm (xs.take k)
      if pm.testBit k then (p ++ [xs[k]], r) else (p, r ++ [xs[k]]) := by
  rw [List.take_succ_eq_append_getElem hk]
  unfold partitionByMask
  rw [partitionByMask_go_append]
  have hlen : (xs.take k).length = k := List.length_take_of_le (by omega)
  rw [Nat.zero_add, hlen]
  simp only [partitionByMask.go]
  cases pm.testBit k <;> simp

private theorem loop0_ok (pm0 : Nat) (hpm : pm0 < 2^64)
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

private theorem loop1_ok (pm : Nat) (hpm : pm < 2^64)
    (src : A U8 42#usize) (xs : List Nat) (hxs : xs.length = 41)
    (hsrc : src.val.take 41 = xs.map word) (hpop : maskPopcount pm 41 = 14)
    (fuel k : Nat) (hfk : k + fuel = 41)
    (a2 : A U8 28#usize) (b1 : A U8 15#usize)
    (hb : b1.val.take (partitionByMask pm (xs.take k)).1.length = (partitionByMask pm (xs.take k)).1.map word)
    (ha : a2.val.take (partitionByMask pm (xs.take k)).2.length = (partitionByMask pm (xs.take k)).2.map word) :
    ∃ a2' b1', wots_mt_unrank_active_loop1 { iter := iter src k, n := word fuel }
        (word pm) a2 b1
        (word (partitionByMask pm (xs.take k)).1.length)
        (word (partitionByMask pm (xs.take k)).2.length) =
      ok (a2', b1', 14#usize) ∧
      b1'.val.take 14 = (partitionByMask pm xs).1.map word ∧
      a2'.val.take 27 = (partitionByMask pm xs).2.map word := by
  have hspec := partitionByMask_spec pm xs
  rw [hxs, hpop] at hspec
  have hplen : (partitionByMask pm xs).1.length = 14 := hspec.2.1
  have hklen : (partitionByMask pm xs).2.length = 27 := by omega
  induction fuel generalizing k a2 b1 with
  | zero =>
    have hk : k = 41 := by omega
    subst hk
    rw [List.take_of_length_le (show xs.length ≤ 41 by omega)] at ha hb ⊢
    rw [hplen] at hb ⊢; rw [hklen] at ha ⊢
    unfold wots_mt_unrank_active_loop1; rw [loop.eq_1]; dsimp only
    unfold wots_mt_unrank_active_loop1.body
    rw [take_next_end src 41, bind_ok]
    exact ⟨a2, b1, by simp [sz (i := 14) (by decide)], hb, ha⟩
  | succ fuel ih =>
    have hk : k < 41 := by omega
    have hle := partition_take_le pm xs k
    have hpos_b : (partitionByMask pm (xs.take k)).1.length < (15#usize : Usize).val := by simp; omega
    have hpos_a : (partitionByMask pm (xs.take k)).2.length < (28#usize : Usize).val := by simp; omega
    have hch : elt src ⟨k, by simp; omega⟩ = word (xs[k]'(by omega)) := by
      have h1 : (src.val.take 41)[k]'(by simp [src.property]; omega) =
          (xs.map word)[k]'(by simp [hxs, hk]) := by simp [hsrc]
      rw [List.getElem_take, List.getElem_map] at h1; exact h1
    obtain ⟨b1', hupd_b, hsame_b, hext_b⟩ := update_prefix b1 _ (word (xs[k]'(by omega))) hpos_b
    obtain ⟨a2', hupd_a, hsame_a, hext_a⟩ := update_prefix a2 _ (word (xs[k]'(by omega))) hpos_a
    have hnext := partition_take_succ pm xs k (by omega)
    obtain ⟨i1, hi1, hmask⟩ := mask_bit_eq pm k hpm (by omega)
    have hbody : wots_mt_unrank_active_loop1.body (word pm)
        { iter := iter src k, n := word (fuel + 1) } a2 b1
        (word (partitionByMask pm (xs.take k)).1.length)
        (word (partitionByMask pm (xs.take k)).2.length) =
        ok (cont ({ iter := iter src (k + 1), n := word fuel }, a2', b1',
          word (partitionByMask pm (xs.take (k + 1))).1.length,
          word (partitionByMask pm (xs.take (k + 1))).2.length)) := by
      unfold wots_mt_unrank_active_loop1.body
      rw [take_next_lt src k (fuel + 1) (by simp; omega) (by omega) (by omega), bind_ok]
      simp only [uncurry_apply_pair, Nat.add_sub_cancel, hch, hi1, hmask, hupd_b, hupd_a, Std.lift, bind_ok, hnext]
      have wp1 : (word (partitionByMask pm (xs.take k)).1.length : Usize).val =
          (partitionByMask pm (xs.take k)).1.length := wval (small (by omega))
      have wn2 : (word (partitionByMask pm (xs.take k)).2.length : Usize).val =
          (partitionByMask pm (xs.take k)).2.length := wval (small (by omega))
      cases hp : pm.testBit k
      · simp only [Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, core.convert.num.FromUsizeBool.from,
          List.length_append, List.length_singleton]
        rw [addW _ _ (by rw [wp1, valLit]; exact small (by omega)), wp1, valLit, Nat.add_zero, bind_ok,
            subW _ _ (by simp), valLit, valLit, bind_ok,
            addW _ _ (by rw [wn2, wval (small (by decide))]; exact small (by omega)),
            wn2, wval (small (by decide)), bind_ok]
      · simp only [↓reduceIte, show (1#u64 != 0#u64) = true by decide, core.convert.num.FromUsizeBool.from,
          List.length_append, List.length_singleton]
        rw [addW _ _ (by rw [wp1, valLit]; exact small (by omega)), wp1, valLit, bind_ok,
            subW _ _ (by simp), valLit, Nat.sub_self, bind_ok,
            addW _ _ (by rw [wn2, wval (small (by decide))]; exact small (by omega)),
            wn2, wval (small (by decide)), Nat.add_zero, bind_ok]
    unfold wots_mt_unrank_active_loop1; rw [loop.eq_1]; simp only [hbody, bind_ok]
    apply ih (k + 1) (by omega) a2' b1'
    · rw [hnext]; cases pm.testBit k
      · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hsame_b, hb]
      · simp only [↓reduceIte, List.length_append, List.length_singleton, List.map_append, List.map_singleton]
        rw [hext_b, hb]
    · rw [hnext]; cases pm.testBit k
      · simp only [Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_singleton, List.map_append, List.map_singleton]
        rw [hext_a, ha]
      · simp only [↓reduceIte]; rw [hsame_a, ha]

private theorem loop2_ok (pm : Nat) (hpm : pm < 2^64)
    (src : A U8 28#usize) (xs : List Nat) (hxs : xs.length = 27)
    (hsrc : src.val.take 27 = xs.map word) (hpop : maskPopcount pm 27 = 12)
    (fuel k : Nat) (hfk : k + fuel = 27)
    (a3 : A U8 16#usize) (b2 : A U8 13#usize)
    (hb : b2.val.take (partitionByMask pm (xs.take k)).1.length = (partitionByMask pm (xs.take k)).1.map word)
    (ha : a3.val.take (partitionByMask pm (xs.take k)).2.length = (partitionByMask pm (xs.take k)).2.map word) :
    ∃ a3' b2', wots_mt_unrank_active_loop2 { iter := iter src k, n := word fuel }
        (word pm) a3 b2
        (word (partitionByMask pm (xs.take k)).1.length)
        (word (partitionByMask pm (xs.take k)).2.length) =
      ok (a3', b2', 12#usize) ∧
      b2'.val.take 12 = (partitionByMask pm xs).1.map word ∧
      a3'.val.take 15 = (partitionByMask pm xs).2.map word := by
  have hspec := partitionByMask_spec pm xs
  rw [hxs, hpop] at hspec
  have hplen : (partitionByMask pm xs).1.length = 12 := hspec.2.1
  have hklen : (partitionByMask pm xs).2.length = 15 := by omega
  induction fuel generalizing k a3 b2 with
  | zero =>
    have hk : k = 27 := by omega
    subst hk
    rw [List.take_of_length_le (show xs.length ≤ 27 by omega)] at ha hb ⊢
    rw [hplen] at hb ⊢; rw [hklen] at ha ⊢
    unfold wots_mt_unrank_active_loop2; rw [loop.eq_1]; dsimp only
    unfold wots_mt_unrank_active_loop2.body
    rw [take_next_end src 27, bind_ok]
    exact ⟨a3, b2, by simp [sz (i := 12) (by decide)], hb, ha⟩
  | succ fuel ih =>
    have hk : k < 27 := by omega
    have hle := partition_take_le pm xs k
    have hpos_b : (partitionByMask pm (xs.take k)).1.length < (13#usize : Usize).val := by simp; omega
    have hpos_a : (partitionByMask pm (xs.take k)).2.length < (16#usize : Usize).val := by simp; omega
    have hch : elt src ⟨k, by simp; omega⟩ = word (xs[k]'(by omega)) := by
      have h1 : (src.val.take 27)[k]'(by simp [src.property]; omega) =
          (xs.map word)[k]'(by simp [hxs, hk]) := by simp [hsrc]
      rw [List.getElem_take, List.getElem_map] at h1; exact h1
    obtain ⟨b2', hupd_b, hsame_b, hext_b⟩ := update_prefix b2 _ (word (xs[k]'(by omega))) hpos_b
    obtain ⟨a3', hupd_a, hsame_a, hext_a⟩ := update_prefix a3 _ (word (xs[k]'(by omega))) hpos_a
    have hnext := partition_take_succ pm xs k (by omega)
    obtain ⟨i1, hi1, hmask⟩ := mask_bit_eq pm k hpm (by omega)
    have hbody : wots_mt_unrank_active_loop2.body (word pm)
        { iter := iter src k, n := word (fuel + 1) } a3 b2
        (word (partitionByMask pm (xs.take k)).1.length)
        (word (partitionByMask pm (xs.take k)).2.length) =
        ok (cont ({ iter := iter src (k + 1), n := word fuel }, a3', b2',
          word (partitionByMask pm (xs.take (k + 1))).1.length,
          word (partitionByMask pm (xs.take (k + 1))).2.length)) := by
      unfold wots_mt_unrank_active_loop2.body
      rw [take_next_lt src k (fuel + 1) (by simp; omega) (by omega) (by omega), bind_ok]
      simp only [uncurry_apply_pair, Nat.add_sub_cancel, hch, hi1, hmask, hupd_b, hupd_a, Std.lift, bind_ok, hnext]
      have wp2 : (word (partitionByMask pm (xs.take k)).1.length : Usize).val =
          (partitionByMask pm (xs.take k)).1.length := wval (small (by omega))
      have wn3 : (word (partitionByMask pm (xs.take k)).2.length : Usize).val =
          (partitionByMask pm (xs.take k)).2.length := wval (small (by omega))
      cases hp : pm.testBit k
      · simp only [Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, core.convert.num.FromUsizeBool.from,
          List.length_append, List.length_singleton]
        rw [addW _ _ (by rw [wp2, valLit]; exact small (by omega)), wp2, valLit, Nat.add_zero, bind_ok,
            subW _ _ (by simp), valLit, valLit, bind_ok,
            addW _ _ (by rw [wn3, wval (small (by decide))]; exact small (by omega)),
            wn3, wval (small (by decide)), bind_ok]
      · simp only [↓reduceIte, show (1#u64 != 0#u64) = true by decide, core.convert.num.FromUsizeBool.from,
          List.length_append, List.length_singleton]
        rw [addW _ _ (by rw [wp2, valLit]; exact small (by omega)), wp2, valLit, bind_ok,
            subW _ _ (by simp), valLit, Nat.sub_self, bind_ok,
            addW _ _ (by rw [wn3, wval (small (by decide))]; exact small (by omega)),
            wn3, wval (small (by decide)), Nat.add_zero, bind_ok]
    unfold wots_mt_unrank_active_loop2; rw [loop.eq_1]; simp only [hbody, bind_ok]
    apply ih (k + 1) (by omega) a3' b2'
    · rw [hnext]; cases pm.testBit k
      · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hsame_b, hb]
      · simp only [↓reduceIte, List.length_append, List.length_singleton, List.map_append, List.map_singleton]
        rw [hext_b, hb]
    · rw [hnext]; cases pm.testBit k
      · simp only [Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_singleton, List.map_append, List.map_singleton]
        rw [hext_a, ha]
      · simp only [↓reduceIte]; rw [hsame_a, ha]

private theorem loop3_ok (pm : Nat) (hpm : pm < 2^64)
    (src : A U8 16#usize) (xs : List Nat) (hxs : xs.length = 15)
    (hsrc : src.val.take 15 = xs.map word) (hpop : maskPopcount pm 15 = 9)
    (fuel k : Nat) (hfk : k + fuel = 15)
    (b3 : A U8 10#usize) (b4 : A U8 7#usize)
    (hb3 : b3.val.take (partitionByMask pm (xs.take k)).1.length = (partitionByMask pm (xs.take k)).1.map word)
    (hb4 : b4.val.take (partitionByMask pm (xs.take k)).2.length = (partitionByMask pm (xs.take k)).2.map word) :
    ∃ b3' b4', wots_mt_unrank_active_loop3 { iter := iter src k, n := word fuel }
        (word pm) b3 b4
        (word (partitionByMask pm (xs.take k)).1.length)
        (word (partitionByMask pm (xs.take k)).2.length) =
      ok (b3', b4', 9#usize, 6#usize) ∧
      b3'.val.take 9 = (partitionByMask pm xs).1.map word ∧
      b4'.val.take 6 = (partitionByMask pm xs).2.map word := by
  have hspec := partitionByMask_spec pm xs
  rw [hxs, hpop] at hspec
  have hplen : (partitionByMask pm xs).1.length = 9 := hspec.2.1
  have hklen : (partitionByMask pm xs).2.length = 6 := by omega
  induction fuel generalizing k b3 b4 with
  | zero =>
    have hk : k = 15 := by omega
    subst hk
    rw [List.take_of_length_le (show xs.length ≤ 15 by omega)] at hb3 hb4 ⊢
    rw [hplen] at hb3 ⊢; rw [hklen] at hb4 ⊢
    unfold wots_mt_unrank_active_loop3; rw [loop.eq_1]; dsimp only
    unfold wots_mt_unrank_active_loop3.body
    rw [take_next_end src 15, bind_ok]
    exact ⟨b3, b4, by simp [sz (i := 9) (by decide), sz (i := 6) (by decide)], hb3, hb4⟩
  | succ fuel ih =>
    have hk : k < 15 := by omega
    have hle := partition_take_le pm xs k
    have hpos_3 : (partitionByMask pm (xs.take k)).1.length < (10#usize : Usize).val := by simp; omega
    have hpos_4 : (partitionByMask pm (xs.take k)).2.length < (7#usize : Usize).val := by simp; omega
    have hch : elt src ⟨k, by simp; omega⟩ = word (xs[k]'(by omega)) := by
      have h1 : (src.val.take 15)[k]'(by simp [src.property]; omega) =
          (xs.map word)[k]'(by simp [hxs, hk]) := by simp [hsrc]
      rw [List.getElem_take, List.getElem_map] at h1; exact h1
    obtain ⟨b3', hupd_3, hsame_3, hext_3⟩ := update_prefix b3 _ (word (xs[k]'(by omega))) hpos_3
    obtain ⟨b4', hupd_4, hsame_4, hext_4⟩ := update_prefix b4 _ (word (xs[k]'(by omega))) hpos_4
    have hnext := partition_take_succ pm xs k (by omega)
    obtain ⟨i1, hi1, hmask⟩ := mask_bit_eq pm k hpm (by omega)
    have hbody : wots_mt_unrank_active_loop3.body (word pm)
        { iter := iter src k, n := word (fuel + 1) } b3 b4
        (word (partitionByMask pm (xs.take k)).1.length)
        (word (partitionByMask pm (xs.take k)).2.length) =
        ok (cont ({ iter := iter src (k + 1), n := word fuel }, b3', b4',
          word (partitionByMask pm (xs.take (k + 1))).1.length,
          word (partitionByMask pm (xs.take (k + 1))).2.length)) := by
      unfold wots_mt_unrank_active_loop3.body
      rw [take_next_lt src k (fuel + 1) (by simp; omega) (by omega) (by omega), bind_ok]
      simp only [uncurry_apply_pair, Nat.add_sub_cancel, hch, hi1, hmask, hupd_3, hupd_4, Std.lift, bind_ok, hnext]
      have wp3 : (word (partitionByMask pm (xs.take k)).1.length : Usize).val =
          (partitionByMask pm (xs.take k)).1.length := wval (small (by omega))
      have wp4 : (word (partitionByMask pm (xs.take k)).2.length : Usize).val =
          (partitionByMask pm (xs.take k)).2.length := wval (small (by omega))
      cases hp : pm.testBit k
      · simp only [Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, core.convert.num.FromUsizeBool.from,
          List.length_append, List.length_singleton]
        rw [addW _ _ (by rw [wp3, valLit]; exact small (by omega)), wp3, valLit, Nat.add_zero, bind_ok,
            subW _ _ (by simp), valLit, valLit, bind_ok,
            addW _ _ (by rw [wp4, wval (small (by decide))]; exact small (by omega)),
            wp4, wval (small (by decide)), bind_ok]
      · simp only [↓reduceIte, show (1#u64 != 0#u64) = true by decide, core.convert.num.FromUsizeBool.from,
          List.length_append, List.length_singleton]
        rw [addW _ _ (by rw [wp3, valLit]; exact small (by omega)), wp3, valLit, bind_ok,
            subW _ _ (by simp), valLit, Nat.sub_self, bind_ok,
            addW _ _ (by rw [wp4, wval (small (by decide))]; exact small (by omega)),
            wp4, wval (small (by decide)), Nat.add_zero, bind_ok]
    unfold wots_mt_unrank_active_loop3; rw [loop.eq_1]; simp only [hbody, bind_ok]
    apply ih (k + 1) (by omega) b3' b4'
    · rw [hnext]; cases pm.testBit k
      · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hsame_3, hb3]
      · simp only [↓reduceIte, List.length_append, List.length_singleton, List.map_append, List.map_singleton]
        rw [hext_3, hb3]
    · rw [hnext]; cases pm.testBit k
      · simp only [Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_singleton, List.map_append, List.map_singleton]
        rw [hext_4, hb4]
      · simp only [↓reduceIte]; rw [hsame_4, hb4]

/-! ## Part 4: Full `wots_mt_unrank_active` evaluation and `ValidActivePartition` -/

def activeList (d : Nat) : List Nat :=
  let m0 := specCnsLoop 63 23 (d % 2^57) 0
  let m1 := specCnsLoop 40 14 (d / 2^57 % 2^35) 0
  let m2 := specCnsLoop 26 12 (d / 2^92 % 2^24) 0
  let m3 := specCnsLoop 14 9  (d / 2^116 % 2^12) 0
  let k0 := (partitionByMask m0 (List.range 64)).2
  let (p1, k1) := partitionByMask m1 k0
  let (p2, k2) := partitionByMask m2 k1
  let (p3, k3) := partitionByMask m3 k2
  k3 ++ p3 ++ p2 ++ p1

private theorem slice_caps (d : Nat) :
    d % 2^57 < choose 64 23 ∧
    d / 2^57 % 2^35 < choose 41 14 ∧
    d / 2^92 % 2^24 < choose 27 12 ∧
    d / 2^116 % 2^12 < choose 15 9 := by
  have h := SlincsV2S1.s1_slice_capacities
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Review.Cns.choose_eq]; exact Nat.lt_trans (Nat.mod_lt _ (by decide)) h.1
  · rw [Review.Cns.choose_eq]; exact Nat.lt_trans (Nat.mod_lt _ (by decide)) h.2.1
  · rw [Review.Cns.choose_eq]; exact Nat.lt_trans (Nat.mod_lt _ (by decide)) h.2.2.1
  · rw [Review.Cns.choose_eq]; exact Nat.lt_trans (Nat.mod_lt _ (by decide)) h.2.2.2.1

/-- Unconditional evaluation of the unmodified extracted Rust function
    `rust_active.wots_mt_unrank_active` for every 16-byte digest `x`. -/
theorem active_eval (x : Leaf) :
    let d := SlincsV2Prob.bytes16ToNat (bytes x)
    ∃ out : A U8 41#usize,
      wots_mt_unrank_active x = ok out ∧
      out.val = (activeList d).map word := by
  intro d
  have hcap := slice_caps d
  set m0 := specCnsLoop 63 23 (d % 2^57) 0
  set m1 := specCnsLoop 40 14 (d / 2^57 % 2^35) 0
  set m2 := specCnsLoop 26 12 (d / 2^92 % 2^24) 0
  set m3 := specCnsLoop 14 9  (d / 2^116 % 2^12) 0
  have hm0 : m0 < 2^64 := specCnsLoop_lt64 63 23 _ 0 (by decide) (by decide)
  have hm1 : m1 < 2^64 := specCnsLoop_lt64 40 14 _ 0 (by decide) (by decide)
  have hm2 : m2 < 2^64 := specCnsLoop_lt64 26 12 _ 0 (by decide) (by decide)
  have hm3 : m3 < 2^64 := specCnsLoop_lt64 14 9  _ 0 (by decide) (by decide)
  have hp0 : maskPopcount m0 64 = 23 := specCnsLoop_pop 63 23 _ (by decide) hcap.1
  have hp1 : maskPopcount m1 41 = 14 := specCnsLoop_pop 40 14 _ (by decide) hcap.2.1
  have hp2 : maskPopcount m2 27 = 12 := specCnsLoop_pop 26 12 _ (by decide) hcap.2.2.1
  have hp3 : maskPopcount m3 15 = 9  := specCnsLoop_pop 14 9  _ (by decide) hcap.2.2.2
  have hs0 := partitionByMask_spec m0 (List.range 64)
  simp only [List.length_range, hp0] at hs0
  have hk0_len : (partitionByMask m0 (List.range 64)).2.length = 41 := by omega
  have hs1 := partitionByMask_spec m1 (partitionByMask m0 (List.range 64)).2
  dsimp only at hs1; rw [hk0_len, hp1] at hs1
  have hp1_len : (partitionByMask m1 (partitionByMask m0 (List.range 64)).2).1.length = 14 := hs1.2.1
  have hk1_len : (partitionByMask m1 (partitionByMask m0 (List.range 64)).2).2.length = 27 := by omega
  have hs2 := partitionByMask_spec m2 (partitionByMask m1 (partitionByMask m0 (List.range 64)).2).2
  dsimp only at hs2; rw [hk1_len, hp2] at hs2
  have hp2_len : (partitionByMask m2 (partitionByMask m1 (partitionByMask m0 (List.range 64)).2).2).1.length = 12 := hs2.2.1
  have hk2_len : (partitionByMask m2 (partitionByMask m1 (partitionByMask m0 (List.range 64)).2).2).2.length = 15 := by omega
  have hs3 := partitionByMask_spec m3 (partitionByMask m2 (partitionByMask m1 (partitionByMask m0 (List.range 64)).2).2).2
  dsimp only at hs3; rw [hk2_len, hp3] at hs3
  have hp3_len : (partitionByMask m3 (partitionByMask m2 (partitionByMask m1 (partitionByMask m0 (List.range 64)).2).2).2).1.length = 9 := hs3.2.1
  have hk3_len : (partitionByMask m3 (partitionByMask m2 (partitionByMask m1 (partitionByMask m0 (List.range 64)).2).2).2).2.length = 6 := by omega
  obtain ⟨a11, hl0, ha11⟩ := loop0_ok m0 hm0 hp0 64 0 (by decide) (Std.Array.repeat 42#usize 0#u8) (by simp [partitionByMask, partitionByMask.go])
  obtain ⟨a21, b11, hl1, hb11, ha21⟩ := loop1_ok m1 hm1 a11 _ hk0_len ha11 hp1 41 0 (by decide)
    (Std.Array.repeat 28#usize 0#u8) (Std.Array.repeat 15#usize 0#u8)
    (by simp [partitionByMask, partitionByMask.go]) (by simp [partitionByMask, partitionByMask.go])
  obtain ⟨a31, b21, hl2, hb21, ha31⟩ := loop2_ok m2 hm2 a21 _ hk1_len ha21 hp2 27 0 (by decide)
    (Std.Array.repeat 16#usize 0#u8) (Std.Array.repeat 13#usize 0#u8)
    (by simp [partitionByMask, partitionByMask.go]) (by simp [partitionByMask, partitionByMask.go])
  obtain ⟨b31, b41, hl3, hb31, hb41⟩ := loop3_ok m3 hm3 a31 _ hk2_len ha31 hp3 15 0 (by decide)
    (Std.Array.repeat 10#usize 0#u8) (Std.Array.repeat 7#usize 0#u8)
    (by simp [partitionByMask, partitionByMask.go]) (by simp [partitionByMask, partitionByMask.go])
  have henum {n : Usize} (a : A U8 n) :
      core.iter.traits.iterator.Iterator.enumerate.trait_default
        (core.iter.traits.iterator.IteratorSliceIter U8) ⟨a.to_slice, 0⟩ = ok (iter a 0) := by
    have e := init a; rw [core.slice.Slice.iter, bind_ok] at e; exact e
  obtain ⟨s3, back0, hw0, hs3_len, hback0⟩ := write (Std.Array.repeat 41#usize 0#u8) 0#usize 6#usize (by simp) (by simp)
  have hcp0 := cp s3 (part b41.to_slice 0 6) (by simp [hs3_len])
  obtain ⟨s6, back1, hw1, hs6_len, hback1⟩ := write (back0 (part b41.to_slice 0 6)) 6#usize 15#usize (by simp) (by simp)
  have hcp1 := cp s6 (part b31.to_slice 0 9) (by simp [hs6_len])
  obtain ⟨s9, back2, hw2, hs9_len, hback2⟩ := write (back1 (part b31.to_slice 0 9)) 15#usize 27#usize (by simp) (by simp)
  have hcp2 := cp s9 (part b21.to_slice 0 12) (by simp [hs9_len])
  obtain ⟨s12, back3, hw3, hs12_len, hback3⟩ := write (back2 (part b21.to_slice 0 12)) 27#usize 41#usize (by simp) (by simp)
  have hcp3 := cp s12 (part b11.to_slice 0 14) (by simp [hs12_len])
  refine ⟨back3 (part b11.to_slice 0 14), ?_, ?_⟩
  · unfold wots_mt_unrank_active
    rw [wots_mt_unrank_masks, Cns.masks x, bind_ok]
    simp only [uncurry_apply_pair]
    simp only [partitionByMask, partitionByMask.go, List.take_zero, List.length_nil] at hl0 hl1 hl2 hl3
    rw [sz (i := 0) (by decide)] at hl0 hl1 hl2 hl3
    rw [sz (i := 41) (by decide)] at hl1
    rw [sz (i := 27) (by decide)] at hl2
    rw [sz (i := 15) (by decide)] at hl3
    rw [hl0, bind_ok]
    simp only [uncurry_apply_pair, Std.lift, bind_ok, core.slice.Slice.iter, henum,
      core.iter.traits.iterator.Iterator.take.trait_default,
      core.iter.traits.iterator.Iterator.take.default]
    rw [hl1, bind_ok]
    simp only [uncurry_apply_pair]
    rw [hl2, bind_ok]
    simp only [uncurry_apply_pair]
    rw [hl3, bind_ok]
    have hmt : massert True = ok () := rfl
    simp only [uncurry_apply_pair, hmt, bind_ok, hw0, hw1, hw2, hw3,
      leftA b41 6#usize (by simp), leftA b31 9#usize (by simp),
      leftA b21 12#usize (by simp), leftA b11 14#usize (by simp),
      valLit, hcp0, hcp1, hcp2, hcp3]
  · rw [hback3, hback2, hback1, hback0]
    simp only [part_val, List.drop_zero, Std.Array.to_slice, Slice.from_val, valLit, hb41, hb31, hb21, hb11]
    have hrep : (Std.Array.repeat 41#usize 0#u8).val = List.replicate 41 0#u8 := by simp [Std.Array.repeat]
    rw [hrep, setSlice_four _ _ _ _ (by simp [hk3_len]) (by simp [hp3_len]) (by simp [hp2_len]) (by simp [hp1_len])]
    simp only [activeList, List.map_append]; rfl

private theorem mixedList_eq_maskList (x k r : Nat) (hx : x ≤ 63) (hk : 1 ≤ k) (hk' : k ≤ x + 1)
    (small : k ≤ 23) (hr : r < choose (x + 1) k) :
    Review.Cns.mixedList x k r = maskList (specCnsLoop x k r 0) 0 (x + 1) := by
  unfold Review.Cns.mixedList
  rw [maskList_zero]
  have h := runCnsMixed_eq_spec (x0 := x) (m0 := k) (r := r) hx hk hk' small hr
  simp only [h]

/-- Exact link between unmodified extracted `rust_active.wots_mt_unrank_active` and
    `BlincsVerifyImpl.ValidActivePartition` for the published byte-game step vector
    `verStepOf (packed H D) (bytes x)`. -/
theorem active_valid (H : SlincsV2Prob.Capped.Short)
    (D : SlincsV2Prob.Sample.Seed → List UInt8 → SlincsV2Prob.Sample.Seed) (x : Leaf) :
    ∃ (out : A U8 41#usize) (h64 : ∀ i : Fin 41, (elt out i).val < 64),
      wots_mt_unrank_active x = ok out ∧
      ValidActivePartition (SlincsV2EndToEnd.verStepOf (SlincsV2Prob.Capped.packed H D) (bytes x))
        (fun i => ⟨(elt out i).val, h64 i⟩) := by
  set d := SlincsV2Prob.bytes16ToNat (bytes x)
  obtain ⟨out, heval, hout⟩ := active_eval x
  have hcap := slice_caps d
  set m0 := specCnsLoop 63 23 (d % 2^57) 0
  set m1 := specCnsLoop 40 14 (d / 2^57 % 2^35) 0
  set m2 := specCnsLoop 26 12 (d / 2^92 % 2^24) 0
  set m3 := specCnsLoop 14 9  (d / 2^116 % 2^12) 0
  set p0 := (partitionByMask m0 (List.range 64)).1
  set k0 := (partitionByMask m0 (List.range 64)).2
  set p1 := (partitionByMask m1 k0).1
  set k1 := (partitionByMask m1 k0).2
  set p2 := (partitionByMask m2 k1).1
  set k2 := (partitionByMask m2 k1).2
  set p3 := (partitionByMask m3 k2).1
  set k3 := (partitionByMask m3 k2).2
  have hp0 : maskPopcount m0 64 = 23 := specCnsLoop_pop 63 23 _ (by decide) hcap.1
  have hp1 : maskPopcount m1 41 = 14 := specCnsLoop_pop 40 14 _ (by decide) hcap.2.1
  have hp2 : maskPopcount m2 27 = 12 := specCnsLoop_pop 26 12 _ (by decide) hcap.2.2.1
  have hp3 : maskPopcount m3 15 = 9  := specCnsLoop_pop 14 9  _ (by decide) hcap.2.2.2
  have hs0 := partitionByMask_spec m0 (List.range 64)
  dsimp only at hs0; simp only [List.length_range, hp0] at hs0
  have hnd0 := hs0.2.2.2 List.nodup_range
  have hk0_len : k0.length = 41 := by have h1 := hs0.1; have h2 := hs0.2.1; change p0.length + k0.length = 64 at h1; change p0.length = 23 at h2; omega
  have hs1 := partitionByMask_spec m1 k0
  dsimp only at hs1; rw [hk0_len, hp1] at hs1
  have hnd1 := hs1.2.2.2 hnd0.2.1
  have hp1_len : p1.length = 14 := hs1.2.1
  have hk1_len : k1.length = 27 := by have h1 := hs1.1; change p1.length + k1.length = 41 at h1; omega
  have hs2 := partitionByMask_spec m2 k1
  dsimp only at hs2; rw [hk1_len, hp2] at hs2
  have hnd2 := hs2.2.2.2 hnd1.2.1
  have hp2_len : p2.length = 12 := hs2.2.1
  have hk2_len : k2.length = 15 := by have h1 := hs2.1; change p2.length + k2.length = 27 at h1; omega
  have hs3 := partitionByMask_spec m3 k2
  dsimp only at hs3; rw [hk2_len, hp3] at hs3
  have hnd3 := hs3.2.2.2 hnd2.2.1
  have hp3_len : p3.length = 9 := hs3.2.1
  have hk3_len : k3.length = 6 := by have h1 := hs3.1; change p3.length + k3.length = 15 at h1; omega
  have hmem_k0 : ∀ c ∈ k0, c < 64 := fun c hc => List.mem_range.mp ((hs0.2.2.1 c).mpr (Or.inr hc))
  have hmem_p1 : ∀ c ∈ p1, c ∈ k0 := fun c hc => (hs1.2.2.1 c).mpr (Or.inl hc)
  have hmem_k1 : ∀ c ∈ k1, c ∈ k0 := fun c hc => (hs1.2.2.1 c).mpr (Or.inr hc)
  have hmem_p2 : ∀ c ∈ p2, c ∈ k1 := fun c hc => (hs2.2.2.1 c).mpr (Or.inl hc)
  have hmem_k2 : ∀ c ∈ k2, c ∈ k1 := fun c hc => (hs2.2.2.1 c).mpr (Or.inr hc)
  have hmem_p3 : ∀ c ∈ p3, c ∈ k2 := fun c hc => (hs3.2.2.1 c).mpr (Or.inl hc)
  have hmem_k3 : ∀ c ∈ k3, c ∈ k2 := fun c hc => (hs3.2.2.1 c).mpr (Or.inr hc)
  have hact_eq : activeList d = k3 ++ p3 ++ p2 ++ p1 := rfl
  have hact_len : (k3 ++ p3 ++ p2 ++ p1).length = 41 := by simp [hk3_len, hp3_len, hp2_len, hp1_len]
  have hact_lt : ∀ c ∈ k3 ++ p3 ++ p2 ++ p1, c < 64 := by
    intro c hc
    simp only [List.mem_append] at hc
    rcases hc with ((hc | hc) | hc) | hc
    · exact hmem_k0 c (hmem_k1 c (hmem_k2 c (hmem_k3 c hc)))
    · exact hmem_k0 c (hmem_k1 c (hmem_k2 c (hmem_p3 c hc)))
    · exact hmem_k0 c (hmem_k1 c (hmem_p2 c hc))
    · exact hmem_k0 c (hmem_p1 c hc)
  have hact_nd : (k3 ++ p3 ++ p2 ++ p1).Nodup := by
    rw [List.nodup_append, List.nodup_append, List.nodup_append]
    refine ⟨⟨⟨hnd3.2.1, hnd3.1, fun c hc3 d hd3 heq => by subst heq; exact hnd3.2.2 c hd3 hc3⟩, hnd2.1, ?_⟩, hnd1.1, ?_⟩
    · intro c hc d hp2m heq; subst heq
      rcases List.mem_append.mp hc with h | h
      · exact hnd2.2.2 c hp2m (hmem_k3 c h)
      · exact hnd2.2.2 c hp2m (hmem_p3 c h)
    · intro c hc d hp1m heq; subst heq
      simp only [List.mem_append] at hc
      rcases hc with (h | h) | h
      · exact hnd1.2.2 c hp1m (hmem_k2 c (hmem_k3 c h))
      · exact hnd1.2.2 c hp1m (hmem_k2 c (hmem_p3 c h))
      · exact hnd1.2.2 c hp1m (hmem_p2 c h)
  have helt : ∀ i : Fin 41, (elt out i).val = (k3 ++ p3 ++ p2 ++ p1)[i.val]'(by omega) := by
    intro i
    have hmap : out.val = (k3 ++ p3 ++ p2 ++ p1).map word := by rw [hout, ← hact_eq]
    have h1 : out.val[i.val]'(by rw [out.property]; exact i.isLt) =
        ((k3 ++ p3 ++ p2 ++ p1).map word)[i.val]'(by rw [List.length_map, hact_len]; exact i.isLt) := by
      simp only [hmap]
    rw [List.getElem_map] at h1
    change (out.val[i.val]'(by rw [out.property]; exact i.isLt)).val = _
    rw [h1]
    exact wval (show _ < 256 by have := hact_lt _ (List.getElem_mem (l := k3 ++ p3 ++ p2 ++ p1) (n := i.val) (by omega)); omega)
  have h64 : ∀ i : Fin 41, (elt out i).val < 64 := fun i => by
    rw [helt i]; exact hact_lt _ (List.getElem_mem _)
  -- Step vector equivalence via `mergeBucketAt_partition`
  have hsteps : (SlincsV2Prob.Capped.packed H D).wotsVerSteps (bytes x) =
      (List.range 64).map (fun c =>
        if c ∈ p0 then 0 else if c ∈ p1 then 1 else if c ∈ p2 then 2 else if c ∈ p3 then 3 else 4) := by
    rw [← Review.Cns.encoded H D (bytes x)]
    unfold Review.Cns.fromMasks
    rw [mixedList_eq_maskList 63 23 _ (by decide) (by decide) (by decide) (by decide) hcap.1,
        mixedList_eq_maskList 40 14 _ (by decide) (by decide) (by decide) (by decide) hcap.2.1,
        mixedList_eq_maskList 26 12 _ (by decide) (by decide) (by decide) (by decide) hcap.2.2.1,
        mixedList_eq_maskList 14 9  _ (by decide) (by decide) (by decide) (by decide) hcap.2.2.2]
    have hrep : List.replicate 6 4 = k3.map (fun _ => 4) := by
      rw [List.map_const', hk3_len]
    rw [hrep]
    have hm3_eq : SlincsV2S1.mergeBucketAt 3 0 15 (maskList m3 0 15) (k3.map (fun _ => 4)) =
        k2.map (fun c => if c ∈ p3 then 3 else 4) := by
      have h := mergeBucketAt_partition 3 m3 0 k2 (fun _ => 4) hnd2.2.1; rw [hk2_len] at h; exact h
    have hm2_eq : SlincsV2S1.mergeBucketAt 2 0 27 (maskList m2 0 27)
        (k2.map (fun c => if c ∈ p3 then 3 else 4)) =
        k1.map (fun c => if c ∈ p2 then 2 else if c ∈ p3 then 3 else 4) := by
      have h := mergeBucketAt_partition 2 m2 0 k1 (fun c => if c ∈ p3 then 3 else 4) hnd1.2.1; rw [hk1_len] at h; exact h
    have hm1_eq : SlincsV2S1.mergeBucketAt 1 0 41 (maskList m1 0 41)
        (k1.map (fun c => if c ∈ p2 then 2 else if c ∈ p3 then 3 else 4)) =
        k0.map (fun c => if c ∈ p1 then 1 else if c ∈ p2 then 2 else if c ∈ p3 then 3 else 4) := by
      have h := mergeBucketAt_partition 1 m1 0 k0 (fun c => if c ∈ p2 then 2 else if c ∈ p3 then 3 else 4) hnd0.2.1; rw [hk0_len] at h; exact h
    have hm0_eq : SlincsV2S1.mergeBucketAt 0 0 64 (maskList m0 0 64)
        (k0.map (fun c => if c ∈ p1 then 1 else if c ∈ p2 then 2 else if c ∈ p3 then 3 else 4)) =
        (List.range 64).map (fun c => if c ∈ p0 then 0 else if c ∈ p1 then 1 else if c ∈ p2 then 2 else if c ∈ p3 then 3 else 4) := by
      have h := mergeBucketAt_partition 0 m0 0 (List.range 64)
        (fun c => if c ∈ p1 then 1 else if c ∈ p2 then 2 else if c ∈ p3 then 3 else 4) List.nodup_range
      simp only [List.length_range] at h; exact h
    change SlincsV2S1.mergeBucketAt 0 0 64 (maskList m0 0 64)
      (SlincsV2S1.mergeBucketAt 1 0 41 (maskList m1 0 41)
        (SlincsV2S1.mergeBucketAt 2 0 27 (maskList m2 0 27)
          (SlincsV2S1.mergeBucketAt 3 0 15 (maskList m3 0 15) (k3.map (fun _ => 4))))) = _
    rw [hm3_eq, hm2_eq, hm1_eq, hm0_eq]
  have hval : ∀ c : Fin 64,
      SlincsV2EndToEnd.verStepOf (SlincsV2Prob.Capped.packed H D) (bytes x) c =
      (if c.val ∈ p0 then 0 else if c.val ∈ p1 then 1 else if c.val ∈ p2 then 2 else if c.val ∈ p3 then 3 else 4) := by
    intro c
    unfold SlincsV2EndToEnd.verStepOf
    simp only [hsteps, List.getElem_map, List.getElem_range]
  refine ⟨out, h64, heval, ?_⟩
  constructor
  · intro i j hij
    have hval_eq : (k3 ++ p3 ++ p2 ++ p1)[i.val]'(by omega) = (k3 ++ p3 ++ p2 ++ p1)[j.val]'(by omega) := by
      have := congrArg Fin.val hij
      dsimp only at this
      rw [helt i, helt j] at this; exact this
    exact Fin.ext ((List.Nodup.getElem_inj_iff hact_nd).mp hval_eq)
  · intro i hi
    rw [hval]
    have hmem : (elt out i).val ∈ k3 := by
      rw [helt i]
      rw [List.getElem_append_left (by simp [hk3_len]; omega),
          List.getElem_append_left (by simp [hk3_len]; omega),
          List.getElem_append_left (by simp [hk3_len]; omega)]
      exact List.getElem_mem _
    have hn3 : (elt out i).val ∉ p3 := fun h => hnd3.2.2 _ h hmem
    have hn2 : (elt out i).val ∉ p2 := fun h => hnd2.2.2 _ h (hmem_k3 _ hmem)
    have hn1 : (elt out i).val ∉ p1 := fun h => hnd1.2.2 _ h (hmem_k2 _ (hmem_k3 _ hmem))
    have hn0 : (elt out i).val ∉ p0 := fun h => hnd0.2.2 _ h (hmem_k1 _ (hmem_k2 _ (hmem_k3 _ hmem)))
    simp [hn0, hn1, hn2, hn3]
  · intro i hi1 hi2
    rw [hval]
    have hmem : (elt out i).val ∈ p3 := by
      rw [helt i]
      rw [List.getElem_append_left (by simp [hk3_len, hp3_len]; omega),
          List.getElem_append_left (by simp [hk3_len, hp3_len]; omega),
          List.getElem_append_right (by simp [hk3_len]; omega)]
      exact List.getElem_mem _
    have hn2 : (elt out i).val ∉ p2 := fun h => hnd2.2.2 _ h (hmem_p3 _ hmem)
    have hn1 : (elt out i).val ∉ p1 := fun h => hnd1.2.2 _ h (hmem_k2 _ (hmem_p3 _ hmem))
    have hn0 : (elt out i).val ∉ p0 := fun h => hnd0.2.2 _ h (hmem_k1 _ (hmem_k2 _ (hmem_p3 _ hmem)))
    simp [hn0, hn1, hn2, hmem]
  · intro i hi1 hi2
    rw [hval]
    have hmem : (elt out i).val ∈ p2 := by
      rw [helt i]
      rw [List.getElem_append_left (by simp [hk3_len, hp3_len, hp2_len]; omega),
          List.getElem_append_right (by simp [hk3_len, hp3_len]; omega)]
      exact List.getElem_mem _
    have hn1 : (elt out i).val ∉ p1 := fun h => hnd1.2.2 _ h (hmem_p2 _ hmem)
    have hn0 : (elt out i).val ∉ p0 := fun h => hnd0.2.2 _ h (hmem_k1 _ (hmem_p2 _ hmem))
    simp [hn0, hn1, hmem]
  · intro i hi1
    rw [hval]
    have hmem : (elt out i).val ∈ p1 := by
      rw [helt i]
      rw [List.getElem_append_right (by simp [hk3_len, hp3_len, hp2_len]; omega)]
      exact List.getElem_mem _
    have hn0 : (elt out i).val ∉ p0 := fun h => hnd0.2.2 _ h (hmem_p1 _ hmem)
    simp [hn0, hmem]
  · intro c hnone
    rw [hval]
    have hc_not_act : c.val ∉ k3 ++ p3 ++ p2 ++ p1 := by
      intro hmem
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem
      have hi : idx < 41 := by omega
      have hbad := hnone ⟨idx, hi⟩
      apply hbad
      apply Fin.ext
      dsimp only
      rw [helt ⟨idx, hi⟩]
      exact hget
    have hc_p0 : c.val ∈ p0 := by
      have hrange : c.val ∈ List.range 64 := List.mem_range.mpr c.isLt
      rcases (hs0.2.2.1 c.val).mp hrange with hp0m | hk0m
      · exact hp0m
      · exfalso; apply hc_not_act
        simp only [List.mem_append]
        rcases (hs1.2.2.1 c.val).mp hk0m with hp1m | hk1m
        · exact Or.inr hp1m
        · rcases (hs2.2.2.1 c.val).mp hk1m with hp2m | hk2m
          · exact Or.inl (Or.inr hp2m)
          · rcases (hs3.2.2.1 c.val).mp hk2m with hp3m | hk3m
            · exact Or.inl (Or.inl (Or.inr hp3m))
            · exact Or.inl (Or.inl (Or.inl hk3m))
    simp [hc_p0]

end Source.Active

#print axioms Source.Active.active_eval
#print axioms Source.Active.active_valid
