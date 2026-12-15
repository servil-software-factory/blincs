import Eight
open Aeneas Aeneas.Std Result ControlFlow BlincsVerifyImpl rust_bin.coding
open Source.Desktop.Unrank
namespace Source.Const

theorem eightStores (m : Nat) (hm : m < 2^64) (hp : maskPopcount m 64 = 23)
    (r k : Nat) (hk : k+r = 8) (a : A49) (ha : a.val.take (survivors m k).length = (survivors m k).map word) :
    ∃ b, @wots_mt_unrank_active_loop0 data (Fast.spanR k 8) a (word (survivors m k).length)
      (~~~(word m : U64)) = ok (b,41#usize) ∧
      b.val.take 41 = (partitionByMask m (List.range 64)).2.map word := by
  induction r generalizing k a with
  | zero =>
    have : k = 8 := by omega
    subst k
    rw [atEnd m hp] at ha ⊢
    refine ⟨a,?_,ha⟩
    unfold wots_mt_unrank_active_loop0;rw [loop.eq_1]
    simp only [wots_mt_unrank_active_loop0.body,Fast.stop,bind_ok,uncurry_apply_pair,sz (i := 41) (by decide)]
  | succ r ih =>
    obtain ⟨z,step,hz⟩ := store m k hm (by omega) hp a ha
    obtain ⟨b,e,hb⟩ := ih (k+1) (by omega) z hz
    refine ⟨b,?_,hb⟩
    unfold wots_mt_unrank_active_loop0;rw [loop.eq_1];simp only [step,bind_ok];exact e

/-- All input digests, not a corpus of vectors. Compare the two independent
    extracted programs after discharging the speculative paired Pascal step,
    direct rank lookup, eight overlapping word stores and the 41-byte tail. -/
theorem active (x : Leaf) :
    @wots_mt_unrank_active data x = rust_active.wots_mt_unrank_active x := by
  let d := SlincsV2Prob.bytes16ToNat (bytes x)
  let m := specCnsLoop 63 23 (d % 2^57) 0
  have small : m < 2^64 := specCnsLoop_lt64 63 23 _ 0 (by decide) (by decide)
  have pop : maskPopcount m 64 = 23 := specCnsLoop_pop 63 23 _ (by decide) (slice_caps d).1
  obtain ⟨a,host,e1⟩ := eightStores m small pop 8 0 rfl (.repeat _ 0#u8)
    (by simp [survivors,partitionByMask,partitionByMask.go])
  obtain ⟨b,plain,e2⟩ := plainPrefix m small pop 64 0 rfl (.repeat _ 0#u8)
    (by simp [partitionByMask,partitionByMask.go])
  have eq := common a b (e1.trans e2.symm)
  have z : (word (survivors m 0).length : Usize) = 0#usize := rfl
  rw [z,Fast.spanR,sz (i := 0) (by decide),sz (i := 8) (by decide)] at host
  change rust_active.wots_mt_unrank_active_loop0 ⟨0#usize,64#usize⟩ (word m)
    (.repeat _ 0#u8) 0#usize = _ at plain
  rw [refold,input_ok,standalone]
  dsimp only [m,d] at host plain
  simp only [standard,rust_active.wots_mt_unrank_masks,Cns.masks,unpack,Std.lift,host,plain,
    uncurry_apply_pair,bind_ok]
  exact eq _ _ _

theorem exactTables : Fast.TableLaw lookup := funext active
end Source.Const
#print axioms Source.Const.eightStores
#print axioms Source.Const.active
#print axioms Source.Const.exactTables
