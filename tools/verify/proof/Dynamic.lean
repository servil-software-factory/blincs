import Level
open Aeneas Aeneas.Std Result ControlFlow rust_farms
open SlincsV2EndToEnd SlincsV2Prob Sample Capped
namespace Source.Desktop.Farm

/-- All calls to gen_wots_leaves_tile process exactly 256 leaves. Capture and
    no-capture use different preconditions but the same implementation. -/
structure Tiles (t : TileOps) (P : Prim Msg) : Prop where
  capture : ∀ (sc : Tile) (sk : params.SecretKey) (p : Key) (l : Fin 3) (tree u : Nat)
      (m : Leaf) (w : S U8) (a : S Leaf),
    Space sc → l.val < 2 → tree < 2^22 → u < 256 → w.val.length = 1024 → a.val.length = 256 →
    let k := bytes sk.sk_seed
    ∃ sc' sw z, t.tile sc sk ⟨p⟩ ⟨p⟩ (word l.val) (word tree) 0#u16 256#usize (some (word u,m,w)) a =
      ok (sc',some (word u,m,sw),z) ∧ Space sc' ∧
      sw.val.map byte = otsBytes P k (bytes p) l tree u (bytes m) ∧
      z.val = line 256 (cells (tileLeaf P k (bytes p) l tree))
  upper : ∀ (sc : Tile) (sk : params.SecretKey) (p : Key) (start : Nat) (a : S Leaf),
    Space sc → start+256 ≤ 16384 → a.val.length = 256 →
    ∃ sc' z, t.tile sc sk ⟨p⟩ ⟨p⟩ 2#u8 0#u32 (word start) 256#usize none a = ok (sc',none,z) ∧
      Space sc' ∧ z.val = line 256 (fun i => cells (tileLeaf P (bytes sk.sk_seed) (bytes p) 2 0) (start+i))

namespace Dyn
abbrev Left := A Leaf 256#usize
abbrev Right := A Leaf 128#usize
def even (n : Nat) := decide (n % 2 = 0)
def live (r : Nat) (f : Nat → Leaf) (a : Left) (b : Right) : Prop :=
  if even r then Run a.val 0 (2^r) f else Run b.val 0 (2^r) f

theorem toggle (r : Nat) : (!even (r+1)) = even r := by
  unfold even;apply Bool.eq_iff_iff.mpr;simp;omega

theorem halve (w : Nat) (h : w ≤ 128) :
    (word (2*w) : Usize) / 2#usize = ok (word w : Usize) := by
  rw [divW _ _ (by simp),valLit,wval (small (by omega)),Nat.mul_div_cancel_left _ (by decide)]

theorem inc (h : Nat) (hh : h < 16384) :
    (word h : Usize) + 1#usize = ok (word (h+1) : Usize) := by
  rw [addW _ _ (by rw [wval (small (by omega)),valLit];exact small (by omega)),wval (small (by omega)),valLit]

theorem shift (u h : Nat) (hu : u < 2^16) (hh : h < 16) :
    (word u : Usize) >>> (word h : Usize) = ok (word (u/2^h) : Usize) := by
  have hd : h < UScalarTy.Usize.numBits := by
    rcases System.Platform.numBits_eq with e|e <;> rw [UScalarTy.Usize_numBits_eq,e] <;> omega
  rw [shr _ _ (by rw [wval (small (by omega))];exact hd),wval (small (by omega)),
    wval (small (by omega)),Nat.shiftRight_eq_div_pow]

variable {H : Short} [v : VectorOps]

/-- One back edge of the actual `build_dyn_layer_256_loop` including the
    OnCore/Bulk dispatch, the copy, one checked SIMD batch and both writebacks. -/
theorem advance (seq : Sequential v H) (D : Long) (p : Key) (k : Seed) (l : Fin 3)
    (t u h r : Nat) (ht : t < 2^22) (hu : u < 256) (hh : h+(r+1) = 8)
    (auth : S U8) (a : Left) (b : Right)
    (ha : live (r+1) (cells (stage (packed H D) k (bytes p) l t h)) a b)
    (hwt : Written ((packed H D).htNode (bytes p) l.val t) (tileLeaf (packed H D) k (bytes p) l t) u h auth) :
    ∃ au a' b', one_time.build_dyn_layer_256_loop.body ⟨p⟩ ⟨p⟩ (word l.val) (word t) (word u)
      (Fast.spanR h 8) auth a b (word (2^(r+1))) (even (r+1)) =
      ok (cont (Fast.spanR (h+1) 8,au,a',b',word (2^r),even r)) ∧
    live r (cells (stage (packed H D) k (bytes p) l t (h+1))) a' b' ∧
    Written ((packed H D).htNode (bytes p) l.val t) (tileLeaf (packed H D) k (bytes p) l t) u (h+1) au := by
  have wh : 2^r ≤ 128 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : r ≤ 7)
  have ih : u/2^h < 2*2^r := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos h),← Nat.pow_succ',← Nat.pow_add,
      show r+1+h = 8 by omega];exact hu
  have hb : u / 2^h < 2^30 := by omega
  have he : (if (word (2^r) : Usize) >= 128#usize then ok (engine.HashEngine.mk p) else ok ⟨p⟩) =
      ok ⟨p⟩ := by simp
  have hn : 2^(r+1) = 2*2^r := Nat.pow_succ' ..
  unfold live at ha;rw [hn] at ha
  by_cases z : even (r+1) = true
  · rw [ite_eq_left z] at ha
    obtain ⟨au,b',ua,nb,c⟩ := hop (n := 256#usize) (m := 128#usize) seq D p k l t u h (2^r) ht (by omega) (Nat.two_pow_pos _)
      (by rw [valLit];omega) wh wh ih auth a b ha hwt
    refine ⟨au,a,b',?_,?_,ua⟩
    · have er : even r = false := by rw [← toggle r,z];rfl
      simp only [one_time.build_dyn_layer_256_loop.body,Fast.next _ _ (by omega : h < 8) (by decide),
        hn,halve _ wh,inc h (by omega),try8 _ (show h+1 < 256 by omega),core.result.Result.expect,
        shift u h (by omega) (by omega),bind_ok,uncurry_apply_pair,Std.lift,Lookup.sibling _ hb,he,
        z,er,↓reduceIte]
      have eq := c (fun w out => (w,a,out))
      simp only [move,Std.lift,bind_ok] at eq
      rw [eq,bind_ok];rfl
    · simp only [live,← toggle r,z,Bool.not_true,Bool.false_eq_true,↓reduceIte];exact nb
  · have nz := Bool.eq_false_iff.mpr z
    rw [ite_eq_right z] at ha
    have hcap : 2*2^r ≤ 128#usize.val := by
      have lt : r+1 ≤ 7 := by
        by_contra hh'
        have e : r+1 = 8 := by omega
        rw [e] at z; exact z (by decide)
      rw [← hn];exact Nat.pow_le_pow_right (by decide : 0 < 2) lt
    obtain ⟨au,a',ua,na,c⟩ := hop seq D p k l t u h (2^r) ht (by omega) (Nat.two_pow_pos _)
      hcap (by rw [valLit];omega) wh ih auth b a ha hwt
    refine ⟨au,a',b,?_,?_,ua⟩
    · have er : even r = true := by rw [← toggle r,nz];rfl
      simp only [one_time.build_dyn_layer_256_loop.body,Fast.next _ _ (by omega : h < 8) (by decide),
        hn,halve _ wh,inc h (by omega),try8 _ (show h+1 < 256 by omega),core.result.Result.expect,
        shift u h (by omega) (by omega),bind_ok,uncurry_apply_pair,Std.lift,Lookup.sibling _ hb,he,
        nz,er,Bool.false_eq_true,↓reduceIte]
      have eq := c (fun w out => (w,out,b))
      simp only [move,Std.lift,bind_ok] at eq
      rw [eq,bind_ok];rfl
    · simp only [live,← toggle r,nz,Bool.not_false,↓reduceIte];exact na
end Dyn
end Source.Desktop.Farm
#print axioms Source.Desktop.Farm.Dyn.advance
