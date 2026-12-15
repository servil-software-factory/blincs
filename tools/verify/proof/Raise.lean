import Sown
open Aeneas Aeneas.Std Result ControlFlow rust_farms
open SlincsV2EndToEnd SlincsV2S1 SlincsV2Prob Sample Capped
namespace Source.Desktop.Farm.Top
open Aeneas.Std.core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator

/-- The generated `..=` loop has a separate exhausted flag. In particular
    height 14 is processed exactly once; it is not the exclusive endpoint. -/
def upto (h : Nat) : core.ops.range.RangeInclusive Usize :=
  ⟨word (min h 14),14#usize,decide (14 < h)⟩

theorem advance (h : Nat) (hh : h ≤ 14) :
    next core.iter.range.StepUsize (upto h) = ok (some (word h),upto (h+1)) := by
  obtain ⟨⟨o,⟨s,e,b⟩⟩,eq,r⟩ := succeeds (next_Usize_spec (upto h))
  have w : (word h : Usize).val = h := wval (small (by omega))
  simp only [WP.uncurry'_pair,upto,Nat.min_eq_left hh,w,valLit,decide_eq_true_eq,show ¬14 < h by omega,
    or_self,↓reduceIte] at r
  rw [eq]
  by_cases lt : h < 14
  · rw [ite_eq_left lt] at r
    obtain ⟨rfl,hs,rfl,rfl⟩ := r
    simp only [upto,Nat.min_eq_left lt,asWord hs,show ¬14 < h+1 by omega,decide_false]
  · rw [ite_eq_right lt] at r
    obtain ⟨rfl,rfl,rfl,rfl⟩ := r
    have he : h = 14 := by omega
    subst h;rfl

theorem exhausted : next core.iter.range.StepUsize (upto 15) = ok (none,upto 15) := by
  obtain ⟨⟨o,it⟩,eq,r⟩ := succeeds (next_Usize_spec (upto 15))
  simp only [WP.uncurry'_pair,show (upto 15).exhausted = true by rfl,true_or,↓reduceIte] at r
  rw [eq,r.1,r.2]

theorem width (h : Nat) (hh : h ≤ 14) :
    params.H_L2 - (word h : Usize) = ok (word (14-h) : Usize) ∧
    (1#usize <<< (word (14-h) : Usize)) = ok (word (2^(14-h)) : Usize) := by
  have wi : (word (14-h) : Usize).val = 14-h := wval (small (by omega))
  constructor
  · unfold params.H_L2
    rw [subW _ _ (by rw [wval (small (by omega)),valLit];omega),wval (small (by omega)),valLit]
  · rw [shl _ _ (by rw [wi,UScalarTy.Usize_numBits_eq];rcases System.Platform.numBits_eq with e|e <;> omega),
      valLit,wi,Nat.shiftLeft_eq,Nat.one_mul]

theorem sizePlus (i j : Nat) (h : i+j < 2^32) :
    (word i : Usize) + (word j : Usize) = ok (word (i+j) : Usize) := by
  have v := wval (t := .Usize) (n := j) (small (by omega))
  rw [bump i _ (by rwa [v]),v]

variable {H : Short} [v : VectorOps]

theorem ascend (seq : Sequential v H) (D : Long) (k : Seed) (p : Key)
    (h : Nat) (lo : 2 ≤ h) (hi : h ≤ 14) (x tmp : Bank)
    (r : Levels (packed H D) k (bytes p) h x) (len : tmp.val.length = 4096) :
    ∃ y next, one_time.build_top_cache_loop.body ⟨p⟩ ⟨p⟩ (upto h) x tmp =
        ok (cont (upto (h+1),y,next)) ∧
      Levels (packed H D) k (bytes p) (h+1) y ∧ next.val.length = 4096 := by
  let n := 2^(14-h)
  have hn : n ≤ 4096 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 14-h ≤ 12)
  have pos : 0 < n := Nat.two_pow_pos _
  have hn' : 2^(14-(h-1)) = 2*n := by rw [show 14-(h-1) = 14-h+1 by omega,Nat.pow_succ']
  have old := r.row (h-1) (by omega);rw [hn'] at old
  obtain ⟨s,hs,es⟩ := vRead x (2*n) (2*n) (by rw [r.size];omega)
  rw [old.extract] at es
  obtain ⟨d,f,hd,ld,back⟩ := vFront tmp n (by omega)
  obtain ⟨flat,pairs,z,hf,hp,comp,ez⟩ := parents seq D p k 2 0 (h-1) 0 n (by decide) (by omega) pos hn (by omega)
    s d (by simp only [Nat.mul_zero,Nat.zero_add];exact es) ld
  simp only [Nat.zero_add,Nat.sub_add_cancel (show 1 ≤ h by omega),show (2 : Fin 3).val = 2 from rfl] at comp ez
  have lz : z.val.length = n := by rw [ez,line_len]
  have ret := vBack (by omega : n ≤ tmp.val.length) back z lz
  obtain ⟨u,g,hg,copy,ey⟩ := writeAt x z n n (by rw [r.size];omega) lz
  have ev : (g z).val = x.val.setSlice! n (line n (cells (topNode (packed H D) k (bytes p) h))) :=
    by rw [ey,ez];rfl
  refine ⟨g z,f z,?_,extend_row r lo hi ev,by rw [back,List.length_setSlice!,len]⟩
  have prev : (word h : Usize) - 1#usize = ok (word (h-1) : Usize) := by
    rw [subW _ _ (by rw [wval (small (by omega)),valLit];omega),wval (small (by omega)),valLit]
  have child : params.top_heap_slot (word (h-1)) 0#usize = ok (word (2*n)) := by
    have b := slot (h-1) 0 (by omega) (Nat.two_pow_pos _)
    rwa [sz (i := 0) (by decide),hn',Nat.add_zero] at b
  have parent : params.top_heap_slot (word h) 0#usize = ok (word n) := by
    have b := slot h 0 hi (Nat.two_pow_pos _)
    rwa [sz (i := 0) (by decide),Nat.add_zero] at b
  have mul : 2#usize * (word n : Usize) = ok (word (2*n) : Usize) := by
    rw [mulW _ _ (by rw [valLit,wval (small (by omega))];exact small (by omega)),valLit,wval (small (by omega))]
  have ctr : params.t_ht_node 2#u8 0#u32 (word h) 0#u16 = ok (word (tHtNode 2 0 h 0)) :=
    htaddr 2 0 h 0 (by decide) (by omega) (by decide)
  have pw : (1#usize <<< (word (14-h) : Usize)) = ok (word n : Usize) := (width h hi).2
  have disp : (if (word n : Usize) >= 128#usize then ok (engine.HashEngine.mk p) else ok ⟨p⟩) = ok ⟨p⟩ := by simp
  simp only [one_time.build_top_cache_loop.body,advance h hi,(width h hi).1,pw,prev,child,parent,mul,
    sizePlus (2*n) (2*n) (by omega),hs,hf,hp,empty,yes,disp,try8 h (by omega),core.result.Result.expect,
    ctr,hd,comp,sizePlus n n (by omega),hg,ret,copy,bind_ok,uncurry_apply_pair]
end Source.Desktop.Farm.Top
#print axioms Source.Desktop.Farm.Top.advance
#print axioms Source.Desktop.Farm.Top.ascend
