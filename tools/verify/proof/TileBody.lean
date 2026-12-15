import Sides
open Aeneas Aeneas.Std Result rust_lanes
open SlincsV2EndToEnd SlincsV2Prob Sample Capped
namespace Source.Desktop.Farm.Chunk

variable (g : Chunk)

theorem width : params.WOTS_LAYER_LEN = ok 1024#usize := by
  unfold params.WOTS_LAYER_LEN params.WOTS_LEN params.N;exact size_mul _ _ _ rfl

theorem end64 (i : Nat) (hi : i < 256) :
    (word (i*64) : Usize) + params.WOTS_LEN = ok (word (i*64+64) : Usize) := by
  unfold params.WOTS_LEN;rw [bump _ _ (by rw [valLit];omega),valLit]

variable [v : VectorOps]

theorem active (law : Strided v g.H) (s : Scratch) (start : g.Begun s)
    (u : Nat) (hu : u < 256) (m : Leaf) (z : S U8) (hz : z.val.length = 1024) :
    ∃ y w, one_time.active_tile s ⟨g.p⟩ ⟨g.p⟩ (word g.l.val) (word g.t) (word g.start) 256#usize
        16384#usize (word u) m z = ok (y,w) ∧ g.Ended y ∧
      w.val.map byte = otsBytes g.P g.k (bytes g.p) g.l g.t (g.start+u) (bytes m) := by
  let task := g.addr u hu m
  obtain ⟨d,read,correct⟩ := Unrank.digits g.H g.D m
  obtain ⟨q,beforeEq,pre⟩ := g.left law s start u hu.le
  have raw : q.raw.val.length = 16384 := pre.room.raw
  have cur : q.cur.val.length = 16384 := pre.room.cur
  obtain ⟨x,ex,entry⟩ := vRead q.raw (u*64) 64 (by omega)
  rw [pre.toBegun.slice _ _ (by omega)] at entry
  have ein : x.val = line 64 (cells task.init) := by
    rw [entry];apply line_eq;intro i _;simp only [cells,g.init_eq u hu m,task]
  let a : Band := .repeat _ (.repeat _ 0#u8)
  have copy := copyCells a.to_slice x (by rw [ein,line_len];simp)
  have live : Run (a.from_slice x).val 0 64 (cells task.init) := by
    rw [Std.Array.from_slice_val _ _ (by rw [ein,line_len];rfl),ein];exact full _ _
  obtain ⟨w1,eps,w,first,last,eout,hend⟩ := task.capture law d correct (a.from_slice x) a z hz live
  obtain ⟨dst,back,opened,ld,put⟩ := vOpen q.cur (u*64) 64 (by omega)
  have copyBack := copyCells dst eps.to_slice (by rw [ld];simp)
  let q' := {q with cur := back eps.to_slice}
  have pr : g.Through q' ((u+1)*64) := by
    rw [Nat.succ_mul];apply pre.write (b := back eps.to_slice) _ (by omega)
    rw [put,Std.Array.val_to_slice,hend];apply congrArg (q.cur.val.setSlice! (u*64))
    apply line_eq;intro i _;simp only [cells,g.end_eq u hu m,task]
  obtain ⟨y,suffixEq,done⟩ := g.right law q' (u+1) (by omega) w pr
  refine ⟨y,w,?_,done,eout⟩
  have lt : (word u : Usize) < 256#usize := by rw [UScalar.lt_equiv,valLit,wval (small (by omega))];exact hu
  have len : z.len = 1024#usize := UScalar.eq_of_val_eq (by rw [Slice.len_val,Slice.length,hz,valLit])
  dsimp only [task,addr,a] at first copy
  unfold one_time.active_tile
  simp only [lt,len,width,yes,bind_ok,coding.wots_mt_unrank,read]
  unfold before at beforeEq
  rw [beforeEq,bind_ok]
  simp only [try16 u (by omega),core.result.Result.expect,g.addOffset u hu,scale u hu.le,
    Std.lift,Std.Array.to_slice_mut,end64 u hu,ex,copy,first,yes,core.slice.Slice.iter,enumerate,
    last,opened,copyBack,Dyn.inc u (by omega),bind_ok,uncurry_apply_pair]
  simpa only [after,Std.lift,bind_ok,q',core.result.Result.expect] using suffixEq
end Source.Desktop.Farm.Chunk
#print axioms Source.Desktop.Farm.Chunk.active
