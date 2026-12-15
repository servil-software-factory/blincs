import Bins
open Aeneas Aeneas.Std Result ControlFlow rust_farms
open SlincsV2EndToEnd SlincsV2Prob Sample Capped
namespace Source.Desktop.Farm.Chain

variable (g : Chain)

def zeros (n i : Nat) := i < n ∧ g.cut i = 0

theorem amount {a : Digits} (r : g.Reads a) (i : Fin 64) :
    params.WOTS_STEPS - elt a i = ok (word (g.cut i.val) : U8) := by
  obtain ⟨h,e⟩ := g.atDigit r i
  unfold params.WOTS_STEPS
  rw [subW _ _ (by rw [valLit];exact h),valLit,e]

theorem cast8 (i : Nat) (hi : i < 256) : core.convert.num.FromUsizeU8.from (word i) = word i := by
  apply asWord;simp;exact wval hi

theorem loadOne {a : Digits} (r : g.Reads a) (i : Fin 64) (x : Bins) (s : S U8) (prf : Band)
    (live : Run prf.val 0 64 (cells g.init)) (h : g.Loaded x i.val) (f : g.Filled s (g.zeros i.val)) :
    ∃ x' : Bins, ∃ s', one_time.wots_sign_host_layer_loop0.body (word g.l.val) (word g.t) (word g.u) prf
      (iter a i.val) s x.data x.ctrs x.dst x.count =
      ok (cont (iter a (i.val+1),s',x'.data,x'.ctrs,x'.dst,x'.count)) ∧
        g.Loaded x' (i.val+1) ∧ g.Filled s' (g.zeros (i.val+1)) := by
  have hi := i.isLt
  have hc := g.small i
  have read := live.read _ hi (word i.val) (by rw [Nat.zero_add];exact wval (Source.small (by omega)))
  have wi := wval (t := .Usize) (n := g.cut i) (Source.small (by omega))
  have cast := cast8 (g.cut i) (by omega)
  by_cases hz : g.cut i = 0
  · let val := cells g.init i.val
    obtain ⟨u,back,eu,cp,write⟩ := sink s f.len i.val hi val
    refine ⟨x,back val.to_slice,?_,h.skip hz,?_⟩
    · unfold val at cp ⊢
      have eq : (word (g.cut i.val) : Usize) = 0#usize := by rw [hz,sz (i := 0) (by decide)]
      simp only [one_time.wots_sign_host_layer_loop0.body,advance a i,g.amount r i,cast,eq,↓reduceIte,
        off16 i.val (by omega),Dyn.inc i.val (by omega),off16 (i.val+1) (by omega),eu,read,cp,
        Std.lift,bind_ok,uncurry_apply_pair]
    · apply f.next hi
      · rw [write,answer,hz];rfl
      · intro c _ seen;unfold zeros at *;omega
  · let b := g.cut i.val-1
    have hb : b < 4 := by omega
    have hl := h.bound b hb
    have h64 : x.len b < 64 := by omega
    have e : g.cut i.val = b+1 := by omega
    have ne : (word (g.cut i.val) : Usize) ≠ 0#usize := UScalar.ne_of_val_ne (by rw [wi,valLit];omega)
    have sub : (word (g.cut i.val) : Usize) - 1#usize = ok (word b : Usize) := by
      rw [subW _ _ (by rw [wi,valLit];omega),wi,valLit]
    have idx : Std.Array.index_usize x.count (word b) = ok (word (x.len b)) := by
      rw [Fast.read x.count b hb,Bins.len,wordVal]
    refine ⟨g.push x b i.val,s,?_,h.add hi hb e, f.into ?_⟩
    · simp only [one_time.wots_sign_host_layer_loop0.body,advance a i,g.amount r i,cast,ne,↓reduceIte,
        sub,idx,read,borrow x.data b hb,borrow x.ctrs b hb,borrow x.dst b hb,
        Fast.put_nat (Fast.get x.data b) (x.len b) _ h64,Fast.put_nat (Fast.get x.ctrs b) (x.len b) _ h64,
        Fast.put_nat (Fast.get x.dst b) (x.len b) _ h64,Fast.put_nat x.count b _ hb,
        try8 i.val (by omega),core.result.Result.expect,g.base _ hi,Dyn.inc (x.len b) (by omega),
        Std.lift,bind_ok,uncurry_apply_pair]
      rfl
    · intro c _ seen;unfold zeros at seen ⊢
      have cn : c ≠ i.val := by intro eq;rw [eq] at seen;omega
      exact ⟨by omega,seen.2⟩

theorem load {a : Digits} (r : g.Reads a) (prf : Band) (live : Run prf.val 0 64 (cells g.init))
    (n i : Nat) (hi : i+n = 64) (x : Bins) (s : S U8) (h : g.Loaded x i) (f : g.Filled s (g.zeros i)) :
    ∃ x' : Bins, ∃ s', one_time.wots_sign_host_layer_loop0 (iter a i) (word g.l.val) (word g.t) (word g.u) s prf
      x.data x.ctrs x.dst x.count = ok (s',x'.data,x'.ctrs,x'.dst,x'.count) ∧
      g.Loaded x' 64 ∧ g.Filled s' (g.zeros 64) := by
  induction n generalizing i x s with
  | zero =>
    have : i = 64 := by omega
    subst i; refine ⟨x,s,?_,h,f⟩
    have e := end_iter a;rw [valLit] at e
    unfold one_time.wots_sign_host_layer_loop0;rw [loop.eq_1]
    simp only [one_time.wots_sign_host_layer_loop0.body,e,bind_ok,uncurry_apply_pair]
  | succ n ih =>
    obtain ⟨y,t,e,hy,fy⟩ := g.loadOne r ⟨i,by omega⟩ x s prf live h f
    obtain ⟨x',s',endEq,h',f'⟩ := ih (i+1) (by omega) y t hy fy
    refine ⟨x',s',?_,h',f'⟩
    unfold one_time.wots_sign_host_layer_loop0;rw [loop.eq_1];simp only [e,bind_ok];exact endEq

theorem repeat_get {T : Type} {n : Usize} [NeZero n.val] (x : T) (k : Nat) :
    Fast.get (Std.Array.repeat n x) k = x := by
  simp only [Fast.get,elt,Std.Array.repeat_val,List.getElem_replicate]

theorem fresh (d : Batch Band) (n : Batch Numbers) (p : Batch Digits) :
    g.Loaded ⟨d,.repeat _ 0#usize,n,p⟩ 0 := by
  constructor
  · intro b _;simp only [Bins.len,repeat_get,valLit,le_refl]
  · intro b i _ hi;simp only [Bins.len,repeat_get,valLit] at hi;omega
  · intro c h;omega
end Source.Desktop.Farm.Chain
#print axioms Source.Desktop.Farm.Chain.load
