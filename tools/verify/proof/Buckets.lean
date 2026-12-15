import Route
open Aeneas Aeneas.Std Result ControlFlow rust_farms
open SlincsV2EndToEnd SlincsV2Prob Sample Capped
namespace Source.Desktop.Farm
namespace Chain
variable (g : Chain) [v : VectorOps]

theorem send (law : Chains v g.H) (x : Bins) (r : g.Loaded x 64)
    (b : Nat) (hb : b < 4) (s : S U8) (out : Band) (f : g.Filled s (fun i => g.cut i ≤ b)) :
    ∃ s' out', one_time.wots_sign_host_layer_loop1.body ⟨g.p⟩ x.data x.ctrs x.dst x.count
      (Fast.spanR b 4) s out = ok (cont (Fast.spanR (b+1) 4,s',out')) ∧
      g.Filled s' (fun i => g.cut i ≤ b+1) := by
  have n := r.bound b hb
  have ln : Std.Array.index_usize x.count (word b) = ok (word (x.len b)) := by
    rw [Fast.read x.count b hb,Bins.len,wordVal]
  have wt := wval (t := .Usize) (n := x.len b) (Source.small (by omega))
  by_cases hn : 0 < x.len b
  · have pos : 0#usize < (word (x.len b) : Usize) := by rw [UScalar.lt_equiv,valLit,wt];exact hn
    obtain ⟨d,back,y,hb1,c,e⟩ := g.vector law x b hb r hn out
    obtain ⟨s',es,f'⟩ := g.scatter x b hb r _ e s (x.len b) 0 (by omega) (f.into (by rintro i _ (a|⟨j,hj,_⟩);exact a;omega))
    rw [Fast.spanR,sz (i := 0) (by decide)] at es
    have hw : (word (b+1) : Usize).val = b+1 := wval (Source.small (by omega))
    have conv : core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from (word (b+1)) =
        ok (.Ok (word (b+1))) := by
      rw [core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from,
        narrow _ (by rw [hw];change _ < 2^32;omega),hw]
    refine ⟨s',back y,?_,f'⟩
    simp only [one_time.wots_sign_host_layer_loop1.body,Fast.next b 4 hb (by decide),ln,gt_iff_lt,pos,
      ↓reduceIte,Fast.read x.data b hb,Fast.read x.ctrs b hb,prefixA (Fast.get x.data b) _ n,prefixA (Fast.get x.ctrs b) _ n,
      Dyn.inc b (by omega),conv,core.result.Result.expect,hb1,c,es,bind_ok,uncurry_apply_pair]
  · have z : ¬0#usize < (word (x.len b) : Usize) := by rw [UScalar.lt_equiv,valLit,wt];exact hn
    refine ⟨s,out,?_,f.into ?_⟩
    · simp only [one_time.wots_sign_host_layer_loop1.body,Fast.next b 4 hb (by decide),ln,
        gt_iff_lt,z,↓reduceIte,bind_ok,uncurry_apply_pair]
    · intro i hi h
      by_contra no
      obtain ⟨j,lt,_⟩ := r.complete i hi (by omega)
      rw [show g.cut i-1 = b by omega] at lt;omega

theorem transmit (law : Chains v g.H) (x : Bins) (r : g.Loaded x 64)
    (k b : Nat) (hb : b+k = 4) (s : S U8) (out : Band) (f : g.Filled s (fun i => g.cut i ≤ b)) :
    ∃ z, one_time.wots_sign_host_layer_loop1 (Fast.spanR b 4) ⟨g.p⟩ s x.data x.ctrs x.dst x.count out = ok z ∧
      z.val.map byte = otsBytes g.P g.k (bytes g.p) g.l g.t g.u (bytes g.m) := by
  induction k generalizing b s out with
  | zero =>
    have : b = 4 := by omega
    subst b
    refine ⟨s,?_,f.total (fun i _ => g.small i)⟩
    unfold one_time.wots_sign_host_layer_loop1;rw [loop.eq_1]
    simp only [one_time.wots_sign_host_layer_loop1.body,Fast.stop,bind_ok,uncurry_apply_pair]
  | succ k ih =>
    obtain ⟨s',o',e,f'⟩ := g.send law x r b (by omega) s out f
    obtain ⟨z,done,wire⟩ := ih (b+1) (by omega) s' o' f'
    refine ⟨z,?_,wire⟩
    unfold one_time.wots_sign_host_layer_loop1;rw [loop.eq_1];simp only [e,bind_ok];exact done

theorem sign [t : TileOps] (bulk : Bulk v g.H) (digits : DigitsLaw t g.P)
    (sk : params.SecretKey) (key : bytes sk.sk_seed = g.k) (s : S U8) (hs : s.val.length = 1024) :
    ∃ z, one_time.wots_sign_host_layer sk ⟨g.p⟩ (word g.l.val) (word g.t) (word g.u) g.m s = ok z ∧
      z.val.map byte = otsBytes g.P g.k (bytes g.p) g.l g.t g.u (bytes g.m) := by
  let blank : Band := .repeat _ (.repeat _ 0#u8)
  obtain ⟨a,d,read⟩ := digits g.m
  obtain ⟨p,pr,l⟩ := g.take_prfs bulk.prf sk key blank
  let ins : Batch Band := .repeat _ blank
  let ts : Batch Numbers := .repeat _ (.repeat _ 0#u64)
  let ps : Batch Digits := .repeat _ (.repeat _ 0#u8)
  have initial : g.Filled s (g.zeros 0) := ⟨hs,by intro i hi h;unfold zeros at h;omega⟩
  obtain ⟨x,u,load,loaded,written⟩ := g.load read _ l 64 0 rfl _ s (g.fresh ins ts ps) initial
  obtain ⟨z,endEq,wire⟩ := g.transmit bulk.chains x loaded 4 0 rfl u blank
    (written.into (by intro i hi h;exact ⟨hi,by omega⟩))
  have len : s.len = 1024#usize := UScalar.eq_of_val_eq (by rw [Slice.len_val,Slice.length,hs,valLit])
  rw [Fast.spanR,sz (i := 0) (by decide),sz (i := 4) (by decide)] at endEq
  dsimp only [ins,ts,ps,blank] at load pr endEq
  refine ⟨z,?_,wire⟩
  simp only [one_time.wots_sign_host_layer,lw,len,yes,coding.wots_mt_unrank,d,Std.lift,
    Std.Array.to_slice_mut,pr,core.slice.Slice.iter,enumerate,load,endEq,bind_ok,uncurry_apply_pair]
end Chain

variable {H : Short} {D : Long} [v : VectorOps] [t : TileOps]

/-- Bucket signing has been proved from the unmodified std Rust: no assumed
    partition order, no precomputed PRF values and no initialized output. -/
theorem buckets (bulk : Bulk v H) (digits : DigitsLaw t (packed H D)) : Bucket v t (packed H D) := by
  intro sk p l a u m s ht hu hs
  let g : Chain := ⟨H,D,bytes sk.sk_seed,p,l,a,u,m,ht,hu⟩
  exact g.sign bulk digits sk rfl s hs

theorem reduced [B : blincs_verify.Engine] [q : Pool]
    (lib : HashLaw B H D) (bulk : Bulk v H) (batch : Zipped B H)
    (tiles : Tiles t (packed H D)) (digits : DigitsLaw t (packed H D)) (ready : Ready q) :
    Steps (wire B v t q) (packed H D) := stages lib bulk batch tiles (buckets bulk digits) ready
end Source.Desktop.Farm
#print axioms Source.Desktop.Farm.buckets
#print axioms Source.Desktop.Farm.reduced
