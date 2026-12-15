import Funnel
open Aeneas Aeneas.Std Result ControlFlow rust_farms
open SlincsV2EndToEnd SlincsV2Prob Sample Capped
namespace Source.Desktop.Farm.Chain

variable (g : Chain)

def sent (x : Bins) (b n c : Nat) : Prop := g.cut c ≤ b ∨ ∃ i, i < n ∧ x.atPos b i = c

theorem scatterOne (x : Bins) (b : Nat) (hb : b < 4) (r : g.Loaded x 64)
    (out : Band) (h : Run out.val 0 (x.len b) (cells fun i => g.answer (x.atPos b i)))
    (s : S U8) (i : Nat) (hi : i < x.len b) (f : g.Filled s (g.sent x b i)) :
    ∃ s', one_time.wots_sign_host_layer_loop1_loop0.body x.dst out (word b) (Fast.spanR i (x.len b)) s =
      ok (cont (Fast.spanR (i+1) (x.len b),s')) ∧ g.Filled s' (g.sent x b (i+1)) := by
  have n := r.bound _ hb
  let c := x.atPos b i
  have hc : c < 64 := (r.sound _ _ hb hi).1
  let val := buffer (n := 16#usize) (g.answer c)
  obtain ⟨u,back,e,cp,write⟩ := sink s f.len c hc val
  have e0 := Fast.read x.dst b hb
  have e1 := Fast.read (Fast.get x.dst b) i (Nat.lt_of_lt_of_le hi n)
  have cast : core.convert.num.FromUsizeU8.from (Fast.get (Fast.get x.dst b) i) = word c := by
    apply asWord;simp;rfl
  have e2 : Std.Array.index_usize out (word i) = ok val :=
    h.read i hi _ (by rw [Nat.zero_add];exact wval (Source.small (by omega)))
  refine ⟨back val.to_slice,?_,f.next hc write ?_⟩
  · simp only [one_time.wots_sign_host_layer_loop1_loop0.body,Fast.next i (x.len b) hi (by omega),e0,e1,
      cast,off16 c (by omega),Dyn.inc c (by omega),off16 (c+1) (by omega),e,e2,cp,
      Std.lift,bind_ok,uncurry_apply_pair]
  · intro j _ seen
    rcases seen with a|⟨u,hu,eq⟩
    · exact Or.inl (Or.inl a)
    by_cases lt : u < i
    · exact Or.inl (Or.inr ⟨u,lt,eq⟩)
    · have : u = i := by omega
      subst u;exact Or.inr eq.symm

theorem scatter (x : Bins) (b : Nat) (hb : b < 4) (r : g.Loaded x 64)
    (out : Band) (h : Run out.val 0 (x.len b) (cells fun i => g.answer (x.atPos b i)))
    (s : S U8) (k i : Nat) (hi : i+k = x.len b) (f : g.Filled s (g.sent x b i)) :
    ∃ s', one_time.wots_sign_host_layer_loop1_loop0 (Fast.spanR i (x.len b)) s x.dst out (word b) = ok s' ∧
      g.Filled s' (fun c => g.cut c ≤ b+1) := by
  induction k generalizing i s with
  | zero =>
    have : i = x.len b := by omega
    subst i;refine ⟨s,?_,f.into ?_⟩
    · unfold one_time.wots_sign_host_layer_loop1_loop0;rw [loop.eq_1]
      simp only [one_time.wots_sign_host_layer_loop1_loop0.body,Fast.stop,bind_ok,uncurry_apply_pair]
    · intro c hc seen
      by_cases lt : g.cut c ≤ b
      · exact Or.inl lt
      · have slot := r.complete c hc (by omega)
        rw [show g.cut c-1 = b by omega] at slot
        exact Or.inr slot
  | succ k ih =>
    obtain ⟨s1,step,f'⟩ := g.scatterOne x b hb r out h s i (by omega) f
    obtain ⟨z,endEq,e⟩ := ih s1 (i+1) (by omega) f'
    refine ⟨z,?_,e⟩
    unfold one_time.wots_sign_host_layer_loop1_loop0;rw [loop.eq_1];simp only [step,bind_ok];exact endEq

theorem known {T : Type} {m : Usize} [NeZero m.val] (x : A T m) (n : Nat) (f : Nat → T)
    (hn : n ≤ m.val) (e : ∀ i, i < n → Fast.get x i = f i) : Run x.val 0 n f := by
  intro i hi
  have lt := lt_of_lt_of_le hi hn
  rw [Nat.zero_add,← e _ hi,List.getElem?_eq_getElem (by rw [x.property];omega)]
  simp only [Fast.get,Fast.pos,dite_eq_left lt,elt]

theorem vector [v : VectorOps] (law : Chains v g.H) (x : Bins) (b : Nat) (hb : b < 4)
    (r : g.Loaded x 64) (pos : 0 < x.len b) (out : Band) :
    ∃ (s : S Leaf) (back : S Leaf → Band) (z : S Leaf),
      core.array.Array.index_mut (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeToUsizeSlice Leaf))
        out ⟨word (x.len b)⟩ = ok (s,back) ∧
      engine.HashEngine.compress_chains_16 ⟨g.p⟩ (part (Fast.get x.data b).to_slice 0 (x.len b))
        (part (Fast.get x.ctrs b).to_slice 0 (x.len b)) (word (b+1)) s = ok z ∧
      Run (back z).val 0 (x.len b) (cells fun i => g.answer (x.atPos b i)) := by
  have n := r.bound b hb
  let a := part (Fast.get x.data b).to_slice 0 (x.len b)
  let c := part (Fast.get x.ctrs b).to_slice 0 (x.len b)
  have e0 : a.val = line (x.len b) (cells fun i => g.init (x.atPos b i)) :=
    readFront (known _ _ _ n fun i h => (r.sound b i hb h).2.2.1)
  have e1 : c.val = line (x.len b) (fun i => word (g.ctr (x.atPos b i))) :=
    readFront (known _ _ _ n fun i h => (r.sound b i hb h).2.2.2)
  have hx := wval (t := .Usize) (n := x.len b) (Source.small (by omega))
  have wh := wval (t := .U32) (n := b+1) (by change _ < 2^32;omega)
  obtain ⟨s,f,es,l,back⟩ := front out (word (x.len b)) (by rw [hx];exact n)
  rw [hx] at l
  have n4 : (word (b+1) : U32).val ≤ 4 := by omega
  obtain ⟨z,call,ez⟩ := law g.p a c (word (b+1)) s (x.len b) _ (fun i => g.ctr (x.atPos b i)) e0 e1 l
    pos n (by omega) n4 (fun i hi => by have := g.fits _ (r.sound b i hb hi).1;omega)
  refine ⟨s,f,z,es,?_,?_⟩
  · have la := sameLen a s (by rw [e0,line_len,l])
    have lc := sameLen c s (by rw [e1,line_len,l])
    dsimp only [a,c] at call la lc
    simp only [engine.HashEngine.compress_chains_16,la,lc,yes,bind_ok,Std.lift,atMost4 _ n4,
      blake3_servil_core.throughput.TreeHasher.compress_chains_16_trunc16,call]
  · rw [wh] at ez
    have res : z.val = line (x.len b) (cells fun i => g.answer (x.atPos b i)) := by
      rw [ez];apply line_eq;intro i hi
      have hcut : g.cut (x.atPos b i) = b+1 := (r.sound b i hb hi).2.1
      simp only [cells,answer,hcut,point]
    rw [back,res];exact run_set _ _ _ _ (by rw [out.property,valLit];omega)
end Source.Desktop.Farm.Chain
#print axioms Source.Desktop.Farm.Chain.scatter
#print axioms Source.Desktop.Farm.Chain.vector
