import Parents
open Aeneas Aeneas.Std Result rust_farms
open SlincsV2EndToEnd SlincsV2S1 SlincsV2Prob Sample Capped
namespace Source.Desktop.Farm

theorem htaddr (l : Fin 3) (t h i : Nat) (ht : t < 2^22) (hh : h < 16) (hi : i < 2^14) :
    params.t_ht_node (word l.val) (word t) (word h) (word i) = ok (word (tHtNode l.val t h i)) := by
  have eq : params.t_ht_node = blincs.params.t_ht_node := by rfl'
  have wl : (word l.val : U8).val = l.val := wval (by change _ < 256;omega)
  have wt : (word t : U32).val = t := wval (by change _ < 2^32;omega)
  have wh : (word h : U8).val = h := wval (by change _ < 256;omega)
  have wi : (word i : U16).val = i := wval (by change _ < 2^16;omega)
  rw [eq,(Addresses.ht _ _ _ _ (by rw [wl];omega) (by rwa [wt]) (by rwa [wh]) (by rwa [wi])).1,
    wl,wt,wh,wi]

theorem auth_add {T : Type} (H : Nat → Nat → T → T → T) (lf : Nat → T) :
    ∀ a b h i, merkleAuthFrom H lf h (a+b) i =
      merkleAuthFrom H lf h a i ++ merkleAuthFrom H lf (h+a) b (i/2^a)
  | 0,b,h,i => by simp [merkleAuthFrom]
  | a+1,b,h,i => by
    rw [show a+1+b = (a+b)+1 by omega,merkleAuthFrom,merkleAuthFrom,
      auth_add H lf a b (h+1) (i/2),List.cons_append]
    congr 1
    rw [Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm (2^a) 2,show h+1+a = h+(a+1) by omega]

def Written (F : Nat → Nat → Node → Node → Node) (leaf : Nat → Node) (i h : Nat) (a : S U8) : Prop :=
  a.val.length = 128 ∧ (a.val.map byte).take (h*16) = Wire.flatten (merkleAuthFrom F leaf 0 h i)

theorem extend {F : Nat → Nat → Node → Node → Node} {leaf : Nat → Node} {i h : Nat} {a b : S U8}
    (w : Written F leaf i h a) (hh : h < 8)
    (e : b.val = a.val.setSlice! (h*16) (buffer (n := 16#usize)
      (merkleBuild F leaf h (Lookup.sib (i/2^h)))).val) : Written F leaf i (h+1) b := by
  let x := merkleBuild F leaf h (Lookup.sib (i/2^h))
  have le : h*16 + (buffer (n := 16#usize) x).val.length ≤ a.val.length := by
    rw [w.1,Std.Array.property,valLit];omega
  refine ⟨by rw [e,List.length_setSlice!,w.1],?_⟩
  have hx : (buffer (n := 16#usize) x).val.map byte = x.val := congrArg Subtype.val (bytes_buffer (n := 16#usize) x)
  have len : ((a.val.map byte).take (h*16) ++ x.val).length = (h+1)*16 := by
    rw [w.2,List.length_append,Wire.flatten_len,merkleAuthFrom_length,x.property];omega
  rw [e,placed _ _ _ le,List.map_append,List.map_append,List.map_take,hx,List.take_left' len,w.2,
    auth_add _ _ h 1,Nat.zero_add]
  simp only [Wire.flatten,List.map_append,List.flatten_append,merkleAuthFrom,List.map_cons,List.map_nil,
    List.flatten_cons,List.flatten_nil,List.append_nil];rfl

theorem segment {T : Type} (a : S T) (i j : Usize) (h : i.val ≤ j.val) (hj : j.val ≤ a.val.length) :
    ∃ (s : S T) (back : S T → S T),
      core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice T) a ⟨i,j⟩ = ok (s,back) ∧
      s.val.length = j.val - i.val ∧ ∀ x, (back x).val = a.val.setSlice! i.val x.val := by
  obtain ⟨⟨s,f⟩,e,_,l,b⟩ := succeeds (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
    ⟨i,j⟩ a ((UScalar.le_equiv ..).mpr h) hj)
  exact ⟨s,f,by rw [Slice.index_mut_SliceIndexRangeUsizeSliceInst,e],l,fun x => by rw [b,Slice.setSlice!_val]⟩

/-- Operation common to the two symmetric branches of the *translated*
    `build_dyn_layer_256_loop.body`. `move` is used by definitional equality. -/
def move {n m : Usize} {α : Type} [VectorOps] (eng : engine.HashEngine) (l : U8) (t : U32)
    (h succ : Usize) (level : U8) (sib stride np : Usize) (auth : S U8)
    (a : A Leaf n) (b : A Leaf m) (ret : S U8 → A Leaf m → α) : Result α := do
  let i ← h * params.N
  let j ← succ * params.N
  let (s,put) ← core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) auth ⟨i,j⟩
  let x ← Std.Array.index_usize a sib
  let u ← lift (Std.Array.to_slice x)
  let v ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s u
  let src ← core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice Leaf)) a ⟨stride⟩
  let flat ← core.slice.SliceArray.as_flattened src
  let (pairs,rem) ← core.slice.Slice.as_chunks 32#usize flat
  let empty ← core.slice.Slice.is_empty rem
  massert empty
  let ctr ← params.t_ht_node l t level 0#u16
  let (dst,put') ← core.array.Array.index_mut (core.ops.index.IndexMutSlice
    (core.slice.index.SliceIndexRangeToUsizeSlice Leaf)) b ⟨np⟩
  let parents ← engine.HashEngine.compress_many_32_seq eng pairs ctr dst
  ok (ret (put v) (put' parents))

theorem off16 (h : Nat) (hh : h < 8192) : (word h : Usize) * params.N = ok (word (h*16) : Usize) := by
  unfold params.N
  rw [mulW _ _ (by rw [wval (small (by omega)),valLit];exact small (by omega)),wval (small (by omega)),valLit]

theorem hop {H : Short} {n m : Usize} [v : VectorOps] (seq : Sequential v H) (D : Long)
    (p : Key) (k : Seed) (l : Fin 3) (t i h w : Nat) (ht : t < 2^22) (hh : h < 8)
    (hw : 0 < w) (hn : 2*w ≤ n.val) (hm : w ≤ m.val) (hw' : w ≤ 128) (hi : i/2^h < 2*w)
    (auth : S U8) (a : A Leaf n) (b : A Leaf m)
    (ha : Run a.val 0 (2*w) (cells (stage (packed H D) k (bytes p) l t h)))
    (hwt : Written ((packed H D).htNode (bytes p) l.val t) (tileLeaf (packed H D) k (bytes p) l t) i h auth) :
    ∃ (au : S U8) (dst : A Leaf m),
      Written ((packed H D).htNode (bytes p) l.val t) (tileLeaf (packed H D) k (bytes p) l t) i (h+1) au ∧
      Run dst.val 0 w (cells (stage (packed H D) k (bytes p) l t (h+1))) ∧
      ∀ {α : Type} (ret : S U8 → A Leaf m → α),
        move ⟨p⟩ (word l.val) (word t) (word h) (word (h+1)) (word (h+1)) (word (Lookup.sib (i/2^h)))
          (word (2*w)) (word w) auth a b ret = ok (ret au dst) := by
  have hs : Lookup.sib (i/2^h) < 2*w := by unfold Lookup.sib; split <;> omega
  have hget := ha.read _ hs (word (Lookup.sib (i/2^h))) (by rw [Nat.zero_add];exact wval (small (by omega)))
  have w0 : (word (h*16) : Usize).val = h*16 := wval (small (by omega))
  have w1 : (word ((h+1)*16) : Usize).val = (h+1)*16 := wval (small (by omega))
  have wo : (word w : Usize).val = w := wval (small (by omega))
  obtain ⟨s,back,e,ls,writes⟩ := segment auth (word (h*16)) (word ((h+1)*16)) (by rw [w0,w1];omega) (by rw [w1,hwt.1];omega)
  obtain ⟨dst,put,q,ld,write⟩ := front b (word w) (by rwa [wo])
  have src := readFront ha
  obtain ⟨flat,pairs,z,hf,hp,hz,ez⟩ := parents seq D p k l t h 0 w ht (by omega) hw (by omega) (by omega)
    _ dst (by simpa only [Nat.mul_zero,Nat.zero_add] using src) (ld.trans wo)
  simp only [Nat.zero_add] at ez
  let val := cells (stage (packed H D) k (bytes p) l t h) (Lookup.sib (i/2^h))
  refine ⟨back val.to_slice,put z,extend hwt hh ?_,?_,?_⟩
  · rw [writes,w0,Std.Array.to_slice,Slice.from_val];rfl
  · rw [write,ez]; exact run_set _ _ _ _ (by rw [b.property];omega)
  · intro α ret
    have copy := cp s val.to_slice (by rw [ls,w0,w1];simp;omega)
    have ctr := htaddr l t (h+1) 0 ht (by omega) (by decide)
    change params.t_ht_node _ _ _ 0#u16 = _ at ctr
    unfold val at copy ⊢
    simp only [move,off16 h (by omega),off16 (h+1) (by omega),e,hget,Std.lift,copy,prefixA a _ hn,
      hf,hp,empty,yes,ctr,q,hz,bind_ok,uncurry_apply_pair]
end Source.Desktop.Farm
#print axioms Source.Desktop.Farm.hop
