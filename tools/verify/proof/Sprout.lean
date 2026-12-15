import Plots
open Aeneas Aeneas.Std Result rust_farms
open SlincsV2EndToEnd SlincsV2S1 SlincsV2Prob Sample Capped
namespace Source.Desktop.Farm.Plot
abbrev Giant := A Leaf 8192#usize
abbrev Small := A Leaf 512#usize
abbrev RootRow := A Leaf 2048#usize
abbrev Large := A Leaf 1024#usize
abbrev Scratch := few_time.ForsTreeScratch
variable (g : Plot)

theorem castj : (word g.j : U32).val = g.j := wval (by have := g.hj;change _ < 2^32;omega)

theorem prf (i : Nat) (hi : i < 16) :
    params.t_fors_prf (word g.j) (word i) 0#u16 = ok (word (tForsPrf g.j i 0)) := by
  have h : (word i : U8).val = i := wval (show i < 256 by omega)
  rw [show params.t_fors_prf = blincs.params.t_fors_prf by rfl',
    (Addresses.prfF _ _ _ (by rw [g.castj];exact g.hj) (by rwa [h]) (by simp)).1,g.castj,h,valLit]

theorem lf_ctr (i : Nat) (hi : i < 16) :
    params.t_fors_leaf (word g.j) (word i) 0#u16 = ok (word (tForsLeaf g.j i 0)) := by
  have h : (word i : U8).val = i := wval (show i < 256 by omega)
  rw [show params.t_fors_leaf = blincs.params.t_fors_leaf by rfl',
    (Addresses.leaf _ _ _ (by rw [g.castj];exact g.hj) (by rwa [h]) (by simp)).1,g.castj,h,valLit]

theorem ctr (i h : Nat) (hi : i < 16) (hh : h ≤ 11) :
    params.t_fors_node (word g.j) (word i) (word h) 0#u16 = ok (word (tForsNode g.j i h 0)) := by
  have a : (word i : U8).val = i := wval (show i < 256 by omega)
  have b : (word h : U8).val = h := wval (show h < 256 by omega)
  rw [show params.t_fors_node = blincs.params.t_fors_node by rfl',
    (Addresses.node _ _ _ _ (by rw [g.castj];exact g.hj) (by rwa [a]) (by rw [b];omega) (by simp)).1,
    g.castj,a,b,valLit]

structure Four (first : Nat) (a b : Giant) : Prop where
  seeds : ∀ r, r < 4 → Run a.val (r*2048) 2048 (cells (g.secret (first+r)))
  leaves : ∀ r, r < 4 → Run b.val (r*2048) 2048 (cells (g.tree (first+r) 0))

variable [v : VectorOps]

/-- One batch comprises four entire consecutive FORS trees (not 8192
    independent PRF calls). In particular, crossing a tree boundary is proved
    to advance the counter correctly, including *both* halves of each output. -/
theorem sprout (bulk : Bulk v g.H) (base : Nat) (h : base+4 ≤ 16) (a b : Giant) :
    ∃ raw cur, g.sk.fors_prf_range (word g.j) (word base) 0#u16 a.to_slice = ok raw ∧
      engine.HashEngine.compress_chains_16_strided ⟨g.p⟩ (a.from_slice raw).to_slice
        (word (tForsLeaf g.j base 0)) 1#u32 1#u32 b.to_slice = ok cur ∧
      g.Four base (a.from_slice raw) (b.from_slice cur) := by
  have := g.hj
  let start := tForsPrf g.j base 0
  let init := dual g.H g.k start
  obtain ⟨raw,e,x⟩ := fill bulk.prf g.sk start 4096 (by decide) (by decide)
    (by unfold start tForsPrf payForsPrf;omega) a.to_slice (by simp)
  have xe : (a.from_slice raw).val = line 8192 (cells init) := by
    rw [Std.Array.from_slice_val _ _ (by rw [x,line_len];rfl)];exact x
  obtain ⟨cur,call,y⟩ := applyStride bulk.stride g.p 8192 (tForsLeaf g.j base 0) 1#u32 1#u32 init
    (a.from_slice raw).to_slice b.to_slice (by rw [Std.Array.val_to_slice,xe]) (by simp)
    (by decide) (by decide) (.inl rfl) (by decide) (by decide)
    (by rw [valLit];unfold tForsLeaf payForsLeaf;omega)
  have eq (r u : Nat) : init (r*2048+u) = g.secret (base+r) u := by
    unfold init dual secret lane start
    rw [show (r*2048+u)%2 = u%2 by omega,
      show tForsPrf g.j base 0+(r*2048+u)/2 = tForsPrf g.j (base+r) (u/2) by
        unfold tForsPrf payForsPrf;omega]
  refine ⟨raw,cur,?_,call,?_,?_⟩
  · rw [params.SecretKey.fors_prf_range,g.prf base (by omega),bind_ok];exact e
  · intro r hr u hu
    rw [xe,line,List.getElem?_ofFn,dite_eq_left (by omega),cells,eq];rfl
  · intro r hr u hu
    rw [Std.Array.from_slice_val _ _ (by rw [y,line_len];rfl),y,line,List.getElem?_ofFn,dite_eq_left (by omega),
      cells,eq,valLit,Nat.mul_one,
      show tForsLeaf g.j base 0 + (r*2048+u) = tForsLeaf g.j (base+r) u by unfold tForsLeaf payForsLeaf;omega]
    rfl

theorem combine (seq : Sequential v g.H) (i h n : Nat) (hi : i < 16) (hh : h < 11)
    (hn : 0 < n) (hn' : n ≤ 1024) (x y : S Leaf)
    (hx : x.val = line (2*n) (cells (g.tree i h))) (hy : y.val.length = n) :
    ∃ (b : S U8) (pairs : S Key) (z : S Leaf),
      core.slice.SliceArray.as_flattened x = ok b ∧
      core.slice.Slice.as_chunks 32#usize b = ok (pairs,Slice.new U8) ∧
      engine.HashEngine.compress_many_32_seq ⟨g.p⟩ pairs (word (tForsNode g.j i (h+1) 0)) y = ok z ∧
      z.val = line n (cells (g.tree i (h+1))) := by
  have := g.hj
  apply fuse seq g.p n hn (by omega) _ (by unfold tForsNode payForsNode;omega) (g.tree i h)
    (g.tree i (h+1)) _ x y hx hy
  intro u _
  unfold tree;rw [merkleBuild,show tForsNode g.j i (h+1) 0+u = tForsNode g.j i (h+1) u by
    unfold tForsNode payForsNode;omega];rfl
end Source.Desktop.Farm.Plot
#print axioms Source.Desktop.Farm.Plot.sprout
#print axioms Source.Desktop.Farm.Plot.combine
