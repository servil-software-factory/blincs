import Canopy
open Aeneas Aeneas.Std Result ControlFlow rust_farms
open SlincsV2EndToEnd SlincsV2S1 SlincsV2Prob Sample Capped
namespace Source.Desktop.Farm.Plot

variable (g : Plot)

def spread (h n : Nat) := grid n (fun i => cells (g.tree i h))

theorem nextRow (h n i u : Nat) (hu : u < n) :
    trunc g.H (bytes g.p) (bytes (grouped (g.spread h (2*n)) (i*n+u))).val (g.addr (h+1) n (i*n+u)) =
    g.tree i (h+1) u := by
  have idx : 2*(i*n+u) = i*(2*n) + 2*u := by rw [Nat.mul_add,Nat.mul_left_comm]
  have e (x y : Node) : (bytes (Source.pair (buffer x) (buffer y))).val = x.val ++ y.val := by
    simp [Source.pair,Function.comp_def]
  unfold grouped spread addr
  rw [idx,Nat.add_assoc (i*(2*n)) (2*u), cell _ _ (show 2*u < 2*n by omega),
      cell _ _ (show 2*u+1 < 2*n by omega), cell _ _ hu, cells,cells,e]
  unfold tree;rw [merkleBuild]
  rfl

/-- Prove the indexed SIMD computation for all 16 trees simultaneously.
    The boundary is compression of unrelated 32-byte blocks at supplied
    counters, not a Merkle oracle and not tree-aware. -/
theorem wave [B : blincs_verify.Engine] (batch : Zipped B g.H)
    {n m : Usize} (h w : Nat) (hh : h < 11) (pos : 0 < w) (hw : w ≤ 64)
    (a : A Leaf n) (b : A Leaf m) (c : Ctrs) (cap : 16*w ≤ m.val)
    (ha : g.Rows h (2*w) a.val) (hc : Run c.val 0 (16*w) (g.words (h+1) w)) :
    ∃ (flat : S U8) (pairs : S Key) (d : S Leaf) (f : S Leaf → A Leaf m) (z : S Leaf),
    core.slice.SliceArray.as_flattened (part a.to_slice 0 (16*(2*w))) = ok flat ∧
    core.slice.Slice.as_chunks 32#usize flat = ok (pairs,Slice.new U8) ∧
    core.array.Array.index_mut (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeToUsizeSlice Leaf))
        b ⟨word (16*w)⟩ = ok (d,f) ∧
    engine.HashEngine.compress_many ⟨g.p⟩ pairs (part c.to_slice 0 (16*w)) d = ok z ∧
    g.Rows (h+1) w (f z).val := by
  have r : Run a.val 0 (16*(2*w)) (g.spread h (2*w)) := rows (by omega) ha
  have flatEq := readFront r
  have split : (part a.to_slice 0 (16*(2*w))).val = line (2*(16*w)) (g.spread h (2*w)) := by
    rw [flatEq,show 2*(16*w) = 16*(2*w) by omega]
  obtain ⟨flat,pairs,ef,ep,vp⟩ := viewPairs _ _ _ (by omega) split
  have wo : (word (16*w) : Usize).val = 16*w := wval (small (by omega))
  obtain ⟨d,f,ed,ld,bk⟩ := front b (word (16*w)) (by rwa [wo])
  obtain ⟨z,ez,res⟩ := applyMany batch g.p pairs (part c.to_slice 0 (16*w)) d (16*w) _
    (g.addr (h+1) w) (.inl rfl) vp (readFront hc) (ld.trans wo) (by omega) (by omega)
    (fun _ e => g.safeC (by omega) pos hw e)
  refine ⟨flat,pairs,d,f,z,ef,ep,ed,ez,?_⟩
  intro i hi
  rw [bk,res]
  have wrote := run_set b.val 0 (16*w) (cells fun j => trunc g.H (bytes g.p)
      (bytes (grouped (g.spread h (2*w)) j)).val (g.addr (h+1) w j)) (by rw [b.property];omega)
  intro u hu
  have e := wrote _ (inside hi hu)
  rw [Nat.zero_add,cells,g.nextRow h w i u hu] at e
  exact e

theorem kMul (w : Nat) (hw : w ≤ 128) : params.FORS_K * (word w : Usize) = ok (word (16*w) : Usize) := by
  have h := sizeMul 16 w (by decide) (by omega)
  rw [sz (i := 16) (by decide)] at h
  unfold params.FORS_K;exact h
end Source.Desktop.Farm.Plot
#print axioms Source.Desktop.Farm.Plot.wave
