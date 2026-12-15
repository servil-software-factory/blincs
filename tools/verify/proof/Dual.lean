import Store
open Aeneas Aeneas.Std Result rust_farms
open SlincsV2EndToEnd SlincsV2S1 SlincsV2Prob Sample Capped
namespace Source.Desktop.Farm

/-- Counter-range service on empty input. The output elements here are
    *32* bytes; no dual sampling or 16-byte lane convention is assumed. -/
def Consecutive (v : VectorOps) (H : Short) : Prop :=
  ∀ (k : Key) (c : U64) (out : S Key) (n : Nat),
    out.val.length = n → 0 < n → n ≤ 8192 → c.val+n ≤ 2^58 →
    ∃ z, v.consecutive k (Std.Array.empty U8).to_slice c out = ok z ∧
      z.val = line n (fun i => buffer (n := 32#usize) (H (bytes k) [] (c.val+i)))

def dual (H : Short) (k : Seed) (start i : Nat) : Node := lane i (H k [] (start+i/2))

theorem halve_pair (H : Short) (k : Seed) (start i : Nat) :
    grouped (cells (dual H k start)) i = buffer (n := 32#usize) (H k [] (start+i)) := by
  have f : (2*i+1)%2 ≠ 0 := by omega
  have g : (2*i+1)/2 = i := by omega
  apply Std.Array.ext
  simp only [grouped,cells,dual,lane,Nat.mul_mod_right,f,↓reduceIte,
    Nat.mul_div_cancel_left _ (by decide : 0 < 2),g,Source.pair,Std.Array.from_val,buffer_val,
    halves,List.map_take,List.map_drop,List.take_append_drop]

theorem halves_flat (H : Short) (k : Seed) (start n : Nat) :
    ((line n (fun i => buffer (n := 32#usize) (H k [] (start+i)))).map Std.Array.val).flatten =
    ((line (2*n) (cells (dual H k start))).map Std.Array.val).flatten := by
  rw [pairwise,funext (halve_pair H k start)]

theorem regroup {n : Usize} (hn : 0 < n.val) (s : S U8) (l : List (A U8 n))
    (h : s.val = (l.map Std.Array.val).flatten) : (Views.chunks n s).val = l := by
  obtain ⟨t,ht,e⟩ := asBlocks hn _ _ h
  simp only [core.slice.Slice.as_chunks,show ¬n.val = 0 by omega,↓reduceIte,Result.ok.injEq,Prod.mk.injEq] at ht
  rw [ht.1,e]

/-- The two actual *mutable* Rust views, with the returned byte area
    re-chunked on writeback. This also rules out the overflow fallbacks. -/
theorem reshape (s : S Leaf) (n : Nat) (len : s.val.length = 2*n) (hn : n ≤ 8192) :
    ∃ (b : S U8) (fb : S U8 → S Leaf) (c : S Key)
      (fc : S Key × S U8 → S U8),
      core.slice.SliceArray.as_flattened_mut s = ok (b,fb) ∧
      core.slice.Slice.as_chunks_mut 32#usize b = ok ((c,Slice.new U8),fc) ∧
      c.val.length = n ∧ ∀ y : S Key, y.val.length = n →
        ∀ l : List Leaf, (y.val.map Std.Array.val).flatten = (l.map Std.Array.val).flatten →
        (fb (fc (y,Slice.new U8))).val = l := by
  have size : n*32 ≤ Usize.max := by
    have := size32;rw [← UScalar.max_USize_eq,UScalar.max];omega
  have eq : (s.val.map Std.Array.val).flatten.length = n*32 := by rw [flat_len,len,valLit];omega
  have le := Nat.le_trans eq.le size
  let b := Slice.from _ le
  have bl : b.val.length = n*32 := by rw [show b.val = _ from Slice.from_val _ le,eq]
  have tail : Views.tail 32#usize b = Slice.new U8 := by
    apply Slice.ext
    rw [Views.tail,Slice.from_val,Slice.new_val,bl,valLit,Nat.mul_div_cancel _ (by decide),← bl,List.drop_length]
  have amount : (Views.chunks 32#usize b).val.length = n := by
    rw [Views.chunks,Slice.from_val,List.length_ofFn,bl,valLit,Nat.mul_div_cancel _ (by decide)]
  unfold core.slice.SliceArray.as_flattened_mut
  rw [dite_eq_left le]
  let restore : S Key × S U8 → S U8 := fun (c,t) =>
    let flat := (c.val.map Std.Array.val).flatten ++ t.val
    if h : flat.length ≤ Usize.max then .from flat h else b
  refine ⟨b,_,Views.chunks 32#usize b,restore,rfl,?_,amount,?_⟩
  · simp only [core.slice.Slice.as_chunks_mut,show 32#usize.val ≠ 0 by decide,↓reduceIte,tail,restore]
  · intro y ly l flat
    have cap : ((y.val.map Std.Array.val).flatten ++ (Slice.new U8).val).length ≤ Usize.max := by
      rw [Slice.new_val,List.append_nil,flat_len,ly,valLit];exact size
    simp only [restore,show 16#usize.val ≠ 0 by decide,cap,↓reduceDIte,↓reduceIte]
    apply regroup (by simp)
    rw [Slice.from_val,Slice.new_val,List.append_nil,flat]

variable {H : Short} [v : VectorOps]

theorem fill (law : Consecutive v H) (sk : params.SecretKey) (base n : Nat)
    (hn : 16 ≤ n) (maxN : n ≤ 8192) (room : base+n ≤ 2^58) (x : S Leaf) (hx : x.val.length = 2*n) :
    ∃ y, sk.fill_dual_prf (word base) x = ok y ∧ y.val = line (2*n) (cells (dual H (bytes sk.sk_seed) base)) := by
  obtain ⟨b,fb,c,fc,hb,hc,lc,back⟩ := reshape x n hx maxN
  have wc : (word base : U64).val = base := wval (show base < 2^64 by omega)
  obtain ⟨z,ez,hz⟩ := law sk.sk_seed (word base) c n lc (by omega) maxN (by rwa [wc])
  rw [wc] at hz
  have bulk : 16#usize ≤ c.len := by rw [UScalar.le_equiv,valLit,Slice.len_val,Slice.length,lc];exact hn
  refine ⟨fb (fc (z,Slice.new U8)),?_,back z (by rw [hz,line_len]) _ (by rw [hz,halves_flat])⟩
  simp only [params.SecretKey.fill_dual_prf,hb,hc,bind_ok,uncurry_apply_pair,empty,yes,ge_iff_le,bulk,
    ↓reduceIte,new,engine.HashEngine.compress_counter_range_empty_32,Std.lift,
    blake3_servil_core.throughput.TreeHasher.compress_counter_range,ez]
end Source.Desktop.Farm
#print axioms Source.Desktop.Farm.fill
