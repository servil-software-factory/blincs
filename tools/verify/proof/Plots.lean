import Grid
open Aeneas Aeneas.Std Result rust_farms
open SlincsV2EndToEnd SlincsV2S1 SlincsV2Prob Sample Capped
namespace Source.Desktop.Farm

structure Plot where
  H : Short
  D : Long
  sk : params.SecretKey
  p : Key
  j : Nat
  ds : Indices
  hj : j < 2^30
  hd : ∀ i : Fin 16, (elt ds i).val < 2048

namespace Plot
variable (g : Plot)

def P := packed g.H g.D
def k := bytes g.sk.sk_seed
def d (i : Nat) := (elt g.ds (Fast.pos 16 i)).val
theorem target (i : Nat) : g.d i < 2048 := g.hd _

def secret (i u : Nat) := lane u (g.H g.k [] (tForsPrf g.j i (u/2)))
def leaf (i u : Nat) := trunc g.H (bytes g.p) (g.secret i u).val (tForsLeaf g.j i u)
def tree (i : Nat) := merkleBuild (g.P.forsNode (bytes g.p) g.j i) (g.leaf i)

def item (i : Nat) : Nat → Node
  | 0 => g.secret i (g.d i)
  | h+1 => g.tree i h (Lookup.sib (g.d i / 2^h))

def recBase (i : Nat) := 32+i*192
def ptr (i s : Nat) := recBase i+s*16

theorem ptr_bnd (i s : Nat) (hi : i < 16) (hs : s < 12) : 32 ≤ ptr i s ∧ ptr i s + 16 ≤ 3104 := by
  unfold ptr recBase;omega

theorem items (i n : Nat) :
    (line n fun h => (g.item i (h+1)).val).flatten =
      Wire.flatten (merkleAuthFrom (g.P.forsNode (bytes g.p) g.j i) (g.leaf i) 0 n (g.d i)) := by
  induction n with
  | zero => simp [line,Wire.flatten,merkleAuthFrom]
  | succ n ih =>
    rw [line_add,List.flatten_append,ih,auth_add _ _ n 1]
    have q : line 1 (fun t => (g.item i (n+t+1)).val) = [(g.item i (n+1)).val] := by simp [line]
    rw [q];simp only [Wire.flatten,Nat.zero_add,merkleAuthFrom,List.map_append,List.map_cons,List.map_nil,
      List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil];rfl

theorem row (i : Fin 16) :
    (line 12 (fun r => (g.item i.val r).val)).flatten = record g.P g.k (bytes g.p) g.j i (elt g.ds i).val := by
  have e : line 12 (fun r => (g.item i.val r).val) = (g.item i.val 0).val ::
      line 11 (fun h => (g.item i.val (h+1)).val) := by rw [line,List.ofFn_succ];rfl
  rw [e,List.flatten_cons,g.items,item,d,Fast.pos_fin];rfl

/-- Partial wire invariant. Different stages mark different slots. The same
    predicate protects all previously written bytes and both exterior spans. -/
structure Marks (initial z : Signature) (done : Nat → Nat → Prop) : Prop where
  front : (bytes z).val.take 32 = (bytes initial).val.take 32
  last : (bytes z).val.drop 3104 = (bytes initial).val.drop 3104
  has : ∀ i r, i < 16 → r < 12 → done i r → Segment (bytes z).val (ptr i r) (g.item i r).val

variable {g} {z y initial : Signature} {seen marked : Nat → Nat → Prop}

theorem Marks.more (m : Marks g initial z seen) (h : ∀ i r, i < 16 → r < 12 → marked i r → seen i r) :
    Marks g initial z marked := ⟨m.front,m.last,fun i r hi hr yes => m.has i r hi hr (h i r hi hr yes)⟩

theorem Marks.add (m : Marks g initial z seen) {i r : Nat} (hi : i < 16) (hr : r < 12)
    (w : (bytes y).val = (bytes z).val.setSlice! (ptr i r) (g.item i r).val)
    (incl : ∀ a b, a < 16 → b < 12 → marked a b → seen a b ∨ a = i ∧ b = r) :
    Marks g initial y marked := by
  have hh := ptr_bnd i r hi hr
  have l := (g.item i r).property
  have room : ptr i r + (g.item i r).val.length ≤ (bytes z).val.length := by rw [(bytes z).property,valLit];omega
  constructor
  · rw [w,← m.front];apply List.ext_getElem?; intro a
    rw [List.getElem?_take,List.getElem?_take];split
    · exact set_outside _ _ _ _ room (by omega)
    · rfl
  · rw [w,← m.last];apply List.ext_getElem?;intro a
    rw [List.getElem?_drop,List.getElem?_drop];exact set_outside _ _ _ _ room (by omega)
  · intro a b ha hb hd;rw [w]
    by_cases eq : a = i ∧ b = r
    · obtain ⟨rfl,rfl⟩ := eq;exact piece _ _ _ room
    · have old := m.has a b ha hb ((incl a b ha hb hd).resolve_right eq)
      apply old.preserve _ _ room;rw [(g.item a b).property,l];unfold ptr recBase;omega

/-- Execute one of the actual window loans and the following copy. -/
theorem stamp (g : Plot) (z : Signature) (i r : Nat) (hi : i < 16) (hr : r < 12) :
    let leaf := buffer (n := 16#usize) (g.item i r)
    ∃ (s : S U8) (f : S U8 → Signature),
      core.array.Array.index_mut (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice U8))
        z ⟨word (ptr i r),word (ptr i r+16)⟩ = ok (s,f) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 s leaf.to_slice = ok leaf.to_slice ∧
      (bytes (f leaf.to_slice)).val = (bytes z).val.setSlice! (ptr i r) (g.item i r).val := by
  intro v
  have hh := ptr_bnd i r hi hr
  obtain ⟨s,f,e,l,h⟩ := rangeWrite z (ptr i r) 16 (by rw [valLit];omega)
  refine ⟨s,f,e,cp _ _ (by rw [l];simp),?_⟩
  rw [bytes_val,h,List.map_setSlice!,Std.Array.to_slice,Slice.from_val,← bytes_val]
  exact congrArg ((bytes z).val.setSlice! (ptr i r)) (congrArg Subtype.val (bytes_buffer (n := 16#usize) (g.item i r)))

def low (i h : Nat) (a b : Nat) := a < i ∧ b < 5 ∨ a = i ∧ b < h
def high (h i : Nat) (a b : Nat) := b < h+1 ∨ (a < i ∧ b = h+1)

theorem Marks.all (m : Marks g initial z (high 11 0)) :
    (bytes z).val = (bytes initial).val.take 32 ++
      records g.P g.k (bytes g.p) g.j (fun i => (elt g.ds i).val) ++ (bytes initial).val.drop 3104 := by
  let f := fun i => (line 12 fun r => (g.item i r).val).flatten
  have e (i : Nat) (hi : i < 16) : ((bytes z).val.drop (32+i*192)).take (12*16) = f i := by
    apply separated _ _ 16 12 (fun r => (g.item i r).val) (fun r _ => (g.item i r).property)
    intro r hr;exact m.has i r hi hr (Or.inl hr)
  have le (i : Nat) (hi : i < 16) : (f i).length = 192 := by
    rw [← e i hi,List.length_take,List.length_drop,(bytes z).property,valLit];omega
  have b := separated (bytes z).val 32 192 16 f le (fun i hi => by
    rw [Segment,le _ hi];exact e i hi)
  have mid : (line 16 f).flatten = records g.P g.k (bytes g.p) g.j (fun i => (elt g.ds i).val) := by
    apply congrArg List.flatten;apply congrArg List.ofFn;funext i;exact g.row i
  rw [← m.front,← m.last,← mid,← b,← List.take_add,List.take_append_drop]
end Plot
end Source.Desktop.Farm
#print axioms Source.Desktop.Farm.Plot.Marks.all
