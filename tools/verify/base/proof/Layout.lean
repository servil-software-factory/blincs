import MerklePair
open Aeneas Aeneas.Std Result SlincsV2EndToEnd SlincsV2Prob.Sample
namespace Source

/-- An array read with an index in the nominal shape, not the run-time length. -/
def elt {T : Type} {n} (a : A T n) (i : Fin n.val) : T :=
  a.val[i.val]'(by rw [a.property]; exact i.isLt)

theorem tab {T : Type} {n} (a : A T n) : List.ofFn (elt a) = a.val := by
  apply List.ext_getElem (by simp); intros; rw [List.getElem_ofFn]; rfl

def table {T : Type} {n : Usize} (f : Fin n.val → T) : A T n :=
  .from (List.ofFn f) (by rw [List.length_ofFn])

@[simp] theorem table_val {T : Type} {n : Usize} (f : Fin n.val → T) :
    (table (n := n) f).val = List.ofFn f := Std.Array.from_val _ _

theorem elt_table {T : Type} {n : Usize} (f : Fin n.val → T) (i : Fin n.val) :
    elt (table (n := n) f) i = f i := by
  unfold elt; simp only [table_val,List.getElem_ofFn]

theorem arr_eq {T : Type} {n} {a b : A T n} (h : ∀ i, elt a i = elt b i) : a = b := by
  apply Std.Array.ext; rw [← tab a,← tab b,funext h]

theorem read_elt {T : Type} {n} (a : A T n) (i : Usize) (k : Fin n.val) (h : i.val = k.val) :
    Std.Array.index_usize a i = ok (elt a k) := by
  rw [ix _ _ (by rw [h]; exact k.isLt)]; simp only [h,elt]

namespace Layout
abbrev Sig := Sig128 Node Seed

def wo : Fin 3 → Nat
  | ⟨0,_⟩ => 3104
  | ⟨1,_⟩ => 4256
  | ⟨2,_⟩ => 5408

def ao : Fin 3 → Nat
  | ⟨0,_⟩ => 4128
  | ⟨1,_⟩ => 5280
  | ⟨2,_⟩ => 6432

theorem offsets (l : Fin 3) :
    wo l + 1024 = ao l ∧ ao l % 16 = 0 ∧ ao l / 16 + htHeight l ≤ 416 ∧
    htHeight l ≤ 14 ∧ wo l + 1024 ≤ 6656 := by
  match l with
  | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => simp [wo,ao,htHeight]

def view (s : Signature) : Sig where
  rand := bytes (salt32 s)
  forsSk i := bytes (takeBuf s (32+i.val*192) 16#usize (by simp; omega))
  forsAuth i := List.ofFn fun j : Fin 11 =>
    bytes (takeBuf s (32+i.val*192 + 16+j.val*16) 16#usize (by simp; omega))
  wotsSig l c := bytes (takeBuf s (wo l+c.val*16) 16#usize (by have := offsets l; simp; omega))
  htAuth l := List.ofFn fun i : Fin (htHeight l) => bytes
    (takeBuf s (ao l+i.val*16) 16#usize (by have := offsets l; simp; omega))

theorem view_wf (s : Signature) : (view s).wellFormed := by
  simp only [Sig128.wellFormed,view,List.length_ofFn,and_self,implies_true]

/-- No honesty/canonicity hypothesis: this decoder equation holds for every 6656-byte string. -/
theorem view_dec (s : Signature) : concreteDecSig (bytes s).val = some (view s) := by
  have h : (bytes s).val.length = 6656 := (bytes s).property
  unfold concreteDecSig view salt32
  rw [dite_eq_left h]
  simp only [take_bytes]
  congr 2
  · funext l c; match l with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => rfl
  · funext l; match l with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => rfl

def nodes (s : Signature) : S Leaf := Views.chunks 16#usize s.to_slice
def records (s : Signature) := part (nodes s) 2 192
def auth (s : Signature) (l : Fin 3) := part (nodes s) (ao l/16) (htHeight l)
def wots (s : Signature) (l : Fin 3) := part s.to_slice (wo l) 1024

theorem chunks (s : Signature) : core.slice.Slice.as_chunks 16#usize s.to_slice =
    ok (nodes s,Slice.new U8) := by
  have e : Views.tail 16#usize s.to_slice = Slice.new U8 := by
    apply Slice.ext; simp [Views.tail]
  simp [core.slice.Slice.as_chunks, nodes,e]

@[simp] theorem length_nodes (s : Signature) : (nodes s).val.length = 416 := by
  simp only [nodes,Views.chunks,Slice.from_val,List.length_ofFn]
  simp
@[simp] theorem length_records (s : Signature) : (records s).val.length = 192 := by simp [records]
@[simp] theorem length_auth (s : Signature) (l : Fin 3) : (auth s l).val.length = htHeight l := by
  have := offsets l
  simp only [auth,part_val,List.length_take,List.length_drop,length_nodes]; omega
@[simp] theorem length_wots (s : Signature) (l : Fin 3) : (wots s l).val.length = 1024 := by
  have := offsets l
  rw [wots,part_val,List.length_take,List.length_drop]; simp; omega

theorem nth (s : Signature) (i : Nat) (h : i < (nodes s).val.length) :
    (nodes s).val[i].val = (s.val.drop (i*16)).take 16 := by
  simp only [nodes,Views.chunks,Slice.from_val,List.getElem_ofFn,Views.block,
    Std.Array.from_val,valLit]
  simp

theorem head (s : Signature) (i : Fin 16) (h : i.val*12 < (records s).val.length) :
    bytes ((records s).val[i.val*12]) = (view s).forsSk i := by
  apply Subtype.ext
  simp only [bytes_val,records,part_val,List.getElem_take,List.getElem_drop,nth,view,take_val,valLit]
  rw [show (2+i.val*12)*16 = 32+i.val*192 by omega]

def tail (xs : S Leaf) (i : Fin 16) (h : xs.val.length = 192) :=
  List.ofFn fun j : Fin 11 => bytes (xs.val[i.val*12+1+j.val]'(by omega))

theorem path (s : Signature) (i : Fin 16) :
    tail (records s) i (length_records s) = (view s).forsAuth i := by
  simp only [tail,view]; apply congrArg (List.ofFn (n := 11)); funext j; apply Subtype.ext
  simp only [bytes_val,records,part_val,List.getElem_take,List.getElem_drop,nth,take_val,valLit]
  rw [show (2+(i.val*12+1+j.val))*16 = 32+i.val*192+16+j.val*16 by omega]

theorem auth_eq (s : Signature) (l : Fin 3) :
    (auth s l).val.map bytes = (view s).htAuth l := by
  apply List.ext_getElem (by rw [List.length_map,length_auth]; simp only [view,List.length_ofFn])
  intro i _ _; apply Subtype.ext
  simp only [List.getElem_map,bytes_val,auth,part_val,List.getElem_take,List.getElem_drop,nth,
    view,List.getElem_ofFn,take_val,valLit]
  have := offsets l
  rw [show (ao l/16+i)*16 = ao l+i*16 by omega]

def row (v : S U8) (h : v.val.length = 1024) (i : Fin 64) : Node :=
  sliceBytes (v.val.map byte) (i.val*16) 16 (by rw [List.length_map]; omega)

theorem row_eq (s : Signature) (l : Fin 3) :
    row (wots s l) (length_wots s l) = (view s).wotsSig l := by
  funext i; apply Subtype.ext
  simp only [row,sliceBytes,List.map_take,List.map_drop,wots,part_val,view,bytes_val,take_val,
    valLit,Std.Array.to_slice,Slice.from_val,List.drop_take,List.take_take,List.drop_drop]
  rw [Nat.min_eq_left (by omega)]
end Layout
end Source

#print axioms Source.Layout.view_dec
#print axioms Source.Layout.head
#print axioms Source.Layout.path
#print axioms Source.Layout.auth_eq
#print axioms Source.Layout.row_eq
