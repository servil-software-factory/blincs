import QuadPass
open Aeneas Aeneas.Std Result rust_lanes
open SlincsV2EndToEnd SlincsV2S1 SlincsV2Prob Sample Capped
namespace Source.Desktop.Farm.Chunk

def bundle (f : Nat → Leaf) (i : Nat) : Block64 :=
  Quad.combine (f (4*i)) (f (4*i+1)) (f (4*i+2)) (f (4*i+3))

theorem fourwise (n : Nat) (f : Nat → Leaf) :
    ((line (4*n) f).map Std.Array.val).flatten = ((line n (bundle f)).map Std.Array.val).flatten := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm (4*n),line_add,show n+1 = 1+n by omega,line_add]
    have e : (fun i => bundle f (1+i)) = bundle (fun i => f (4+i)) := by
      funext i;unfold bundle;rw [Nat.mul_add,Nat.mul_one];simp only [Nat.add_assoc]
    rw [e,List.map_append,List.flatten_append,List.map_append,List.flatten_append,ih]
    congr 1
    simp [line,bundle,Quad.combine,List.append_assoc]

theorem view4 (s : S Leaf) (n : Nat) (f : Nat → Leaf) (hn : n ≤ 4096)
    (h : s.val = line (4*n) f) :
    ∃ (b : S U8) (p : S Block64), core.slice.SliceArray.as_flattened s = ok b ∧
      core.slice.Slice.as_chunks 64#usize b = ok (p,Slice.new U8) ∧ p.val = line n (bundle f) := by
  have le : (s.val.map Std.Array.val).flatten.length ≤ Usize.max := by
    rw [h,flat_len,line_len,valLit,← UScalar.max_USize_eq,UScalar.max];have := size32;omega
  let b := Slice.from _ le
  have eq : b.val = ((line n (bundle f)).map Std.Array.val).flatten := by
    rw [show b.val = _ from Slice.from_val _ le,h,fourwise]
  obtain ⟨p,hp,l⟩ := asBlocks (by simp) b _ eq
  exact ⟨b,p,by rw [core.slice.SliceArray.as_flattened,dite_eq_left le],hp,l⟩

theorem qgroup (Q : Nat → Nat → Node → Node → Node → Node → Node) (h n i : Nat) (f : Nat → Node) :
    quadGroup Q h i (line (4*n) f) = line n (fun j =>
      Q h (i+j) (f (4*j)) (f (4*j+1)) (f (4*j+2)) (f (4*j+3))) := by
  induction n generalizing i f with
  | zero => simp [line,quadGroup]
  | succ n ih =>
    have four (g : Nat → Node) : line 4 g = [g 0,g 1,g 2,g 3] := rfl
    have next (g : Nat → Node) : line (n+1) g = g 0 :: line n (fun j => g (j+1)) := by
      rw [line,List.ofFn_succ];rfl
    rw [Nat.mul_succ,Nat.add_comm (4*n),line_add,four,List.cons_append,List.cons_append,List.cons_append,
      List.cons_append,List.nil_append,quadGroup,ih,next]
    congr 1
    apply line_eq;intro j _
    rw [show i+1+j = i+(j+1) by omega,show 4*(j+1) = 4+4*j by omega]
    simp only [Nat.add_assoc]

variable (g : Chunk)
def q (i : Nat) := g.P.wotsQuad (bytes g.p) g.l.val g.t (g.start+i)

def reduce (h m : Nat) (f : Nat → Node) (j : Nat) : Node :=
  g.q (j/m) h (j%m) (f (4*j)) (f (4*j+1)) (f (4*j+2)) (f (4*j+3))

def ctrGrid (h m : Nat) := grid m (g.counter h)

theorem quad_value (f : Nat → Node) (h n j : Nat) :
    trunc g.H (bytes g.p) (bytes (bundle (cells f) j)).val (g.ctrGrid h n j) = g.reduce h n f j := by
  unfold bundle;rw [Quad.together];simp only [cells,bytes_buffer];rfl

/-- Grouping multiple leaves into one flat SIMD invocation does not move
    a child, parent or counter across a 64-endpoint leaf boundary. -/
theorem align (i h m : Nat) (f : Nat → Node) :
    quadGroup (g.q i) h 0 (line (4*m) (fun j => f (i*(4*m)+j))) =
      line m (fun j => g.reduce h m f (i*m+j)) := by
  rw [qgroup];apply line_eq;intro j hj
  have a : (i*m+j)/m = i := by
    rw [Nat.mul_comm i m,Nat.mul_add_div (by omega),Nat.div_eq_of_lt hj,Nat.add_zero]
  have b : (i*m+j)%m = j := by rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hj]
  simp only [reduce,a,b,Nat.zero_add]
  rw [show 4*(i*m+j) = i*(4*m)+4*j by rw [Nat.mul_add,Nat.mul_left_comm]]
  simp only [Nat.add_assoc]

def q16 := g.reduce 0 16 g.endpt
def q4 := g.reduce 1 4 g.q16
def q1 := g.reduce 2 1 g.q4

theorem final (i : Nat) (hi : i < 256) :
    g.q1 i = tileLeaf g.P g.k (bytes g.p) g.l g.t (g.start+i) := by
  let leaf : Leaf := .repeat _ 0#u8
  have e : (List.ofFn fun c : Fin 64 => chainIter (g.P.wotsStep (bytes g.p) g.l.val g.t (g.start+i) c.val)
      0 4 (g.P.prfWots g.k g.l g.t (g.start+i) c)) = line (4*16) (fun j => g.endpt (i*(4*16)+j)) := by
    apply congrArg List.ofFn;funext c
    exact ((g.end_eq i hi leaf c.val).trans ((g.addr i hi leaf).agree 4 c)).symm
  unfold tileLeaf wotsPkDigitOblivious quadFold64
  rw [e]
  have e0 := g.align i 0 16 g.endpt
  have e1 := g.align i 1 4 g.q16
  have e2 := g.align i 2 1 g.q4
  unfold q at e0 e1 e2
  rw [e0]
  unfold q16 at e1
  rw [show 4*4 = 16 from rfl] at e1
  rw [e1]
  unfold q4 q16 at e2
  rw [show 4*1 = 4 from rfl] at e2
  rw [e2]
  simp only [line,List.ofFn_succ,List.ofFn_zero,Fin.val_zero,Nat.mul_one,Nat.add_zero];rfl
end Source.Desktop.Farm.Chunk
#print axioms Source.Desktop.Farm.Chunk.final
