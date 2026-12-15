import Connect
open Aeneas Aeneas.Std Result
open SlincsV2EndToEnd SlincsV2Prob Sample Capped
namespace Source.Optimized
open Desktop.Farm

/- A concrete joint value semantics for ALL required primitives. These
    functions are defined from two raw compression/hash definitions only;
    no signature or verifier is computed by the library, even in the model.
    No identification of this semantics with a native implementation. -/
namespace Model

def emit {T : Type} (out : S T) (f : Nat → T) : S T :=
  .from (line out.val.length f) (by rw [line_len];exact out.property)

def read {T : Type} [Inhabited T] (s : S T) (i : Nat) : T := s.val[i]?.getD default

theorem atLine {T : Type} [Inhabited T] {s : S T} {n : Nat} {f : Nat → T}
    (h : s.val = line n f) (i : Nat) (hi : i < n) : read s i = f i := by
  rw [read,h,line,List.getElem?_ofFn,dite_eq_left hi];rfl

@[instance_reducible] def vectors (H : Short) : VectorOps where
  seq32 p x c out := ok (emit out (cells fun i => trunc H (bytes p) (bytes (read x i)).val (c.val+i)))
  consecutive k x c out := ok (emit out (fun i => buffer (H (bytes k) (x.val.map byte) (c.val+i))))
  chains p x c s out := ok (emit out (cells fun i => iter16 H (bytes p) (read c i).val s.val (bytes (read x i))))
  strided p x c stride s out := ok (emit out (cells fun i =>
    iter16 H (bytes p) (c.val+i*stride.val) s.val (bytes (read x i))))

theorem vector (H : Short) : Bulk (vectors H) H := by
  constructor
  · intro p x c out n f hx ho _ _ _
    refine ⟨_,rfl,?_⟩
    rw [emit,Slice.from_val,ho];apply line_eq;intro i hi
    simp only [cells,atLine hx i hi]
  · intro k c out n ho _ _ _
    refine ⟨_,rfl,?_⟩
    rw [emit,Slice.from_val,ho];rfl
  · intro p x c stride s out n f hx ho _ _ _ _ _ _
    refine ⟨_,rfl,?_⟩
    rw [emit,Slice.from_val,ho];apply line_eq;intro i hi
    simp only [cells,atLine hx i hi,bytes_buffer]
  · intro p x c s out n f t hx hc ho _ _ _ _ room
    refine ⟨_,rfl,?_⟩
    rw [emit,Slice.from_val,ho];apply line_eq;intro i hi
    have w := wval (t := .U64) (n := t i) (by have := room _ hi;change _ < 2^64;omega)
    simp only [cells,atLine hx i hi,atLine hc i hi,w,bytes_buffer]

theorem zipped (H : Short) (D : Long) : Zipped (Fast.raw (Fast.valueBackend H D)) H := by
  intro m p x cs out n f c _ hx hc _ _ _ room
  refine ⟨_,rfl,?_⟩
  rw [Slice.from_val,Fast.rows,hx,hc]
  apply List.ext_getElem (by rw [List.length_zipWith,line_len,line_len,line_len,min_self])
  intro i _ hi
  rw [line_len] at hi
  have w := wval (t := .U64) (n := c i) (by have := room _ hi;change _ < 2^64;omega)
  simp only [List.getElem_zipWith,line,List.getElem_ofFn,w,Fast.hash,cells]
end Model

def concrete : Services := ⟨Fast.Concrete.model,Model.vectors Blincs.Spec.xof⟩
abbrev Matches (e : Services) := Conforms e Blincs.Spec.xof Blincs.Spec.hash

theorem matchesConcrete : Matches concrete :=
  ⟨Fast.Concrete.consistent,fun _ _ => rfl,Model.zipped _ _,Model.vector _⟩

/-- No remaining value hypotheses in the mathematical BLAKE3 interpretation. -/
theorem model_refines (q : Memory) (h64 : System.Platform.numBits = 64) :
    Review.Transfer.Refines Blincs.Spec.P (rust concrete q h64) (Desktop.Represents Blincs.Spec.P) :=
  refines matchesConcrete q h64
end Source.Optimized
#print axioms Source.Optimized.matchesConcrete
#print axioms Source.Optimized.model_refines
