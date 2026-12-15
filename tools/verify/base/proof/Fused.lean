import Contract
open Aeneas Aeneas.Std Result blincs_verify
open SlincsV2EndToEnd SlincsV2S1 SlincsV2Prob.Sample SlincsV2Prob.Capped
namespace Source

/- The accelerator's additive address progression has no height or direction
   tags in its interface; recover them here, including the first sibling. -/
theorem rise_eq (H : Short) (p : Seed) (base stride : Nat)
    (F : Nat → Nat → Node → Node → Node)
    (op : ∀ h i a b, F (h+1) i a b = trunc H p (a.val ++ b.val) (base+h*stride+i))
    (l i : Nat) (a : Node) (auth : List Node) :
    rise H p stride (base+l*stride) i a auth = merkleEval F l i a auth := by
  induction auth generalizing l i a with
  | nil => rfl
  | cons b s ih =>
    rw [rise,merkleEval,op,op,show base+l*stride+stride = base+(l+1)*stride by
      rw [Nat.succ_mul,Nat.add_assoc]]
    split <;> exact ih _ _ _

theorem rise_room (H : Short) (p : Seed) (d c i : Nat) (s : List Node)
    (r : Room s.length i c d) : ∀ a b rest, s = b::rest →
      c+i/2 < 2^58 ∧ Room rest.length (i/2) (c+d) d ∧
      rise H p d c i a s = rise H p d (c+d) (i/2)
        (trunc H p (if i%2 = 0 then a.val ++ b.val else b.val ++ a.val) (c+i/2)) rest := by
  intro a b rest e; subst s
  unfold Room at *; rw [List.length_cons,Nat.pow_succ,Nat.succ_mul] at r
  exact ⟨by omega,by constructor <;> [omega;exact ⟨by omega,by omega,by omega⟩],rfl⟩

variable {H : Short} {D : Long} {B : Engine}

namespace Fors
open Select

def root (H : Short) (D : Long) (p x : Key) (s : Signature) (i : Fin 16) : Node :=
  let P := packed H D
  let lf := P.forsLeaf (bytes p) (slot x) i.val (digit x i) ((Layout.view s).forsSk i)
  merkleEval (P.forsNode (bytes p) (slot x) i.val) 0 (digit x i) lf ((Layout.view s).forsAuth i)

def roots (H : Short) (D : Long) (p x : Key) (s : Signature) : Roots :=
  table fun i => buffer (root H D p x s i)

theorem room (x : Key) (i : Fin 16) :
    (elt (leafs x) i).val < 2^58 ∧ Room 11 (elt (idx x) i).val (elt (bases x) i).val (2^11) := by
  rw [leaf_v,idx_v,base_v]; have := digit_lt x i; have := slot_lt x; have hi := i.isLt
  unfold tForsLeaf payForsLeaf Room tForsNode payForsNode; omega

theorem roots_eq (H : Short) (D : Long) (p x : Key) (s : Signature) :
    forest16 H p (Layout.records s) (Layout.length_records s) (idx x) (leafs x) (bases x) 2048#u64 =
    roots H D p x s := by
  apply arr_eq
  intro i
  unfold forest16 roots
  rw [elt_table,elt_table]
  simp only [Layout.head,Layout.path,leaf_v,base_v,idx_v,valLit,root]
  let F := (packed H D).forsNode (bytes p) (slot x) i.val
  let c := tForsNode (slot x) i.val 1 0
  have eq (h j : Nat) (a b : Node) :
      F (h+1) j a b = trunc H (bytes p) (a.val ++ b.val) (c+h*2048+j) := by
    rw [show c+h*2048+j = tForsNode (slot x) i.val (h+1) j by
      unfold c tForsNode payForsNode; omega]
    rfl
  have e := rise_eq H (bytes p) c 2048 F eq 0
  rw [Nat.zero_mul,Nat.add_zero] at e
  rw [e]; rfl

theorem forest_call (law : HashLaw B H D) (p x : Key) (s : Signature) (out : Roots) :
    B.forest p (Layout.records s) 12#usize 11#usize (idx x).to_slice
      (some (leafs x).to_slice) (bases x).to_slice 2048#u64 out.to_slice =
      ok (roots H D p x s).to_slice := by
  rw [law.forest _ _ (Layout.length_records s) _ _ _ _ _ (room x),roots_eq H D]
end Fors

namespace Ht
theorem room (j : Nat) (hj : j < 2^30) (l : Fin 3) :
    Room (htHeight l) (htLeaf j l) (tHtNode l.val (htTree j l) 1 0) (2^14) := by
  have := Coord.room j hj l; have := Layout.offsets l
  unfold Room tHtNode payHtNode; omega

theorem ascent (law : HashLaw B H D) (p : Key) (j : Nat) (hj : j < 2^30)
    (s : Signature) (l : Fin 3) (a : Node) :
    B.ascend p (buffer a) (Layout.auth s l) (word (htLeaf j l))
      (word (tHtNode l.val (htTree j l) 1 0)) 16384#u64 =
    ok (buffer (n := 16#usize) (merkleEval ((packed H D).htNode (bytes p) l.val (htTree j l))
      0 (htLeaf j l) a ((Layout.view s).htAuth l))) := by
  let c := tHtNode l.val (htTree j l) 1 0
  have h := room j hj l
  have hb : (word c : U64).val = c := by
    apply wval; change c < 2^64; unfold c; unfold Room at h; omega
  have hi : (word (htLeaf j l) : U32).val = htLeaf j l := by
    have := Coord.room j hj l; apply wval; change _ < 2^32; omega
  rw [law.ascend _ _ _ _ _ _ (by rw [Layout.length_auth];exact (Layout.offsets l).2.2.2.1)
    (by rw [Layout.length_auth,hi,hb]; exact h),bytes_buffer,Layout.auth_eq,hb,hi,valLit]
  let F := (packed H D).htNode (bytes p) l.val (htTree j l)
  have he (k i : Nat) (x y : Node) :
      F (k+1) i x y = trunc H (bytes p) (x.val ++ y.val) (c+k*16384+i) := by
    rw [show c+k*16384+i = tHtNode l.val (htTree j l) (k+1) i by
      unfold c tHtNode payHtNode; omega]
    rfl
  have e := rise_eq H (bytes p) c 16384 F he 0
  rw [Nat.zero_mul,Nat.add_zero] at e
  rw [e]
end Ht
end Source
#print axioms Source.rise_eq
#print axioms Source.rise_room
#print axioms Source.Fors.roots_eq
#print axioms Source.Fors.forest_call
#print axioms Source.Ht.ascent
