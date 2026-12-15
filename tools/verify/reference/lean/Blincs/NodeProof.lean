import Blincs.Spec

/-! Arithmetic and tree operations on the four-word representation commute
with serialization. This covers the two Dual PRFs, six public node domains,
three chain operations, two quad folds and binary Merkle operations. -/
namespace Blincs.Proof
open SlincsV2EndToEnd SlincsV2S1 SlincsV2Prob Sample Capped
open Blincs.Wire Blincs.Spec Blincs.B3

abbrev Bin := Nat → Nat → Node → Node → Node
abbrev Four := Nat → Nat → Node → Node → Node → Node → Node

def Lifts (h : Core.Binary) (g : Bin) :=
  ∀ i j a b, node (h i j a b) = g i j (node a) (node b)

def Lifts4 (h : Core.Fan) (g : Four) :=
  ∀ i j a b c d, node (h i j a b c d) = g i j (node a) (node b) (node c) (node d)

-- Discharge the `packed` projections while H and D are symbolic. Otherwise
-- kernel conversion can start evaluating the specification's entire XOF.
private theorem single_domains (H : Short) (D : Seed → List UInt8 → Seed)
    (eq : ∀ p a t, (halves (H (seed p) a.bytes t)).1 = node (single p a t)) (p : CV) :
    (∀ j i g a, node (Core.forsLeaf p j i g a) = (packed H D).forsLeaf (seed p) j i g (node a)) ∧
    (∀ (l : Core.Level) t u (c : Fin 64) s a, node (Core.step p l t u c s a) =
       (packed H D).wotsStep (seed p) l.val t u c.val s (node a)) :=
  ⟨fun j i g a => (eq p a (tForsLeaf j i g)).symm,
   fun l t u c s a => (eq p a (tWotsCh l.val t u c.val s)).symm⟩

theorem fstart (k : CV) (j : Nat) (i : Fin 16) (g : Nat) :
    node ((Core.starts k 1024 (tForsPrf j i.val)).atIndex g) = P.prfFors (seed k) j i g :=
  starts k _ _ g

theorem wstart (k : CV) (l : Core.Level) (t u : Nat) (c : Fin 64) :
    node ((Core.starts k 32 (tWotsPrf l.val t u)).atIndex c.val) = P.prfWots (seed k) l t u c :=
  starts k _ _ c.val

theorem fLeaf (p : CV) (j i g : Nat) (s : Row) :
    node (Core.forsLeaf p j i g s) = P.forsLeaf (seed p) j i g (node s) :=
  (single_domains xof Spec.hash xof_one p).1 j i g s

private theorem low (p : CV) (a b : Row) (t : Nat) :
    node (pair p a b t).lo = (halves (xof (seed p) (a.bytes ++ b.bytes) t)).1 := by
  rw [xof_two]; rfl

private theorem binary_domains (H : Short) (D : Seed → List UInt8 → Seed)
    (eq : ∀ p a b t, node (pair p a b t).lo = (halves (H (seed p) (a.bytes ++ b.bytes) t)).1)
    (p : CV) :
    (∀ j i, Lifts (Core.forsNode p j i) ((packed H D).forsNode (seed p) j i)) ∧
    (∀ (l : Core.Level) t, Lifts (Core.htNode p l t) ((packed H D).htNode (seed p) l.val t)) :=
  ⟨fun j i h u a b => eq p a b (tForsNode j i h u),
   fun l t h u a b => eq p a b (tHtNode l.val t h u)⟩

private theorem quad_domains (H : Short) (D : Seed → List UInt8 → Seed)
    (eq : ∀ p a b c d t, (halves (H (seed p) (a.bytes ++ b.bytes ++ c.bytes ++ d.bytes) t)).1 =
      node (quad p a b c d t)) (p : CV) :
    (∀ j, Lifts4 (Core.forsQuad p j) ((packed H D).forsQuad (seed p) j)) ∧
    (∀ (l : Core.Level) t u, Lifts4 (Core.wotsQuad p l t u) ((packed H D).wotsQuad (seed p) l.val t u)) :=
  ⟨fun j l q a b c d => (eq p a b c d (tForsQuad j l q)).symm,
   fun l t u i q a b c d => (eq p a b c d (tWotsQuad l.val t u i q)).symm⟩

theorem forsNode (p : CV) (j i : Nat) : Lifts (Core.forsNode p j i) (P.forsNode (seed p) j i) :=
  (binary_domains xof Spec.hash low p).1 j i

theorem htNode (p : CV) (l : Core.Level) (t : Nat) :
    Lifts (Core.htNode p l t) (P.htNode (seed p) l.val t) :=
  (binary_domains xof Spec.hash low p).2 l t

theorem forsQuad (p : CV) (j : Nat) : Lifts4 (Core.forsQuad p j) (P.forsQuad (seed p) j) :=
  (quad_domains xof Spec.hash xof_four p).1 j

theorem wotsQuad (p : CV) (l : Core.Level) (t u : Nat) :
    Lifts4 (Core.wotsQuad p l t u) (P.wotsQuad (seed p) l.val t u) :=
  (quad_domains xof Spec.hash xof_four p).2 l t u

variable {h : Core.Binary} {g : Bin} {a : Nat → Row} {b : Nat → Node}

theorem build (op : Lifts h g) (leaf : ∀ i, node (a i) = b i) (n i : Nat) :
    node (merkleBuild h a n i) = merkleBuild g b n i := by
  induction n generalizing i with
  | zero => exact leaf _
  | succ _ ih => rw [merkleBuild, op, ih, ih, merkleBuild]

theorem root (op : Lifts h g) (leaf : ∀ i, node (a i) = b i) (n : Nat) :
    node (Tree.build h a n 0).root = merkleBuild g b n 0 := by
  rw [Tree.root_build, build op leaf]

theorem path (op : Lifts h g) (leaf : ∀ i, node (a i) = b i) (n i : Nat) (hi : i < 2^n) :
    ((Tree.build h a n 0).path n i).map node = merkleAuth g b n i := by
  rw [Tree.path_build _ _ n i 0 (Nat.div_eq_of_lt hi)]
  unfold merkleAuth
  suffices ∀ j k t, (merkleAuthFrom h a j k t).map node = merkleAuthFrom g b j k t from this 0 n i
  intro j k t
  induction k generalizing j t with
  | zero => rfl
  | succ _ ih => rw [merkleAuthFrom, List.map_cons, build op leaf, ih, merkleAuthFrom]

theorem climb (op : Lifts h g) (l i : Nat) (x : Row) (auth : List Row) :
    node (merkleEval h l i x auth) = merkleEval g l i (node x) (auth.map node) := by
  induction auth generalizing l i x with
  | nil => rfl
  | cons s ss ih =>
    simp only [merkleEval, List.map_cons]
    split <;> rw [ih, op]

variable {f : Core.Fan} {F : Four}

private theorem group (op : Lifts4 f F) (l i : Nat) : ∀ xs,
    (quadGroup f l i xs).map node = quadGroup F l i (xs.map node)
  | [] | [_] | [_,_] | [_,_,_] => rfl
  | a :: b :: c :: d :: rest => by
    simp only [quadGroup, List.map_cons, op l i a b c d, group op l (i+1) rest]

private theorem defNode : node zero = P.defNode := by rfl

theorem fold16 (op : Lifts4 f F) (xs : List Row) :
    node (quadFold16 f zero xs) = quadFold16 F P.defNode (xs.map node) := by
  unfold quadFold16
  rw [← group op, ← group op]
  cases quadGroup f 1 0 (quadGroup f 0 0 xs) <;> first | exact defNode | rfl

theorem fold64 (op : Lifts4 f F) (xs : List Row) :
    node (quadFold64 f zero xs) = quadFold64 F P.defNode (xs.map node) := by
  unfold quadFold64
  rw [← group op, ← group op, ← group op]
  cases quadGroup f 2 0 (quadGroup f 1 0 (quadGroup f 0 0 xs)) <;> first | exact defNode | rfl

theorem step (p : CV) (l : Core.Level) (t u : Nat) (c : Fin 64) (s : Nat) (x : Row) :
    node (Core.step p l t u c s x) = P.wotsStep (seed p) l.val t u c.val s (node x) :=
  (single_domains xof Spec.hash xof_one p).2 l t u c s x

theorem chain (p : CV) (l : Core.Level) (t u : Nat) (c : Fin 64) (s n : Nat) (x : Row) :
    node (chainIter (Core.step p l t u c) s n x) =
      chainIter (P.wotsStep (seed p) l.val t u c.val) s n (node x) := by
  induction n generalizing s x with
  | zero => rfl
  | succ _ ih => rw [chainIter, ih, step, chainIter]

theorem wotsPk (k p : CV) (l : Core.Level) (t u : Nat) :
    node (Core.wotsPk k p l t u) =
      wotsPkDigitOblivious P (seed p) (P.prfWots (seed k)) l t u := by
  simp only [Core.wotsPk, fold64 (wotsQuad p l t u), List.map_ofFn, Function.comp_def,
    chain, wstart, wotsPkDigitOblivious]

private theorem cut_at (k p : CV) (l : Core.Level) (t u : Nat) (v : Core.Steps) (c : Fin 64) :
    (Core.cuts k p l t u v)[c.val] = chainIter (Core.step p l t u c) 0 (4-v[c.val])
      ((Core.starts k 32 (tWotsPrf l.val t u)).atIndex c.val) := by
  unfold Core.cuts
  dsimp only
  exact Vector.getElem_ofFn c.isLt

theorem cuts (k p : CV) (l : Core.Level) (t u : Nat) (x : Row) (c : Fin 64) :
    node (Core.cuts k p l t u (Core.digits x))[c.val] =
    chainIter (P.wotsStep (seed p) l.val t u c.val) 0 (cutPointOf P (node x) c)
      (P.prfWots (seed k) l t u c) := by
  rw [cut_at, chain, wstart, digits, cutPointOf]

theorem recoverWots (p : CV) (l : Core.Level) (t u : Nat) (x : Row) (s : Core.ChainRow) :
    node (Core.recoverWots p l t u (Core.digits x) s) =
      verifyWotsPk P (seed p) l t u (node x) (fun c => node (s c)) := by
  simp only [Core.recoverWots, fold64 (wotsQuad p l t u), List.map_ofFn, Function.comp_def,
    chain, digits, verifyWotsPk, cutPointOf]

/-- Joining the active leaf at its 64 cuts does not change its public key. -/
theorem finish_cuts (k p : CV) (l : Core.Level) (t u : Nat) (x : Row) :
    let v := Core.digits x
    let ws := Core.cuts k p l t u v
    Core.recoverWots p l t u v (fun c => ws[c.val]) = Core.wotsPk k p l t u := by
  intro v ws
  unfold Core.recoverWots Core.wotsPk
  apply congrArg (quadFold64 _ _)
  apply congrArg List.ofFn
  funext c
  simp only [ws, cut_at]
  have hv : v[c.val] ≤ 4 := Nat.le_trans (Nat.le_of_eq (digits x c)) (verStepOf_le4 P (node x) c)
  have finish (f : Nat → Row → Row) (a : Row) (n : Nat) (hn : n ≤ 4) :
      chainIter f (4-n) n (chainIter f 0 (4-n) a) = chainIter f 0 4 a := by
    have e := chainIter_split f 0 (4-n) n a
    rw [Nat.sub_add_cancel hn, Nat.zero_add] at e
    exact e.symm
  exact finish _ _ _ hv

end Blincs.Proof
