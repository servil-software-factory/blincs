import Blincs.NodeProof

/-! Construction of all signature fields from the seed, coins and message.
In particular, neither the active WOTS leaf nor the FORS openings nor the
initial L2 tree is a premise of the final theorem. -/
namespace Blincs.Proof
open SlincsV2EndToEnd SlincsV2S1 SlincsV2Prob Sample Capped
open Blincs.Wire Blincs.Spec Blincs.B3

variable (k p : CV)

private abbrev leaves := forsLeafHashesOf P (seed p) (P.prfFors (seed k))

private theorem fLeafRow (j : Nat) (i : Fin 16) (g : Nat) :
    node (Core.forsLeaf p j i.val g ((Core.starts k 1024 (tForsPrf j i.val)).atIndex g)) =
      leaves k p j i g := by
  rw [fLeaf, fstart]; rfl

private theorem secret (j : Nat) (idx : Core.Indices) (i : Fin 16) :
    node (Core.openForest k p j idx)[i.val].secret = P.prfFors (seed k) j i (idx i) := by
  simp only [Core.openForest, Vector.getElem_ofFn, Core.openTree, fstart]

private theorem auth (j : Nat) (idx : Core.Indices) (i : Fin 16) (hi : idx i < 2^11) :
    (Core.openForest k p j idx)[i.val].auth.map node =
      buildForsAuthFromLeaves P (seed p) (leaves k p) j i (idx i) := by
  simp only [Core.openForest, Vector.getElem_ofFn, Core.openTree]
  exact path (forsNode p j i.val) (fLeafRow k p j i) 11 (idx i) hi

theorem forestPk (j : Nat) (idx : Core.Indices) :
    node (Core.forestPk p j (Core.openForest k p j idx)) =
      buildForsPkFromLeaves P (seed p) (leaves k p) j := by
  rw [Core.forestPk, fold16 (forsQuad p j), List.map_ofFn, buildForsPkFromLeaves]
  apply congrArg (quadFold16 _ _)
  apply congrArg List.ofFn
  funext i
  simp only [Function.comp_def, Core.openForest, Vector.getElem_ofFn, Core.openTree]
  exact root (forsNode p j i.val) (fLeafRow k p j i) 11

private theorem target (l : Core.Level) (t u : Nat) (x : Row) :
    let v := Core.digits x
    let ws := Core.cuts k p l t u v
    let pk := Core.recoverWots p l t u v (fun c => ws[c.val])
    (fun i => if i = u then pk else Core.wotsPk k p l t i) = Core.wotsPk k p l t := by
  intro v ws pk
  have e : pk = Core.wotsPk k p l t u := finish_cuts k p l t u x
  funext i; split
  · subst i; exact e
  · rfl

private abbrev layerLeaves (l : Core.Level) (t : Nat) :=
  wotsPkDigitOblivious P (seed p) (P.prfWots (seed k)) l t

private theorem lowerRoot (l : Core.Level) (j : Nat) (x : Row) :
    node (Core.lower k p l j x).root = merkleBuild (P.htNode (seed p) l.val (htTree j l))
      (layerLeaves k p l (htTree j l)) (htHeight l) 0 := by
  simp only [Core.lower, target k p l (htTree j l) (htLeaf j l) x]
  exact root (htNode p l (htTree j l)) (wotsPk k p l (htTree j l)) (htHeight l)

private theorem leaf_lt (j : Nat) (hj : j < 2^30) (l : Core.Level) : htLeaf j l < 2^htHeight l := by
  rcases l with ⟨i,h⟩
  have : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases this with rfl|rfl|rfl <;> simp only [htLeaf, htHeight, Nat.shiftRight_eq_div_pow] <;> omega

private theorem lowerAuth (l : Core.Level) (j : Nat) (x : Row) (hj : j < 2^30) :
    (Core.lower k p l j x).auth.map node = merkleAuth (P.htNode (seed p) l.val (htTree j l))
      (layerLeaves k p l (htTree j l)) (htHeight l) (htLeaf j l) := by
  simp only [Core.lower, target k p l (htTree j l) (htLeaf j l) x]
  exact path (htNode p l (htTree j l)) (wotsPk k p l (htTree j l)) _ _ (leaf_lt j hj l)

private def sigAt (Q : Prim Msg) (sk p : Seed) (j : Nat) (l : Core.Level) (x : Node) (c : Fin 64) :=
  chainIter (Q.wotsStep p l.val (htTree j l) (htLeaf j l) c.val) 0
    (cutPointOf Q x c) (Q.prfWots sk l (htTree j l) (htLeaf j l) c)

private theorem lowerCuts (l : Core.Level) (j : Nat) (x : Row) :
    (fun c : Fin 64 => node (Core.lower k p l j x).wire[c.val]) =
      sigAt P (seed k) (seed p) j l (node x) := by
  funext c
  simp only [Core.lower, cuts, sigAt]

private theorem topCuts (j : Nat) (x : Row) :
    (fun c : Fin 64 => node (Core.cuts k p 2 0 (htLeaf j 2) (Core.digits x))[c.val]) =
      sigAt P (seed k) (seed p) j 2 (node x) := by
  funext c
  simp only [cuts, sigAt, show htTree j 2 = 0 by rfl]

theorem topRoot : node (Core.topTree k p).root = keyGenTopG0 P (seed p) (P.prfWots (seed k)) :=
  root (htNode p 2 0) (wotsPk k p 2 0) 14

theorem topAuth (u : Nat) (hu : u < 2^14) :
    ((Core.topTree k p).path 14 u).map node = l2CachedAuthG0 P (seed p) (P.prfWots (seed k)) u :=
  path (htNode p 2 0) (wotsPk k p 2 0) _ _ hu

private theorem per_layer {α : Type} {x y : Core.Level → α}
    (a : x 0 = y 0) (b : x 1 = y 1) (c : x 2 = y 2) : x = y := by
  funext ⟨i,h⟩
  have : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases this with rfl|rfl|rfl
  · exact a
  · exact b
  · exact c

private theorem paths (a b c : List Row) :
    (fun l => (Core.byLayer a b c l).map node) = Core.byLayer (a.map node) (b.map node) (c.map node) :=
  per_layer rfl rfl rfl

private theorem wires (a b c : Core.ChainRow) :
    (fun l i => node (Core.byLayer a b c l i)) =
    Core.byLayer (fun i => node (a i)) (fun i => node (b i)) (fun i => node (c i)) :=
  per_layer rfl rfl rfl

-- Split the paper's lazy signer at the digest. This auxiliary expression
-- uses the same coordinate functions as the executable. Prove the split for
-- *all* suites so conversion need not evaluate a BLAKE3 tree.
private def scheduled (Q : Prim Msg) (sk p r : Seed) (j : Nat) (idx : Core.Indices) : Wire.Sig :=
  let fs := Q.prfFors sk
  let ws := Q.prfWots sk
  let hashes := forsLeafHashesOf Q p fs
  let f := buildForsPkFromLeaves Q p hashes j
  let leavesAt l := wotsPkDigitOblivious Q p ws l (htTree j l)
  let joinAt l := Q.htNode p l.val (htTree j l)
  let rootAt l := merkleBuild (joinAt l) (leavesAt l) (htHeight l) 0
  let pathAt l := merkleAuth (joinAt l) (leavesAt l) (htHeight l) (htLeaf j l)
  let atLayer := sigAt Q sk p j
  { rand := r
    forsSk := fun i => fs j i (idx i)
    forsAuth := fun i => buildForsAuthFromLeaves Q p hashes j i (idx i)
    wotsSig := Core.byLayer (atLayer 0 f) (atLayer 1 (rootAt 0)) (atLayer 2 (rootAt 1))
    htAuth := Core.byLayer (pathAt 0) (pathAt 1) (l2CachedAuthG0 Q p ws (htLeaf j 2)) }

private theorem schedule (Q : Prim Msg) (sk p r : Seed) (m : Msg) (j : Nat) (idx : Core.Indices)
    (he : Q.hMsg p r m = (j,idx)) :
    signLazyG0 Q p (Q.prfFors sk) (Q.prfWots sk) r m = scheduled Q sk p r j idx ∧
    j < 2^30 ∧ ∀ i, idx i < 2^11 := by
  have hj := Q.hMsg_J_lt p r m
  have hi := Q.hMsg_fidx_lt p r m
  rw [he] at hj hi
  refine ⟨?_,hj,hi⟩
  unfold signLazyG0; rw [he]
  simp only [scheduled, Sig128.mk.injEq, true_and]
  constructor <;> apply per_layer <;> rfl

private theorem fields (r : CV) (j : Nat) (idx : Core.Indices) (hj : j < 2^30)
    (hi : ∀ i, idx i < 2^11) :
    view (Core.signCore k p (Core.topTree k p) r j idx) = scheduled P (seed k) (seed p) (seed r) j idx := by
  have hs := secret k p j idx
  have ha := fun i => auth k p j idx i (hi i)
  have hf := forestPk k p j idx
  have hw := fun l => lowerCuts k p l j
  have ht := topCuts k p j
  have hr := fun l => lowerRoot k p l j
  have hu := fun l x => lowerAuth k p l j x hj
  have hv := topAuth k p _ (leaf_lt j hj 2)
  unfold leaves at ha hf
  unfold layerLeaves at hu hr
  -- From here the eight component equalities suffice. Keep the suite
  -- abstract; no implicit reduction of a cryptographic expression is needed.
  unfold Core.signCore
  generalize P = Q at hs ha hf hw ht hr hu hv ⊢
  generalize Core.openForest k p j idx = f at hs ha hf ⊢
  generalize Core.forestPk p j = foldForest at hf ⊢
  generalize Core.lower k p = lower at hw hr hu ⊢
  generalize Core.cuts k p = makeCuts at ht ⊢
  generalize Core.topTree k p = top at hv ⊢
  as_aux_lemma =>
    simp only [view, scheduled, wires, paths, Sig128.mk.injEq, true_and]
    refine ⟨funext hs, funext ha, ?_, ?_⟩
    · simp only [hw, ht, hf, hr]
    · simp only [hu, hv]

/-- Equality of the *whole structured signature*, not just of its root. -/
theorem signCore (r : CV) (m : Msg) (j : Nat) (idx : Core.Indices)
    (he : P.hMsg (seed p) (seed r) m = (j,idx)) :
    view (Core.signCore k p (Core.topTree k p) r j idx) =
      signLazyG0 P (seed p) (P.prfFors (seed k)) (P.prfWots (seed k)) (seed r) m := by
  obtain ⟨hs,hj,hi⟩ := schedule P (seed k) (seed p) (seed r) m j idx he
  exact (fields k p r j idx hj hi).trans hs.symm

theorem sign (o : CV) (m : Msg) :
    view (Core.sign k p (Core.topTree k p) o (buffer m.val)) =
      signLazyG0 P (seed p) (P.prfFors (seed k)) (P.prfWots (seed k))
        (P.prfMsg (P.prfSkPrf (seed k) (seed p)) (seed o) m) m := by
  rw [← salt k p o m]
  let r := Core.salt k p o (buffer m.val)
  have e := challenge p r m
  cases h : Core.challenge p r (buffer m.val) with
  | mk j idx =>
    change view (Core.signCore k p (Core.topTree k p) r (Core.challenge p r (buffer m.val)).1
      (Core.challenge p r (buffer m.val)).2) = _
    rw [h]
    exact signCore k p r m j idx (e.symm.trans h)

end Blincs.Proof
