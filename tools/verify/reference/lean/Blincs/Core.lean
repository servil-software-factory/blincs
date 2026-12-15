import Blincs.Hash
import Blincs.Digits
import Blincs.Tree

/-! The executable BLINCS algorithm. A `Row` is 16 bytes, a `CV` is 32.
We reuse the published counter constructors, Merkle combinators and layer
coordinates. All hash calls below are to the scalar code in this package. -/
namespace Blincs.Core
open B3 SlincsV2S1 SlincsV2EndToEnd

abbrev Signature := Sig128 Row CV
abbrev ChainRow := Fin 64 → Row
abbrev Steps := Vector Nat 64
abbrev Indices := Fin 16 → Nat
abbrev Level := Fin 3
abbrev Binary := Nat → Nat → Row → Row → Row
abbrev Fan := Nat → Nat → Row → Row → Row → Row → Row

def little : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * little bs

def salt (sk p opt : CV) (m : ByteArray) : CV :=
  let s := pair sk p.lo p.hi tSkPrf
  keyed (pair s opt.lo opt.hi tKdfSalt) m

def challenge (p r : CV) (m : ByteArray) : Nat × Indices :=
  let d := keyed (pair p r.lo r.hi tKMsg) m
  let x := little (pair p d.lo d.hi tHMsgFin).bytes
  (x / 2^176 % 2^30, fun i => x / 2^(11*i.val) % 2^11)

/-- One PRF evaluation produces the starting values at 2j and 2j+1.
Materialize a vector *before* the consumer loop. The fallback makes indexing
total even outside the scheduled range. -/
structure Batch (pairs : Nat) where
  values : Vector CV pairs
  extra : Nat → CV

def starts (sk : CV) (pairs : Nat) (counter : Nat → Nat) : Batch pairs :=
  let f := fun j => B3.empty sk (counter j)
  ⟨Vector.ofFn fun j => f j.val, f⟩

def Batch.atIndex {n : Nat} (b : Batch n) (i : Nat) : Row :=
  let x := if h : i/2 < n then b.values[i/2] else b.extra (i/2)
  if i%2 = 0 then x.lo else x.hi

def forsLeaf (p : CV) (j i g : Nat) (secret : Row) : Row := single p secret (tForsLeaf j i g)
def forsNode (p : CV) (j i : Nat) : Binary := fun h u a b => (pair p a b (tForsNode j i h u)).lo
def forsQuad (p : CV) (j : Nat) : Fan := fun l q a b c d => quad p a b c d (tForsQuad j l q)
def htNode (p : CV) (l : Level) (t : Nat) : Binary :=
  fun h u a b => (pair p a b (tHtNode l.val t h u)).lo

def step (p : CV) (l : Level) (t u : Nat) (c : Fin 64) (i : Nat) (x : Row) : Row :=
  single p x (tWotsCh l.val t u c.val i)

def wotsQuad (p : CV) (l : Level) (t u : Nat) : Fan :=
  fun i q a b c d => quad p a b c d (tWotsQuad l.val t u i q)

/-- FORS signing keeps only the public root and the selected opening. -/
structure Opening where
  secret : Row
  auth : List Row
  root : Row

def openTree (sk p : CV) (j : Nat) (i : Fin 16) (target : Nat) : Opening :=
  let f := starts sk 1024 (tForsPrf j i.val)
  let tree := Tree.build (forsNode p j i.val) (fun g => forsLeaf p j i.val g (f.atIndex g)) 11 0
  ⟨f.atIndex target, tree.path 11 target, tree.root⟩

def openForest (sk p : CV) (j : Nat) (idx : Indices) : Vector Opening 16 :=
  Vector.ofFn fun i => openTree sk p j i (idx i)

def forestPk (p : CV) (j : Nat) (forest : Vector Opening 16) : Row :=
  quadFold16 (forsQuad p j) zero (List.ofFn fun i : Fin 16 => forest[i.val].root)

def recoverForest (p : CV) (j : Nat) (idx : Indices) (s : Signature) : Row :=
  let roots := List.ofFn fun i : Fin 16 =>
    let a := forsLeaf p j i.val (idx i) (s.forsSk i)
    merkleEval (forsNode p j i.val) 0 (idx i) a (s.forsAuth i)
  quadFold16 (forsQuad p j) zero roots

/-- WOTS public key at an unselected leaf. No message, no unranking. -/
def wotsPk (sk p : CV) (l : Level) (t u : Nat) : Row :=
  let start := starts sk 32 (tWotsPrf l.val t u)
  let ends := List.ofFn fun c : Fin 64 => chainIter (step p l t u c) 0 4 (start.atIndex c.val)
  quadFold64 (wotsQuad p l t u) zero ends

/-- Materialize the 64 cuts so signing a lower layer and finishing the active
leaf share the same chain prefixes. -/
def cuts (sk p : CV) (l : Level) (t u : Nat) (v : Steps) : Vector Row 64 :=
  let start := starts sk 32 (tWotsPrf l.val t u)
  Vector.ofFn fun c => chainIter (step p l t u c) 0 (4-v[c.val]) (start.atIndex c.val)

def recoverWots (p : CV) (l : Level) (t u : Nat) (v : Steps) (s : ChainRow) : Row :=
  let ends := List.ofFn fun c : Fin 64 =>
    let n := v[c.val]
    chainIter (step p l t u c) (4-n) n (s c)
  quadFold64 (wotsQuad p l t u) zero ends

def digits (x : Row) : Steps := Digits.steps (little x.bytes)

def recoverLayer (p : CV) (j : Nat) (l : Level) (x : Row) (s : Signature) : Row :=
  let t := htTree j l
  let u := htLeaf j l
  let pk := recoverWots p l t u (digits x) (s.wotsSig l)
  merkleEval (htNode p l t) 0 u pk (s.htAuth l)

def recover (p : CV) (m : ByteArray) (s : Signature) : Row :=
  let (j,idx) := challenge p s.rand m
  let a := recoverForest p j idx s
  let b := recoverLayer p j 0 a s
  let c := recoverLayer p j 1 b s
  recoverLayer p j 2 c s

/-- The only retained tree. No secret chain values are stored here. -/
def topTree (sk p : CV) : Tree Row :=
  Tree.build (htNode p 2 0) (wotsPk sk p 2 0) 14 0

structure Layer where
  wire : Vector Row 64
  auth : List Row
  root : Row

def lower (sk p : CV) (l : Level) (j : Nat) (x : Row) : Layer :=
  let t := htTree j l
  let u := htLeaf j l
  let v := digits x
  let ws := cuts sk p l t u v
  let target := recoverWots p l t u v (fun c => ws[c.val])
  let tr := Tree.build (htNode p l t) (fun i => if i = u then target else wotsPk sk p l t i) (htHeight l) 0
  ⟨ws, tr.path (htHeight l) u, tr.root⟩

/-- Place the bottom, middle and cached-layer fields in wire order. -/
def byLayer {α : Type} (bottom middle top : α) : Level → α
  | ⟨0,_⟩ => bottom
  | ⟨1,_⟩ => middle
  | ⟨2,_⟩ => top

def signCore (sk p : CV) (top : Tree Row) (r : CV) (j : Nat) (idx : Indices) : Signature :=
  let f := openForest sk p j idx
  let a := lower sk p 0 j (forestPk p j f)
  let b := lower sk p 1 j a.root
  let u := htLeaf j 2
  let c := cuts sk p 2 0 u (digits b.root)
  { rand := r
    forsSk := fun i => f[i.val].secret
    forsAuth := fun i => f[i.val].auth
    wotsSig := byLayer (fun i => a.wire[i.val]) (fun i => b.wire[i.val]) (fun i => c[i.val])
    htAuth := byLayer a.auth b.auth (top.path 14 u) }

def sign (sk p : CV) (top : Tree Row) (opt : CV) (m : ByteArray) : Signature :=
  let r := salt sk p opt m
  let (j,idx) := challenge p r m
  signCore sk p top r j idx

end Blincs.Core
