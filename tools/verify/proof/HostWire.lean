import HostKey
open Aeneas Aeneas.Std Result rust_host
open SlincsV2EndToEnd SlincsV2Prob Sample Capped
namespace Source.Desktop

/- All worker contracts are local: the FORS worker does not know the salt,
   and the hypertree sees only a 16-byte digest, arbitrary prefix and coordinates.
   Neither is allowed to assume success of verification. -/

def forestPk (P : Prim Msg) (k p : Seed) (j : Nat) : Node :=
  buildForsPkFromLeaves P p (forsLeafHashesOf P p (P.prfFors k)) j

def record (P : Prim Msg) (k p : Seed) (j : Nat) (i : Fin 16) (d : Nat) : List UInt8 :=
  (P.prfFors k j i d).val ++ Wire.flatten
    (buildForsAuthFromLeaves P p (forsLeafHashesOf P p (P.prfFors k)) j i d)

def records (P : Prim Msg) (k p : Seed) (j : Nat) (ds : Fin 16 → Nat) : List UInt8 :=
  (List.ofFn fun i => record P k p j i (ds i)).flatten

def signedNode (P : Prim Msg) (k p : Seed) (l : Fin 3) (t u : Nat) (m : Node) (c : Fin 64) : Node :=
  chainIter (P.wotsStep p l.val t u c.val) 0 (cutPointOf P m c) (P.prfWots k l t u c)

def otsBytes (P : Prim Msg) (k p : Seed) (l : Fin 3) (t u : Nat) (m : Node) : List UInt8 :=
  concatFinBytes (signedNode P k p l t u m)

def subRoot (P : Prim Msg) (k p : Seed) (l : Fin 3) (t : Nat) : Node :=
  merkleBuild (P.htNode p l.val t) (tileLeaf P k p l t) (htHeight l) 0

def path (P : Prim Msg) (k p : Seed) (l : Fin 3) (t u : Nat) : List Node :=
  merkleAuth (P.htNode p l.val t) (tileLeaf P k p l t) (htHeight l) u

def htBytes (P : Prim Msg) (k p : Seed) (j : Nat) (m : Node) : List UInt8 :=
  let atLayer := fun (l : Fin 3) (d : Node) =>
    otsBytes P k p l (htTree j l) (htLeaf j l) d ++ Wire.flatten (path P k p l (htTree j l) (htLeaf j l))
  atLayer 0 m ++ atLayer 1 (subRoot P k p 0 (htTree j 0)) ++ atLayer 2 (subRoot P k p 1 (htTree j 1))

theorem record_len (P : Prim Msg) (k p : Seed) (j : Nat) (i : Fin 16) (d : Nat) :
    (record P k p j i d).length = 192 := by
  unfold record buildForsAuthFromLeaves merkleAuth
  rw [List.length_append, (P.prfFors k j i d).property, Wire.flatten_len, merkleAuthFrom_length]

theorem records_len (P : Prim Msg) (k p : Seed) (j : Nat) (ds : Fin 16 → Nat) :
    (records P k p j ds).length = 3072 := by
  unfold records
  rw [List.length_flatten,List.map_ofFn]
  simp only [Function.comp_def,record_len];decide

theorem ots_len (P : Prim Msg) (k p : Seed) (l : Fin 3) (t u : Nat) (m : Node) :
    (otsBytes P k p l t u m).length = 1024 := by
  have h := Wire.flatten_len (List.ofFn (signedNode P k p l t u m))
  rw [List.length_ofFn] at h
  exact h

theorem path_len (P : Prim Msg) (k p : Seed) (l : Fin 3) (t u : Nat) :
    (path P k p l t u).length = htHeight l := merkleAuthFrom_length _ _ _ _ _

theorem wire_len (P : Prim Msg) (k p : Seed) (j : Nat) (m : Node) :
    (htBytes P k p j m).length = 3552 := by
  simp only [htBytes,List.length_append,ots_len,Wire.flatten_len,path_len];rfl

/-- No Rust, G0 cache or correctness assumption. This is a factorization of
    the exact 6,656-byte encoder already used by the byte security theorem. -/
theorem canonical (P : Prim Msg) (k p r : Seed) (m : Msg) :
    let x := P.hMsg p r m
    concreteEncSig (signLazyG0 P p (P.prfFors k) (P.prfWots k) r m) =
      r.val ++ records P k p x.1 x.2 ++ htBytes P k p x.1 (forestPk P k p x.1) := by
  dsimp only [signLazyG0]
  simp only [concreteEncSig,htBytes,List.append_assoc]
  rfl

abbrev Indices := A U16 16#usize

def EmitsForest (w : Workers) (P : Prim Msg) : Prop :=
  ∀ (sk : SKey) (pk : PKey) (j : Nat) (ds : Indices) (z : Signature),
    j < 2^30 → (∀ i : Fin 16, (elt ds i).val < 2048) →
    let k := bytes sk.sk_seed; let p := bytes pk.p
    ∃ out, w.fors sk pk (word j) ds z = ok (buffer (n := 16#usize) (forestPk P k p j),out) ∧
      (bytes out).val = (bytes z).val.take 32 ++ records P k p j (fun i => (elt ds i).val) ++
        (bytes z).val.drop 3104

def EmitsTrees (w : Workers) (P : Prim Msg) : Prop :=
  ∀ (sk : SKey) (pk : PKey) (c : Cache) (j : Nat) (m : Leaf) (z : Signature),
    let k := bytes sk.sk_seed; let p := bytes pk.p
    j < 2^30 → Heap P k p c → bytes pk.root = keyGenTopG0 P p (P.prfWots k) →
    ∃ out, w.trees sk pk c (coords j) m z = ok out ∧
      (bytes out).val = (bytes z).val.take 3104 ++ htBytes P k p j (bytes m)

/-- Internal obligations, separated from every external library contract. -/
structure Steps (w : Workers) (P : Prim Msg) : Prop where
  build : Builds w P
  forest : EmitsForest w P
  trees : EmitsTrees w P

/-- The extracted selector, salt copy, FORS and HT handoff, for any initial
    contents of the output array and any independently supplied r and x. -/
theorem once {P : Prim Msg} [w : Workers] (h : Steps w P) (s : Signet) (hs : Bound P s)
    (r x : Key) (z : Signature) :
    let k := bytes s.sk.sk_seed; let p := bytes s.pk.p; let j := Select.slot x
    ∃ out, s.sign_once r x z = ok out ∧ (bytes out).val = (bytes r).val ++
      records P k p j (fun i => Select.digit x i.val) ++ htBytes P k p j (forestPk P k p j) := by
  intro k p j
  have hj := Select.slot_lt x
  have hz : params.WIRE_SALT_OFF.val = 0 := by unfold params.WIRE_SALT_OFF; rfl
  obtain ⟨b,g,hb,hl,hg⟩ := write z params.WIRE_SALT_OFF 32#usize (by rw [hz];simp) (by simp)
  have read := cp b r.to_slice (by rw [hl,hz];simp)
  have first32 : (bytes (g r.to_slice)).val.take 32 = (bytes r).val := by
    simp only [bytes,hg,hz,List.setSlice!,List.take_zero,List.nil_append]
    simp
  have hd : (fun i : Fin 16 => (elt (Select.indices x) i).val) = (fun i => Select.digit x i.val) :=
    funext (Select.indices_val x)
  obtain ⟨y,hy,ey⟩ := h.forest s.sk s.pk j (Select.indices x) (g r.to_slice) hj
    (fun i => by rw [elt, Select.indices_val];exact Select.digit_lt x i)
  rw [first32,hd] at ey
  obtain ⟨out,ho,eo⟩ := h.trees s.sk s.pk s.top_cache j (buffer (forestPk P k p j)) y hj hs.cache hs.root_eq
  refine ⟨out,?_,?_⟩
  · simp only [Signet.sign_once,sel x,bind_ok,coordinates _ hj,uncurry_apply_pair,salt_add,hb,
      Std.lift,read,coords,few_time.fors_sign_host,one_time.sign_hypertree_host]
    unfold coords at ho
    dsimp only [k,p,j] at ho hy
    rw [hy,bind_ok]
    exact ho
  · rw [eo,ey,bytes_buffer,List.take_left' (by rw [List.length_append,records_len,(bytes r).property]; rfl)]
end Source.Desktop
#print axioms Source.Desktop.canonical
#print axioms Source.Desktop.once
