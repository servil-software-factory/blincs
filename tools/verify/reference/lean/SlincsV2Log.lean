import SlincsV2Prob

/-! Phase-1 registration and actual index extraction. Addresses in this file
are the abstract (user, domain, tweak tuple) of the primitive interface.
The order of the ledger is independent of the adversary, hMsg and P. -/
namespace SlincsV2Prob
open SlincsV2EndToEnd
namespace Ledger

inductive Slot where
  | fl (J : Nat) (i : Fin 16) (g : Nat)
  | fn (J : Nat) (i : Fin 16) (lv pos : Nat)
  | fq (J lv grp : Nat)
  | ws (l : Fin 3) (tr lf : Nat) (c : Fin 64) (s : Nat)
  | wq (l : Fin 3) (tr lf lv grp : Nat)
  | ht (l : Fin 3) (tr lv pos : Nat)
  deriving DecidableEq

def key : Slot → TcrDomTag × List Nat
  | .fl J i g => (.forsLeaf,[J,i.val,g])
  | .fn J i lv pos => (.forsNode,[J,i.val,lv,pos])
  | .fq J lv grp => (.forsQuad,[J,lv,grp])
  | .ws l tr lf c s => (.wotsStep,[l.val,tr,lf,c.val,s])
  | .wq l tr lf lv grp => (.wotsQuad,[l.val,tr,lf,lv,grp])
  | .ht l tr lv pos => (.htNode,[l.val,tr,lv,pos])

theorem key_inj (a b : Slot) (h : key a = key b) : a = b := by
  cases a <;> cases b <;> simp [key,Fin.ext_iff] at h ⊢ <;> assumption

def blocks {α : Type} (n : Nat) (f : Fin n → List α) := (List.finRange n).flatMap f

theorem block_mem {α : Type} {n : Nat} (f : Fin n → List α) (i : Fin n) {a : α}
    (h : a ∈ f i) : a ∈ blocks n f := List.mem_flatMap.mpr ⟨i,List.mem_finRange _,h⟩

theorem block_len {α : Type} {n k : Nat} (f : Fin n → List α) (h : ∀ i, (f i).length = k) :
    (blocks n f).length = n*k := by
  have gen (l : List (Fin n)) : (l.flatMap f).length = l.length * k := by
    induction l with
    | nil => simp
    | cons i t ih => simp [h,ih,Nat.succ_mul,Nat.add_comm]
  simpa [blocks] using gen (List.finRange n)

def scheduleBin (tag : Nat → Nat → Slot) (n : Nat) :=
  blocks n fun h => (List.range (2^(n-1-h.val))).map (tag (h.val+1))

def nTrees (l : Fin 3) := if l.val = 0 then 2^22 else if l.val = 1 then 2^14 else 1

def scheduleF (J : Nat) :=
  (blocks 16 fun i => (List.range 2048).map (Slot.fl J i) ++ scheduleBin (Slot.fn J i) 11) ++
  ((List.range 4).map (Slot.fq J 0) ++ [Slot.fq J 1 0])

def scheduleW (l : Fin 3) (tr lf : Nat) :=
  (blocks 64 fun c => (List.range 4).map (Slot.ws l tr lf c)) ++
  ((List.range 16).map (Slot.wq l tr lf 0) ++
    ((List.range 4).map (Slot.wq l tr lf 1) ++ [Slot.wq l tr lf 2 0]))

def scheduleTree (l : Fin 3) (tr : Nat) :=
  (blocks (2^htHeight l) fun lf => scheduleW l tr lf.val) ++ scheduleBin (Slot.ht l tr) (htHeight l)

def schedule := (blocks (2^30) fun J => scheduleF J.val) ++
  blocks 3 fun l => blocks (nTrees l) fun tr => scheduleTree l tr.val

private theorem binlen (tag : Nat → Nat → Slot) (n : Nat) :
    (scheduleBin tag n).length =
    ((List.finRange n).map fun h => 2^(n-1-h.val)).sum := by
  simp [scheduleBin,blocks,List.length_flatMap]

theorem block_len_var {α : Type} {n : Nat} (f : Fin n → List α) (sz : Fin n → Nat)
    (h : ∀ i, (f i).length = sz i) : (blocks n f).length = ((List.finRange n).map sz).sum := by
  simp [blocks,List.length_flatMap,h]

theorem schedule_len : schedule.length = cPubStructural paramsSlincs128 := by
  have hf (J : Nat) : (scheduleF J).length = 16*(2048+2047)+5 := by
    rw [scheduleF,List.length_append,block_len (k := 2048+2047)]
    · simp
    · intro i; rw [List.length_append,List.length_map,List.length_range,binlen]; decide
  have hw (l : Fin 3) (tr lf : Nat) : (scheduleW l tr lf).length = 277 := by
    rw [scheduleW,List.length_append,block_len (k := 4)]
    · simp
    · intro c; simp
  have ht (l : Fin 3) (tr : Nat) : (scheduleTree l tr).length =
      2^htHeight l * 277 + (2^htHeight l-1) := by
    rw [scheduleTree,List.length_append,block_len (k := 277) _ (fun i => hw l tr i.val),binlen]
    congr 1
    have eq : ∀ v : Fin 3, ((List.finRange (htHeight v)).map fun h =>
       2^(htHeight v-1-h.val)).sum = 2^htHeight v-1 := by decide
    exact eq l
  have hh (l : Fin 3) := block_len (n := nTrees l) (fun tr => scheduleTree l tr.val) (fun tr => ht l tr.val)
  have hfront := block_len (n := 2^30) (fun J => scheduleF J.val) (fun J => hf J.val)
  have hback := block_len_var (fun l : Fin 3 => blocks (nTrees l) (fun tr => scheduleTree l tr.val))
    (fun l => nTrees l * (2^htHeight l * 277 + (2^htHeight l-1))) hh
  rw [schedule,List.length_append,hfront,hback]; decide

/-- One row per key. This stable first-occurrence construction also
prevents a repeated target if a common subexpression is visited twice. -/
def unique {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a::t => a :: (unique t).filter (· != a)

theorem unique_spec {α : Type} [DecidableEq α] (xs : List α) :
    (unique xs).Nodup ∧ (unique xs).length ≤ xs.length ∧ ∀ a, a ∈ unique xs ↔ a ∈ xs := by
  induction xs with
  | nil => simp [unique]
  | cons a xs ih =>
    rw [unique,List.nodup_cons,List.length_cons,List.length_cons]
    refine ⟨⟨by simp,ih.1.filter _⟩,Nat.succ_le_succ (Nat.le_trans (List.length_filter_le _ _) ih.2.1),?_⟩
    intro b; by_cases h : b = a <;> simp [h,ih.2.2]

def addresses (U : Nat) := unique (blocks U fun u => schedule.map (fun a => (u,a)))

theorem addresses_spec (U : Nat) :
    (addresses U).Nodup ∧ (addresses U).length ≤ U * cPubStructural paramsSlincs128 ∧
    ∀ (u : Fin U) (a : Slot), a ∈ schedule → (u,a) ∈ addresses U := by
  unfold addresses
  have h := unique_spec (blocks U fun u => schedule.map (fun a => (u,a)))
  refine ⟨h.1, ?_, fun u a ha => (h.2.2 _).mpr (block_mem _ u (List.mem_map_of_mem ha))⟩
  exact Nat.le_trans h.2.1 (Nat.le_of_eq (block_len _ (fun _ => by rw [List.length_map,schedule_len])))

section Inputs
variable {N : Type} {U : Nat}

def quadAt (d : N) (xs : List N) (g : Nat) :=
  [xs.getD (4*g) d,xs.getD (4*g+1) d,xs.getD (4*g+2) d,xs.getD (4*g+3) d]

def quadLayer (H : Nat → Nat → N → N → N → N → N) (xs : List N) : Nat → List N
 | 0 => xs
 | lv+1 => quadGroup H lv 0 (quadLayer H xs lv)

def children (H : Nat → Nat → N → N → N) (leaf : Nat → N) (lv pos : Nat) :=
  [merkleBuild H leaf (lv-1) (2*pos),merkleBuild H leaf (lv-1) (2*pos+1)]

variable (O : SmTcrPhase1Oracle U N) (uc : Fin U → UserCoins N) (u : Fin U)

def flv (J : Nat) (i : Fin 16) (g : Nat) := O.oForsLeaf u J i.val g ((uc u).forsSk J i g)

def fRoots (J : Nat) := List.ofFn fun i : Fin 16 =>
  merkleBuild (O.oForsNode u J i.val) (flv O uc u J i) 11 0

def ends (l : Fin 3) (tr lf : Nat) := List.ofFn fun c : Fin 64 =>
  chainIter (O.oWotsStep u l.val tr lf c.val) 0 4 ((uc u).wotsSk l tr lf c)

def wpk (d : N) (l : Fin 3) (tr lf : Nat) :=
  quadFold64 (O.oWotsQuad u l.val tr lf) d (ends O uc u l tr lf)

/-- The honest input at a scheduled key, computed through the blind
oracle. Shared subtrees denote the same registered values. -/
def input (d : N) : Slot → List N
  | .fl J i g => [(uc u).forsSk J i g]
  | .fn J i lv pos => children (O.oForsNode u J i.val) (flv O uc u J i) lv pos
  | .fq J lv g => quadAt d (quadLayer (O.oForsQuad u J) (fRoots O uc u J) lv) g
  | .ws l tr lf c s => [chainIter (O.oWotsStep u l.val tr lf c.val) 0 s ((uc u).wotsSk l tr lf c)]
  | .wq l tr lf lv g => quadAt d (quadLayer (O.oWotsQuad u l.val tr lf) (ends O uc u l tr lf) lv) g
  | .ht l tr lv pos => children (O.oHtNode u l.val tr) (wpk O uc u d l tr) lv pos

def ask : TcrDomTag → List Nat → List N → Option N
  | .forsLeaf, [J,i,g], [x] => some (O.oForsLeaf u J i g x)
  | .forsNode, [J,i,h,p], [x,y] => some (O.oForsNode u J i h p x y)
  | .forsQuad, [J,l,g], [a,b,c,d] => some (O.oForsQuad u J l g a b c d)
  | .wotsStep, [l,tr,lf,c,s], [x] => some (O.oWotsStep u l tr lf c s x)
  | .wotsQuad, [l,tr,lf,h,g], [a,b,c,d] => some (O.oWotsQuad u l tr lf h g a b c d)
  | .htNode, [l,tr,h,p], [x,y] => some (O.oHtNode u l tr h p x y)
  | _,_,_ => none

def register (d : N) : List ((Fin U × Slot) × List N × Option N) :=
  (addresses U).map fun p =>
    let a := key p.2
    let x := input O uc p.1 d p.2
    (p,x,ask O p.1 a.1 a.2 x)

theorem register_spec (d : N) :
    ((register O uc d).map Prod.fst).Nodup ∧
    (register O uc d).length ≤ U * cPubStructural paramsSlincs128 := by
  simpa [register,Function.comp_def] using
    And.intro (addresses_spec U).1 (addresses_spec U).2.1

def Recorded (d : N) (w : TcrWitness U N) : Prop :=
  ∃ a, a ∈ schedule ∧ (w.dom,w.tweak) = key a ∧ w.honInput = input O uc w.user d a

/-- Lookup uses only the immutable log and the candidate address. -/
def output (log : List ((Fin U × Slot) × List N × Option N)) (w : TcrWitness U N) :=
  (log.findIdx (fun r => decide (r.1.1 = w.user ∧ key r.1.2 = (w.dom,w.tweak))), w.forInput)
end Inputs

section Scans
variable {N : Type} [DecidableEq N]

theorem merkle_record (H : Nat → Nat → N → N → N) (leaf : Nat → N)
    (n : Nat) :
    ∀ (lvl idx : Nat) (x : N) (path : List N) (lv pos : Nat) (hon forg : List N),
    idx < 2^n →
    extractMerkleCol H lvl idx (merkleBuild H leaf lvl idx) (merkleAuthFrom H leaf lvl n idx) x path =
      some (lv,pos,hon,forg) →
    (∃ h, h < n ∧ lv = lvl+h+1 ∧ pos < 2^(n-1-h)) ∧ hon = children H leaf lv pos := by
  induction n with
  | zero => intros; simp [merkleAuthFrom,extractMerkleCol] at *
  | succ n ih =>
    intro lvl idx x path lv pos hon forg hi he
    rw [Nat.pow_succ] at hi
    have hi' : idx/2 < 2^n := by omega
    cases path with
    | nil => simp [merkleAuthFrom,extractMerkleCol] at he
    | cons s t =>
      have recStep (a : N) (h : extractMerkleCol H (lvl+1) (idx/2)
            (merkleBuild H leaf (lvl+1) (idx/2)) (merkleAuthFrom H leaf (lvl+1) n (idx/2)) a t =
            some (lv,pos,hon,forg)) :
          (∃ j, j < n+1 ∧ lv = lvl+j+1 ∧ pos < 2^(n+1-1-j)) ∧ hon = children H leaf lv pos := by
        obtain ⟨⟨j,hj,eq,hp⟩,e⟩ := ih _ _ _ _ _ _ _ _ hi' h
        refine ⟨⟨j+1,by omega,by omega,?_⟩,e⟩
        rwa [show n+1-1-(j+1) = n-1-j by omega]
      rw [merkleAuthFrom,extractMerkleCol] at he
      by_cases even : idx%2 = 0
      · simp only [even,↓reduceIte] at he
        have he0 : 2*(idx/2) = idx := by omega
        split at he
        · cases he
          exact ⟨⟨0,by omega,rfl,hi'⟩,by simp [children,he0]⟩
        · apply recStep (H (lvl+1) (idx/2) x s)
          rw [merkleBuild,he0]; exact he
      · simp only [even,↓reduceIte] at he
        have he0 : 2*(idx/2) = idx-1 := by omega
        have he1 : idx-1+1 = idx := by omega
        split at he
        · cases he
          exact ⟨⟨0,by omega,rfl,hi'⟩,by simp [children,he0,he1]⟩
        · apply recStep (H (lvl+1) (idx/2) s x)
          rw [merkleBuild,he0,he1]; exact he

theorem merkle_mem (H : Nat → Nat → N → N → N) (leaf : Nat → N)
    (tag : Nat → Nat → Slot) (n idx : Nat) (x : N) (path : List N) (lv pos : Nat) (hon forg : List N)
    (hi : idx < 2^n)
    (he : extractMerkleCol H 0 idx (leaf idx) (merkleAuth H leaf n idx) x path = some (lv,pos,hon,forg)) :
    tag lv pos ∈ scheduleBin tag n ∧ hon = children H leaf lv pos := by
  obtain ⟨⟨h,hh,hl,hp⟩,hv⟩ := merkle_record H leaf n 0 idx x path lv pos hon forg hi he
  refine ⟨block_mem _ ⟨h,hh⟩ (List.mem_map.mpr ⟨pos,List.mem_range.mpr hp,?_⟩),hv⟩
  simpa using congrArg (fun r => tag r pos) hl.symm

theorem quad_record (d : N) (H : Nat → Nat → N → N → N → N → N) (lv : Nat) :
    ∀ grp xs ys g hon forg,
    extractQuadGroupCol H lv grp xs ys = some (g,hon,forg) →
    ∃ k, k < xs.length / 4 ∧ g = grp + k ∧ hon = quadAt d xs k
  | grp, a::b::c::e::xs, u::v::w::z::ys, g, hon, forg, h => by
    rw [extractQuadGroupCol] at h
    split at h
    · cases h; exact ⟨0,by simp,rfl,rfl⟩
    · obtain ⟨k,hk,hg,hx⟩ := quad_record d H lv (grp+1) xs ys g hon forg h
      refine ⟨k+1,by simp;omega,by omega,?_⟩
      simpa [quadAt,Nat.mul_succ,Nat.add_right_comm,Nat.add_assoc] using hx
  | _, [], _, _, _, _, h => by cases h
  | _, [_], _, _, _, _, h => by cases h
  | _, [_,_], _, _, _, _, h => by cases h
  | _, [_,_,_], _, _, _, _, h => by cases h
  | _, _::_::_::_::_, [], _, _, _, h => by cases h
  | _, _::_::_::_::_, [_], _, _, _, h => by cases h
  | _, _::_::_::_::_, [_,_], _, _, _, h => by cases h
  | _, _::_::_::_::_, [_,_,_], _, _, _, h => by cases h

theorem chain_record (step : Nat → N → N) (start : N) (rem : Nat) :
    ∀ s xf st a b,
    extractChainSuffixCol step s rem (chainIter step 0 s start) xf = some (st,a,b) →
      st < s + rem ∧ a = chainIter step 0 st start := by
  induction rem with
  | zero => intros; contradiction
  | succ n ih =>
    intro s xf st a b h
    rw [extractChainSuffixCol] at h
    split at h
    · cases h; exact ⟨by omega,rfl⟩
    · have eq : chainIter step 0 (s+1) start = step s (chainIter step 0 s start) := by
        rw [chainIter_split, Nat.zero_add]; rfl
      rw [← eq] at h
      obtain ⟨hs,ha⟩ := ih _ _ _ _ _ h
      exact ⟨by omega,ha⟩
end Scans

section FullTree
variable {U : Nat} {N Seed Msg Opt Rand : Type} [DecidableEq N]
variable (Pi : SlincsPrim N Seed Msg Opt Rand) (P : Fin U → Seed) (uc : Fin U → UserCoins N)
variable (u : Fin U) (msg : Msg) (sig : Sig128 N Rand)

theorem mem_slot {J : Nat} {a : Slot} (h : J < 2^30) (ha : a ∈ scheduleF J) : a ∈ schedule :=
  List.mem_append_left _ (block_mem _ ⟨J,h⟩ ha)

theorem ht_bounds {J : Nat} (h : J < 2^30) (l : Fin 3) :
    htTree J l < nTrees l ∧ htLeaf J l < 2^htHeight l := by
  rcases l with ⟨l,hl⟩
  have : l = 0 ∨ l = 1 ∨ l = 2 := by omega
  rcases this with rfl | rfl | rfl <;> simp [htTree,htLeaf,nTrees,htHeight,Nat.shiftRight_eq_div_pow] <;> omega

theorem mem_tree {J : Nat} {a : Slot} (h : J < 2^30) (l : Fin 3)
    (ha : a ∈ scheduleTree l (htTree J l)) : a ∈ schedule :=
  List.mem_append_right _ (block_mem _ l (block_mem _ ⟨_,(ht_bounds h l).1⟩ ha))

theorem mem_key {J : Nat} {a : Slot} (h : J < 2^30) (l : Fin 3)
    (ha : a ∈ scheduleW l (htTree J l) (htLeaf J l)) : a ∈ schedule :=
  mem_tree h l (List.mem_append_left _ (block_mem _ ⟨_,(ht_bounds h l).2⟩ ha))

omit [DecidableEq N] in
theorem wpk_zero (J : Nat) (l : Fin 3) (lf : Nat) (m : N) :
    hybridWotsPk Pi (P u) (uc u) 0 l (htTree J l) lf m =
      wpk (realSmTcrOracle Pi P) uc u Pi.defNode l (htTree J l) lf := by
  simp [hybridWotsPk,hybridWotsEnd,hybridChainVal,wpk,ends,realSmTcrOracle]

omit [DecidableEq N] in
theorem auth_zero (J : Nat) (l : Fin 3) (leaves : Nat → Fin 16 → Nat → N) :
    buildHtAuth Pi (P u) leaves (uc u) 0 J l =
      merkleAuth (Pi.htNode (P u) l.val (htTree J l))
        (wpk (realSmTcrOracle Pi P) uc u Pi.defNode l (htTree J l)) (htHeight l) (htLeaf J l) := by
  rcases l with ⟨l,hl⟩
  have : l = 0 ∨ l = 1 ∨ l = 2 := by omega
  rcases this with rfl | rfl | rfl <;>
    dsimp only [buildHtAuth,htHeight,htTree] <;> congr 1 <;> funext lf <;>
    simp only [hybridWotsPk,hybridWotsEnd,hybridChainVal,wpk,ends,realSmTcrOracle] <;> simp

abbrev Reg (w : TcrWitness U N) := Recorded (realSmTcrOracle Pi P) uc Pi.defNode w

theorem reg_fors {J : Nat} (hj : J < 2^30) (fi : Fin 16 → Nat) (hf : ∀ i, fi i < 2048)
    (i : Fin 16) (x : N) (path : List N) :
    let fl := forsLeafHashesOf Pi (P u) (uc u).forsSk
    let H := Pi.forsNode (P u) J i.val
    ∀ w, (match extractMerkleCol H 0 (fi i) (fl J i (fi i))
                    (buildForsAuthFromLeaves Pi (P u) fl J i (fi i)) x path with
          | some (lv,p,h,f) => some (TcrWitness.mk u .forsNode [J,i.val,lv,p] h f)
          | none => none) = some w → Reg Pi P uc w := by
  intro fl H w hw
  split at hw
  · rename_i lv pos hon forg e
    cases hw
    obtain ⟨hm,hv⟩ := merkle_mem H (fl J i) (Slot.fn J i) 11 (fi i) x path lv pos hon forg (hf i) e
    exact ⟨.fn J i lv pos,mem_slot hj (List.mem_append_left _
      (block_mem _ i (List.mem_append_right _ hm))),rfl,hv⟩
  · contradiction

theorem reg_ht {J : Nat} (hj : J < 2^30) (l : Fin 3) (m x : N) (path : List N)
    (fl : Nat → Fin 16 → Nat → N) :
    let tr := htTree J l
    let lf := htLeaf J l
    let H := Pi.htNode (P u) l.val tr
    ∀ w, (match extractMerkleCol H 0 lf (hybridWotsPk Pi (P u) (uc u) 0 l tr lf m)
                  (buildHtAuth Pi (P u) fl (uc u) 0 J l) x path with
        | some (lv,p,h,f) => some (TcrWitness.mk u .htNode [l.val,tr,lv,p] h f)
        | none => none) = some w → Reg Pi P uc w := by
  intro tr lf H w hw
  split at hw
  · rename_i lv pos hon forg e
    cases hw
    let leaf := wpk (realSmTcrOracle Pi P) uc u Pi.defNode l tr
    change extractMerkleCol H 0 lf (hybridWotsPk Pi (P u) (uc u) 0 l (htTree J l) lf m)
      (buildHtAuth Pi (P u) fl (uc u) 0 J l) x path = _ at e
    rw [wpk_zero,auth_zero] at e
    obtain ⟨hm,hv⟩ := merkle_mem H leaf (Slot.ht l tr) (htHeight l) lf x path lv pos hon forg (ht_bounds hj l).2 e
    exact ⟨.ht l tr lv pos, mem_tree hj l (List.mem_append_right _ hm),rfl,hv⟩
  · contradiction

theorem reg_chain {J : Nat} (hj : J < 2^30) (l : Fin 3) (m : N) (c : Fin 64) (xf : N) :
    let tr := htTree J l
    let lf := htLeaf J l
    let step := Pi.wotsStep (P u) l.val tr lf c.val
    let dc := cutPointOf Pi m c
    ∀ w, (match extractChainSuffixCol step dc (4-dc) (hybridWotsCut Pi (P u) (uc u) 0 l tr lf m c) xf with
      | some (s,a,b) => some (TcrWitness.mk u .wotsStep [l.val,tr,lf,c.val,s] [a] [b])
      | none => none) = some w → Reg Pi P uc w := by
  intro tr lf step dc w hw
  split at hw
  · rename_i s a b e
    cases hw
    have hc : dc ≤ 4 := cutPointOf_le4 _ _ _
    have h0 : hybridWotsCut Pi (P u) (uc u) 0 l tr lf m c =
        chainIter step 0 dc ((uc u).wotsSk l tr lf c) := by simp [hybridWotsCut,hybridChainVal,dc,step]
    rw [h0] at e
    obtain ⟨hs,ha⟩ := chain_record step _ (4-dc) dc xf s a b e
    exact ⟨.ws l tr lf c s,mem_key hj l (List.mem_append_left _
      (block_mem _ c (List.mem_map.mpr ⟨s,List.mem_range.mpr (by omega),rfl⟩))),rfl,by rw [ha];rfl⟩
  · contradiction

theorem reg_fq {J : Nat} (hj : J < 2^30) (lv : Nat) (hv : lv < 2) (ys : List N) :
    let O := realSmTcrOracle Pi P
    let H := Pi.forsQuad (P u) J
    let xs := quadLayer H (fRoots O uc u J) lv
    ∀ w, (match extractQuadGroupCol H lv 0 xs ys with
       | some (g,h,f) => some (TcrWitness.mk u .forsQuad [J,lv,g] h f)
       | none => none) = some w → Reg Pi P uc w := by
  intro O H xs w hw
  split at hw
  · rename_i g hon forg e
    cases hw
    obtain ⟨k,hk,hg,ha⟩ := quad_record Pi.defNode H lv 0 xs ys g hon forg e
    rw [Nat.zero_add] at hg; subst g
    refine ⟨.fq J lv k,mem_slot hj (List.mem_append_right _ ?_),rfl,ha⟩
    have : lv = 0 ∨ lv = 1 := by omega
    rcases this with rfl | rfl <;>
      simp only [xs,quadLayer,quadGroup_length,fRoots,List.length_ofFn] at hk
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨k,List.mem_range.mpr hk,rfl⟩)
    · have : k = 0 := by omega
      subst k; exact List.mem_append_right _ (by simp)
  · contradiction

theorem reg_wq {J : Nat} (hj : J < 2^30) (l : Fin 3) (lv : Nat) (hv : lv < 3) (ys : List N) :
    let O := realSmTcrOracle Pi P
    let tr := htTree J l
    let lf := htLeaf J l
    let H := Pi.wotsQuad (P u) l.val tr lf
    let xs := quadLayer H (ends O uc u l tr lf) lv
    ∀ w, (match extractQuadGroupCol H lv 0 xs ys with
       | some (g,h,f) => some (TcrWitness.mk u .wotsQuad [l.val,tr,lf,lv,g] h f)
       | none => none) = some w → Reg Pi P uc w := by
  intro O tr lf H xs w hw
  split at hw
  · rename_i g hon forg e
    cases hw
    obtain ⟨k,hk,hg,ha⟩ := quad_record Pi.defNode H lv 0 xs ys g hon forg e
    rw [Nat.zero_add] at hg; subst g
    refine ⟨.wq l tr lf lv k,mem_key hj l (List.mem_append_right _ ?_),rfl,ha⟩
    have : lv = 0 ∨ lv = 1 ∨ lv = 2 := by omega
    rcases this with rfl | rfl | rfl <;>
      simp only [xs,quadLayer,quadGroup_length,ends,List.length_ofFn] at hk
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨k,List.mem_range.mpr hk,rfl⟩)
    · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨k,List.mem_range.mpr hk,rfl⟩))
    · have : k = 0 := by omega
      subst k; exact List.mem_append_right _ (List.mem_append_right _ (by simp [tr,lf]))
  · contradiction

/-- Each successful branch of the search has an *honest, pre-reveal*
input in the schedule. In particular the first scan can only pick an
already registered leaf, whether or not it was opened during signing. -/
theorem extracted_recorded : ∀ w, B_tcr_extract_witness Pi P uc 0 u msg sig = some w → Reg Pi P uc w := by
  let J := (Pi.hMsg (P u) sig.rand msg).1
  let fi := (Pi.hMsg (P u) sig.rand msg).2
  have hj : J < 2^30 := Pi.hMsg_J_lt _ _ _
  have hf : ∀ i, fi i < 2048 := Pi.hMsg_fidx_lt _ _ _
  unfold B_tcr_extract_witness
  dsimp only
  apply orElseOpt_only_valid
  · apply firstSomeFin_only_valid
    intro i w hw
    split at hw
    · cases hw
      exact ⟨.fl J i (fi i),mem_slot hj (List.mem_append_left _
        (block_mem _ i (List.mem_append_left _ (List.mem_map.mpr ⟨fi i,List.mem_range.mpr (hf i),rfl⟩)))),rfl,rfl⟩
    · contradiction
  apply orElseOpt_only_valid
  · apply firstSomeFin_only_valid; intro i w
    exact reg_fors Pi P uc u hj fi hf i _ _ w
  apply orElseOpt_only_valid
  · apply orElseOpt_only_valid
    · exact reg_fq Pi P uc u hj 0 (by decide) _
    · exact reg_fq Pi P uc u hj 1 (by decide) _
  apply firstSomeFin_only_valid
  intro l
  apply orElseOpt_only_valid
  · exact reg_ht Pi P uc u hj l _ _ _ _
  apply orElseOpt_only_valid
  · have he : ∀ m c, hybridWotsEnd Pi (P u) (uc u) 0 l (htTree J l) (htLeaf J l) m c =
        chainIter (Pi.wotsStep (P u) l.val (htTree J l) (htLeaf J l) c.val) 0 4
          ((uc u).wotsSk l (htTree J l) (htLeaf J l) c) := by
      intro m c; simp [hybridWotsEnd,hybridChainVal]
    dsimp only [J] at he
    simp only [he]
    apply orElseOpt_only_valid
    · exact reg_wq Pi P uc u hj l 0 (by decide) _
    apply orElseOpt_only_valid
    · exact reg_wq Pi P uc u hj l 1 (by decide) _
    · exact reg_wq Pi P uc u hj l 2 (by decide) _
  apply firstSomeFin_only_valid
  intro c w hw
  split at hw
  · exact reg_chain Pi P uc u hj l _ c _ w hw
  · contradiction

omit [DecidableEq N] in
theorem ask_real (a : Slot) (xs : List N) :
    ask (realSmTcrOracle Pi P) u (key a).1 (key a).2 xs =
      evalTcrDom Pi (P u) (key a).1 (key a).2 xs := by
  cases a <;> cases xs <;> first | rfl | skip
  all_goals rename_i t; cases t <;> first | rfl | skip
  all_goals rename_i t; cases t <;> first | rfl | skip
  all_goals rename_i t; cases t <;> first | rfl | skip
  all_goals rename_i t; cases t <;> rfl

abbrev Rows (U : Nat) (N : Type) := List ((Fin U × Slot) × List N × Option N)

/-- Only the index and the second input are submitted. The challenger
reads both the original input and its answer from that row. -/
def Accepted (log : Rows U N) (z : Nat × List N) : Prop :=
  ∃ (i : Fin U) (a : Slot) (x : List N) (y : N),
    log[z.1]? = some ((i,a),x,some y) ∧ z.2 ≠ x ∧
    evalTcrDom Pi (P i) (key a).1 (key a).2 z.2 = some y

omit [DecidableEq N] in
theorem recorded_index (w : TcrWitness U N) (hr : Reg Pi P uc w) (hv : TcrWitnessValid Pi P w)
    (log : Rows U N) (hp : log.Perm (register (realSmTcrOracle Pi P) uc Pi.defNode)) :
    Accepted Pi P log (output log w) := by
  obtain ⟨a,hm,hkey,hinput⟩ := hr
  obtain ⟨hne,y,he,hf⟩ := hv
  have hd := congrArg Prod.fst hkey
  have ht := congrArg Prod.snd hkey
  dsimp only at hd ht
  rw [hd,ht] at he hf
  let pred := fun r : (Fin U × Slot) × List N × Option N =>
    decide (r.1.1 = w.user ∧ key r.1.2 = (w.dom,w.tweak))
  have hk : log.findIdx pred < log.length := by
    apply List.findIdx_lt_length_of_exists
    exact ⟨_, hp.mem_iff.mpr (List.mem_map_of_mem (f := fun p : Fin U × Slot =>
      let x := input (realSmTcrOracle Pi P) uc p.1 Pi.defNode p.2
      (p,x,ask (realSmTcrOracle Pi P) p.1 (key p.2).1 (key p.2).2 x))
      ((addresses_spec U).2.2 w.user a hm)),by simp [pred,hkey]⟩
  have row := List.getElem_mem hk
  have hsel : pred log[log.findIdx pred] = true := List.findIdx_getElem
  refine ⟨w.user,a,w.honInput,y,?_,hne,hf⟩
  change log[log.findIdx pred]? = _
  rw [List.getElem?_eq_getElem hk]
  generalize log[log.findIdx pred] = r at hsel row ⊢
  obtain ⟨⟨v,b⟩,_,rfl⟩ := List.mem_map.mp (hp.mem_iff.mp row)
  have hvb : v = w.user ∧ key b = (w.dom,w.tweak) := of_decide_eq_true hsel
  have hb := key_inj b a (hvb.2.trans hkey)
  dsimp only; rw [hvb.1,hb,ask_real,← hinput,he]

def submit (log : Rows U N) : Option (Nat × List N) :=
  (B_tcr_extract_witness Pi P uc 0 u msg sig).map (output log)

theorem B_tcr_index_sound (Q : List (Msg × Sig128 N Rand))
    (hbad : BadColForUser Pi (P u) (uc u) 0 Q msg sig) :
    let log := register (realSmTcrOracle Pi P) uc Pi.defNode
    ∃ z, submit Pi P uc u msg sig log = some z ∧ Accepted Pi P log z := by
  intro log
  obtain ⟨w,hw,hv⟩ := B_tcr_extract_sound Pi P uc 0 Q u msg sig hbad
  exact ⟨output log w,by rw [submit,hw];rfl,
    recorded_index Pi P uc w (extracted_recorded Pi P uc u msg sig w hw) hv log (.refl _)⟩

abbrev Coins (U : Nat) (N Seed Msg Opt Rand : Type) :=
  ((Fin U → Nat → Fin 16 → Nat → N) × WotsCoinGrid U N × (Nat → Opt) ×
   (Fin U → Opt → Msg → Rand)) × (Fin U → Seed)

def indexedWin (A : MuAdv U N Seed Msg Rand) (bad : (Fin U → Seed) → Prop)
    (x : Coins U N Seed Msg Opt Rand) : Prop :=
  let v : Fin U → UserCoins N := fun i => ⟨x.1.1 i,x.1.2.1 i,x.1.2.1 i,x.1.2.1 i,x.1.2.1 i⟩
  let O := realSmTcrOracle Pi x.2
  let log := register O v Pi.defNode
  let state := B_tcr_phase1 Pi.defNode (cutPointOf Pi) O v
  let ex := B_tcr_phase2_exec Pi.hMsg A x.2 state v (fun s qm => x.1.2.2.2 qm.1 (x.1.2.2.1 s) qm.2)
  ¬ bad x.2 ∧ MuBadColAt Pi x.2 v 0 ex ∧
    ∃ z, submit Pi x.2 v ex.2.1 ex.2.2.1 ex.2.2.2 log = some z ∧ Accepted Pi x.2 log z

theorem indexed_mass (A : MuAdv U N Seed Msg Rand) (bad : (Fin U → Seed) → Prop)
    (D : MuCoinDists U N Seed Msg Opt Rand) :
    mass (distExpSmTcr D) (winExpSmTcr Pi A bad) = mass (distExpSmTcr D) (indexedWin Pi A bad) := by
  apply mass_congr
  intro x; constructor
  · intro h; exact ⟨h.1,h.2,B_tcr_index_sound Pi x.2 _ _ _ _ _ h.2⟩
  · intro h; exact ⟨h.1,h.2.1⟩
end FullTree
end Ledger
end SlincsV2Prob

#print axioms SlincsV2Prob.Ledger.key_inj
#print axioms SlincsV2Prob.Ledger.schedule_len
#print axioms SlincsV2Prob.Ledger.register_spec
#print axioms SlincsV2Prob.Ledger.extracted_recorded
#print axioms SlincsV2Prob.Ledger.recorded_index
#print axioms SlincsV2Prob.Ledger.B_tcr_index_sound
#print axioms SlincsV2Prob.Ledger.indexed_mass
