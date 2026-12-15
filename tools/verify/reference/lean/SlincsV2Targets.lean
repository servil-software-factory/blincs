import SlincsV2Sampling

/-! Indexed outputs of the two preimage reductions. A PRE table entry is
read at the step selected by an already computed lower-layer value. Local
coins for zero cuts can be drawn separately from *all* challenge secrets. -/
namespace SlincsV2Prob.Target
open SlincsV2EndToEnd Sample

section Receipts
variable {K N : Type} [DecidableEq K]

def send (keys : List K) (ok : K → N → Bool) (tests : List (K × N)) :=
  (tests.find? fun t => ok t.1 t.2).map fun t => (keys.idxOf t.1,t.2)

def accepted (keys : List K) (ok : K → N → Bool) (z : Nat × N) :=
  ∃ k, keys[z.1]? = some k ∧ ok k z.2

def succeeds (keys : List K) (ok : K → N → Bool) (tests : List (K × N)) :=
  ∃ z, send keys ok tests = some z ∧ accepted keys ok z

theorem send_sound (keys : List K) (ok : K → N → Bool) (tests : List (K × N))
    (valid : ∀ t ∈ tests, ok t.1 t.2 → t.1 ∈ keys)
    (hit : ∃ t ∈ tests, ok t.1 t.2) : succeeds keys ok tests := by
  unfold succeeds send
  cases he : tests.find? (fun t => ok t.1 t.2) with
  | none => obtain ⟨t,ht,h⟩ := hit; exact absurd h (List.find?_eq_none.mp he t ht)
  | some t =>
    have h : ok t.1 t.2 = true := List.find?_some (p := fun t : K × N => ok t.1 t.2) he
    have hk := List.idxOf_lt_length_iff.mpr (valid t (List.mem_of_find?_eq_some he) h)
    exact ⟨_,rfl,t.1,by rw [List.getElem?_eq_getElem hk,List.getElem_idxOf hk],h⟩
end Receipts

def fBook (U : Nat) := Ledger.unique (lanes (fPairs U))

def wBook {U : Nat} (keep : WKey U → Bool) := (Ledger.unique (lanes (wPairs U))).filter keep

theorem challenge_budgets (U : Nat) (keep : WKey U → Bool) :
    (fBook U).Nodup ∧ (fBook U).length ≤ U*(2^30*16*2048) ∧
    (wBook keep).Nodup ∧ (wBook keep).length ≤ U*((2^30+2^22+2^14)*64) := by
  have hf := Ledger.unique_spec (lanes (fPairs U))
  have hw := Ledger.unique_spec (lanes (wPairs U))
  refine ⟨hf.1,Nat.le_trans hf.2.1 ?_,hw.1.filter _,
    Nat.le_trans (List.length_filter_le _ _) (Nat.le_trans hw.2.1 ?_)⟩
  · rw [lane_count,(pair_counts U).1,Nat.mul_assoc]; exact Nat.le_refl _
  · rw [lane_count,(pair_counts U).2,Nat.mul_assoc]; exact Nat.le_refl _

abbrev Forgery (U : Nat) (M : Type) := Fin U × M × Sig128 Node Seed
variable {U : Nat} {M : Type} (Pi : Prim M) (P : Fin U → Seed)

def leafCheck (images : Fin U → Leaves Node) (log : List (FKey U))
    (k : FKey U) (x : Node) : Bool :=
  let (u,J,i,g) := k
  decide (k ∉ log ∧ Pi.forsLeaf (P u) J i.val g x = images u J i g)

def leafTests (out : Forgery U M) : List (FKey U × Node) :=
  let (u,m,s) := out
  let (J,fi) := Pi.hMsg (P u) s.rand m
  (List.finRange 16).map (fun i => ((u,J,i,fi i),s.forsSk i))

def oWin (images : Fin U → Leaves Node) (log : List (FKey U)) (out : Forgery U M) :=
  succeeds (fBook U) (leafCheck Pi P images log) (leafTests Pi P out)

theorem oWin_of_game (images : Fin U → Leaves Node) (log : List (FKey U)) (out : Forgery U M)
    (h : GameSmOpreWin Pi P images (fun _ => False) log out.1 out.2.1 out.2.2) :
    oWin Pi P images log out := by
  rcases out with ⟨u,m,s⟩
  unfold GameSmOpreWin at h; dsimp only at h
  obtain ⟨_,i,hn,hy⟩ := h
  apply send_sound
  · intro t ht _; obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
    exact (Ledger.unique_spec _).2.2 _ |>.mpr (f_member u j (Pi.hMsg_J_lt _ _ _) (Pi.hMsg_fidx_lt _ _ _ j))
  · exact ⟨_,List.mem_map_of_mem (List.mem_finRange i),decide_eq_true ⟨hn,hy⟩⟩

abbrev Grants (U : Nat) := WKey U → Nat × Node

def active (g : Grants U) (k : WKey U) := decide (0 < (g k).1)

def wCheck (g : Grants U) (k : WKey U) (x : Node) : Bool :=
  let (u,l,tr,lf,c) := k
  decide (0 < (g k).1 ∧ Pi.wotsStep (P u) l.val tr lf c.val ((g k).1-1) x = (g k).2)

def wTest (g : Grants U) (out : Forgery U M) (l : Fin 3) (c : Fin 64) : WKey U × Node :=
  let (u,m,s) := out
  let (J,fi) := Pi.hMsg (P u) s.rand m
  let tr := htTree J l; let lf := htLeaf J l
  let k := (u,l,tr,lf,c)
  let df := cutPointOf Pi (forgedLayerMsg Pi (P u) J fi s l) c
  (k,chainIter (Pi.wotsStep (P u) l.val tr lf c.val) df ((g k).1-1-df) (s.wotsSig l c))

def earlier (g : Grants U) (out : Forgery U M) (l : Fin 3) (c : Fin 64) : Bool :=
  let (u,m,s) := out
  let (J,fi) := Pi.hMsg (P u) s.rand m
  decide (cutPointOf Pi (forgedLayerMsg Pi (P u) J fi s l) c < (g (u,l,htTree J l,htLeaf J l,c)).1)

def wTests (g : Grants U) (out : Forgery U M) :=
  Ledger.blocks 3 fun l => ((List.finRange 64).filter (earlier Pi P g out l)).map (wTest Pi P g out l)

def wWin (g : Grants U) (out : Forgery U M) :=
  succeeds (wBook (active g)) (wCheck Pi P g) (wTests Pi P g out)

theorem wWin_of_hit (g : Grants U) (out : Forgery U M) (l : Fin 3) (c : Fin 64)
    (he : earlier Pi P g out l c)
    (h : let t := wTest Pi P g out l c; wCheck Pi P g t.1 t.2) : wWin Pi P g out := by
  apply send_sound
  · intro t ht ok
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp ht
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    have b := Ledger.ht_bounds (Pi.hMsg_J_lt (P out.1) out.2.2.rand out.2.1) i
    refine List.mem_filter.mpr ⟨((Ledger.unique_spec _).2.2 _).mpr (w_member _ i j b.1 b.2),?_⟩
    unfold wCheck at ok; dsimp only at ok
    exact decide_eq_true (of_decide_eq_true ok).1
  · exact ⟨_,Ledger.block_mem _ l (List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_finRange c,he⟩)),h⟩

abbrev Oracles (U : Nat) := SmPreChalTable U Node × SmPreW0ZeroTable U Node
variable (f : Fin U → Leaves Node) (r : PrfMsgOracle U M Seed) (A : Adv U M)

def lower (o : Oracles U) (u : Fin U) (l : Fin 3) (tr lf : Nat) : Node :=
  let fl := forsLeafHashesOf Pi (P u) (f u)
  match l with
  | ⟨0,_⟩ => buildForsPkFromLeaves Pi (P u) fl (tr*256+lf)
  | ⟨1,_⟩ => preHtRoot0 Pi (P u) fl (o.1 u) (o.2 u) (tr*256+lf)
  | ⟨2,_⟩ => preHtRoot1 Pi (P u) fl (o.1 u) (o.2 u) lf

def grants (o : Oracles U) : Grants U := fun k =>
  let (u,l,tr,lf,c) := k
  let m := lower Pi P f o u l tr lf
  (cutPointOf Pi m c,preCutVal Pi (o.1 u) (o.2 u) l tr lf m c)

def preFrame (o : Oracles U) := (grants Pi P f o, B_pre_exec Pi P f o.1 o.2 r A)

def agree (x y : Oracles U) := ∀ u l tr lf c,
  let m := lower Pi P f x u l tr lf
  preCutVal Pi (x.1 u) (x.2 u) l tr lf m c = preCutVal Pi (y.1 u) (y.2 u) l tr lf m c

theorem preFrame_congr (x y : Oracles U) (h : agree Pi P f x y) :
    preFrame Pi P f r A x = preFrame Pi P f r A y := by
  let fl := fun u => forsLeafHashesOf Pi (P u) (f u)
  have pk (u : Fin U) (l : Fin 3) (tr lf : Nat) :
      let m := lower Pi P f x u l tr lf
      preWotsPk Pi (P u) (x.1 u) (x.2 u) l tr lf m = preWotsPk Pi (P u) (y.1 u) (y.2 u) l tr lf m := by
    intro m; unfold preWotsPk; congr 1; apply congrArg List.ofFn
    funext c; dsimp only [m]; rw [h]
  have p0 (u : Fin U) (tr lf : Nat) := pk u ⟨0,by decide⟩ tr lf
  have p1 (u : Fin U) (tr lf : Nat) := pk u ⟨1,by decide⟩ tr lf
  have p2 (u : Fin U) (lf : Nat) := pk u ⟨2,by decide⟩ 0 lf
  dsimp only [lower,fl] at p0 p1 p2
  have r0 (u : Fin U) (tr : Nat) : preHtRoot0 Pi (P u) (fl u) (x.1 u) (x.2 u) tr =
      preHtRoot0 Pi (P u) (fl u) (y.1 u) (y.2 u) tr := by
    unfold preHtRoot0; dsimp only [fl]; simp only [p0]
  have r1 (u : Fin U) (tr : Nat) : preHtRoot1 Pi (P u) (fl u) (x.1 u) (x.2 u) tr =
      preHtRoot1 Pi (P u) (fl u) (y.1 u) (y.2 u) tr := by
    unfold preHtRoot1; simp only [← r0]; dsimp only [fl]; simp only [p1]
  dsimp only [fl] at r0 r1
  have low (u : Fin U) (l : Fin 3) (tr lf : Nat) :
      lower Pi P f x u l tr lf = lower Pi P f y u l tr lf := by
    rcases l with ⟨l,hl⟩; have : l = 0 ∨ l = 1 ∨ l = 2 := by omega
    rcases this with rfl | rfl | rfl <;> simp only [lower,r0,r1]
  apply Prod.ext
  · funext ⟨u,l,tr,lf,c⟩; simp only [preFrame,grants,← low]; exact Prod.ext rfl (h u l tr lf c)
  dsimp only [preFrame,B_pre_exec,preHtRoot2]
  simp only [← r1,p2]
  apply runOracle_congr
  intro ⟨s,tr⟩ ⟨u,m⟩
  let J := (Pi.hMsg (P u) (r s (u,m)) m).1
  dsimp only [logOracle]
  conv => rhs; simp only [← r1,← r0]
  have eq (l : Fin 3) (c : Fin 64) := h u l (htTree J l) (htLeaf J l) c
  simp only [p0,p1]
  congr 5
  all_goals
    funext l c
    have he := eq l c
    rcases l with ⟨l,hl⟩; have : l = 0 ∨ l = 1 ∨ l = 2 := by omega
    rcases this with rfl | rfl | rfl <;>
      simp only [lower,htTree,htLeaf,Nat.shiftRight_eq_div_pow] at he ⊢
    · rw [show J / 2^8 * 256 + J % 256 = J by omega] at he; exact he
    · rw [show J / 2^16 * 256 + J / 2^8 % 256 = J / 2^8 by omega] at he; exact he
    · exact he

/-- The local start table can be separate even when the first step is
challenged. Other preimages here are all on the challenger's side. -/
def offer (z1 z2 z3 : StepTab U Node) (x y : StepTab U Node) : Oracles U :=
  let v := g3Coins f (atGrid y) (atGrid z1) (atGrid z2) (atGrid z3)
  (realSmPreChal Pi P v,fun u l tr lf c => some (x (u,l,tr,lf,c)))

theorem preSeparate (z1 z2 z3 : StepTab U Node) (test : _ → Nat) :
    Separate (fun x y => test (preFrame Pi P f r A (offer Pi P f z1 z2 z3 x y))) := by
  intro i x x' y y' hx hy
  rcases i with ⟨u0,l0,tr0,lf0,c0⟩
  let o := offer Pi P f z1 z2 z3 x y
  by_cases hz : cutPointOf Pi (lower Pi P f o u0 l0 tr0 lf0) c0 = 0
  · right; apply congrArg test; apply preFrame_congr
    intro u l tr lf c
    by_cases hi : (u,l,tr,lf,c) = (u0,l0,tr0,lf0,c0)
    · cases hi; simp only [o] at hz; simp only [preCutVal,hz,↓reduceIte];rfl
    · simp only [preCutVal,offer,realSmPreChal,g3Coins,atGrid,hy _ hi]; rfl
  · left; apply congrArg test; apply preFrame_congr
    intro u l tr lf c
    by_cases hi : (u,l,tr,lf,c) = (u0,l0,tr0,lf0,c0)
    · cases hi; simp only [o] at hz; simp only [preCutVal,hz,↓reduceIte];rfl
    · simp only [preCutVal,offer,hx _ hi]; rfl

/-- Suppress every non-issued step and every nonzero-cut local start.
This does not require independent masks: lower is computed bottom up. -/
def mask (o : Oracles U) : Oracles U :=
  let d := fun u l tr lf c => cutPointOf Pi (lower Pi P f o u l tr lf) c
  (fun u l tr lf c s => if s+1 = d u l tr lf c then o.1 u l tr lf c s else Pi.defNode,
   fun u l tr lf c => if 0 = d u l tr lf c then o.2 u l tr lf c else none)

theorem preFrame_mask (o : Oracles U) :
    preFrame Pi P f r A o = preFrame Pi P f r A (mask Pi P f o) := by
  apply preFrame_congr
  intro u l tr lf c; dsimp only [mask,preCutVal]
  by_cases h : cutPointOf Pi (lower Pi P f o u l tr lf) c = 0
  · simp [h]
  · have e : cutPointOf Pi (lower Pi P f o u l tr lf) c - 1 + 1 =
        cutPointOf Pi (lower Pi P f o u l tr lf) c := by omega
    simp only [h,↓reduceIte,e]

def real (v : Fin U → UserCoins Node) : Oracles U :=
  (realSmPreChal Pi P v,realSmPreW0Zero Pi P v)

theorem cut_real (v : Fin U → UserCoins Node) (u : Fin U) (l : Fin 3) (tr lf : Nat) (c : Fin 64) :
    let m := honestLayerMsgG3 Pi (P u) (v u) l tr lf
    preCutVal Pi ((real Pi P v).1 u) ((real Pi P v).2 u) l tr lf m c =
      hybridWotsCut Pi (P u) (v u) 3 l tr lf m c := by
  dsimp only [real,preCutVal,realSmPreChal,realSmPreW0Zero,hybridWotsCut]
  have h4 := cutPointOf_le4 Pi (honestLayerMsgG3 Pi (P u) (v u) l tr lf) c
  generalize cutPointOf Pi _ c = d at h4 ⊢
  have : d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl <;> rfl

theorem lower_real (v : Fin U → UserCoins Node) (u : Fin U) (l : Fin 3) (tr lf : Nat) :
    lower Pi P (fun i => (v i).forsSk) (real Pi P v) u l tr lf =
      honestLayerMsgG3 Pi (P u) (v u) l tr lf := by
  let o := real Pi P v
  let fl := forsLeafHashesOf Pi (P u) (v u).forsSk
  have pk (i : Fin 3) (t k : Nat) :
      let m := honestLayerMsgG3 Pi (P u) (v u) i t k
      preWotsPk Pi (P u) (o.1 u) (o.2 u) i t k m = hybridWotsPk Pi (P u) (v u) 3 i t k m := by
    intro m; unfold preWotsPk hybridWotsPk hybridWotsEnd
    congr 1; apply congrArg List.ofFn; funext c
    dsimp only [m,o]; rw [cut_real]
    exact hybridChain_complete_eq_pk _ _ _ (cutPointOf_le4 Pi m c) _ _ _ _
  have r0 (t : Nat) : preHtRoot0 Pi (P u) fl (o.1 u) (o.2 u) t =
      buildHtRoot0 Pi (P u) fl (v u) 3 t := by
    unfold preHtRoot0 buildHtRoot0
    apply congrFun (congrFun (congrArg (merkleBuild _) _) _) _
    funext k; exact pk 0 t k
  have r1 (t : Nat) : preHtRoot1 Pi (P u) fl (o.1 u) (o.2 u) t =
      buildHtRoot1 Pi (P u) fl (v u) 3 t := by
    unfold preHtRoot1 buildHtRoot1
    apply congrFun (congrFun (congrArg (merkleBuild _) _) _) _
    funext k; rw [r0]; exact pk 1 t k
  rcases l with ⟨l,hl⟩; have : l = 0 ∨ l = 1 ∨ l = 2 := by omega
  rcases this with rfl | rfl | rfl
  · rfl
  · exact r0 _
  · exact r1 _

theorem diagonal (x a b c : StepTab U Node) :
    let v := g3Coins f (atGrid x) (atGrid a) (atGrid b) (atGrid c)
    preFrame Pi P f r A (offer Pi P f a b c x x) =
      (grants Pi P f (real Pi P v),execG2t Pi P v r 3 A) := by
  intro v
  have h : agree Pi P (fun u => (v u).forsSk) (real Pi P v) (offer Pi P f a b c x x) := by
    intro u l tr lf i; dsimp only; rw [lower_real]
    unfold preCutVal; dsimp only [real,realSmPreW0Zero]
    split <;> rfl
  refine (preFrame_congr Pi P f r A _ _ h).symm.trans ?_
  exact Prod.ext rfl (B_pre_exec_eq_G3 Pi P v r A)

theorem wWin_of_concrete (v : Fin U → UserCoins Node) (out : Forgery U M)
    (h : ConcretePreWin Pi (P out.1) (v out.1) out.2.1 out.2.2) :
    wWin Pi P (grants Pi P (fun i => (v i).forsSk) (real Pi P v)) out := by
  rcases out with ⟨u,m,s⟩
  unfold ConcretePreWin at h; dsimp only at h
  obtain ⟨l,c,hd,he⟩ := h
  let J := (Pi.hMsg (P u) s.rand m).1
  have e : honestLayerMsgG3 Pi (P u) (v u) l (htTree J l) (htLeaf J l) =
      honestTargetMsg Pi (P u) (forsLeafHashesOf Pi (P u) (v u).forsSk) (v u) 3 J l := by
    rw [source_eq]; rcases l with ⟨l,hl⟩; have : l=0 ∨ l=1 ∨ l=2 := by omega
    rcases this with rfl | rfl | rfl <;> rfl
  dsimp only [J] at e
  apply wWin_of_hit _ _ _ _ l c
  · dsimp only [earlier,grants]; apply decide_eq_true; rw [lower_real,e]; exact hd
  · dsimp only [wTest,wCheck,grants]; apply decide_eq_true; rw [lower_real,cut_real,e]
    exact ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) hd,he⟩

theorem wWin_honest_false (v : Fin U → UserCoins Node) (u : Fin U) (s : Seed) (m : M) :
    ¬ wWin Pi P (grants Pi P (fun i => (v i).forsSk) (real Pi P v))
      (u,m,signHybrid Pi (P u) (v u) 3 s m) := by
  rintro ⟨z,hz,_⟩
  unfold send at hz
  obtain ⟨t,ht,_⟩ := Option.map_eq_some_iff.mp hz
  obtain ⟨l,_,hl⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some ht)
  obtain ⟨c,hc,_⟩ := List.mem_map.mp hl
  have h := (List.mem_filter.mp hc).2
  dsimp only [earlier,grants] at h
  have hf := of_decide_eq_true h
  let J := (Pi.hMsg (P u) s m).1
  have e : honestLayerMsgG3 Pi (P u) (v u) l (htTree J l) (htLeaf J l) =
      honestTargetMsg Pi (P u) (forsLeafHashesOf Pi (P u) (v u).forsSk) (v u) 3 J l := by
    rw [source_eq]; rcases l with ⟨l,hh⟩; have : l=0 ∨ l=1 ∨ l=2 := by omega
    rcases this with rfl | rfl | rfl <;> rfl
  have fmt := honest_forgedLayerMsg_eq Pi (P u) (v u) 3 s m
  dsimp only [J] at e fmt
  have hr : (signHybrid Pi (P u) (v u) 3 s m).rand = s := rfl
  rw [hr,lower_real,e,fmt l] at hf
  exact Nat.lt_irrefl _ hf

end SlincsV2Prob.Target

#print axioms SlincsV2Prob.Target.challenge_budgets
#print axioms SlincsV2Prob.Target.oWin_of_game
#print axioms SlincsV2Prob.Target.preFrame_congr
#print axioms SlincsV2Prob.Target.preSeparate
#print axioms SlincsV2Prob.Target.preFrame_mask
#print axioms SlincsV2Prob.Target.diagonal
#print axioms SlincsV2Prob.Target.wWin_of_concrete
#print axioms SlincsV2Prob.Target.wWin_honest_false
