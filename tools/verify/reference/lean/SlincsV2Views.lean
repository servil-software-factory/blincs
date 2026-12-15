import SlincsV2Log
import SlincsV2MuNa

/-!
A reduction must not read the challenger's secret. In particular the real
UD calculation cannot simply give the reduction x and H(x) at each chain.
Here we replace the diagonal coupling by a product of two independent
tables, one local and one private to the challenger. Which one supplies
a chain may depend on all of the already built lower layers.
-/
namespace SlincsV2Prob
open SlincsV2EndToEnd

section Tables
variable {K N : Type} [DecidableEq K]

def put (i : K) (a : N) (x : K → N) := fun j => if j = i then a else x j

def table (d : FinDist N) (z : N) : List K → FinDist (K → N)
  | [] => dPure (fun _ => z)
  | i::ks => dMap (dProd d (table d z ks)) (fun p => put i p.1 p.2)

theorem table_weight (d : FinDist N) (z : N) (ks : List K) :
    totalW (table d z ks) = totalW d ^ ks.length := by
  induction ks with
  | nil => rfl
  | cons i ks ih => rw [table,totalW_map,totalW_prod,ih,List.length_cons,Nat.pow_succ,Nat.mul_comm]

theorem table_cons_exp (d : FinDist N) (z : N) (ks : List K) (i : K) (F : (K → N) → Nat) :
    expNat (table d z (i::ks)) F = expNat d (fun a => expNat (table d z ks) (fun x => F (put i a x))) := by
  rw [table,expNat_map,expNat_prod]

/-- Off the given key two tables agree. -/
def Off (i : K) (x y : K → N) := ∀ j, j ≠ i → x j = y j

/-- No observation at a given pair of tables can depend on *both*
entries of the same key. The direction of the equality can vary with
all arguments. -/
def Separate (F : (K → N) → (K → N) → Nat) :=
  ∀ i x x' y y', Off i x x' → Off i y y' → F x y = F x' y ∨ F x y = F x y'

omit [DecidableEq K] in
theorem mixed_difference {F : (K → N) → (K → N) → Nat} (h : Separate F)
    {i : K} {x x' y y' : K → N} (hx : Off i x x') (hy : Off i y y') :
    F x y + F x' y' = F x y' + F x' y := by
  have hx' : Off i x' x := fun j hji => (hx j hji).symm
  have hy' : Off i y' y := fun j hji => (hy j hji).symm
  have h1 := h i x x' y y' hx hy
  have h2 := h i x' x y y' hx' hy
  have h3 := h i x x' y' y hx hy'
  have h4 := h i x' x y' y hx' hy'
  omega

theorem diagonal_sum {α : Type} (d : FinDist α) (f : α → α → Nat)
    (h : ∀ a b, f a a + f b b = f a b + f b a) :
    expNat d (fun a => f a a) * totalW d = expNat d (fun a => expNat d (f a)) := by
  have e := expNat_congr d (fun a => expNat d (fun b => f a a + f b b))
    (fun a => expNat d (fun b => f a b + f b a)) (fun a => expNat_congr d _ _ (h a))
  simp only [expNat_add,expNat_const,expNat_mul_const_left] at e
  rw [expNat_comm d d (fun a b => f b a)] at e
  rw [Nat.mul_comm]
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (by rw [Nat.two_mul,Nat.two_mul]; exact e)

/-- Product resampling lemma. In particular it applies to *every* test
on the complete view, not just the win predicate. No unproved independence
hypothesis about the cut points is used. -/
theorem separate_tables (d : FinDist N) (z : N) (ks : List K)
    (F : (K → N) → (K → N) → Nat) (h : Separate F) :
    let X := table d z ks
    expNat X (fun x => F x x) * totalW X = expNat X (fun x => expNat X (F x)) := by
  induction ks generalizing F with
  | nil => simp [table,dPure,expNat,totalW]
  | cons i ks ih =>
    let X := table d z ks
    let G := fun a b x y => F (put i a x) (put i b y)
    have rest (a : N) : Separate (G a a) := by
      intro j x x' y y' hx hy
      apply h j
      · intro k hk; simp only [put,hx k hk]
      · intro k hk; simp only [put,hy k hk]
    let f := fun a b => expNat X (fun x => expNat X (G a b x))
    have square (a b : N) : f a a + f b b = f a b + f b a := by
      unfold f
      rw [← expNat_add,← expNat_add]
      apply expNat_congr; intro x
      rw [← expNat_add,← expNat_add]
      apply expNat_congr; intro y
      have same (v : K → N) : Off i (put i a v) (put i b v) := by
        intro k hk; simp [put,hk]
      exact mixed_difference h (same x) (same y)
    have left (a : N) : expNat X (fun x => G a a x x) * totalW X = f a a := ih _ (rest a)
    have right (a : N) : expNat X (fun x => expNat (table d z (i::ks)) (F (put i a x))) =
        expNat d (f a) := by
      simp only [table_cons_exp]; exact expNat_comm X d (fun x b => expNat X (G a b x))
    dsimp only
    rw [table_cons_exp,table_cons_exp d z ks i (fun x => expNat _ (F x))]
    change expNat d (fun a => expNat X (fun x => G a a x x)) * _ =
      expNat d (fun a => expNat X (fun x => expNat (table d z (i::ks)) (F (put i a x))))
    rw [expNat_congr _ _ _ right,← diagonal_sum d f square]
    have wt : totalW (table d z (i::ks)) = totalW X * totalW d := by
      rw [table,totalW_map,totalW_prod,Nat.mul_comm]
    rw [wt,← Nat.mul_assoc,← expNat_mul_const_right,expNat_congr _ _ _ left]
end Tables

section Views
variable {U : Nat} {N Seed Msg Opt Rand : Type}
variable (Pi : SlincsPrim N Seed Msg Opt Rand)

abbrev WKey (U : Nat) := Fin U × Fin 3 × Nat × Nat × Fin 64
abbrev Leaves (N : Type) := Nat → Fin 16 → Nat → N
abbrev StepTab (U : Nat) (N : Type) := WKey U → N

def atGrid (x : StepTab U N) : WotsCoinGrid U N := fun u l tr lf c => x (u,l,tr,lf,c)

/-- An honest WOTS key signs exactly one canonical lower-layer message.
These are the messages actually used in the bottom-up recursion. -/
def source (P : Seed) (fl : Leaves N) (v : UserCoins N) (t : Nat) : Fin 3 → Nat → Nat → N
  | ⟨0,_⟩,tr,lf => buildForsPkFromLeaves Pi P fl (tr*256+lf)
  | ⟨1,_⟩,tr,lf => buildHtRoot0 Pi P fl v t (tr*256+lf)
  | ⟨2,_⟩,_,lf => buildHtRoot1 Pi P fl v t lf

theorem source_eq (P : Seed) (fl : Leaves N) (v : UserCoins N) (t J : Nat) (l : Fin 3) :
    honestTargetMsg Pi P fl v t J l = source Pi P fl v t l (htTree J l) (htLeaf J l) := by
  rcases l with ⟨l,hl⟩
  have : l = 0 ∨ l = 1 ∨ l = 2 := by omega
  rcases this with rfl | rfl | rfl <;>
    simp only [honestTargetMsg,source,htTree,htLeaf,Nat.shiftRight_eq_div_pow] <;>
    congr 1 <;> omega

/-- Local agreement *only at the used cut*, never at a counterfactual message. -/
def CutAgreement (P : Seed) (fl : Leaves N) (x y : UserCoins N) (t : Nat) :=
  ∀ l tr lf c s,
    let dc := cutPointOf Pi (source Pi P fl x t l tr lf) c
    hybridChainVal (Pi.wotsStep P l.val tr lf c.val) t dc s
      (x.wotsSk l tr lf c) (x.z1 l tr lf c) (x.z2 l tr lf c) (x.z3 l tr lf c) =
    hybridChainVal (Pi.wotsStep P l.val tr lf c.val) t dc s
      (y.wotsSk l tr lf c) (y.z1 l tr lf c) (y.z2 l tr lf c) (y.z3 l tr lf c)

theorem lower_congr (P : Seed) (fl : Leaves N) (x y : UserCoins N) (t : Nat)
    (agree : CutAgreement Pi P fl x y t) :
    buildHtRoot2 Pi P fl x t = buildHtRoot2 Pi P fl y t ∧
    ∀ J, buildHtAuth Pi P fl x t J = buildHtAuth Pi P fl y t J ∧
      ∀ l, let mx := honestTargetMsg Pi P fl x t J l
           let my := honestTargetMsg Pi P fl y t J l
           let tr := htTree J l; let lf := htLeaf J l
           mx = my ∧ hybridWotsPk Pi P x t l tr lf mx = hybridWotsPk Pi P y t l tr lf my ∧
           hybridWotsEnd Pi P x t l tr lf mx = hybridWotsEnd Pi P y t l tr lf my ∧
           hybridWotsCut Pi P x t l tr lf mx = hybridWotsCut Pi P y t l tr lf my := by
  have pk (l : Fin 3) (tr lf : Nat) :
      hybridWotsPk Pi P x t l tr lf (source Pi P fl x t l tr lf) =
      hybridWotsPk Pi P y t l tr lf (source Pi P fl x t l tr lf) := by
    unfold hybridWotsPk; congr 1; apply congrArg List.ofFn
    funext c; exact agree l tr lf c 4
  have r0 (tr : Nat) : buildHtRoot0 Pi P fl x t tr = buildHtRoot0 Pi P fl y t tr := by
    unfold buildHtRoot0
    apply congrFun (congrFun (congrArg (merkleBuild _) _) 8) 0
    funext lf; exact pk 0 tr lf
  have r1 (tr : Nat) : buildHtRoot1 Pi P fl x t tr = buildHtRoot1 Pi P fl y t tr := by
    unfold buildHtRoot1
    apply congrFun (congrFun (congrArg (merkleBuild _) _) 8) 0
    funext lf; dsimp only; rw [← r0]; exact pk 1 tr lf
  constructor
  · unfold buildHtRoot2
    apply congrFun (congrFun (congrArg (merkleBuild _) _) 14) 0
    funext lf; rw [← r1]; exact pk 2 0 lf
  intro J; constructor
  · funext l; rcases l with ⟨l,hl⟩
    have : l = 0 ∨ l = 1 ∨ l = 2 := by omega
    rcases this with rfl | rfl | rfl <;> dsimp only [buildHtAuth] <;>
      apply congrFun (congrFun (congrArg (merkleAuth _) _) _) _ <;> funext lf
    · exact pk 0 _ lf
    · rw [← r0]; exact pk 1 _ lf
    · rw [← r1]; exact pk 2 0 lf
  intro l mx my tr lf
  have hm : mx = my := by
    rcases l with ⟨l,hl⟩
    have : l = 0 ∨ l = 1 ∨ l = 2 := by omega
    rcases this with rfl | rfl | rfl <;> simp only [mx,my,honestTargetMsg,r0,r1]
  rw [← hm]; unfold mx; rw [source_eq]
  exact ⟨rfl,pk l tr lf,funext (fun c => agree l tr lf c 4),funext (fun c => agree l tr lf c _)⟩

/-- The adversary's full execution includes all queries, answers and the final forgery.
Include the reduction's own collision bit as well. -/
def observed (P : Fin U → Seed) (uc : Fin U → UserCoins N) (t : Nat)
    (r : PrfMsgOracle U Msg Rand) (A : MuAdv U N Seed Msg Rand) :=
  let ex := execG2t Pi P uc r t A
  (vkHybrid Pi P uc t, ex, MuBadColAt Pi P uc t ex)

theorem observed_congr (P : Fin U → Seed) (x y : Fin U → UserCoins N) (t : Nat)
    (r : PrfMsgOracle U Msg Rand) (A : MuAdv U N Seed Msg Rand)
    (hf : ∀ u, (x u).forsSk = (y u).forsSk)
    (h : ∀ u, CutAgreement Pi (P u) (forsLeafHashesOf Pi (P u) (x u).forsSk) (x u) (y u) t) :
    observed Pi P x t r A = observed Pi P y t r A := by
  have g (u : Fin U) := lower_congr Pi (P u) _ (x u) (y u) t (h u)
  have vk : vkHybrid Pi P x t = vkHybrid Pi P y t := by
    funext u; unfold vkHybrid; rw [← hf]; exact Prod.ext rfl (g u).1
  have ex : execG2t Pi P x r t A = execG2t Pi P y r t A := by
    unfold execG2t; rw [vk]
    apply runOracle_congr; intro ⟨s,tr⟩ ⟨u,m⟩
    dsimp only [logOracle,signHybrid]; rw [← hf]
    let J := (Pi.hMsg (P u) (r s (u,m)) m).1
    have e := (g u).2 J
    have cut (l : Fin 3) := (e.2 l).2.2.2
    dsimp only [J] at e cut
    simp only [cut, e.1]
  have bad (u : Fin U) (Q : List (Msg × Sig128 N Rand)) (m : Msg) (sig : Sig128 N Rand) :
      BadColForUser Pi (P u) (x u) t Q m sig ↔ BadColForUser Pi (P u) (y u) t Q m sig := by
    unfold BadColForUser; dsimp only; rw [← hf]
    have e := (g u).2 (Pi.hMsg (P u) sig.rand m).1
    have cut (l : Fin 3) := (e.2 l).2.2.2
    have en (l : Fin 3) := (e.2 l).2.2.1
    have pk (l : Fin 3) := (e.2 l).2.1
    have msg (l : Fin 3) := (e.2 l).1
    simp only [cut,en,pk,e.1]
    simp only [msg]
  unfold observed; rw [ex,vk]; dsimp only [MuBadColAt]
  exact Prod.ext rfl (Prod.ext rfl (propext (bad _ _ _ _)))

/-- The simulated reduction receives local randomness and the oracle's
answers. In particular the oracle's secret table is not an argument. -/
def udCoins (f : Fin U → Leaves N) (w z : WotsCoinGrid U N)
    (localGrid replies : StepTab U N) (u : Fin U) : Fin 3 → UserCoins N
  | ⟨0,_⟩ => ⟨f u,atGrid localGrid u,atGrid replies u,atGrid replies u,atGrid replies u⟩
  | ⟨1,_⟩ => ⟨f u,w u,atGrid localGrid u,atGrid replies u,atGrid replies u⟩
  | ⟨2,_⟩ => ⟨f u,w u,z u,atGrid localGrid u,atGrid replies u⟩

def realReply (P : Fin U → Seed) (j : Fin 3) (hidden : StepTab U N) : StepTab U N :=
  fun p => Pi.wotsStep (P p.1) p.2.1.val p.2.2.1 p.2.2.2.1 p.2.2.2.2.val j.val (hidden p)

def udView (P : Fin U → Seed) (f : Fin U → Leaves N) (w z : WotsCoinGrid U N)
    (r : PrfMsgOracle U Msg Rand) (A : MuAdv U N Seed Msg Rand)
    (j : Fin 3) (localGrid replies : StepTab U N) :=
  observed Pi P (fun u => udCoins f w z localGrid replies u j) (j.val+1) r A

/-- Changing a preimage can affect at most one of the two uses at this
address: after a cut d > t the local value is irrelevant, and for d ≤ t
the challenge is irrelevant. This includes the collision computation. -/
theorem ud_separate (P : Fin U → Seed) (f : Fin U → Leaves N) (w z : WotsCoinGrid U N)
    (r : PrfMsgOracle U Msg Rand) (A : MuAdv U N Seed Msg Rand) (j : Fin 3)
    (test : _ → Nat) :
    Separate (fun x y => test (udView Pi P f w z r A j x (realReply Pi P j y))) := by
  intro i x x' y y' hx hy
  let V := fun a b u => udCoins f w z a (realReply Pi P j b) u j
  have hfors (a b : StepTab U N) (u : Fin U) : (V a b u).forsSk = f u := by
    rcases j with ⟨j,hj⟩; have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases this with rfl | rfl | rfl <;> rfl
  let d := fun u l tr lf c => cutPointOf Pi (source Pi (P u)
    (forsLeafHashesOf Pi (P u) (f u)) (V x y u) (j.val+1) l tr lf) c
  rcases i with ⟨u0,l0,tr0,lf0,c0⟩
  have hr : Off (u0,l0,tr0,lf0,c0) (realReply Pi P j y) (realReply Pi P j y') := by
    intro k hk; unfold realReply; rw [hy k hk]
  by_cases active : j.val+1 < d u0 l0 tr0 lf0 c0
  · left; apply congrArg test
    apply observed_congr Pi P (V x y) (V x' y) _ r A
    · intro u; rw [hfors,hfors]
    intro u; rw [hfors]; intro l tr lf c s
    change hybridChainVal _ _ (d u l tr lf c) s _ _ _ _ = hybridChainVal _ _ (d u l tr lf c) s _ _ _ _
    by_cases h : (u,l,tr,lf,c) = (u0,l0,tr0,lf0,c0)
    · cases h
      rcases j with ⟨j,hj⟩; have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases this with rfl | rfl | rfl <;> dsimp only at active <;>
        simp only [V,udCoins,hybridChainVal] <;> (repeat' first | rfl | omega | split)
    · have e := hx _ h
      rcases j with ⟨j,hj⟩; have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases this with rfl | rfl | rfl <;> simp only [V,udCoins,atGrid,e]
  · right; apply congrArg test
    apply observed_congr Pi P (V x y) (V x y') _ r A
    · intro u; rw [hfors,hfors]
    intro u; rw [hfors]; intro l tr lf c s
    change hybridChainVal _ _ (d u l tr lf c) s _ _ _ _ = hybridChainVal _ _ (d u l tr lf c) s _ _ _ _
    by_cases h : (u,l,tr,lf,c) = (u0,l0,tr0,lf0,c0)
    · cases h
      rcases j with ⟨j,hj⟩; have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases this with rfl | rfl | rfl <;> dsimp only at active <;>
        simp only [V,udCoins,hybridChainVal] <;> (repeat' first | rfl | omega | split)
    · have e := hr _ h
      rcases j with ⟨j,hj⟩; have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases this with rfl | rfl | rfl <;> simp only [V,udCoins,atGrid,e]

/-- Real challenge view law, for all three hops and every test. The
right side samples the local grid independently of the secret preimages. -/
theorem ud_resampling (P : Fin U → Seed) (f : Fin U → Leaves N) (w z : WotsCoinGrid U N)
    (r : PrfMsgOracle U Msg Rand) (A : MuAdv U N Seed Msg Rand) (j : Fin 3)
    (d : FinDist N) (ks : List (WKey U)) (test : _ → Nat) :
    let X := table d Pi.defNode ks
    let view := fun x y => udView Pi P f w z r A j x (realReply Pi P j y)
    expNat X (fun x => test (view x x)) * totalW X =
      expNat (dProd X X) (fun p => test (view p.1 p.2)) := by
  intro X view
  rw [expNat_prod]
  exact separate_tables d Pi.defNode ks _ (ud_separate Pi P f w z r A j test)

def stepped (P : Seed) (v : UserCoins N) : Fin 3 → UserCoins N
  | ⟨0,_⟩ => ucHop1Real Pi P v
  | ⟨1,_⟩ => ucHop2Real Pi P v
  | ⟨2,_⟩ => ucHop3Real Pi P v

theorem observed_step (P : Fin U → Seed) (v : Fin U → UserCoins N)
    (r : PrfMsgOracle U Msg Rand) (A : MuAdv U N Seed Msg Rand) (j : Fin 3) :
    observed Pi P (fun u => stepped Pi (P u) (v u) j) (j.val+1) r A = observed Pi P v j.val r A := by
  let w := fun u => stepped Pi (P u) (v u) j
  have per (u : Fin U) :
      buildHtRoot2 Pi (P u) (forsLeafHashesOf Pi (P u) (w u).forsSk) (w u) (j.val+1) =
        buildHtRoot2 Pi (P u) (forsLeafHashesOf Pi (P u) (v u).forsSk) (v u) j.val ∧
      (∀ s m, signHybrid Pi (P u) (w u) (j.val+1) s m = signHybrid Pi (P u) (v u) j.val s m) ∧
      (∀ Q m sig, BadColForUser Pi (P u) (w u) (j.val+1) Q m sig ↔
                  BadColForUser Pi (P u) (v u) j.val Q m sig) := by
    rcases j with ⟨j,hj⟩; have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases this with rfl | rfl | rfl
    · have h := hybridTree_hop1_real Pi (P u) (v u)
      exact ⟨h.1,h.2.1,badCol_hop1_real Pi (P u) (v u)⟩
    · have h := hybridTree_hop2_real Pi (P u) (v u)
      exact ⟨h.1,h.2.1,badCol_hop2_real Pi (P u) (v u)⟩
    · have h := hybridTree_hop3_real Pi (P u) (v u)
      exact ⟨h.1,h.2.1,badCol_hop3_real Pi (P u) (v u)⟩
  have vk : vkHybrid Pi P w (j.val+1) = vkHybrid Pi P v j.val :=
    funext (fun u => Prod.ext rfl (per u).1)
  have ex : execG2t Pi P w r (j.val+1) A = execG2t Pi P v r j.val A := by
    unfold execG2t; rw [vk]
    apply runOracle_congr; intro ⟨s,tr⟩ ⟨u,m⟩
    dsimp only [logOracle]; rw [(per u).2.1]
  change observed Pi P w _ _ _ = _
  unfold observed; rw [ex,vk]; dsimp only [MuBadColAt]
  exact Prod.ext rfl (Prod.ext rfl (propext ((per _).2.2 _ _ _)))

/-- Canonical pre-hop coins carry no later-layer data. Extra entries are
copies only to fill the type; they have no effect below the given hop. -/
def beforeCoins (P : Fin U → Seed) (f : Fin U → Leaves N) (w z : WotsCoinGrid U N)
    (j : Fin 3) (x : StepTab U N) := fun u =>
  udCoins f w z x (realReply Pi P j x) u j

theorem ud_views_equal (P : Fin U → Seed) (f : Fin U → Leaves N) (w z : WotsCoinGrid U N)
    (r : PrfMsgOracle U Msg Rand) (A : MuAdv U N Seed Msg Rand) (j : Fin 3)
    (d : FinDist N) (ks : List (WKey U)) :
    let X := table d Pi.defNode ks
    DistEq (dMap X (fun x => observed Pi P (beforeCoins Pi P f w z j x) j.val r A))
      (dMap (dProd X X) (fun p => udView Pi P f w z r A j p.1 (realReply Pi P j p.2))) := by
  classical
  intro X E
  have eq (x : StepTab U N) : observed Pi P (beforeCoins Pi P f w z j x) j.val r A =
      udView Pi P f w z r A j x (realReply Pi P j x) := by
    rw [← observed_step Pi P _ r A j]
    rcases j with ⟨j,hj⟩; have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases this with rfl | rfl | rfl <;> rfl
  let test := fun v => if E v then 1 else 0
  have h := ud_resampling Pi P f w z r A j d ks test
  unfold ProbEq; rw [mass_map,mass_map,totalW_map,totalW_map,totalW_prod,← Nat.mul_assoc]
  apply congrArg (· * totalW X)
  rw [← exp_indicator,← exp_indicator]; simp only [eq]; exact h

/-- oPRE data supplied by the reduction contains no FORS secrets. -/
def publicWots (d : N) (w a b c : WotsCoinGrid U N) (u : Fin U) : UserCoins N :=
  ⟨fun _ _ _ => d,w u,a u,b u,c u⟩

theorem opre_redact (P : Fin U → Seed) (v : Fin U → UserCoins N)
    (images openAt : Fin U → Leaves N) (r : PrfMsgOracle U Msg Rand) (A : MuAdv U N Seed Msg Rand) :
    let pub := publicWots Pi.defNode (fun u => (v u).wotsSk) (fun u => (v u).z1)
      (fun u => (v u).z2) (fun u => (v u).z3)
    B_opre_run Pi P images pub openAt r A = B_opre_run Pi P images v openAt r A := by
  intro pub
  have g (u : Fin U) := lower_congr Pi (P u) (images u) (pub u) (v u) 3
    (fun _ _ _ _ _ => rfl)
  have hv : (fun u => (P u,buildHtRoot2 Pi (P u) (images u) (pub u) 3)) =
      fun u => (P u,buildHtRoot2 Pi (P u) (images u) (v u) 3) :=
    funext (fun u => Prod.ext rfl (g u).1)
  unfold B_opre_run; rw [hv]
  apply runOracle_congr; intro ⟨s,tr⟩ ⟨u,m⟩
  dsimp only [B_opre_oracle,signHybridViaOpreOracle]
  have e := (g u).2 (Pi.hMsg (P u) (r s (u,m)) m).1
  have cut (l : Fin 3) := (e.2 l).2.2.2
  simp only [cut,e.1]

/-- Instrument a signing oracle with its complete query/answer trace.
Projection back to the original reduction leaves its state and output intact. -/
def record {L Q R : Type} (O : Nat × L → Q → (Nat × L) × R)
    (st : (Nat × L) × List (Q × R)) (req : Q) :=
  let z := O st.1 req
  ((z.1,(req,z.2)::st.2),z.2)

theorem trace_projection {L Q R Out : Type} (O : Nat × L → Q → (Nat × L) × R)
    (resp : Nat → Q → R)
    (ok : ∀ s l q, (O (s,l) q).1.1 = s+1 ∧ (O (s,l) q).2 = resp s q)
    (A : OracleStrat Q R Out) (s : Nat) (l : L) (tr : List (Q × R)) :
    let full := runOracle (record O) ((s,l),tr) A
    (full.1.1, full.2) = runOracle O (s,l) A ∧
      ((full.1.1.1,full.1.2),full.2) = runOracle (logOracle resp) (s,tr) A := by
  induction A generalizing s l tr with
  | done => exact ⟨rfl,rfl⟩
  | ask q k ih =>
    have h := ok s l q
    obtain ⟨⟨n,l'⟩,a,ho⟩ : ∃ p a, O (s,l) q = (p,a) := ⟨_,_,rfl⟩
    rw [ho] at h
    obtain ⟨rfl,rfl⟩ := (show n = s+1 ∧ a = resp s q from h)
    simp only [runOracle,record,logOracle,ho]
    exact ih _ _ _ _

/-- Instrumented terminal views. The simulations maintain their own
opening and digest logs. Drop those private logs when comparing views. -/
def terminalFrames (P : Fin U → Seed) (v : Fin U → UserCoins N) (r : PrfMsgOracle U Msg Rand)
    (A : MuAdv U N Seed Msg Rand) :=
  let y := fun u => forsLeafHashesOf Pi (P u) (v u).forsSk
  let w := publicWots Pi.defNode (fun u => (v u).wotsSk) (fun u => (v u).z1)
    (fun u => (v u).z2) (fun u => (v u).z3)
  let vk := fun u => (P u,buildHtRoot2 Pi (P u) (y u) (w u) 3)
  let o := runOracle (record (B_opre_oracle Pi P y w (fun u => (v u).forsSk) r)) ((0,[]),[]) (A vk)
  let i := runOracle (record (B_itsr_oracle Pi P v r)) ((0,[]),[]) (A (vkHybrid Pi P v 3))
  let p := B_pre_exec Pi P (fun u => (v u).forsSk) (realSmPreChal Pi P v) (realSmPreW0Zero Pi P v) r A
  (vk, ((i.1.1.1,i.1.2),i.2), ((o.1.1.1,o.1.2),o.2), p)

theorem terminal_eq (P : Fin U → Seed) (v : Fin U → UserCoins N) (r : PrfMsgOracle U Msg Rand)
    (A : MuAdv U N Seed Msg Rand) :
    let ex := execG2t Pi P v r 3 A
    terminalFrames Pi P v r A = (vkHybrid Pi P v 3, ex, ex, ex) := by
  intro ex
  let y := fun u => forsLeafHashesOf Pi (P u) (v u).forsSk
  let w := publicWots Pi.defNode (fun u => (v u).wotsSk) (fun u => (v u).z1)
    (fun u => (v u).z2) (fun u => (v u).z3)
  let resp := fun s (q : Fin U × Msg) => signHybrid Pi (P q.1) (v q.1) 3 (r s q) q.2
  have g (u : Fin U) := lower_congr Pi (P u) (y u) (w u) (v u) 3 (fun _ _ _ _ _ => rfl)
  have hv : (fun u => (P u,buildHtRoot2 Pi (P u) (y u) (w u) 3)) = vkHybrid Pi P v 3 :=
    funext (fun u => Prod.ext rfl (g u).1)
  have ho := trace_projection (B_opre_oracle Pi P y w (fun u => (v u).forsSk) r) resp
    (by
      intro s l q; rcases q with ⟨u,m⟩
      refine ⟨rfl,?_⟩
      have e := (g u).2 (Pi.hMsg (P u) (r s (u,m)) m).1
      have hc (k : Fin 3) := (e.2 k).2.2.2
      dsimp only [B_opre_oracle,signHybridViaOpreOracle,resp,signHybrid]
      simp only [e.1,hc]; rfl)
    (A (vkHybrid Pi P v 3)) 0 [] []
  have hi := trace_projection (B_itsr_oracle Pi P v r) resp
    (fun _ _ q => by cases q; exact ⟨rfl,rfl⟩) (A (vkHybrid Pi P v 3)) 0 [] []
  unfold terminalFrames
  dsimp only [w,y] at hv
  dsimp only; rw [hv]
  exact Prod.ext rfl (Prod.ext hi.2 (Prod.ext ho.2 (B_pre_exec_eq_G3 Pi P v r A)))

def prfSFrame (P : Fin U → Seed) (opt : Nat → Opt) (F : PrfSOracle U N Seed)
    (z1 z2 z3 : WotsCoinGrid U N) (A : MuAdv U N Seed Msg Rand) :=
  let v := fun u => UserCoins.mk (F.forsSk u) (F.wotsSk u) (z1 u) (z2 u) (z3 u)
  (vkHybrid Pi P v 0,execG2t Pi P v (fun s q => Pi.prfMsg (F.skPrf q.1) (opt s) q.2) 0 A)

def coupledFrames (tp : MuTape U N Seed Msg Opt Rand) (A : MuAdv U N Seed Msg Rand) :=
  let f := fun F => prfSFrame Pi tp.P tp.opt F (fun u => (tp.uc u).z1)
    (fun u => (tp.uc u).z2) (fun u => (tp.uc u).z3) A
  let r := idealPrfMsgOracle tp
  let p1 := B_tcr_phase1 Pi.defNode (cutPointOf Pi) (realSmTcrOracle Pi tp.P) tp.uc
  (f (realPrfSOracle Pi tp),f (idealPrfSOracle tp),
    B_prfMsg_exec Pi A tp (realPrfMsgOracle Pi tp),B_prfMsg_exec Pi A tp r,
    (p1.roots,B_tcr_phase2_exec Pi.hMsg A tp.P p1 tp.uc r),
    (fun j : Fin 3 => (observed Pi tp.P (fun u => stepped Pi (tp.P u) (tp.uc u) j) (j.val+1) r A,
                        observed Pi tp.P tp.uc (j.val+1) r A)),
    terminalFrames Pi tp.P tp.uc r A)

def gameFrames (tp : MuTape U N Seed Msg Opt Rand) (A : MuAdv U N Seed Msg Rand) :=
  let r := idealPrfMsgOracle tp
  let g0 := fun u => (tp.P u,keyGenTopG0 Pi (tp.P u) (Pi.prfWots (tp.skSeed u)))
  let g1 := execG1 Pi tp A
  let g2 := execG2t Pi tp.P tp.uc r 0 A
  let g3 := execG2t Pi tp.P tp.uc r 3 A
  ((g0,execG0Lazy Pi tp A),(vkHybrid Pi tp.P tp.uc 0,g1),g1,g2,
    ((fun u => (vkHybrid Pi tp.P tp.uc 0 u).2),g2),
    (fun j : Fin 3 => (observed Pi tp.P tp.uc j.val r A,observed Pi tp.P tp.uc (j.val+1) r A)),
    (vkHybrid Pi tp.P tp.uc 3,g3,g3,g3))

/-- Joint view law on the coupling. Includes arbitrary independent private
coins of the interactive strategy. Use `ud_views_equal` to implement the
three real UD marginals with a separate private challenger grid. -/
theorem joint_frame_law (D : MuCoinDists U N Seed Msg Opt Rand)
    (coins : FinDist (MuAdv U N Seed Msg Rand)) :
    let d := dProd coins (prodTapeDist D)
    dMap d (fun x => coupledFrames Pi x.2 x.1) = dMap d (fun x => gameFrames Pi x.2 x.1) := by
  intro d; congr 1; funext ⟨A,tp⟩
  have hv : (fun u => (tp.P u,keyGenTopG0 Pi (tp.P u) (Pi.prfWots (tp.skSeed u)))) =
      vkHybrid Pi tp.P (prfSCoins Pi tp) 0 := by
    funext u; exact Prod.ext rfl (keyGenTopG0_eq_full Pi (tp.P u) (prfSCoins Pi tp u))
  have root := funext (B_tcr_phase1_root_eq Pi tp.P tp.uc)
  dsimp only [coupledFrames,gameFrames]
  rw [terminal_eq,B_tcr_phase2_eq_G2,root,runOracle_g0_lazy_eq_full,hv]
  simp only [observed_step]; rfl
end Views
end SlincsV2Prob

#print axioms SlincsV2Prob.separate_tables
#print axioms SlincsV2Prob.lower_congr
#print axioms SlincsV2Prob.observed_congr
#print axioms SlincsV2Prob.ud_separate
#print axioms SlincsV2Prob.ud_resampling
#print axioms SlincsV2Prob.ud_views_equal
#print axioms SlincsV2Prob.opre_redact
#print axioms SlincsV2Prob.trace_projection
#print axioms SlincsV2Prob.terminal_eq
#print axioms SlincsV2Prob.joint_frame_law
