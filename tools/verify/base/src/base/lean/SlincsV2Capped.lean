import SlincsV2Targets
import SlincsV2Registration

/-! Capped games on the byte sampler. Sampling an independent strategy
is part of the experiment. In particular the absolute values are taken
*after* averaging over strategy coins. Exact probabilities are represented
by integer numerators with two denominators (all runs, good runs). -/
namespace SlincsV2Prob.Capped
open SlincsV2EndToEnd Sample

inductive Cap where | one | two

def bad {U : Nat} : Cap → (Fin U → Seed) → Prop
  | .one => BadSeed1
  | .two => BadSeed2

def numerator (U : Nat) : Cap → Nat
  | .one => U*(U-1)
  | .two => U*(U-1)*(U-2)

def denominator : Cap → Nat
  | .one => 2 * 2^256
  | .two => 6 * 2^256 * 2^256

theorem setup (U : Nat) (cap : Cap) :
    mass (vec U) (bad cap) * denominator cap ≤ numerator U cap * totalW (vec U) := by
  have wt : totalW (vec U) = (256^32)^U := by rw [vec,totalW_map,totalW_unifVec]
  rw [wt,Nat.mul_comm (mass _ _)]
  cases cap with
  | one => rw [bad,(vec_collisions U).1]; exact badSeed_pair_bound (256^32) U
  | two => rw [bad,(vec_collisions U).2]; exact badSeed_triple_bound (256^32) U

theorem room {U : Nat} (hu : U ≤ 10^15) (cap : Cap) : numerator U cap < denominator cap := by
  have h2 : U*(U-1) ≤ 10^15 * 10^15 := Nat.mul_le_mul hu (by omega)
  cases cap with
  | one => exact Nat.lt_of_le_of_lt h2 (by decide)
  | two => exact Nat.lt_of_le_of_lt (Nat.mul_le_mul h2 (show U-2 ≤ 10^15 by omega)) (by decide)

abbrev ByteAdv (U : Nat) (M : Type) := (Fin U → List UInt8) →
  OracleStrat (Fin U × M) (List UInt8) (Fin U × M × List UInt8)

/-- The two supply limits are part of the strategy type. -/
structure Player (U : Nat) (M : Type) (n per : Nat) where
  play : ByteAdv U M
  legal : ∀ vk, Budget n (fun _ => per) (play vk)

structure Alphabet (M : Type) where
  msgs : List M
  full : ∀ m, m ∈ msgs

variable {M : Type} {U n per : Nat}
abbrev Tape (U : Nat) (M : Type) := MuTape U Node Seed M Seed Seed
abbrev Grid (U : Nat) := StepTab U Node
abbrev Trial (U : Nat) (M : Type) (n per : Nat) := Player U M n per × Tape U M × Grid U
abbrev Event (U : Nat) (M : Type) (n per : Nat) := Trial U M n per → Prop

def blank : Sig128 Node Seed := ⟨bytesZero 32,fun _ => bytesZero 16,fun _ => [],
  fun _ _ => bytesZero 16,fun _ => []⟩

def lift (a : Player U M n per) : Adv U M := fun vk =>
  liftByteStrat concreteEncSig concreteDecSig blank (a.play (fun u => concreteEncVK (vk u)))

theorem lift_legal (a : Player U M n per) (vk : Fin U → Seed × Node) :
    Budget n (fun _ => per) (lift a vk) := by
  have gen (s : OracleStrat (Fin U × M) (List UInt8) (Fin U × M × List UInt8))
      (q : Nat) (rem : Fin U → Nat) (h : Budget q rem s) :
      Budget q rem (liftByteStrat concreteEncSig concreteDecSig blank s) := by
    induction s generalizing q rem with
    | done o => rcases o with ⟨_,_,_⟩; cases q <;> exact True.intro
    | ask req k ih =>
      cases q with
      | zero => exact False.elim h
      | succ q => exact ⟨h.1,fun s => ih (concreteEncSig s) q _ (h.2 _)⟩
  exact gen _ _ _ (a.legal _)

theorem budget_log {Ans Out : Type} (s : OracleStrat (Fin U × M) Ans Out)
    (q : Nat) (rem : Fin U → Nat) (h : Budget q rem s) (resp : Nat → Fin U × M → Ans)
    (t : Nat) (tr : List ((Fin U × M) × Ans)) :
    let log := (runOracle (logOracle resp) (t,tr) s).1.2
    log.length ≤ tr.length + q ∧ ∀ u, (userHistory log u).length ≤ (userHistory tr u).length + rem u := by
  induction s generalizing q t tr rem with
  | done => exact ⟨Nat.le_add_right _ _,fun _ => Nat.le_add_right _ _⟩
  | ask req k ih =>
    cases q with
    | zero => exact False.elim h
    | succ q =>
      have e := ih (resp t req) q _ (h.2 _) (t+1) ((req,resp t req)::tr)
      refine ⟨Nat.le_trans e.1 ?_,fun u => Nat.le_trans (e.2 u) ?_⟩
      · simp only [List.length_cons]; omega
      · have := h.1
        by_cases hu : u = req.1
        · subst u; simp [userHistory,put]; omega
        · simp [userHistory,put,hu,Ne.symm hu]

variable (Pi : Prim M)

theorem run_budget (a : Player U M n per) (tp : Tape U M) (t : Nat) :
    let log := (execG2t Pi tp.P tp.uc (idealPrfMsgOracle tp) t (lift a)).1.2
    log.length ≤ n ∧ ∀ u, (userHistory log u).length ≤ per := by
  let r := fun s (q : Fin U × M) => signHybrid Pi (tp.P q.1) (tp.uc q.1) t (idealPrfMsgOracle tp s q) q.2
  have h := budget_log _ _ _ (lift_legal a (vkHybrid Pi tp.P tp.uc t)) r 0 []
  simp only [List.length_nil,Nat.zero_add,show ∀ u : Fin U,
     userHistory ([] : List ((Fin U × M) × Sig128 Node Seed)) u = [] from fun _ => rfl] at h
  exact h

theorem opening_budget (a : Player U M n per) (tp : Tape U M) :
    let v := tp.uc; let r := idealPrfMsgOracle tp
    let images := fun u => forsLeafHashesOf Pi (tp.P u) (v u).forsSk
    (B_opre_run Pi tp.P images v (fun u => (v u).forsSk) r (lift a)).1.2.length ≤ 16*n ∧
    (B_itsr_run Pi tp.P v r (lift a)).1.2.length ≤ n := by
  dsimp only; rw [B_opre_openings_eq,B_itsr_queries_eq]
  have h := (run_budget Pi a tp 3).1
  exact ⟨Nat.mul_le_mul_left _ h,h⟩

def byteWin : Event U M n per := fun (a,tp,_) => winExpG0Bytes Pi a.play (tp.skSeed,tp.P,tp.opt)

def prfS (real : Bool) : Event U M n per := fun (a,tp,_) =>
  B_prfS Pi (lift a) tp (if real then realPrfSOracle Pi tp else idealPrfSOracle tp)

def prfM (real : Bool) : Event U M n per := fun (a,tp,_) =>
  B_prfMsg Pi (lift a) tp (if real then realPrfMsgOracle Pi tp else idealPrfMsgOracle tp)

theorem byte_sound (z : Trial U M n per) : byteWin Pi z → prfS Pi true z := by
  rcases z with ⟨a,tp,h⟩
  change _ → B_prfS Pi (lift a) tp (realPrfSOracle Pi tp)
  rw [B_prfS_real_iff_G0]
  let vk := fun i => (tp.P i,keyGenTopG0 Pi (tp.P i) (Pi.prfWots (tp.skSeed i)))
  let resp := fun s (q : Fin U × M) => signLazyG0 Pi (tp.P q.1) (Pi.prfFors (tp.skSeed q.1))
    (Pi.prfWots (tp.skSeed q.1)) (Pi.prfMsg (Pi.prfSkPrf (tp.skSeed q.1) (tp.P q.1)) (tp.opt s) q.2) q.2
  let b := execG0Bytes Pi concreteEncVK concreteEncSig tp a.play
  let e := execG0Lazy Pi tp (lift a)
  have hrun : b.1.2 = e.1.2.map (fun p => (p.1,concreteEncSig p.2)) ∧ b.2.1 = e.2.1 ∧
      b.2.2.1 = e.2.2.1 ∧ (concreteDecSig b.2.2.2).getD blank = e.2.2.2 :=
    runOracle_liftByteStrat concreteEncSig concreteDecSig blank resp 0 [] (a.play (fun i => concreteEncVK (vk i)))
  change (verifyBytes Pi concreteDecVK concreteDecSig (concreteEncVK (vk b.2.1)) b.2.2.1 b.2.2.2 ∧
    ∀ q ∈ userHistory b.1.2 b.2.1, ¬(q.1 = b.2.2.1 ∧ q.2 = b.2.2.2)) → MuSufWin Pi vk e
  rw [hrun.1,hrun.2.1,hrun.2.2.1]
  rintro ⟨hv,hf⟩
  have hfr : ∀ q ∈ userHistory e.1.2 e.2.1, ¬(q.1 = e.2.2.1 ∧ concreteEncSig q.2 = b.2.2.2) := by
    intro q hq
    exact hf (q.1,concreteEncSig q.2) ((mem_userHistory_iff _ _ _ _).mpr
      (List.mem_map_of_mem ((mem_userHistory_iff _ _ _ _).mp hq)))
  obtain ⟨s,hd,hs⟩ := byte_forgery_implies_spec_forgery Pi _ _ _ _ concrete_vk_rt concrete_sig_canon
    vk e.1.2 e.2.1 e.2.2.1 b.2.2.2 hv hfr
  have hsig : s = e.2.2.2 := by rw [← hrun.2.2.2,hd]; rfl
  rw [hsig] at hs; exact hs

/-- One *additional* grid, independent even of the strategy, supplies
private UD preimages (and the first-step PRE preimages in its game). -/
def runs [DecidableEq M] (ms : Alphabet M) (coins : FinDist (Player U M n per)) : FinDist (Trial U M n per) :=
  dProd coins (dProd (prodTapeDist (sampler U n ms.msgs)) (grid U))

def tab (v : WotsCoinGrid U Node) : Grid U := fun (u,l,tr,lf,c) => v u l tr lf c

def pick (tp : Tape U M) : Fin 3 → Grid U
  | ⟨0,_⟩ => tab (fun i => (tp.uc i).wotsSk)
  | ⟨1,_⟩ => tab (fun i => (tp.uc i).z1)
  | ⟨2,_⟩ => tab (fun i => (tp.uc i).z2)

def after (tp : Tape U M) : Fin 3 → Grid U
  | ⟨0,_⟩ => tab (fun i => (tp.uc i).z1)
  | ⟨1,_⟩ => tab (fun i => (tp.uc i).z2)
  | ⟨2,_⟩ => tab (fun i => (tp.uc i).z3)

def set (tp : Tape U M) (j : Fin 3) (x : Grid U) : Tape U M :=
  { tp with uc := fun i => match j with
    | ⟨0,_⟩ => { tp.uc i with wotsSk := atGrid x i }
    | ⟨1,_⟩ => { tp.uc i with z1 := atGrid x i }
    | ⟨2,_⟩ => { tp.uc i with z2 := atGrid x i } }

section Splitting
variable {B C : Type}

def Splits (j : Fin 3) (d : FinDist B) (toTape : B → Tape U M) :=
  ∀ F : Tape U M → Grid U → Nat, (∀ tp, Separate (fun x y => F (set tp j x) y)) →
    expNat d (fun t => expNat (grid U) (F (toTape t))) =
    expNat d (fun t => expNat (grid U) (fun _ => F (toTape t) (pick (toTape t) j)))

theorem splits_tail (j : Fin 3) (d : FinDist B) (e : FinDist C) (toTape : B × C → Tape U M)
    (h : ∀ b, Splits j e (fun c => toTape (b,c))) : Splits j (dProd d e) toTape := by
  intro F sep; rw [expNat_prod,expNat_prod]; exact expNat_congr _ _ _ (fun b => h b F sep)

theorem splits_here (j : Fin 3) (e : FinDist C) (toTape : WotsCoinGrid U Node × C → Tape U M)
    (w : ∀ c x, pick (toTape (atGrid x,c)) j = x)
    (v : ∀ c x, set (toTape (atGrid (fun _ => bytesZero 16),c)) j x = toTape (atGrid x,c)) :
    Splits j (dProd (dMap (grid U) atGrid) e) toTape := by
  intro F sep
  simp only [expNat_prod,expNat_map,w]
  rw [expNat_comm (grid U) e (fun x c => expNat (grid U) (F (toTape (atGrid x,c)))),
      expNat_comm (grid U) e (fun x c => expNat (grid U) (fun _ => F (toTape (atGrid x,c)) x))]
  apply expNat_congr; intro c
  have hs := sep (toTape (atGrid (fun _ => bytesZero 16),c))
  simp only [v] at hs
  simp only [expNat_const,expNat_mul_const_left]
  rw [Nat.mul_comm]
  exact (separate_tables (bytes 16) (bytesZero 16) (lanes (wPairs U)) _ hs).symm

theorem splits_tape [DecidableEq M] (ms : Alphabet M) (j : Fin 3) (U n : Nat) :
    Splits j (prodTapeDist (sampler U n ms.msgs)) id := by
  suffices h : Splits j (prodTapeRaw (sampler U n ms.msgs)) unpackRaw by
    intro F sep; rw [prodTapeDist,expNat_map,expNat_map]; exact h F sep
  unfold prodTapeRaw
  apply splits_tail; intro sk; apply splits_tail; intro P; apply splits_tail; intro pr
  apply splits_tail; intro f
  rcases j with ⟨j,hj⟩; have : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases this with rfl | rfl | rfl
  · apply splits_here <;> intros <;> rfl
  · apply splits_tail; intro x; apply splits_here <;> intros <;> rfl
  · apply splits_tail; intro x; apply splits_tail; intro y; apply splits_here <;> intros <;> rfl

theorem split_event [DecidableEq M] (ms : Alphabet M) (coins : FinDist (Player U M n per))
    (j : Fin 3) (E : Event U M n per)
    (h : ∀ a tp, Separate (fun x y => @ite Nat (E (a,set tp j x,y)) (Classical.propDecidable _) 1 0)) :
    mass (runs ms coins) E = mass (runs ms coins) (fun z => E (z.1,z.2.1,pick z.2.1 j)) := by
  classical
  rw [← exp_indicator,← exp_indicator,runs,expNat_prod,expNat_prod]
  apply expNat_congr; intro a; rw [expNat_prod,expNat_prod]
  exact splits_tape ms j U n (fun tp y => if E (a,tp,y) then 1 else 0) (h a)
end Splitting

def good (cap : Cap) : Event U M n per := fun z => ¬ bad cap z.2.1.P

def guarded (cap : Cap) (E : Event U M n per) : Event U M n per := fun z => good cap z ∧ E z

def clean (t : Nat) : Event U M n per := fun (a,tp,_) =>
  let v := observed Pi tp.P tp.uc t (idealPrfMsgOracle tp) (lift a)
  MuSufWin Pi v.1 v.2.1 ∧ ¬ v.2.2

def ud (j : Fin 3) (real : Bool) : Event U M n per := fun (a,tp,y) =>
  let ans := if real then realReply Pi tp.P j y else after tp j
  let v := udView Pi tp.P (fun u => (tp.uc u).forsSk) (fun u => (tp.uc u).wotsSk)
    (fun u => (tp.uc u).z1) (idealPrfMsgOracle tp) (lift a) j (pick tp j) ans
  MuSufWin Pi v.1 v.2.1 ∧ ¬ v.2.2

/-- The coupling uses dummy copies of the last relevant grid in future
positions. These copies have no observable effect. -/
theorem ud_ideal (j : Fin 3) (z : Trial U M n per) :
    ud Pi j false z ↔ clean Pi (j.val+1) z := by
  rcases z with ⟨a,tp,y⟩
  have e : udView Pi tp.P (fun u => (tp.uc u).forsSk) (fun u => (tp.uc u).wotsSk)
      (fun u => (tp.uc u).z1) (idealPrfMsgOracle tp) (lift a) j (pick tp j) (after tp j) =
      observed Pi tp.P tp.uc (j.val+1) (idealPrfMsgOracle tp) (lift a) := by
    apply observed_congr
    · intro u; rcases j with ⟨j,hj⟩; have : j=0 ∨ j=1 ∨ j=2 := by omega
      rcases this with rfl|rfl|rfl <;> rfl
    intro u l tr lf c s
    rcases j with ⟨j,hj⟩; have : j=0 ∨ j=1 ∨ j=2 := by omega
    rcases this with rfl|rfl|rfl
    · exact hybridChainVal_t1_eq _ _ _ _ _ _ _ _ _
    · exact hybridChainVal_t2_eq _ _ _ _ _ _ _ _
    · rfl
  simp only [ud,clean,Bool.false_eq_true,↓reduceIte,e]

theorem ud_diag (j : Fin 3) (a : Player U M n per) (tp : Tape U M) (y : Grid U) :
    ud Pi j true (a,tp,pick tp j) ↔ clean Pi j.val (a,tp,y) := by
  have e : udView Pi tp.P (fun u => (tp.uc u).forsSk) (fun u => (tp.uc u).wotsSk)
      (fun u => (tp.uc u).z1) (idealPrfMsgOracle tp) (lift a) j (pick tp j)
        (realReply Pi tp.P j (pick tp j)) = observed Pi tp.P tp.uc j.val (idealPrfMsgOracle tp) (lift a) := by
    rw [← observed_step Pi tp.P tp.uc _ _ j]
    apply observed_congr
    · intro u; rcases j with ⟨j,hj⟩; have : j=0 ∨ j=1 ∨ j=2 := by omega
      rcases this with rfl|rfl|rfl <;> rfl
    intro u l tr lf c s
    rcases j with ⟨j,hj⟩; have : j=0 ∨ j=1 ∨ j=2 := by omega
    rcases this with rfl|rfl|rfl
    · exact hybridChainVal_t1_eq _ _ _ _ _ _ _ _ _
    · exact hybridChainVal_t2_eq _ _ _ _ _ _ _ _
    · rfl
  simp only [ud,clean,↓reduceIte,e]

/-- Capped UD with truly independent real challenges. -/
theorem ud_mass [DecidableEq M] (ms : Alphabet M) (coins : FinDist (Player U M n per))
    (cap : Cap) (j : Fin 3) :
    mass (runs ms coins) (guarded cap (ud Pi j true)) =
      mass (runs ms coins) (guarded cap (clean Pi j.val)) := by
  classical
  rw [split_event ms coins j]
  · apply mass_congr; intro z
    exact and_congr_right (fun _ => ud_diag Pi j z.1 z.2.1 z.2.2)
  intro a tp
  have h := ud_separate Pi tp.P (fun u => (tp.uc u).forsSk) (fun u => (tp.uc u).wotsSk)
    (fun u => (tp.uc u).z1) (idealPrfMsgOracle tp) (lift a) j
    (fun v => @ite Nat (¬ bad cap tp.P ∧ MuSufWin Pi v.1 v.2.1 ∧ ¬ v.2.2) (Classical.propDecidable _) 1 0)
  rcases j with ⟨j,hj⟩; have : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases this with rfl|rfl|rfl <;> exact h

def tcr : Event U M n per := fun (a,tp,_) =>
  Ledger.blindWin Pi (lift a) (fun _ => False)
    (((fun u => (tp.uc u).forsSk),(fun u => (tp.uc u).wotsSk),tp.opt,tp.randRF),tp.P)

theorem col_or_clean (z : Trial U M n per) : prfM Pi false z → tcr Pi z ∨ clean Pi 0 z := by
  rcases z with ⟨a,tp,x⟩; intro hw
  let r := idealPrfMsgOracle tp
  let e := execG2t Pi tp.P tp.uc r 0 (lift a)
  by_cases h : MuBadColAt Pi tp.P tp.uc 0 e
  · left
    dsimp only [tcr]; rw [Ledger.blindWin_iff]
    let w := fun i => (tp.uc i).wotsSk
    let v := g3Coins (fun i => (tp.uc i).forsSk) w w w w
    have he := hybrid_exec_congr Pi tp.P tp.uc v r 0 (lift a) (fun _ => rfl)
      (fun _ _ _ _ _ _ _ => hybridChainVal_t0_eq _ _ _ _ _ _ _ _ _ _)
    have hb := (he.2.2 _ _ _ _).mp h
    have eq := B_tcr_phase2_eq_G2 Pi (lift a) tp.P v r
    have hx : B_tcr_phase2_exec Pi.hMsg (lift a) tp.P
          (B_tcr_phase1 Pi.defNode (cutPointOf Pi) (realSmTcrOracle Pi tp.P) v) v r = e :=
      eq.trans he.2.1.symm
    let q := B_tcr_phase2_exec Pi.hMsg (lift a) tp.P
          (B_tcr_phase1 Pi.defNode (cutPointOf Pi) (realSmTcrOracle Pi tp.P) v) v r
    have hh : MuBadColAt Pi tp.P v 0 q := by rw [show q = e from hx];exact hb
    exact ⟨id,hh,Ledger.B_tcr_index_sound Pi tp.P v q.2.1 q.2.2.1 q.2.2.2 _ hh⟩
  · exact Or.inr ⟨hw,h⟩

def itsr : Event U M n per := fun (a,tp,_) =>
  let e := B_itsr_run Pi tp.P tp.uc (idealPrfMsgOracle tp) (lift a)
  GameItsr1StageWin Pi tp.P e.1.2 e.2.1 e.2.2.2.rand e.2.2.1

def opre : Event U M n per := fun (a,tp,_) =>
  let v := tp.uc
  let images := fun i => forsLeafHashesOf Pi (tp.P i) (v i).forsSk
  let pub := publicWots Pi.defNode (fun u => (v u).wotsSk) (fun u => (v u).z1)
    (fun u => (v u).z2) (fun u => (v u).z3)
  let e := B_opre_run Pi tp.P images pub (fun u => (v u).forsSk) (idealPrfMsgOracle tp) (lift a)
  Target.oWin Pi tp.P images e.1.2 e.2

def pre : Event U M n per := fun (a,tp,y) =>
  let f := fun u => (tp.uc u).forsSk
  let o := Target.offer Pi tp.P f (after tp 0) (after tp 1) (after tp 2) (pick tp 0) y
  let e := Target.preFrame Pi tp.P f (idealPrfMsgOracle tp) (lift a) o
  Target.wWin Pi tp.P e.1 e.2.2

def preDiag : Event U M n per := fun (a,tp,_) => pre Pi (a,tp,pick tp 0)

theorem pre_mass [DecidableEq M] (ms : Alphabet M) (coins : FinDist (Player U M n per)) (cap : Cap) :
    mass (runs ms coins) (guarded cap (pre Pi)) = mass (runs ms coins) (guarded cap (preDiag Pi)) := by
  classical
  rw [split_event ms coins (0 : Fin 3) (guarded cap (pre Pi))]
  · apply mass_congr; intro ⟨a,tp,y⟩; simp only [guarded,good,preDiag]
  intro a tp
  exact Target.preSeparate Pi tp.P (fun i => (tp.uc i).forsSk) (idealPrfMsgOracle tp) (lift a)
    (after tp 0) (after tp 1) (after tp 2)
    (fun e => @ite Nat (¬ bad cap tp.P ∧ Target.wWin Pi tp.P e.1 e.2.2) (Classical.propDecidable _) 1 0)

theorem terminal (z : Trial U M n per) : clean Pi 3 z → itsr Pi z ∨ opre Pi z ∨ preDiag Pi z := by
  rcases z with ⟨a,tp,y⟩; rintro ⟨hw,hc⟩
  let r := idealPrfMsgOracle tp
  let f := fun i => (tp.uc i).forsSk
  let e := execG2t Pi tp.P tp.uc r 3 (lift a)
  rcases mu_g3_pointwise_exhaustion Pi tp.P tp.uc r (lift a) hw with h|h|h|h
  · exact absurd h hc
  · right; right
    have he := Target.diagonal Pi tp.P f r (lift a) (pick tp 0) (after tp 0) (after tp 1) (after tp 2)
    dsimp only [preDiag,pre]; dsimp only [f,r] at he; rw [he]
    exact Target.wWin_of_concrete Pi tp.P tp.uc e.2 h
  · right; left
    have he := opre_redact Pi tp.P tp.uc (fun i => forsLeafHashesOf Pi (tp.P i) (f i)) f r (lift a)
    dsimp only [opre]; dsimp only [f,r] at he; rw [he]
    exact Target.oWin_of_game Pi tp.P _ _ _ (B_opre_sound Pi tp.P tp.uc r (fun _ => False) (lift a) id h)
  · exact Or.inl (B_itsr_sound Pi tp.P tp.uc r (lift a) h)

theorem good_factor [DecidableEq M] (ms : Alphabet M) (coins : FinDist (Player U M n per))
    (cap : Cap) : ProbEq (runs ms coins) (fun z => bad cap z.2.1.P) (vec U) (bad cap) := by
  let d := sampler U n ms.msgs
  let t := prodTapeDist d
  have ht : 0 < totalW t := totalW_prodTapeDist_pos d
  have hx : 0 < totalW (grid U) := table_pos _ _
  exact probEq_trans (totalW_prod_pos ht hx) (probEq_prod_snd coins (dProd t (grid U))
    (fun z => bad cap z.1.P)) (probEq_trans ht
    (probEq_prod_fst t (grid U) (fun tp => bad cap tp.P)) (expBadSeed_probEq_prod d (bad cap)))

section Algebra
variable {Ω : Type}

def gap (a b : Nat) := (a-b)+(b-a)

theorem complement (d : FinDist Ω) (p : Ω → Prop) :
    mass d p + mass d (fun x => ¬p x) = totalW d := by
  induction d with
  | nil => rfl
  | cons a t ih => rw [mass_cons,mass_cons,totalW_cons]; by_cases h : p a.2 <;> simp [h] <;> omega

theorem partition (d : FinDist Ω) (E F G : Ω → Prop) (h : ∀ x, E x → F x ∨ G x) :
    mass d E ≤ mass d F + mass d G := Nat.le_trans (mass_mono d _ _ h) (mass_or_le d F G)

/-- The normalization step. Here b+c is total mass, p is the sum of
unconditional PRF gaps, and t the entire post-abort numerator. -/
theorem normalize {a b c p t w N D : Nat} (full : 0 < w) (small : N < D) (e : b+c = w)
    (hb : b*D ≤ N*w) (h : a ≤ b+p+t) :
    0 < c ∧ a*c*D ≤ N*w*c + p*c*D + t*w*D := by
  have hlt := Nat.lt_of_le_of_lt hb (Nat.mul_lt_mul_of_pos_right small full)
  have blt : b < w := Nat.lt_of_mul_lt_mul_right (by rw [Nat.mul_comm w];exact hlt)
  have bc : c ≤ w := by omega
  refine ⟨by omega, Nat.le_trans (Nat.mul_le_mul_right D (Nat.mul_le_mul_right c h)) ?_⟩
  simp only [Nat.add_mul]
  exact Nat.add_le_add (Nat.add_le_add_right (by rw [Nat.mul_right_comm]; exact Nat.mul_le_mul_right _ hb) _)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ bc))

theorem transport {a b w v N D : Nat} (pos : 0 < v) (eq : a*v = b*w) (hb : b*D ≤ N*v) :
    a*D ≤ N*w := by
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [Nat.mul_right_comm,eq,Nat.mul_right_comm b,Nat.mul_right_comm N]
  exact Nat.mul_le_mul_right w hb
end Algebra

noncomputable def gated (d : FinDist (Trial U M n per)) (cap : Cap) (E : Event U M n per) :=
  mass d (guarded cap E)

noncomputable def prfs (d : FinDist (Trial U M n per)) :=
  gap (mass d (prfS Pi true)) (mass d (prfS Pi false)) + gap (mass d (prfM Pi true)) (mass d (prfM Pi false))

noncomputable def hop (d : FinDist (Trial U M n per)) (cap : Cap) (j : Fin 3) :=
  gap (gated d cap (ud Pi j true)) (gated d cap (ud Pi j false))

noncomputable def post (d : FinDist (Trial U M n per)) (cap : Cap) :=
  gated d cap (tcr Pi) + hop Pi d cap 0 + hop Pi d cap 1 + hop Pi d cap 2 +
  gated d cap (itsr Pi) + gated d cap (opre Pi) + gated d cap (pre Pi)

variable [DecidableEq M] (ms : Alphabet M) (coins : FinDist (Player U M n per)) (cap : Cap)

theorem hop_bound (j : Fin 3) :
    let d := runs ms coins
    gated d cap (clean Pi j.val) ≤ hop Pi d cap j + gated d cap (clean Pi (j.val+1)) := by
  intro d; unfold hop gated
  have h := mass_congr d (guarded cap (ud Pi j false)) (guarded cap (clean Pi (j.val+1)))
    (fun z => and_congr_right (fun _ => ud_ideal Pi j z))
  have g (x y : Nat) : x ≤ gap x y + y := by unfold gap; omega
  rw [show d = runs ms coins from rfl,ud_mass,h]; exact g _ _

theorem telescope :
    let d := runs ms coins
    mass d (byteWin Pi) ≤ mass d (fun z => bad cap z.2.1.P) + prfs Pi d + post Pi d cap := by
  intro d
  have e : mass d (prfS Pi false) = mass d (prfM Pi true) := by
    apply mass_congr; intro ⟨a,tp,_⟩; exact Iff.rfl
  have h0 := mass_mono d _ _ (byte_sound Pi)
  have first : mass d (byteWin Pi) ≤ prfs Pi d + mass d (prfM Pi false) := by
    unfold prfs gap; omega
  have abort : mass d (prfM Pi false) ≤ mass d (fun z => bad cap z.2.1.P) + gated d cap (prfM Pi false) := by
    apply partition; intro z h; exact Classical.or_iff_not_imp_left.mpr (fun hn => ⟨hn,h⟩)
  have col : gated d cap (prfM Pi false) ≤ gated d cap (tcr Pi) + gated d cap (clean Pi 0) := by
    apply partition; rintro z ⟨g,h⟩; exact (col_or_clean Pi z h).imp (And.intro g) (And.intro g)
  have last : gated d cap (clean Pi 3) ≤ gated d cap (itsr Pi) + (gated d cap (opre Pi) + gated d cap (pre Pi)) := by
    unfold gated; rw [pre_mass]
    refine Nat.le_trans (partition d _ _ (fun z => guarded cap (opre Pi) z ∨ guarded cap (preDiag Pi) z) ?_)
      (Nat.add_le_add_left (mass_or_le d _ _) _)
    rintro z ⟨g,h⟩; exact (terminal Pi z h).imp (And.intro g) (Or.imp (And.intro g) (And.intro g))
  have h1 : gated d cap (clean Pi 0) ≤ hop Pi d cap 0 + gated d cap (clean Pi 1) := hop_bound Pi ms coins cap 0
  have h2 : gated d cap (clean Pi 1) ≤ hop Pi d cap 1 + gated d cap (clean Pi 2) := hop_bound Pi ms coins cap 1
  have h3 : gated d cap (clean Pi 2) ≤ hop Pi d cap 2 + gated d cap (clean Pi 3) := hop_bound Pi ms coins cap 2
  unfold post; omega

/-- Divide the last inequality by `T*G*denominator cap`:
`Pr[byte win] ≤ ε_seed + prfs/T + post/G`. T is the full mass; G is
the good-seed mass. Both ITSR and both worlds of each UD hop use G.
The only restriction on the positive finite law of strategies is that
every branch respects its per-user and total query budgets. -/
theorem capped_byte_bound (hu : U ≤ 10^15) (hc : 0 < totalW coins) :
    let d := runs ms coins
    let T := totalW d; let G := mass d (good cap); let D := denominator cap
    0 < G ∧ mass d (byteWin Pi) * G * D ≤
      numerator U cap * T * G + prfs Pi d * G * D + post Pi d cap * T * D := by
  have full : 0 < totalW (runs ms coins) :=
    totalW_prod_pos hc (totalW_prod_pos (totalW_prodTapeDist_pos _) (table_pos _ _))
  have hbad := transport (vec_pos U) (good_factor ms coins cap) (setup U cap)
  exact normalize full (room hu cap) (complement (runs ms coins) (fun z => bad cap z.2.1.P))
    hbad (telescope Pi ms coins cap)

/-! Instantiating the typed calls with the twelve packed addresses. A
short primitive returns 32 bytes; take its low half for a node. We do
not instantiate the two abstract functions by a BLAKE3 implementation. -/
open SlincsV2S1
abbrev Short := Seed → List UInt8 → Nat → Seed
abbrev Msg := {b : List UInt8 // b.length < 2^64}

def alphabet : Alphabet Msg where
  msgs := Ledger.blocks (2^64) fun k => Ledger.blocks (256^k.val) fun j =>
    [⟨(encode k.val j).val,by rw [(encode k.val j).property]; exact k.isLt⟩]
  full := by
    rintro ⟨b,h⟩
    let x : Bytes b.length := ⟨b,rfl⟩
    apply Ledger.block_mem _ ⟨b.length,h⟩; apply Ledger.block_mem _ (decode x)
    exact List.mem_singleton.mpr (Subtype.ext (congrArg Subtype.val (encode_decode x)).symm)

def lane (i : Nat) (a : Seed) : Node := if i%2 = 0 then (halves a).1 else (halves a).2

def packed (H : Short) (D : Seed → List UInt8 → Seed) : Prim Msg :=
  let node := fun k b t => (halves (H k b t)).1
  let parse := fun p r (m : Msg) =>
    let a := D (H p r.val tKMsg) m.val
    let x := bytesToNatLE (H p a.val tHMsgFin).val
    (x / 2^176 % 2^30,fun i : Fin 16 => x / 2^(11*i.val) % 2^11)
  mkConcreteCnsSlincsPrim
    (fun k p => H k p.val tSkPrf)
    (fun k j i g => lane g (H k [] (tForsPrf j i.val (g/2))))
    (fun k l t b c => lane c.val (H k [] (tWotsPrf l.val t b (c.val/2))))
    (fun k o m => D (H k o.val tKdfSalt) m.val) parse
    (fun _ _ _ => Nat.mod_lt _ (Nat.pow_pos (by decide)))
    (fun _ _ _ _ => Nat.mod_lt _ (Nat.pow_pos (by decide)))
    (fun p j i g s => node p s.val (tForsLeaf j i g))
    (fun p j i h u a b => node p (a.val ++ b.val) (tForsNode j i h u))
    (fun p j l q a b c d => node p (a.val ++ b.val ++ c.val ++ d.val) (tForsQuad j l q))
    (fun p l t b c s a => node p a.val (tWotsCh l t b c s))
    (fun p l t b i q a b' c d => node p (a.val ++ b'.val ++ c.val ++ d.val) (tWotsQuad l t b i q))
    (fun p l t h u a b => node p (a.val ++ b.val) (tHtNode l t h u))

/-- Message length < 2^64 bytes, all independent coordinate samplers,
256-bit seed setup, private strategy coins, concrete CNS, packed calls,
byte encoders and verifier. n and per are total and per-user signing caps. -/
theorem slincs128_packed_capped_mu_suf_cma (H : Short) (D : Seed → List UInt8 → Seed)
    (c : FinDist (Player U Msg n per)) (hu : U ≤ 10^15) (hc : 0 < totalW c) :
    let d := runs alphabet c
    let P := packed H D
    let T := totalW d; let G := mass d (good cap); let B := denominator cap
    0 < G ∧ mass d (byteWin P) * G * B ≤
      numerator U cap * T * G + prfs P d * G * B + post P d cap * T * B :=
  capped_byte_bound (packed H D) alphabet c cap hu hc
end SlincsV2Prob.Capped

#print axioms SlincsV2Prob.Capped.setup
#print axioms SlincsV2Prob.Capped.run_budget
#print axioms SlincsV2Prob.Capped.opening_budget
#print axioms SlincsV2Prob.Capped.byte_sound
#print axioms SlincsV2Prob.Capped.splits_tape
#print axioms SlincsV2Prob.Capped.ud_mass
#print axioms SlincsV2Prob.Capped.pre_mass
#print axioms SlincsV2Prob.Capped.col_or_clean
#print axioms SlincsV2Prob.Capped.terminal
#print axioms SlincsV2Prob.Capped.telescope
#print axioms SlincsV2Prob.Capped.capped_byte_bound
#print axioms SlincsV2Prob.Capped.slincs128_packed_capped_mu_suf_cma
