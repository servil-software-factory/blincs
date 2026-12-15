import SlincsV2Views

/-! Finite sampling at primitive coordinates. All laws use exact integer
weights. The schedules specify which keys exist; a filler outside a
schedule is never asserted to be a sample. -/
namespace SlincsV2Prob
open SlincsV2EndToEnd

section Cache
variable {K N Q Ans Out : Type} [DecidableEq K]

/-- Replacing one scheduled coordinate by an independent draw preserves
all tests. The argument even permits redundant writes. -/
theorem table_refresh (d : FinDist N) (z : N) (ks : List K) (i : K) (hi : i ∈ ks)
    (f : (K → N) → Nat) :
    expNat (table d z ks) f * totalW d =
    expNat d (fun y => expNat (table d z ks) (fun x => f (put i y x))) := by
  induction ks generalizing f with
  | nil => contradiction
  | cons j ks ih =>
    simp only [table_cons_exp]
    by_cases h : i = j
    · subst j
      have e (x : K → N) (a b : N) : put i a (put i b x) = put i a x := by
        funext k; by_cases hk : k = i <;> simp [put,hk]
      simp only [e,expNat_const,expNat_mul_const_left,Nat.mul_comm]
    · have e (x : K → N) (a b : N) : put i a (put j b x) = put j b (put i a x) := by
        funext k; by_cases hk : k = i <;> simp [put,hk,h]
      have ht := (List.mem_cons.mp hi).resolve_left h
      rw [expNat_comm d d (fun y a => expNat (table d z ks) (fun x => f (put i y (put j a x)))),
        ← expNat_mul_const_right]
      apply expNat_congr; intro a; simp only [e]
      exact ih ht (fun x => f (put j a x))

def overlay (c : K → Option N) (x : K → N) := fun i => (c i).getD (x i)

theorem update_cache (d : FinDist N) (z : N) (ks : List K) (i : K) (hi : i ∈ ks)
    (c : K → Option N) (f : (K → N) → Nat) :
    expNat (table d z ks) (fun x => f (overlay c x)) * totalW d =
    expNat d (fun a => expNat (table d z ks) (fun x =>
      f (overlay (put i (some ((c i).getD a)) c) x))) := by
  cases hc : c i with
  | some b =>
    have e : put i (some b) c = c := by
      funext j; by_cases hj : j = i <;> simp [put,hj,hc]
    simp only [e,Option.getD,expNat_const,Nat.mul_comm]
  | none =>
    have e (a : N) (x : K → N) : overlay (put i (some a) c) x = overlay c (put i a x) := by
      funext j; by_cases hj : j = i <;> simp [put,overlay,hj,hc]
    simp only [Option.getD,e]; exact table_refresh d z ks i hi (fun x => f (overlay c x))

variable (fetch : Nat → Q → K) (reply : Nat → Q → N → Ans)

/-- On a hit the fresh draw is discarded. On early termination all
remaining draws are integrated out. Thus every branch has weight W^fuel. -/
def cached (d : FinDist N) : Nat → Nat → List (Q × Ans) → (K → Option N) →
    OracleStrat Q Ans Out → FinDist ((Nat × List (Q × Ans)) × Out)
  | n,s,tr,_,.done o => [(totalW d ^ n, (s,tr),o)]
  | 0,_,_,_,.ask _ _ => []
  | n+1,s,tr,c,.ask q k => dBind d fun a =>
    let i := fetch s q
    let b := (c i).getD a
    let ans := reply s q b
    cached d n (s+1) ((q,ans)::tr) (put i (some b) c) (k ans)

def Covered (ks : List K) : Nat → Nat → OracleStrat Q Ans Out → Prop
  | _,_,.done _ => True
  | 0,_,.ask _ _ => False
  | n+1,s,.ask q k => fetch s q ∈ ks ∧ ∀ a, Covered ks n (s+1) (k a)

def eager (x : K → N) := logOracle (fun s q => reply s q (x (fetch s q)))

theorem cached_weight (d : FinDist N) (ks : List K) (n s : Nat) (tr : List (Q × Ans))
    (c : K → Option N) (A : OracleStrat Q Ans Out) (h : Covered fetch ks n s A) :
    totalW (cached fetch reply d n s tr c A) = totalW d ^ n := by
  induction A generalizing n s tr c with
  | done => simp [cached,totalW]
  | ask q k ih =>
    cases n with
    | zero => exact False.elim h
    | succ n =>
      rw [cached,totalW_bind_const _ _ (totalW d^n) (fun a => ih _ _ _ _ _ (h.2 _)),
        Nat.pow_succ,Nat.mul_comm]

theorem cached_exp (d : FinDist N) (z : N) (ks : List K) (n s : Nat) (tr : List (Q × Ans))
    (c : K → Option N) (A : OracleStrat Q Ans Out) (h : Covered fetch ks n s A)
    (test : _ → Nat) :
    expNat (cached fetch reply d n s tr c A) test * totalW (table d z ks) =
      expNat (table d z ks) (fun x => test (runOracle (eager fetch reply (overlay c x)) (s,tr) A)) *
      totalW d ^ n := by
  induction A generalizing n s tr c with
  | done => simp only [cached,expNat_cons,expNat_nil,runOracle,expNat_const,Nat.add_zero]; ac_rfl
  | ask q k ih =>
    cases n with
    | zero => exact False.elim h
    | succ n =>
      let i := fetch s q
      let f := fun x => test (runOracle (eager fetch reply x) (s,tr) (.ask q k))
      rw [cached,expNat_bind,← expNat_mul_const_right,Nat.pow_succ,Nat.mul_comm (totalW d^n),
        ← Nat.mul_assoc,update_cache d z ks i h.1 c f,← expNat_mul_const_right]
      apply expNat_congr; intro a
      let b := (c i).getD a
      let ans := reply s q b
      rw [ih ans n (s+1) ((q,ans)::tr) (put i (some b) c) (h.2 ans)]
      apply congrArg (· * _); apply expNat_congr; intro x
      have e : overlay (put i (some b) c) x (fetch s q) = b := by simp [overlay,put,i]
      change _ = f (overlay (put i (some b) c) x)
      simp only [f,eager,runOracle,logOracle,e]; rfl

/-- Full adaptive transcript law: lazy sampling with cache hits equals
one independent table. No independence is assumed of the requests. -/
theorem cached_law (d : FinDist N) (z : N) (ks : List K) (n : Nat) (A : OracleStrat Q Ans Out)
    (h : Covered fetch ks n 0 A) :
    DistEq (cached fetch reply d n 0 [] (fun _ => none) A)
      (dMap (table d z ks) (fun x => runOracle (eager fetch reply x) (0,[]) A)) := by
  classical
  intro E; unfold ProbEq
  rw [mass_map,totalW_map,cached_weight fetch reply d ks _ _ _ _ A h,← exp_indicator,← exp_indicator]
  exact cached_exp fetch reply d z ks n 0 [] (fun _ => none) A h (fun x => if E x then 1 else 0)
end Cache

namespace Sample
abbrev Seed := Bytes 32
abbrev Node := Bytes 16

def encode : (n : Nat) → Fin (256^n) → Bytes n
  | 0,_ => ⟨[],rfl⟩
  | n+1,x =>
    let tail := encode n ⟨x.val / 256,(Nat.div_lt_iff_lt_mul (by decide)).mpr
      (by rw [← Nat.pow_succ]; exact x.isLt)⟩
    ⟨UInt8.ofNat x.val :: tail.val, congrArg Nat.succ tail.property⟩

def decode {n : Nat} (b : Bytes n) : Fin (256^n) :=
  ⟨bytesToNatLE b.val, by have h := bytesToNatLE_lt b.val; rw [b.property] at h; exact h⟩

theorem decode_encode (n : Nat) (x : Fin (256^n)) : decode (encode n x) = x := by
  induction n with
  | zero => apply Fin.ext; have := x.isLt; change 0 = _; omega
  | succ n ih =>
    have h : x.val / 256 < 256^n :=
      (Nat.div_lt_iff_lt_mul (by decide)).mpr (by rw [← Nat.pow_succ]; exact x.isLt)
    have e := congrArg Fin.val (ih ⟨_,h⟩)
    apply Fin.ext
    simp only [encode,decode,bytesToNatLE] at e ⊢
    rw [e]; exact Nat.mod_add_div _ _

theorem encode_decode {n : Nat} (b : Bytes n) : encode n (decode b) = b :=
  Subtype.ext (bytesToNatLE_inj ((encode n (decode b)).property.trans b.property.symm)
    (congrArg Fin.val (decode_encode n (decode b))))

theorem encode_eq {n : Nat} {x y : Fin (256^n)} : encode n x = encode n y ↔ x = y :=
  ⟨fun h => by simpa only [decode_encode] using congrArg decode h,congrArg _⟩

def bytes (n : Nat) := dMap (unifFin (256^n)) (encode n)

theorem bytes_weight (n : Nat) : totalW (bytes n) = 256^n := by rw [bytes,totalW_map,totalW_unifFin]

theorem bytes_point {n : Nat} (x : Bytes n) : mass (bytes n) (· = x) = 1 := by
  rw [bytes,mass_map]
  refine (mass_congr _ _ (· = decode x) ?_).trans (mass_unifFin_eq _ _)
  intro y; exact ⟨fun h => by rw [← h,decode_encode],fun h => by rw [h,encode_decode]⟩

def join (p : Node × Node) : Seed :=
  ⟨p.1.val ++ p.2.val,by rw [List.length_append,p.1.property,p.2.property]⟩

def halves (s : Seed) : Node × Node :=
  (⟨s.val.take 16,by rw [List.length_take,s.property];rfl⟩,
   ⟨s.val.drop 16,by rw [List.length_drop,s.property]⟩)

theorem halves_join (p : Node × Node) : halves (join p) = p := by
  apply Prod.ext <;> apply Subtype.ext
  · change (p.1.val ++ p.2.val).take 16 = _
    simpa only [p.1.property] using (List.take_left (l₁ := p.1.val) (l₂ := p.2.val))
  · change (p.1.val ++ p.2.val).drop 16 = _
    simpa only [p.1.property] using (List.drop_left (l₁ := p.1.val) (l₂ := p.2.val))

theorem join_halves (s : Seed) : join (halves s) = s := Subtype.ext (List.take_append_drop _ _)

/-- A single 32-byte reply has unit mass on every string. The next
lemma computes the pushforward for arbitrary tests on its halves. -/
def dual := dMap (dProd (bytes 16) (bytes 16)) join

theorem dual_uniform : totalW dual = 2^256 ∧ ∀ x, mass dual (· = x) = 1 := by
  constructor
  · rw [dual,totalW_map,totalW_prod,bytes_weight]
  intro x; rw [dual,mass_map]
  refine (mass_congr _ _ (fun p => p.1 = (halves x).1 ∧ p.2 = (halves x).2) ?_).trans ?_
  · intro p
    constructor
    · intro h; rw [← h,halves_join]; exact ⟨rfl,rfl⟩
    · intro h; rw [Prod.ext h.1 h.2,join_halves]
  · rw [mass_rectangle _ _ (· = (halves x).1) (· = (halves x).2),bytes_point,bytes_point]

theorem dual_split (f : Node → Node → Nat) :
    expNat dual (fun r => f (halves r).1 (halves r).2) =
    expNat (bytes 16) (fun a => expNat (bytes 16) (f a)) := by
  simp only [dual,expNat_map,halves_join,expNat_prod]

variable {K : Type} [DecidableEq K]
def lanes (pairs : List (K × K)) := pairs.flatMap fun p => [p.1,p.2]

def dualTable (z : Node) : List (K × K) → FinDist (K → Node)
  | [] => dPure (fun _ => z)
  | p::ps => dMap (dProd dual (dualTable z ps)) (fun t =>
      put p.1 (halves t.1).1 (put p.2 (halves t.1).2 t.2))

theorem dual_table_law (z : Node) (pairs : List (K × K)) (test : (K → Node) → Nat) :
    expNat (dualTable z pairs) test = expNat (table (bytes 16) z (lanes pairs)) test := by
  induction pairs generalizing test with
  | nil => rfl
  | cons p ps ih =>
    have e : lanes (p::ps) = p.1::p.2::lanes ps := rfl
    rw [dualTable,expNat_map,expNat_prod,e,table_cons_exp]
    simp only [ih,table_cons_exp]
    exact dual_split (fun a b => expNat (table (bytes 16) z (lanes ps))
      (fun x => test (put p.1 a (put p.2 b x))))

/-- Use the same 256-bit iid law for public seeds, secret seeds and
ideal PRF subkeys. The three draws in prodTapeDist are independent. -/
def vec (U : Nat) := dMap (unifVec (256^32) U) (fun v i => encode 32 (v i))

theorem vec_collisions (U : Nat) :
    mass (vec U) BadSeed1 = mass (unifVec (256^32) U) HasPairCol ∧
    mass (vec U) BadSeed2 = mass (unifVec (256^32) U) HasTripleCol := by
  unfold vec; rw [mass_map,mass_map]
  constructor <;> apply mass_congr <;> intro v
  · simp only [BadSeed1,HasPairCol,encode_eq]
    constructor
    · rintro ⟨a,b,h,e⟩; have : a.val < b.val ∨ b.val < a.val := by omega
      rcases this with hab | hba
      · exact ⟨a,b,hab,e⟩
      · exact ⟨b,a,hba,e.symm⟩
    · rintro ⟨a,b,h,e⟩; exact ⟨a,b,by omega,e⟩
  · simp only [BadSeed2,HasTripleCol,encode_eq]
    constructor
    · rintro ⟨a,b,c,h1,h2,h3,e,f⟩
      have alt : (a.val<b.val ∧ b.val<c.val) ∨ (a.val<c.val ∧ c.val<b.val) ∨
          (b.val<a.val ∧ a.val<c.val) ∨ (b.val<c.val ∧ c.val<a.val) ∨
          (c.val<a.val ∧ a.val<b.val) ∨ (c.val<b.val ∧ b.val<a.val) := by omega
      rcases alt with h|h|h|h|h|h
      · exact ⟨a,b,c,h.1,h.2,e,f⟩
      · exact ⟨a,c,b,h.1,h.2,e.trans f,f.symm⟩
      · exact ⟨b,a,c,h.1,h.2,e.symm,e.trans f⟩
      · exact ⟨b,c,a,h.1,h.2,f,(e.trans f).symm⟩
      · exact ⟨c,a,b,h.1,h.2,(e.trans f).symm,e⟩
      · exact ⟨c,b,a,h.1,h.2,f.symm,e.symm⟩
    · rintro ⟨a,b,c,h,k,e,f⟩; exact ⟨a,b,c,by omega,by omega,by omega,e,f⟩

open Ledger
abbrev FKey (U : Nat) := Fin U × Nat × Fin 16 × Nat

def fPairs (U : Nat) : List (FKey U × FKey U) :=
  blocks U fun u => blocks (2^30) fun J => blocks 16 fun i => blocks 1024 fun j =>
    [((u,J.val,i,2*j.val),(u,J.val,i,2*j.val+1))]

def wPairs (U : Nat) : List (WKey U × WKey U) :=
  blocks U fun u => blocks 3 fun l => blocks (nTrees l) fun tr =>
    blocks (2^htHeight l) fun lf => blocks 32 fun c =>
      [((u,l,tr.val,lf.val,⟨2*c.val,by omega⟩),(u,l,tr.val,lf.val,⟨2*c.val+1,by omega⟩))]

theorem pair_counts (U : Nat) :
    (fPairs U).length = U * (2^30 * (16*1024)) ∧
    (wPairs U).length = U * ((2^30+2^22+2^14)*32) := by
  constructor
  · rw [fPairs,block_len (k := 2^30*(16*1024))]
    intro u; rw [block_len (k := 16*1024)]; intro J
    rw [block_len (k := 1024)]; intro i
    exact (block_len _ (k := 1) (fun _ => rfl)).trans (Nat.mul_one _)
  · rw [wPairs,block_len (k := (2^30+2^22+2^14)*32)]
    intro u
    rw [block_len_var _ (fun l => nTrees l * (2^htHeight l * 32))]
    · decide
    intro l; rw [block_len (k := 2^htHeight l*32)]
    intro tr; rw [block_len (k := 32)]
    intro lf; exact (block_len _ (k := 1) (fun _ => rfl)).trans (Nat.mul_one _)

omit [DecidableEq K] in
theorem lane_count (ps : List (K × K)) : (lanes ps).length = ps.length * 2 := by
  induction ps with
  | nil => rfl
  | cons p t ih => rw [show lanes (p::t) = p.1::p.2::lanes t from rfl]
                   simp only [List.length_cons,ih,Nat.succ_mul]

omit [DecidableEq K] in
theorem lane_mem (ps : List (K × K)) (p : K × K) (x : K) (hp : p ∈ ps)
    (h : x = p.1 ∨ x = p.2) : x ∈ lanes ps := List.mem_flatMap.mpr ⟨p,hp,by simp [h]⟩

theorem f_member {U J g : Nat} (u : Fin U) (i : Fin 16) (hj : J < 2^30) (hg : g < 2048) :
    (u,J,i,g) ∈ lanes (fPairs U) := by
  let j : Fin 1024 := ⟨g/2,by omega⟩
  refine lane_mem _ ((u,J,i,2*j.val),(u,J,i,2*j.val+1)) _
    (block_mem _ u (block_mem _ ⟨J,hj⟩ (block_mem _ i (block_mem _ j (List.mem_singleton.mpr rfl))))) ?_
  simp only [j,Prod.mk.injEq,true_and]; omega

theorem w_member {U tr lf : Nat} (u : Fin U) (l : Fin 3) (c : Fin 64)
    (ht : tr < nTrees l) (hf : lf < 2^htHeight l) : (u,l,tr,lf,c) ∈ lanes (wPairs U) := by
  let j : Fin 32 := ⟨c.val/2,by omega⟩
  refine lane_mem _ ((u,l,tr,lf,⟨2*j.val,by omega⟩),(u,l,tr,lf,⟨2*j.val+1,by omega⟩)) _
    (block_mem _ u (block_mem _ l (block_mem _ ⟨tr,ht⟩ (block_mem _ ⟨lf,hf⟩
       (block_mem _ j (List.mem_singleton.mpr rfl)))))) ?_
  simp only [j,Prod.mk.injEq,true_and,Fin.ext_iff]; omega

variable {M : Type} {U : Nat}
abbrev RFKey (U : Nat) (M : Type) := Fin U × Seed × M

def rfKeys (U : Nat) (msgs : List M) : List (RFKey U M) :=
  blocks U fun u => blocks (256^32) fun o => msgs.map (fun m => (u, encode 32 o, m))

theorem rf_member (msgs : List M) (u : Fin U) (o : Seed) {m : M} (h : m ∈ msgs) :
    (u,o,m) ∈ rfKeys U msgs := by
  have e := List.mem_map_of_mem (f := fun b => (u,encode 32 (decode o),b)) h
  rw [encode_decode] at e
  exact block_mem _ u (block_mem _ (decode o) (by rw [encode_decode];exact e))

def fetch (opt : Nat → Seed) (s : Nat) (q : Fin U × M) : RFKey U M := (q.1,opt s,q.2)

/-- A bound on all strategy branches, not just the honest run. -/
def Budget {A B : Type} : Nat → (Fin U → Nat) → OracleStrat (Fin U × M) A B → Prop
  | _,_,.done _ => True
  | 0,_,.ask _ _ => False
  | n+1,rem,.ask q k => 0 < rem q.1 ∧ ∀ a, Budget n (put q.1 (rem q.1-1) rem) (k a)

theorem covered_budget {A B : Type} (msgs : List M) (all : ∀ m, m ∈ msgs) (opt : Nat → Seed)
    (n : Nat) (rem : Fin U → Nat) (a : OracleStrat (Fin U × M) A B) (h : Budget n rem a) (s : Nat) :
    Covered (fetch opt) (rfKeys U msgs) n s a := by
  induction a generalizing n rem s with
  | done => cases n <;> exact True.intro
  | ask q k ih =>
    cases n with
    | zero => exact False.elim h
    | succ n => exact ⟨rf_member msgs _ _ (all q.2),fun b => ih b n _ (h.2 b) (s+1)⟩

theorem vec_pos (U : Nat) : 0 < totalW (vec U) := by
  rw [vec,totalW_map,totalW_unifVec]; exact Nat.pow_pos (Nat.pow_pos (by decide))

theorem bytes_pos {n : Nat} : 0 < totalW (bytes n) := by rw [bytes_weight]; exact Nat.pow_pos (by decide)

theorem table_pos {K : Type} [DecidableEq K] {n : Nat} (z : Bytes n) (ks : List K) :
    0 < totalW (table (bytes n) z ks) := by rw [table_weight]; exact Nat.pow_pos bytes_pos

def grid (U : Nat) := table (bytes 16) (bytesZero 16) (lanes (wPairs U))

def fs (U : Nat) := dMap (table (bytes 16) (bytesZero 16) (lanes (fPairs U)))
    (fun t u J i g => t (u,J,i,g))

def salt (q : Nat) := table (bytes 32) (bytesZero 32) (List.range q)

def rf [DecidableEq M] (U : Nat) (msgs : List M) :=
  dMap (table (bytes 32) (bytesZero 32) (rfKeys U msgs)) (fun t u o m => t (u,o,m))

def sampler [DecidableEq M] (U q : Nat) (msgs : List M) : MuCoinDists U Node Seed M Seed Seed :=
  let w := dMap (grid U) atGrid
  have hw : 0 < totalW w := by rw [totalW_map]; exact table_pos _ _
  { dP := vec U, dSkSeed := vec U, dSkPrf := vec U, dForsSk := fs U,
    dWotsSk := w, dZ1 := w, dZ2 := w, dZ3 := w, dOpt := salt q, dRandRF := rf U msgs,
    posP := vec_pos _, posSkSeed := vec_pos _, posSkPrf := vec_pos _,
    posForsSk := by rw [fs,totalW_map]; exact table_pos _ _,
    posWotsSk := hw, posZ1 := hw, posZ2 := hw, posZ3 := hw, posOpt := table_pos _ _,
    posRandRF := by rw [rf,totalW_map]; exact table_pos _ _ }

abbrev Prim (M : Type) := SlincsPrim Node Seed M Seed Seed
abbrev Adv (U : Nat) (M : Type) := MuAdv U Node Seed M Seed

def answer (Pi : Prim M) (P : Fin U → Seed) (v : Fin U → UserCoins Node) (t : Nat)
    (_ : Nat) (q : Fin U × M) (r : Seed) := signHybrid Pi (P q.1) (v q.1) t r q.2

theorem signing_cache [DecidableEq M] (Pi : Prim M) (P : Fin U → Seed) (v : Fin U → UserCoins Node)
    (t : Nat) (opt : Nat → Seed) (A : Adv U M) (n per : Nat) (msgs : List M) (all : ∀ m, m ∈ msgs)
    (budget : ∀ vk, Budget n (fun _ => per) (A vk)) :
    DistEq (cached (fetch opt) (answer Pi P v t) (bytes 32) n 0 [] (fun _ => none) (A (vkHybrid Pi P v t)))
      (dMap (rf U msgs) (fun f => execG2t Pi P v (fun s q => f q.1 (opt s) q.2) t A)) := by
  have h := cached_law (fetch opt) (answer Pi P v t) (bytes 32) (bytesZero 32) (rfKeys U msgs) n _
    (covered_budget msgs all opt n _ _ (budget (vkHybrid Pi P v t)) 0)
  intro E; unfold ProbEq; rw [mass_map,rf,mass_map,totalW_map,totalW_map]
  have he := h E; unfold ProbEq at he; rw [mass_map,totalW_map] at he; exact he
end Sample
end SlincsV2Prob

#print axioms SlincsV2Prob.table_refresh
#print axioms SlincsV2Prob.cached_weight
#print axioms SlincsV2Prob.cached_law
#print axioms SlincsV2Prob.Sample.signing_cache
#print axioms SlincsV2Prob.Sample.bytes_point
#print axioms SlincsV2Prob.Sample.dual_uniform
#print axioms SlincsV2Prob.Sample.dual_table_law
#print axioms SlincsV2Prob.Sample.vec_collisions
#print axioms SlincsV2Prob.Sample.pair_counts
#print axioms SlincsV2Prob.Sample.f_member
#print axioms SlincsV2Prob.Sample.w_member
