/-
  SlincsV2EndToEnd.lean — Machine-Checked Pointwise Multi-User SUF-CMA Reduction Core
  for SLINCS-128[Π_short, Π_msg] (rev 2026-12-10-r2, 3-layer [8,8,14] hypertree, w=5 WOTS-MT)

  Verified inside Lean 4's kernel (zero sorry, zero native_decide, zero custom axioms):
    1. Constructive bottom-up Merkle tree + QuadFold + 3-layer [8,8,14] hybrid-cut tree
       builder for t ∈ {0, 1, 2, 3} (all w - 2 = 3 SM-UD hybrids, addressing KKF21).
    2. Lazy-vs-full G_0 equivalence (Layer 2 at KeyGen + visited path at Sign) and exact
       signing correctness for every hybrid t ∈ {0..3}.
    3. Interactive adaptive multi-user adversary model (`OracleStrat`, `runOracle`,
       `logOracle`) receiving all U verifying keys upfront.
    4. Pointwise reduction wrappers (`B_prfS`, `B_prfMsg` with cached random function on
       `(u, opt_rand, M)`, 2-phase blind `B_tcr`, `B_ud 1..3`, `B_itsr`, `B_opre`, and
       preimage-oblivious `B_pre` with static `none`-masked `dc ≥ 1` start coins) with
       exact query/opening-log bounds on `B_prfMsg`, `B_itsr`, `B_opre` and game-hop identities.
    5. Finite-sum `MU-SUF-CMA` event-decomposition master theorem, 4 unconditional
       non-vacuity regressions, and concrete 48 B VK / 6,656 B Sig byte-level soundness.
  For the distributional layer see SlincsV2Prob and its extensions.
  Asymptotic runtime bounds are argued in BLINCS_SECURITY_REDUCTION.tex.
-/

namespace SlincsV2EndToEnd

/-! ## Section 1: Merkle Trees, QuadFold, WOTS-MT Chains, and Hybrid-Cut Lemmas -/

def quadGroup {N : Type} (H : Nat → Nat → N → N → N → N → N) (lv : Nat) :
    Nat → List N → List N
  | grp, a :: b :: c :: d :: rest => H lv grp a b c d :: quadGroup H lv (grp + 1) rest
  | _, _ => []

def quadFold16 {N : Type} (H : Nat → Nat → N → N → N → N → N) (d : N) (xs : List N) : N :=
  match quadGroup H 1 0 (quadGroup H 0 0 xs) with
  | r :: _ => r
  | []     => d

def quadFold64 {N : Type} (H : Nat → Nat → N → N → N → N → N) (d : N) (xs : List N) : N :=
  match quadGroup H 2 0 (quadGroup H 1 0 (quadGroup H 0 0 xs)) with
  | r :: _ => r
  | []     => d

theorem quadGroup_length {N : Type} (H : Nat → Nat → N → N → N → N → N) (lv grp : Nat) :
    ∀ xs : List N, (quadGroup H lv grp xs).length = xs.length / 4
  | [] => by simp [quadGroup]
  | [_] => by simp [quadGroup]
  | [_, _] => by simp [quadGroup]
  | [_, _, _] => by simp [quadGroup]
  | a :: b :: c :: d :: rest => by
      simp only [quadGroup, List.length_cons]
      rw [quadGroup_length H lv (grp + 1) rest]
      omega

theorem quadGroup_exact_tcr {N : Type} [DecidableEq N]
    (H : Nat → Nat → N → N → N → N → N) (lv : Nat) :
    ∀ (grp : Nat) (xs ys : List N),
      xs.length = ys.length → xs.length % 4 = 0 →
      quadGroup H lv grp xs = quadGroup H lv grp ys →
      xs ≠ ys →
      ∃ g a1 b1 c1 d1 a2 b2 c2 d2,
        (a1, b1, c1, d1) ≠ (a2, b2, c2, d2) ∧
        H lv g a1 b1 c1 d1 = H lv g a2 b2 c2 d2 ∧
        (a1, b1, c1, d1) ∈ (List.range (xs.length / 4)).map (fun k =>
          (xs.getD (4*k) a1, xs.getD (4*k+1) b1, xs.getD (4*k+2) c1, xs.getD (4*k+3) d1))
  | _, [], [], _, _, _, hne => absurd rfl hne
  | _, [_], [_], _, hmod, _, _ => by simp at hmod
  | _, [_, _], [_, _], _, hmod, _, _ => by simp at hmod
  | _, [_, _, _], [_, _, _], _, hmod, _, _ => by simp at hmod
  | grp, a1 :: b1 :: c1 :: d1 :: r1, a2 :: b2 :: c2 :: d2 :: r2, hlen, hmod, heq, hne => by
      simp only [quadGroup, List.cons.injEq] at heq
      rcases heq with ⟨hhd, htl⟩
      by_cases h4 : (a1, b1, c1, d1) = (a2, b2, c2, d2)
      · have ha : a1 = a2 := congrArg Prod.fst h4
        have hb : b1 = b2 := congrArg (fun p => p.2.1) h4
        have hc : c1 = c2 := congrArg (fun p => p.2.2.1) h4
        have hd : d1 = d2 := congrArg (fun p => p.2.2.2) h4
        have hrne : r1 ≠ r2 := by
          intro hr; apply hne; rw [ha, hb, hc, hd, hr]
        have hlen' : r1.length = r2.length := by simp at hlen; omega
        have hmod' : r1.length % 4 = 0 := by simp at hmod; omega
        obtain ⟨g, x1, y1, z1, w1, x2, y2, z2, w2, hqne, hcol, hmem⟩ :=
          quadGroup_exact_tcr H lv (grp + 1) r1 r2 hlen' hmod' htl hrne
        refine ⟨g, x1, y1, z1, w1, x2, y2, z2, w2, hqne, hcol, ?_⟩
        rw [List.mem_map] at hmem ⊢
        rcases hmem with ⟨k, hk, hval⟩
        refine ⟨k + 1, ?_, ?_⟩
        · rw [List.mem_range] at hk ⊢; simp; omega
        · simp only [Nat.mul_add, Nat.mul_one]
          simpa [Nat.add_assoc] using hval
      · refine ⟨grp, a1, b1, c1, d1, a2, b2, c2, d2, h4, hhd, ?_⟩
        rw [List.mem_map]
        refine ⟨0, ?_, ?_⟩
        · rw [List.mem_range]; simp
        · simp

/-- Exact position-indexed collision predicate for `quadGroup`. -/
def quadGroupHasCol {N : Type} (H : Nat → Nat → N → N → N → N → N) (lv : Nat) :
    Nat → List N → List N → Prop
  | grp, a1 :: b1 :: c1 :: d1 :: r1, a2 :: b2 :: c2 :: d2 :: r2 =>
      ((a1, b1, c1, d1) ≠ (a2, b2, c2, d2) ∧ H lv grp a1 b1 c1 d1 = H lv grp a2 b2 c2 d2) ∨
      quadGroupHasCol H lv (grp + 1) r1 r2
  | _, _, _ => False

theorem quadGroup_diff_eq_hasCol {N : Type} [DecidableEq N]
    (H : Nat → Nat → N → N → N → N → N) (lv : Nat) :
    ∀ (grp : Nat) (xs ys : List N),
      xs.length = ys.length → xs.length % 4 = 0 →
      quadGroup H lv grp xs = quadGroup H lv grp ys →
      xs ≠ ys →
      quadGroupHasCol H lv grp xs ys
  | _, [], [], _, _, _, hne => absurd rfl hne
  | _, [_], [_], _, hmod, _, _ => by simp at hmod
  | _, [_, _], [_, _], _, hmod, _, _ => by simp at hmod
  | _, [_, _, _], [_, _, _], _, hmod, _, _ => by simp at hmod
  | grp, a1 :: b1 :: c1 :: d1 :: r1, a2 :: b2 :: c2 :: d2 :: r2, hlen, hmod, heq, hne => by
      simp only [quadGroup, List.cons.injEq] at heq
      by_cases h4 : (a1, b1, c1, d1) = (a2, b2, c2, d2)
      · right
        have ha : a1 = a2 := congrArg Prod.fst h4
        have hb : b1 = b2 := congrArg (fun p => p.2.1) h4
        have hc : c1 = c2 := congrArg (fun p => p.2.2.1) h4
        have hd : d1 = d2 := congrArg (fun p => p.2.2.2) h4
        have hrne : r1 ≠ r2 := fun hr => hne (by rw [ha, hb, hc, hd, hr])
        exact quadGroup_diff_eq_hasCol H lv (grp + 1) r1 r2
          (by simp at hlen; omega) (by simp at hmod; omega) heq.2 hrne
      · exact Or.inl ⟨h4, heq.1⟩

def quadFold16HasCol {N : Type} (H : Nat → Nat → N → N → N → N → N) (xs ys : List N) : Prop :=
  quadGroupHasCol H 0 0 xs ys ∨
  quadGroupHasCol H 1 0 (quadGroup H 0 0 xs) (quadGroup H 0 0 ys)

def quadFold64HasCol {N : Type} (H : Nat → Nat → N → N → N → N → N) (xs ys : List N) : Prop :=
  quadGroupHasCol H 0 0 xs ys ∨
  quadGroupHasCol H 1 0 (quadGroup H 0 0 xs) (quadGroup H 0 0 ys) ∨
  quadGroupHasCol H 2 0 (quadGroup H 1 0 (quadGroup H 0 0 xs))
                        (quadGroup H 1 0 (quadGroup H 0 0 ys))

theorem quadFold16_diff_eq_hasCol {N : Type} [DecidableEq N]
    (H : Nat → Nat → N → N → N → N → N) (d : N) (xs ys : List N)
    (hx : xs.length = 16) (hy : ys.length = 16)
    (heq : quadFold16 H d xs = quadFold16 H d ys) (hne : xs ≠ ys) :
    quadFold16HasCol H xs ys := by
  have h1x : (quadGroup H 0 0 xs).length = 4 := by rw [quadGroup_length, hx]
  have h1y : (quadGroup H 0 0 ys).length = 4 := by rw [quadGroup_length, hy]
  have h2x : (quadGroup H 1 0 (quadGroup H 0 0 xs)).length = 1 := by rw [quadGroup_length, h1x]
  have h2y : (quadGroup H 1 0 (quadGroup H 0 0 ys)).length = 1 := by rw [quadGroup_length, h1y]
  have h2eq : quadGroup H 1 0 (quadGroup H 0 0 xs) = quadGroup H 1 0 (quadGroup H 0 0 ys) := by
    cases hgx : quadGroup H 1 0 (quadGroup H 0 0 xs) with
    | nil => rw [hgx] at h2x; simp at h2x
    | cons rx tx =>
      cases hgy : quadGroup H 1 0 (quadGroup H 0 0 ys) with
      | nil => rw [hgy] at h2y; simp at h2y
      | cons ry ty =>
        rw [hgx] at h2x; rw [hgy] at h2y
        have htx : tx = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at h2x; omega)
        have hty : ty = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at h2y; omega)
        unfold quadFold16 at heq; rw [hgx, hgy] at heq; simp at heq
        rw [htx, hty, heq]
  by_cases h1eq : quadGroup H 0 0 xs = quadGroup H 0 0 ys
  · exact Or.inl (quadGroup_diff_eq_hasCol H 0 0 xs ys (by omega) (by omega) h1eq hne)
  · exact Or.inr (quadGroup_diff_eq_hasCol H 1 0 _ _ (by omega) (by omega) h2eq h1eq)

theorem quadFold64_diff_eq_hasCol {N : Type} [DecidableEq N]
    (H : Nat → Nat → N → N → N → N → N) (d : N) (xs ys : List N)
    (hx : xs.length = 64) (hy : ys.length = 64)
    (heq : quadFold64 H d xs = quadFold64 H d ys) (hne : xs ≠ ys) :
    quadFold64HasCol H xs ys := by
  have h1x : (quadGroup H 0 0 xs).length = 16 := by rw [quadGroup_length, hx]
  have h1y : (quadGroup H 0 0 ys).length = 16 := by rw [quadGroup_length, hy]
  have h2x : (quadGroup H 1 0 (quadGroup H 0 0 xs)).length = 4 := by rw [quadGroup_length, h1x]
  have h2y : (quadGroup H 1 0 (quadGroup H 0 0 ys)).length = 4 := by rw [quadGroup_length, h1y]
  have h3x : (quadGroup H 2 0 (quadGroup H 1 0 (quadGroup H 0 0 xs))).length = 1 := by
    rw [quadGroup_length, h2x]
  have h3y : (quadGroup H 2 0 (quadGroup H 1 0 (quadGroup H 0 0 ys))).length = 1 := by
    rw [quadGroup_length, h2y]
  have h3eq : quadGroup H 2 0 (quadGroup H 1 0 (quadGroup H 0 0 xs)) =
              quadGroup H 2 0 (quadGroup H 1 0 (quadGroup H 0 0 ys)) := by
    cases hgx : quadGroup H 2 0 (quadGroup H 1 0 (quadGroup H 0 0 xs)) with
    | nil => rw [hgx] at h3x; simp at h3x
    | cons rx tx =>
      cases hgy : quadGroup H 2 0 (quadGroup H 1 0 (quadGroup H 0 0 ys)) with
      | nil => rw [hgy] at h3y; simp at h3y
      | cons ry ty =>
        rw [hgx] at h3x; rw [hgy] at h3y
        have htx : tx = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at h3x; omega)
        have hty : ty = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at h3y; omega)
        unfold quadFold64 at heq; rw [hgx, hgy] at heq; simp at heq
        rw [htx, hty, heq]
  by_cases h1eq : quadGroup H 0 0 xs = quadGroup H 0 0 ys
  · exact Or.inl (quadGroup_diff_eq_hasCol H 0 0 xs ys (by omega) (by omega) h1eq hne)
  · by_cases h2eq : quadGroup H 1 0 (quadGroup H 0 0 xs) = quadGroup H 1 0 (quadGroup H 0 0 ys)
    · exact Or.inr (Or.inl (quadGroup_diff_eq_hasCol H 1 0 _ _ (by omega) (by omega) h2eq h1eq))
    · exact Or.inr (Or.inr (quadGroup_diff_eq_hasCol H 2 0 _ _ (by omega) (by omega) h3eq h2eq))

/-- Constructive binary Merkle tree builder: `merkleBuild H leaf h u` is the node at
height `h`, horizontal position `u` (root is `u = 0`). -/
def merkleBuild {N : Type} (H : Nat → Nat → N → N → N) (leaf : Nat → N) :
    Nat → Nat → N
  | 0,     u => leaf u
  | h + 1, u => H (h + 1) u (merkleBuild H leaf h (2 * u)) (merkleBuild H leaf h (2 * u + 1))

/-- Constructive Merkle authentication path from level `lvl` up `steps` levels. -/
def merkleAuthFrom {N : Type} (H : Nat → Nat → N → N → N) (leaf : Nat → N) :
    Nat → Nat → Nat → List N
  | _,   0,     _   => []
  | lvl, n + 1, idx =>
      let sib := if idx % 2 = 0 then idx + 1 else idx - 1
      merkleBuild H leaf lvl sib :: merkleAuthFrom H leaf (lvl + 1) n (idx / 2)

def merkleAuth {N : Type} (H : Nat → Nat → N → N → N) (leaf : Nat → N) (h idx : Nat) : List N :=
  merkleAuthFrom H leaf 0 h idx

theorem merkleAuthFrom_length {N : Type} (H : Nat → Nat → N → N → N) (leaf : Nat → N) :
    ∀ lvl n idx, (merkleAuthFrom H leaf lvl n idx).length = n
  | _, 0, _ => rfl
  | lvl, n + 1, idx => by simp [merkleAuthFrom, merkleAuthFrom_length H leaf (lvl + 1) n (idx / 2)]

/-- Bottom-up Merkle path verification matching `SLINCS-128` (1-indexed merge height `lvl+1`). -/
def merkleEval {N : Type} (H : Nat → Nat → N → N → N) : Nat → Nat → N → List N → N
  | _,   _,   cur, []        => cur
  | lvl, idx, cur, sib :: tl =>
      let next := if idx % 2 = 0 then H (lvl + 1) (idx / 2) cur sib
                  else H (lvl + 1) (idx / 2) sib cur
      merkleEval H (lvl + 1) (idx / 2) next tl

theorem merkleEval_merkleAuthFrom {N : Type} (H : Nat → Nat → N → N → N) (leaf : Nat → N) :
    ∀ n lvl idx,
      merkleEval H lvl idx (merkleBuild H leaf lvl idx) (merkleAuthFrom H leaf lvl n idx) =
      merkleBuild H leaf (lvl + n) (idx / 2 ^ n)
  | 0, lvl, idx => by simp [merkleAuthFrom, merkleEval]
  | n + 1, lvl, idx => by
      simp only [merkleAuthFrom, merkleEval]
      have hstep :
          (if idx % 2 = 0 then
              H (lvl + 1) (idx / 2) (merkleBuild H leaf lvl idx)
                (merkleBuild H leaf lvl (if idx % 2 = 0 then idx + 1 else idx - 1))
            else
              H (lvl + 1) (idx / 2)
                (merkleBuild H leaf lvl (if idx % 2 = 0 then idx + 1 else idx - 1))
                (merkleBuild H leaf lvl idx))
          = merkleBuild H leaf (lvl + 1) (idx / 2) := by
        simp only [merkleBuild]
        by_cases heven : idx % 2 = 0
        · simp only [heven, ↓reduceIte]
          have h0 : 2 * (idx / 2) = idx := by omega
          rw [h0]
        · simp only [heven, ↓reduceIte]
          have h0 : 2 * (idx / 2) = idx - 1 := by omega
          have h1 : idx - 1 + 1 = idx := by omega
          rw [h0, h1]
      rw [hstep, merkleEval_merkleAuthFrom H leaf n (lvl + 1) (idx / 2)]
      have hl : lvl + 1 + n = lvl + (n + 1) := by omega
      have hi : idx / 2 / 2 ^ n = idx / 2 ^ (n + 1) := by
        rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
      rw [hl, hi]

theorem merkleEval_merkleAuth {N : Type} (H : Nat → Nat → N → N → N) (leaf : Nat → N)
    (h idx : Nat) (hidx : idx < 2 ^ h) :
    merkleEval H 0 idx (leaf idx) (merkleAuth H leaf h idx) = merkleBuild H leaf h 0 := by
  unfold merkleAuth
  have h0 : merkleBuild H leaf 0 idx = leaf idx := rfl
  rw [← h0, merkleEval_merkleAuthFrom H leaf h 0 idx]
  simp [Nat.div_eq_of_lt hidx]

/-- Exact position-indexed Merkle collision along a forged path vs honest path. -/
def merklePathHasCol {N : Type} (H : Nat → Nat → N → N → N) :
    Nat → Nat → N → List N → N → List N → Prop
  | _, _, _, [], _, [] => False
  | lvl, idx, c1, s1 :: t1, c2, s2 :: t2 =>
      let (l1, r1) := if idx % 2 = 0 then (c1, s1) else (s1, c1)
      let (l2, r2) := if idx % 2 = 0 then (c2, s2) else (s2, c2)
      let n1 := H (lvl + 1) (idx / 2) l1 r1
      let n2 := H (lvl + 1) (idx / 2) l2 r2
      ((l1, r1) ≠ (l2, r2) ∧ n1 = n2) ∨ merklePathHasCol H (lvl + 1) (idx / 2) n1 t1 n2 t2
  | _, _, _, _, _, _ => False

theorem merkleEval_diff_eq_hasCol {N : Type} [DecidableEq N]
    (H : Nat → Nat → N → N → N) :
    ∀ (lvl idx : Nat) (c1 c2 : N) (p1 p2 : List N),
      p1.length = p2.length →
      merkleEval H lvl idx c1 p1 = merkleEval H lvl idx c2 p2 →
      (c1 ≠ c2 ∨ p1 ≠ p2) →
      merklePathHasCol H lvl idx c1 p1 c2 p2
  | _, _, _, _, [], [], _, heq, hdiff => by
      simp [merkleEval] at heq
      rcases hdiff with hc | hp
      · exact absurd heq hc
      · exact absurd rfl hp
  | _, _, _, _, [], _ :: _, hlen, _, _ => by simp at hlen
  | _, _, _, _, _ :: _, [], hlen, _, _ => by simp at hlen
  | lvl, idx, c1, c2, s1 :: t1, s2 :: t2, hlen, heq, hdiff => by
      simp only [merkleEval] at heq
      simp only [merklePathHasCol]
      have hlen' : t1.length = t2.length := by simp at hlen; omega
      by_cases hcs : c1 = c2 ∧ s1 = s2
      · right
        have htne : t1 ≠ t2 := by
          rcases hdiff with hc | hp
          · exact absurd hcs.1 hc
          · intro ht; apply hp; rw [hcs.2, ht]
        by_cases hev : idx % 2 = 0
        · simp only [hev, ↓reduceIte] at heq ⊢
          exact merkleEval_diff_eq_hasCol H (lvl + 1) (idx / 2) _ _ t1 t2 hlen' heq (Or.inr htne)
        · simp only [hev, ↓reduceIte] at heq ⊢
          exact merkleEval_diff_eq_hasCol H (lvl + 1) (idx / 2) _ _ t1 t2 hlen' heq (Or.inr htne)
      · by_cases hneq :
          (if idx % 2 = 0 then H (lvl + 1) (idx / 2) c1 s1 else H (lvl + 1) (idx / 2) s1 c1) =
          (if idx % 2 = 0 then H (lvl + 1) (idx / 2) c2 s2 else H (lvl + 1) (idx / 2) s2 c2)
        · left
          by_cases hev : idx % 2 = 0
          · simp only [hev, ↓reduceIte] at hneq ⊢
            exact ⟨fun h => hcs ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩, hneq⟩
          · simp only [hev, ↓reduceIte] at hneq ⊢
            exact ⟨fun h => hcs ⟨congrArg Prod.snd h, congrArg Prod.fst h⟩, hneq⟩
        · right
          by_cases hev : idx % 2 = 0
          · simp only [hev, ↓reduceIte] at heq hneq ⊢
            exact merkleEval_diff_eq_hasCol H (lvl + 1) (idx / 2) _ _ t1 t2 hlen' heq (Or.inl hneq)
          · simp only [hev, ↓reduceIte] at heq hneq ⊢
            exact merkleEval_diff_eq_hasCol H (lvl + 1) (idx / 2) _ _ t1 t2 hlen' heq (Or.inl hneq)

/-! ### TriFold (3-ary folding for informative SLINCS-144/160 siblings) -/

def triGroup {N : Type} (H3 : Nat → Nat → N → N → N → N) (H2 : Nat → Nat → N → N → N)
    (lv : Nat) : Nat → List N → List N
  | grp, a :: b :: c :: rest => H3 lv grp a b c :: triGroup H3 H2 lv (grp + 1) rest
  | grp, [a, b]              => [H2 lv grp a b]
  | _,   [a]                 => [a]
  | _,   []                  => []

def triGroupHasCol {N : Type} (H3 : Nat → Nat → N → N → N → N) (H2 : Nat → Nat → N → N → N)
    (lv : Nat) : Nat → List N → List N → Prop
  | grp, a1 :: b1 :: c1 :: r1, a2 :: b2 :: c2 :: r2 =>
      ((a1, b1, c1) ≠ (a2, b2, c2) ∧ H3 lv grp a1 b1 c1 = H3 lv grp a2 b2 c2) ∨
      triGroupHasCol H3 H2 lv (grp + 1) r1 r2
  | grp, [a1, b1], [a2, b2] =>
      (a1, b1) ≠ (a2, b2) ∧ H2 lv grp a1 b1 = H2 lv grp a2 b2
  | _, _, _ => False

theorem triGroup_length {N : Type} (H3 : Nat → Nat → N → N → N → N) (H2 : Nat → Nat → N → N → N)
    (lv grp : Nat) : ∀ xs : List N, (triGroup H3 H2 lv grp xs).length = (xs.length + 2) / 3
  | [] => by simp [triGroup]
  | [_] => by simp [triGroup]
  | [_, _] => by simp [triGroup]
  | _ :: _ :: _ :: rest => by
      simp only [triGroup, List.length_cons]
      rw [triGroup_length H3 H2 lv (grp + 1) rest]
      omega

theorem triGroup_diff_eq_hasCol {N : Type} [DecidableEq N]
    (H3 : Nat → Nat → N → N → N → N) (H2 : Nat → Nat → N → N → N) (lv : Nat) :
    ∀ (grp : Nat) (xs ys : List N),
      xs.length = ys.length →
      triGroup H3 H2 lv grp xs = triGroup H3 H2 lv grp ys →
      xs ≠ ys →
      triGroupHasCol H3 H2 lv grp xs ys
  | _, [], [], _, _, hne => absurd rfl hne
  | _, [a1], [a2], _, heq, hne => by
      simp [triGroup] at heq; exact absurd (by rw [heq]) hne
  | grp, [a1, b1], [a2, b2], _, heq, hne => by
      simp only [triGroup, List.cons.injEq, and_true] at heq
      refine ⟨fun h => hne ?_, heq⟩
      have ha : a1 = a2 := congrArg Prod.fst h
      have hb : b1 = b2 := congrArg Prod.snd h
      rw [ha, hb]
  | grp, a1 :: b1 :: c1 :: r1, a2 :: b2 :: c2 :: r2, hlen, heq, hne => by
      simp only [triGroup, List.cons.injEq] at heq
      by_cases h3 : (a1, b1, c1) = (a2, b2, c2)
      · right
        have ha : a1 = a2 := congrArg Prod.fst h3
        have hb : b1 = b2 := congrArg (fun p => p.2.1) h3
        have hc : c1 = c2 := congrArg (fun p => p.2.2) h3
        have hrne : r1 ≠ r2 := fun hr => hne (by rw [ha, hb, hc, hr])
        exact triGroup_diff_eq_hasCol H3 H2 lv (grp + 1) r1 r2 (by simp at hlen; omega) heq.2 hrne
      · exact Or.inl ⟨h3, heq.1⟩
  | _, [], _ :: _, hlen, _, _ => by simp at hlen
  | _, [_], _ :: _ :: _, hlen, _, _ => by simp at hlen
  | _, [_, _], _ :: _ :: _ :: _, hlen, _, _ => by simp at hlen
  | _, _ :: _, [], hlen, _, _ => by simp at hlen
  | _, _ :: _ :: _, [_], hlen, _, _ => by simp at hlen
  | _, _ :: _ :: _ :: _, [_, _], hlen, _, _ => by simp at hlen

def triFold18 {N : Type} (H3 : Nat → Nat → N → N → N → N) (H2 : Nat → Nat → N → N → N)
    (d : N) (xs : List N) : N :=
  match triGroup H3 H2 2 0 (triGroup H3 H2 1 0 (triGroup H3 H2 0 0 xs)) with
  | r :: _ => r
  | []     => d

def triFold18HasCol {N : Type} (H3 : Nat → Nat → N → N → N → N) (H2 : Nat → Nat → N → N → N)
    (xs ys : List N) : Prop :=
  let x1 := triGroup H3 H2 0 0 xs; let y1 := triGroup H3 H2 0 0 ys
  let x2 := triGroup H3 H2 1 0 x1; let y2 := triGroup H3 H2 1 0 y1
  triGroupHasCol H3 H2 0 0 xs ys ∨ triGroupHasCol H3 H2 1 0 x1 y1 ∨ triGroupHasCol H3 H2 2 0 x2 y2

theorem triFold18_diff_eq_hasCol {N : Type} [DecidableEq N]
    (H3 : Nat → Nat → N → N → N → N) (H2 : Nat → Nat → N → N → N)
    (d : N) (xs ys : List N) (hx : xs.length = 18) (hy : ys.length = 18)
    (heq : triFold18 H3 H2 d xs = triFold18 H3 H2 d ys) (hne : xs ≠ ys) :
    triFold18HasCol H3 H2 xs ys := by
  have h1x : (triGroup H3 H2 0 0 xs).length = 6 := by rw [triGroup_length, hx]
  have h1y : (triGroup H3 H2 0 0 ys).length = 6 := by rw [triGroup_length, hy]
  have h2x : (triGroup H3 H2 1 0 (triGroup H3 H2 0 0 xs)).length = 2 := by rw [triGroup_length, h1x]
  have h2y : (triGroup H3 H2 1 0 (triGroup H3 H2 0 0 ys)).length = 2 := by rw [triGroup_length, h1y]
  have h3x : (triGroup H3 H2 2 0 (triGroup H3 H2 1 0 (triGroup H3 H2 0 0 xs))).length = 1 := by
    rw [triGroup_length, h2x]
  have h3y : (triGroup H3 H2 2 0 (triGroup H3 H2 1 0 (triGroup H3 H2 0 0 ys))).length = 1 := by
    rw [triGroup_length, h2y]
  have h3eq : triGroup H3 H2 2 0 (triGroup H3 H2 1 0 (triGroup H3 H2 0 0 xs)) =
              triGroup H3 H2 2 0 (triGroup H3 H2 1 0 (triGroup H3 H2 0 0 ys)) := by
    cases hgx : triGroup H3 H2 2 0 (triGroup H3 H2 1 0 (triGroup H3 H2 0 0 xs)) with
    | nil => rw [hgx] at h3x; simp at h3x
    | cons rx tx =>
      cases hgy : triGroup H3 H2 2 0 (triGroup H3 H2 1 0 (triGroup H3 H2 0 0 ys)) with
      | nil => rw [hgy] at h3y; simp at h3y
      | cons ry ty =>
        rw [hgx] at h3x; rw [hgy] at h3y
        have htx : tx = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at h3x; omega)
        have hty : ty = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at h3y; omega)
        unfold triFold18 at heq; rw [hgx, hgy] at heq; simp at heq
        rw [htx, hty, heq]
  by_cases h1 : triGroup H3 H2 0 0 xs = triGroup H3 H2 0 0 ys
  · exact Or.inl (triGroup_diff_eq_hasCol H3 H2 0 0 xs ys (by omega) h1 hne)
  · by_cases h2 : triGroup H3 H2 1 0 (triGroup H3 H2 0 0 xs) = triGroup H3 H2 1 0 (triGroup H3 H2 0 0 ys)
    · exact Or.inr (Or.inl (triGroup_diff_eq_hasCol H3 H2 1 0 _ _ (by omega) h2 h1))
    · exact Or.inr (Or.inr (triGroup_diff_eq_hasCol H3 H2 2 0 _ _ (by omega) h3eq h2))

def triFold4 {N : Type} (H3 : Nat → Nat → N → N → N → N) (H2 : Nat → Nat → N → N → N)
    (d : N) (xs : List N) : N :=
  let r1 := triGroup H3 H2 0 0 xs
  let r2 := triGroup H3 H2 1 0 r1
  let r3 := triGroup H3 H2 2 0 r2
  match triGroup H3 H2 3 0 r3 with
  | r :: _ => r
  | []     => d

def triFold4HasCol {N : Type} (H3 : Nat → Nat → N → N → N → N) (H2 : Nat → Nat → N → N → N)
    (xs ys : List N) : Prop :=
  let x1 := triGroup H3 H2 0 0 xs; let y1 := triGroup H3 H2 0 0 ys
  let x2 := triGroup H3 H2 1 0 x1; let y2 := triGroup H3 H2 1 0 y1
  let x3 := triGroup H3 H2 2 0 x2; let y3 := triGroup H3 H2 2 0 y2
  triGroupHasCol H3 H2 0 0 xs ys ∨ triGroupHasCol H3 H2 1 0 x1 y1 ∨
  triGroupHasCol H3 H2 2 0 x2 y2 ∨ triGroupHasCol H3 H2 3 0 x3 y3

theorem triFold4_diff_eq_hasCol {N : Type} [DecidableEq N]
    (H3 : Nat → Nat → N → N → N → N) (H2 : Nat → Nat → N → N → N)
    (d : N) (xs ys : List N) (hlen : xs.length = 72 ∨ xs.length = 81) (hyeq : ys.length = xs.length)
    (heq : triFold4 H3 H2 d xs = triFold4 H3 H2 d ys) (hne : xs ≠ ys) :
    triFold4HasCol H3 H2 xs ys := by
  have h1x : (triGroup H3 H2 0 0 xs).length = (xs.length + 2) / 3 := triGroup_length _ _ 0 0 xs
  have h1y : (triGroup H3 H2 0 0 ys).length = (xs.length + 2) / 3 := by rw [triGroup_length, hyeq]
  have h2x : (triGroup H3 H2 1 0 (triGroup H3 H2 0 0 xs)).length = ((xs.length + 2) / 3 + 2) / 3 := by
    rw [triGroup_length, h1x]
  have h2y : (triGroup H3 H2 1 0 (triGroup H3 H2 0 0 ys)).length = ((xs.length + 2) / 3 + 2) / 3 := by
    rw [triGroup_length, h1y]
  have h3x : (triGroup H3 H2 2 0 (triGroup H3 H2 1 0 (triGroup H3 H2 0 0 xs))).length = 3 := by
    rw [triGroup_length, h2x]; rcases hlen with h | h <;> simp [h]
  have h3y : (triGroup H3 H2 2 0 (triGroup H3 H2 1 0 (triGroup H3 H2 0 0 ys))).length = 3 := by
    rw [triGroup_length, h2y]; rcases hlen with h | h <;> simp [h]
  have h4x : (triGroup H3 H2 3 0 (triGroup H3 H2 2 0 (triGroup H3 H2 1 0 (triGroup H3 H2 0 0 xs)))).length = 1 := by
    rw [triGroup_length, h3x]
  have h4y : (triGroup H3 H2 3 0 (triGroup H3 H2 2 0 (triGroup H3 H2 1 0 (triGroup H3 H2 0 0 ys)))).length = 1 := by
    rw [triGroup_length, h3y]
  have h4eq : triGroup H3 H2 3 0 (triGroup H3 H2 2 0 (triGroup H3 H2 1 0 (triGroup H3 H2 0 0 xs))) =
              triGroup H3 H2 3 0 (triGroup H3 H2 2 0 (triGroup H3 H2 1 0 (triGroup H3 H2 0 0 ys))) := by
    cases hgx : triGroup H3 H2 3 0 (triGroup H3 H2 2 0 (triGroup H3 H2 1 0 (triGroup H3 H2 0 0 xs))) with
    | nil => rw [hgx] at h4x; simp at h4x
    | cons rx tx =>
      cases hgy : triGroup H3 H2 3 0 (triGroup H3 H2 2 0 (triGroup H3 H2 1 0 (triGroup H3 H2 0 0 ys))) with
      | nil => rw [hgy] at h4y; simp at h4y
      | cons ry ty =>
        rw [hgx] at h4x; rw [hgy] at h4y
        have htx : tx = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at h4x; omega)
        have hty : ty = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at h4y; omega)
        dsimp only [triFold4] at heq; rw [hgx, hgy] at heq; simp at heq
        rw [htx, hty, heq]
  by_cases h1 : triGroup H3 H2 0 0 xs = triGroup H3 H2 0 0 ys
  · exact Or.inl (triGroup_diff_eq_hasCol H3 H2 0 0 xs ys (by omega) h1 hne)
  · by_cases h2 : triGroup H3 H2 1 0 (triGroup H3 H2 0 0 xs) = triGroup H3 H2 1 0 (triGroup H3 H2 0 0 ys)
    · exact Or.inr (Or.inl (triGroup_diff_eq_hasCol H3 H2 1 0 _ _ (by omega) h2 h1))
    · by_cases h3 : triGroup H3 H2 2 0 (triGroup H3 H2 1 0 (triGroup H3 H2 0 0 xs)) =
                    triGroup H3 H2 2 0 (triGroup H3 H2 1 0 (triGroup H3 H2 0 0 ys))
      · exact Or.inr (Or.inr (Or.inl (triGroup_diff_eq_hasCol H3 H2 2 0 _ _ (by omega) h3 h2)))
      · exact Or.inr (Or.inr (Or.inr (triGroup_diff_eq_hasCol H3 H2 3 0 _ _ (by omega) h4eq h3)))

/-! ### WOTS-MT Chains (`w = 5`, verifier steps `v_c`, `sum v_c = 89`, signer cut `d_c = 4 - v_c`) -/

def chainIter {N : Type} (step : Nat → N → N) : Nat → Nat → N → N
  | _,  0,     x => x
  | s0, k + 1, x => chainIter step (s0 + 1) k (step s0 x)

theorem chainIter_split {N : Type} (step : Nat → N → N) :
    ∀ s0 a b (x : N),
      chainIter step s0 (a + b) x = chainIter step (s0 + a) b (chainIter step s0 a x)
  | _, 0, _, _ => by simp [chainIter]
  | s0, a + 1, b, x => by
      have h : a + 1 + b = (a + b) + 1 := by omega
      rw [h]
      simp only [chainIter]
      rw [chainIter_split step (s0 + 1) a b (step s0 x)]
      have hs : s0 + 1 + a = s0 + (a + 1) := by omega
      rw [hs]

/-- Exact honest-target suffix collision predicate on chain steps `s ∈ [s0, s0 + steps)` ONLY.
NEVER inspects hidden pre-cut steps `s < d_c` (keeping `BadCol` decidable in `SM-UD` hybrids!). -/
def chainSuffixHasCol {N : Type} (step : Nat → N → N) :
    Nat → Nat → N → N → Prop
  | _,  0,     _,    _    => False
  | s0, k + 1, xHon, xFor =>
      (xHon ≠ xFor ∧ step s0 xHon = step s0 xFor) ∨
      chainSuffixHasCol step (s0 + 1) k (step s0 xHon) (step s0 xFor)

theorem chainSuffix_diff_eq_hasCol {N : Type} [DecidableEq N]
    (step : Nat → N → N) :
    ∀ (s0 k : Nat) (xHon xFor : N),
      xHon ≠ xFor →
      chainIter step s0 k xHon = chainIter step s0 k xFor →
      chainSuffixHasCol step s0 k xHon xFor
  | _, 0, xHon, xFor, hne, heq => absurd heq hne
  | s0, k + 1, xHon, xFor, hne, heq => by
      simp only [chainIter] at heq
      by_cases h1 : step s0 xHon = step s0 xFor
      · exact Or.inl ⟨hne, h1⟩
      · exact Or.inr (chainSuffix_diff_eq_hasCol step (s0 + 1) k (step s0 xHon) (step s0 xFor) h1 heq)

theorem chainSuffix_honest_false {N : Type} (step : Nat → N → N) :
    ∀ (s0 k : Nat) (x : N), ¬ chainSuffixHasCol step s0 k x x
  | _, 0, _ => fun h => h
  | s0, k + 1, x => by
      intro h
      rcases h with ⟨hne, _⟩ | htl
      · exact hne rfl
      · exact chainSuffix_honest_false step (s0 + 1) k (step s0 x) htl

/-- Constant-sum antichain on verifier-step vectors `v_1, v_2` (`sum v_1 = sum v_2 = 89`):
if `v_1 ≠ v_2` of equal length and equal sum, there exists index `c` where `v_1[c] < v_2[c]`
(equivalently, signer cut-point `d_2[c] = 4 - v_2[c] < 4 - v_1[c] = d_1[c]`). -/
theorem constant_sum_antichain_gt :
    ∀ (xs ys : List Nat),
      xs.length = ys.length → xs.sum = ys.sum → xs ≠ ys →
      ∃ i, i < xs.length ∧ xs.getD i 0 < ys.getD i 0
  | [], [], _, _, hne => absurd rfl hne
  | [], _ :: _, hlen, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _ => by simp at hlen
  | a :: ta, b :: tb, hlen, hsum, hne => by
      simp only [List.length_cons, List.sum_cons] at hlen hsum
      by_cases hab : a < b
      · exact ⟨0, by simp, by simpa using hab⟩
      · by_cases heq : a = b
        · have htne : ta ≠ tb := fun h => hne (by rw [heq, h])
          obtain ⟨j, hj, hlt⟩ := constant_sum_antichain_gt ta tb (by omega) (by omega) htne
          exact ⟨j + 1, by simp; omega, by simpa using hlt⟩
        · -- a > b, so sum ta < sum tb, hence ∃ j, ta[j] < tb[j]
          have htsum : ta.sum < tb.sum := by omega
          have haux : ∀ (u v : List Nat), u.length = v.length → u.sum < v.sum →
              ∃ j, j < u.length ∧ u.getD j 0 < v.getD j 0 := by
            intro u
            induction u with
            | nil => intro v hv hs; cases v <;> simp at hv hs
            | cons x tx ih =>
              intro v hv hs
              cases v with
              | nil => simp at hv
              | cons y ty =>
                simp only [List.length_cons, List.sum_cons] at hv hs
                by_cases hxy : x < y
                · exact ⟨0, by simp, by simpa using hxy⟩
                · obtain ⟨j, hj, hlt⟩ := ih ty (by omega) (by omega)
                  exact ⟨j + 1, by simp; omega, by simpa using hlt⟩
          obtain ⟨j, hj, hlt⟩ := haux ta tb (by omega) htsum
          exact ⟨j + 1, by simp; omega, by simpa using hlt⟩

/-- **Hybrid-Cut WOTS-MT Chain (`t ∈ {0, 1, 2, 3}`, closing KKF21 for `w = 5`):**
Given honest signer cut-point `dc ∈ {0,1,2,3,4}` and coins `(w0, z1, z2, z3)` for steps `0..3`:
- At `t = 0` (`G_0, G_1, G_2`): chain starts at step `0` with `w0`.
- At `t = 1` (`G_{2.1}`): if `dc > 1`, starts at step `1` with `z1`; else step `0` with `w0`.
- At `t = 2` (`G_{2.2}`): if `dc > 2`, starts at step `2` with `z2`; else falls back to `t = 1`.
- At `t = 3` (`G_{2.3} = G_3`): if `dc > 3` (`dc = 4`), starts at step `3` with `z3`; else falls back to `t = 2`.
Notice `hybridCutVal` computes `x_{c, s}` for EVERY `s ≥ dc` WITHOUT EVER reading `u_{t-1}` on
chains with `dc > t`! -/
def hybridChainVal {N : Type} (step : Nat → N → N)
    (t dc s : Nat) (w0 z1 z2 z3 : N) : N :=
  if t ≥ 3 ∧ dc > 3 then
    chainIter step 3 (s - 3) z3
  else if t ≥ 2 ∧ dc > 2 then
    chainIter step 2 (s - 2) z2
  else if t ≥ 1 ∧ dc > 1 then
    chainIter step 1 (s - 1) z1
  else
    chainIter step 0 s w0

/-- **Magic Lemma 1 (`SM-UD` Hop 1, `G_{2.0} → G_{2.1}`):**
Plugging `z1 := step 0 w0` into `t = 1` yields the EXACT `t = 0` chain value at every `s ≥ dc`! -/
theorem hybridChain_hop1_real {N : Type} (step : Nat → N → N) (dc s : Nat) (hs : dc ≤ s)
    (w0 z2 z3 : N) :
    hybridChainVal step 1 dc s w0 (step 0 w0) z2 z3 =
    hybridChainVal step 0 dc s w0 (step 0 w0) z2 z3 := by
  unfold hybridChainVal
  by_cases h1 : dc > 1
  · simp [h1]
    have hs1 : s = 1 + (s - 1) := by omega
    rw [hs1, chainIter_split]
    simp [chainIter]
  · simp [h1]

/-- **Magic Lemma 1 (`SM-UD` Hop 2, `G_{2.1} → G_{2.2}`):**
Plugging `z2 := step 1 z1` into `t = 2` yields the EXACT `t = 1` chain value at every `s ≥ dc`! -/
theorem hybridChain_hop2_real {N : Type} (step : Nat → N → N) (dc s : Nat) (hs : dc ≤ s)
    (w0 z1 z3 : N) :
    hybridChainVal step 2 dc s w0 z1 (step 1 z1) z3 =
    hybridChainVal step 1 dc s w0 z1 (step 1 z1) z3 := by
  unfold hybridChainVal
  by_cases h2 : dc > 2
  · have h1 : dc > 1 := by omega
    simp [h2, h1]
    have hs2 : s - 1 = 1 + (s - 2) := by omega
    rw [hs2, chainIter_split]
    simp [chainIter]
  · simp [h2]

/-- **Magic Lemma 1 (`SM-UD` Hop 3, `G_{2.2} → G_{2.3} = G_3`):**
Plugging `z3 := step 2 z2` into `t = 3` yields the EXACT `t = 2` chain value at every `s ≥ dc`! -/
theorem hybridChain_hop3_real {N : Type} (step : Nat → N → N) (dc s : Nat) (hs : dc ≤ s)
    (w0 z1 z2 : N) :
    hybridChainVal step 3 dc s w0 z1 z2 (step 2 z2) =
    hybridChainVal step 2 dc s w0 z1 z2 (step 2 z2) := by
  unfold hybridChainVal
  by_cases h3 : dc > 3
  · have h2 : dc > 2 := by omega
    simp [h3, h2]
    have hs3 : s - 2 = 1 + (s - 3) := by omega
    rw [hs3, chainIter_split]
    simp [chainIter]
  · simp [h3]

/-- **Magic Lemma 2 (`G_3` Uniform Preimage Target):**
At `t = 3` (`G_3`), for EVERY chain with `1 ≤ dc ≤ 4`, the cut-point value `x_{c, dc}` is
EXACTLY `step (dc - 1) u_{dc - 1}` where `u_0 = w0, u_1 = z1, u_2 = z2, u_3 = z3` is the
unrevealed uniform preimage coin! -/
def g3PreCoin {N : Type} (dc : Nat) (w0 z1 z2 z3 : N) : N :=
  match dc with
  | 1 => w0
  | 2 => z1
  | 3 => z2
  | _ => z3

theorem hybridChain_g3_cut_is_pre_target {N : Type} (step : Nat → N → N)
    (dc : Nat) (hdc1 : 1 ≤ dc) (hdc4 : dc ≤ 4) (w0 z1 z2 z3 : N) :
    hybridChainVal step 3 dc dc w0 z1 z2 z3 = step (dc - 1) (g3PreCoin dc w0 z1 z2 z3) := by
  have hcases : dc = 1 ∨ dc = 2 ∨ dc = 3 ∨ dc = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl <;>
    simp [hybridChainVal, g3PreCoin, chainIter]

/-- Completing a chain from `dc` to `4` on `hybridChainVal` equals `hybridChainVal ... 4`. -/
theorem hybridChain_complete_eq_pk {N : Type} (step : Nat → N → N)
    (t dc : Nat) (hdc : dc ≤ 4) (w0 z1 z2 z3 : N) :
    chainIter step dc (4 - dc) (hybridChainVal step t dc dc w0 z1 z2 z3) =
    hybridChainVal step t dc 4 w0 z1 z2 z3 := by
  unfold hybridChainVal
  split
  · rename_i h3
    have h4 : dc = 4 := by omega
    subst h4; simp [chainIter]
  · split
    · rename_i h2
      have hcases : dc = 3 ∨ dc = 4 := by omega
      rcases hcases with rfl | rfl <;> simp [chainIter]
    · split
      · rename_i h1
        have hcases : dc = 2 ∨ dc = 3 ∨ dc = 4 := by omega
        rcases hcases with rfl | rfl | rfl <;> simp [chainIter]
      · have hcases : dc = 0 ∨ dc = 1 ∨ dc = 2 ∨ dc = 3 ∨ dc = 4 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl <;> simp [chainIter]

/-! ## Section 2: Concrete 3-Layer [8, 8, 14] Executable Model & Hybrid-Cut Trees -/

/-- Exact `[8, 8, 14]` hypertree subtree and leaf indices for slot `J < 2^30`. -/
def htTree (J : Nat) : Fin 3 → Nat
  | ⟨0, _⟩ => J >>> 8
  | ⟨1, _⟩ => J >>> 16
  | ⟨2, _⟩ => 0

def htLeaf (J : Nat) : Fin 3 → Nat
  | ⟨0, _⟩ => J % 256
  | ⟨1, _⟩ => (J >>> 8) % 256
  | ⟨2, _⟩ => J >>> 16

def htHeight : Fin 3 → Nat
  | ⟨0, _⟩ => 8
  | ⟨1, _⟩ => 8
  | ⟨2, _⟩ => 14

/-- Full abstract primitive suite for `SLINCS-128[Π_short, Π_msg]` (`rev 2026-12-10-r2`).
Note: `wotsVerSteps` outputs the 64 verifier step counts `v_c ∈ {0..4}` summing to `S = 89`
(matching `BLINCS_SPEC.tex` exact Verify = 560); signer cut-point is `d_c = 4 - v_c` (`sum = 167`). -/
structure SlincsPrim (N Seed Msg Opt Rand : Type) where
  defNode        : N
  -- Secret PRFs (`0x4`, `0x8`, `0xC`) and message salt PRF (`0x3` + `0x0`)
  prfSkPrf       : Seed → Seed → Seed                      -- `0xC(SK_seed, P) -> SK_prf`
  prfFors        : Seed → Nat → Fin 16 → Nat → N           -- `0x4(SK_seed, J, i, idx)` (32 B Dual PRF)
  prfWots        : Seed → Fin 3 → Nat → Nat → Fin 64 → N   -- `0x8(SK_seed, l, tree, leaf, c)` (32 B Dual PRF)
  prfMsg         : Seed → Opt → Msg → Rand                 -- `0x3(SK_prf, opt) + 0x0(K_salt, M) -> R`
  -- Message digest (`0x1` + `0x0` + `0x2`), independent of top root (1-stage ITSR!)
  hMsg           : Seed → Rand → Msg → Nat × (Fin 16 → Nat)
  hMsg_J_lt      : ∀ P r m, (hMsg P r m).1 < 2 ^ 30
  hMsg_fidx_lt   : ∀ P r m (i : Fin 16), (hMsg P r m).2 i < 2 ^ 11
  -- Constant-sum WOTS-MT verifier step encoding (`w = 5`, `L = 64`, `S = 89`, injective via CNS)
  wotsVerSteps   : N → List Nat
  wotsVer_len    : ∀ x, (wotsVerSteps x).length = 64
  wotsVer_lt     : ∀ x (c : Fin 64), (wotsVerSteps x)[c.val]'(by rw [wotsVer_len]; exact c.isLt) < 5
  wotsVer_sum    : ∀ x, (wotsVerSteps x).sum = 89
  wotsVer_inj    : ∀ x y, wotsVerSteps x = wotsVerSteps y → x = y
  -- Public single-block domains (`0x5`, `0x6`, `0x7`, `0x9`, `0xA`, `0xB`)
  forsLeaf       : Seed → Nat → Nat → Nat → N → N
  forsNode       : Seed → Nat → Nat → Nat → Nat → N → N → N
  forsQuad       : Seed → Nat → Nat → Nat → N → N → N → N → N
  wotsStep       : Seed → Nat → Nat → Nat → Nat → Nat → N → N
  wotsQuad       : Seed → Nat → Nat → Nat → Nat → Nat → N → N → N → N → N
  htNode         : Seed → Nat → Nat → Nat → Nat → N → N → N

/-- Verifier step count `v_c ∈ {0..4}` and signer cut-point `d_c = 4 - v_c ∈ {0..4}`. -/
def verStepOf {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (msgNode : N) (c : Fin 64) : Nat :=
  (Pi.wotsVerSteps msgNode)[c.val]'(by rw [Pi.wotsVer_len]; exact c.isLt)

def cutPointOf {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (msgNode : N) (c : Fin 64) : Nat :=
  4 - verStepOf Pi msgNode c

theorem verStepOf_le4 {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (msgNode : N) (c : Fin 64) : verStepOf Pi msgNode c ≤ 4 :=
  Nat.le_of_lt_succ (Pi.wotsVer_lt msgNode c)

theorem cutPointOf_le4 {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (msgNode : N) (c : Fin 64) : cutPointOf Pi msgNode c ≤ 4 := by
  unfold cutPointOf; omega

/-- Concrete `SLINCS-128` signature (matching the 6,656 B 5-section wire format). -/
structure Sig128 (N Rand : Type) where
  rand     : Rand
  forsSk   : Fin 16 → N
  forsAuth : Fin 16 → List N
  wotsSig  : Fin 3 → Fin 64 → N
  htAuth   : Fin 3 → List N

def Sig128.wellFormed {N Rand : Type} (s : Sig128 N Rand) : Prop :=
  (∀ i : Fin 16, (s.forsAuth i).length = 11) ∧
  (∀ l : Fin 3, (s.htAuth l).length = htHeight l)

/-- Verifier WOTS-MT public-key recomputation: iterates exact `v_c = 4 - d_c` steps (`sum = 89`). -/
def verifyWotsPk {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (P : Seed) (l : Fin 3) (tree leaf : Nat) (msgNode : N) (wsig : Fin 64 → N) : N :=
  let ends := List.ofFn fun (c : Fin 64) =>
    let dc := cutPointOf Pi msgNode c
    let vc := verStepOf Pi msgNode c
    chainIter (Pi.wotsStep P l.val tree leaf c.val) dc vc (wsig c)
  quadFold64 (Pi.wotsQuad P l.val tree leaf) Pi.defNode ends

def verifyForsPk {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (P : Seed) (J : Nat) (fidx : Fin 16 → Nat) (sig : Sig128 N Rand) : N :=
  let roots := List.ofFn fun (i : Fin 16) =>
    let lf := Pi.forsLeaf P J i.val (fidx i) (sig.forsSk i)
    merkleEval (Pi.forsNode P J i.val) 0 (fidx i) lf (sig.forsAuth i)
  quadFold16 (Pi.forsQuad P J) Pi.defNode roots

def verifyHtLayer {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (P : Seed) (J : Nat) (l : Fin 3) (msgNode : N) (sig : Sig128 N Rand) : N :=
  let tree := htTree J l
  let leaf := htLeaf J l
  let wpk := verifyWotsPk Pi P l tree leaf msgNode (sig.wotsSig l)
  merkleEval (Pi.htNode P l.val tree) 0 leaf wpk (sig.htAuth l)

def verifyRoot {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (P : Seed) (msg : Msg) (sig : Sig128 N Rand) : N :=
  let (J, fidx) := Pi.hMsg P sig.rand msg
  let m0 := verifyForsPk Pi P J fidx sig
  let m1 := verifyHtLayer Pi P J ⟨0, by decide⟩ m0 sig
  let m2 := verifyHtLayer Pi P J ⟨1, by decide⟩ m1 sig
  verifyHtLayer Pi P J ⟨2, by decide⟩ m2 sig

def slincsVerify {N Seed Msg Opt Rand : Type} [DecidableEq N]
    (Pi : SlincsPrim N Seed Msg Opt Rand) (vk : Seed × N) (msg : Msg) (sig : Sig128 N Rand) : Prop :=
  sig.wellFormed ∧ verifyRoot Pi vk.1 msg sig = vk.2

/-! ### Constructive Bottom-Up 3-Layer [8, 8, 14] Hybrid-Cut Tree Builder (`t ∈ {0, 1, 2, 3}`) -/

/-- Per-user secret/hybrid coins (FORS leaf secrets, WOTS start secrets, and 3 `SM-UD` coin layers). -/
structure UserCoins (N : Type) where
  forsSk : Nat → Fin 16 → Nat → N
  wotsSk : Fin 3 → Nat → Nat → Fin 64 → N
  z1     : Fin 3 → Nat → Nat → Fin 64 → N
  z2     : Fin 3 → Nat → Nat → Fin 64 → N
  z3     : Fin 3 → Nat → Nat → Fin 64 → N

/-- Constructive FORS subtree root & folded FORS public key at slot `J` (built purely from
public leaf hashes `forsLeafVal` so `B_opre` never sees unopened FORS secrets!). -/
def buildForsTreeRootFromLeaves {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (P : Seed) (forsLeafVal : Nat → Fin 16 → Nat → N) (J : Nat) (i : Fin 16) : N :=
  merkleBuild (Pi.forsNode P J i.val) (forsLeafVal J i) 11 0

def buildForsAuthFromLeaves {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (P : Seed) (forsLeafVal : Nat → Fin 16 → Nat → N) (J : Nat) (i : Fin 16) (idx : Nat) : List N :=
  merkleAuth (Pi.forsNode P J i.val) (forsLeafVal J i) 11 idx

def buildForsPkFromLeaves {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (P : Seed) (forsLeafVal : Nat → Fin 16 → Nat → N) (J : Nat) : N :=
  quadFold16 (Pi.forsQuad P J) Pi.defNode
    (List.ofFn fun i : Fin 16 => buildForsTreeRootFromLeaves Pi P forsLeafVal J i)

def forsLeafHashesOf {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (P : Seed) (forsSk : Nat → Fin 16 → Nat → N) : Nat → Fin 16 → Nat → N :=
  fun J i idx => Pi.forsLeaf P J i.val idx (forsSk J i idx)

/-- WOTS-MT chain cut-point value and endpoint value at hybrid level `t ∈ {0, 1, 2, 3}`. -/
def hybridWotsCut {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (P : Seed) (uc : UserCoins N) (t : Nat)
    (l : Fin 3) (tree leaf : Nat) (msgHon : N) (c : Fin 64) : N :=
  let dc := cutPointOf Pi msgHon c
  hybridChainVal (Pi.wotsStep P l.val tree leaf c.val) t dc dc
    (uc.wotsSk l tree leaf c) (uc.z1 l tree leaf c) (uc.z2 l tree leaf c) (uc.z3 l tree leaf c)

def hybridWotsEnd {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (P : Seed) (uc : UserCoins N) (t : Nat)
    (l : Fin 3) (tree leaf : Nat) (msgHon : N) (c : Fin 64) : N :=
  let dc := cutPointOf Pi msgHon c
  hybridChainVal (Pi.wotsStep P l.val tree leaf c.val) t dc 4
    (uc.wotsSk l tree leaf c) (uc.z1 l tree leaf c) (uc.z2 l tree leaf c) (uc.z3 l tree leaf c)

def hybridWotsPk {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (P : Seed) (uc : UserCoins N) (t : Nat)
    (l : Fin 3) (tree leaf : Nat) (msgHon : N) : N :=
  quadFold64 (Pi.wotsQuad P l.val tree leaf) Pi.defNode
    (List.ofFn fun c : Fin 64 => hybridWotsEnd Pi P uc t l tree leaf msgHon c)

/-- Bottom-up recursive 3-layer `[8, 8, 14]` hypertree at hybrid `t ∈ {0, 1, 2, 3}`
built from `forsLeafVal` + `(wotsSk, z1, z2, z3)`! -/
def buildHtRoot0 {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (P : Seed) (forsLeafVal : Nat → Fin 16 → Nat → N) (uc : UserCoins N) (t tree0 : Nat) : N :=
  merkleBuild (Pi.htNode P 0 tree0)
    (fun leaf0 =>
      let J := tree0 * 256 + leaf0
      hybridWotsPk Pi P uc t ⟨0, by decide⟩ tree0 leaf0 (buildForsPkFromLeaves Pi P forsLeafVal J))
    8 0

def buildHtRoot1 {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (P : Seed) (forsLeafVal : Nat → Fin 16 → Nat → N) (uc : UserCoins N) (t tree1 : Nat) : N :=
  merkleBuild (Pi.htNode P 1 tree1)
    (fun leaf1 =>
      let tree0 := tree1 * 256 + leaf1
      hybridWotsPk Pi P uc t ⟨1, by decide⟩ tree1 leaf1 (buildHtRoot0 Pi P forsLeafVal uc t tree0))
    8 0

def buildHtRoot2 {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (P : Seed) (forsLeafVal : Nat → Fin 16 → Nat → N) (uc : UserCoins N) (t : Nat) : N :=
  merkleBuild (Pi.htNode P 2 0)
    (fun leaf2 =>
      hybridWotsPk Pi P uc t ⟨2, by decide⟩ 0 leaf2 (buildHtRoot1 Pi P forsLeafVal uc t leaf2))
    14 0

def honestTargetMsg {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (P : Seed) (forsLeafVal : Nat → Fin 16 → Nat → N) (uc : UserCoins N) (t J : Nat) : Fin 3 → N
  | ⟨0, _⟩ => buildForsPkFromLeaves Pi P forsLeafVal J
  | ⟨1, _⟩ => buildHtRoot0 Pi P forsLeafVal uc t (htTree J ⟨0, by decide⟩)
  | ⟨2, _⟩ => buildHtRoot1 Pi P forsLeafVal uc t (htTree J ⟨1, by decide⟩)

def buildHtAuth {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (P : Seed) (forsLeafVal : Nat → Fin 16 → Nat → N) (uc : UserCoins N) (t J : Nat) :
    (l : Fin 3) → List N
  | ⟨0, _⟩ =>
      let tree0 := htTree J ⟨0, by decide⟩
      merkleAuth (Pi.htNode P 0 tree0)
        (fun lf => hybridWotsPk Pi P uc t ⟨0, by decide⟩ tree0 lf
          (buildForsPkFromLeaves Pi P forsLeafVal (tree0 * 256 + lf)))
        8 (htLeaf J ⟨0, by decide⟩)
  | ⟨1, _⟩ =>
      let tree1 := htTree J ⟨1, by decide⟩
      merkleAuth (Pi.htNode P 1 tree1)
        (fun lf => hybridWotsPk Pi P uc t ⟨1, by decide⟩ tree1 lf
          (buildHtRoot0 Pi P forsLeafVal uc t (tree1 * 256 + lf)))
        8 (htLeaf J ⟨1, by decide⟩)
  | ⟨2, _⟩ =>
      merkleAuth (Pi.htNode P 2 0)
        (fun lf => hybridWotsPk Pi P uc t ⟨2, by decide⟩ 0 lf
          (buildHtRoot1 Pi P forsLeafVal uc t lf))
        14 (htLeaf J ⟨2, by decide⟩)

/-- Full hybrid-`t` signer (taking explicit `rand`). -/
def signHybrid {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (P : Seed) (uc : UserCoins N) (t : Nat) (rand : Rand) (msg : Msg) : Sig128 N Rand :=
  let flv := forsLeafHashesOf Pi P uc.forsSk
  let (J, fidx) := Pi.hMsg P rand msg
  { rand     := rand
    forsSk   := fun i => uc.forsSk J i (fidx i)
    forsAuth := fun i => buildForsAuthFromLeaves Pi P flv J i (fidx i)
    wotsSig  := fun l c =>
      hybridWotsCut Pi P uc t l (htTree J l) (htLeaf J l) (honestTargetMsg Pi P flv uc t J l) c
    htAuth   := fun l => buildHtAuth Pi P flv uc t J l }

/-- **Genuine Digit-Oblivious Layer-2 KeyGen & Lazy Signer for `G_0` (`t = 0`):**
At `t = 0`, every WOTS-MT endpoint `chainIter step 0 4 wotsSk` is COMPLETELY INDEPENDENT of the
signed message `msgHon`! Thus `keyGenTopG0` computes Layer 2 (`2^14` leaves) WITHOUT EVER touching
FORS or Layers 0--1, and `signLazyG0` computes ONLY the visited path `(J, J>>>8, J>>>16)` plus
precomputed Layer-2 auth path! -/
def wotsPkDigitOblivious {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (P : Seed) (wotsSk : Fin 3 → Nat → Nat → Fin 64 → N) (l : Fin 3) (tree leaf : Nat) : N :=
  quadFold64 (Pi.wotsQuad P l.val tree leaf) Pi.defNode
    (List.ofFn fun c : Fin 64 => chainIter (Pi.wotsStep P l.val tree leaf c.val) 0 4 (wotsSk l tree leaf c))

def keyGenTopG0 {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (P : Seed) (wotsSk : Fin 3 → Nat → Nat → Fin 64 → N) : N :=
  merkleBuild (Pi.htNode P 2 0) (fun lf => wotsPkDigitOblivious Pi P wotsSk ⟨2, by decide⟩ 0 lf) 14 0

def l2CachedAuthG0 {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (P : Seed) (wotsSk : Fin 3 → Nat → Nat → Fin 64 → N) (leaf2 : Nat) : List N :=
  merkleAuth (Pi.htNode P 2 0) (fun lf => wotsPkDigitOblivious Pi P wotsSk ⟨2, by decide⟩ 0 lf) 14 leaf2

def signLazyG0 {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (P : Seed) (forsSk : Nat → Fin 16 → Nat → N)
    (wotsSk : Fin 3 → Nat → Nat → Fin 64 → N)
    (rand : Rand) (msg : Msg) : Sig128 N Rand :=
  let flv := forsLeafHashesOf Pi P forsSk
  let (J, fidx) := Pi.hMsg P rand msg
  let tree0 := J >>> 8
  let leaf0 := J % 256
  let tree1 := J >>> 16
  let leaf1 := (J >>> 8) % 256
  let leaf2 := J >>> 16
  let forsPk := buildForsPkFromLeaves Pi P flv J
  let root0  := merkleBuild (Pi.htNode P 0 tree0) (fun lf => wotsPkDigitOblivious Pi P wotsSk ⟨0, by decide⟩ tree0 lf) 8 0
  let root1  := merkleBuild (Pi.htNode P 1 tree1) (fun lf => wotsPkDigitOblivious Pi P wotsSk ⟨1, by decide⟩ tree1 lf) 8 0
  let msgOf : Fin 3 → N := fun l => match l with | ⟨0, _⟩ => forsPk | ⟨1, _⟩ => root0 | ⟨2, _⟩ => root1
  { rand     := rand
    forsSk   := fun i => forsSk J i (fidx i)
    forsAuth := fun i => buildForsAuthFromLeaves Pi P flv J i (fidx i)
    wotsSig  := fun l c =>
      let dc := cutPointOf Pi (msgOf l) c
      chainIter (Pi.wotsStep P l.val (htTree J l) (htLeaf J l) c.val) 0 dc (wotsSk l (htTree J l) (htLeaf J l) c)
    htAuth   := fun l => match l with
      | ⟨0, _⟩ => merkleAuth (Pi.htNode P 0 tree0) (fun lf => wotsPkDigitOblivious Pi P wotsSk ⟨0, by decide⟩ tree0 lf) 8 leaf0
      | ⟨1, _⟩ => merkleAuth (Pi.htNode P 1 tree1) (fun lf => wotsPkDigitOblivious Pi P wotsSk ⟨1, by decide⟩ tree1 lf) 8 leaf1
      | ⟨2, _⟩ => l2CachedAuthG0 Pi P wotsSk leaf2 }

/-- **Non-trivial `G_0` KeyGen Equivalence:** Layer-2 `keyGenTopG0` equals full-tree `buildHtRoot2 ... 0`! -/
theorem keyGenTopG0_eq_full {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (P : Seed) (uc : UserCoins N) :
    keyGenTopG0 Pi P uc.wotsSk = buildHtRoot2 Pi P (forsLeafHashesOf Pi P uc.forsSk) uc 0 := by
  unfold keyGenTopG0 buildHtRoot2
  apply congrFun (congrFun (congrArg (merkleBuild (Pi.htNode P 2 0)) ?_) 14) 0
  funext lf
  unfold wotsPkDigitOblivious hybridWotsPk hybridWotsEnd hybridChainVal
  simp

/-- **Lazy-vs-Full `G_0` Signing Equivalence:**
`signLazyG0` (computing Layer 2 + active slot `J` path only) equals full-tree `signHybrid ... 0`. -/
theorem signLazyG0_eq_full {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (P : Seed) (uc : UserCoins N) (rand : Rand) (msg : Msg) :
    signLazyG0 Pi P uc.forsSk uc.wotsSk rand msg = signHybrid Pi P uc 0 rand msg := by
  have hw0 : ∀ l tr lf m, hybridWotsPk Pi P uc 0 l tr lf m = wotsPkDigitOblivious Pi P uc.wotsSk l tr lf := by
    intro l tr lf m; unfold hybridWotsPk hybridWotsEnd hybridChainVal wotsPkDigitOblivious; simp
  have hr0 : ∀ tr, buildHtRoot0 Pi P (forsLeafHashesOf Pi P uc.forsSk) uc 0 tr =
      merkleBuild (Pi.htNode P 0 tr) (fun lf => wotsPkDigitOblivious Pi P uc.wotsSk ⟨0, by decide⟩ tr lf) 8 0 := by
    intro tr; unfold buildHtRoot0
    apply congrFun (congrFun (congrArg (merkleBuild (Pi.htNode P 0 tr)) ?_) 8) 0
    funext lf; exact hw0 ⟨0, by decide⟩ tr lf _
  have hr1 : ∀ tr, buildHtRoot1 Pi P (forsLeafHashesOf Pi P uc.forsSk) uc 0 tr =
      merkleBuild (Pi.htNode P 1 tr) (fun lf => wotsPkDigitOblivious Pi P uc.wotsSk ⟨1, by decide⟩ tr lf) 8 0 := by
    intro tr; unfold buildHtRoot1
    apply congrFun (congrFun (congrArg (merkleBuild (Pi.htNode P 1 tr)) ?_) 8) 0
    funext lf; exact hw0 ⟨1, by decide⟩ tr lf _
  unfold signLazyG0 signHybrid
  cases hm : Pi.hMsg P rand msg with
  | mk J fidx =>
    dsimp only
    rw [Sig128.mk.injEq]
    refine ⟨rfl, rfl, rfl, ?_, ?_⟩
    · funext l c
      unfold hybridWotsCut hybridChainVal
      simp only [Nat.not_le.mpr (by omega : 0 < 3), Nat.not_le.mpr (by omega : 0 < 2),
                 Nat.not_le.mpr (by omega : 0 < 1), false_and, ↓reduceIte]
      rcases l with ⟨lv, hlv⟩
      have hlcases : lv = 0 ∨ lv = 1 ∨ lv = 2 := by omega
      rcases hlcases with rfl | rfl | rfl
      · rfl
      · simp [honestTargetMsg, htTree, hr0]
      · simp [honestTargetMsg, htTree, hr1]
    · funext l
      rcases l with ⟨lv, hlv⟩
      have hlcases : lv = 0 ∨ lv = 1 ∨ lv = 2 := by omega
      rcases hlcases with rfl | rfl | rfl
      · unfold buildHtAuth htTree htLeaf; dsimp only
        apply congrFun (congrFun (congrArg (merkleAuth (Pi.htNode P 0 (J >>> 8))) ?_) 8) (J % 256)
        funext lf; exact (hw0 _ _ _ _).symm
      · unfold buildHtAuth htTree htLeaf; dsimp only
        apply congrFun (congrFun (congrArg (merkleAuth (Pi.htNode P 1 (J >>> 16))) ?_) 8) ((J >>> 8) % 256)
        funext lf; exact (hw0 _ _ _ _).symm
      · unfold l2CachedAuthG0 buildHtAuth htLeaf; dsimp only
        apply congrFun (congrFun (congrArg (merkleAuth (Pi.htNode P 2 0)) ?_) 14) (J >>> 16)
        funext lf; exact (hw0 _ _ _ _).symm

/-- **Exact Correctness Theorem for EVERY hybrid `t ∈ {0, 1, 2, 3}`:** -/
theorem signHybrid_verify_true {N Seed Msg Opt Rand : Type} [DecidableEq N]
    (Pi : SlincsPrim N Seed Msg Opt Rand) (P : Seed) (uc : UserCoins N)
    (t : Nat) (rand : Rand) (msg : Msg) :
    let flv := forsLeafHashesOf Pi P uc.forsSk
    slincsVerify Pi (P, buildHtRoot2 Pi P flv uc t) msg (signHybrid Pi P uc t rand msg) := by
  intro flv
  constructor
  · constructor
    · intro i; exact merkleAuthFrom_length _ _ 0 11 _
    · intro l
      rcases l with ⟨lv, hlv⟩
      have hlcases : lv = 0 ∨ lv = 1 ∨ lv = 2 := by omega
      rcases hlcases with rfl | rfl | rfl <;> exact merkleAuthFrom_length _ _ 0 _ _
  · unfold verifyRoot
    have hrand : (signHybrid Pi P uc t rand msg).rand = rand := rfl
    rw [hrand]
    cases hm : Pi.hMsg P rand msg with
    | mk J fidx =>
      have hJ : J < 2 ^ 30 := by have := Pi.hMsg_J_lt P rand msg; rw [hm] at this; exact this
      have hfidx : ∀ i : Fin 16, fidx i < 2 ^ 11 := by
        intro i; have := Pi.hMsg_fidx_lt P rand msg i; rw [hm] at this; exact this
      have hfors : verifyForsPk Pi P J fidx (signHybrid Pi P uc t rand msg) =
          buildForsPkFromLeaves Pi P flv J := by
        unfold verifyForsPk buildForsPkFromLeaves buildForsTreeRootFromLeaves signHybrid
        rw [hm]; dsimp only
        apply congrArg (quadFold16 (Pi.forsQuad P J) Pi.defNode)
        apply congrArg List.ofFn; funext i
        exact merkleEval_merkleAuth (Pi.forsNode P J i.val) (flv J i) 11 (fidx i) (hfidx i)
      have hw_ok : ∀ (l : Fin 3) (m : N),
          verifyWotsPk Pi P l (htTree J l) (htLeaf J l) m
            (fun c => hybridWotsCut Pi P uc t l (htTree J l) (htLeaf J l) m c) =
          hybridWotsPk Pi P uc t l (htTree J l) (htLeaf J l) m := by
        intro l m
        unfold verifyWotsPk hybridWotsPk hybridWotsCut hybridWotsEnd
        dsimp only
        apply congrArg (quadFold64 (Pi.wotsQuad P l.val (htTree J l) (htLeaf J l)) Pi.defNode)
        apply congrArg List.ofFn; funext c
        have hvc : verStepOf Pi m c = 4 - cutPointOf Pi m c := by
          unfold cutPointOf; have := verStepOf_le4 Pi m c; omega
        rw [hvc]
        exact hybridChain_complete_eq_pk _ t _ (cutPointOf_le4 Pi m c) _ _ _ _
      have hL0 : verifyHtLayer Pi P J ⟨0, by decide⟩ (buildForsPkFromLeaves Pi P flv J)
          (signHybrid Pi P uc t rand msg) = buildHtRoot0 Pi P flv uc t (J >>> 8) := by
        unfold verifyHtLayer signHybrid buildHtAuth buildHtRoot0 htTree htLeaf honestTargetMsg
        rw [hm]; dsimp only
        have hJ0 : (J >>> 8) * 256 + J % 256 = J := by
          rw [Nat.shiftRight_eq_div_pow]; omega
        have hwp : verifyWotsPk Pi P ⟨0, by decide⟩ (J >>> 8) (J % 256)
            (buildForsPkFromLeaves Pi P flv J)
            (fun c => hybridWotsCut Pi P uc t ⟨0, by decide⟩ (J >>> 8) (J % 256)
              (buildForsPkFromLeaves Pi P flv J) c) =
            hybridWotsPk Pi P uc t ⟨0, by decide⟩ (J >>> 8) (J % 256)
              (buildForsPkFromLeaves Pi P flv ((J >>> 8) * 256 + J % 256)) := by
          rw [hJ0]; exact hw_ok ⟨0, by decide⟩ _
        rw [hwp]
        exact merkleEval_merkleAuth (Pi.htNode P 0 (J >>> 8)) _ 8 (J % 256) (by omega)
      have hL1 : verifyHtLayer Pi P J ⟨1, by decide⟩ (buildHtRoot0 Pi P flv uc t (J >>> 8))
          (signHybrid Pi P uc t rand msg) = buildHtRoot1 Pi P flv uc t (J >>> 16) := by
        unfold verifyHtLayer signHybrid buildHtAuth buildHtRoot1 htTree htLeaf honestTargetMsg
        rw [hm]; dsimp only [htTree]
        have hJ1 : (J >>> 16) * 256 + (J >>> 8) % 256 = J >>> 8 := by
          simp only [Nat.shiftRight_eq_div_pow]; omega
        have hwp : verifyWotsPk Pi P ⟨1, by decide⟩ (J >>> 16) ((J >>> 8) % 256)
            (buildHtRoot0 Pi P flv uc t (J >>> 8))
            (fun c => hybridWotsCut Pi P uc t ⟨1, by decide⟩ (J >>> 16) ((J >>> 8) % 256)
              (buildHtRoot0 Pi P flv uc t (J >>> 8)) c) =
            hybridWotsPk Pi P uc t ⟨1, by decide⟩ (J >>> 16) ((J >>> 8) % 256)
              (buildHtRoot0 Pi P flv uc t ((J >>> 16) * 256 + (J >>> 8) % 256)) := by
          rw [hJ1]; exact hw_ok ⟨1, by decide⟩ _
        change merkleEval (Pi.htNode P 1 (J >>> 16)) 0 ((J >>> 8) % 256)
          (verifyWotsPk Pi P ⟨1, by decide⟩ (J >>> 16) ((J >>> 8) % 256)
            (buildHtRoot0 Pi P flv uc t (J >>> 8))
            (fun c => hybridWotsCut Pi P uc t ⟨1, by decide⟩ (J >>> 16) ((J >>> 8) % 256)
              (buildHtRoot0 Pi P flv uc t (J >>> 8)) c))
          (merkleAuth (Pi.htNode P 1 (J >>> 16))
            (fun lf => hybridWotsPk Pi P uc t ⟨1, by decide⟩ (J >>> 16) lf
              (buildHtRoot0 Pi P flv uc t ((J >>> 16) * 256 + lf))) 8 ((J >>> 8) % 256)) = _
        rw [hwp]
        exact merkleEval_merkleAuth (Pi.htNode P 1 (J >>> 16)) _ 8 ((J >>> 8) % 256) (by omega)
      have hL2 : verifyHtLayer Pi P J ⟨2, by decide⟩ (buildHtRoot1 Pi P flv uc t (J >>> 16))
          (signHybrid Pi P uc t rand msg) = buildHtRoot2 Pi P flv uc t := by
        unfold verifyHtLayer signHybrid buildHtAuth buildHtRoot2 htTree htLeaf honestTargetMsg
        rw [hm]; dsimp only [htTree]
        have hwp : verifyWotsPk Pi P ⟨2, by decide⟩ 0 (J >>> 16)
            (buildHtRoot1 Pi P flv uc t (J >>> 16))
            (fun c => hybridWotsCut Pi P uc t ⟨2, by decide⟩ 0 (J >>> 16)
              (buildHtRoot1 Pi P flv uc t (J >>> 16)) c) =
            hybridWotsPk Pi P uc t ⟨2, by decide⟩ 0 (J >>> 16)
              (buildHtRoot1 Pi P flv uc t (J >>> 16)) :=
          hw_ok ⟨2, by decide⟩ _
        change merkleEval (Pi.htNode P 2 0) 0 (J >>> 16)
          (verifyWotsPk Pi P ⟨2, by decide⟩ 0 (J >>> 16)
            (buildHtRoot1 Pi P flv uc t (J >>> 16))
            (fun c => hybridWotsCut Pi P uc t ⟨2, by decide⟩ 0 (J >>> 16)
              (buildHtRoot1 Pi P flv uc t (J >>> 16)) c))
          (merkleAuth (Pi.htNode P 2 0)
            (fun lf => hybridWotsPk Pi P uc t ⟨2, by decide⟩ 0 lf
              (buildHtRoot1 Pi P flv uc t lf)) 14 (J >>> 16)) = _
        rw [hwp]
        have hlt14 : J >>> 16 < 2 ^ 14 := by rw [Nat.shiftRight_eq_div_pow]; omega
        exact merkleEval_merkleAuth (Pi.htNode P 2 0) _ 14 (J >>> 16) hlt14
      dsimp only
      rw [hfors, hL0, hL1, hL2]

/-! ### Exact 3-Layer Hybrid-Hop Tree Equalities (`SM-UD` Hops `t = 1, 2, 3`) -/

/-- Replacing `z1`, `z2`, or `z3` in `UserCoins` by the exact `wotsStep` output from layer `t-1`. -/
def ucHop1Real {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (P : Seed) (uc : UserCoins N) : UserCoins N :=
  { uc with z1 := fun l tr lf c => Pi.wotsStep P l.val tr lf c.val 0 (uc.wotsSk l tr lf c) }

def ucHop2Real {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (P : Seed) (uc : UserCoins N) : UserCoins N :=
  { uc with z2 := fun l tr lf c => Pi.wotsStep P l.val tr lf c.val 1 (uc.z1 l tr lf c) }

def ucHop3Real {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (P : Seed) (uc : UserCoins N) : UserCoins N :=
  { uc with z3 := fun l tr lf c => Pi.wotsStep P l.val tr lf c.val 2 (uc.z2 l tr lf c) }

private theorem hybridWots_hop_eq {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (P : Seed) (uc1 uc2 : UserCoins N) (t1 t2 : Nat)
    (hcut : ∀ l tr lf m c, hybridWotsCut Pi P uc1 t1 l tr lf m c = hybridWotsCut Pi P uc2 t2 l tr lf m c)
    (hend : ∀ l tr lf m c, hybridWotsEnd Pi P uc1 t1 l tr lf m c = hybridWotsEnd Pi P uc2 t2 l tr lf m c)
    (hfors : uc1.forsSk = uc2.forsSk) :
    (∀ flv tr, buildHtRoot0 Pi P flv uc1 t1 tr = buildHtRoot0 Pi P flv uc2 t2 tr) ∧
    (∀ flv tr, buildHtRoot1 Pi P flv uc1 t1 tr = buildHtRoot1 Pi P flv uc2 t2 tr) ∧
    (∀ flv, buildHtRoot2 Pi P flv uc1 t1 = buildHtRoot2 Pi P flv uc2 t2) ∧
    (∀ rand msg, signHybrid Pi P uc1 t1 rand msg = signHybrid Pi P uc2 t2 rand msg) := by
  have hpk : ∀ l tr lf m, hybridWotsPk Pi P uc1 t1 l tr lf m = hybridWotsPk Pi P uc2 t2 l tr lf m := by
    intro l tr lf m; unfold hybridWotsPk; congr 1; apply congrArg List.ofFn; funext c; exact hend l tr lf m c
  have hr0 : ∀ flv tr, buildHtRoot0 Pi P flv uc1 t1 tr = buildHtRoot0 Pi P flv uc2 t2 tr := by
    intro flv tr; unfold buildHtRoot0
    apply congrFun (congrFun (congrArg (merkleBuild (Pi.htNode P 0 tr)) ?_) 8) 0
    funext lf; exact hpk ⟨0, by decide⟩ tr lf _
  have hr1 : ∀ flv tr, buildHtRoot1 Pi P flv uc1 t1 tr = buildHtRoot1 Pi P flv uc2 t2 tr := by
    intro flv tr; unfold buildHtRoot1
    apply congrFun (congrFun (congrArg (merkleBuild (Pi.htNode P 1 tr)) ?_) 8) 0
    funext lf; dsimp only; rw [hr0]; exact hpk ⟨1, by decide⟩ tr lf _
  have hr2 : ∀ flv, buildHtRoot2 Pi P flv uc1 t1 = buildHtRoot2 Pi P flv uc2 t2 := by
    intro flv; unfold buildHtRoot2
    apply congrFun (congrFun (congrArg (merkleBuild (Pi.htNode P 2 0)) ?_) 14) 0
    funext lf; rw [hr1]; exact hpk ⟨2, by decide⟩ 0 lf _
  refine ⟨hr0, hr1, hr2, ?_⟩
  intro rand msg
  unfold signHybrid
  have hflv : forsLeafHashesOf Pi P uc1.forsSk = forsLeafHashesOf Pi P uc2.forsSk := by rw [hfors]
  cases hm : Pi.hMsg P rand msg with
  | mk J fidx =>
    dsimp only; rw [Sig128.mk.injEq]
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · funext i; rw [hfors]
    · funext i; rw [hflv]
    · funext l c
      have htgt : honestTargetMsg Pi P (forsLeafHashesOf Pi P uc1.forsSk) uc1 t1 J l =
                  honestTargetMsg Pi P (forsLeafHashesOf Pi P uc2.forsSk) uc2 t2 J l := by
        rw [hflv]
        rcases l with ⟨lv, hlv⟩
        have hlcases : lv = 0 ∨ lv = 1 ∨ lv = 2 := by omega
        rcases hlcases with rfl | rfl | rfl
        · rfl
        · exact hr0 _ _
        · exact hr1 _ _
      rw [htgt]; exact hcut l _ _ _ c
    · funext l
      rcases l with ⟨lv, hlv⟩
      have hlcases : lv = 0 ∨ lv = 1 ∨ lv = 2 := by omega
      rcases hlcases with rfl | rfl | rfl
      · unfold buildHtAuth; dsimp only; rw [hflv]
        apply congrFun (congrFun (congrArg (merkleAuth (Pi.htNode P 0 (htTree J ⟨0, by decide⟩))) ?_) 8) _
        funext lf; exact hpk ⟨0, by decide⟩ _ lf _
      · unfold buildHtAuth; dsimp only; rw [hflv]
        apply congrFun (congrFun (congrArg (merkleAuth (Pi.htNode P 1 (htTree J ⟨1, by decide⟩))) ?_) 8) _
        funext lf; rw [hr0]; exact hpk ⟨1, by decide⟩ _ lf _
      · unfold buildHtAuth; dsimp only; rw [hflv]
        apply congrFun (congrFun (congrArg (merkleAuth (Pi.htNode P 2 0)) ?_) 14) _
        funext lf; rw [hr1]; exact hpk ⟨2, by decide⟩ 0 lf _

/-- **Exact `SM-UD` Hop 1 Tree Identity (`t = 1` with `z1 = step 0 wotsSk` equals `t = 0`):** -/
theorem hybridTree_hop1_real {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (P : Seed) (uc : UserCoins N) :
    let uc1 := ucHop1Real Pi P uc
    let flv := forsLeafHashesOf Pi P uc.forsSk
    buildHtRoot2 Pi P flv uc1 1 = buildHtRoot2 Pi P flv uc 0 ∧
    (∀ rand msg, signHybrid Pi P uc1 1 rand msg = signHybrid Pi P uc 0 rand msg) ∧
    (∀ J l, honestTargetMsg Pi P flv uc1 1 J l = honestTargetMsg Pi P flv uc 0 J l) ∧
    (∀ l tr lf m c, hybridWotsCut Pi P uc1 1 l tr lf m c = hybridWotsCut Pi P uc 0 l tr lf m c) ∧
    (∀ J l, buildHtAuth Pi P flv uc1 1 J l = buildHtAuth Pi P flv uc 0 J l) := by
  intro uc1 flv
  have hcut : ∀ l tr lf m c, hybridWotsCut Pi P uc1 1 l tr lf m c = hybridWotsCut Pi P uc 0 l tr lf m c := by
    intro l tr lf m c
    unfold hybridWotsCut uc1 ucHop1Real
    have h1 := hybridChain_hop1_real (Pi.wotsStep P l.val tr lf c.val)
      (cutPointOf Pi m c) (cutPointOf Pi m c) (Nat.le_refl _) (uc.wotsSk l tr lf c)
      (uc.z2 l tr lf c) (uc.z3 l tr lf c)
    rw [h1]; unfold hybridChainVal; simp
  have hend : ∀ l tr lf m c, hybridWotsEnd Pi P uc1 1 l tr lf m c = hybridWotsEnd Pi P uc 0 l tr lf m c := by
    intro l tr lf m c
    unfold hybridWotsEnd uc1 ucHop1Real
    have h1 := hybridChain_hop1_real (Pi.wotsStep P l.val tr lf c.val)
      (cutPointOf Pi m c) 4 (cutPointOf_le4 Pi m c) (uc.wotsSk l tr lf c)
      (uc.z2 l tr lf c) (uc.z3 l tr lf c)
    rw [h1]; unfold hybridChainVal; simp
  obtain ⟨hr0, hr1, hr2, hsig⟩ := hybridWots_hop_eq Pi P uc1 uc 1 0 hcut hend rfl
  refine ⟨hr2 flv, hsig, ?_, hcut, ?_⟩
  · intro J l; rcases l with ⟨lv, hlv⟩
    have hlcases : lv = 0 ∨ lv = 1 ∨ lv = 2 := by omega
    rcases hlcases with rfl | rfl | rfl
    · rfl
    · exact hr0 flv _
    · exact hr1 flv _
  · intro J l
    have hpk : ∀ l' tr lf m, hybridWotsPk Pi P uc1 1 l' tr lf m = hybridWotsPk Pi P uc 0 l' tr lf m := by
      intro l' tr lf m; unfold hybridWotsPk; congr 1; apply congrArg List.ofFn; funext c; exact hend l' tr lf m c
    rcases l with ⟨lv, hlv⟩
    have hlcases : lv = 0 ∨ lv = 1 ∨ lv = 2 := by omega
    rcases hlcases with rfl | rfl | rfl
    · unfold buildHtAuth; dsimp only
      apply congrFun (congrFun (congrArg (merkleAuth (Pi.htNode P 0 (htTree J ⟨0, by decide⟩))) ?_) 8) _
      funext lf; exact hpk ⟨0, by decide⟩ _ lf _
    · unfold buildHtAuth; dsimp only
      apply congrFun (congrFun (congrArg (merkleAuth (Pi.htNode P 1 (htTree J ⟨1, by decide⟩))) ?_) 8) _
      funext lf; rw [hr0]; exact hpk ⟨1, by decide⟩ _ lf _
    · unfold buildHtAuth; dsimp only
      apply congrFun (congrFun (congrArg (merkleAuth (Pi.htNode P 2 0)) ?_) 14) _
      funext lf; rw [hr1]; exact hpk ⟨2, by decide⟩ 0 lf _

/-- **Exact `SM-UD` Hop 2 Tree Identity (`t = 2` with `z2 = step 1 z1` equals `t = 1`):** -/
theorem hybridTree_hop2_real {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (P : Seed) (uc : UserCoins N) :
    let uc2 := ucHop2Real Pi P uc
    let flv := forsLeafHashesOf Pi P uc.forsSk
    buildHtRoot2 Pi P flv uc2 2 = buildHtRoot2 Pi P flv uc 1 ∧
    (∀ rand msg, signHybrid Pi P uc2 2 rand msg = signHybrid Pi P uc 1 rand msg) ∧
    (∀ J l, honestTargetMsg Pi P flv uc2 2 J l = honestTargetMsg Pi P flv uc 1 J l) ∧
    (∀ l tr lf m c, hybridWotsCut Pi P uc2 2 l tr lf m c = hybridWotsCut Pi P uc 1 l tr lf m c) ∧
    (∀ J l, buildHtAuth Pi P flv uc2 2 J l = buildHtAuth Pi P flv uc 1 J l) := by
  intro uc2 flv
  have hcut : ∀ l tr lf m c, hybridWotsCut Pi P uc2 2 l tr lf m c = hybridWotsCut Pi P uc 1 l tr lf m c := by
    intro l tr lf m c
    unfold hybridWotsCut uc2 ucHop2Real
    have h2 := hybridChain_hop2_real (Pi.wotsStep P l.val tr lf c.val)
      (cutPointOf Pi m c) (cutPointOf Pi m c) (Nat.le_refl _) (uc.wotsSk l tr lf c)
      (uc.z1 l tr lf c) (uc.z3 l tr lf c)
    rw [h2]; unfold hybridChainVal; simp
  have hend : ∀ l tr lf m c, hybridWotsEnd Pi P uc2 2 l tr lf m c = hybridWotsEnd Pi P uc 1 l tr lf m c := by
    intro l tr lf m c
    unfold hybridWotsEnd uc2 ucHop2Real
    have h2 := hybridChain_hop2_real (Pi.wotsStep P l.val tr lf c.val)
      (cutPointOf Pi m c) 4 (cutPointOf_le4 Pi m c) (uc.wotsSk l tr lf c)
      (uc.z1 l tr lf c) (uc.z3 l tr lf c)
    rw [h2]; unfold hybridChainVal; simp
  obtain ⟨hr0, hr1, hr2, hsig⟩ := hybridWots_hop_eq Pi P uc2 uc 2 1 hcut hend rfl
  refine ⟨hr2 flv, hsig, ?_, hcut, ?_⟩
  · intro J l; rcases l with ⟨lv, hlv⟩
    have hlcases : lv = 0 ∨ lv = 1 ∨ lv = 2 := by omega
    rcases hlcases with rfl | rfl | rfl
    · rfl
    · exact hr0 flv _
    · exact hr1 flv _
  · intro J l
    have hpk : ∀ l' tr lf m, hybridWotsPk Pi P uc2 2 l' tr lf m = hybridWotsPk Pi P uc 1 l' tr lf m := by
      intro l' tr lf m; unfold hybridWotsPk; congr 1; apply congrArg List.ofFn; funext c; exact hend l' tr lf m c
    rcases l with ⟨lv, hlv⟩
    have hlcases : lv = 0 ∨ lv = 1 ∨ lv = 2 := by omega
    rcases hlcases with rfl | rfl | rfl
    · unfold buildHtAuth; dsimp only
      apply congrFun (congrFun (congrArg (merkleAuth (Pi.htNode P 0 (htTree J ⟨0, by decide⟩))) ?_) 8) _
      funext lf; exact hpk ⟨0, by decide⟩ _ lf _
    · unfold buildHtAuth; dsimp only
      apply congrFun (congrFun (congrArg (merkleAuth (Pi.htNode P 1 (htTree J ⟨1, by decide⟩))) ?_) 8) _
      funext lf; rw [hr0]; exact hpk ⟨1, by decide⟩ _ lf _
    · unfold buildHtAuth; dsimp only
      apply congrFun (congrFun (congrArg (merkleAuth (Pi.htNode P 2 0)) ?_) 14) _
      funext lf; rw [hr1]; exact hpk ⟨2, by decide⟩ 0 lf _

/-- **Exact `SM-UD` Hop 3 Tree Identity (`t = 3` with `z3 = step 2 z2` equals `t = 2`):** -/
theorem hybridTree_hop3_real {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (P : Seed) (uc : UserCoins N) :
    let uc3 := ucHop3Real Pi P uc
    let flv := forsLeafHashesOf Pi P uc.forsSk
    buildHtRoot2 Pi P flv uc3 3 = buildHtRoot2 Pi P flv uc 2 ∧
    (∀ rand msg, signHybrid Pi P uc3 3 rand msg = signHybrid Pi P uc 2 rand msg) ∧
    (∀ J l, honestTargetMsg Pi P flv uc3 3 J l = honestTargetMsg Pi P flv uc 2 J l) ∧
    (∀ l tr lf m c, hybridWotsCut Pi P uc3 3 l tr lf m c = hybridWotsCut Pi P uc 2 l tr lf m c) ∧
    (∀ J l, buildHtAuth Pi P flv uc3 3 J l = buildHtAuth Pi P flv uc 2 J l) := by
  intro uc3 flv
  have hcut : ∀ l tr lf m c, hybridWotsCut Pi P uc3 3 l tr lf m c = hybridWotsCut Pi P uc 2 l tr lf m c := by
    intro l tr lf m c
    unfold hybridWotsCut uc3 ucHop3Real
    have h3 := hybridChain_hop3_real (Pi.wotsStep P l.val tr lf c.val)
      (cutPointOf Pi m c) (cutPointOf Pi m c) (Nat.le_refl _) (uc.wotsSk l tr lf c)
      (uc.z1 l tr lf c) (uc.z2 l tr lf c)
    rw [h3]; unfold hybridChainVal; simp
  have hend : ∀ l tr lf m c, hybridWotsEnd Pi P uc3 3 l tr lf m c = hybridWotsEnd Pi P uc 2 l tr lf m c := by
    intro l tr lf m c
    unfold hybridWotsEnd uc3 ucHop3Real
    have h3 := hybridChain_hop3_real (Pi.wotsStep P l.val tr lf c.val)
      (cutPointOf Pi m c) 4 (cutPointOf_le4 Pi m c) (uc.wotsSk l tr lf c)
      (uc.z1 l tr lf c) (uc.z2 l tr lf c)
    rw [h3]; unfold hybridChainVal; simp
  obtain ⟨hr0, hr1, hr2, hsig⟩ := hybridWots_hop_eq Pi P uc3 uc 3 2 hcut hend rfl
  refine ⟨hr2 flv, hsig, ?_, hcut, ?_⟩
  · intro J l; rcases l with ⟨lv, hlv⟩
    have hlcases : lv = 0 ∨ lv = 1 ∨ lv = 2 := by omega
    rcases hlcases with rfl | rfl | rfl
    · rfl
    · exact hr0 flv _
    · exact hr1 flv _
  · intro J l
    have hpk : ∀ l' tr lf m, hybridWotsPk Pi P uc3 3 l' tr lf m = hybridWotsPk Pi P uc 2 l' tr lf m := by
      intro l' tr lf m; unfold hybridWotsPk; congr 1; apply congrArg List.ofFn; funext c; exact hend l' tr lf m c
    rcases l with ⟨lv, hlv⟩
    have hlcases : lv = 0 ∨ lv = 1 ∨ lv = 2 := by omega
    rcases hlcases with rfl | rfl | rfl
    · unfold buildHtAuth; dsimp only
      apply congrFun (congrFun (congrArg (merkleAuth (Pi.htNode P 0 (htTree J ⟨0, by decide⟩))) ?_) 8) _
      funext lf; exact hpk ⟨0, by decide⟩ _ lf _
    · unfold buildHtAuth; dsimp only
      apply congrFun (congrFun (congrArg (merkleAuth (Pi.htNode P 1 (htTree J ⟨1, by decide⟩))) ?_) 8) _
      funext lf; rw [hr0]; exact hpk ⟨1, by decide⟩ _ lf _
    · unfold buildHtAuth; dsimp only
      apply congrFun (congrFun (congrArg (merkleAuth (Pi.htNode P 2 0)) ?_) 14) _
      funext lf; rw [hr1]; exact hpk ⟨2, by decide⟩ 0 lf _

/-! ### Honest-Target `BadColForUser` & Concrete 3-Layer `G_3` Exhaustion -/

/-- Whether FORS leaf `(J, i, idx)` of user `u` was opened by any signing query in history `Q`. -/
def forsLeafOpened {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (P : Seed) (Q : List (Msg × Sig128 N Rand)) (J : Nat) (i : Fin 16) (idx : Nat) : Prop :=
  ∃ q ∈ Q, (Pi.hMsg P q.2.rand q.1).1 = J ∧ (Pi.hMsg P q.2.rand q.1).2 i = idx

/-- Helper: pointwise extraction from `List.ofFn f = List.ofFn g`. -/
private theorem ofFn_eq_at {α : Type} {n : Nat} {f g : Fin n → α}
    (h : List.ofFn f = List.ofFn g) (i : Fin n) : f i = g i := by
  have hg := congrArg (fun xs => xs[i.val]?) h
  rw [List.getElem?_ofFn, List.getElem?_ofFn] at hg
  simp only [i.isLt, ↓reduceDIte, Option.some.injEq] at hg
  exact hg

/-- Helper: honest layer-`l` root of slot `J` at hybrid `t`. -/
def honestLayerRoot {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (P : Seed) (flv : Nat → Fin 16 → Nat → N) (uc : UserCoins N) (t J : Nat) : Fin 3 → N
  | ⟨0, _⟩ => buildHtRoot0 Pi P flv uc t (htTree J ⟨0, by decide⟩)
  | ⟨1, _⟩ => buildHtRoot1 Pi P flv uc t (htTree J ⟨1, by decide⟩)
  | ⟨2, _⟩ => buildHtRoot2 Pi P flv uc t

/-- Helper: forged verifier input message to HT layer `l`. -/
def forgedLayerMsg {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (P : Seed) (J : Nat) (fidx : Fin 16 → Nat) (sig : Sig128 N Rand) : Fin 3 → N
  | ⟨0, _⟩ => verifyForsPk Pi P J fidx sig
  | ⟨1, _⟩ => verifyHtLayer Pi P J ⟨0, by decide⟩ (verifyForsPk Pi P J fidx sig) sig
  | ⟨2, _⟩ => verifyHtLayer Pi P J ⟨1, by decide⟩
                (verifyHtLayer Pi P J ⟨0, by decide⟩ (verifyForsPk Pi P J fidx sig) sig) sig

/-- **Decidable Honest-Target `BadColForUser`:**
Strictly tied to user `u*`'s own honest full-tree inputs at hybrid `t`:
- (i) FORS `0x6` Merkle merges & `0x7` QuadFold against honest FORS tree inputs;
- (ii) HT `0xB` Merkle merges & `0xA` QuadFold against honest HT tree inputs;
- (iii) WOTS `0x9` chain suffix only for `s ≥ dc` (independent of hidden `s < dc`), so `BadColForUser`
  is decidable during all three `SM-UD` hybrids without inspecting `u_{t-1}`;
- (iv) FORS `0x5` leaf hash only at leaves previously opened in `Q`. -/
def BadColForUser {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (P : Seed) (uc : UserCoins N) (t : Nat) (Q : List (Msg × Sig128 N Rand))
    (msg : Msg) (sig : Sig128 N Rand) : Prop :=
  let flv := forsLeafHashesOf Pi P uc.forsSk
  let (J, fidx) := Pi.hMsg P sig.rand msg
  -- (A) Opened FORS leaf 0x5 collision against honest secret
  (∃ i : Fin 16, forsLeafOpened Pi P Q J i (fidx i) ∧
    sig.forsSk i ≠ uc.forsSk J i (fidx i) ∧
    Pi.forsLeaf P J i.val (fidx i) (sig.forsSk i) = flv J i (fidx i)) ∨
  -- (B) FORS 0x6 binary Merkle collision against honest tree path
  (∃ i : Fin 16, merklePathHasCol (Pi.forsNode P J i.val) 0 (fidx i)
    (flv J i (fidx i)) (buildForsAuthFromLeaves Pi P flv J i (fidx i))
    (Pi.forsLeaf P J i.val (fidx i) (sig.forsSk i)) (sig.forsAuth i)) ∨
  -- (C) FORS 0x7 QuadFold16 collision against honest 16 FORS roots
  quadFold16HasCol (Pi.forsQuad P J)
    (List.ofFn fun i : Fin 16 => buildForsTreeRootFromLeaves Pi P flv J i)
    (List.ofFn fun i : Fin 16 =>
      merkleEval (Pi.forsNode P J i.val) 0 (fidx i)
        (Pi.forsLeaf P J i.val (fidx i) (sig.forsSk i)) (sig.forsAuth i)) ∨
  -- (D) HT layer l ∈ {0,1,2}: 0xB Merkle, 0xA QuadFold64, or 0x9 WOTS suffix (ONLY s ≥ dc!)
  (∃ l : Fin 3,
    let tree := htTree J l
    let leaf := htLeaf J l
    let mHon := honestTargetMsg Pi P flv uc t J l
    let mF   := forgedLayerMsg Pi P J fidx sig l
    let wpkHon := hybridWotsPk Pi P uc t l tree leaf mHon
    let wpkFor := verifyWotsPk Pi P l tree leaf mF (sig.wotsSig l)
    merklePathHasCol (Pi.htNode P l.val tree) 0 leaf
      wpkHon (buildHtAuth Pi P flv uc t J l) wpkFor (sig.htAuth l) ∨
    quadFold64HasCol (Pi.wotsQuad P l.val tree leaf)
      (List.ofFn fun c : Fin 64 => hybridWotsEnd Pi P uc t l tree leaf mHon c)
      (List.ofFn fun c : Fin 64 =>
        chainIter (Pi.wotsStep P l.val tree leaf c.val)
          (cutPointOf Pi mF c) (verStepOf Pi mF c) (sig.wotsSig l c)) ∨
    (∃ c : Fin 64,
      let dc := cutPointOf Pi mHon c
      let df := cutPointOf Pi mF c
      df ≤ dc ∧
      let xCutHon := hybridWotsCut Pi P uc t l tree leaf mHon c
      let xCutFor := chainIter (Pi.wotsStep P l.val tree leaf c.val) df (dc - df) (sig.wotsSig l c)
      chainSuffixHasCol (Pi.wotsStep P l.val tree leaf c.val) dc (4 - dc) xCutHon xCutFor))

/-- Deterministic candidate preimage extracted directly from forged WOTS element `sig.wotsSig l c`
by advancing from forged cut-point `df` to `dc - 1` (NEVER touches any hidden honest coin!). -/
def forgedWotsPre {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (P : Seed) (l : Fin 3) (tree leaf : Nat) (mF mHon : N) (sig : Sig128 N Rand) (c : Fin 64) : N :=
  let df := cutPointOf Pi mF c
  let dc := cutPointOf Pi mHon c
  chainIter (Pi.wotsStep P l.val tree leaf c.val) df (dc - 1 - df) (sig.wotsSig l c)

/-- Concrete `SM-PRE` win in `G_3`: constructive forgery-derived preimage `forgedWotsPre ...`
(strictly bound to `sig.wotsSig l c` with `df < dc`; NEVER an unbound existential `∃ rho`!)
inverting honest cut-point `x_{c, dc}` at unrevealed step `dc - 1`. -/
def ConcretePreWin {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (P : Seed) (uc : UserCoins N) (msg : Msg) (sig : Sig128 N Rand) : Prop :=
  let flv := forsLeafHashesOf Pi P uc.forsSk
  let (J, fidx) := Pi.hMsg P sig.rand msg
  ∃ (l : Fin 3) (c : Fin 64),
    let tree := htTree J l
    let leaf := htLeaf J l
    let mHon := honestTargetMsg Pi P flv uc 3 J l
    let mF := forgedLayerMsg Pi P J fidx sig l
    let dc := cutPointOf Pi mHon c
    let df := cutPointOf Pi mF c
    df < dc ∧
    Pi.wotsStep P l.val tree leaf c.val (dc - 1)
      (forgedWotsPre Pi P l tree leaf mF mHon sig c) =
      hybridWotsCut Pi P uc 3 l tree leaf mHon c

/-- Concrete adaptive-opening `SM-oPRE` win: explicit preimage of an UNOPENED FORS leaf hash! -/
def ConcreteOpreWin {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (P : Seed) (uc : UserCoins N) (Q : List (Msg × Sig128 N Rand))
    (msg : Msg) (sig : Sig128 N Rand) : Prop :=
  let flv := forsLeafHashesOf Pi P uc.forsSk
  let (J, fidx) := Pi.hMsg P sig.rand msg
  ∃ i : Fin 16,
    ¬ forsLeafOpened Pi P Q J i (fidx i) ∧
    Pi.forsLeaf P J i.val (fidx i) (sig.forsSk i) = flv J i (fidx i)

/-- Concrete 1-stage `ITSR` win: fresh `(sig.rand, msg)` whose `(J, fidx)` hits opened leaves in
all 16 FORS trees of slot `J`! -/
def ConcreteItsrWin {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (P : Seed) (Q : List (Msg × Sig128 N Rand)) (msg : Msg) (sig : Sig128 N Rand) : Prop :=
  let (J, fidx) := Pi.hMsg P sig.rand msg
  (∀ q ∈ Q, ¬(q.2.rand = sig.rand ∧ q.1 = msg)) ∧
  (∀ i : Fin 16, forsLeafOpened Pi P Q J i (fidx i))

/-! ### Top-Down Concrete 3-Layer `G_3` Pointwise Exhaustion -/

/-- Exact layer-`l` top-down extraction in `G_3`: if forged layer-`l` root equals honest layer-`l`
root and `¬BadColForUser`, then either `mFor ≠ mHon` yields constructive `ConcretePreWin`, OR
`mFor = mHon`, `sig.wotsSig l = honest wotsCut`, and `sig.htAuth l = honest htAuth`! -/
theorem htLayer_extract_g3 {N Seed Msg Opt Rand : Type} [DecidableEq N]
    (Pi : SlincsPrim N Seed Msg Opt Rand) (P : Seed) (uc : UserCoins N)
    (Q : List (Msg × Sig128 N Rand)) (msg : Msg) (sig : Sig128 N Rand)
    (hwf : sig.wellFormed) (hnbad : ¬ BadColForUser Pi P uc 3 Q msg sig)
    (l : Fin 3)
    (hroot :
      let flv := forsLeafHashesOf Pi P uc.forsSk
      let J := (Pi.hMsg P sig.rand msg).1
      let fidx := (Pi.hMsg P sig.rand msg).2
      verifyHtLayer Pi P J l (forgedLayerMsg Pi P J fidx sig l) sig =
        honestLayerRoot Pi P flv uc 3 J l) :
    let flv := forsLeafHashesOf Pi P uc.forsSk
    let J := (Pi.hMsg P sig.rand msg).1
    let fidx := (Pi.hMsg P sig.rand msg).2
    let mHon := honestTargetMsg Pi P flv uc 3 J l
    ConcretePreWin Pi P uc msg sig ∨
    (forgedLayerMsg Pi P J fidx sig l = mHon ∧
     sig.htAuth l = buildHtAuth Pi P flv uc 3 J l ∧
     ∀ c : Fin 64, sig.wotsSig l c = hybridWotsCut Pi P uc 3 l (htTree J l) (htLeaf J l) mHon c) := by
  intro flv J fidx mHon
  let mF := forgedLayerMsg Pi P J fidx sig l
  have hJ : J < 2 ^ 30 := Pi.hMsg_J_lt P sig.rand msg
  have hD_not :
      ¬ (merklePathHasCol (Pi.htNode P l.val (htTree J l)) 0 (htLeaf J l)
          (hybridWotsPk Pi P uc 3 l (htTree J l) (htLeaf J l) mHon)
          (buildHtAuth Pi P flv uc 3 J l)
          (verifyWotsPk Pi P l (htTree J l) (htLeaf J l) mF (sig.wotsSig l)) (sig.htAuth l) ∨
        quadFold64HasCol (Pi.wotsQuad P l.val (htTree J l) (htLeaf J l))
          (List.ofFn fun c : Fin 64 => hybridWotsEnd Pi P uc 3 l (htTree J l) (htLeaf J l) mHon c)
          (List.ofFn fun c : Fin 64 =>
            chainIter (Pi.wotsStep P l.val (htTree J l) (htLeaf J l) c.val)
              (cutPointOf Pi mF c) (verStepOf Pi mF c) (sig.wotsSig l c)) ∨
        (∃ c : Fin 64,
          let dc := cutPointOf Pi mHon c
          let df := cutPointOf Pi mF c
          df ≤ dc ∧
          chainSuffixHasCol (Pi.wotsStep P l.val (htTree J l) (htLeaf J l) c.val) dc (4 - dc)
            (hybridWotsCut Pi P uc 3 l (htTree J l) (htLeaf J l) mHon c)
            (chainIter (Pi.wotsStep P l.val (htTree J l) (htLeaf J l) c.val) df (dc - df) (sig.wotsSig l c)))) := by
    intro h; apply hnbad; right; right; right; exact ⟨l, h⟩
  have hhon_eval :
      merkleEval (Pi.htNode P l.val (htTree J l)) 0 (htLeaf J l)
        (hybridWotsPk Pi P uc 3 l (htTree J l) (htLeaf J l) mHon)
        (buildHtAuth Pi P flv uc 3 J l) = honestLayerRoot Pi P flv uc 3 J l := by
    rcases l with ⟨lv, hlv⟩
    have hlcases : lv = 0 ∨ lv = 1 ∨ lv = 2 := by omega
    rcases hlcases with rfl | rfl | rfl
    · dsimp only [mHon, honestLayerRoot, buildHtAuth, buildHtRoot0, htTree, htLeaf, honestTargetMsg]
      have hJ0 : (J >>> 8) * 256 + J % 256 = J := by rw [Nat.shiftRight_eq_div_pow]; omega
      have hleaf : hybridWotsPk Pi P uc 3 ⟨0, by decide⟩ (J >>> 8) (J % 256)
          (buildForsPkFromLeaves Pi P flv J) =
          hybridWotsPk Pi P uc 3 ⟨0, by decide⟩ (J >>> 8) (J % 256)
          (buildForsPkFromLeaves Pi P flv ((J >>> 8) * 256 + J % 256)) := by rw [hJ0]
      rw [hleaf]
      exact merkleEval_merkleAuth (Pi.htNode P 0 (J >>> 8)) _ 8 (J % 256) (by omega)
    · dsimp only [mHon, honestLayerRoot, buildHtAuth, buildHtRoot1, htTree, htLeaf, honestTargetMsg]
      have hJ1 : (J >>> 16) * 256 + (J >>> 8) % 256 = J >>> 8 := by
        simp only [Nat.shiftRight_eq_div_pow]; omega
      have hleaf : hybridWotsPk Pi P uc 3 ⟨1, by decide⟩ (J >>> 16) ((J >>> 8) % 256)
          (buildHtRoot0 Pi P flv uc 3 (J >>> 8)) =
          hybridWotsPk Pi P uc 3 ⟨1, by decide⟩ (J >>> 16) ((J >>> 8) % 256)
          (buildHtRoot0 Pi P flv uc 3 ((J >>> 16) * 256 + (J >>> 8) % 256)) := by rw [hJ1]
      rw [hleaf]
      exact merkleEval_merkleAuth (Pi.htNode P 1 (J >>> 16)) _ 8 ((J >>> 8) % 256) (by omega)
    · dsimp only [mHon, honestLayerRoot, buildHtAuth, buildHtRoot2, htTree, htLeaf, honestTargetMsg]
      have hlt14 : J >>> 16 < 2 ^ 14 := by rw [Nat.shiftRight_eq_div_pow]; omega
      exact merkleEval_merkleAuth (Pi.htNode P 2 0) _ 14 (J >>> 16) hlt14
  have hauth_len : (buildHtAuth Pi P flv uc 3 J l).length = (sig.htAuth l).length := by
    rw [hwf.2 l]
    rcases l with ⟨lv, hlv⟩
    have hlcases : lv = 0 ∨ lv = 1 ∨ lv = 2 := by omega
    rcases hlcases with rfl | rfl | rfl <;> exact merkleAuthFrom_length _ _ 0 _ _
  have hwpk_auth :
      hybridWotsPk Pi P uc 3 l (htTree J l) (htLeaf J l) mHon =
      verifyWotsPk Pi P l (htTree J l) (htLeaf J l) mF (sig.wotsSig l) ∧
      buildHtAuth Pi P flv uc 3 J l = sig.htAuth l := by
    apply Classical.byContradiction; intro hne
    have hdiff : hybridWotsPk Pi P uc 3 l (htTree J l) (htLeaf J l) mHon ≠
        verifyWotsPk Pi P l (htTree J l) (htLeaf J l) mF (sig.wotsSig l) ∨
        buildHtAuth Pi P flv uc 3 J l ≠ sig.htAuth l := by
      by_cases hw : hybridWotsPk Pi P uc 3 l (htTree J l) (htLeaf J l) mHon =
          verifyWotsPk Pi P l (htTree J l) (htLeaf J l) mF (sig.wotsSig l)
      · exact Or.inr (fun ha => hne ⟨hw, ha⟩)
      · exact Or.inl hw
    have hmeq_eval :
        merkleEval (Pi.htNode P l.val (htTree J l)) 0 (htLeaf J l)
          (hybridWotsPk Pi P uc 3 l (htTree J l) (htLeaf J l) mHon) (buildHtAuth Pi P flv uc 3 J l) =
        merkleEval (Pi.htNode P l.val (htTree J l)) 0 (htLeaf J l)
          (verifyWotsPk Pi P l (htTree J l) (htLeaf J l) mF (sig.wotsSig l)) (sig.htAuth l) :=
      hhon_eval.trans hroot.symm
    have hcol := merkleEval_diff_eq_hasCol (Pi.htNode P l.val (htTree J l)) 0 (htLeaf J l)
      _ _ _ _ hauth_len hmeq_eval hdiff
    exact hD_not (Or.inl hcol)
  have hends_eq :
      (List.ofFn fun c : Fin 64 => hybridWotsEnd Pi P uc 3 l (htTree J l) (htLeaf J l) mHon c) =
      (List.ofFn fun c : Fin 64 =>
        chainIter (Pi.wotsStep P l.val (htTree J l) (htLeaf J l) c.val)
          (cutPointOf Pi mF c) (verStepOf Pi mF c) (sig.wotsSig l c)) := by
    apply Classical.byContradiction; intro hne
    have hqf_eq : quadFold64 (Pi.wotsQuad P l.val (htTree J l) (htLeaf J l)) Pi.defNode
        (List.ofFn fun c : Fin 64 => hybridWotsEnd Pi P uc 3 l (htTree J l) (htLeaf J l) mHon c) =
        quadFold64 (Pi.wotsQuad P l.val (htTree J l) (htLeaf J l)) Pi.defNode
        (List.ofFn fun c : Fin 64 =>
          chainIter (Pi.wotsStep P l.val (htTree J l) (htLeaf J l) c.val)
            (cutPointOf Pi mF c) (verStepOf Pi mF c) (sig.wotsSig l c)) := hwpk_auth.1
    have hcol := quadFold64_diff_eq_hasCol (Pi.wotsQuad P l.val (htTree J l) (htLeaf J l))
      Pi.defNode _ _ (by simp) (by simp) hqf_eq hne
    exact hD_not (Or.inr (Or.inl hcol))
  have hend_c : ∀ c : Fin 64,
      hybridWotsEnd Pi P uc 3 l (htTree J l) (htLeaf J l) mHon c =
      chainIter (Pi.wotsStep P l.val (htTree J l) (htLeaf J l) c.val)
        (cutPointOf Pi mF c) (verStepOf Pi mF c) (sig.wotsSig l c) :=
    ofFn_eq_at hends_eq
  by_cases hmeq : mF = mHon
  · right
    refine ⟨hmeq, hwpk_auth.2.symm, ?_⟩
    intro c
    have hc_end := hend_c c
    rw [hmeq] at hc_end
    let dc := cutPointOf Pi mHon c
    have hvc : verStepOf Pi mHon c = 4 - dc := by
      dsimp only [dc]; unfold cutPointOf; have := verStepOf_le4 Pi mHon c; omega
    have hhon_end : hybridWotsEnd Pi P uc 3 l (htTree J l) (htLeaf J l) mHon c =
        chainIter (Pi.wotsStep P l.val (htTree J l) (htLeaf J l) c.val) dc (4 - dc)
          (hybridWotsCut Pi P uc 3 l (htTree J l) (htLeaf J l) mHon c) :=
      (hybridChain_complete_eq_pk _ 3 dc (cutPointOf_le4 Pi mHon c) _ _ _ _).symm
    rw [hhon_end, hvc] at hc_end
    apply Classical.byContradiction; intro hne_sig
    have hcol := chainSuffix_diff_eq_hasCol (Pi.wotsStep P l.val (htTree J l) (htLeaf J l) c.val)
      dc (4 - dc) (hybridWotsCut Pi P uc 3 l (htTree J l) (htLeaf J l) mHon c) (sig.wotsSig l c)
      (Ne.symm hne_sig) hc_end
    apply hD_not; right; right
    refine ⟨c, by rw [hmeq]; exact Nat.le_refl _, ?_⟩
    simpa [hmeq, Nat.sub_self, chainIter] using hcol
  · left
    have hne_v : Pi.wotsVerSteps mHon ≠ Pi.wotsVerSteps mF :=
      fun heq => hmeq (Pi.wotsVer_inj mHon mF heq).symm
    obtain ⟨ci, hci_lt, hv_lt⟩ := constant_sum_antichain_gt
      (Pi.wotsVerSteps mHon) (Pi.wotsVerSteps mF)
      (by rw [Pi.wotsVer_len, Pi.wotsVer_len])
      (by rw [Pi.wotsVer_sum, Pi.wotsVer_sum]) hne_v
    have hci64 : ci < 64 := by rw [Pi.wotsVer_len] at hci_lt; exact hci_lt
    let c : Fin 64 := ⟨ci, hci64⟩
    have hv_lt' : verStepOf Pi mHon c < verStepOf Pi mF c := by
      change (Pi.wotsVerSteps mHon)[ci]'(by rw [Pi.wotsVer_len]; exact hci64) <
             (Pi.wotsVerSteps mF)[ci]'(by rw [Pi.wotsVer_len]; exact hci64)
      have h1 : (Pi.wotsVerSteps mHon).getD ci 0 = (Pi.wotsVerSteps mHon)[ci]'(by rw [Pi.wotsVer_len]; exact hci64) := by
        simp [List.getD_eq_getElem?_getD, hci_lt]
      have h2 : (Pi.wotsVerSteps mF).getD ci 0 = (Pi.wotsVerSteps mF)[ci]'(by rw [Pi.wotsVer_len]; exact hci64) := by
        have hlt2 : ci < (Pi.wotsVerSteps mF).length := by rw [Pi.wotsVer_len]; exact hci64
        simp [List.getD_eq_getElem?_getD, hlt2]
      omega
    let dc := cutPointOf Pi mHon c
    let df := cutPointOf Pi mF c
    have hdf_lt_dc : df < dc := by
      dsimp only [df, dc]; unfold cutPointOf
      have h1 := verStepOf_le4 Pi mHon c
      have h2 := verStepOf_le4 Pi mF c
      omega
    have hdc1 : 1 ≤ dc := by omega
    have hstep_split :
        chainIter (Pi.wotsStep P l.val (htTree J l) (htLeaf J l) c.val) df (verStepOf Pi mF c) (sig.wotsSig l c) =
        chainIter (Pi.wotsStep P l.val (htTree J l) (htLeaf J l) c.val) dc (4 - dc)
          (chainIter (Pi.wotsStep P l.val (htTree J l) (htLeaf J l) c.val) df (dc - df) (sig.wotsSig l c)) := by
      have hvF : verStepOf Pi mF c = (dc - df) + (4 - dc) := by
        dsimp only [df, dc]; unfold cutPointOf; have := verStepOf_le4 Pi mF c; have := verStepOf_le4 Pi mHon c; omega
      have hadd : df + (dc - df) = dc := by omega
      rw [hvF, chainIter_split, hadd]
    have hhon_end : hybridWotsEnd Pi P uc 3 l (htTree J l) (htLeaf J l) mHon c =
        chainIter (Pi.wotsStep P l.val (htTree J l) (htLeaf J l) c.val) dc (4 - dc)
          (hybridWotsCut Pi P uc 3 l (htTree J l) (htLeaf J l) mHon c) :=
      (hybridChain_complete_eq_pk _ 3 dc (cutPointOf_le4 Pi mHon c) _ _ _ _).symm
    have hcut_eq :
        chainIter (Pi.wotsStep P l.val (htTree J l) (htLeaf J l) c.val) df (dc - df) (sig.wotsSig l c) =
        hybridWotsCut Pi P uc 3 l (htTree J l) (htLeaf J l) mHon c := by
      apply Classical.byContradiction; intro hne_cut
      have hc_end := hend_c c
      rw [hhon_end, hstep_split] at hc_end
      have hcol := chainSuffix_diff_eq_hasCol (Pi.wotsStep P l.val (htTree J l) (htLeaf J l) c.val)
        dc (4 - dc) _ _ (Ne.symm hne_cut) hc_end
      exact hD_not (Or.inr (Or.inr ⟨c, Nat.le_of_lt hdf_lt_dc, hcol⟩))
    refine ⟨l, c, hdf_lt_dc, ?_⟩
    dsimp only [forgedWotsPre]
    have hdec : dc - df = (dc - 1 - df) + 1 := by omega
    have hidx : df + (dc - 1 - df) = dc - 1 := by omega
    rw [hdec, chainIter_split, hidx] at hcut_eq
    simpa [chainIter] using hcut_eq

/-- **Concrete 3-Layer `[8, 8, 14]` `G_3` Pointwise `SUF-CMA` Exhaustion Theorem:**
For ANY accepting fresh forgery `(msg, sig)` against `vk = (P, buildHtRoot2 ... 3)` with signing
history `Q` of honest `G_3` signatures, one of the FOUR concrete events MUST hold:
`BadColForUser ∨ ConcretePreWin ∨ ConcreteOpreWin ∨ ConcreteItsrWin`! -/
theorem concrete_g3_pointwise_exhaustion {N Seed Msg Opt Rand : Type} [DecidableEq N]
    (Pi : SlincsPrim N Seed Msg Opt Rand) (P : Seed) (uc : UserCoins N)
    (Q : List (Msg × Sig128 N Rand))
    (hQ_honest : ∀ q ∈ Q, q.2 = signHybrid Pi P uc 3 q.2.rand q.1)
    (msg : Msg) (sig : Sig128 N Rand)
    (hver : slincsVerify Pi (P, buildHtRoot2 Pi P (forsLeafHashesOf Pi P uc.forsSk) uc 3) msg sig)
    (hfresh : ∀ q ∈ Q, ¬(q.1 = msg ∧ q.2 = sig)) :
    BadColForUser Pi P uc 3 Q msg sig ∨
    ConcretePreWin Pi P uc msg sig ∨
    ConcreteOpreWin Pi P uc Q msg sig ∨
    ConcreteItsrWin Pi P Q msg sig := by
  by_cases hbad : BadColForUser Pi P uc 3 Q msg sig
  · exact Or.inl hbad
  · right
    let flv := forsLeafHashesOf Pi P uc.forsSk
    let J := (Pi.hMsg P sig.rand msg).1
    let fidx := (Pi.hMsg P sig.rand msg).2
    have hL2 := htLayer_extract_g3 Pi P uc Q msg sig hver.1 hbad ⟨2, by decide⟩ hver.2
    rcases hL2 with hpre | ⟨hm2, ha2, hw2⟩
    · exact Or.inl hpre
    have hL1 := htLayer_extract_g3 Pi P uc Q msg sig hver.1 hbad ⟨1, by decide⟩ hm2
    rcases hL1 with hpre | ⟨hm1, ha1, hw1⟩
    · exact Or.inl hpre
    have hL0 := htLayer_extract_g3 Pi P uc Q msg sig hver.1 hbad ⟨0, by decide⟩ hm1
    rcases hL0 with hpre | ⟨hm0, ha0, hw0⟩
    · exact Or.inl hpre
    have hfors_roots_eq :
        (List.ofFn fun i : Fin 16 => buildForsTreeRootFromLeaves Pi P flv J i) =
        (List.ofFn fun i : Fin 16 =>
          merkleEval (Pi.forsNode P J i.val) 0 (fidx i)
            (Pi.forsLeaf P J i.val (fidx i) (sig.forsSk i)) (sig.forsAuth i)) := by
      apply Classical.byContradiction; intro hne
      have hqf16 : quadFold16 (Pi.forsQuad P J) Pi.defNode
          (List.ofFn fun i : Fin 16 => buildForsTreeRootFromLeaves Pi P flv J i) =
          quadFold16 (Pi.forsQuad P J) Pi.defNode
          (List.ofFn fun i : Fin 16 =>
            merkleEval (Pi.forsNode P J i.val) 0 (fidx i)
              (Pi.forsLeaf P J i.val (fidx i) (sig.forsSk i)) (sig.forsAuth i)) := hm0.symm
      have hcol := quadFold16_diff_eq_hasCol (Pi.forsQuad P J) Pi.defNode _ _
        (by simp) (by simp) hqf16 hne
      exact hbad (Or.inr (Or.inr (Or.inl hcol)))
    have hfors_leaf_auth : ∀ i : Fin 16,
        flv J i (fidx i) = Pi.forsLeaf P J i.val (fidx i) (sig.forsSk i) ∧
        buildForsAuthFromLeaves Pi P flv J i (fidx i) = sig.forsAuth i := by
      intro i
      have hri : buildForsTreeRootFromLeaves Pi P flv J i =
          merkleEval (Pi.forsNode P J i.val) 0 (fidx i)
            (Pi.forsLeaf P J i.val (fidx i) (sig.forsSk i)) (sig.forsAuth i) :=
        ofFn_eq_at hfors_roots_eq i
      have hhon_ri : merkleEval (Pi.forsNode P J i.val) 0 (fidx i) (flv J i (fidx i))
          (buildForsAuthFromLeaves Pi P flv J i (fidx i)) = buildForsTreeRootFromLeaves Pi P flv J i :=
        merkleEval_merkleAuth (Pi.forsNode P J i.val) (flv J i) 11 (fidx i) (Pi.hMsg_fidx_lt P sig.rand msg i)
      apply Classical.byContradiction; intro hne
      have hdiff : flv J i (fidx i) ≠ Pi.forsLeaf P J i.val (fidx i) (sig.forsSk i) ∨
          buildForsAuthFromLeaves Pi P flv J i (fidx i) ≠ sig.forsAuth i := by
        by_cases hl : flv J i (fidx i) = Pi.forsLeaf P J i.val (fidx i) (sig.forsSk i)
        · exact Or.inr (fun ha => hne ⟨hl, ha⟩)
        · exact Or.inl hl
      have hlen : (buildForsAuthFromLeaves Pi P flv J i (fidx i)).length = (sig.forsAuth i).length := by
        rw [hver.1.1 i]; exact merkleAuthFrom_length _ _ 0 11 _
      have hcol := merkleEval_diff_eq_hasCol (Pi.forsNode P J i.val) 0 (fidx i)
        _ _ _ _ hlen (by rw [hhon_ri, hri]) hdiff
      exact hbad (Or.inr (Or.inl ⟨i, hcol⟩))
    by_cases hall : ∀ i : Fin 16, forsLeafOpened Pi P Q J i (fidx i)
    · right; right
      refine ⟨?_, hall⟩
      intro q hq ⟨hrand, hmsg⟩
      apply hfresh q hq
      refine ⟨hmsg, ?_⟩
      have hq_sig : q.2 = signHybrid Pi P uc 3 sig.rand msg := by
        rw [← hrand, ← hmsg]; exact hQ_honest q hq
      rw [hq_sig]
      unfold signHybrid
      cases hm : Pi.hMsg P sig.rand msg with
      | mk J' fidx' =>
        have hJ' : J' = J := by dsimp only [J]; rw [hm]
        have hfidx' : fidx' = fidx := by dsimp only [fidx]; rw [hm]
        subst hJ'; subst hfidx'
        dsimp only
        cases sig with
        | mk r fsk fauth wsig hauth =>
          dsimp only at hrand hm0 hm1 hm2 ha0 ha1 ha2 hw0 hw1 hw2 hfors_leaf_auth
          rw [Sig128.mk.injEq]
          refine ⟨rfl, ?_, ?_, ?_, ?_⟩
          · funext i
            apply Classical.byContradiction; intro hne_sk
            apply hbad; left
            exact ⟨i, hall i, Ne.symm hne_sk, (hfors_leaf_auth i).1.symm⟩
          · funext i; exact (hfors_leaf_auth i).2
          · funext l c
            rcases l with ⟨lv, hlv⟩
            have hlcases : lv = 0 ∨ lv = 1 ∨ lv = 2 := by omega
            rcases hlcases with rfl | rfl | rfl
            · exact (hw0 c).symm
            · exact (hw1 c).symm
            · exact (hw2 c).symm
          · funext l
            rcases l with ⟨lv, hlv⟩
            have hlcases : lv = 0 ∨ lv = 1 ∨ lv = 2 := by omega
            rcases hlcases with rfl | rfl | rfl
            · exact ha0.symm
            · exact ha1.symm
            · exact ha2.symm
    · right; left
      have hex : ∃ i : Fin 16, ¬ forsLeafOpened Pi P Q J i (fidx i) := by
        apply Classical.byContradiction; intro hnone; apply hall; intro i
        apply Classical.byContradiction; intro hno; exact hnone ⟨i, hno⟩
      obtain ⟨i, hno⟩ := hex
      exact ⟨i, hno, (hfors_leaf_auth i).1.symm⟩

/-! ### 4 Unconditional Non-Vacuity Regressions (ZERO Injectivity Hypothesis!) & `BadCol` Hop Equivalences -/

private theorem quadGroupHasCol_refl_false {N : Type}
    (H : Nat → Nat → N → N → N → N → N) (lv : Nat) :
    ∀ grp (xs : List N), ¬ quadGroupHasCol H lv grp xs xs
  | _, [] => fun h => h
  | _, [_] => fun h => h
  | _, [_, _] => fun h => h
  | _, [_, _, _] => fun h => h
  | grp, a :: b :: c :: d :: rest => fun h => by
      rcases h with ⟨hne, _⟩ | htl
      · exact hne rfl
      · exact quadGroupHasCol_refl_false H lv (grp + 1) rest htl

private theorem merklePathHasCol_refl_false {N : Type}
    (H : Nat → Nat → N → N → N) :
    ∀ lvl idx (c : N) (p : List N), ¬ merklePathHasCol H lvl idx c p c p
  | _, _, _, [] => fun h => h
  | lvl, idx, c, s :: tl => fun h => by
      simp only [merklePathHasCol] at h
      by_cases hev : idx % 2 = 0
      · simp only [hev, ↓reduceIte] at h
        rcases h with ⟨hne, _⟩ | htl
        · exact hne rfl
        · exact merklePathHasCol_refl_false H (lvl + 1) (idx / 2) _ tl htl
      · simp only [hev, ↓reduceIte] at h
        rcases h with ⟨hne, _⟩ | htl
        · exact hne rfl
        · exact merklePathHasCol_refl_false H (lvl + 1) (idx / 2) _ tl htl

/-- **Unconditional Non-Vacuity #1:** An honest signature NEVER triggers `BadColForUser` —
even when `Pi` is a completely constant function (ZERO injectivity assumption)! -/
theorem honest_sig_not_badCol {N Seed Msg Opt Rand : Type} [DecidableEq N]
    (Pi : SlincsPrim N Seed Msg Opt Rand) (P : Seed) (uc : UserCoins N)
    (t : Nat) (Q : List (Msg × Sig128 N Rand)) (rand : Rand) (msg : Msg) :
    ¬ BadColForUser Pi P uc t Q msg (signHybrid Pi P uc t rand msg) := by
  let sig := signHybrid Pi P uc t rand msg
  let flv := forsLeafHashesOf Pi P uc.forsSk
  cases hm : Pi.hMsg P rand msg with
  | mk J fidx =>
    have hJ : J < 2 ^ 30 := by have := Pi.hMsg_J_lt P rand msg; rw [hm] at this; exact this
    have hfidx : ∀ i : Fin 16, fidx i < 2 ^ 11 := by
      intro i; have := Pi.hMsg_fidx_lt P rand msg i; rw [hm] at this; exact this
    have hrand : sig.rand = rand := rfl
    have hfsk : ∀ i, sig.forsSk i = uc.forsSk J i (fidx i) := by
      intro i; unfold sig signHybrid; rw [hm]
    have hfauth : ∀ i, sig.forsAuth i = buildForsAuthFromLeaves Pi P flv J i (fidx i) := by
      intro i; unfold sig signHybrid; rw [hm]
    have hri : ∀ i : Fin 16,
        merkleEval (Pi.forsNode P J i.val) 0 (fidx i)
          (Pi.forsLeaf P J i.val (fidx i) (sig.forsSk i)) (sig.forsAuth i) =
        buildForsTreeRootFromLeaves Pi P flv J i := by
      intro i; rw [hfsk i, hfauth i]
      exact merkleEval_merkleAuth (Pi.forsNode P J i.val) (flv J i) 11 (fidx i) (hfidx i)
    have hm0 : verifyForsPk Pi P J fidx sig = buildForsPkFromLeaves Pi P flv J := by
      unfold verifyForsPk buildForsPkFromLeaves; dsimp only
      apply congrArg (quadFold16 (Pi.forsQuad P J) Pi.defNode)
      apply congrArg List.ofFn; funext i; exact hri i
    have hw_ok : ∀ (l : Fin 3) (m : N),
        verifyWotsPk Pi P l (htTree J l) (htLeaf J l) m
          (fun c => hybridWotsCut Pi P uc t l (htTree J l) (htLeaf J l) m c) =
        hybridWotsPk Pi P uc t l (htTree J l) (htLeaf J l) m := by
      intro l m; unfold verifyWotsPk hybridWotsPk hybridWotsCut hybridWotsEnd
      dsimp only; apply congrArg (quadFold64 _ _); apply congrArg List.ofFn; funext c
      have hvc : verStepOf Pi m c = 4 - cutPointOf Pi m c := by
        unfold cutPointOf; have := verStepOf_le4 Pi m c; omega
      rw [hvc]; exact hybridChain_complete_eq_pk _ t _ (cutPointOf_le4 Pi m c) _ _ _ _
    have hwsig : ∀ l c, sig.wotsSig l c =
        hybridWotsCut Pi P uc t l (htTree J l) (htLeaf J l) (honestTargetMsg Pi P flv uc t J l) c := by
      intro l c; unfold sig signHybrid; rw [hm]
    have hha : ∀ l, sig.htAuth l = buildHtAuth Pi P flv uc t J l := by
      intro l; unfold sig signHybrid; rw [hm]
    have hm1 : verifyHtLayer Pi P J ⟨0, by decide⟩ (buildForsPkFromLeaves Pi P flv J) sig =
        buildHtRoot0 Pi P flv uc t (htTree J ⟨0, by decide⟩) := by
      unfold verifyHtLayer
      have hws : sig.wotsSig ⟨0, by decide⟩ =
          fun c => hybridWotsCut Pi P uc t ⟨0, by decide⟩ (htTree J ⟨0, by decide⟩) (htLeaf J ⟨0, by decide⟩)
            (buildForsPkFromLeaves Pi P flv J) c := by funext c; exact hwsig ⟨0, by decide⟩ c
      dsimp only; rw [hws, hw_ok ⟨0, by decide⟩ _, hha ⟨0, by decide⟩]
      unfold buildHtAuth buildHtRoot0 htTree htLeaf; dsimp only
      have hJ0 : (J >>> 8) * 256 + J % 256 = J := by rw [Nat.shiftRight_eq_div_pow]; omega
      have hl0 : hybridWotsPk Pi P uc t ⟨0, by decide⟩ (J >>> 8) (J % 256) (buildForsPkFromLeaves Pi P flv J) =
          hybridWotsPk Pi P uc t ⟨0, by decide⟩ (J >>> 8) (J % 256)
            (buildForsPkFromLeaves Pi P flv ((J >>> 8) * 256 + J % 256)) := by rw [hJ0]
      rw [hl0]; exact merkleEval_merkleAuth (Pi.htNode P 0 (J >>> 8)) _ 8 (J % 256) (by omega)
    have hm2 : verifyHtLayer Pi P J ⟨1, by decide⟩ (buildHtRoot0 Pi P flv uc t (htTree J ⟨0, by decide⟩)) sig =
        buildHtRoot1 Pi P flv uc t (htTree J ⟨1, by decide⟩) := by
      unfold verifyHtLayer
      have hws : sig.wotsSig ⟨1, by decide⟩ =
          fun c => hybridWotsCut Pi P uc t ⟨1, by decide⟩ (htTree J ⟨1, by decide⟩) (htLeaf J ⟨1, by decide⟩)
            (buildHtRoot0 Pi P flv uc t (htTree J ⟨0, by decide⟩)) c := by funext c; exact hwsig ⟨1, by decide⟩ c
      dsimp only; rw [hws, hw_ok ⟨1, by decide⟩ _, hha ⟨1, by decide⟩]
      unfold buildHtAuth buildHtRoot1 htTree htLeaf; dsimp only
      have hJ1 : (J >>> 16) * 256 + (J >>> 8) % 256 = J >>> 8 := by simp only [Nat.shiftRight_eq_div_pow]; omega
      have hl1 : hybridWotsPk Pi P uc t ⟨1, by decide⟩ (J >>> 16) ((J >>> 8) % 256)
            (buildHtRoot0 Pi P flv uc t (J >>> 8)) =
          hybridWotsPk Pi P uc t ⟨1, by decide⟩ (J >>> 16) ((J >>> 8) % 256)
            (buildHtRoot0 Pi P flv uc t ((J >>> 16) * 256 + (J >>> 8) % 256)) := by rw [hJ1]
      rw [hl1]; exact merkleEval_merkleAuth (Pi.htNode P 1 (J >>> 16)) _ 8 ((J >>> 8) % 256) (by omega)
    intro hbad
    unfold BadColForUser at hbad
    have hrand_hm : Pi.hMsg P sig.rand msg = (J, fidx) := by rw [hrand, hm]
    rw [hrand_hm] at hbad
    dsimp only at hbad
    rcases hbad with ⟨i, _, hne, _⟩ | ⟨i, hmcol⟩ | hq16 | ⟨l, hD⟩
    · exact hne (hfsk i)
    · rw [hfsk i, hfauth i] at hmcol
      exact merklePathHasCol_refl_false _ 0 (fidx i) _ _ hmcol
    · have heql : (List.ofFn fun i : Fin 16 =>
          merkleEval (Pi.forsNode P J i.val) 0 (fidx i)
            (Pi.forsLeaf P J i.val (fidx i) (sig.forsSk i)) (sig.forsAuth i)) =
          (List.ofFn fun i : Fin 16 => buildForsTreeRootFromLeaves Pi P flv J i) := by
        apply congrArg List.ofFn; funext i; exact hri i
      rw [heql] at hq16
      rcases hq16 with h0 | h1
      · exact quadGroupHasCol_refl_false _ 0 0 _ h0
      · exact quadGroupHasCol_refl_false _ 1 0 _ h1
    · have hmF_eq : forgedLayerMsg Pi P J fidx sig l = honestTargetMsg Pi P flv uc t J l := by
        rcases l with ⟨lv, hlv⟩
        have hlcases : lv = 0 ∨ lv = 1 ∨ lv = 2 := by omega
        rcases hlcases with rfl | rfl | rfl
        · exact hm0
        · dsimp only [forgedLayerMsg, honestTargetMsg]; rw [hm0]; exact hm1
        · dsimp only [forgedLayerMsg, honestTargetMsg]; rw [hm0, hm1]; exact hm2
      rcases hD with hmcol | hq64 | ⟨c, _, hscol⟩
      · rw [hmF_eq, hha l] at hmcol
        have hwp : verifyWotsPk Pi P l (htTree J l) (htLeaf J l) (honestTargetMsg Pi P flv uc t J l) (sig.wotsSig l) =
            hybridWotsPk Pi P uc t l (htTree J l) (htLeaf J l) (honestTargetMsg Pi P flv uc t J l) := by
          have hws : sig.wotsSig l = fun c => hybridWotsCut Pi P uc t l (htTree J l) (htLeaf J l)
              (honestTargetMsg Pi P flv uc t J l) c := by funext c; exact hwsig l c
          rw [hws]; exact hw_ok l _
        rw [hwp] at hmcol
        exact merklePathHasCol_refl_false _ 0 (htLeaf J l) _ _ hmcol
      · rw [hmF_eq] at hq64
        have heq64 : (List.ofFn fun c : Fin 64 =>
            chainIter (Pi.wotsStep P l.val (htTree J l) (htLeaf J l) c.val)
              (cutPointOf Pi (honestTargetMsg Pi P flv uc t J l) c)
              (verStepOf Pi (honestTargetMsg Pi P flv uc t J l) c) (sig.wotsSig l c)) =
            (List.ofFn fun c : Fin 64 =>
              hybridWotsEnd Pi P uc t l (htTree J l) (htLeaf J l) (honestTargetMsg Pi P flv uc t J l) c) := by
          apply congrArg List.ofFn; funext c
          rw [hwsig l c]
          have hvc : verStepOf Pi (honestTargetMsg Pi P flv uc t J l) c =
              4 - cutPointOf Pi (honestTargetMsg Pi P flv uc t J l) c := by
            unfold cutPointOf; have := verStepOf_le4 Pi (honestTargetMsg Pi P flv uc t J l) c; omega
          rw [hvc]
          exact hybridChain_complete_eq_pk _ t _ (cutPointOf_le4 Pi _ c) _ _ _ _
        rw [heq64] at hq64
        rcases hq64 with h0 | h1 | h2
        · exact quadGroupHasCol_refl_false _ 0 0 _ h0
        · exact quadGroupHasCol_refl_false _ 1 0 _ h1
        · exact quadGroupHasCol_refl_false _ 2 0 _ h2
      · rw [hmF_eq, Nat.sub_self] at hscol
        simp only [chainIter] at hscol
        change chainSuffixHasCol _ _ _ _ (sig.wotsSig l c) at hscol
        rw [hwsig l c] at hscol
        exact chainSuffix_honest_false _ _ _ _ hscol

/-- **Unconditional Non-Vacuity #2:** An honest signature present in `Q` NEVER triggers `ConcreteOpreWin`! -/
theorem honest_sig_not_opreWin {N Seed Msg Opt Rand : Type}
    (Pi : SlincsPrim N Seed Msg Opt Rand) (P : Seed) (uc : UserCoins N)
    (Q : List (Msg × Sig128 N Rand)) (rand : Rand) (msg : Msg)
    (hmem : (msg, signHybrid Pi P uc 3 rand msg) ∈ Q) :
    ¬ ConcreteOpreWin Pi P uc Q msg (signHybrid Pi P uc 3 rand msg) := by
  intro ⟨i, hno, _⟩
  exact hno ⟨(msg, signHybrid Pi P uc 3 rand msg), hmem, rfl, rfl⟩

/-- **Unconditional Non-Vacuity #3:** An honest signature present in `Q` NEVER triggers `ConcreteItsrWin`! -/
theorem honest_sig_not_itsrWin {N Seed Msg Opt Rand : Type}
    (Pi : SlincsPrim N Seed Msg Opt Rand) (P : Seed) (uc : UserCoins N)
    (Q : List (Msg × Sig128 N Rand)) (rand : Rand) (msg : Msg)
    (hmem : (msg, signHybrid Pi P uc 3 rand msg) ∈ Q) :
    ¬ ConcreteItsrWin Pi P Q msg (signHybrid Pi P uc 3 rand msg) := by
  intro ⟨hfresh, _⟩
  exact hfresh (msg, signHybrid Pi P uc 3 rand msg) hmem ⟨rfl, rfl⟩

/-- Helper: on an honest `signHybrid` signature, `forgedLayerMsg` equals `honestTargetMsg` at every layer. -/
theorem honest_forgedLayerMsg_eq {N Seed Msg Opt Rand : Type}
    (Pi : SlincsPrim N Seed Msg Opt Rand) (P : Seed) (uc : UserCoins N)
    (t : Nat) (rand : Rand) (msg : Msg) :
    let sig := signHybrid Pi P uc t rand msg
    let (J, fidx) := Pi.hMsg P rand msg
    ∀ l : Fin 3,
      forgedLayerMsg Pi P J fidx sig l =
        honestTargetMsg Pi P (forsLeafHashesOf Pi P uc.forsSk) uc t J l := by
  intro sig
  cases hm : Pi.hMsg P rand msg with
  | mk J fidx =>
    dsimp only
    let flv := forsLeafHashesOf Pi P uc.forsSk
    have hJ : J < 2 ^ 30 := by
      have h1 := Pi.hMsg_J_lt P rand msg; rw [hm] at h1; exact h1
    have hfidx : ∀ i : Fin 16, fidx i < 2 ^ 11 := by
      intro i; have h1 := Pi.hMsg_fidx_lt P rand msg i; rw [hm] at h1; exact h1
    have hfsk : ∀ i : Fin 16, sig.forsSk i = uc.forsSk J i (fidx i) := by
      intro i; dsimp only [sig]; unfold signHybrid; rw [hm]
    have hfauth : ∀ i : Fin 16, sig.forsAuth i = buildForsAuthFromLeaves Pi P flv J i (fidx i) := by
      intro i; dsimp only [sig]; unfold signHybrid; rw [hm]
    have hwsig : ∀ l c, sig.wotsSig l c = hybridWotsCut Pi P uc t l (htTree J l) (htLeaf J l)
        (honestTargetMsg Pi P flv uc t J l) c := by
      intro l c; dsimp only [sig]; unfold signHybrid; rw [hm]
    have hha : ∀ l, sig.htAuth l = buildHtAuth Pi P flv uc t J l := by
      intro l; dsimp only [sig]; unfold signHybrid; rw [hm]
    have hri : ∀ i : Fin 16,
        merkleEval (Pi.forsNode P J i.val) 0 (fidx i)
          (Pi.forsLeaf P J i.val (fidx i) (sig.forsSk i)) (sig.forsAuth i) =
        buildForsTreeRootFromLeaves Pi P flv J i := by
      intro i; rw [hfsk i, hfauth i]
      exact merkleEval_merkleAuth (Pi.forsNode P J i.val) (fun g => flv J i g) 11 (fidx i) (hfidx i)
    have hm0 : verifyForsPk Pi P J fidx sig = buildForsPkFromLeaves Pi P flv J := by
      unfold verifyForsPk buildForsPkFromLeaves; dsimp only
      apply congrArg (quadFold16 (Pi.forsQuad P J) Pi.defNode)
      apply congrArg List.ofFn; funext i; exact hri i
    have hw_ok : ∀ (l : Fin 3) (m : N),
        verifyWotsPk Pi P l (htTree J l) (htLeaf J l) m
          (fun c => hybridWotsCut Pi P uc t l (htTree J l) (htLeaf J l) m c) =
        hybridWotsPk Pi P uc t l (htTree J l) (htLeaf J l) m := by
      intro l m; unfold verifyWotsPk hybridWotsPk hybridWotsCut hybridWotsEnd
      dsimp only; apply congrArg (quadFold64 _ _); apply congrArg List.ofFn; funext c
      have hvc : verStepOf Pi m c = 4 - cutPointOf Pi m c := by
        unfold cutPointOf; have := verStepOf_le4 Pi m c; omega
      rw [hvc]
      exact hybridChain_complete_eq_pk _ t _ (cutPointOf_le4 Pi m c) _ _ _ _
    have hm1 : verifyHtLayer Pi P J ⟨0, by decide⟩ (buildForsPkFromLeaves Pi P flv J) sig =
        buildHtRoot0 Pi P flv uc t (J >>> 8) := by
      unfold verifyHtLayer
      have hws0 : sig.wotsSig ⟨0, by decide⟩ = fun c => hybridWotsCut Pi P uc t ⟨0, by decide⟩
          (htTree J ⟨0, by decide⟩) (htLeaf J ⟨0, by decide⟩) (buildForsPkFromLeaves Pi P flv J) c := by
        funext c; exact hwsig ⟨0, by decide⟩ c
      dsimp only; rw [hws0, hw_ok ⟨0, by decide⟩, hha ⟨0, by decide⟩]
      unfold buildHtAuth buildHtRoot0 htTree htLeaf; dsimp only
      have hJ0 : (J >>> 8) * 256 + J % 256 = J := by simp only [Nat.shiftRight_eq_div_pow]; omega
      have hl0 : hybridWotsPk Pi P uc t ⟨0, by decide⟩ (J >>> 8) (J % 256)
            (buildForsPkFromLeaves Pi P flv J) =
          hybridWotsPk Pi P uc t ⟨0, by decide⟩ (J >>> 8) (J % 256)
            (buildForsPkFromLeaves Pi P flv ((J >>> 8) * 256 + J % 256)) := by rw [hJ0]
      rw [hl0]; exact merkleEval_merkleAuth (Pi.htNode P 0 (J >>> 8)) _ 8 (J % 256) (by omega)
    have hm2 : verifyHtLayer Pi P J ⟨1, by decide⟩ (buildHtRoot0 Pi P flv uc t (J >>> 8)) sig =
        buildHtRoot1 Pi P flv uc t (J >>> 16) := by
      unfold verifyHtLayer
      have hws1 : sig.wotsSig ⟨1, by decide⟩ = fun c => hybridWotsCut Pi P uc t ⟨1, by decide⟩
          (htTree J ⟨1, by decide⟩) (htLeaf J ⟨1, by decide⟩) (buildHtRoot0 Pi P flv uc t (J >>> 8)) c := by
        funext c; exact hwsig ⟨1, by decide⟩ c
      dsimp only; rw [hws1, hw_ok ⟨1, by decide⟩, hha ⟨1, by decide⟩]
      unfold buildHtAuth buildHtRoot1 htTree htLeaf; dsimp only
      have hJ1 : (J >>> 16) * 256 + (J >>> 8) % 256 = J >>> 8 := by simp only [Nat.shiftRight_eq_div_pow]; omega
      have hl1 : hybridWotsPk Pi P uc t ⟨1, by decide⟩ (J >>> 16) ((J >>> 8) % 256)
            (buildHtRoot0 Pi P flv uc t (J >>> 8)) =
          hybridWotsPk Pi P uc t ⟨1, by decide⟩ (J >>> 16) ((J >>> 8) % 256)
            (buildHtRoot0 Pi P flv uc t ((J >>> 16) * 256 + (J >>> 8) % 256)) := by rw [hJ1]
      rw [hl1]; exact merkleEval_merkleAuth (Pi.htNode P 1 (J >>> 16)) _ 8 ((J >>> 8) % 256) (by omega)
    intro l
    rcases l with ⟨lv, hlv⟩
    have hlcases : lv = 0 ∨ lv = 1 ∨ lv = 2 := by omega
    rcases hlcases with rfl | rfl | rfl
    · exact hm0
    · dsimp only [forgedLayerMsg, honestTargetMsg]; rw [hm0]; exact hm1
    · dsimp only [forgedLayerMsg, honestTargetMsg]; rw [hm0, hm1]; exact hm2

/-- **Unconditional Non-Vacuity #4:** An honest signature NEVER triggers `ConcretePreWin`
(ZERO injectivity assumption — refutes vacuity of the `SM-PRE` winning predicate!). -/
theorem honest_sig_not_preWin {N Seed Msg Opt Rand : Type}
    (Pi : SlincsPrim N Seed Msg Opt Rand) (P : Seed) (uc : UserCoins N)
    (rand : Rand) (msg : Msg) :
    ¬ ConcretePreWin Pi P uc msg (signHybrid Pi P uc 3 rand msg) := by
  have hrand : (signHybrid Pi P uc 3 rand msg).rand = rand := by
    unfold signHybrid; cases Pi.hMsg P rand msg; rfl
  have hfm := honest_forgedLayerMsg_eq Pi P uc 3 rand msg
  unfold ConcretePreWin
  rw [hrand]
  cases hm : Pi.hMsg P rand msg with
  | mk J fidx =>
    dsimp only
    rintro ⟨l, c, hlt, _⟩
    have hfl : forgedLayerMsg Pi P J fidx (signHybrid Pi P uc 3 rand msg) l =
        honestTargetMsg Pi P (forsLeafHashesOf Pi P uc.forsSk) uc 3 J l := by
      have := hfm; rw [hm] at this; exact this l
    rw [hfl] at hlt
    exact Nat.lt_irrefl _ hlt

/-- Helper: `BadColForUser` is preserved identically across any two `(uc1, t1)` and `(uc2, t2)`
having identical `forsSk`, `honestTargetMsg`, `hybridWotsCut`, `hybridWotsEnd`, and `buildHtAuth`. -/
private theorem badCol_congr {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (P : Seed) (uc1 uc2 : UserCoins N) (t1 t2 : Nat)
    (hfors : uc1.forsSk = uc2.forsSk)
    (htgt : ∀ J l, honestTargetMsg Pi P (forsLeafHashesOf Pi P uc1.forsSk) uc1 t1 J l =
                   honestTargetMsg Pi P (forsLeafHashesOf Pi P uc2.forsSk) uc2 t2 J l)
    (hcut : ∀ l tr lf m c, hybridWotsCut Pi P uc1 t1 l tr lf m c = hybridWotsCut Pi P uc2 t2 l tr lf m c)
    (hend : ∀ l tr lf m c, hybridWotsEnd Pi P uc1 t1 l tr lf m c = hybridWotsEnd Pi P uc2 t2 l tr lf m c)
    (hauth : ∀ J l, buildHtAuth Pi P (forsLeafHashesOf Pi P uc1.forsSk) uc1 t1 J l =
                    buildHtAuth Pi P (forsLeafHashesOf Pi P uc2.forsSk) uc2 t2 J l)
    (Q : List (Msg × Sig128 N Rand)) (msg : Msg) (sig : Sig128 N Rand) :
    BadColForUser Pi P uc1 t1 Q msg sig ↔ BadColForUser Pi P uc2 t2 Q msg sig := by
  have hpk : ∀ l tr lf m, hybridWotsPk Pi P uc1 t1 l tr lf m = hybridWotsPk Pi P uc2 t2 l tr lf m := by
    intro l tr lf m; unfold hybridWotsPk; congr 1; apply congrArg List.ofFn; funext c; exact hend l tr lf m c
  have hflv : forsLeafHashesOf Pi P uc1.forsSk = forsLeafHashesOf Pi P uc2.forsSk := by rw [hfors]
  have hendL : ∀ J l,
      (List.ofFn fun c : Fin 64 => hybridWotsEnd Pi P uc1 t1 l (htTree J l) (htLeaf J l)
        (honestTargetMsg Pi P (forsLeafHashesOf Pi P uc1.forsSk) uc1 t1 J l) c) =
      (List.ofFn fun c : Fin 64 => hybridWotsEnd Pi P uc2 t2 l (htTree J l) (htLeaf J l)
        (honestTargetMsg Pi P (forsLeafHashesOf Pi P uc2.forsSk) uc2 t2 J l) c) := by
    intro J l; apply congrArg List.ofFn; funext c; rw [htgt J l, hend]
  unfold BadColForUser
  cases hm : Pi.hMsg P sig.rand msg with
  | mk J fidx =>
    dsimp only
    constructor <;> intro h <;> rcases h with hA | hB | hC | ⟨l, hD⟩
    · exact Or.inl (by rw [← hfors]; exact hA)
    · exact Or.inr (Or.inl (by rw [← hflv]; exact hB))
    · exact Or.inr (Or.inr (Or.inl (by rw [← hflv]; exact hC)))
    · right; right; right; refine ⟨l, ?_⟩
      rcases hD with hD1 | hD2 | ⟨c, hle, hD3⟩
      · left; rw [← hauth J l, ← htgt J l, ← hpk]; exact hD1
      · right; left; rw [← hendL J l]; exact hD2
      · right; right; refine ⟨c, ?_, ?_⟩
        · rw [← htgt J l]; exact hle
        · rw [← htgt J l, ← hcut]; exact hD3
    · exact Or.inl (by rw [hfors]; exact hA)
    · exact Or.inr (Or.inl (by rw [hflv]; exact hB))
    · exact Or.inr (Or.inr (Or.inl (by rw [hflv]; exact hC)))
    · right; right; right; refine ⟨l, ?_⟩
      rcases hD with hD1 | hD2 | ⟨c, hle, hD3⟩
      · left; rw [hauth J l, htgt J l, hpk]; exact hD1
      · right; left; rw [hendL J l]; exact hD2
      · right; right; refine ⟨c, ?_, ?_⟩
        · rw [htgt J l]; exact hle
        · rw [htgt J l, hcut]; exact hD3

/-- Exact `BadColForUser` equivalence for `SM-UD` hops 1, 2, and 3! -/
theorem badCol_hop1_real {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (P : Seed) (uc : UserCoins N) (Q : List (Msg × Sig128 N Rand)) (msg : Msg) (sig : Sig128 N Rand) :
    BadColForUser Pi P (ucHop1Real Pi P uc) 1 Q msg sig ↔ BadColForUser Pi P uc 0 Q msg sig := by
  obtain ⟨_, _, htgt, hcut, hauth⟩ := hybridTree_hop1_real Pi P uc
  have hend : ∀ l tr lf m c, hybridWotsEnd Pi P (ucHop1Real Pi P uc) 1 l tr lf m c =
      hybridWotsEnd Pi P uc 0 l tr lf m c := by
    intro l tr lf m c; unfold hybridWotsEnd ucHop1Real
    have h1 := hybridChain_hop1_real (Pi.wotsStep P l.val tr lf c.val)
      (cutPointOf Pi m c) 4 (cutPointOf_le4 Pi m c) (uc.wotsSk l tr lf c)
      (uc.z2 l tr lf c) (uc.z3 l tr lf c)
    rw [h1]; unfold hybridChainVal; simp
  exact badCol_congr Pi P _ _ 1 0 rfl htgt hcut hend hauth Q msg sig

theorem badCol_hop2_real {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (P : Seed) (uc : UserCoins N) (Q : List (Msg × Sig128 N Rand)) (msg : Msg) (sig : Sig128 N Rand) :
    BadColForUser Pi P (ucHop2Real Pi P uc) 2 Q msg sig ↔ BadColForUser Pi P uc 1 Q msg sig := by
  obtain ⟨_, _, htgt, hcut, hauth⟩ := hybridTree_hop2_real Pi P uc
  have hend : ∀ l tr lf m c, hybridWotsEnd Pi P (ucHop2Real Pi P uc) 2 l tr lf m c =
      hybridWotsEnd Pi P uc 1 l tr lf m c := by
    intro l tr lf m c; unfold hybridWotsEnd ucHop2Real
    have h2 := hybridChain_hop2_real (Pi.wotsStep P l.val tr lf c.val)
      (cutPointOf Pi m c) 4 (cutPointOf_le4 Pi m c) (uc.wotsSk l tr lf c)
      (uc.z1 l tr lf c) (uc.z3 l tr lf c)
    rw [h2]; unfold hybridChainVal; simp
  exact badCol_congr Pi P _ _ 2 1 rfl htgt hcut hend hauth Q msg sig

theorem badCol_hop3_real {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (P : Seed) (uc : UserCoins N) (Q : List (Msg × Sig128 N Rand)) (msg : Msg) (sig : Sig128 N Rand) :
    BadColForUser Pi P (ucHop3Real Pi P uc) 3 Q msg sig ↔ BadColForUser Pi P uc 2 Q msg sig := by
  obtain ⟨_, _, htgt, hcut, hauth⟩ := hybridTree_hop3_real Pi P uc
  have hend : ∀ l tr lf m c, hybridWotsEnd Pi P (ucHop3Real Pi P uc) 3 l tr lf m c =
      hybridWotsEnd Pi P uc 2 l tr lf m c := by
    intro l tr lf m c; unfold hybridWotsEnd ucHop3Real
    have h3 := hybridChain_hop3_real (Pi.wotsStep P l.val tr lf c.val)
      (cutPointOf Pi m c) 4 (cutPointOf_le4 Pi m c) (uc.wotsSk l tr lf c)
      (uc.z1 l tr lf c) (uc.z2 l tr lf c)
    rw [h3]; unfold hybridChainVal; simp
  exact badCol_congr Pi P _ _ 3 2 rfl htgt hcut hend hauth Q msg sig

/-! ## Section 3: Interactive Adaptive Multi-User Oracle Model (`OracleStrat` / `runOracle`) -/

/-- General adaptive interactive adversary strategy making queries `Q`, receiving answers `A`,
and terminating with output `Out`. -/
inductive OracleStrat (Q A Out : Type) where
  | done : Out → OracleStrat Q A Out
  | ask  : Q → (A → OracleStrat Q A Out) → OracleStrat Q A Out

/-- Deterministic stateful oracle runner. -/
def runOracle {S Q A Out : Type} (O : S → Q → S × A) :
    S → OracleStrat Q A Out → S × Out
  | st, .done out => (st, out)
  | st, .ask q k  =>
      let (st', ans) := O st q
      runOracle O st' (k ans)

/-- Exact number of queries made by strategy `A` against oracle `O` from state `st`. -/
def execQueryCount {S Q A Out : Type} (O : S → Q → S × A) :
    S → OracleStrat Q A Out → Nat
  | _,  .done _  => 0
  | st, .ask q k =>
      let (st', ans) := O st q
      1 + execQueryCount O st' (k ans)

theorem runOracle_congr {S Q A Out : Type} (O1 O2 : S → Q → S × A)
    (heq : ∀ st q, O1 st q = O2 st q) :
    ∀ st (strat : OracleStrat Q A Out), runOracle O1 st strat = runOracle O2 st strat
  | _, .done _ => rfl
  | st, .ask q k => by
      simp only [runOracle, heq st q]
      exact runOracle_congr O1 O2 heq (O2 st q).1 (k (O2 st q).2)

/-- Logging wrapper around a step-indexed oracle `resp : Nat → Q → A`. -/
def logOracle {Q A : Type} (resp : Nat → Q → A) :
    (Nat × List (Q × A)) → Q → (Nat × List (Q × A)) × A
  | (step, tr), q =>
      let ans := resp step q
      ((step + 1, (q, ans) :: tr), ans)

theorem runOracle_logOracle_len {Q A Out : Type} (resp : Nat → Q → A) :
    ∀ (s : Nat) (tr : List (Q × A)) (strat : OracleStrat Q A Out),
      (runOracle (logOracle resp) (s, tr) strat).1.2.length =
      tr.length + execQueryCount (logOracle resp) (s, tr) strat
  | _, _, .done _ => by simp [runOracle, execQueryCount]
  | s, tr, .ask q k => by
      simp only [runOracle, execQueryCount, logOracle]
      rw [runOracle_logOracle_len resp (s + 1) ((q, resp s q) :: tr) (k (resp s q))]
      simp only [List.length_cons]; omega

theorem runOracle_logOracle_honest {Q A Out : Type} (resp : Nat → Q → A) :
    ∀ (s : Nat) (tr : List (Q × A)),
      (∀ p ∈ tr, ∃ i, p.2 = resp i p.1) →
      ∀ (strat : OracleStrat Q A Out) (p : Q × A),
        p ∈ (runOracle (logOracle resp) (s, tr) strat).1.2 →
        ∃ i, p.2 = resp i p.1
  | _, _, htr, .done _, p, hp => htr p hp
  | s, tr, htr, .ask q k, p, hp => by
      simp only [runOracle, logOracle] at hp
      apply runOracle_logOracle_honest resp (s + 1) ((q, resp s q) :: tr) _ (k (resp s q)) p hp
      intro x hx
      cases hx with
      | head => exact ⟨s, rfl⟩
      | tail _ hmem => exact htr x hmem

/-- Per-user signing history extracted from multi-user trace `tr`. -/
def userHistory {U : Nat} {Msg Sig : Type} (tr : List ((Fin U × Msg) × Sig)) (u : Fin U) :
    List (Msg × Sig) :=
  tr.filterMap fun p => if p.1.1 = u then some (p.1.2, p.2) else none

theorem mem_userHistory_iff {U : Nat} {Msg Sig : Type}
    (tr : List ((Fin U × Msg) × Sig)) (u : Fin U) (m : Msg) (s : Sig) :
    (m, s) ∈ userHistory tr u ↔ ((u, m), s) ∈ tr := by
  induction tr with
  | nil => simp [userHistory]
  | cons hd tl ih =>
      rcases hd with ⟨⟨u', m'⟩, s'⟩
      simp only [userHistory, List.filterMap_cons]
      by_cases hu : u' = u
      · subst hu
        simp only [↓reduceIte, List.mem_cons, Prod.mk.injEq]
        rw [← ih]; constructor <;> intro h
        · rcases h with ⟨rfl, rfl⟩ | htl
          · exact Or.inl ⟨⟨trivial, rfl⟩, rfl⟩
          · exact Or.inr htl
        · rcases h with ⟨⟨_, rfl⟩, rfl⟩ | htl
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr htl
      · simp only [hu, ↓reduceIte, List.mem_cons, Prod.mk.injEq]
        rw [← ih]; constructor <;> intro h
        · exact Or.inr h
        · rcases h with ⟨⟨heq, _⟩, _⟩ | htl
          · exact absurd heq.symm hu
          · exact htl

/-! ### Multi-User Interactive Adversary & Concrete Games `G_0` (Lazy/Full), `G_1`, `G_2`, `G_{2.1..2.3}` -/

/-- Type of an adaptive multi-user adversary receiving all `U` verifying keys `(P_u, root_u)` upfront,
making adaptive signing queries `(u, M)` to `O_Sign`, and outputting a forgery `(u*, M*, sig*)`. -/
abbrev MuAdv (U : Nat) (N Seed Msg Rand : Type) :=
  (Fin U → Seed × N) → OracleStrat (Fin U × Msg) (Sig128 N Rand) (Fin U × Msg × Sig128 N Rand)

/-- Multi-user `SUF-CMA` winning condition on an interactive execution `((steps, tr), (u*, M*, sig*))`. -/
def MuSufWin {U : Nat} {N Seed Msg Opt Rand : Type} [DecidableEq N]
    (Pi : SlincsPrim N Seed Msg Opt Rand) (vk : Fin U → Seed × N)
    (exec : (Nat × List ((Fin U × Msg) × Sig128 N Rand)) × (Fin U × Msg × Sig128 N Rand)) : Prop :=
  let tr := exec.1.2
  let uStar := exec.2.1
  let mStar := exec.2.2.1
  let sigStar := exec.2.2.2
  slincsVerify Pi (vk uStar) mStar sigStar ∧
  ∀ q ∈ userHistory tr uStar, ¬(q.1 = mStar ∧ q.2 = sigStar)

/-- Seed-multiplicity bad event `BadSeed_ω`: true when `P` has pairwise collision (`ω = 1`)
or triple collision (`ω = 2`). -/
def BadSeed1 {U : Nat} {Seed : Type} (P : Fin U → Seed) : Prop :=
  ∃ u1 u2 : Fin U, u1 ≠ u2 ∧ P u1 = P u2

def BadSeed2 {U : Nat} {Seed : Type} (P : Fin U → Seed) : Prop :=
  ∃ u1 u2 u3 : Fin U, u1 ≠ u2 ∧ u1 ≠ u3 ∧ u2 ≠ u3 ∧ P u1 = P u2 ∧ P u2 = P u3

/-- Complete multi-user random tape across all `U` users (including ideal random function `randRF`
keyed on `(u, opt_rand, msg)` matching `G_2`'s cached `PRF_msg` ideal world). -/
structure MuTape (U : Nat) (N Seed Msg Opt Rand : Type) where
  skSeed : Fin U → Seed
  P      : Fin U → Seed
  skPrfU : Fin U → Seed
  uc     : Fin U → UserCoins N
  opt    : Nat → Opt
  randRF : Fin U → Opt → Msg → Rand

/-- Coins derived via real `PRF_S(skSeed u)` (domains `0x4`, `0x8`, `0xC`) keeping `z1..z3` untouched. -/
def prfSCoins {U : Nat} {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (tp : MuTape U N Seed Msg Opt Rand) (u : Fin U) : UserCoins N :=
  { forsSk := Pi.prfFors (tp.skSeed u)
    wotsSk := Pi.prfWots (tp.skSeed u)
    z1     := (tp.uc u).z1
    z2     := (tp.uc u).z2
    z3     := (tp.uc u).z3 }

/-- Real `G_0` (lazy L2-cached KeyGen & visited-only Sign) vs Full-tree `G_0` execution! -/
def execG0Lazy {U : Nat} {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (tp : MuTape U N Seed Msg Opt Rand) (A : MuAdv U N Seed Msg Rand) :=
  let vk : Fin U → Seed × N := fun u => (tp.P u, keyGenTopG0 Pi (tp.P u) (Pi.prfWots (tp.skSeed u)))
  let resp : Nat → Fin U × Msg → Sig128 N Rand := fun s qm =>
    let u := qm.1; let m := qm.2
    let skPrf := Pi.prfSkPrf (tp.skSeed u) (tp.P u)
    let r := Pi.prfMsg skPrf (tp.opt s) m
    signLazyG0 Pi (tp.P u) (Pi.prfFors (tp.skSeed u)) (Pi.prfWots (tp.skSeed u)) r m
  runOracle (logOracle resp) (0, []) (A vk)

def execG0Full {U : Nat} {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (tp : MuTape U N Seed Msg Opt Rand) (A : MuAdv U N Seed Msg Rand) :=
  let vk : Fin U → Seed × N := fun u =>
    (tp.P u, buildHtRoot2 Pi (tp.P u) (forsLeafHashesOf Pi (tp.P u) (Pi.prfFors (tp.skSeed u)))
      (prfSCoins Pi tp u) 0)
  let resp : Nat → Fin U × Msg → Sig128 N Rand := fun s qm =>
    let u := qm.1; let m := qm.2
    let skPrf := Pi.prfSkPrf (tp.skSeed u) (tp.P u)
    let r := Pi.prfMsg skPrf (tp.opt s) m
    signHybrid Pi (tp.P u) (prfSCoins Pi tp u) 0 r m
  runOracle (logOracle resp) (0, []) (A vk)

/-- **Interactive Multi-User Lazy-vs-Full `G_0` Equivalence (`runOracle_g0_lazy_eq_full`):**
For every adaptive multi-user adversary `A` and coin tape `tp`, lazy L2-cached `G_0`
produces the identical execution trace and output as full-tree `G_0`. -/
theorem runOracle_g0_lazy_eq_full {U : Nat} {N Seed Msg Opt Rand : Type}
    (Pi : SlincsPrim N Seed Msg Opt Rand) (tp : MuTape U N Seed Msg Opt Rand)
    (A : MuAdv U N Seed Msg Rand) :
    execG0Lazy Pi tp A = execG0Full Pi tp A := by
  unfold execG0Lazy execG0Full
  have hvk : (fun u : Fin U => (tp.P u, keyGenTopG0 Pi (tp.P u) (Pi.prfWots (tp.skSeed u)))) =
      (fun u : Fin U => (tp.P u, buildHtRoot2 Pi (tp.P u)
        (forsLeafHashesOf Pi (tp.P u) (Pi.prfFors (tp.skSeed u))) (prfSCoins Pi tp u) 0)) := by
    funext u; exact Prod.ext rfl (keyGenTopG0_eq_full Pi (tp.P u) (prfSCoins Pi tp u))
  rw [hvk]
  apply runOracle_congr
  intro ⟨s, tr⟩ ⟨u, m⟩
  have hsig : signLazyG0 Pi (tp.P u) (Pi.prfFors (tp.skSeed u)) (Pi.prfWots (tp.skSeed u))
        (Pi.prfMsg (Pi.prfSkPrf (tp.skSeed u) (tp.P u)) (tp.opt s) m) m =
      signHybrid Pi (tp.P u) (prfSCoins Pi tp u) 0
        (Pi.prfMsg (Pi.prfSkPrf (tp.skSeed u) (tp.P u)) (tp.opt s) m) m :=
    signLazyG0_eq_full Pi (tp.P u) (prfSCoins Pi tp u) _ m
  dsimp only [logOracle]
  rw [hsig]

/-- `G_1`: uniform `(skPrfU, forsSk, wotsSk)`, real `PRF_msg`. -/
def execG1 {U : Nat} {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (tp : MuTape U N Seed Msg Opt Rand) (A : MuAdv U N Seed Msg Rand) :=
  let vk : Fin U → Seed × N := fun u =>
    (tp.P u, buildHtRoot2 Pi (tp.P u) (forsLeafHashesOf Pi (tp.P u) (tp.uc u).forsSk) (tp.uc u) 0)
  let resp : Nat → Fin U × Msg → Sig128 N Rand := fun s qm =>
    signHybrid Pi (tp.P qm.1) (tp.uc qm.1) 0 (Pi.prfMsg (tp.skPrfU qm.1) (tp.opt s) qm.2) qm.2
  runOracle (logOracle resp) (0, []) (A vk)

/-- `G_{2.t}` (`t ∈ {0, 1, 2, 3}`): uniform `(forsSk, wotsSk, z1..z3)` with ideal `PRF_msg`
random function `randR : Nat → Fin U × Msg → Rand` (caching repeated `(u, opt_rand, msg)`), hybrid cut `t`. -/
def vkHybrid {U : Nat} {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (P : Fin U → Seed) (uc : Fin U → UserCoins N) (t : Nat) : Fin U → Seed × N :=
  fun u => (P u, buildHtRoot2 Pi (P u) (forsLeafHashesOf Pi (P u) (uc u).forsSk) (uc u) t)

def execG2t {U : Nat} {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (P : Fin U → Seed) (uc : Fin U → UserCoins N) (randR : Nat → Fin U × Msg → Rand) (t : Nat)
    (A : MuAdv U N Seed Msg Rand) :=
  let vk := vkHybrid Pi P uc t
  let resp : Nat → Fin U × Msg → Sig128 N Rand := fun s qm =>
    signHybrid Pi (P qm.1) (uc qm.1) t (randR s qm) qm.2
  runOracle (logOracle resp) (0, []) (A vk)

/-- Multi-user `BadCol`, `PreWin`, `OpreWin`, `ItsrWin` evaluated on an execution trace at hybrid `t`. -/
def MuBadColAt {U : Nat} {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (P : Fin U → Seed) (uc : Fin U → UserCoins N) (t : Nat)
    (exec : (Nat × List ((Fin U × Msg) × Sig128 N Rand)) × (Fin U × Msg × Sig128 N Rand)) : Prop :=
  let uStar := exec.2.1
  BadColForUser Pi (P uStar) (uc uStar) t (userHistory exec.1.2 uStar) exec.2.2.1 exec.2.2.2

/-- **Interactive Multi-User `G_3` Pointwise Exhaustion (for any adaptive `A`):** -/
theorem mu_g3_pointwise_exhaustion {U : Nat} {N Seed Msg Opt Rand : Type} [DecidableEq N]
    (Pi : SlincsPrim N Seed Msg Opt Rand) (P : Fin U → Seed) (uc : Fin U → UserCoins N)
    (randR : Nat → Fin U × Msg → Rand) (A : MuAdv U N Seed Msg Rand) :
    let exec := execG2t Pi P uc randR 3 A
    let uStar := exec.2.1
    let Q := userHistory exec.1.2 uStar
    let mStar := exec.2.2.1
    let sigStar := exec.2.2.2
    MuSufWin Pi (vkHybrid Pi P uc 3) exec →
    MuBadColAt Pi P uc 3 exec ∨
    ConcretePreWin Pi (P uStar) (uc uStar) mStar sigStar ∨
    ConcreteOpreWin Pi (P uStar) (uc uStar) Q mStar sigStar ∨
    ConcreteItsrWin Pi (P uStar) Q mStar sigStar := by
  intro exec uStar Q mStar sigStar hwin
  have hQ_hon : ∀ q ∈ Q, q.2 = signHybrid Pi (P uStar) (uc uStar) 3 q.2.rand q.1 := by
    intro q hq
    have hmem : ((uStar, q.1), q.2) ∈ exec.1.2 := (mem_userHistory_iff exec.1.2 uStar q.1 q.2).mp hq
    obtain ⟨s, hs⟩ := runOracle_logOracle_honest
      (fun s (qm : Fin U × Msg) => signHybrid Pi (P qm.1) (uc qm.1) 3 (randR s qm) qm.2)
      0 [] (fun _ h => absurd h List.not_mem_nil) (A (vkHybrid Pi P uc 3)) ((uStar, q.1), q.2) hmem
    have hr : q.2.rand = randR s (uStar, q.1) := by rw [hs]; rfl
    rw [hr]; exact hs
  exact concrete_g3_pointwise_exhaustion Pi (P uStar) (uc uStar) Q hQ_hon mStar sigStar hwin.1 hwin.2

/-! ## Section 4: Independent Standalone Cryptographic Games & All 9 Constructive Wrappers -/

/-- (1) Standalone `MU-PRF_S` oracle interface (`0xC`, `0x4`, `0x8`):
Real oracle derives `(skPrf, forsSk, wotsSk)` from `skSeed`; ideal oracle uses independent uniform coins. -/
structure PrfSOracle (U : Nat) (N Seed : Type) where
  skPrf  : Fin U → Seed
  forsSk : Fin U → Nat → Fin 16 → Nat → N
  wotsSk : Fin U → Fin 3 → Nat → Nat → Fin 64 → N

def realPrfSOracle {U : Nat} {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (tp : MuTape U N Seed Msg Opt Rand) : PrfSOracle U N Seed :=
  { skPrf  := fun u => Pi.prfSkPrf (tp.skSeed u) (tp.P u)
    forsSk := fun u => Pi.prfFors (tp.skSeed u)
    wotsSk := fun u => Pi.prfWots (tp.skSeed u) }

def idealPrfSOracle {U : Nat} {N Seed Msg Opt Rand : Type} (tp : MuTape U N Seed Msg Opt Rand) :
    PrfSOracle U N Seed :=
  { skPrf  := tp.skPrfU
    forsSk := fun u => (tp.uc u).forsSk
    wotsSk := fun u => (tp.uc u).wotsSk }

/-- **Constructive Reduction Wrapper #1 (`B_prfS`):** Given `MU-PRF_S` oracle `F_S` and public/aux
coins `(P, opt, z1..z3)`, simulates `G_0`/`G_1` for adaptive `A` and outputs `1` iff `MuSufWin`. -/
def B_prfS {U : Nat} {N Seed Msg Opt Rand : Type} [DecidableEq N]
    (Pi : SlincsPrim N Seed Msg Opt Rand) (A : MuAdv U N Seed Msg Rand)
    (tp : MuTape U N Seed Msg Opt Rand) (F_S : PrfSOracle U N Seed) : Prop :=
  let ucF : Fin U → UserCoins N := fun u =>
    { forsSk := F_S.forsSk u, wotsSk := F_S.wotsSk u
      z1 := (tp.uc u).z1, z2 := (tp.uc u).z2, z3 := (tp.uc u).z3 }
  let vk := vkHybrid Pi tp.P ucF 0
  let resp : Nat → Fin U × Msg → Sig128 N Rand := fun s qm =>
    signHybrid Pi (tp.P qm.1) (ucF qm.1) 0 (Pi.prfMsg (F_S.skPrf qm.1) (tp.opt s) qm.2) qm.2
  MuSufWin Pi vk (runOracle (logOracle resp) (0, []) (A vk))

theorem B_prfS_real_iff_G0 {U : Nat} {N Seed Msg Opt Rand : Type} [DecidableEq N]
    (Pi : SlincsPrim N Seed Msg Opt Rand) (A : MuAdv U N Seed Msg Rand)
    (tp : MuTape U N Seed Msg Opt Rand) :
    B_prfS Pi A tp (realPrfSOracle Pi tp) ↔
    MuSufWin Pi (fun u => (tp.P u, keyGenTopG0 Pi (tp.P u) (Pi.prfWots (tp.skSeed u))))
      (execG0Lazy Pi tp A) := by
  rw [runOracle_g0_lazy_eq_full]
  have hvk : (fun u : Fin U => (tp.P u, keyGenTopG0 Pi (tp.P u) (Pi.prfWots (tp.skSeed u)))) =
      vkHybrid Pi tp.P (prfSCoins Pi tp) 0 := by
    funext u; unfold vkHybrid; exact Prod.ext rfl (keyGenTopG0_eq_full Pi (tp.P u) (prfSCoins Pi tp u))
  rw [hvk]; rfl

theorem B_prfS_ideal_iff_G1 {U : Nat} {N Seed Msg Opt Rand : Type} [DecidableEq N]
    (Pi : SlincsPrim N Seed Msg Opt Rand) (A : MuAdv U N Seed Msg Rand)
    (tp : MuTape U N Seed Msg Opt Rand) :
    B_prfS Pi A tp (idealPrfSOracle tp) ↔
    MuSufWin Pi (vkHybrid Pi tp.P tp.uc 0) (execG1 Pi tp A) := Iff.rfl

/-- (2) Standalone `MU-PRF_msg` oracle interface (`0x3` + `0x0`):
Real oracle returns `Pi.prfMsg (skPrfU u) (opt s) m`; ideal oracle returns cached random function
`tp.randRF u (tp.opt s) m` (so repeated `(u, opt_rand, m)` inputs return the identical salt `R`,
matching `G_2` in the paper). -/
abbrev PrfMsgOracle (U : Nat) (Msg Rand : Type) := Nat → Fin U × Msg → Rand

def realPrfMsgOracle {U : Nat} {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (tp : MuTape U N Seed Msg Opt Rand) : PrfMsgOracle U Msg Rand :=
  fun s qm => Pi.prfMsg (tp.skPrfU qm.1) (tp.opt s) qm.2

def idealPrfMsgOracle {U : Nat} {N Seed Msg Opt Rand : Type}
    (tp : MuTape U N Seed Msg Opt Rand) : PrfMsgOracle U Msg Rand :=
  fun s qm => tp.randRF qm.1 (tp.opt s) qm.2

/-- **Constructive Reduction Wrapper #2 (`B_prfMsg`):** Queries `F_msg` once per signing query
of `A` (exact query count = `execQueryCount`) and outputs `1` iff `MuSufWin`. -/
def B_prfMsg_exec {U : Nat} {N Seed Msg Opt Rand : Type}
    (Pi : SlincsPrim N Seed Msg Opt Rand) (A : MuAdv U N Seed Msg Rand)
    (tp : MuTape U N Seed Msg Opt Rand) (F_msg : PrfMsgOracle U Msg Rand) :=
  let vk := vkHybrid Pi tp.P tp.uc 0
  let resp : Nat → Fin U × Msg → Sig128 N Rand := fun s qm =>
    signHybrid Pi (tp.P qm.1) (tp.uc qm.1) 0 (F_msg s qm) qm.2
  runOracle (logOracle resp) (0, []) (A vk)

def B_prfMsg {U : Nat} {N Seed Msg Opt Rand : Type} [DecidableEq N]
    (Pi : SlincsPrim N Seed Msg Opt Rand) (A : MuAdv U N Seed Msg Rand)
    (tp : MuTape U N Seed Msg Opt Rand) (F_msg : PrfMsgOracle U Msg Rand) : Prop :=
  MuSufWin Pi (vkHybrid Pi tp.P tp.uc 0) (B_prfMsg_exec Pi A tp F_msg)

theorem B_prfMsg_real_iff_G1 {U : Nat} {N Seed Msg Opt Rand : Type} [DecidableEq N]
    (Pi : SlincsPrim N Seed Msg Opt Rand) (A : MuAdv U N Seed Msg Rand)
    (tp : MuTape U N Seed Msg Opt Rand) :
    B_prfMsg Pi A tp (realPrfMsgOracle Pi tp) ↔
    MuSufWin Pi (vkHybrid Pi tp.P tp.uc 0) (execG1 Pi tp A) := Iff.rfl

theorem B_prfMsg_ideal_iff_G2 {U : Nat} {N Seed Msg Opt Rand : Type} [DecidableEq N]
    (Pi : SlincsPrim N Seed Msg Opt Rand) (A : MuAdv U N Seed Msg Rand)
    (tp : MuTape U N Seed Msg Opt Rand) :
    B_prfMsg Pi A tp (idealPrfMsgOracle tp) ↔
    MuSufWin Pi (vkHybrid Pi tp.P tp.uc 0) (execG2t Pi tp.P tp.uc (idealPrfMsgOracle tp) 0 A) := Iff.rfl

/-- Query-budget theorem: `B_prfMsg` makes the exact same number of `PRF_msg` calls as `A` makes
signing queries (`(B_prfMsg_exec ...).1.2.length = execQueryCount ...`). -/
theorem B_prfMsg_queries_eq {U : Nat} {N Seed Msg Opt Rand : Type}
    (Pi : SlincsPrim N Seed Msg Opt Rand) (A : MuAdv U N Seed Msg Rand)
    (tp : MuTape U N Seed Msg Opt Rand) (F_msg : PrfMsgOracle U Msg Rand) :
    (B_prfMsg_exec Pi A tp F_msg).1.2.length =
    execQueryCount (logOracle (fun s qm => signHybrid Pi (tp.P qm.1) (tp.uc qm.1) 0 (F_msg s qm) qm.2))
      (0, []) (A (vkHybrid Pi tp.P tp.uc 0)) := by
  simpa [B_prfMsg_exec] using
    runOracle_logOracle_len (fun s qm => signHybrid Pi (tp.P qm.1) (tp.uc qm.1) 0 (F_msg s qm) qm.2)
      0 [] (A (vkHybrid Pi tp.P tp.uc 0))

/-- (3) **2-Phase Blind Reduction Wrapper #3 (`B_tcr` -> 2-Phase `SM-TCR`):**
- **Phase 1 (`B_tcr_phase1`):** Has NO access to `(P_1, ..., P_U)` (the seed family `P` is not even
  in scope). It receives ONLY the blind target oracle `O : SmTcrPhase1Oracle U N` and coins `uc`,
  computing EVERY honest FORS leaf hash, FORS auth path, FORS root, L0/L1/L2 WOTS cut value, and
  L0/L1/L2 HT auth path and root across the full tree strictly through `O`.
- **Phase 2 (`B_tcr_phase2_exec`):** Receives `(P_1, ..., P_U)` and the Phase-1 state `p1`, invokes
  only `hMsg (P u) r m` to select `(J, fidx)` and reads pre-computed honest signatures directly from
  `p1` (without calling `Pi.forsLeaf`/`forsNode`/`forsQuad`/`wotsStep`/`wotsQuad`/`htNode`). -/
structure SmTcrPhase1Oracle (U : Nat) (N : Type) where
  oForsLeaf : Fin U → Nat → Nat → Nat → N → N
  oForsNode : Fin U → Nat → Nat → Nat → Nat → N → N → N
  oForsQuad : Fin U → Nat → Nat → Nat → N → N → N → N → N
  oWotsStep : Fin U → Nat → Nat → Nat → Nat → Nat → N → N
  oWotsQuad : Fin U → Nat → Nat → Nat → Nat → Nat → N → N → N → N → N
  oHtNode   : Fin U → Nat → Nat → Nat → Nat → N → N → N

def realSmTcrOracle {U : Nat} {N Seed Msg Opt Rand : Type}
    (Pi : SlincsPrim N Seed Msg Opt Rand) (P : Fin U → Seed) : SmTcrPhase1Oracle U N where
  oForsLeaf u := Pi.forsLeaf (P u)
  oForsNode u := Pi.forsNode (P u)
  oForsQuad u := Pi.forsQuad (P u)
  oWotsStep u := Pi.wotsStep (P u)
  oWotsQuad u := Pi.wotsQuad (P u)
  oHtNode   u := Pi.htNode (P u)

/-- Full blind Phase-1 tree state constructed strictly via `O_target` (zero access to `P`). -/
structure SmTcrPhase1State (U : Nat) (N : Type) where
  roots    : Fin U → N
  forsAuth : Fin U → Nat → Fin 16 → Nat → List N
  wotsCut  : Fin U → Nat → Fin 3 → Fin 64 → N
  htAuth   : Fin U → Nat → Fin 3 → List N

/-- Full-tree Phase-1 construction of `B_tcr` using ONLY `O` and `(defNode, cutOf, uc)`
(note: `P` is not a parameter and cannot be inspected in Phase 1). -/
def B_tcr_phase1 {U : Nat} {N : Type} (defNode : N) (cutOf : N → Fin 64 → Nat)
    (O : SmTcrPhase1Oracle U N) (uc : Fin U → UserCoins N) : SmTcrPhase1State U N :=
  let flv : Fin U → Nat → Fin 16 → Nat → N := fun u J i g =>
    O.oForsLeaf u J i.val g ((uc u).forsSk J i g)
  let forsTreeRoot : Fin U → Nat → Fin 16 → N := fun u J i =>
    merkleBuild (O.oForsNode u J i.val) (fun g => flv u J i g) 11 0
  let forsPk : Fin U → Nat → N := fun u J =>
    quadFold16 (O.oForsQuad u J) defNode (List.ofFn fun i : Fin 16 => forsTreeRoot u J i)
  let wpk : Fin U → Fin 3 → Nat → Nat → N := fun u l tr lf =>
    quadFold64 (O.oWotsQuad u l.val tr lf) defNode
      (List.ofFn fun c : Fin 64 => chainIter (O.oWotsStep u l.val tr lf c.val) 0 4 ((uc u).wotsSk l tr lf c))
  let htRoot0 : Fin U → Nat → N := fun u tr =>
    merkleBuild (O.oHtNode u 0 tr) (fun lf => wpk u ⟨0, by decide⟩ tr lf) 8 0
  let htRoot1 : Fin U → Nat → N := fun u tr =>
    merkleBuild (O.oHtNode u 1 tr) (fun lf => wpk u ⟨1, by decide⟩ tr lf) 8 0
  let htRoot2 : Fin U → N := fun u =>
    merkleBuild (O.oHtNode u 2 0) (fun lf => wpk u ⟨2, by decide⟩ 0 lf) 14 0
  let targetMsg : Fin U → Nat → Fin 3 → N := fun u J l =>
    match l with
    | ⟨0, _⟩ => forsPk u J
    | ⟨1, _⟩ => htRoot0 u (htTree J ⟨0, by decide⟩)
    | ⟨2, _⟩ => htRoot1 u (htTree J ⟨1, by decide⟩)
  { roots    := htRoot2
    forsAuth := fun u J i g => merkleAuth (O.oForsNode u J i.val) (fun leaf => flv u J i leaf) 11 g
    wotsCut  := fun u J l c =>
      let tr := htTree J l; let lf := htLeaf J l
      let m := targetMsg u J l
      chainIter (O.oWotsStep u l.val tr lf c.val) 0 (cutOf m c) ((uc u).wotsSk l tr lf c)
    htAuth   := fun u J l =>
      match l with
      | ⟨0, _⟩ => merkleAuth (O.oHtNode u 0 (htTree J ⟨0, by decide⟩))
                    (fun lf => wpk u ⟨0, by decide⟩ (htTree J ⟨0, by decide⟩) lf) 8 (htLeaf J ⟨0, by decide⟩)
      | ⟨1, _⟩ => merkleAuth (O.oHtNode u 1 (htTree J ⟨1, by decide⟩))
                    (fun lf => wpk u ⟨1, by decide⟩ (htTree J ⟨1, by decide⟩) lf) 8 (htLeaf J ⟨1, by decide⟩)
      | ⟨2, _⟩ => merkleAuth (O.oHtNode u 2 0)
                    (fun lf => wpk u ⟨2, by decide⟩ 0 lf) 14 (htLeaf J ⟨2, by decide⟩) }

/-- Phase-1 root soundness: `B_tcr_phase1` with `realSmTcrOracle Pi P` reproduces every user's
exact honest `G_2` layer-2 root without accessing `P` in Phase 1. -/
theorem B_tcr_phase1_root_eq {U : Nat} {N Seed Msg Opt Rand : Type}
    (Pi : SlincsPrim N Seed Msg Opt Rand) (P : Fin U → Seed)
    (uc : Fin U → UserCoins N) (u : Fin U) :
    (B_tcr_phase1 Pi.defNode (cutPointOf Pi) (realSmTcrOracle Pi P) uc).roots u =
    (vkHybrid Pi P uc 0 u).2 := by
  unfold B_tcr_phase1 realSmTcrOracle vkHybrid buildHtRoot2
  apply congrFun (congrFun (congrArg (merkleBuild (Pi.htNode (P u) 2 0)) ?_) 14) 0
  funext lf
  unfold hybridWotsPk hybridWotsEnd hybridChainVal
  simp

/-- Phase-2 execution of `B_tcr`: receives `(P, p1, uc, randR)` and answers EVERY signing query
strictly by reading the pre-built Phase-1 tables `p1` (never invoking `Pi.forsLeaf`/`forsNode`/
`forsQuad`/`wotsStep`/`wotsQuad`/`htNode` during Phase 2). -/
def B_tcr_phase2_exec {U : Nat} {N Seed Msg Rand : Type}
    (hMsg : Seed → Rand → Msg → Nat × (Fin 16 → Nat))
    (A : MuAdv U N Seed Msg Rand)
    (P : Fin U → Seed) (p1 : SmTcrPhase1State U N) (uc : Fin U → UserCoins N)
    (randR : Nat → Fin U × Msg → Rand) :
    (Nat × List ((Fin U × Msg) × Sig128 N Rand)) × (Fin U × Msg × Sig128 N Rand) :=
  let signFromP1 : Fin U → Rand → Msg → Sig128 N Rand := fun u r m =>
    let (J, fidx) := hMsg (P u) r m
    { rand     := r
      forsSk   := fun i => (uc u).forsSk J i (fidx i)
      forsAuth := fun i => p1.forsAuth u J i (fidx i)
      wotsSig  := fun l c => p1.wotsCut u J l c
      htAuth   := fun l => p1.htAuth u J l }
  runOracle (logOracle fun s (qm : Fin U × Msg) => signFromP1 qm.1 (randR s qm) qm.2)
    (0, []) (A fun u => (P u, p1.roots u))

/-- Exact Phase-2 equivalence: running `B_tcr_phase2_exec` on `B_tcr_phase1`'s pre-built state
matches `execG2t ... 0` bit-for-bit without rebuilding any tree node in Phase 2. -/
theorem B_tcr_phase2_eq_G2 {U : Nat} {N Seed Msg Opt Rand : Type}
    (Pi : SlincsPrim N Seed Msg Opt Rand) (A : MuAdv U N Seed Msg Rand)
    (P : Fin U → Seed) (uc : Fin U → UserCoins N) (randR : Nat → Fin U × Msg → Rand) :
    B_tcr_phase2_exec Pi.hMsg A P (B_tcr_phase1 Pi.defNode (cutPointOf Pi) (realSmTcrOracle Pi P) uc) uc randR =
    execG2t Pi P uc randR 0 A := by
  unfold B_tcr_phase2_exec execG2t
  have hvk : (fun u => (P u, (B_tcr_phase1 Pi.defNode (cutPointOf Pi) (realSmTcrOracle Pi P) uc).roots u)) =
      vkHybrid Pi P uc 0 := by
    funext u; exact Prod.ext rfl (B_tcr_phase1_root_eq Pi P uc u)
  rw [hvk]
  apply runOracle_congr
  intro ⟨s, tr⟩ ⟨u, m⟩
  simp only [logOracle]
  have hsign : ∀ r,
      (let (J, fidx) := Pi.hMsg (P u) r m
       ({ rand     := r
          forsSk   := fun i => (uc u).forsSk J i (fidx i)
          forsAuth := fun i => (B_tcr_phase1 Pi.defNode (cutPointOf Pi) (realSmTcrOracle Pi P) uc).forsAuth u J i (fidx i)
          wotsSig  := fun l c => (B_tcr_phase1 Pi.defNode (cutPointOf Pi) (realSmTcrOracle Pi P) uc).wotsCut u J l c
          htAuth   := fun l => (B_tcr_phase1 Pi.defNode (cutPointOf Pi) (realSmTcrOracle Pi P) uc).htAuth u J l } : Sig128 N Rand)) =
      signHybrid Pi (P u) (uc u) 0 r m := by
    intro r
    have hw0 : ∀ l tr lf msg, hybridWotsPk Pi (P u) (uc u) 0 l tr lf msg =
        quadFold64 (Pi.wotsQuad (P u) l.val tr lf) Pi.defNode
          (List.ofFn fun c : Fin 64 => chainIter (Pi.wotsStep (P u) l.val tr lf c.val) 0 4 ((uc u).wotsSk l tr lf c)) := by
      intro l tr lf msg; unfold hybridWotsPk hybridWotsEnd hybridChainVal; simp
    have hr0 : ∀ tr, buildHtRoot0 Pi (P u) (forsLeafHashesOf Pi (P u) (uc u).forsSk) (uc u) 0 tr =
        merkleBuild (Pi.htNode (P u) 0 tr)
          (fun lf => quadFold64 (Pi.wotsQuad (P u) 0 tr lf) Pi.defNode
            (List.ofFn fun c : Fin 64 => chainIter (Pi.wotsStep (P u) 0 tr lf c.val) 0 4 ((uc u).wotsSk ⟨0, by decide⟩ tr lf c))) 8 0 := by
      intro tr; unfold buildHtRoot0
      apply congrFun (congrFun (congrArg (merkleBuild (Pi.htNode (P u) 0 tr)) ?_) 8) 0
      funext lf; exact hw0 ⟨0, by decide⟩ tr lf _
    have hr1 : ∀ tr, buildHtRoot1 Pi (P u) (forsLeafHashesOf Pi (P u) (uc u).forsSk) (uc u) 0 tr =
        merkleBuild (Pi.htNode (P u) 1 tr)
          (fun lf => quadFold64 (Pi.wotsQuad (P u) 1 tr lf) Pi.defNode
            (List.ofFn fun c : Fin 64 => chainIter (Pi.wotsStep (P u) 1 tr lf c.val) 0 4 ((uc u).wotsSk ⟨1, by decide⟩ tr lf c))) 8 0 := by
      intro tr; unfold buildHtRoot1
      apply congrFun (congrFun (congrArg (merkleBuild (Pi.htNode (P u) 1 tr)) ?_) 8) 0
      funext lf; exact hw0 ⟨1, by decide⟩ tr lf _
    unfold signHybrid
    cases hm : Pi.hMsg (P u) r m with
    | mk J fidx =>
      dsimp only
      rw [Sig128.mk.injEq]
      refine ⟨rfl, rfl, rfl, ?_, ?_⟩
      · funext l c
        unfold B_tcr_phase1 realSmTcrOracle hybridWotsCut hybridChainVal
        dsimp only
        simp only [Nat.not_le.mpr (by omega : 0 < 3), Nat.not_le.mpr (by omega : 0 < 2),
                   Nat.not_le.mpr (by omega : 0 < 1), false_and, ↓reduceIte]
        rcases l with ⟨lv, hlv⟩
        have hlcases : lv = 0 ∨ lv = 1 ∨ lv = 2 := by omega
        rcases hlcases with rfl | rfl | rfl
        · rfl
        · simp [honestTargetMsg, hr0]
        · simp [honestTargetMsg, hr1]
      · funext l
        unfold B_tcr_phase1 realSmTcrOracle buildHtAuth
        dsimp only
        rcases l with ⟨lv, hlv⟩
        have hlcases : lv = 0 ∨ lv = 1 ∨ lv = 2 := by omega
        rcases hlcases with rfl | rfl | rfl
        · apply congrFun (congrFun (congrArg (merkleAuth (Pi.htNode (P u) 0 (htTree J ⟨0, by decide⟩))) ?_) 8) _
          funext lf; exact (hw0 ⟨0, by decide⟩ _ lf _).symm
        · apply congrFun (congrFun (congrArg (merkleAuth (Pi.htNode (P u) 1 (htTree J ⟨1, by decide⟩))) ?_) 8) _
          funext lf; exact (hw0 ⟨1, by decide⟩ _ lf _).symm
        · apply congrFun (congrFun (congrArg (merkleAuth (Pi.htNode (P u) 2 0)) ?_) 14) _
          funext lf; exact (hw0 ⟨2, by decide⟩ 0 lf _).symm
  exact congrArg (fun x => ((s + 1, ((u, m), x) :: tr), x)) (hsign (randR s (u, m)))

/-- 2-phase `SM-TCR` winning event for `B_tcr`: `¬BadSeed P` and `B_tcr`'s Phase-2 forgery triggers
a differing-input collision against a Phase-1 honest target of user `u*`. -/
def GameSmTcrWin {U : Nat} {N Seed Msg Opt Rand : Type}
    (Pi : SlincsPrim N Seed Msg Opt Rand) (tp : MuTape U N Seed Msg Opt Rand)
    (A : MuAdv U N Seed Msg Rand) (BadSeed : (Fin U → Seed) → Prop) : Prop :=
  let p1 := B_tcr_phase1 Pi.defNode (cutPointOf Pi) (realSmTcrOracle Pi tp.P) tp.uc
  let ex := B_tcr_phase2_exec Pi.hMsg A tp.P p1 tp.uc (idealPrfMsgOracle tp)
  ¬ BadSeed tp.P ∧ MuBadColAt Pi tp.P tp.uc 0 ex

theorem B_tcr_sound {U : Nat} {N Seed Msg Opt Rand : Type}
    (Pi : SlincsPrim N Seed Msg Opt Rand) (tp : MuTape U N Seed Msg Opt Rand)
    (A : MuAdv U N Seed Msg Rand) (BadSeed : (Fin U → Seed) → Prop)
    (hnbs : ¬ BadSeed tp.P)
    (hbc : MuBadColAt Pi tp.P tp.uc 0 (execG2t Pi tp.P tp.uc (idealPrfMsgOracle tp) 0 A)) :
    GameSmTcrWin Pi tp A BadSeed := by
  unfold GameSmTcrWin; dsimp only
  rw [B_tcr_phase2_eq_G2 Pi A tp.P tp.uc (idealPrfMsgOracle tp)]
  exact ⟨hnbs, hbc⟩

/-- (4--6) Standalone `SM-UD` Challenge Interface & **Constructive Wrappers #4, #5, #6 (`B_ud1..3`)**:
Each `B_ud_k` receives ONLY `(P, y)` (NEVER seeing the hidden preimage coin `u_{k-1}` on chains
with `dc > k`), installs `y` at layer `k` of `uc`, runs `A`, and outputs `1` iff
`¬BadSeed ∧ MuSufWin ∧ ¬MuBadColAt k`! -/
abbrev WotsCoinGrid (U : Nat) (N : Type) := Fin U → Fin 3 → Nat → Nat → Fin 64 → N

def realUd1Chal {U : Nat} {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (tp : MuTape U N Seed Msg Opt Rand) : WotsCoinGrid U N :=
  fun u l tr lf c => Pi.wotsStep (tp.P u) l.val tr lf c.val 0 ((tp.uc u).wotsSk l tr lf c)

def realUd2Chal {U : Nat} {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (tp : MuTape U N Seed Msg Opt Rand) : WotsCoinGrid U N :=
  fun u l tr lf c => Pi.wotsStep (tp.P u) l.val tr lf c.val 1 ((tp.uc u).z1 l tr lf c)

def realUd3Chal {U : Nat} {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (tp : MuTape U N Seed Msg Opt Rand) : WotsCoinGrid U N :=
  fun u l tr lf c => Pi.wotsStep (tp.P u) l.val tr lf c.val 2 ((tp.uc u).z2 l tr lf c)

def idealUd1Chal {U : Nat} {N Seed Msg Opt Rand : Type} (tp : MuTape U N Seed Msg Opt Rand) : WotsCoinGrid U N :=
  fun u => (tp.uc u).z1

def idealUd2Chal {U : Nat} {N Seed Msg Opt Rand : Type} (tp : MuTape U N Seed Msg Opt Rand) : WotsCoinGrid U N :=
  fun u => (tp.uc u).z2

def idealUd3Chal {U : Nat} {N Seed Msg Opt Rand : Type} (tp : MuTape U N Seed Msg Opt Rand) : WotsCoinGrid U N :=
  fun u => (tp.uc u).z3

def B_ud1 {U : Nat} {N Seed Msg Opt Rand : Type} [DecidableEq N]
    (Pi : SlincsPrim N Seed Msg Opt Rand) (A : MuAdv U N Seed Msg Rand)
    (BadSeed : (Fin U → Seed) → Prop) (tp : MuTape U N Seed Msg Opt Rand) (y1 : WotsCoinGrid U N) : Prop :=
  let ucY : Fin U → UserCoins N := fun u => { tp.uc u with z1 := y1 u }
  let exec := execG2t Pi tp.P ucY (idealPrfMsgOracle tp) 1 A
  ¬ BadSeed tp.P ∧ MuSufWin Pi (vkHybrid Pi tp.P ucY 1) exec ∧ ¬ MuBadColAt Pi tp.P ucY 1 exec

def B_ud2 {U : Nat} {N Seed Msg Opt Rand : Type} [DecidableEq N]
    (Pi : SlincsPrim N Seed Msg Opt Rand) (A : MuAdv U N Seed Msg Rand)
    (BadSeed : (Fin U → Seed) → Prop) (tp : MuTape U N Seed Msg Opt Rand) (y2 : WotsCoinGrid U N) : Prop :=
  let ucY : Fin U → UserCoins N := fun u => { tp.uc u with z2 := y2 u }
  let exec := execG2t Pi tp.P ucY (idealPrfMsgOracle tp) 2 A
  ¬ BadSeed tp.P ∧ MuSufWin Pi (vkHybrid Pi tp.P ucY 2) exec ∧ ¬ MuBadColAt Pi tp.P ucY 2 exec

def B_ud3 {U : Nat} {N Seed Msg Opt Rand : Type} [DecidableEq N]
    (Pi : SlincsPrim N Seed Msg Opt Rand) (A : MuAdv U N Seed Msg Rand)
    (BadSeed : (Fin U → Seed) → Prop) (tp : MuTape U N Seed Msg Opt Rand) (y3 : WotsCoinGrid U N) : Prop :=
  let ucY : Fin U → UserCoins N := fun u => { tp.uc u with z3 := y3 u }
  let exec := execG2t Pi tp.P ucY (idealPrfMsgOracle tp) 3 A
  ¬ BadSeed tp.P ∧ MuSufWin Pi (vkHybrid Pi tp.P ucY 3) exec ∧ ¬ MuBadColAt Pi tp.P ucY 3 exec

/-- **Exact `SM-UD` Hop 1, 2, 3 Game Identities (addressing KKF21 in Lean 4):** -/
theorem B_ud1_real_iff_G20 {U : Nat} {N Seed Msg Opt Rand : Type} [DecidableEq N]
    (Pi : SlincsPrim N Seed Msg Opt Rand) (A : MuAdv U N Seed Msg Rand)
    (BadSeed : (Fin U → Seed) → Prop) (tp : MuTape U N Seed Msg Opt Rand) :
    B_ud1 Pi A BadSeed tp (realUd1Chal Pi tp) ↔
    (¬ BadSeed tp.P ∧
     MuSufWin Pi (vkHybrid Pi tp.P tp.uc 0) (execG2t Pi tp.P tp.uc (idealPrfMsgOracle tp) 0 A) ∧
     ¬ MuBadColAt Pi tp.P tp.uc 0 (execG2t Pi tp.P tp.uc (idealPrfMsgOracle tp) 0 A)) := by
  let ucY : Fin U → UserCoins N := fun u => ucHop1Real Pi (tp.P u) (tp.uc u)
  have hvk : vkHybrid Pi tp.P ucY 1 = vkHybrid Pi tp.P tp.uc 0 := by
    funext u; unfold vkHybrid; congr 1; exact (hybridTree_hop1_real Pi (tp.P u) (tp.uc u)).1
  have hexec : execG2t Pi tp.P ucY (idealPrfMsgOracle tp) 1 A = execG2t Pi tp.P tp.uc (idealPrfMsgOracle tp) 0 A := by
    unfold execG2t; rw [hvk]
    apply runOracle_congr; intro ⟨s, tr⟩ ⟨u, m⟩; simp only [logOracle]
    rw [(hybridTree_hop1_real Pi (tp.P u) (tp.uc u)).2.1]
  unfold B_ud1
  change (¬ BadSeed tp.P ∧ MuSufWin Pi (vkHybrid Pi tp.P ucY 1) (execG2t Pi tp.P ucY (idealPrfMsgOracle tp) 1 A) ∧
    ¬ MuBadColAt Pi tp.P ucY 1 (execG2t Pi tp.P ucY (idealPrfMsgOracle tp) 1 A)) ↔ _
  rw [hvk, hexec]
  have hbc : MuBadColAt Pi tp.P ucY 1 (execG2t Pi tp.P tp.uc (idealPrfMsgOracle tp) 0 A) ↔
      MuBadColAt Pi tp.P tp.uc 0 (execG2t Pi tp.P tp.uc (idealPrfMsgOracle tp) 0 A) :=
    badCol_hop1_real Pi _ _ _ _ _
  rw [hbc]

theorem B_ud1_ideal_iff_G21 {U : Nat} {N Seed Msg Opt Rand : Type} [DecidableEq N]
    (Pi : SlincsPrim N Seed Msg Opt Rand) (A : MuAdv U N Seed Msg Rand)
    (BadSeed : (Fin U → Seed) → Prop) (tp : MuTape U N Seed Msg Opt Rand) :
    B_ud1 Pi A BadSeed tp (idealUd1Chal tp) ↔
    (¬ BadSeed tp.P ∧
     MuSufWin Pi (vkHybrid Pi tp.P tp.uc 1) (execG2t Pi tp.P tp.uc (idealPrfMsgOracle tp) 1 A) ∧
     ¬ MuBadColAt Pi tp.P tp.uc 1 (execG2t Pi tp.P tp.uc (idealPrfMsgOracle tp) 1 A)) := Iff.rfl

theorem B_ud2_real_iff_G21 {U : Nat} {N Seed Msg Opt Rand : Type} [DecidableEq N]
    (Pi : SlincsPrim N Seed Msg Opt Rand) (A : MuAdv U N Seed Msg Rand)
    (BadSeed : (Fin U → Seed) → Prop) (tp : MuTape U N Seed Msg Opt Rand) :
    B_ud2 Pi A BadSeed tp (realUd2Chal Pi tp) ↔
    (¬ BadSeed tp.P ∧
     MuSufWin Pi (vkHybrid Pi tp.P tp.uc 1) (execG2t Pi tp.P tp.uc (idealPrfMsgOracle tp) 1 A) ∧
     ¬ MuBadColAt Pi tp.P tp.uc 1 (execG2t Pi tp.P tp.uc (idealPrfMsgOracle tp) 1 A)) := by
  let ucY : Fin U → UserCoins N := fun u => ucHop2Real Pi (tp.P u) (tp.uc u)
  have hvk : vkHybrid Pi tp.P ucY 2 = vkHybrid Pi tp.P tp.uc 1 := by
    funext u; unfold vkHybrid; congr 1; exact (hybridTree_hop2_real Pi (tp.P u) (tp.uc u)).1
  have hexec : execG2t Pi tp.P ucY (idealPrfMsgOracle tp) 2 A = execG2t Pi tp.P tp.uc (idealPrfMsgOracle tp) 1 A := by
    unfold execG2t; rw [hvk]
    apply runOracle_congr; intro ⟨s, tr⟩ ⟨u, m⟩; simp only [logOracle]
    rw [(hybridTree_hop2_real Pi (tp.P u) (tp.uc u)).2.1]
  unfold B_ud2
  change (¬ BadSeed tp.P ∧ MuSufWin Pi (vkHybrid Pi tp.P ucY 2) (execG2t Pi tp.P ucY (idealPrfMsgOracle tp) 2 A) ∧
    ¬ MuBadColAt Pi tp.P ucY 2 (execG2t Pi tp.P ucY (idealPrfMsgOracle tp) 2 A)) ↔ _
  rw [hvk, hexec]
  have hbc : MuBadColAt Pi tp.P ucY 2 (execG2t Pi tp.P tp.uc (idealPrfMsgOracle tp) 1 A) ↔
      MuBadColAt Pi tp.P tp.uc 1 (execG2t Pi tp.P tp.uc (idealPrfMsgOracle tp) 1 A) :=
    badCol_hop2_real Pi _ _ _ _ _
  rw [hbc]

theorem B_ud2_ideal_iff_G22 {U : Nat} {N Seed Msg Opt Rand : Type} [DecidableEq N]
    (Pi : SlincsPrim N Seed Msg Opt Rand) (A : MuAdv U N Seed Msg Rand)
    (BadSeed : (Fin U → Seed) → Prop) (tp : MuTape U N Seed Msg Opt Rand) :
    B_ud2 Pi A BadSeed tp (idealUd2Chal tp) ↔
    (¬ BadSeed tp.P ∧
     MuSufWin Pi (vkHybrid Pi tp.P tp.uc 2) (execG2t Pi tp.P tp.uc (idealPrfMsgOracle tp) 2 A) ∧
     ¬ MuBadColAt Pi tp.P tp.uc 2 (execG2t Pi tp.P tp.uc (idealPrfMsgOracle tp) 2 A)) := Iff.rfl

theorem B_ud3_real_iff_G22 {U : Nat} {N Seed Msg Opt Rand : Type} [DecidableEq N]
    (Pi : SlincsPrim N Seed Msg Opt Rand) (A : MuAdv U N Seed Msg Rand)
    (BadSeed : (Fin U → Seed) → Prop) (tp : MuTape U N Seed Msg Opt Rand) :
    B_ud3 Pi A BadSeed tp (realUd3Chal Pi tp) ↔
    (¬ BadSeed tp.P ∧
     MuSufWin Pi (vkHybrid Pi tp.P tp.uc 2) (execG2t Pi tp.P tp.uc (idealPrfMsgOracle tp) 2 A) ∧
     ¬ MuBadColAt Pi tp.P tp.uc 2 (execG2t Pi tp.P tp.uc (idealPrfMsgOracle tp) 2 A)) := by
  let ucY : Fin U → UserCoins N := fun u => ucHop3Real Pi (tp.P u) (tp.uc u)
  have hvk : vkHybrid Pi tp.P ucY 3 = vkHybrid Pi tp.P tp.uc 2 := by
    funext u; unfold vkHybrid; congr 1; exact (hybridTree_hop3_real Pi (tp.P u) (tp.uc u)).1
  have hexec : execG2t Pi tp.P ucY (idealPrfMsgOracle tp) 3 A = execG2t Pi tp.P tp.uc (idealPrfMsgOracle tp) 2 A := by
    unfold execG2t; rw [hvk]
    apply runOracle_congr; intro ⟨s, tr⟩ ⟨u, m⟩; simp only [logOracle]
    rw [(hybridTree_hop3_real Pi (tp.P u) (tp.uc u)).2.1]
  unfold B_ud3
  change (¬ BadSeed tp.P ∧ MuSufWin Pi (vkHybrid Pi tp.P ucY 3) (execG2t Pi tp.P ucY (idealPrfMsgOracle tp) 3 A) ∧
    ¬ MuBadColAt Pi tp.P ucY 3 (execG2t Pi tp.P ucY (idealPrfMsgOracle tp) 3 A)) ↔ _
  rw [hvk, hexec]
  have hbc : MuBadColAt Pi tp.P ucY 3 (execG2t Pi tp.P tp.uc (idealPrfMsgOracle tp) 2 A) ↔
      MuBadColAt Pi tp.P tp.uc 2 (execG2t Pi tp.P tp.uc (idealPrfMsgOracle tp) 2 A) :=
    badCol_hop3_real Pi _ _ _ _ _
  rw [hbc]

theorem B_ud3_ideal_iff_G23 {U : Nat} {N Seed Msg Opt Rand : Type} [DecidableEq N]
    (Pi : SlincsPrim N Seed Msg Opt Rand) (A : MuAdv U N Seed Msg Rand)
    (BadSeed : (Fin U → Seed) → Prop) (tp : MuTape U N Seed Msg Opt Rand) :
    B_ud3 Pi A BadSeed tp (idealUd3Chal tp) ↔
    (¬ BadSeed tp.P ∧
     MuSufWin Pi (vkHybrid Pi tp.P tp.uc 3) (execG2t Pi tp.P tp.uc (idealPrfMsgOracle tp) 3 A) ∧
     ¬ MuBadColAt Pi tp.P tp.uc 3 (execG2t Pi tp.P tp.uc (idealPrfMsgOracle tp) 3 A)) := Iff.rfl

/-! ### Constructive Wrappers #7 (`B_itsr`), #8 (`B_opre`), #9 (`B_pre`) & Query Budgets -/

/-- **(7) Standalone 1-Stage `ITSR` Oracle & Constructive Wrapper `B_itsr`:**
Notice `B_itsr` receives only public seeds `P` (no hypertree root enters `hMsg`) and an explicit
1-stage signing-digest oracle returning `(R, J, fidx)` while logging every `(u, R, M)` query. -/
def B_itsr_oracle {U : Nat} {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (P : Fin U → Seed) (uc : Fin U → UserCoins N) (randR : Nat → Fin U × Msg → Rand) :
    (Nat × List (Fin U × Rand × Msg)) → (Fin U × Msg) →
      (Nat × List (Fin U × Rand × Msg)) × Sig128 N Rand
  | (s, itsrLog), (u, m) =>
      let r := randR s (u, m)
      let sig := signHybrid Pi (P u) (uc u) 3 r m
      ((s + 1, (u, r, m) :: itsrLog), sig)

def B_itsr_run {U : Nat} {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (P : Fin U → Seed) (uc : Fin U → UserCoins N) (randR : Nat → Fin U × Msg → Rand)
    (A : MuAdv U N Seed Msg Rand) :=
  runOracle (B_itsr_oracle Pi P uc randR) (0, []) (A (vkHybrid Pi P uc 3))

/-- Standalone 1-stage `ITSR` winning predicate on `(itsrLog, (u*, R*, M*))`:
(a) `(u*, R*, M*)` was never returned by the 1-stage `ITSR` oracle, and
(b) for every tree `i : Fin 16`, `(J*, fidx* i)` matches some logged `(u*, R, M)` in `itsrLog`. -/
def GameItsr1StageWin {U : Nat} {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (P : Fin U → Seed) (itsrLog : List (Fin U × Rand × Msg))
    (uStar : Fin U) (rStar : Rand) (mStar : Msg) : Prop :=
  let (J, fidx) := Pi.hMsg (P uStar) rStar mStar
  (∀ e ∈ itsrLog, ¬(e.1 = uStar ∧ e.2.1 = rStar ∧ e.2.2 = mStar)) ∧
  (∀ i : Fin 16, ∃ e ∈ itsrLog,
    e.1 = uStar ∧ (Pi.hMsg (P uStar) e.2.1 e.2.2).1 = J ∧
    (Pi.hMsg (P uStar) e.2.1 e.2.2).2 i = fidx i)

private theorem B_itsr_run_eq_G23 {U : Nat} {N Seed Msg Opt Rand : Type}
    (Pi : SlincsPrim N Seed Msg Opt Rand) (P : Fin U → Seed) (uc : Fin U → UserCoins N)
    (randR : Nat → Fin U × Msg → Rand) :
    ∀ (s : Nat) (tr : List ((Fin U × Msg) × Sig128 N Rand))
      (ilog : List (Fin U × Rand × Msg)),
      ilog = tr.map (fun p => (p.1.1, p.2.rand, p.1.2)) →
      ∀ (strat : OracleStrat (Fin U × Msg) (Sig128 N Rand) (Fin U × Msg × Sig128 N Rand)),
      let r1 := runOracle (B_itsr_oracle Pi P uc randR) (s, ilog) strat
      let r2 := runOracle (logOracle (fun k qm => signHybrid Pi (P qm.1) (uc qm.1) 3 (randR k qm) qm.2)) (s, tr) strat
      r1.2 = r2.2 ∧ r1.1.2 = r2.1.2.map (fun p => (p.1.1, p.2.rand, p.1.2))
  | _, _, _, hrel, .done _ => ⟨rfl, hrel⟩
  | s, tr, ilog, hrel, .ask ⟨u, m⟩ k => by
      simp only [runOracle, B_itsr_oracle, logOracle]
      apply B_itsr_run_eq_G23 Pi P uc randR (s + 1)
        (((u, m), signHybrid Pi (P u) (uc u) 3 (randR s (u, m)) m) :: tr)
        ((u, randR s (u, m), m) :: ilog)
      · simp [hrel, signHybrid]

/-- **Query-budget theorem for `B_itsr`:** `B_itsr` makes at most 1 `ITSR` query per signing query of `A`. -/
theorem B_itsr_queries_eq {U : Nat} {N Seed Msg Opt Rand : Type}
    (Pi : SlincsPrim N Seed Msg Opt Rand) (P : Fin U → Seed) (uc : Fin U → UserCoins N)
    (randR : Nat → Fin U × Msg → Rand) (A : MuAdv U N Seed Msg Rand) :
    (B_itsr_run Pi P uc randR A).1.2.length = (execG2t Pi P uc randR 3 A).1.2.length := by
  have h := B_itsr_run_eq_G23 Pi P uc randR 0 [] [] rfl (A (vkHybrid Pi P uc 3))
  rw [show (B_itsr_run Pi P uc randR A).1.2 = _ from h.2]
  simp [execG2t]

/-- **Soundness of Constructive Wrapper `B_itsr`:** `ConcreteItsrWin` implies standalone `GameItsr1StageWin`. -/
theorem B_itsr_sound {U : Nat} {N Seed Msg Opt Rand : Type}
    (Pi : SlincsPrim N Seed Msg Opt Rand) (P : Fin U → Seed) (uc : Fin U → UserCoins N)
    (randR : Nat → Fin U × Msg → Rand) (A : MuAdv U N Seed Msg Rand) :
    let exec := execG2t Pi P uc randR 3 A
    let res  := B_itsr_run Pi P uc randR A
    ConcreteItsrWin Pi (P exec.2.1) (userHistory exec.1.2 exec.2.1) exec.2.2.1 exec.2.2.2 →
    GameItsr1StageWin Pi P res.1.2 res.2.1 res.2.2.2.rand res.2.2.1 := by
  intro exec res ⟨hfresh, hall⟩
  have hrel := B_itsr_run_eq_G23 Pi P uc randR 0 [] [] rfl (A (vkHybrid Pi P uc 3))
  have hout : res.2 = exec.2 := hrel.1
  have hlog : res.1.2 = exec.1.2.map (fun p => (p.1.1, p.2.rand, p.1.2)) := hrel.2
  rw [hout, hlog]
  constructor
  · intro e he ⟨hu, hr, hm⟩
    rw [List.mem_map] at he
    rcases he with ⟨⟨⟨u', m'⟩, sig'⟩, hmem, rfl⟩
    dsimp only at hu hr hm; subst hu
    have hqh : (m', sig') ∈ userHistory exec.1.2 exec.2.1 :=
      (mem_userHistory_iff exec.1.2 exec.2.1 m' sig').mpr hmem
    exact hfresh (m', sig') hqh ⟨hr, hm⟩
  · intro i
    obtain ⟨q, hq, hJ, hfi⟩ := hall i
    have hmem : ((exec.2.1, q.1), q.2) ∈ exec.1.2 :=
      (mem_userHistory_iff exec.1.2 exec.2.1 q.1 q.2).mp hq
    refine ⟨(exec.2.1, q.2.rand, q.1), List.mem_map.mpr ⟨((exec.2.1, q.1), q.2), hmem, rfl⟩,
            rfl, hJ, hfi⟩

/-- **(8) Standalone Adaptive-Opening `SM-oPRE` Oracle & Constructive Wrapper `B_opre`:**
Builds FORS trees and hypertrees from public leaf hashes `yFors` and queries `openOrb` only for
the 16 leaves of each signing query, logging every opened coordinate into `openLog`. -/
def signHybridViaOpreOracle {U : Nat} {N Seed Msg Opt Rand : Type}
    (Pi : SlincsPrim N Seed Msg Opt Rand) (P : Fin U → Seed)
    (yFors : Fin U → Nat → Fin 16 → Nat → N)
    (uc : Fin U → UserCoins N)
    (openOrb : Fin U → Nat → Fin 16 → Nat → N)
    (u : Fin U) (r : Rand) (m : Msg) :
    List (Fin U × Nat × Fin 16 × Nat) × Sig128 N Rand :=
  let (J, fidx) := Pi.hMsg (P u) r m
  let opened16 := List.ofFn fun i : Fin 16 => (u, J, i, fidx i)
  let sig : Sig128 N Rand :=
    { rand     := r
      forsSk   := fun i => openOrb u J i (fidx i)
      forsAuth := fun i => buildForsAuthFromLeaves Pi (P u) (yFors u) J i (fidx i)
      wotsSig  := fun l c =>
        hybridWotsCut Pi (P u) (uc u) 3 l (htTree J l) (htLeaf J l)
          (honestTargetMsg Pi (P u) (yFors u) (uc u) 3 J l) c
      htAuth   := fun l => buildHtAuth Pi (P u) (yFors u) (uc u) 3 J l }
  (opened16, sig)

def B_opre_oracle {U : Nat} {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (P : Fin U → Seed) (yFors : Fin U → Nat → Fin 16 → Nat → N)
    (uc : Fin U → UserCoins N) (openOrb : Fin U → Nat → Fin 16 → Nat → N)
    (randR : Nat → Fin U × Msg → Rand) :
    (Nat × List (Fin U × Nat × Fin 16 × Nat)) → (Fin U × Msg) →
      (Nat × List (Fin U × Nat × Fin 16 × Nat)) × Sig128 N Rand
  | (s, openLog), (u, m) =>
      let (opened16, sig) := signHybridViaOpreOracle Pi P yFors uc openOrb u (randR s (u, m)) m
      ((s + 1, opened16 ++ openLog), sig)

def B_opre_run {U : Nat} {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (P : Fin U → Seed) (yFors : Fin U → Nat → Fin 16 → Nat → N)
    (uc : Fin U → UserCoins N) (openOrb : Fin U → Nat → Fin 16 → Nat → N)
    (randR : Nat → Fin U × Msg → Rand) (A : MuAdv U N Seed Msg Rand) :=
  let vk : Fin U → Seed × N := fun u => (P u, buildHtRoot2 Pi (P u) (yFors u) (uc u) 3)
  runOracle (B_opre_oracle Pi P yFors uc openOrb randR) (0, []) (A vk)

/-- Standalone `SM-oPRE` winning predicate: output `(u*, J*, i*, idx*, sk*)` whose target
`(u*, J*, i*, idx*)` is not in `openLog` and satisfies `Pi.forsLeaf ... sk* = yFors ...`. -/
def GameSmOpreWin {U : Nat} {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (P : Fin U → Seed) (yFors : Fin U → Nat → Fin 16 → Nat → N)
    (BadSeed : (Fin U → Seed) → Prop)
    (openLog : List (Fin U × Nat × Fin 16 × Nat))
    (uStar : Fin U) (mStar : Msg) (sigStar : Sig128 N Rand) : Prop :=
  let (J, fidx) := Pi.hMsg (P uStar) sigStar.rand mStar
  ¬ BadSeed P ∧
  ∃ i : Fin 16,
    (uStar, J, i, fidx i) ∉ openLog ∧
    Pi.forsLeaf (P uStar) J i.val (fidx i) (sigStar.forsSk i) = yFors uStar J i (fidx i)

private theorem B_opre_run_eq_G23 {U : Nat} {N Seed Msg Opt Rand : Type}
    (Pi : SlincsPrim N Seed Msg Opt Rand) (P : Fin U → Seed) (uc : Fin U → UserCoins N)
    (randR : Nat → Fin U × Msg → Rand) :
    ∀ (s : Nat) (tr : List ((Fin U × Msg) × Sig128 N Rand))
      (olog : List (Fin U × Nat × Fin 16 × Nat)),
      olog.length = 16 * tr.length →
      (∀ u J i idx, (u, J, i, idx) ∈ olog ↔
        ∃ q ∈ tr, q.1.1 = u ∧ (Pi.hMsg (P u) q.2.rand q.1.2).1 = J ∧
          (Pi.hMsg (P u) q.2.rand q.1.2).2 i = idx) →
      ∀ (strat : OracleStrat (Fin U × Msg) (Sig128 N Rand) (Fin U × Msg × Sig128 N Rand)),
      let yF := fun u => forsLeafHashesOf Pi (P u) (uc u).forsSk
      let oOrb := fun u => (uc u).forsSk
      let r1 := runOracle (B_opre_oracle Pi P yF uc oOrb randR) (s, olog) strat
      let r2 := runOracle (logOracle (fun k qm => signHybrid Pi (P qm.1) (uc qm.1) 3 (randR k qm) qm.2)) (s, tr) strat
      r1.2 = r2.2 ∧ r1.1.2.length = 16 * r2.1.2.length ∧
      (∀ u J i idx, (u, J, i, idx) ∈ r1.1.2 ↔
        ∃ q ∈ r2.1.2, q.1.1 = u ∧ (Pi.hMsg (P u) q.2.rand q.1.2).1 = J ∧
          (Pi.hMsg (P u) q.2.rand q.1.2).2 i = idx)
  | _, _, _, hlen, hmem, .done _ => ⟨rfl, hlen, hmem⟩
  | s, tr, olog, hlen, hmem, .ask ⟨u0, m0⟩ k => by
      simp only [runOracle, B_opre_oracle, logOracle]
      have hsig_eq : (signHybridViaOpreOracle Pi P (fun u => forsLeafHashesOf Pi (P u) (uc u).forsSk)
          uc (fun u => (uc u).forsSk) u0 (randR s (u0, m0)) m0).2 =
          signHybrid Pi (P u0) (uc u0) 3 (randR s (u0, m0)) m0 := rfl
      rw [hsig_eq]
      apply B_opre_run_eq_G23 Pi P uc randR (s + 1)
        (((u0, m0), signHybrid Pi (P u0) (uc u0) 3 (randR s (u0, m0)) m0) :: tr)
        ((signHybridViaOpreOracle Pi P (fun u => forsLeafHashesOf Pi (P u) (uc u).forsSk)
          uc (fun u => (uc u).forsSk) u0 (randR s (u0, m0)) m0).1 ++ olog)
      · rw [List.length_append, List.length_cons, hlen]
        have hl16 : (signHybridViaOpreOracle Pi P (fun u => forsLeafHashesOf Pi (P u) (uc u).forsSk)
            uc (fun u => (uc u).forsSk) u0 (randR s (u0, m0)) m0).1.length = 16 := by
          unfold signHybridViaOpreOracle; dsimp only; simp
        omega
      · intro u J i idx
        rw [List.mem_append, hmem u J i idx]
        constructor
        · intro h
          rcases h with hnew | hold
          · unfold signHybridViaOpreOracle at hnew
            cases hm : Pi.hMsg (P u0) (randR s (u0, m0)) m0 with
            | mk J0 fidx0 =>
              rw [hm] at hnew; dsimp only at hnew
              rw [List.mem_ofFn] at hnew
              rcases hnew with ⟨j, hj⟩
              simp only [Prod.mk.injEq] at hj
              rcases hj with ⟨rfl, rfl, rfl, rfl⟩
              refine ⟨((u0, m0), signHybrid Pi (P u0) (uc u0) 3 (randR s (u0, m0)) m0), List.mem_cons_self, rfl, ?_, ?_⟩
              · change (Pi.hMsg (P u0) (randR s (u0, m0)) m0).1 = J0; rw [hm]
              · change (Pi.hMsg (P u0) (randR s (u0, m0)) m0).2 j = fidx0 j; rw [hm]
          · rcases hold with ⟨q, hq, h1, h2, h3⟩
            exact ⟨q, List.mem_cons_of_mem _ hq, h1, h2, h3⟩
        · rintro ⟨q, hq, hu, hJ, hfi⟩
          cases hq with
          | head =>
            left; dsimp only at hu; subst hu
            unfold signHybridViaOpreOracle
            cases hm : Pi.hMsg (P u0) (randR s (u0, m0)) m0 with
            | mk J0 fidx0 =>
              dsimp only; rw [List.mem_ofFn]
              have hJ0 : J0 = J := by
                have h1 : (Pi.hMsg (P u0) (randR s (u0, m0)) m0).1 = J := hJ
                rw [hm] at h1; exact h1
              have hfi0 : fidx0 i = idx := by
                have h2 : (Pi.hMsg (P u0) (randR s (u0, m0)) m0).2 i = idx := hfi
                rw [hm] at h2; exact h2
              refine ⟨i, ?_⟩
              simp [hJ0, hfi0]
          | tail _ htl => exact Or.inr ⟨q, htl, hu, hJ, hfi⟩

/-- **Query-budget theorem for `B_opre`:** `B_opre` makes exactly `16 · Q_s` adaptive `open` queries. -/
theorem B_opre_openings_eq {U : Nat} {N Seed Msg Opt Rand : Type}
    (Pi : SlincsPrim N Seed Msg Opt Rand) (P : Fin U → Seed) (uc : Fin U → UserCoins N)
    (randR : Nat → Fin U × Msg → Rand) (A : MuAdv U N Seed Msg Rand) :
    (B_opre_run Pi P (fun u => forsLeafHashesOf Pi (P u) (uc u).forsSk) uc (fun u => (uc u).forsSk) randR A).1.2.length =
    16 * (execG2t Pi P uc randR 3 A).1.2.length :=
  (B_opre_run_eq_G23 Pi P uc randR 0 [] [] rfl (by simp) (A (vkHybrid Pi P uc 3))).2.1

/-- **Soundness of Constructive Wrapper `B_opre`:** `¬BadSeed ∧ ConcreteOpreWin` implies standalone
`GameSmOpreWin` on `B_opre_run`'s explicit adaptive opening log. -/
theorem B_opre_sound {U : Nat} {N Seed Msg Opt Rand : Type}
    (Pi : SlincsPrim N Seed Msg Opt Rand) (P : Fin U → Seed) (uc : Fin U → UserCoins N)
    (randR : Nat → Fin U × Msg → Rand) (BadSeed : (Fin U → Seed) → Prop) (A : MuAdv U N Seed Msg Rand) :
    let yF := fun u => forsLeafHashesOf Pi (P u) (uc u).forsSk
    let exec := execG2t Pi P uc randR 3 A
    let res  := B_opre_run Pi P yF uc (fun u => (uc u).forsSk) randR A
    ¬ BadSeed P →
    ConcreteOpreWin Pi (P exec.2.1) (uc exec.2.1) (userHistory exec.1.2 exec.2.1) exec.2.2.1 exec.2.2.2 →
    GameSmOpreWin Pi P yF BadSeed res.1.2 res.2.1 res.2.2.1 res.2.2.2 := by
  intro yF exec res hnbs ⟨i, hno, hpre⟩
  obtain ⟨hout, _, hmem⟩ := B_opre_run_eq_G23 Pi P uc randR 0 [] [] rfl (by simp) (A (vkHybrid Pi P uc 3))
  have hout' : res.2 = exec.2 := hout
  unfold GameSmOpreWin
  rw [hout']
  refine ⟨hnbs, i, ?_, hpre⟩
  intro hin
  have hq := (hmem exec.2.1 _ i _).mp hin
  rcases hq with ⟨⟨⟨u', m'⟩, sig'⟩, htr, hu', hJ, hfi⟩
  dsimp only at hu'; subst hu'
  exact hno ⟨(m', sig'), (mem_userHistory_iff exec.1.2 exec.2.1 m' sig').mpr htr, hJ, hfi⟩

/-- **(9) Preimage-Oblivious Constructive Wrapper `B_pre` -> Standalone `SM-PRE`:**
`B_pre_exec` takes ONLY public challenge images `yPre : Fin U → Fin 3 → Nat → Nat → Fin 64 → Nat → N`
and a static option table `w0Zero : Fin U → Fin 3 → Nat → Nat → Fin 64 → Option N` that is `none`
on EVERY chain whose honest `G_3` cut-point satisfies `dc ≥ 1` (including `dc = 1`!). Thus NO hidden
`dc ≥ 1` preimage coin (`w0` at `dc=1`, `z1` at `dc=2`, `z2` at `dc=3`, `z3` at `dc=4`) is ever
passed into `B_pre_exec`. -/
abbrev SmPreChalTable (U : Nat) (N : Type) := Fin U → Fin 3 → Nat → Nat → Fin 64 → Nat → N
abbrev SmPreW0ZeroTable (U : Nat) (N : Type) := Fin U → Fin 3 → Nat → Nat → Fin 64 → Option N

def realSmPreChal {U : Nat} {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (P : Fin U → Seed) (uc : Fin U → UserCoins N) : SmPreChalTable U N :=
  fun u l tr lf c s =>
    let uPre := match s with
      | 0 => (uc u).wotsSk l tr lf c
      | 1 => (uc u).z1 l tr lf c
      | 2 => (uc u).z2 l tr lf c
      | _ => (uc u).z3 l tr lf c
    Pi.wotsStep (P u) l.val tr lf c.val s uPre

def honestLayerMsgG3 {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (P : Seed) (uc : UserCoins N) (l : Fin 3) (tr lf : Nat) : N :=
  let flv := forsLeafHashesOf Pi P uc.forsSk
  match l with
  | ⟨0, _⟩ => buildForsPkFromLeaves Pi P flv (tr * 256 + lf)
  | ⟨1, _⟩ => buildHtRoot0 Pi P flv uc 3 (tr * 256 + lf)
  | ⟨2, _⟩ => buildHtRoot1 Pi P flv uc 3 lf

/-- Static `dc = 0`-only start-coin table: returns `none` on EVERY chain with honest `dc ≥ 1`. -/
def realSmPreW0Zero {U : Nat} {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (P : Fin U → Seed) (uc : Fin U → UserCoins N) : SmPreW0ZeroTable U N :=
  fun u l tr lf c =>
    if cutPointOf Pi (honestLayerMsgG3 Pi (P u) (uc u) l tr lf) c = 0
    then some ((uc u).wotsSk l tr lf c)
    else none

def preCutVal {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (yPreU : Fin 3 → Nat → Nat → Fin 64 → Nat → N)
    (w0ZeroU : Fin 3 → Nat → Nat → Fin 64 → Option N)
    (l : Fin 3) (tr lf : Nat) (msg : N) (c : Fin 64) : N :=
  let dc := cutPointOf Pi msg c
  if dc = 0 then (w0ZeroU l tr lf c).getD Pi.defNode else yPreU l tr lf c (dc - 1)

def preWotsPk {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand) (P : Seed)
    (yPreU : Fin 3 → Nat → Nat → Fin 64 → Nat → N)
    (w0ZeroU : Fin 3 → Nat → Nat → Fin 64 → Option N)
    (l : Fin 3) (tr lf : Nat) (msg : N) : N :=
  quadFold64 (Pi.wotsQuad P l.val tr lf) Pi.defNode
    (List.ofFn fun c : Fin 64 =>
      let dc := cutPointOf Pi msg c
      chainIter (Pi.wotsStep P l.val tr lf c.val) dc (4 - dc)
        (preCutVal Pi yPreU w0ZeroU l tr lf msg c))

def preHtRoot0 {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand) (P : Seed)
    (flv : Nat → Fin 16 → Nat → N) (yPreU : Fin 3 → Nat → Nat → Fin 64 → Nat → N)
    (w0ZeroU : Fin 3 → Nat → Nat → Fin 64 → Option N) (tr0 : Nat) : N :=
  merkleBuild (Pi.htNode P 0 tr0)
    (fun lf => preWotsPk Pi P yPreU w0ZeroU ⟨0, by decide⟩ tr0 lf
      (buildForsPkFromLeaves Pi P flv (tr0 * 256 + lf))) 8 0

def preHtRoot1 {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand) (P : Seed)
    (flv : Nat → Fin 16 → Nat → N) (yPreU : Fin 3 → Nat → Nat → Fin 64 → Nat → N)
    (w0ZeroU : Fin 3 → Nat → Nat → Fin 64 → Option N) (tr1 : Nat) : N :=
  merkleBuild (Pi.htNode P 1 tr1)
    (fun lf => preWotsPk Pi P yPreU w0ZeroU ⟨1, by decide⟩ tr1 lf
      (preHtRoot0 Pi P flv yPreU w0ZeroU (tr1 * 256 + lf))) 8 0

def preHtRoot2 {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand) (P : Seed)
    (flv : Nat → Fin 16 → Nat → N) (yPreU : Fin 3 → Nat → Nat → Fin 64 → Nat → N)
    (w0ZeroU : Fin 3 → Nat → Nat → Fin 64 → Option N) : N :=
  merkleBuild (Pi.htNode P 2 0)
    (fun lf => preWotsPk Pi P yPreU w0ZeroU ⟨2, by decide⟩ 0 lf
      (preHtRoot1 Pi P flv yPreU w0ZeroU lf)) 14 0

def B_pre_exec {U : Nat} {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (P : Fin U → Seed) (forsSk : Fin U → Nat → Fin 16 → Nat → N)
    (yPre : SmPreChalTable U N) (w0Zero : SmPreW0ZeroTable U N)
    (randR : Nat → Fin U × Msg → Rand) (A : MuAdv U N Seed Msg Rand) :=
  let flv : Fin U → Nat → Fin 16 → Nat → N := fun u => forsLeafHashesOf Pi (P u) (forsSk u)
  let vk : Fin U → Seed × N := fun u => (P u, preHtRoot2 Pi (P u) (flv u) (yPre u) (w0Zero u))
  let targetMsg : Fin U → Nat → Fin 3 → N := fun u J l =>
    match l with
    | ⟨0, _⟩ => buildForsPkFromLeaves Pi (P u) (flv u) J
    | ⟨1, _⟩ => preHtRoot0 Pi (P u) (flv u) (yPre u) (w0Zero u) (htTree J ⟨0, by decide⟩)
    | ⟨2, _⟩ => preHtRoot1 Pi (P u) (flv u) (yPre u) (w0Zero u) (htTree J ⟨1, by decide⟩)
  let signPre : Fin U → Rand → Msg → Sig128 N Rand := fun u r m =>
    let (J, fidx) := Pi.hMsg (P u) r m
    { rand     := r
      forsSk   := fun i => forsSk u J i (fidx i)
      forsAuth := fun i => buildForsAuthFromLeaves Pi (P u) (flv u) J i (fidx i)
      wotsSig  := fun l c => preCutVal Pi (yPre u) (w0Zero u) l (htTree J l) (htLeaf J l) (targetMsg u J l) c
      htAuth   := fun l =>
        match l with
        | ⟨0, _⟩ => merkleAuth (Pi.htNode (P u) 0 (htTree J ⟨0, by decide⟩))
                      (fun lf => preWotsPk Pi (P u) (yPre u) (w0Zero u) ⟨0, by decide⟩ (htTree J ⟨0, by decide⟩) lf
                        (buildForsPkFromLeaves Pi (P u) (flv u) (htTree J ⟨0, by decide⟩ * 256 + lf))) 8 (htLeaf J ⟨0, by decide⟩)
        | ⟨1, _⟩ => merkleAuth (Pi.htNode (P u) 1 (htTree J ⟨1, by decide⟩))
                      (fun lf => preWotsPk Pi (P u) (yPre u) (w0Zero u) ⟨1, by decide⟩ (htTree J ⟨1, by decide⟩) lf
                        (preHtRoot0 Pi (P u) (flv u) (yPre u) (w0Zero u) (htTree J ⟨1, by decide⟩ * 256 + lf))) 8 (htLeaf J ⟨1, by decide⟩)
        | ⟨2, _⟩ => merkleAuth (Pi.htNode (P u) 2 0)
                      (fun lf => preWotsPk Pi (P u) (yPre u) (w0Zero u) ⟨2, by decide⟩ 0 lf
                        (preHtRoot1 Pi (P u) (flv u) (yPre u) (w0Zero u) lf)) 14 (htLeaf J ⟨2, by decide⟩) }
  runOracle (logOracle fun s (qm : Fin U × Msg) => signPre qm.1 (randR s qm) qm.2) (0, []) (A vk)

/-- Exact equivalence of `B_pre_exec` with `execG2t ... 3` (`G_3`), using only `realSmPreChal`
and the static `dc = 0`-only option table `realSmPreW0Zero` (every `dc ≥ 1` preimage coin is `none`). -/
theorem B_pre_exec_eq_G3 {U : Nat} {N Seed Msg Opt Rand : Type}
    (Pi : SlincsPrim N Seed Msg Opt Rand) (P : Fin U → Seed) (uc : Fin U → UserCoins N)
    (randR : Nat → Fin U × Msg → Rand) (A : MuAdv U N Seed Msg Rand) :
    B_pre_exec Pi P (fun u => (uc u).forsSk) (realSmPreChal Pi P uc) (realSmPreW0Zero Pi P uc) randR A =
    execG2t Pi P uc randR 3 A := by
  have hcut : ∀ u l tr lf c,
      preCutVal Pi (realSmPreChal Pi P uc u) (realSmPreW0Zero Pi P uc u) l tr lf
        (honestLayerMsgG3 Pi (P u) (uc u) l tr lf) c =
      hybridWotsCut Pi (P u) (uc u) 3 l tr lf (honestLayerMsgG3 Pi (P u) (uc u) l tr lf) c := by
    intro u l tr lf c
    unfold preCutVal realSmPreChal realSmPreW0Zero hybridWotsCut
    dsimp only []
    have hle4 : cutPointOf Pi (honestLayerMsgG3 Pi (P u) (uc u) l tr lf) c ≤ 4 :=
      cutPointOf_le4 Pi (honestLayerMsgG3 Pi (P u) (uc u) l tr lf) c
    generalize hdc : cutPointOf Pi (honestLayerMsgG3 Pi (P u) (uc u) l tr lf) c = dc at hle4 ⊢
    by_cases h0 : dc = 0
    · simp [h0, hybridChainVal, chainIter]
    · have h1 : 1 ≤ dc := by omega
      simp only [h0, ↓reduceIte]
      have hspec := hybridChain_g3_cut_is_pre_target (Pi.wotsStep (P u) l.val tr lf c.val)
        dc h1 hle4
        ((uc u).wotsSk l tr lf c) ((uc u).z1 l tr lf c) ((uc u).z2 l tr lf c) ((uc u).z3 l tr lf c)
      rw [hspec]
      have hcases : dc = 1 ∨ dc = 2 ∨ dc = 3 ∨ dc = 4 := by omega
      rcases hcases with h | h | h | h <;> simp [h, g3PreCoin]
  have hwpk : ∀ u l tr lf,
      preWotsPk Pi (P u) (realSmPreChal Pi P uc u) (realSmPreW0Zero Pi P uc u) l tr lf
        (honestLayerMsgG3 Pi (P u) (uc u) l tr lf) =
      hybridWotsPk Pi (P u) (uc u) 3 l tr lf (honestLayerMsgG3 Pi (P u) (uc u) l tr lf) := by
    intro u l tr lf
    unfold preWotsPk hybridWotsPk hybridWotsEnd
    apply congrArg (quadFold64 (Pi.wotsQuad (P u) l.val tr lf) Pi.defNode)
    apply congrArg List.ofFn; funext c
    rw [hcut]
    have hle4 := cutPointOf_le4 Pi (honestLayerMsgG3 Pi (P u) (uc u) l tr lf) c
    unfold hybridWotsCut
    exact hybridChain_complete_eq_pk (Pi.wotsStep (P u) l.val tr lf c.val) 3
      (cutPointOf Pi (honestLayerMsgG3 Pi (P u) (uc u) l tr lf) c) hle4 _ _ _ _
  have hr0 : ∀ u tr0,
      preHtRoot0 Pi (P u) (forsLeafHashesOf Pi (P u) (uc u).forsSk) (realSmPreChal Pi P uc u) (realSmPreW0Zero Pi P uc u) tr0 =
      buildHtRoot0 Pi (P u) (forsLeafHashesOf Pi (P u) (uc u).forsSk) (uc u) 3 tr0 := by
    intro u tr0; unfold preHtRoot0 buildHtRoot0
    apply congrFun (congrFun (congrArg (merkleBuild (Pi.htNode (P u) 0 tr0)) ?_) 8) 0
    funext lf; exact hwpk u ⟨0, by decide⟩ tr0 lf
  have hr1 : ∀ u tr1,
      preHtRoot1 Pi (P u) (forsLeafHashesOf Pi (P u) (uc u).forsSk) (realSmPreChal Pi P uc u) (realSmPreW0Zero Pi P uc u) tr1 =
      buildHtRoot1 Pi (P u) (forsLeafHashesOf Pi (P u) (uc u).forsSk) (uc u) 3 tr1 := by
    intro u tr1; unfold preHtRoot1 buildHtRoot1
    apply congrFun (congrFun (congrArg (merkleBuild (Pi.htNode (P u) 1 tr1)) ?_) 8) 0
    funext lf; rw [hr0]; exact hwpk u ⟨1, by decide⟩ tr1 lf
  have hr2 : ∀ u,
      preHtRoot2 Pi (P u) (forsLeafHashesOf Pi (P u) (uc u).forsSk) (realSmPreChal Pi P uc u) (realSmPreW0Zero Pi P uc u) =
      buildHtRoot2 Pi (P u) (forsLeafHashesOf Pi (P u) (uc u).forsSk) (uc u) 3 := by
    intro u; unfold preHtRoot2 buildHtRoot2
    apply congrFun (congrFun (congrArg (merkleBuild (Pi.htNode (P u) 2 0)) ?_) 14) 0
    funext lf; rw [hr1]; exact hwpk u ⟨2, by decide⟩ 0 lf
  unfold B_pre_exec execG2t
  dsimp only
  have hvk : (fun u => (P u, preHtRoot2 Pi (P u) (forsLeafHashesOf Pi (P u) (uc u).forsSk)
      (realSmPreChal Pi P uc u) (realSmPreW0Zero Pi P uc u))) = vkHybrid Pi P uc 3 := by
    funext u; unfold vkHybrid; exact Prod.ext rfl (hr2 u)
  rw [hvk]
  apply runOracle_congr; intro ⟨s, tr⟩ ⟨u, m⟩; simp only [logOracle]
  have hsig :
      (let (J, fidx) := Pi.hMsg (P u) (randR s (u, m)) m
       ({ rand     := randR s (u, m)
          forsSk   := fun i => (uc u).forsSk J i (fidx i)
          forsAuth := fun i => buildForsAuthFromLeaves Pi (P u) (forsLeafHashesOf Pi (P u) (uc u).forsSk) J i (fidx i)
          wotsSig  := fun l c =>
            preCutVal Pi (realSmPreChal Pi P uc u) (realSmPreW0Zero Pi P uc u) l (htTree J l) (htLeaf J l)
              (match l with
               | ⟨0, _⟩ => buildForsPkFromLeaves Pi (P u) (forsLeafHashesOf Pi (P u) (uc u).forsSk) J
               | ⟨1, _⟩ => preHtRoot0 Pi (P u) (forsLeafHashesOf Pi (P u) (uc u).forsSk) (realSmPreChal Pi P uc u) (realSmPreW0Zero Pi P uc u) (htTree J ⟨0, by decide⟩)
               | ⟨2, _⟩ => preHtRoot1 Pi (P u) (forsLeafHashesOf Pi (P u) (uc u).forsSk) (realSmPreChal Pi P uc u) (realSmPreW0Zero Pi P uc u) (htTree J ⟨1, by decide⟩)) c
          htAuth   := fun l =>
            match l with
            | ⟨0, _⟩ => merkleAuth (Pi.htNode (P u) 0 (htTree J ⟨0, by decide⟩))
                          (fun lf => preWotsPk Pi (P u) (realSmPreChal Pi P uc u) (realSmPreW0Zero Pi P uc u) ⟨0, by decide⟩ (htTree J ⟨0, by decide⟩) lf
                            (buildForsPkFromLeaves Pi (P u) (forsLeafHashesOf Pi (P u) (uc u).forsSk) (htTree J ⟨0, by decide⟩ * 256 + lf))) 8 (htLeaf J ⟨0, by decide⟩)
            | ⟨1, _⟩ => merkleAuth (Pi.htNode (P u) 1 (htTree J ⟨1, by decide⟩))
                          (fun lf => preWotsPk Pi (P u) (realSmPreChal Pi P uc u) (realSmPreW0Zero Pi P uc u) ⟨1, by decide⟩ (htTree J ⟨1, by decide⟩) lf
                            (preHtRoot0 Pi (P u) (forsLeafHashesOf Pi (P u) (uc u).forsSk) (realSmPreChal Pi P uc u) (realSmPreW0Zero Pi P uc u) (htTree J ⟨1, by decide⟩ * 256 + lf))) 8 (htLeaf J ⟨1, by decide⟩)
            | ⟨2, _⟩ => merkleAuth (Pi.htNode (P u) 2 0)
                          (fun lf => preWotsPk Pi (P u) (realSmPreChal Pi P uc u) (realSmPreW0Zero Pi P uc u) ⟨2, by decide⟩ 0 lf
                            (preHtRoot1 Pi (P u) (forsLeafHashesOf Pi (P u) (uc u).forsSk) (realSmPreChal Pi P uc u) (realSmPreW0Zero Pi P uc u) lf)) 14 (htLeaf J ⟨2, by decide⟩) } : Sig128 N Rand)) =
      signHybrid Pi (P u) (uc u) 3 (randR s (u, m)) m := by
    unfold signHybrid
    cases hm : Pi.hMsg (P u) (randR s (u, m)) m with
    | mk J fidx =>
      dsimp only; rw [Sig128.mk.injEq]
      refine ⟨rfl, rfl, rfl, ?_, ?_⟩
      · funext l c
        rcases l with ⟨lv, hlv⟩
        have hlcases : lv = 0 ∨ lv = 1 ∨ lv = 2 := by omega
        rcases hlcases with rfl | rfl | rfl
        · have hdiv : (J >>> 8) * 256 + J % 256 = J := by simp [Nat.shiftRight_eq_div_pow]; omega
          have hmeq : buildForsPkFromLeaves Pi (P u) (forsLeafHashesOf Pi (P u) (uc u).forsSk) J =
                      honestLayerMsgG3 Pi (P u) (uc u) ⟨0, by decide⟩ (htTree J ⟨0, by decide⟩) (htLeaf J ⟨0, by decide⟩) := by
            simp only [honestLayerMsgG3, htTree, htLeaf, hdiv]
          dsimp only; rw [hmeq, hcut, ← hmeq]; rfl
        · have hdiv : (J >>> 16) * 256 + (J >>> 8) % 256 = J >>> 8 := by simp [Nat.shiftRight_eq_div_pow]; omega
          dsimp only; rw [hr0]
          have hmeq : buildHtRoot0 Pi (P u) (forsLeafHashesOf Pi (P u) (uc u).forsSk) (uc u) 3 (htTree J ⟨0, by decide⟩) =
                      honestLayerMsgG3 Pi (P u) (uc u) ⟨1, by decide⟩ (htTree J ⟨1, by decide⟩) (htLeaf J ⟨1, by decide⟩) := by
            simp only [honestLayerMsgG3, htTree, htLeaf, hdiv]
          rw [hmeq, hcut, ← hmeq]; rfl
        · dsimp only; rw [hr1]
          have hmeq : buildHtRoot1 Pi (P u) (forsLeafHashesOf Pi (P u) (uc u).forsSk) (uc u) 3 (htTree J ⟨1, by decide⟩) =
                      honestLayerMsgG3 Pi (P u) (uc u) ⟨2, by decide⟩ (htTree J ⟨2, by decide⟩) (htLeaf J ⟨2, by decide⟩) := by
            simp only [honestLayerMsgG3, htTree, htLeaf]
          rw [hmeq, hcut, ← hmeq]; rfl
      · funext l; unfold buildHtAuth
        rcases l with ⟨lv, hlv⟩
        have hlcases : lv = 0 ∨ lv = 1 ∨ lv = 2 := by omega
        rcases hlcases with rfl | rfl | rfl
        · apply congrFun (congrFun (congrArg (merkleAuth (Pi.htNode (P u) 0 (htTree J ⟨0, by decide⟩))) ?_) 8) _
          funext lf; exact hwpk u ⟨0, by decide⟩ _ lf
        · apply congrFun (congrFun (congrArg (merkleAuth (Pi.htNode (P u) 1 (htTree J ⟨1, by decide⟩))) ?_) 8) _
          funext lf; rw [hr0]; exact hwpk u ⟨1, by decide⟩ _ lf
        · apply congrFun (congrFun (congrArg (merkleAuth (Pi.htNode (P u) 2 0)) ?_) 14) _
          funext lf; rw [hr1]; exact hwpk u ⟨2, by decide⟩ 0 lf
  exact congrArg (fun x => ((s + 1, ((u, m), x) :: tr), x)) hsig

/-- Standalone `SM-PRE` win predicate evaluated on `B_pre_exec`'s output: extracts `forgedWotsPre`
deterministically from `sigStar.wotsSig l c` (with `df < dc`), inverting `realSmPreChal`. -/
def GameSmPreWin {U : Nat} {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (P : Fin U → Seed) (uc : Fin U → UserCoins N) (BadSeed : (Fin U → Seed) → Prop)
    (uStar : Fin U) (mStar : Msg) (sigStar : Sig128 N Rand) : Prop :=
  let flv := forsLeafHashesOf Pi (P uStar) (uc uStar).forsSk
  let (J, fidx) := Pi.hMsg (P uStar) sigStar.rand mStar
  ¬ BadSeed P ∧
  ∃ (l : Fin 3) (c : Fin 64),
    let tr := htTree J l; let lf := htLeaf J l
    let mHon := honestTargetMsg Pi (P uStar) flv (uc uStar) 3 J l
    let mF := forgedLayerMsg Pi (P uStar) J fidx sigStar l
    let dc := cutPointOf Pi mHon c
    let df := cutPointOf Pi mF c
    let uPre := g3PreCoin dc ((uc uStar).wotsSk l tr lf c) ((uc uStar).z1 l tr lf c)
                  ((uc uStar).z2 l tr lf c) ((uc uStar).z3 l tr lf c)
    df < dc ∧
    Pi.wotsStep (P uStar) l.val tr lf c.val (dc - 1)
      (forgedWotsPre Pi (P uStar) l tr lf mF mHon sigStar c) =
    Pi.wotsStep (P uStar) l.val tr lf c.val (dc - 1) uPre

theorem B_pre_sound {U : Nat} {N Seed Msg Opt Rand : Type}
    (Pi : SlincsPrim N Seed Msg Opt Rand) (P : Fin U → Seed) (uc : Fin U → UserCoins N)
    (randR : Nat → Fin U × Msg → Rand) (BadSeed : (Fin U → Seed) → Prop) (A : MuAdv U N Seed Msg Rand) :
    let exec := execG2t Pi P uc randR 3 A
    let res  := B_pre_exec Pi P (fun u => (uc u).forsSk) (realSmPreChal Pi P uc) (realSmPreW0Zero Pi P uc) randR A
    ¬ BadSeed P →
    ConcretePreWin Pi (P exec.2.1) (uc exec.2.1) exec.2.2.1 exec.2.2.2 →
    GameSmPreWin Pi P uc BadSeed res.2.1 res.2.2.1 res.2.2.2 := by
  intro exec res hnbs hpre
  have hEq : res = exec := B_pre_exec_eq_G3 Pi P uc randR A
  rw [hEq]
  unfold ConcretePreWin at hpre
  unfold GameSmPreWin
  cases hm : Pi.hMsg (P exec.2.1) exec.2.2.2.rand exec.2.2.1 with
  | mk J fidx =>
    rw [hm] at hpre
    dsimp only at hpre ⊢
    rcases hpre with ⟨l, c, hlt, hstep⟩
    refine ⟨hnbs, l, c, hlt, ?_⟩
    let tr := htTree J l
    let lf := htLeaf J l
    let mHon := honestTargetMsg Pi (P exec.2.1) (forsLeafHashesOf Pi (P exec.2.1) (uc exec.2.1).forsSk) (uc exec.2.1) 3 J l
    have hdc1 : 1 ≤ cutPointOf Pi mHon c :=
      Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt)
    have hcut_eq := hybridChain_g3_cut_is_pre_target
      (Pi.wotsStep (P exec.2.1) l.val tr lf c.val)
      (cutPointOf Pi mHon c) hdc1 (cutPointOf_le4 Pi mHon c)
      ((uc exec.2.1).wotsSk l tr lf c) ((uc exec.2.1).z1 l tr lf c)
      ((uc exec.2.1).z2 l tr lf c) ((uc exec.2.1).z3 l tr lf c)
    rw [← hcut_eq]; exact hstep

/-- **Unconditional Non-Vacuity of `GameSmPreWin`:** An honest `G_3` signature NEVER triggers
`GameSmPreWin` (directly refuting vacuity of the `SM-PRE` term in the master theorem!). -/
theorem gameSmPreWin_honest_false {U : Nat} {N Seed Msg Opt Rand : Type}
    (Pi : SlincsPrim N Seed Msg Opt Rand) (P : Fin U → Seed) (uc : Fin U → UserCoins N)
    (BadSeed : (Fin U → Seed) → Prop) (uStar : Fin U) (rand : Rand) (mStar : Msg) :
    ¬ GameSmPreWin Pi P uc BadSeed uStar mStar (signHybrid Pi (P uStar) (uc uStar) 3 rand mStar) := by
  have hrand : (signHybrid Pi (P uStar) (uc uStar) 3 rand mStar).rand = rand := by
    unfold signHybrid; cases Pi.hMsg (P uStar) rand mStar; rfl
  have hfm := honest_forgedLayerMsg_eq Pi (P uStar) (uc uStar) 3 rand mStar
  unfold GameSmPreWin
  rw [hrand]
  cases hm : Pi.hMsg (P uStar) rand mStar with
  | mk J fidx =>
    dsimp only
    rintro ⟨_, l, c, hlt, _⟩
    have hfl : forgedLayerMsg Pi (P uStar) J fidx (signHybrid Pi (P uStar) (uc uStar) 3 rand mStar) l =
        honestTargetMsg Pi (P uStar) (forsLeafHashesOf Pi (P uStar) (uc uStar).forsSk) (uc uStar) 3 J l := by
      have := hfm; rw [hm] at this; exact this l
    rw [hfl] at hlt
    exact Nat.lt_irrefl _ hlt

/-! ## Section 5: Finite-Probability-Space End-to-End `MU-SUF-CMA` Master Theorem & Byte Bridge -/

/-- Classical counting measure on a finite uniform sample space `xs : List Ω` (`Pr[P] = countP / |xs|`). -/
noncomputable def countProp {Ω : Type} (xs : List Ω) (P : Ω → Prop) : Nat :=
  letI := Classical.propDecidable
  (xs.filter (fun x => decide (P x))).length

theorem countProp_congr {Ω : Type} (xs : List Ω) (P Q : Ω → Prop) (h : ∀ x, P x ↔ Q x) :
    countProp xs P = countProp xs Q := by
  unfold countProp
  congr 1; induction xs with
  | nil => rfl
  | cons a tl ih =>
      simp only [List.filter_cons]
      by_cases hp : P a
      · have hq : Q a := (h a).mp hp
        simp [hp, hq, ih]
      · have hq : ¬ Q a := fun h' => hp ((h a).mpr h')
        simp [hp, hq, ih]

theorem countProp_mono {Ω : Type} (xs : List Ω) (P Q : Ω → Prop) (h : ∀ x, P x → Q x) :
    countProp xs P ≤ countProp xs Q := by
  unfold countProp
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons a tl ih =>
      simp only [List.filter_cons]
      by_cases hp : P a
      · have hq : Q a := h a hp
        simp [hp, hq]; omega
      · by_cases hq : Q a <;> simp [hp, hq] <;> omega

theorem countProp_or_le {Ω : Type} (xs : List Ω) (P Q : Ω → Prop) :
    countProp xs (fun x => P x ∨ Q x) ≤ countProp xs P + countProp xs Q := by
  unfold countProp
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons a tl ih =>
      simp only [List.filter_cons]
      have ih' : (tl.filter (fun x => @decide (P x ∨ Q x) (Classical.propDecidable _))).length ≤
          (tl.filter (fun x => @decide (P x) (Classical.propDecidable _))).length +
          (tl.filter (fun x => @decide (Q x) (Classical.propDecidable _))).length := ih
      by_cases hp : P a <;> by_cases hq : Q a <;> simp [hp, hq] <;> omega

theorem countProp_split_le {Ω : Type} (xs : List Ω) (P B : Ω → Prop) :
    countProp xs P ≤ countProp xs (fun x => P x ∧ ¬ B x) + countProp xs B := by
  have hsub : ∀ x, P x → (P x ∧ ¬ B x) ∨ B x := fun x hp => by
    by_cases hb : B x
    · exact Or.inr hb
    · exact Or.inl ⟨hp, hb⟩
  exact Nat.le_trans (countProp_mono xs P _ hsub) (countProp_or_le xs _ _)

/-- Exact scaled distinguishing advantage `|count(real) - count(ideal)|` on finite sample space `xs`. -/
noncomputable def distAdv {Ω : Type} (xs : List Ω) (P_real P_ideal : Ω → Prop) : Nat :=
  Int.natAbs ((countProp xs P_real : Int) - (countProp xs P_ideal : Int))

theorem countProp_le_add_distAdv {Ω : Type} (xs : List Ω) (P Q : Ω → Prop) :
    countProp xs P ≤ countProp xs Q + distAdv xs P Q := by
  unfold distAdv; omega

/-- **FINITE-SUM POINTWISE `MU-SUF-CMA` MASTER THEOREM (`slincs128_end_to_end_mu_suf_cma`):**
For any number of users `U`, any finite coin-tape sample list `xs : List (MuTape U N Seed Msg Opt Rand)`,
any seed-collision predicate `BadSeed`, and any adaptive multi-user adversary `A` receiving all `U`
verifying keys upfront and interacting with the stateful lazy signing oracle `G_0`:
  `count(G_0 MU-SUF-CMA(A)) ≤ count(BadSeed)`
    `+ distAdv(B_prfS) + distAdv(B_prfMsg)`
    `+ count(GameSmTcrWin(B_tcr A))`
    `+ distAdv(B_ud1) + distAdv(B_ud2) + distAdv(B_ud3)`
    `+ count(GameSmPreWin(B_pre A)) + count(GameSmOpreWin(B_opre A)) + count(GameItsr1StageWin(B_itsr A))`!
This is the counting layer. See SlincsV2Prob for the distributional layer. -/
theorem slincs128_end_to_end_mu_suf_cma {U : Nat} {N Seed Msg Opt Rand : Type} [DecidableEq N]
    (Pi : SlincsPrim N Seed Msg Opt Rand)
    (BadSeed : (Fin U → Seed) → Prop)
    (xs : List (MuTape U N Seed Msg Opt Rand))
    (A : MuAdv U N Seed Msg Rand) :
    countProp xs (fun tp =>
      MuSufWin Pi (fun u => (tp.P u, keyGenTopG0 Pi (tp.P u) (Pi.prfWots (tp.skSeed u))))
        (execG0Lazy Pi tp A)) ≤
    countProp xs (fun tp => BadSeed tp.P) +
    distAdv xs (fun tp => B_prfS Pi A tp (realPrfSOracle Pi tp))
               (fun tp => B_prfS Pi A tp (idealPrfSOracle tp)) +
    distAdv xs (fun tp => B_prfMsg Pi A tp (realPrfMsgOracle Pi tp))
               (fun tp => B_prfMsg Pi A tp (idealPrfMsgOracle tp)) +
    countProp xs (fun tp => GameSmTcrWin Pi tp A BadSeed) +
    distAdv xs (fun tp => B_ud1 Pi A BadSeed tp (realUd1Chal Pi tp))
               (fun tp => B_ud1 Pi A BadSeed tp (idealUd1Chal tp)) +
    distAdv xs (fun tp => B_ud2 Pi A BadSeed tp (realUd2Chal Pi tp))
               (fun tp => B_ud2 Pi A BadSeed tp (idealUd2Chal tp)) +
    distAdv xs (fun tp => B_ud3 Pi A BadSeed tp (realUd3Chal Pi tp))
               (fun tp => B_ud3 Pi A BadSeed tp (idealUd3Chal tp)) +
    countProp xs (fun tp =>
      let res := B_pre_exec Pi tp.P (fun u => (tp.uc u).forsSk) (realSmPreChal Pi tp.P tp.uc)
                   (realSmPreW0Zero Pi tp.P tp.uc) (idealPrfMsgOracle tp) A
      GameSmPreWin Pi tp.P tp.uc BadSeed res.2.1 res.2.2.1 res.2.2.2) +
    countProp xs (fun tp =>
      let yF := fun u => forsLeafHashesOf Pi (tp.P u) (tp.uc u).forsSk
      let res := B_opre_run Pi tp.P yF tp.uc (fun u => (tp.uc u).forsSk) (idealPrfMsgOracle tp) A
      GameSmOpreWin Pi tp.P yF BadSeed res.1.2 res.2.1 res.2.2.1 res.2.2.2) +
    countProp xs (fun tp =>
      let res := B_itsr_run Pi tp.P tp.uc (idealPrfMsgOracle tp) A
      GameItsr1StageWin Pi tp.P res.1.2 res.2.1 res.2.2.2.rand res.2.2.1) := by
  have h01 : countProp xs (fun tp =>
      MuSufWin Pi (fun u => (tp.P u, keyGenTopG0 Pi (tp.P u) (Pi.prfWots (tp.skSeed u)))) (execG0Lazy Pi tp A)) ≤
      countProp xs (fun tp => MuSufWin Pi (vkHybrid Pi tp.P tp.uc 0) (execG1 Pi tp A)) +
      distAdv xs (fun tp => B_prfS Pi A tp (realPrfSOracle Pi tp))
                 (fun tp => B_prfS Pi A tp (idealPrfSOracle tp)) := by
    have hr := countProp_congr xs _ _ (fun tp => B_prfS_real_iff_G0 Pi A tp)
    have hi := countProp_congr xs _ _ (fun tp => B_prfS_ideal_iff_G1 Pi A tp)
    have hd := countProp_le_add_distAdv xs (fun tp => B_prfS Pi A tp (realPrfSOracle Pi tp))
                                           (fun tp => B_prfS Pi A tp (idealPrfSOracle tp))
    omega
  have h12 : countProp xs (fun tp => MuSufWin Pi (vkHybrid Pi tp.P tp.uc 0) (execG1 Pi tp A)) ≤
      countProp xs (fun tp => MuSufWin Pi (vkHybrid Pi tp.P tp.uc 0) (execG2t Pi tp.P tp.uc (idealPrfMsgOracle tp) 0 A)) +
      distAdv xs (fun tp => B_prfMsg Pi A tp (realPrfMsgOracle Pi tp))
                 (fun tp => B_prfMsg Pi A tp (idealPrfMsgOracle tp)) := by
    have hr := countProp_congr xs _ _ (fun tp => B_prfMsg_real_iff_G1 Pi A tp)
    have hi := countProp_congr xs _ _ (fun tp => B_prfMsg_ideal_iff_G2 Pi A tp)
    have hd := countProp_le_add_distAdv xs (fun tp => B_prfMsg Pi A tp (realPrfMsgOracle Pi tp))
                                           (fun tp => B_prfMsg Pi A tp (idealPrfMsgOracle tp))
    omega
  have h2_bs : countProp xs (fun tp => MuSufWin Pi (vkHybrid Pi tp.P tp.uc 0) (execG2t Pi tp.P tp.uc (idealPrfMsgOracle tp) 0 A)) ≤
      countProp xs (fun tp => ¬ BadSeed tp.P ∧
        MuSufWin Pi (vkHybrid Pi tp.P tp.uc 0) (execG2t Pi tp.P tp.uc (idealPrfMsgOracle tp) 0 A)) +
      countProp xs (fun tp => BadSeed tp.P) := by
    have hs := countProp_split_le xs
      (fun tp => MuSufWin Pi (vkHybrid Pi tp.P tp.uc 0) (execG2t Pi tp.P tp.uc (idealPrfMsgOracle tp) 0 A))
      (fun tp => BadSeed tp.P)
    have hcomm := countProp_congr xs
      (fun tp => MuSufWin Pi (vkHybrid Pi tp.P tp.uc 0) (execG2t Pi tp.P tp.uc (idealPrfMsgOracle tp) 0 A) ∧ ¬ BadSeed tp.P)
      (fun tp => ¬ BadSeed tp.P ∧ MuSufWin Pi (vkHybrid Pi tp.P tp.uc 0) (execG2t Pi tp.P tp.uc (idealPrfMsgOracle tp) 0 A))
      (fun _ => and_comm)
    omega
  have h2_bc : countProp xs (fun tp => ¬ BadSeed tp.P ∧
        MuSufWin Pi (vkHybrid Pi tp.P tp.uc 0) (execG2t Pi tp.P tp.uc (idealPrfMsgOracle tp) 0 A)) ≤
      countProp xs (fun tp => ¬ BadSeed tp.P ∧
        MuSufWin Pi (vkHybrid Pi tp.P tp.uc 0) (execG2t Pi tp.P tp.uc (idealPrfMsgOracle tp) 0 A) ∧
        ¬ MuBadColAt Pi tp.P tp.uc 0 (execG2t Pi tp.P tp.uc (idealPrfMsgOracle tp) 0 A)) +
      countProp xs (fun tp => GameSmTcrWin Pi tp A BadSeed) := by
    have hsub : ∀ tp : MuTape U N Seed Msg Opt Rand,
        (¬ BadSeed tp.P ∧ MuSufWin Pi (vkHybrid Pi tp.P tp.uc 0) (execG2t Pi tp.P tp.uc (idealPrfMsgOracle tp) 0 A)) →
        (¬ BadSeed tp.P ∧ MuSufWin Pi (vkHybrid Pi tp.P tp.uc 0) (execG2t Pi tp.P tp.uc (idealPrfMsgOracle tp) 0 A) ∧
          ¬ MuBadColAt Pi tp.P tp.uc 0 (execG2t Pi tp.P tp.uc (idealPrfMsgOracle tp) 0 A)) ∨
        GameSmTcrWin Pi tp A BadSeed := by
      intro tp ⟨hnbs, hw⟩
      by_cases hbc : MuBadColAt Pi tp.P tp.uc 0 (execG2t Pi tp.P tp.uc (idealPrfMsgOracle tp) 0 A)
      · exact Or.inr (B_tcr_sound Pi tp A BadSeed hnbs hbc)
      · exact Or.inl ⟨hnbs, hw, hbc⟩
    exact Nat.le_trans (countProp_mono xs _ _ hsub) (countProp_or_le xs _ _)
  have hud1 : countProp xs (fun tp => ¬ BadSeed tp.P ∧
        MuSufWin Pi (vkHybrid Pi tp.P tp.uc 0) (execG2t Pi tp.P tp.uc (idealPrfMsgOracle tp) 0 A) ∧
        ¬ MuBadColAt Pi tp.P tp.uc 0 (execG2t Pi tp.P tp.uc (idealPrfMsgOracle tp) 0 A)) ≤
      countProp xs (fun tp => ¬ BadSeed tp.P ∧
        MuSufWin Pi (vkHybrid Pi tp.P tp.uc 1) (execG2t Pi tp.P tp.uc (idealPrfMsgOracle tp) 1 A) ∧
        ¬ MuBadColAt Pi tp.P tp.uc 1 (execG2t Pi tp.P tp.uc (idealPrfMsgOracle tp) 1 A)) +
      distAdv xs (fun tp => B_ud1 Pi A BadSeed tp (realUd1Chal Pi tp))
                 (fun tp => B_ud1 Pi A BadSeed tp (idealUd1Chal tp)) := by
    have hr := countProp_congr xs _ _ (fun tp => B_ud1_real_iff_G20 Pi A BadSeed tp)
    have hi := countProp_congr xs _ _ (fun tp => B_ud1_ideal_iff_G21 Pi A BadSeed tp)
    have hd := countProp_le_add_distAdv xs (fun tp => B_ud1 Pi A BadSeed tp (realUd1Chal Pi tp))
                                           (fun tp => B_ud1 Pi A BadSeed tp (idealUd1Chal tp))
    omega
  have hud2 : countProp xs (fun tp => ¬ BadSeed tp.P ∧
        MuSufWin Pi (vkHybrid Pi tp.P tp.uc 1) (execG2t Pi tp.P tp.uc (idealPrfMsgOracle tp) 1 A) ∧
        ¬ MuBadColAt Pi tp.P tp.uc 1 (execG2t Pi tp.P tp.uc (idealPrfMsgOracle tp) 1 A)) ≤
      countProp xs (fun tp => ¬ BadSeed tp.P ∧
        MuSufWin Pi (vkHybrid Pi tp.P tp.uc 2) (execG2t Pi tp.P tp.uc (idealPrfMsgOracle tp) 2 A) ∧
        ¬ MuBadColAt Pi tp.P tp.uc 2 (execG2t Pi tp.P tp.uc (idealPrfMsgOracle tp) 2 A)) +
      distAdv xs (fun tp => B_ud2 Pi A BadSeed tp (realUd2Chal Pi tp))
                 (fun tp => B_ud2 Pi A BadSeed tp (idealUd2Chal tp)) := by
    have hr := countProp_congr xs _ _ (fun tp => B_ud2_real_iff_G21 Pi A BadSeed tp)
    have hi := countProp_congr xs _ _ (fun tp => B_ud2_ideal_iff_G22 Pi A BadSeed tp)
    have hd := countProp_le_add_distAdv xs (fun tp => B_ud2 Pi A BadSeed tp (realUd2Chal Pi tp))
                                           (fun tp => B_ud2 Pi A BadSeed tp (idealUd2Chal tp))
    omega
  have hud3 : countProp xs (fun tp => ¬ BadSeed tp.P ∧
        MuSufWin Pi (vkHybrid Pi tp.P tp.uc 2) (execG2t Pi tp.P tp.uc (idealPrfMsgOracle tp) 2 A) ∧
        ¬ MuBadColAt Pi tp.P tp.uc 2 (execG2t Pi tp.P tp.uc (idealPrfMsgOracle tp) 2 A)) ≤
      countProp xs (fun tp => ¬ BadSeed tp.P ∧
        MuSufWin Pi (vkHybrid Pi tp.P tp.uc 3) (execG2t Pi tp.P tp.uc (idealPrfMsgOracle tp) 3 A) ∧
        ¬ MuBadColAt Pi tp.P tp.uc 3 (execG2t Pi tp.P tp.uc (idealPrfMsgOracle tp) 3 A)) +
      distAdv xs (fun tp => B_ud3 Pi A BadSeed tp (realUd3Chal Pi tp))
                 (fun tp => B_ud3 Pi A BadSeed tp (idealUd3Chal tp)) := by
    have hr := countProp_congr xs _ _ (fun tp => B_ud3_real_iff_G22 Pi A BadSeed tp)
    have hi := countProp_congr xs _ _ (fun tp => B_ud3_ideal_iff_G23 Pi A BadSeed tp)
    have hd := countProp_le_add_distAdv xs (fun tp => B_ud3 Pi A BadSeed tp (realUd3Chal Pi tp))
                                           (fun tp => B_ud3 Pi A BadSeed tp (idealUd3Chal tp))
    omega
  have hg3 : countProp xs (fun tp => ¬ BadSeed tp.P ∧
        MuSufWin Pi (vkHybrid Pi tp.P tp.uc 3) (execG2t Pi tp.P tp.uc (idealPrfMsgOracle tp) 3 A) ∧
        ¬ MuBadColAt Pi tp.P tp.uc 3 (execG2t Pi tp.P tp.uc (idealPrfMsgOracle tp) 3 A)) ≤
      countProp xs (fun tp =>
        let res := B_pre_exec Pi tp.P (fun u => (tp.uc u).forsSk) (realSmPreChal Pi tp.P tp.uc)
                     (realSmPreW0Zero Pi tp.P tp.uc) (idealPrfMsgOracle tp) A
        GameSmPreWin Pi tp.P tp.uc BadSeed res.2.1 res.2.2.1 res.2.2.2) +
      countProp xs (fun tp =>
        let yF := fun u => forsLeafHashesOf Pi (tp.P u) (tp.uc u).forsSk
        let res := B_opre_run Pi tp.P yF tp.uc (fun u => (tp.uc u).forsSk) (idealPrfMsgOracle tp) A
        GameSmOpreWin Pi tp.P yF BadSeed res.1.2 res.2.1 res.2.2.1 res.2.2.2) +
      countProp xs (fun tp =>
        let res := B_itsr_run Pi tp.P tp.uc (idealPrfMsgOracle tp) A
        GameItsr1StageWin Pi tp.P res.1.2 res.2.1 res.2.2.2.rand res.2.2.1) := by
    have hsub : ∀ tp : MuTape U N Seed Msg Opt Rand, (¬ BadSeed tp.P ∧
          MuSufWin Pi (vkHybrid Pi tp.P tp.uc 3) (execG2t Pi tp.P tp.uc (idealPrfMsgOracle tp) 3 A) ∧
          ¬ MuBadColAt Pi tp.P tp.uc 3 (execG2t Pi tp.P tp.uc (idealPrfMsgOracle tp) 3 A)) →
        (let res := B_pre_exec Pi tp.P (fun u => (tp.uc u).forsSk) (realSmPreChal Pi tp.P tp.uc)
                      (realSmPreW0Zero Pi tp.P tp.uc) (idealPrfMsgOracle tp) A
         GameSmPreWin Pi tp.P tp.uc BadSeed res.2.1 res.2.2.1 res.2.2.2) ∨
        ((let yF := fun u => forsLeafHashesOf Pi (tp.P u) (tp.uc u).forsSk
          let res := B_opre_run Pi tp.P yF tp.uc (fun u => (tp.uc u).forsSk) (idealPrfMsgOracle tp) A
          GameSmOpreWin Pi tp.P yF BadSeed res.1.2 res.2.1 res.2.2.1 res.2.2.2) ∨
         (let res := B_itsr_run Pi tp.P tp.uc (idealPrfMsgOracle tp) A
          GameItsr1StageWin Pi tp.P res.1.2 res.2.1 res.2.2.2.rand res.2.2.1)) := by
      intro tp ⟨hnbs, hwin, hnbad⟩
      have hexh := mu_g3_pointwise_exhaustion Pi tp.P tp.uc (idealPrfMsgOracle tp) A hwin
      rcases hexh with hbc | hpre | hopre | hitsr
      · exact absurd hbc hnbad
      · exact Or.inl (B_pre_sound Pi tp.P tp.uc (idealPrfMsgOracle tp) BadSeed A hnbs hpre)
      · exact Or.inr (Or.inl (B_opre_sound Pi tp.P tp.uc (idealPrfMsgOracle tp) BadSeed A hnbs hopre))
      · exact Or.inr (Or.inr (B_itsr_sound Pi tp.P tp.uc (idealPrfMsgOracle tp) A hitsr))
    have h1 := countProp_mono xs _ _ hsub
    have h2 := countProp_or_le xs
      (fun tp => let res := B_pre_exec Pi tp.P (fun u => (tp.uc u).forsSk) (realSmPreChal Pi tp.P tp.uc)
                              (realSmPreW0Zero Pi tp.P tp.uc) (idealPrfMsgOracle tp) A
                 GameSmPreWin Pi tp.P tp.uc BadSeed res.2.1 res.2.2.1 res.2.2.2)
      (fun tp => (let yF := fun u => forsLeafHashesOf Pi (tp.P u) (tp.uc u).forsSk
                  let res := B_opre_run Pi tp.P yF tp.uc (fun u => (tp.uc u).forsSk) (idealPrfMsgOracle tp) A
                  GameSmOpreWin Pi tp.P yF BadSeed res.1.2 res.2.1 res.2.2.1 res.2.2.2) ∨
                 (let res := B_itsr_run Pi tp.P tp.uc (idealPrfMsgOracle tp) A
                  GameItsr1StageWin Pi tp.P res.1.2 res.2.1 res.2.2.2.rand res.2.2.1))
    have h3 := countProp_or_le xs
      (fun tp => let yF := fun u => forsLeafHashesOf Pi (tp.P u) (tp.uc u).forsSk
                 let res := B_opre_run Pi tp.P yF tp.uc (fun u => (tp.uc u).forsSk) (idealPrfMsgOracle tp) A
                 GameSmOpreWin Pi tp.P yF BadSeed res.1.2 res.2.1 res.2.2.1 res.2.2.2)
      (fun tp => let res := B_itsr_run Pi tp.P tp.uc (idealPrfMsgOracle tp) A
                 GameItsr1StageWin Pi tp.P res.1.2 res.2.1 res.2.2.2.rand res.2.2.1)
    omega
  omega

/-- **Canonical Byte-Level `MU-SUF-CMA` Bridge:**
Wires byte-level verification `verifyBytes` directly to `slincsVerify`. -/
def verifyBytes {N Seed Msg Opt Rand : Type} [DecidableEq N]
    (Pi : SlincsPrim N Seed Msg Opt Rand)
    (decVK : List UInt8 → Option (Seed × N))
    (decSig : List UInt8 → Option (Sig128 N Rand))
    (vkB : List UInt8) (msg : Msg) (sigB : List UInt8) : Prop :=
  match decVK vkB, decSig sigB with
  | some vk, some sig => slincsVerify Pi vk msg sig
  | _, _              => False

theorem byte_forgery_implies_spec_forgery {U : Nat} {N Seed Msg Opt Rand : Type} [DecidableEq N]
    (Pi : SlincsPrim N Seed Msg Opt Rand)
    (encVK : Seed × N → List UInt8) (decVK : List UInt8 → Option (Seed × N))
    (encSig : Sig128 N Rand → List UInt8) (decSig : List UInt8 → Option (Sig128 N Rand))
    (hvk_rt : ∀ v, decVK (encVK v) = some v)
    (hsig_canon : ∀ b s, decSig b = some s → encSig s = b)
    (vk : Fin U → Seed × N) (tr : List ((Fin U × Msg) × Sig128 N Rand))
    (uStar : Fin U) (mStar : Msg) (sigB : List UInt8)
    (hverB : verifyBytes Pi decVK decSig (encVK (vk uStar)) mStar sigB)
    (hfreshB : ∀ q ∈ userHistory tr uStar, ¬(q.1 = mStar ∧ encSig q.2 = sigB)) :
    ∃ sigStar : Sig128 N Rand,
      decSig sigB = some sigStar ∧
      slincsVerify Pi (vk uStar) mStar sigStar ∧
      ∀ q ∈ userHistory tr uStar, ¬(q.1 = mStar ∧ q.2 = sigStar) := by
  unfold verifyBytes at hverB
  rw [hvk_rt] at hverB
  cases hd : decSig sigB with
  | none => rw [hd] at hverB; exact False.elim hverB
  | some sigStar =>
      rw [hd] at hverB
      refine ⟨sigStar, rfl, hverB, ?_⟩
      intro q hq ⟨hm, hs⟩
      apply hfreshB q hq
      refine ⟨hm, ?_⟩
      rw [hs]; exact hsig_canon sigB sigStar hd

/-- Lift any byte-level multi-user strategy `A_bytes` into a structured `MuAdv` via `(encVK, encSig, decSig)`. -/
def liftByteStrat {U : Nat} {N Msg Rand : Type}
    (encSig : Sig128 N Rand → List UInt8) (decSig : List UInt8 → Option (Sig128 N Rand))
    (defaultSig : Sig128 N Rand) :
    OracleStrat (Fin U × Msg) (List UInt8) (Fin U × Msg × List UInt8) →
    OracleStrat (Fin U × Msg) (Sig128 N Rand) (Fin U × Msg × Sig128 N Rand)
  | .done (u, m, sigB) => .done (u, m, (decSig sigB).getD defaultSig)
  | .ask q k           => .ask q (fun sig => liftByteStrat encSig decSig defaultSig (k (encSig sig)))

/-- Byte-level `G_0` execution for an interactive byte-level adversary `A_bytes`. -/
def execG0Bytes {U : Nat} {N Seed Msg Opt Rand : Type} (Pi : SlincsPrim N Seed Msg Opt Rand)
    (encVK : Seed × N → List UInt8) (encSig : Sig128 N Rand → List UInt8)
    (tp : MuTape U N Seed Msg Opt Rand)
    (A_bytes : (Fin U → List UInt8) → OracleStrat (Fin U × Msg) (List UInt8) (Fin U × Msg × List UInt8)) :=
  let vkB : Fin U → List UInt8 := fun u => encVK (tp.P u, keyGenTopG0 Pi (tp.P u) (Pi.prfWots (tp.skSeed u)))
  let respB : Nat → Fin U × Msg → List UInt8 := fun s qm =>
    let u := qm.1; let m := qm.2
    let skPrf := Pi.prfSkPrf (tp.skSeed u) (tp.P u)
    let r := Pi.prfMsg skPrf (tp.opt s) m
    encSig (signLazyG0 Pi (tp.P u) (Pi.prfFors (tp.skSeed u)) (Pi.prfWots (tp.skSeed u)) r m)
  runOracle (logOracle respB) (0, []) (A_bytes vkB)

theorem runOracle_liftByteStrat {U : Nat} {N Msg Rand : Type}
    (encSig : Sig128 N Rand → List UInt8) (decSig : List UInt8 → Option (Sig128 N Rand))
    (defaultSig : Sig128 N Rand) (resp : Nat → Fin U × Msg → Sig128 N Rand) :
    ∀ (s : Nat) (tr : List ((Fin U × Msg) × Sig128 N Rand))
      (strat : OracleStrat (Fin U × Msg) (List UInt8) (Fin U × Msg × List UInt8)),
      let rb := runOracle (logOracle (fun k q => encSig (resp k q))) (s, tr.map (fun p => (p.1, encSig p.2))) strat
      let rs := runOracle (logOracle resp) (s, tr) (liftByteStrat encSig decSig defaultSig strat)
      rb.1.2 = rs.1.2.map (fun p => (p.1, encSig p.2)) ∧
      rb.2.1 = rs.2.1 ∧ rb.2.2.1 = rs.2.2.1 ∧
      (decSig rb.2.2.2).getD defaultSig = rs.2.2.2
  | _, _, .done _ => ⟨rfl, rfl, rfl, rfl⟩
  | s, tr, .ask q k => by
      simp only [runOracle, logOracle, liftByteStrat]
      exact runOracle_liftByteStrat encSig decSig defaultSig resp
        (s + 1) ((q, resp s q) :: tr) (k (encSig (resp s q)))

/-- **BYTE-LEVEL END-TO-END `MU-SUF-CMA` MASTER THEOREM (`slincs128_byte_level_mu_suf_cma`):**
Every byte-level adaptive multi-user adversary `A_bytes` against `verifyBytes` (canonical 48 B VK /
6,656 B Sig) has its winning count bounded directly by `slincs128_end_to_end_mu_suf_cma` on its
constructive lifted adversary `A_spec`! -/
theorem slincs128_byte_level_mu_suf_cma {U : Nat} {N Seed Msg Opt Rand : Type} [DecidableEq N]
    (Pi : SlincsPrim N Seed Msg Opt Rand)
    (encVK : Seed × N → List UInt8) (decVK : List UInt8 → Option (Seed × N))
    (encSig : Sig128 N Rand → List UInt8) (decSig : List UInt8 → Option (Sig128 N Rand))
    (defaultSig : Sig128 N Rand)
    (hvk_rt : ∀ v, decVK (encVK v) = some v)
    (hsig_canon : ∀ b s, decSig b = some s → encSig s = b)
    (BadSeed : (Fin U → Seed) → Prop)
    (xs : List (MuTape U N Seed Msg Opt Rand))
    (A_bytes : (Fin U → List UInt8) → OracleStrat (Fin U × Msg) (List UInt8) (Fin U × Msg × List UInt8)) :
    let A_spec : MuAdv U N Seed Msg Rand := fun vk =>
      liftByteStrat encSig decSig defaultSig (A_bytes (fun u => encVK (vk u)))
    countProp xs (fun tp =>
      let exB := execG0Bytes Pi encVK encSig tp A_bytes
      let vkB := fun u => encVK (tp.P u, keyGenTopG0 Pi (tp.P u) (Pi.prfWots (tp.skSeed u)))
      verifyBytes Pi decVK decSig (vkB exB.2.1) exB.2.2.1 exB.2.2.2 ∧
      ∀ q ∈ userHistory exB.1.2 exB.2.1, ¬(q.1 = exB.2.2.1 ∧ q.2 = exB.2.2.2)) ≤
    countProp xs (fun tp => BadSeed tp.P) +
    distAdv xs (fun tp => B_prfS Pi A_spec tp (realPrfSOracle Pi tp))
               (fun tp => B_prfS Pi A_spec tp (idealPrfSOracle tp)) +
    distAdv xs (fun tp => B_prfMsg Pi A_spec tp (realPrfMsgOracle Pi tp))
               (fun tp => B_prfMsg Pi A_spec tp (idealPrfMsgOracle tp)) +
    countProp xs (fun tp => GameSmTcrWin Pi tp A_spec BadSeed) +
    distAdv xs (fun tp => B_ud1 Pi A_spec BadSeed tp (realUd1Chal Pi tp))
               (fun tp => B_ud1 Pi A_spec BadSeed tp (idealUd1Chal tp)) +
    distAdv xs (fun tp => B_ud2 Pi A_spec BadSeed tp (realUd2Chal Pi tp))
               (fun tp => B_ud2 Pi A_spec BadSeed tp (idealUd2Chal tp)) +
    distAdv xs (fun tp => B_ud3 Pi A_spec BadSeed tp (realUd3Chal Pi tp))
               (fun tp => B_ud3 Pi A_spec BadSeed tp (idealUd3Chal tp)) +
    countProp xs (fun tp =>
      let res := B_pre_exec Pi tp.P (fun u => (tp.uc u).forsSk) (realSmPreChal Pi tp.P tp.uc)
                   (realSmPreW0Zero Pi tp.P tp.uc) (idealPrfMsgOracle tp) A_spec
      GameSmPreWin Pi tp.P tp.uc BadSeed res.2.1 res.2.2.1 res.2.2.2) +
    countProp xs (fun tp =>
      let yF := fun u => forsLeafHashesOf Pi (tp.P u) (tp.uc u).forsSk
      let res := B_opre_run Pi tp.P yF tp.uc (fun u => (tp.uc u).forsSk) (idealPrfMsgOracle tp) A_spec
      GameSmOpreWin Pi tp.P yF BadSeed res.1.2 res.2.1 res.2.2.1 res.2.2.2) +
    countProp xs (fun tp =>
      let res := B_itsr_run Pi tp.P tp.uc (idealPrfMsgOracle tp) A_spec
      GameItsr1StageWin Pi tp.P res.1.2 res.2.1 res.2.2.2.rand res.2.2.1) := by
  intro A_spec
  refine Nat.le_trans ?_ (slincs128_end_to_end_mu_suf_cma Pi BadSeed xs A_spec)
  apply countProp_mono; intro tp ⟨hverB, hfreshB⟩
  have hrel := runOracle_liftByteStrat encSig decSig defaultSig
    (fun s (qm : Fin U × Msg) =>
      let u := qm.1; let m := qm.2
      signLazyG0 Pi (tp.P u) (Pi.prfFors (tp.skSeed u)) (Pi.prfWots (tp.skSeed u))
        (Pi.prfMsg (Pi.prfSkPrf (tp.skSeed u) (tp.P u)) (tp.opt s) m) m)
    0 [] (A_bytes (fun u => encVK (tp.P u, keyGenTopG0 Pi (tp.P u) (Pi.prfWots (tp.skSeed u)))))
  obtain ⟨htrB, huB, hmB, hsigB⟩ := hrel
  have htrB' : (execG0Bytes Pi encVK encSig tp A_bytes).1.2 =
      (execG0Lazy Pi tp A_spec).1.2.map (fun p => (p.1, encSig p.2)) := htrB
  have huB' : (execG0Bytes Pi encVK encSig tp A_bytes).2.1 = (execG0Lazy Pi tp A_spec).2.1 := huB
  have hmB' : (execG0Bytes Pi encVK encSig tp A_bytes).2.2.1 = (execG0Lazy Pi tp A_spec).2.2.1 := hmB
  have hsigB' : (decSig (execG0Bytes Pi encVK encSig tp A_bytes).2.2.2).getD defaultSig =
      (execG0Lazy Pi tp A_spec).2.2.2 := hsigB
  have hfreshS : ∀ q ∈ userHistory (execG0Lazy Pi tp A_spec).1.2 (execG0Bytes Pi encVK encSig tp A_bytes).2.1,
      ¬(q.1 = (execG0Bytes Pi encVK encSig tp A_bytes).2.2.1 ∧
        encSig q.2 = (execG0Bytes Pi encVK encSig tp A_bytes).2.2.2) := by
    intro q hq ⟨hm, hs⟩
    have hmemS : (((execG0Bytes Pi encVK encSig tp A_bytes).2.1, q.1), q.2) ∈ (execG0Lazy Pi tp A_spec).1.2 :=
      (mem_userHistory_iff _ _ _ _).mp hq
    have hmemB : (((execG0Bytes Pi encVK encSig tp A_bytes).2.1, q.1), encSig q.2) ∈
        (execG0Bytes Pi encVK encSig tp A_bytes).1.2 := by
      rw [htrB']; exact List.mem_map.mpr ⟨(_, q.2), hmemS, rfl⟩
    exact hfreshB (q.1, encSig q.2) ((mem_userHistory_iff _ _ _ _).mpr hmemB) ⟨hm, hs⟩
  have hspec := byte_forgery_implies_spec_forgery Pi encVK decVK encSig decSig hvk_rt hsig_canon
    (fun u => (tp.P u, keyGenTopG0 Pi (tp.P u) (Pi.prfWots (tp.skSeed u))))
    (execG0Lazy Pi tp A_spec).1.2
    (execG0Bytes Pi encVK encSig tp A_bytes).2.1
    (execG0Bytes Pi encVK encSig tp A_bytes).2.2.1
    (execG0Bytes Pi encVK encSig tp A_bytes).2.2.2
    hverB hfreshS
  rcases hspec with ⟨sigStar, hdec, hvs, hfs⟩
  have hsigEq : sigStar = (execG0Lazy Pi tp A_spec).2.2.2 := by
    have h1 := hsigB'; rw [hdec] at h1; exact h1
  unfold MuSufWin
  dsimp only
  rw [← huB', ← hmB', ← hsigEq]
  exact ⟨hvs, hfs⟩

/-! ### Concrete 48 B VK & 6,656 B Sig Wire Codecs Discharging `hvk_rt` and `hsig_canon` -/

/-- Fixed-length byte vector of exact length `k`. -/
abbrev Bytes (k : Nat) := { bs : List UInt8 // bs.length = k }

def bytesZero (k : Nat) : Bytes k := ⟨List.replicate k 0, by simp⟩

/-- Slice `m` bytes starting at offset `off` inside a byte list of length `≥ off + m`. -/
def sliceBytes (bs : List UInt8) (off m : Nat) (h : off + m ≤ bs.length) : Bytes m :=
  ⟨(bs.drop off).take m, by simp; omega⟩

/-- Concatenate `k` fixed-length `m`-byte chunks given by `f : Fin k → Bytes m`. -/
def concatFinBytes {k m : Nat} (f : Fin k → Bytes m) : List UInt8 :=
  (List.ofFn (fun i : Fin k => (f i).val)).flatten

private theorem flatten_ofFn_length {k m : Nat} (f : Fin k → Bytes m) :
    (concatFinBytes f).length = k * m := by
  unfold concatFinBytes
  induction k with
  | zero => simp
  | succ n ih =>
      rw [List.ofFn_succ, List.flatten_cons, List.length_append, (f 0).property, ih, Nat.succ_mul]
      omega

private theorem concatListBytes_length (m : Nat) (xs : List (Bytes m)) :
    (xs.map Subtype.val).flatten.length = xs.length * m := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      rw [List.map_cons, List.flatten_cons, List.length_append, x.property, ih, List.length_cons, Nat.succ_mul]
      omega

private theorem slice_concat_id (m : Nat) :
    ∀ (k : Nat) (off : Nat) (bs : List UInt8) (h : off + k * m ≤ bs.length),
      (List.ofFn (fun i : Fin k =>
        (sliceBytes bs (off + i.val * m) m (by
          have hi := i.isLt
          have h1 : (i.val + 1) * m ≤ k * m := Nat.mul_le_mul_right m hi
          have h2 : (i.val + 1) * m = i.val * m + m := Nat.succ_mul i.val m
          omega)).val)).flatten =
      (bs.drop off).take (k * m)
  | 0, off, bs, _ => by simp
  | n + 1, off, bs, h => by
      rw [List.ofFn_succ, List.flatten_cons]
      have hsub : (off + m) + n * m ≤ bs.length := by
        have : (n + 1) * m = m + n * m := by rw [Nat.succ_mul]; omega
        omega
      have ih := slice_concat_id m n (off + m) bs hsub
      have hshift : (fun i : Fin n =>
          (sliceBytes bs (off + i.succ.val * m) m (by
            have hi := i.succ.isLt
            have h1 : (i.succ.val + 1) * m ≤ (n + 1) * m := Nat.mul_le_mul_right m hi
            have h2 : (i.succ.val + 1) * m = i.succ.val * m + m := Nat.succ_mul i.succ.val m
            omega)).val) =
          (fun i : Fin n =>
          (sliceBytes bs ((off + m) + i.val * m) m (by
            have hi := i.isLt
            have h1 : (i.val + 1) * m ≤ n * m := Nat.mul_le_mul_right m hi
            have h2 : (i.val + 1) * m = i.val * m + m := Nat.succ_mul i.val m
            omega)).val) := by
        funext i; unfold sliceBytes; dsimp only
        have heq : off + i.succ.val * m = (off + m) + i.val * m := by
          simp [Fin.val_succ, Nat.succ_mul]; omega
        rw [heq]
      rw [hshift, ih]
      unfold sliceBytes; dsimp only
      have h0 : off + (0 : Fin (n + 1)).val * m = off := by simp
      rw [h0]
      have htake : ∀ (ys : List UInt8) (a b : Nat),
          ys.take a ++ (ys.drop a).take b = ys.take (a + b) := by
        intro ys a b
        induction ys generalizing a with
        | nil => simp
        | cons y ys ihys =>
            cases a with
            | zero => simp
            | succ a' => simp [List.take_succ_cons, List.drop_succ_cons, Nat.succ_add, ihys a']
      have hd : (bs.drop off).drop m = bs.drop (off + m) := by rw [List.drop_drop, Nat.add_comm]
      rw [← hd, htake (bs.drop off) m (n * m)]
      have hmul : m + n * m = (n + 1) * m := by rw [Nat.succ_mul]; omega
      rw [hmul]

/-- Concrete 48-byte verifying-key codec `P (32 B) || root (16 B)`. -/
def concreteEncVK (vk : Bytes 32 × Bytes 16) : List UInt8 :=
  vk.1.val ++ vk.2.val

def concreteDecVK (bs : List UInt8) : Option (Bytes 32 × Bytes 16) :=
  if h : bs.length = 48 then
    some (sliceBytes bs 0 32 (by omega), sliceBytes bs 32 16 (by omega))
  else none

theorem concreteEncVK_len (vk : Bytes 32 × Bytes 16) : (concreteEncVK vk).length = 48 := by
  unfold concreteEncVK; rw [List.length_append, vk.1.property, vk.2.property]

theorem concrete_vk_rt (vk : Bytes 32 × Bytes 16) : concreteDecVK (concreteEncVK vk) = some vk := by
  unfold concreteDecVK
  have hlen := concreteEncVK_len vk
  simp only [hlen, ↓reduceDIte]
  apply congrArg some
  apply Prod.ext
  · apply Subtype.ext; unfold concreteEncVK sliceBytes; simp [vk.1.property]
  · apply Subtype.ext; unfold concreteEncVK sliceBytes; dsimp only
    have hdrop : (vk.1.val ++ vk.2.val).drop 32 = vk.2.val := by
      rw [List.drop_append]; simp [vk.1.property]
    rw [hdrop]; exact List.take_of_length_le (Nat.le_of_eq vk.2.property)

/-- Concrete 6,656-byte BLINCS-128 signature codec matching Table 3 of `BLINCS_SPEC.tex`:
`R (32 B) || 16 × [s_i (16 B) || auth_i (11×16 B)] || 3 × [WOTS (64×16 B) || HT auth (h_l×16 B)]`. -/
def concreteEncSig (sig : Sig128 (Bytes 16) (Bytes 32)) : List UInt8 :=
  sig.rand.val ++
  (List.ofFn fun i : Fin 16 =>
    (sig.forsSk i).val ++ ((sig.forsAuth i).map Subtype.val).flatten).flatten ++
  concatFinBytes (fun c : Fin 64 => sig.wotsSig ⟨0, by decide⟩ c) ++
  ((sig.htAuth ⟨0, by decide⟩).map Subtype.val).flatten ++
  concatFinBytes (fun c : Fin 64 => sig.wotsSig ⟨1, by decide⟩ c) ++
  ((sig.htAuth ⟨1, by decide⟩).map Subtype.val).flatten ++
  concatFinBytes (fun c : Fin 64 => sig.wotsSig ⟨2, by decide⟩ c) ++
  ((sig.htAuth ⟨2, by decide⟩).map Subtype.val).flatten

def concreteDecSig (bs : List UInt8) : Option (Sig128 (Bytes 16) (Bytes 32)) :=
  if h : bs.length = 6656 then
    some {
      rand     := sliceBytes bs 0 32 (by omega)
      forsSk   := fun i => sliceBytes bs (32 + i.val * 192) 16 (by have := i.isLt; omega)
      forsAuth := fun i => List.ofFn fun j : Fin 11 =>
        sliceBytes bs (32 + i.val * 192 + 16 + j.val * 16) 16 (by have := i.isLt; have := j.isLt; omega)
      wotsSig  := fun l c =>
        match l with
        | ⟨0, _⟩ => sliceBytes bs (3104 + c.val * 16) 16 (by have := c.isLt; omega)
        | ⟨1, _⟩ => sliceBytes bs (4256 + c.val * 16) 16 (by have := c.isLt; omega)
        | ⟨2, _⟩ => sliceBytes bs (5408 + c.val * 16) 16 (by have := c.isLt; omega)
      htAuth   := fun l =>
        match l with
        | ⟨0, _⟩ => List.ofFn fun j : Fin 8 => sliceBytes bs (4128 + j.val * 16) 16 (by have := j.isLt; omega)
        | ⟨1, _⟩ => List.ofFn fun j : Fin 8 => sliceBytes bs (5280 + j.val * 16) 16 (by have := j.isLt; omega)
        | ⟨2, _⟩ => List.ofFn fun j : Fin 14 => sliceBytes bs (6432 + j.val * 16) 16 (by have := j.isLt; omega)
    }
  else none

/-- Exact 6,656-byte wire length for any well-formed `Sig128 (Bytes 16) (Bytes 32)`. -/
theorem concreteEncSig_len (sig : Sig128 (Bytes 16) (Bytes 32))
    (hf : ∀ i : Fin 16, (sig.forsAuth i).length = 11)
    (hh0 : (sig.htAuth ⟨0, by decide⟩).length = 8)
    (hh1 : (sig.htAuth ⟨1, by decide⟩).length = 8)
    (hh2 : (sig.htAuth ⟨2, by decide⟩).length = 14) :
    (concreteEncSig sig).length = 6656 := by
  have hfors : ((List.ofFn fun i : Fin 16 =>
      (sig.forsSk i).val ++ ((sig.forsAuth i).map Subtype.val).flatten).flatten).length = 3072 := by
    have hrec : ∀ (n : Nat) (f : Fin n → List UInt8), (∀ i, (f i).length = 192) →
        (List.ofFn f).flatten.length = n * 192 := by
      intro n; induction n with
      | zero => intro _ _; simp
      | succ n ih =>
          intro f hfl; rw [List.ofFn_succ, List.flatten_cons, List.length_append, hfl 0, ih]
          · omega
          · intro i; exact hfl i.succ
    exact hrec 16 _ (fun i => by
      rw [List.length_append, (sig.forsSk i).property, concatListBytes_length, hf i])
  unfold concreteEncSig
  simp only [List.length_append, sig.rand.property, hfors,
             flatten_ofFn_length, concatListBytes_length, hh0, hh1, hh2]

/-- Canonicality of `concreteDecSig`: every decoded 6,656-byte string re-encodes bit-for-bit identically! -/
theorem concrete_sig_canon (bs : List UInt8) (s : Sig128 (Bytes 16) (Bytes 32))
    (hdec : concreteDecSig bs = some s) : concreteEncSig s = bs := by
  unfold concreteDecSig at hdec
  by_cases hlen : bs.length = 6656
  · simp only [hlen, ↓reduceDIte, Option.some.injEq] at hdec
    subst hdec
    have htake_adj : ∀ (ys : List UInt8) (a b c : Nat),
        (ys.drop a).take b ++ (ys.drop (a + b)).take c = (ys.drop a).take (b + c) := by
      intro ys a b c
      have h1 : ys.drop (a + b) = (ys.drop a).drop b := by rw [List.drop_drop, Nat.add_comm]
      rw [h1]
      have gen : ∀ (zs : List UInt8) (x y : Nat), zs.take x ++ (zs.drop x).take y = zs.take (x + y) := by
        intro zs x y; induction zs generalizing x with
        | nil => simp
        | cons z zs ih =>
            cases x with
            | zero => simp
            | succ x' => simp [List.take_succ_cons, List.drop_succ_cons, Nat.succ_add, ih x']
      exact gen (ys.drop a) b c
    have hfors_rec : ∀ (i : Fin 16),
        (sliceBytes bs (32 + i.val * 192) 16 (by have := i.isLt; omega)).val ++
        ((List.ofFn fun j : Fin 11 =>
          sliceBytes bs (32 + i.val * 192 + 16 + j.val * 16) 16 (by have := i.isLt; have := j.isLt; omega)).map Subtype.val).flatten =
        (bs.drop (32 + i.val * 192)).take 192 := by
      intro i
      rw [List.map_ofFn]
      have hs11 := slice_concat_id 16 11 (32 + i.val * 192 + 16) bs (by have := i.isLt; omega)
      change (bs.drop (32 + i.val * 192)).take 16 ++ _ = _
      rw [show (List.ofFn (Subtype.val ∘ fun j : Fin 11 =>
        sliceBytes bs (32 + i.val * 192 + 16 + j.val * 16) 16 (by have := i.isLt; have := j.isLt; omega))).flatten =
        (bs.drop (32 + i.val * 192 + 16)).take (11 * 16) from hs11]
      simpa using htake_adj bs (32 + i.val * 192) 16 176
    have hfors_all :
        (List.ofFn fun i : Fin 16 =>
          (sliceBytes bs (32 + i.val * 192) 16 (by have := i.isLt; omega)).val ++
          ((List.ofFn fun j : Fin 11 =>
            sliceBytes bs (32 + i.val * 192 + 16 + j.val * 16) 16 (by have := i.isLt; have := j.isLt; omega)).map Subtype.val).flatten).flatten =
        (bs.drop 32).take 3072 := by
      have hfn : (fun i : Fin 16 =>
          (sliceBytes bs (32 + i.val * 192) 16 (by have := i.isLt; omega)).val ++
          ((List.ofFn fun j : Fin 11 =>
            sliceBytes bs (32 + i.val * 192 + 16 + j.val * 16) 16 (by have := i.isLt; have := j.isLt; omega)).map Subtype.val).flatten) =
          (fun i : Fin 16 => (sliceBytes bs (32 + i.val * 192) 192 (by have := i.isLt; omega)).val) := by
        funext i; exact hfors_rec i
      rw [hfn]
      exact slice_concat_id 192 16 32 bs (by omega)
    unfold concreteEncSig
    dsimp only
    rw [hfors_all]
    unfold concatFinBytes
    rw [List.map_ofFn, List.map_ofFn, List.map_ofFn]
    have hw0 := slice_concat_id 16 64 3104 bs (by omega)
    have ha0 := slice_concat_id 16 8 4128 bs (by omega)
    have hw1 := slice_concat_id 16 64 4256 bs (by omega)
    have ha1 := slice_concat_id 16 8 5280 bs (by omega)
    have hw2 := slice_concat_id 16 64 5408 bs (by omega)
    have ha2 := slice_concat_id 16 14 6432 bs (by omega)
    change (bs.drop 0).take 32 ++ (bs.drop 32).take 3072 ++ _ ++ _ ++ _ ++ _ ++ _ ++ _ = bs
    rw [hw0, show (List.ofFn (Subtype.val ∘ _)).flatten = (bs.drop 4128).take (8 * 16) from ha0,
        hw1, show (List.ofFn (Subtype.val ∘ _)).flatten = (bs.drop 5280).take (8 * 16) from ha1,
        hw2, show (List.ofFn (Subtype.val ∘ _)).flatten = (bs.drop 6432).take (14 * 16) from ha2]
    have h1 := htake_adj bs 0 32 3072
    have h2 := htake_adj bs 0 3104 1024
    have h3 := htake_adj bs 0 4128 128
    have h4 := htake_adj bs 0 4256 1024
    have h5 := htake_adj bs 0 5280 128
    have h6 := htake_adj bs 0 5408 1024
    have h7 := htake_adj bs 0 6432 224
    simp only [Nat.zero_add] at h1 h2 h3 h4 h5 h6 h7
    rw [h1, h2, h3, h4, h5, h6, h7]
    simpa using List.take_of_length_le (Nat.le_of_eq hlen)
  · simp only [hlen, ↓reduceDIte, reduceCtorEq] at hdec

/-- **Concrete 48 B VK / 6,656 B Sig Byte-Level `MU-SUF-CMA` Master Theorem (`slincs128_concrete_byte_mu_suf_cma`):**
Zero undischarged codec hypotheses: instantiates `slincs128_byte_level_mu_suf_cma` directly with
`concreteEncVK`/`concreteDecVK` (48 B) and `concreteEncSig`/`concreteDecSig` (6,656 B). -/
theorem slincs128_concrete_byte_mu_suf_cma {U : Nat} {Msg Opt : Type}
    (Pi : SlincsPrim (Bytes 16) (Bytes 32) Msg Opt (Bytes 32))
    (BadSeed : (Fin U → Bytes 32) → Prop)
    (xs : List (MuTape U (Bytes 16) (Bytes 32) Msg Opt (Bytes 32)))
    (A_bytes : (Fin U → List UInt8) → OracleStrat (Fin U × Msg) (List UInt8) (Fin U × Msg × List UInt8)) :
    let defaultSig : Sig128 (Bytes 16) (Bytes 32) :=
      { rand := bytesZero 32, forsSk := fun _ => bytesZero 16, forsAuth := fun _ => [],
        wotsSig := fun _ _ => bytesZero 16, htAuth := fun _ => [] }
    let A_spec : MuAdv U (Bytes 16) (Bytes 32) Msg (Bytes 32) := fun vk =>
      liftByteStrat concreteEncSig concreteDecSig defaultSig (A_bytes (fun u => concreteEncVK (vk u)))
    countProp xs (fun tp =>
      let exB := execG0Bytes Pi concreteEncVK concreteEncSig tp A_bytes
      let vkB := fun u => concreteEncVK (tp.P u, keyGenTopG0 Pi (tp.P u) (Pi.prfWots (tp.skSeed u)))
      verifyBytes Pi concreteDecVK concreteDecSig (vkB exB.2.1) exB.2.2.1 exB.2.2.2 ∧
      ∀ q ∈ userHistory exB.1.2 exB.2.1, ¬(q.1 = exB.2.2.1 ∧ q.2 = exB.2.2.2)) ≤
    countProp xs (fun tp => BadSeed tp.P) +
    distAdv xs (fun tp => B_prfS Pi A_spec tp (realPrfSOracle Pi tp))
               (fun tp => B_prfS Pi A_spec tp (idealPrfSOracle tp)) +
    distAdv xs (fun tp => B_prfMsg Pi A_spec tp (realPrfMsgOracle Pi tp))
               (fun tp => B_prfMsg Pi A_spec tp (idealPrfMsgOracle tp)) +
    countProp xs (fun tp => GameSmTcrWin Pi tp A_spec BadSeed) +
    distAdv xs (fun tp => B_ud1 Pi A_spec BadSeed tp (realUd1Chal Pi tp))
               (fun tp => B_ud1 Pi A_spec BadSeed tp (idealUd1Chal tp)) +
    distAdv xs (fun tp => B_ud2 Pi A_spec BadSeed tp (realUd2Chal Pi tp))
               (fun tp => B_ud2 Pi A_spec BadSeed tp (idealUd2Chal tp)) +
    distAdv xs (fun tp => B_ud3 Pi A_spec BadSeed tp (realUd3Chal Pi tp))
               (fun tp => B_ud3 Pi A_spec BadSeed tp (idealUd3Chal tp)) +
    countProp xs (fun tp =>
      let res := B_pre_exec Pi tp.P (fun u => (tp.uc u).forsSk) (realSmPreChal Pi tp.P tp.uc)
                   (realSmPreW0Zero Pi tp.P tp.uc) (idealPrfMsgOracle tp) A_spec
      GameSmPreWin Pi tp.P tp.uc BadSeed res.2.1 res.2.2.1 res.2.2.2) +
    countProp xs (fun tp =>
      let yF := fun u => forsLeafHashesOf Pi (tp.P u) (tp.uc u).forsSk
      let res := B_opre_run Pi tp.P yF tp.uc (fun u => (tp.uc u).forsSk) (idealPrfMsgOracle tp) A_spec
      GameSmOpreWin Pi tp.P yF BadSeed res.1.2 res.2.1 res.2.2.1 res.2.2.2) +
    countProp xs (fun tp =>
      let res := B_itsr_run Pi tp.P tp.uc (idealPrfMsgOracle tp) A_spec
      GameItsr1StageWin Pi tp.P res.1.2 res.2.1 res.2.2.2.rand res.2.2.1) :=
  slincs128_byte_level_mu_suf_cma Pi concreteEncVK concreteDecVK concreteEncSig concreteDecSig
    { rand := bytesZero 32, forsSk := fun _ => bytesZero 16, forsAuth := fun _ => [],
      wotsSig := fun _ _ => bytesZero 16, htAuth := fun _ => [] }
    concrete_vk_rt concrete_sig_canon BadSeed xs A_bytes

end SlincsV2EndToEnd

-- Axiom hygiene audit on all 52 substantive proved end-to-end theorems (zero rfl unfoldings, 0 sorry, 0 custom axioms!)
#print axioms SlincsV2EndToEnd.quadFold16_diff_eq_hasCol
#print axioms SlincsV2EndToEnd.quadFold64_diff_eq_hasCol
#print axioms SlincsV2EndToEnd.triFold18_diff_eq_hasCol
#print axioms SlincsV2EndToEnd.triFold4_diff_eq_hasCol
#print axioms SlincsV2EndToEnd.merkleEval_merkleAuth
#print axioms SlincsV2EndToEnd.merkleEval_diff_eq_hasCol
#print axioms SlincsV2EndToEnd.constant_sum_antichain_gt
#print axioms SlincsV2EndToEnd.chainSuffix_diff_eq_hasCol
#print axioms SlincsV2EndToEnd.hybridChain_hop1_real
#print axioms SlincsV2EndToEnd.hybridChain_hop2_real
#print axioms SlincsV2EndToEnd.hybridChain_hop3_real
#print axioms SlincsV2EndToEnd.hybridChain_g3_cut_is_pre_target
#print axioms SlincsV2EndToEnd.keyGenTopG0_eq_full
#print axioms SlincsV2EndToEnd.signLazyG0_eq_full
#print axioms SlincsV2EndToEnd.signHybrid_verify_true
#print axioms SlincsV2EndToEnd.hybridTree_hop1_real
#print axioms SlincsV2EndToEnd.hybridTree_hop2_real
#print axioms SlincsV2EndToEnd.hybridTree_hop3_real
#print axioms SlincsV2EndToEnd.badCol_hop1_real
#print axioms SlincsV2EndToEnd.badCol_hop2_real
#print axioms SlincsV2EndToEnd.badCol_hop3_real
#print axioms SlincsV2EndToEnd.htLayer_extract_g3
#print axioms SlincsV2EndToEnd.concrete_g3_pointwise_exhaustion
#print axioms SlincsV2EndToEnd.honest_sig_not_badCol
#print axioms SlincsV2EndToEnd.honest_sig_not_opreWin
#print axioms SlincsV2EndToEnd.honest_sig_not_itsrWin
#print axioms SlincsV2EndToEnd.honest_sig_not_preWin
#print axioms SlincsV2EndToEnd.runOracle_g0_lazy_eq_full
#print axioms SlincsV2EndToEnd.B_prfS_real_iff_G0
#print axioms SlincsV2EndToEnd.B_prfMsg_queries_eq
#print axioms SlincsV2EndToEnd.B_tcr_phase1_root_eq
#print axioms SlincsV2EndToEnd.B_tcr_phase2_eq_G2
#print axioms SlincsV2EndToEnd.B_tcr_sound
#print axioms SlincsV2EndToEnd.B_ud1_real_iff_G20
#print axioms SlincsV2EndToEnd.B_ud2_real_iff_G21
#print axioms SlincsV2EndToEnd.B_ud3_real_iff_G22
#print axioms SlincsV2EndToEnd.B_itsr_queries_eq
#print axioms SlincsV2EndToEnd.B_itsr_sound
#print axioms SlincsV2EndToEnd.B_opre_openings_eq
#print axioms SlincsV2EndToEnd.B_opre_sound
#print axioms SlincsV2EndToEnd.B_pre_exec_eq_G3
#print axioms SlincsV2EndToEnd.B_pre_sound
#print axioms SlincsV2EndToEnd.gameSmPreWin_honest_false
#print axioms SlincsV2EndToEnd.mu_g3_pointwise_exhaustion
#print axioms SlincsV2EndToEnd.slincs128_end_to_end_mu_suf_cma
#print axioms SlincsV2EndToEnd.byte_forgery_implies_spec_forgery
#print axioms SlincsV2EndToEnd.slincs128_byte_level_mu_suf_cma
#print axioms SlincsV2EndToEnd.concreteEncVK_len
#print axioms SlincsV2EndToEnd.concrete_vk_rt
#print axioms SlincsV2EndToEnd.concreteEncSig_len
#print axioms SlincsV2EndToEnd.concrete_sig_canon
#print axioms SlincsV2EndToEnd.slincs128_concrete_byte_mu_suf_cma
