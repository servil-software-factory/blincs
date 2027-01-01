/-
  SignerSpec.lean — Independent mathematical specification of the BLINCS
  (`Option 3 + Design X`, Official Embedded `[9, 13]` + two-step isolated
  `master` KDF `0xE:5 -> 0xE:4/1/0`) signer:
    - Two-step isolated `master` key derivation (`0xE:5 -> 0xE:4/1/0`: `P`, `sk_tree`, `sk_prf`)
    - 3-call `Hedged-1-NMAC` (`HPRF`) salt derivation
    - Binary Merkle trees (`merkleNode`) and authentication-path completeness
    - WOTS-MT signing and chain-walk completeness (`wots_sign_verify_complete`)
    - FORS `F2(11 x 2^12)` signing and tree completeness (`fors_sign_verify_complete`)
    - Full Official Embedded `[9, 13]` KeyGen + Sign round-trip completeness
      (`blincs_spec_roundtrip_complete`: for any `ctx.length ≤ 255`, every signature
       satisfying `IsCanonicalCompactSig` satisfies `BlincsSpec.verifySpec vk ctx msg sig = true`).
-/
import BlincsSpec

namespace BlincsSignerSpec

open BlincsSpec

/-! ### 1. Official Embedded `[9, 13]` Shape & Two-Step Isolated `master` KDF (`0xE:5 -> 0xE:4/1/0`) -/

/-- Bit-packed Option 3 `shape4` for Official Embedded `[9, 13]`:
    `ver=1 (<<27) | h3=0 (<<20) | h2=0 (<<14) | h1=13 (<<8) | h0=9 (<<2) | (d-1)=1`
    `= 0x0800_0D25` in little-endian bytes `[0x25, 0x0D, 0x00, 0x08]`. -/
def compactShape4 : List UInt8 := [0x25, 0x0D, 0x00, 0x08]

def compactShapeSpec : ShapeSpec :=
  { raw := compactShape4, d := 2, heights := [9, 13, 0, 0], totalHeight := 22 }

theorem shapeFromBytes_compact : shapeFromBytes compactShape4 = some compactShapeSpec := by
  decide

theorem compactShapeSpec_headerLen : compactShapeSpec.headerLen = 68 := by decide
theorem compactShapeSpec_sigLen : compactShapeSpec.sigLen = 4756 := by decide

/-- Step 1 of the two-step isolated KDF: `master = thash32(entropy, shape4, T_MASTER = 0xE:5)`. -/
def deriveMasterSpec (entropy shape4 : List UInt8) : List UInt8 :=
  thash32 entropy shape4 4 (UInt64.ofNat (tKdf 14 5))

/-- Step 2 Counter-PRG expansions from `master` with empty input (`0` bytes):
    `P = thash32(master, [], 0xE:4)`, `sk_tree = thash32(master, [], 0xE:1)`, `sk_prf = thash32(master, [], 0xE:0)`. -/
def derivePSpec (entropy shape4 : List UInt8) : List UInt8 :=
  thash32 (deriveMasterSpec entropy shape4) [] 0 (UInt64.ofNat (tKdf 14 4))

def deriveSkTreeSpec (entropy shape4 : List UInt8) : List UInt8 :=
  thash32 (deriveMasterSpec entropy shape4) [] 0 (UInt64.ofNat (tKdf 14 1))

def deriveSkPrfSpec (entropy shape4 : List UInt8) : List UInt8 :=
  thash32 (deriveMasterSpec entropy shape4) [] 0 (UInt64.ofNat (tKdf 14 0))

/-! ### 2. 3-call `Hedged-1-NMAC` (`HPRF`) & `H_MSG` -/

def saltFrame (ctx msg : List UInt8) : List UInt8 :=
  List.replicate 8 (0 : UInt8) ++ ctxFrame ctx msg

def hprfSpec (skPrf optRand ctx msg : List UInt8) : List UInt8 :=
  let kIn := thash32 skPrf optRand 32 (UInt64.ofNat (tKdf 3 0))
  let dSalt := blake3Keyed kIn (saltFrame ctx msg)
  thash32 skPrf (dSalt ++ optRand) 64 (UInt64.ofNat (tKdf 2 0))

def deriveKMsgSpec (p vk r shape4 : List UInt8) : List UInt8 :=
  let msg60 := r.take 32 ++ vk.take 24 ++ shape4
  thash32 p msg60 60 (UInt64.ofNat (tKdf 12 0))

def deriveXSpec (p dMsg r : List UInt8) : List UInt8 :=
  thash32 p (dMsg ++ r) 64 (UInt64.ofNat (tKdf 1 0))

/-! ### 3. Generic Binary Merkle Tree & Authentication-Path Completeness -/

def merkleNode (leafFn : Nat → List UInt8)
    (nodeHash : Nat → Nat → List UInt8 → List UInt8 → List UInt8) : Nat → Nat → List UInt8
  | 0, u => leafFn u
  | h + 1, u =>
    nodeHash (h + 1) u
      (merkleNode leafFn nodeHash h (2 * u))
      (merkleNode leafFn nodeHash h (2 * u + 1))

theorem nat_xor_one_even (u : Nat) (h : u % 2 = 0) : u ^^^ 1 = u + 1 := by
  have h1 : (u ^^^ 1) = 2 * (u / 2) + 1 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_xor]
    cases i with
    | zero =>
      simp only [Nat.testBit_zero, h, Nat.mul_add_mod]
      decide
    | succ k =>
      have hb1 : Nat.testBit 1 (k + 1) = false := by
        rw [Nat.testBit_succ]; simp [Nat.testBit]
      rw [hb1, Bool.xor_false, Nat.testBit_succ, Nat.testBit_succ]
      rw [show (2 * (u / 2) + 1) / 2 = u / 2 by omega]
  omega

theorem nat_xor_one_odd (u : Nat) (h : u % 2 = 1) : u ^^^ 1 = u - 1 := by
  have h1 : (u ^^^ 1) = 2 * (u / 2) := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_xor]
    cases i with
    | zero =>
      simp only [Nat.testBit_zero, h, Nat.mul_mod_right]
      decide
    | succ k =>
      have hb1 : Nat.testBit 1 (k + 1) = false := by
        rw [Nat.testBit_succ]; simp [Nat.testBit]
      rw [hb1, Bool.xor_false, Nat.testBit_succ, Nat.testBit_succ]
      rw [show (2 * (u / 2)) / 2 = u / 2 by omega]
  omega

theorem merkleNode_step (leafFn : Nat → List UInt8)
    (nodeHash : Nat → Nat → List UInt8 → List UInt8 → List UInt8)
    (h u : Nat) :
    (if u % 2 == 0 then
      nodeHash (h + 1) (u / 2) (merkleNode leafFn nodeHash h u) (merkleNode leafFn nodeHash h (u ^^^ 1))
    else
      nodeHash (h + 1) (u / 2) (merkleNode leafFn nodeHash h (u ^^^ 1)) (merkleNode leafFn nodeHash h u)) =
    merkleNode leafFn nodeHash (h + 1) (u / 2) := by
  by_cases he : u % 2 = 0
  · simp only [he, beq_self_eq_true, ↓reduceIte, merkleNode]
    rw [nat_xor_one_even u he, show 2 * (u / 2) = u by omega]
  · have ho : u % 2 = 1 := by omega
    simp only [ho, beq_iff_eq, show ¬ ((1 : Nat) = 0) by decide, ↓reduceIte, merkleNode]
    rw [nat_xor_one_odd u ho, show 2 * (u / 2) = u - 1 by omega, show u - 1 + 1 = u by omega]

/-! ### 4. Dual-PRF, WOTS-MT Signing & Completeness -/

def prfPairLo (key : List UInt8) (ctr : Nat) : List UInt8 :=
  (thash32 key [] 0 (UInt64.ofNat ctr)).take 16

def prfPairHi (key : List UInt8) (ctr : Nat) : List UInt8 :=
  (thash32 key [] 0 (UInt64.ofNat ctr)).drop 16

def wotsStartSpec (skTree : List UInt8) (l pos c : Nat) : List UInt8 :=
  if c % 2 == 0 then prfPairLo skTree (tWotsPrf l pos (c / 2))
  else prfPairHi skTree (tWotsPrf l pos (c / 2))

def wotsPkSpec (skTree p : List UInt8) (l pos : Nat) : List UInt8 :=
  quadFold64Spec p l pos (fun c => wotsChainWalk p l pos c (wotsStartSpec skTree l pos c) 0 4)

def wotsSignElemSpec (skTree p : List UInt8) (l pos : Nat) (digest : List UInt8) (c : Nat) : List UInt8 :=
  wotsChainWalk p l pos c (wotsStartSpec skTree l pos c) 0 (4 - wotsDigitsSpec digest c)

theorem wotsChainWalk_add (p : List UInt8) (l pos c : Nat) (x : List UInt8) (s n m : Nat) :
    wotsChainWalk p l pos c (wotsChainWalk p l pos c x s n) (s + n) m =
      wotsChainWalk p l pos c x s (n + m) := by
  induction n generalizing x s with
  | zero => simp [wotsChainWalk]
  | succ k ih =>
    simp only [wotsChainWalk, Nat.succ_add]
    have h := ih (thash16 p x 16 (UInt64.ofNat (tWotsChain l pos c s))) (s + 1)
    rw [show s + 1 + k = s + (k + 1) by omega] at h
    exact h

theorem wotsDigitsSpec_le_four (digest : List UInt8) (c : Nat) :
    wotsDigitsSpec digest c ≤ 4 := by
  unfold wotsDigitsSpec
  split
  split
  · omega
  · split
    · omega
    · split
      · omega
      · split <;> omega

theorem quadFold64Spec_congr (p : List UInt8) (l pos : Nat) (f g : Nat → List UInt8)
    (h : ∀ c, c < 64 → f c = g c) :
    quadFold64Spec p l pos f = quadFold64Spec p l pos g := by
  unfold quadFold64Spec
  dsimp only
  have ha : ∀ q, q < 16 →
      thash16 p (f (4 * q) ++ f (4 * q + 1) ++ f (4 * q + 2) ++ f (4 * q + 3)) 64 (UInt64.ofNat (tWotsFold l pos q)) =
      thash16 p (g (4 * q) ++ g (4 * q + 1) ++ g (4 * q + 2) ++ g (4 * q + 3)) 64 (UInt64.ofNat (tWotsFold l pos q)) := by
    intro q hq
    rw [h (4 * q) (by omega), h (4 * q + 1) (by omega), h (4 * q + 2) (by omega), h (4 * q + 3) (by omega)]
  have hb : ∀ r, r < 4 →
      thash16 p
        (thash16 p (f (4 * (4 * r)) ++ f (4 * (4 * r) + 1) ++ f (4 * (4 * r) + 2) ++ f (4 * (4 * r) + 3)) 64 (UInt64.ofNat (tWotsFold l pos (4 * r))) ++
         thash16 p (f (4 * (4 * r + 1)) ++ f (4 * (4 * r + 1) + 1) ++ f (4 * (4 * r + 1) + 2) ++ f (4 * (4 * r + 1) + 3)) 64 (UInt64.ofNat (tWotsFold l pos (4 * r + 1))) ++
         thash16 p (f (4 * (4 * r + 2)) ++ f (4 * (4 * r + 2) + 1) ++ f (4 * (4 * r + 2) + 2) ++ f (4 * (4 * r + 2) + 3)) 64 (UInt64.ofNat (tWotsFold l pos (4 * r + 2))) ++
         thash16 p (f (4 * (4 * r + 3)) ++ f (4 * (4 * r + 3) + 1) ++ f (4 * (4 * r + 3) + 2) ++ f (4 * (4 * r + 3) + 3)) 64 (UInt64.ofNat (tWotsFold l pos (4 * r + 3))))
        64 (UInt64.ofNat (tWotsFold l pos (16 + r))) =
      thash16 p
        (thash16 p (g (4 * (4 * r)) ++ g (4 * (4 * r) + 1) ++ g (4 * (4 * r) + 2) ++ g (4 * (4 * r) + 3)) 64 (UInt64.ofNat (tWotsFold l pos (4 * r))) ++
         thash16 p (g (4 * (4 * r + 1)) ++ g (4 * (4 * r + 1) + 1) ++ g (4 * (4 * r + 1) + 2) ++ g (4 * (4 * r + 1) + 3)) 64 (UInt64.ofNat (tWotsFold l pos (4 * r + 1))) ++
         thash16 p (g (4 * (4 * r + 2)) ++ g (4 * (4 * r + 2) + 1) ++ g (4 * (4 * r + 2) + 2) ++ g (4 * (4 * r + 2) + 3)) 64 (UInt64.ofNat (tWotsFold l pos (4 * r + 2))) ++
         thash16 p (g (4 * (4 * r + 3)) ++ g (4 * (4 * r + 3) + 1) ++ g (4 * (4 * r + 3) + 2) ++ g (4 * (4 * r + 3) + 3)) 64 (UInt64.ofNat (tWotsFold l pos (4 * r + 3))))
        64 (UInt64.ofNat (tWotsFold l pos (16 + r))) := by
    intro r hr
    rw [ha (4 * r) (by omega), ha (4 * r + 1) (by omega), ha (4 * r + 2) (by omega), ha (4 * r + 3) (by omega)]
  rw [hb 0 (by decide), hb 1 (by decide), hb 2 (by decide), hb 3 (by decide)]

theorem wots_sign_verify_complete (skTree p digest sig : List UInt8) (sigOff l pos : Nat)
    (hsig : ∀ c, c < 64 →
      (sig.drop (sigOff + c * 16)).take 16 = wotsSignElemSpec skTree p l pos digest c) :
    wotsVerifyPKSpec p digest sig sigOff l pos = wotsPkSpec skTree p l pos := by
  unfold wotsVerifyPKSpec wotsPkSpec
  apply quadFold64Spec_congr
  intro c hc
  rw [hsig c hc]
  unfold wotsSignElemSpec
  have hv := wotsDigitsSpec_le_four digest c
  have hadd := wotsChainWalk_add p l pos c (wotsStartSpec skTree l pos c) 0 (4 - wotsDigitsSpec digest c) (wotsDigitsSpec digest c)
  rw [Nat.zero_add, show 4 - wotsDigitsSpec digest c + wotsDigitsSpec digest c = 4 by omega] at hadd
  exact hadd

/-! ### 5. FORS `F2(11 x 2^12)` Signing & Completeness -/

def forsSecretSpec (skTree : List UInt8) (j tree leaf : Nat) : List UInt8 :=
  if leaf % 2 == 0 then prfPairLo skTree (tForsPrf j tree (leaf / 2))
  else prfPairHi skTree (tForsPrf j tree (leaf / 2))

def forsLeafSpec (skTree p : List UInt8) (j tree leaf : Nat) : List UInt8 :=
  thash16 p (forsSecretSpec skTree j tree leaf) 16 (UInt64.ofNat (tForsLeaf j tree leaf))

def forsNodeHash (p : List UInt8) (j tree h u : Nat) (L R : List UInt8) : List UInt8 :=
  thash16 p (L ++ R) 32 (UInt64.ofNat (tForsNode j tree h u))

def forsTreeNodeSpec (skTree p : List UInt8) (j tree h u : Nat) : List UInt8 :=
  merkleNode (forsLeafSpec skTree p j tree) (forsNodeHash p j tree) h u

def forsRootSpec (skTree p : List UInt8) (j : Nat) : List UInt8 :=
  fold11Spec p j (fun i => forsTreeNodeSpec skTree p j i 12 0)

theorem forsClimbTree_complete (skTree p sig : List UInt8) (j tree startOff leafIdx : Nat)
    (hleaf : leafIdx < 4096)
    (hsec : (sig.drop (startOff + tree * 16)).take 16 = forsSecretSpec skTree j tree leafIdx)
    (hauth : ∀ h, h < 12 →
      (sig.drop (startOff + ((h + 1) * 11 + tree) * 16)).take 16 =
        forsTreeNodeSpec skTree p j tree h ((leafIdx / (2 ^ h)) ^^^ 1)) :
    forsClimbTree p j tree sig startOff leafIdx = forsTreeNodeSpec skTree p j tree 12 0 := by
  unfold forsClimbTree
  rw [hsec]
  have hgen : ∀ k, k ≤ 12 →
      forsClimbTree.climb p j tree sig startOff (13 - k)
        (forsTreeNodeSpec skTree p j tree (12 - k) (leafIdx / (2 ^ (12 - k))))
        (leafIdx / (2 ^ (12 - k))) =
      forsTreeNodeSpec skTree p j tree 12 (leafIdx / (2 ^ 12)) := by
    intro k hk
    induction k with
    | zero =>
      unfold forsClimbTree.climb
      simp
    | succ m ih =>
      unfold forsClimbTree.climb
      have hgt : ¬ (13 - (m + 1) > 12) := by omega
      simp only [hgt, ↓reduceIte]
      have hhm : 13 - (m + 1) = (12 - (m + 1)) + 1 := by omega
      have h12 : 12 - (m + 1) < 12 := by omega
      rw [hhm, hauth (12 - (m + 1)) h12]
      have hstep := merkleNode_step (forsLeafSpec skTree p j tree) (forsNodeHash p j tree)
        (12 - (m + 1)) (leafIdx / 2 ^ (12 - (m + 1)))
      unfold forsNodeHash at hstep
      have hdiv : leafIdx / 2 ^ (12 - (m + 1)) / 2 = leafIdx / 2 ^ (12 - m) := by
        rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ, show (12 - (m + 1)).succ = 12 - m by omega]
      have hcond :
          thash16 p
            (if leafIdx / 2 ^ (12 - (m + 1)) % 2 == 0 then
              forsTreeNodeSpec skTree p j tree (12 - (m + 1)) (leafIdx / 2 ^ (12 - (m + 1))) ++
              forsTreeNodeSpec skTree p j tree (12 - (m + 1)) (leafIdx / 2 ^ (12 - (m + 1)) ^^^ 1)
            else
              forsTreeNodeSpec skTree p j tree (12 - (m + 1)) (leafIdx / 2 ^ (12 - (m + 1)) ^^^ 1) ++
              forsTreeNodeSpec skTree p j tree (12 - (m + 1)) (leafIdx / 2 ^ (12 - (m + 1))))
            32 (UInt64.ofNat (tForsNode j tree (12 - (m + 1) + 1) (leafIdx / 2 ^ (12 - (m + 1)) / 2))) =
          forsTreeNodeSpec skTree p j tree (12 - m) (leafIdx / 2 ^ (12 - m)) := by
        unfold forsTreeNodeSpec
        rw [← hdiv, show 12 - m = 12 - (m + 1) + 1 by omega]
        by_cases he : leafIdx / 2 ^ (12 - (m + 1)) % 2 = 0
        · simp only [he, beq_self_eq_true, ↓reduceIte] at hstep ⊢; exact hstep
        · simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte] at hstep ⊢; exact hstep
      rw [hcond, hdiv, show 12 - (m + 1) + 1 + 1 = 13 - m by omega]
      exact ih (by omega)
  have h0 := hgen 12 (Nat.le_refl 12)
  have hdiv12 : leafIdx / 2 ^ 12 = 0 := Nat.div_eq_of_lt hleaf
  simp only [Nat.sub_self, Nat.pow_zero, Nat.div_one, show 13 - 12 = 1 by decide, hdiv12] at h0
  exact h0

theorem fors_sign_verify_complete (skTree p sig : List UInt8) (j startOff : Nat) (xs : List Nat)
    (hxs : ∀ i, i < 11 → xs.getD i 0 < 4096)
    (hsec : ∀ i, i < 11 →
      (sig.drop (startOff + i * 16)).take 16 = forsSecretSpec skTree j i (xs.getD i 0))
    (hauth : ∀ i h, i < 11 → h < 12 →
      (sig.drop (startOff + ((h + 1) * 11 + i) * 16)).take 16 =
        forsTreeNodeSpec skTree p j i h ((xs.getD i 0 / (2 ^ h)) ^^^ 1)) :
    forsVerifyPKSpec p j xs sig startOff = forsRootSpec skTree p j := by
  unfold forsVerifyPKSpec forsRootSpec fold11Spec
  dsimp only
  have hc : ∀ i, i < 11 → forsClimbTree p j i sig startOff (xs.getD i 0) = forsTreeNodeSpec skTree p j i 12 0 :=
    fun i hi => forsClimbTree_complete skTree p sig j i startOff (xs.getD i 0)
      (hxs i hi) (hsec i hi) (fun h hh => hauth i h hi hh)
  rw [hc 0 (by decide), hc 1 (by decide), hc 2 (by decide), hc 3 (by decide),
      hc 4 (by decide), hc 5 (by decide), hc 6 (by decide), hc 7 (by decide),
      hc 8 (by decide), hc 9 (by decide), hc 10 (by decide)]

/-! ### 6. Hypertree & End-to-End Official Embedded `[9, 13]` Round-Trip Completeness -/

def htNodeHash (p : List UInt8) (l tree hl h u : Nat) (L R : List UInt8) : List UInt8 :=
  thash16 p (L ++ R) 32 (UInt64.ofNat (tHtNode l tree hl h u))

def htNodeSpec (skTree p : List UInt8) (l tree hl h u : Nat) : List UInt8 :=
  merkleNode (fun leaf => wotsPkSpec skTree p l (tree * 2 ^ hl + leaf)) (htNodeHash p l tree hl) h u

theorem walkHtPathSpec_complete (skTree p sig : List UInt8) (authOff l tree hl leafIdx : Nat)
    (hleaf : leafIdx < 2 ^ hl)
    (hauth : ∀ h, h < hl →
      (sig.drop (authOff + h * 16)).take 16 =
        htNodeSpec skTree p l tree hl h ((leafIdx / (2 ^ h)) ^^^ 1)) :
    walkHtPathSpec p (wotsPkSpec skTree p l (tree * 2 ^ hl + leafIdx)) sig authOff l tree hl leafIdx =
      htNodeSpec skTree p l tree hl hl 0 := by
  unfold walkHtPathSpec
  have hgen : ∀ k, k ≤ hl →
      walkHtPathSpec.climb p sig authOff l tree hl (hl + 1 - k)
        (htNodeSpec skTree p l tree hl (hl - k) (leafIdx / (2 ^ (hl - k))))
        (leafIdx / (2 ^ (hl - k))) =
      htNodeSpec skTree p l tree hl hl (leafIdx / (2 ^ hl)) := by
    intro k hk
    induction k with
    | zero =>
      unfold walkHtPathSpec.climb
      simp
    | succ m ih =>
      unfold walkHtPathSpec.climb
      have hgt : ¬ (hl + 1 - (m + 1) > hl) := by omega
      simp only [hgt, ↓reduceIte]
      have hhm : hl + 1 - (m + 1) - 1 = hl - (m + 1) := by omega
      have hlt : hl - (m + 1) < hl := by omega
      rw [hhm, hauth (hl - (m + 1)) hlt]
      have hstep := merkleNode_step
        (fun leaf => wotsPkSpec skTree p l (tree * 2 ^ hl + leaf))
        (htNodeHash p l tree hl) (hl - (m + 1)) (leafIdx / 2 ^ (hl - (m + 1)))
      unfold htNodeHash at hstep
      have hdiv : leafIdx / 2 ^ (hl - (m + 1)) / 2 = leafIdx / 2 ^ (hl - m) := by
        rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ, show (hl - (m + 1)).succ = hl - m by omega]
      have hcond :
          thash16 p
            (if leafIdx / 2 ^ (hl - (m + 1)) % 2 == 0 then
              htNodeSpec skTree p l tree hl (hl - (m + 1)) (leafIdx / 2 ^ (hl - (m + 1))) ++
              htNodeSpec skTree p l tree hl (hl - (m + 1)) (leafIdx / 2 ^ (hl - (m + 1)) ^^^ 1)
            else
              htNodeSpec skTree p l tree hl (hl - (m + 1)) (leafIdx / 2 ^ (hl - (m + 1)) ^^^ 1) ++
              htNodeSpec skTree p l tree hl (hl - (m + 1)) (leafIdx / 2 ^ (hl - (m + 1))))
            32 (UInt64.ofNat (tHtNode l tree hl (hl + 1 - (m + 1)) (leafIdx / 2 ^ (hl - (m + 1)) / 2))) =
          htNodeSpec skTree p l tree hl (hl - m) (leafIdx / 2 ^ (hl - m)) := by
        unfold htNodeSpec
        rw [← hdiv, show hl + 1 - (m + 1) = hl - (m + 1) + 1 by omega, show hl - m = hl - (m + 1) + 1 by omega]
        by_cases he : leafIdx / 2 ^ (hl - (m + 1)) % 2 = 0
        · simp only [he, beq_self_eq_true, ↓reduceIte] at hstep ⊢; exact hstep
        · simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte] at hstep ⊢; exact hstep
      rw [hcond, hdiv, show hl + 1 - (m + 1) + 1 = hl + 1 - m by omega]
      exact ih (by omega)
  have h0 := hgen hl (Nat.le_refl hl)
  have hdivH : leafIdx / 2 ^ hl = 0 := Nat.div_eq_of_lt hleaf
  simp only [Nat.sub_self, Nat.pow_zero, Nat.div_one, show hl + 1 - hl = 1 by omega, hdivH] at h0
  exact h0

def compactRootSpec (entropy : List UInt8) : List UInt8 :=
  let p := derivePSpec entropy compactShape4
  let skTree := deriveSkTreeSpec entropy compactShape4
  htNodeSpec skTree p 1 0 13 13 0

def compactVkSpec (entropy : List UInt8) : List UInt8 :=
  let p := derivePSpec entropy compactShape4
  vkCommit24 p (compactRootSpec entropy) compactShape4

theorem vkCommit24_length (p root shape4 : List UInt8) :
    (vkCommit24 p root shape4).length = 24 := by
  unfold vkCommit24 wordsToBytes blake3CompressCV
  rw [List.length_take]
  simp only [List.length_flatMap, List.map_map]
  have h4 : ∀ x : UInt32, (storeLE32 x).length = 4 := fun _ => by simp [storeLE32]
  have hsum : (List.map (fun x => (storeLE32 x).length)
      (List.map (fun i =>
        let m0 := bytesToWords (vkDomainBytes ++ List.take 32 p ++ List.take 16 root ++ List.take 4 shape4) 16
        let s0 := List.map (fun i => IV.getD i 0) (List.range 8) ++
          [IV.getD 0 0, IV.getD 1 0, IV.getD 2 0, IV.getD 3 0,
           (0 : UInt64).toUInt32, ((0 : UInt64) >>> 32).toUInt32, 64, 11]
        let s1 := blake3Round s0 m0; let m1 := permuteWords m0
        let s2 := blake3Round s1 m1; let m2 := permuteWords m1
        let s3 := blake3Round s2 m2; let m3 := permuteWords m2
        let s4 := blake3Round s3 m3; let m4 := permuteWords m3
        let s5 := blake3Round s4 m4; let m5 := permuteWords m4
        let s6 := blake3Round s5 m5; let m6 := permuteWords m5
        let s7 := blake3Round s6 m6
        s7.getD i 0 ^^^ s7.getD (i + 8) 0) (List.range 8))).sum = 32 := by
    simp only [h4, List.map_const', List.length_map, List.length_range]
    decide
  rw [List.map_map] at hsum
  simp only [Function.comp_def] at hsum ⊢
  rw [hsum]; decide

/-- Official Embedded `[9, 13]` signature predicate: states that `sig` is a
    well-formed `4,756`-byte signature whose header (`shape4 || P || R`), FORS
    section (`11` secrets + `11 * 12` auth nodes), and 2 hypertree WOTS + auth
    layers (`h_0 = 9`, `h_1 = 13`) all match the mathematical signer spec for
    `(entropy, optRand, ctx, msg)`. -/
def IsCanonicalCompactSig (entropy optRand ctx msg sig : List UInt8) : Prop :=
  let p := derivePSpec entropy compactShape4
  let skTree := deriveSkTreeSpec entropy compactShape4
  let r := hprfSpec (deriveSkPrfSpec entropy compactShape4) optRand ctx msg
  let vk := compactVkSpec entropy
  let kMsg := deriveKMsgSpec p vk r compactShape4
  let dMsg := blake3Keyed kMsg (ctxFrame ctx msg)
  let x := deriveXSpec p dMsg r
  let sel := parseSelectorSpec x compactShapeSpec
  let xs := sel.1
  let j := sel.2
  let leaf0 := j % 512
  let tree0 := j / 512
  let leaf1 := tree0
  let forsRoot := forsRootSpec skTree p j
  let l0Root := htNodeSpec skTree p 0 tree0 9 9 0
  sig.length = 4756 ∧
  sig.take 4 = compactShape4 ∧
  (sig.drop 4).take 32 = p ∧
  (sig.drop 36).take 32 = r ∧
  (∀ i, i < 11 → (sig.drop (68 + i * 16)).take 16 = forsSecretSpec skTree j i (xs.getD i 0)) ∧
  (∀ i h, i < 11 → h < 12 →
    (sig.drop (68 + ((h + 1) * 11 + i) * 16)).take 16 =
      forsTreeNodeSpec skTree p j i h ((xs.getD i 0 / 2 ^ h) ^^^ 1)) ∧
  (∀ c, c < 64 → (sig.drop (2356 + c * 16)).take 16 = wotsSignElemSpec skTree p 0 (tree0 * 512 + leaf0) forsRoot c) ∧
  (∀ h, h < 9 → (sig.drop (3380 + h * 16)).take 16 = htNodeSpec skTree p 0 tree0 9 h ((leaf0 / 2 ^ h) ^^^ 1)) ∧
  (∀ c, c < 64 → (sig.drop (3524 + c * 16)).take 16 = wotsSignElemSpec skTree p 1 leaf1 l0Root c) ∧
  (∀ h, h < 13 → (sig.drop (4548 + h * 16)).take 16 = htNodeSpec skTree p 1 0 13 h ((leaf1 / 2 ^ h) ^^^ 1))

/-- Pure mathematical end-to-end BLINCS completeness theorem:
    for any `ctx` (`ctx.length ≤ 255`), every signature satisfying
    `IsCanonicalCompactSig` satisfies
    `BlincsSpec.verifySpec (compactVkSpec entropy) ctx msg sig = true`. -/
theorem blincs_spec_roundtrip_complete (entropy optRand ctx msg sig : List UInt8)
    (hctx : ctx.length ≤ 255)
    (hsig : IsCanonicalCompactSig entropy optRand ctx msg sig) :
    verifySpec (compactVkSpec entropy) ctx msg sig = true := by
  unfold IsCanonicalCompactSig at hsig
  dsimp only at hsig
  rcases hsig with ⟨hlen, hsh, hp, hr, hfors_sec, hfors_auth, hwots0, hauth0, hwots1, hauth1⟩
  let letP := derivePSpec entropy compactShape4
  let letSkTree := deriveSkTreeSpec entropy compactShape4
  let letR := hprfSpec (deriveSkPrfSpec entropy compactShape4) optRand ctx msg
  let letVk := compactVkSpec entropy
  let letKMsg := deriveKMsgSpec letP letVk letR compactShape4
  let letDMsg := blake3Keyed letKMsg (ctxFrame ctx msg)
  let letX := deriveXSpec letP letDMsg letR
  let letSel := parseSelectorSpec letX compactShapeSpec
  let letXs := letSel.1
  let letJ := letSel.2
  let letLeaf0 := letJ % 512
  let letTree0 := letJ / 512
  let letLeaf1 := letTree0
  let letForsRoot := forsRootSpec letSkTree letP letJ
  let letL0Root := htNodeSpec letSkTree letP 0 letTree0 9 9 0
  have hparse : parseHeaderSpec sig =
      some { shape := compactShapeSpec, p := letP, r := letR } := by
    unfold parseHeaderSpec
    simp only [hlen, show ¬ (4756 < 68) by decide, ↓reduceIte, hsh, shapeFromBytes_compact]
    have hneq : ¬ (4756 ≠ compactShapeSpec.sigLen) := by rw [compactShapeSpec_sigLen]; decide
    simp only [hneq, ↓reduceIte, hp, hr]; rfl
  have hxs_lt : ∀ i, i < 11 → letXs.getD i 0 < 4096 := by
    intro i hi
    have hdef : letXs = (List.range 11).map (fun k => loadLE16 letX (2 * k) % 4096) := rfl
    rw [hdef]
    simp only [List.getD, List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]
    exact Nat.mod_lt _ (by decide)
  have hj_lt : letJ < 2 ^ 22 := by
    have hdef : letJ = loadLE64 letX 24 % 2 ^ compactShapeSpec.totalHeight := rfl
    rw [hdef]
    exact Nat.mod_lt _ (by decide)
  have hleaf1_lt : letLeaf1 < 2 ^ 13 := by omega
  have hvk_take : (compactVkSpec entropy).take 24 = compactVkSpec entropy :=
    List.take_of_length_le (Nat.le_of_eq (vkCommit24_length _ _ _))
  have hroot : reconstructRootSpec { shape := compactShapeSpec, p := letP, r := letR } letX sig =
      compactRootSpec entropy := by
    unfold reconstructRootSpec
    have hsel_eq : parseSelectorSpec letX compactShapeSpec = (letXs, letJ) := rfl
    rw [hsel_eq]
    dsimp only
    rw [compactShapeSpec_headerLen]
    rw [fors_sign_verify_complete letSkTree letP sig letJ 68 letXs hxs_lt hfors_sec hfors_auth]
    -- Layer 0 (h = 9)
    unfold reconstructRootSpec.climbLayers
    simp only [show ¬ ((0 : Nat) ≥ compactShapeSpec.d) by decide, ↓reduceIte]
    have hl0 : compactShapeSpec.heights.getD 0 0 = 9 := by decide
    rw [hl0]
    have hpos0 : letJ / 2 ^ 9 * 2 ^ 9 + letJ % 2 ^ 9 = letTree0 * 512 + letLeaf0 := rfl
    rw [show 68 + 2288 = 2356 by decide, show 2356 + 1024 = 3380 by decide, hpos0]
    rw [wots_sign_verify_complete letSkTree letP letForsRoot sig 2356 0 (letTree0 * 512 + letLeaf0) hwots0]
    rw [walkHtPathSpec_complete letSkTree letP sig 3380 0 letTree0 9 letLeaf0 (by omega) hauth0]
    -- Layer 1 (h = 13)
    unfold reconstructRootSpec.climbLayers
    simp only [show ¬ ((0 + 1 : Nat) ≥ compactShapeSpec.d) by decide, ↓reduceIte]
    have hl1 : compactShapeSpec.heights.getD (0 + 1) 0 = 13 := by decide
    rw [hl1]
    have htree1_0 : letTree0 / 2 ^ 13 = 0 := Nat.div_eq_of_lt hleaf1_lt
    have hleaf1_eq : letTree0 % 2 ^ 13 = letLeaf1 := Nat.mod_eq_of_lt hleaf1_lt
    rw [show 2356 + 1024 + 9 * 16 = 3524 by decide, show 3524 + 1024 = 4548 by decide,
      htree1_0, hleaf1_eq, Nat.zero_mul, show (0 + 1 : Nat) = 1 by decide, Nat.zero_add]
    rw [wots_sign_verify_complete letSkTree letP letL0Root sig 3524 1 letLeaf1 hwots1]
    have hwalk1 := walkHtPathSpec_complete letSkTree letP sig 4548 1 0 13 letLeaf1 hleaf1_lt hauth1
    rw [Nat.zero_mul, Nat.zero_add] at hwalk1
    rw [hwalk1]
    -- Terminate at l = 2
    unfold reconstructRootSpec.climbLayers
    simp only [show (1 + 1 : Nat) ≥ compactShapeSpec.d by decide, ↓reduceIte]
    rfl
  unfold verifySpec
  simp only [show ¬ (ctx.length > 255) by omega, ↓reduceIte, hparse, hvk_take]
  have hraw : compactShapeSpec.raw = compactShape4 := rfl
  have hkm : thash32 letP (letR.take 32 ++ compactVkSpec entropy ++ compactShape4) 60 (UInt64.ofNat (tKdf 12 0)) = letKMsg := by
    unfold letKMsg deriveKMsgSpec; rw [hvk_take]
  have hdm : blake3Keyed letKMsg (ctxFrame ctx msg) = letDMsg := rfl
  have hx : thash32 letP (letDMsg ++ letR) 64 (UInt64.ofNat (tKdf 1 0)) = letX := rfl
  rw [hraw, hkm, hdm, hx, hroot]
  exact beq_self_eq_true (compactVkSpec entropy)

private theorem getElem_eq_of_drop_take_eq {α : Type _} {l1 l2 : List α}
    (a len k : Nat) (h1 : a + len ≤ l1.length) (h2 : a + len ≤ l2.length)
    (hk1 : a ≤ k) (hk2 : k < a + len)
    (heq : (l1.drop a).take len = (l2.drop a).take len) :
    l1[k]'(by omega) = l2[k]'(by omega) := by
  have hi : k - a < ((l1.drop a).take len).length := by simp; omega
  have hi2 : k - a < ((l2.drop a).take len).length := by simp; omega
  have h := congrArg (fun l => l[k - a]?) heq
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi2, Option.some.injEq] at h
  simp only [List.getElem_take, List.getElem_drop] at h
  have hka : a + (k - a) = k := by omega
  simpa only [hka] using h

/-- Determinism of Official Embedded `[9, 13]` signatures: ANY two 4,756-byte signatures
    satisfying `IsCanonicalCompactSig entropy optRand ctx msg` are **bit-for-bit identical**. -/
theorem isCanonicalCompactSig_unique (entropy optRand ctx msg sig1 sig2 : List UInt8)
    (h1 : IsCanonicalCompactSig entropy optRand ctx msg sig1)
    (h2 : IsCanonicalCompactSig entropy optRand ctx msg sig2) :
    sig1 = sig2 := by
  unfold IsCanonicalCompactSig at h1 h2
  dsimp only at h1 h2
  rcases h1 with ⟨hlen1, hsh1, hp1, hr1, hfs1, hfa1, hw01, ha01, hw11, ha11⟩
  rcases h2 with ⟨hlen2, hsh2, hp2, hr2, hfs2, hfa2, hw02, ha02, hw12, ha12⟩
  apply List.ext_getElem
  · omega
  · intro k hk1 hk2
    have hk : k < 4756 := by omega
    by_cases r0 : k < 4
    · exact getElem_eq_of_drop_take_eq 0 4 k (by omega) (by omega) (by omega) (by omega) (by simp [hsh1, hsh2])
    · by_cases r1 : k < 36
      · exact getElem_eq_of_drop_take_eq 4 32 k (by omega) (by omega) (by omega) (by omega) (by rw [hp1, hp2])
      · by_cases r2 : k < 68
        · exact getElem_eq_of_drop_take_eq 36 32 k (by omega) (by omega) (by omega) (by omega) (by rw [hr1, hr2])
        · by_cases r3 : k < 244
          · let t := (k - 68) / 16
            have ht : t < 11 := by omega
            exact getElem_eq_of_drop_take_eq (68 + t * 16) 16 k (by omega) (by omega) (by omega) (by omega)
              (by rw [hfs1 t ht, hfs2 t ht])
          · by_cases r4 : k < 2356
            · let h := (k - 244) / 176
              let t := ((k - 244) % 176) / 16
              have ht : t < 11 := by omega
              have hh : h < 12 := by omega
              have hoff : 68 + ((h + 1) * 11 + t) * 16 ≤ k ∧ k < 68 + ((h + 1) * 11 + t) * 16 + 16 := by omega
              exact getElem_eq_of_drop_take_eq (68 + ((h + 1) * 11 + t) * 16) 16 k
                (by omega) (by omega) hoff.1 hoff.2 (by rw [hfa1 t h ht hh, hfa2 t h ht hh])
            · by_cases r5 : k < 3380
              · let c := (k - 2356) / 16
                have hc : c < 64 := by omega
                exact getElem_eq_of_drop_take_eq (2356 + c * 16) 16 k (by omega) (by omega) (by omega) (by omega)
                  (by rw [hw01 c hc, hw02 c hc])
              · by_cases r6 : k < 3524
                · let h := (k - 3380) / 16
                  have hh : h < 9 := by omega
                  exact getElem_eq_of_drop_take_eq (3380 + h * 16) 16 k (by omega) (by omega) (by omega) (by omega)
                    (by rw [ha01 h hh, ha02 h hh])
                · by_cases r7 : k < 4548
                  · let c := (k - 3524) / 16
                    have hc : c < 64 := by omega
                    exact getElem_eq_of_drop_take_eq (3524 + c * 16) 16 k (by omega) (by omega) (by omega) (by omega)
                      (by rw [hw11 c hc, hw12 c hc])
                  · let h := (k - 4548) / 16
                    have hh : h < 13 := by omega
                    exact getElem_eq_of_drop_take_eq (4548 + h * 16) 16 k (by omega) (by omega) (by omega) (by omega)
                      (by rw [ha11 h hh, ha12 h hh])

end BlincsSignerSpec
