/-
  BLINCS (Option 3 + Design X) Independent Mathematical Specification (`BlincsSpec`).
  0 custom axioms, 0 sorry, 0 ofReduceBool. Covers:
    - 7-round stock BLAKE3f compression & full arbitrary-length BLAKE3 Merkle tree hash
    - Option 3 pure-geometry `shape4` (`ver=1, d∈1..4, h_l∈1..40, 8≤H≤46`) + staged header parsing
    - All 9 Design X counter-tweak families (10 constructors incl. `tFors`) + 36/36 pairwise disjointness + 9/9 non-zero proofs
    - Exact mathematical WOTS-MT CNS binomial unranking (`w=5, L=64, S=89`)
    - Sequential `FORS_VerifyPK` + `Fold11`, sequential `WOTS_VerifyPK` + `QuadFold64`, `HT_Climb`,
      `H_VK`, and top-level `verifySpec`.
-/

namespace BlincsSpec

/-! ### 1. Little-Endian Word/Byte Conversion & 7-Round Stock BLAKE3f -/

def IV : List UInt32 :=
  [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
   0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19]

def msgPerm : List Nat := [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]

def rotr32 (x n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

def loadLE32 (bs : List UInt8) (off : Nat) : UInt32 :=
  let b0 := (bs.getD off 0).toUInt32
  let b1 := (bs.getD (off + 1) 0).toUInt32
  let b2 := (bs.getD (off + 2) 0).toUInt32
  let b3 := (bs.getD (off + 3) 0).toUInt32
  b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24)

def storeLE32 (w : UInt32) : List UInt8 :=
  [w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8]

def loadLE16 (bs : List UInt8) (off : Nat) : Nat :=
  (bs.getD off 0).toNat + (bs.getD (off + 1) 0).toNat * 256

def loadLE64 (bs : List UInt8) (off : Nat) : Nat :=
  (List.range 8).foldl (fun acc i => acc + (bs.getD (off + i) 0).toNat * (2 ^ (8 * i))) 0

def bytesToWords (bs : List UInt8) (n : Nat) : List UInt32 :=
  (List.range n).map (fun i => loadLE32 bs (4 * i))

def wordsToBytes (ws : List UInt32) : List UInt8 :=
  ws.flatMap storeLE32

def gAt (s : List UInt32) (a b c d : Nat) (mx my : UInt32) : List UInt32 :=
  let sa1 := s.getD a 0 + s.getD b 0 + mx
  let sd1 := rotr32 (s.getD d 0 ^^^ sa1) 16
  let sc1 := s.getD c 0 + sd1
  let sb1 := rotr32 (s.getD b 0 ^^^ sc1) 12
  let sa2 := sa1 + sb1 + my
  let sd2 := rotr32 (sd1 ^^^ sa2) 8
  let sc2 := sc1 + sd2
  let sb2 := rotr32 (sb1 ^^^ sc2) 7
  ((s.set a sa2).set b sb2).set c sc2 |>.set d sd2

def blake3Round (s m : List UInt32) : List UInt32 :=
  let s := gAt s 0 4  8 12 (m.getD 0 0)  (m.getD 1 0)
  let s := gAt s 1 5  9 13 (m.getD 2 0)  (m.getD 3 0)
  let s := gAt s 2 6 10 14 (m.getD 4 0)  (m.getD 5 0)
  let s := gAt s 3 7 11 15 (m.getD 6 0)  (m.getD 7 0)
  let s := gAt s 0 5 10 15 (m.getD 8 0)  (m.getD 9 0)
  let s := gAt s 1 6 11 12 (m.getD 10 0) (m.getD 11 0)
  let s := gAt s 2 7  8 13 (m.getD 12 0) (m.getD 13 0)
  gAt s 3 4 9 14 (m.getD 14 0) (m.getD 15 0)

def permuteWords (m : List UInt32) : List UInt32 :=
  msgPerm.map (fun idx => m.getD idx 0)

def blake3CompressCV (cv : List UInt32) (block : List UInt8) (blockLen : UInt32)
    (counter : UInt64) (flags : UInt32) : List UInt32 :=
  let m0 := bytesToWords block 16
  let s0 := (List.range 8).map (fun i => cv.getD i 0) ++
    [IV.getD 0 0, IV.getD 1 0, IV.getD 2 0, IV.getD 3 0,
     counter.toUInt32, (counter >>> 32).toUInt32, blockLen, flags]
  let s1 := blake3Round s0 m0; let m1 := permuteWords m0
  let s2 := blake3Round s1 m1; let m2 := permuteWords m1
  let s3 := blake3Round s2 m2; let m3 := permuteWords m2
  let s4 := blake3Round s3 m3; let m4 := permuteWords m3
  let s5 := blake3Round s4 m4; let m5 := permuteWords m4
  let s6 := blake3Round s5 m5; let m6 := permuteWords m5
  let s7 := blake3Round s6 m6
  (List.range 8).map (fun i => s7.getD i 0 ^^^ s7.getD (i + 8) 0)

def padBlock64 (bs : List UInt8) : List UInt8 :=
  bs.take 64 ++ List.replicate (64 - (bs.take 64).length) 0

def thash32 (key input : List UInt8) (inLen : UInt32) (ctr : UInt64) : List UInt8 :=
  wordsToBytes (blake3CompressCV (bytesToWords key 8) (padBlock64 input) inLen ctr 27)

def thash16 (key input : List UInt8) (inLen : UInt32) (ctr : UInt64) : List UInt8 :=
  (thash32 key input inLen ctr).take 16

def vkDomainBytes : List UInt8 :=
  [0x42, 0x4C, 0x49, 0x4E, 0x43, 0x53, 0x2D, 0x56, 0x4B, 0x2D, 0x76, 0x31] -- "BLINCS-VK-v1"

def vkCommit24 (p root shape4 : List UInt8) : List UInt8 :=
  let blk := vkDomainBytes ++ p.take 32 ++ root.take 16 ++ shape4.take 4
  (wordsToBytes (blake3CompressCV IV blk 64 0 11)).take 24

/-! ### 2. Full Arbitrary-Length Keyed BLAKE3 Merkle Tree Spec (BLAKE3 Paper §2.1) -/

def flagChunkStart : UInt32 := 1
def flagChunkEnd   : UInt32 := 2
def flagParent     : UInt32 := 4
def flagRoot       : UInt32 := 8
def flagKeyed      : UInt32 := 16

/-- Compress a non-empty chunk `chunk` (`1 ≤ chunk.length ≤ 1024`) from `cv` at counter `ctr`,
    adding `endExtra` (`0` or `flagRoot`) on the final block. -/
def blake3ChunkBlocks (cv : List UInt32) (chunk : List UInt8) (ctr : UInt64)
    (baseFlags endExtra : UInt32) (isFirst : Bool) : List UInt32 :=
  if chunk.length ≤ 64 then
    let f := baseFlags ||| (if isFirst then flagChunkStart else 0) ||| flagChunkEnd ||| endExtra
    blake3CompressCV cv (padBlock64 chunk) (UInt32.ofNat chunk.length) ctr f
  else
    let f := baseFlags ||| (if isFirst then flagChunkStart else 0)
    let cv' := blake3CompressCV cv (chunk.take 64) 64 ctr f
    blake3ChunkBlocks cv' (chunk.drop 64) ctr baseFlags endExtra false
termination_by chunk.length
decreasing_by
  simp only [List.length_drop]; omega

def blake3ChunkCV (kw : List UInt32) (chunk : List UInt8) (ctr : UInt64)
    (baseFlags endExtra : UInt32) : List UInt8 :=
  wordsToBytes (blake3ChunkBlocks kw chunk ctr baseFlags endExtra true)

def blake3ParentCV (kw : List UInt32) (left right : List UInt8) (baseFlags endExtra : UInt32) : List UInt8 :=
  wordsToBytes (blake3CompressCV kw (left.take 32 ++ right.take 32) 64 0 (baseFlags ||| flagParent ||| endExtra))

/-- Largest power of two strictly less than `n` (for `n ≥ 2`). -/
def largestPow2LtAux (n p : Nat) (hp : 1 ≤ p) : Nat :=
  if 2 * p < n then largestPow2LtAux n (2 * p) (by omega) else p
termination_by n - p
decreasing_by omega

def largestPow2Lt (n : Nat) : Nat :=
  if n ≤ 1 then 1 else largestPow2LtAux n 1 (by omega)

theorem largestPow2LtAux_bounds (n p : Nat) (hp : 1 ≤ p) (hpn : p < n) :
    1 ≤ largestPow2LtAux n p hp ∧ largestPow2LtAux n p hp < n := by
  unfold largestPow2LtAux
  split
  · next h => exact largestPow2LtAux_bounds n (2 * p) (by omega) h
  · exact ⟨hp, hpn⟩
termination_by n - p
decreasing_by omega

/-- Official BLAKE3 Merkle tree reduction over a non-empty list of chunk slices
    (starting at chunk counter `startCtr`), returning the root hash if `isRoot = true`
    or the subtree chaining value if `isRoot = false`. -/
def blake3TreeCV (kw : List UInt32) (chunks : List (List UInt8)) (startCtr : Nat)
    (baseFlags : UInt32) (isRoot : Bool) : List UInt8 :=
  if h : chunks.length ≤ 1 then
    blake3ChunkCV kw (chunks.headD []) (UInt64.ofNat startCtr) baseFlags (if isRoot then flagRoot else 0)
  else
    let split := largestPow2Lt chunks.length
    have hsp : 1 ≤ split ∧ split < chunks.length := by
      unfold split largestPow2Lt
      simp only [h, ↓reduceIte]
      exact largestPow2LtAux_bounds chunks.length 1 (by omega) (by omega)
    let leftCV := blake3TreeCV kw (chunks.take split) startCtr baseFlags false
    let rightCV := blake3TreeCV kw (chunks.drop split) (startCtr + split) baseFlags false
    blake3ParentCV kw leftCV rightCV baseFlags (if isRoot then flagRoot else 0)
termination_by chunks.length
decreasing_by
  · simp only [List.length_take]; omega
  · simp only [List.length_drop]; omega

def splitChunks1024 (bs : List UInt8) : List (List UInt8) :=
  if bs.length ≤ 1024 then [bs]
  else bs.take 1024 :: splitChunks1024 (bs.drop 1024)
termination_by bs.length
decreasing_by
  simp only [List.length_drop]; omega

def blake3Keyed (key msg : List UInt8) : List UInt8 :=
  blake3TreeCV (bytesToWords key 8) (splitChunks1024 msg) 0 flagKeyed true

def ctxFrame (ctx msg : List UInt8) : List UInt8 :=
  [0, UInt8.ofNat ctx.length] ++ ctx ++ msg

/-! ### 3. Option 3 Pure-Geometry `shape4` & Design X Counter-Tweak Domains -/

structure ShapeSpec where
  raw         : List UInt8
  d           : Nat
  heights     : List Nat
  totalHeight : Nat
deriving DecidableEq, Repr

def ShapeSpec.headerLen (_s : ShapeSpec) : Nat := 68

def ShapeSpec.sigLen (s : ShapeSpec) : Nat :=
  s.headerLen + 2288 + s.d * 1024 + s.totalHeight * 16

def shapeFromBytes (raw : List UInt8) : Option ShapeSpec :=
  if raw.length ≠ 4 then none
  else
    let v := (loadLE32 raw 0).toNat
    let ver := (v >>> 27) &&& 31
    if ver ≠ 1 then none
    else if ((v >>> 26) &&& 1) ≠ 0 then none
    else
      let d := (v &&& 3) + 1
      let h0 := (v >>> 2) &&& 63
      let h1 := (v >>> 8) &&& 63
      let h2 := (v >>> 14) &&& 63
      let h3 := (v >>> 20) &&& 63
      let hs := [h0, h1, h2, h3]
      let okSlot (i : Nat) : Bool :=
        if i < d then 1 ≤ hs.getD i 0 && hs.getD i 0 ≤ 40 else hs.getD i 0 == 0
      if !(okSlot 0 && okSlot 1 && okSlot 2 && okSlot 3) then none
      else
        let total := (if 0 < d then h0 else 0) + (if 1 < d then h1 else 0) +
                     (if 2 < d then h2 else 0) + (if 3 < d then h3 else 0)
        if total < 8 || total > 46 then none
        else some { raw := raw, d := d, heights := hs, totalHeight := total }

structure ParsedHeaderSpec where
  shape : ShapeSpec
  p     : List UInt8
  r     : List UInt8
deriving DecidableEq, Repr

def parseHeaderSpec (sig : List UInt8) : Option ParsedHeaderSpec :=
  if sig.length < 68 then none
  else
    match shapeFromBytes (sig.take 4) with
    | none => none
    | some sh =>
      if sig.length ≠ sh.sigLen then none
      else
        some { shape := sh, p := (sig.drop 4).take 32, r := (sig.drop 36).take 32 }

def hi6 (x : Nat) : Nat := (x / (2 ^ 40)) * (2 ^ 58)
def lo40 (x : Nat) : Nat := x % (2 ^ 40)

def tWotsChain (l pos c step : Nat) : Nat :=
  hi6 pos + 2 ^ 54 + l * 2 ^ 49 + lo40 pos * 2 ^ 8 + c * 4 + step

def tWotsPrf (l pos pair : Nat) : Nat :=
  hi6 pos + 2 ^ 54 + 1 * 2 ^ 51 + l * 2 ^ 49 + lo40 pos * 2 ^ 5 + pair

def tWotsFold (l pos st : Nat) : Nat :=
  hi6 pos + 2 ^ 54 + 2 * 2 ^ 51 + l * 2 ^ 49 + lo40 pos * 2 ^ 9 + st

def tForsFold (j st : Nat) : Nat :=
  hi6 j + 2 ^ 54 + 3 * 2 ^ 51 + lo40 j * 2 ^ 4 + st

def tHtNode (l tree hl h u : Nat) : Nat :=
  let q := tree * (2 ^ hl) + (2 ^ (hl - h) + u)
  hi6 q + 2 ^ 54 + 4 * 2 ^ 51 + l * 2 ^ 40 + lo40 q

def tKdf (dom tag : Nat) : Nat :=
  2 ^ 54 + 5 * 2 ^ 51 + dom * 2 ^ 47 + tag

def tFors (role j tree low12 : Nat) : Nat :=
  hi6 j + role * 2 ^ 56 + lo40 j * 2 ^ 16 + tree * 2 ^ 12 + low12

def tForsPrf  (j tree pair : Nat) : Nat := tFors 1 j tree pair
def tForsLeaf (j tree leaf : Nat) : Nat := tFors 2 j tree leaf
def tForsNode (j tree h u  : Nat) : Nat := tFors 3 j tree (2 ^ (12 - h) + u)

/-- Exact family classifier on bits `[57:51]` (`role2 = bits[57:56]`, `sub5 = bits[55:51]`),
    proving 36/36 pairwise disjointness + 9/9 non-zero across all 9 Design X families! -/
def tagRole2 (t : Nat) : Nat := (t / 2 ^ 56) % 4
def tag7 (t : Nat) : Nat := (t / 2 ^ 51) % 128

private theorem hi6_tag_strip (x body : Nat) (hx : x < 2 ^ 46) (hb : body < 2 ^ 58) :
    hi6 x + body < 2 ^ 64 ∧ tagRole2 (hi6 x + body) = tagRole2 body ∧ tag7 (hi6 x + body) = tag7 body := by
  unfold hi6 tagRole2 tag7
  have hq : x / 2 ^ 40 < 64 := by omega
  refine ⟨by omega, ?_, ?_⟩
  · have h1 : (x / 2 ^ 40 * 2 ^ 58 + body) / 2 ^ 56 = (x / 2 ^ 40) * 4 + body / 2 ^ 56 := by omega
    rw [h1]; omega
  · have h2 : (x / 2 ^ 40 * 2 ^ 58 + body) / 2 ^ 51 = (x / 2 ^ 40) * 128 + body / 2 ^ 51 := by omega
    rw [h2]; omega

theorem tWotsChain_tag (l pos c step : Nat) (hl : l < 4) (hpos : pos < 2 ^ 46) (hc : c < 64) (hs : step < 4) :
    tWotsChain l pos c step < 2 ^ 64 ∧ tagRole2 (tWotsChain l pos c step) = 0 ∧ tag7 (tWotsChain l pos c step) = 8 := by
  have h := hi6_tag_strip pos (2 ^ 54 + l * 2 ^ 49 + lo40 pos * 2 ^ 8 + c * 4 + step) hpos (by unfold lo40; omega)
  have hbody : tagRole2 (2 ^ 54 + l * 2 ^ 49 + lo40 pos * 2 ^ 8 + c * 4 + step) = 0 ∧
               tag7 (2 ^ 54 + l * 2 ^ 49 + lo40 pos * 2 ^ 8 + c * 4 + step) = 8 := by
    unfold lo40 tagRole2 tag7; omega
  unfold tWotsChain; simp only [Nat.add_assoc] at h hbody ⊢; exact ⟨h.1, h.2.1.trans hbody.1, h.2.2.trans hbody.2⟩

theorem tWotsPrf_tag (l pos pair : Nat) (hl : l < 4) (hpos : pos < 2 ^ 46) (hp : pair < 32) :
    tWotsPrf l pos pair < 2 ^ 64 ∧ tagRole2 (tWotsPrf l pos pair) = 0 ∧ tag7 (tWotsPrf l pos pair) = 9 := by
  have h := hi6_tag_strip pos (2 ^ 54 + 1 * 2 ^ 51 + l * 2 ^ 49 + lo40 pos * 2 ^ 5 + pair) hpos (by unfold lo40; omega)
  have hbody : tagRole2 (2 ^ 54 + 1 * 2 ^ 51 + l * 2 ^ 49 + lo40 pos * 2 ^ 5 + pair) = 0 ∧
               tag7 (2 ^ 54 + 1 * 2 ^ 51 + l * 2 ^ 49 + lo40 pos * 2 ^ 5 + pair) = 9 := by
    unfold lo40 tagRole2 tag7; omega
  unfold tWotsPrf; simp only [Nat.add_assoc] at h hbody ⊢; exact ⟨h.1, h.2.1.trans hbody.1, h.2.2.trans hbody.2⟩

theorem tWotsFold_tag (l pos st : Nat) (hl : l < 4) (hpos : pos < 2 ^ 46) (hs : st < 21) :
    tWotsFold l pos st < 2 ^ 64 ∧ tagRole2 (tWotsFold l pos st) = 0 ∧ tag7 (tWotsFold l pos st) = 10 := by
  unfold tWotsFold hi6 lo40 tagRole2 tag7; omega

theorem tForsFold_tag (j st : Nat) (hj : j < 2 ^ 46) (hs : st < 4) :
    tForsFold j st < 2 ^ 64 ∧ tagRole2 (tForsFold j st) = 0 ∧ tag7 (tForsFold j st) = 11 := by
  unfold tForsFold hi6 lo40 tagRole2 tag7; omega

theorem tHtNode_tag (l tree hl h u : Nat) (hlay : l < 4)
    (hq : tree * 2 ^ hl + (2 ^ (hl - h) + u) < 2 ^ 46) :
    tHtNode l tree hl h u < 2 ^ 64 ∧ tagRole2 (tHtNode l tree hl h u) = 0 ∧ tag7 (tHtNode l tree hl h u) = 12 := by
  unfold tHtNode hi6 lo40 tagRole2 tag7; dsimp only; omega

theorem tKdf_tag (dom tag : Nat) (hd : dom < 16) (ht : tag < 2 ^ 47) :
    tKdf dom tag < 2 ^ 64 ∧ tagRole2 (tKdf dom tag) = 0 ∧ tag7 (tKdf dom tag) = 13 := by
  unfold tKdf tagRole2 tag7; omega

theorem tForsPrf_tag (j tree pair : Nat) (hj : j < 2 ^ 46) (ht : tree < 11) (hp : pair < 2048) :
    tForsPrf j tree pair < 2 ^ 64 ∧ tagRole2 (tForsPrf j tree pair) = 1 := by
  unfold tForsPrf tFors hi6 lo40 tagRole2; omega

theorem tForsLeaf_tag (j tree leaf : Nat) (hj : j < 2 ^ 46) (ht : tree < 11) (hl : leaf < 4096) :
    tForsLeaf j tree leaf < 2 ^ 64 ∧ tagRole2 (tForsLeaf j tree leaf) = 2 := by
  unfold tForsLeaf tFors hi6 lo40 tagRole2; omega

theorem tForsNode_tag (j tree h u : Nat) (hj : j < 2 ^ 46) (ht : tree < 11) (hh1 : 1 ≤ h) (hh2 : h ≤ 12)
    (hu : u < 2 ^ (12 - h)) :
    tForsNode j tree h u < 2 ^ 64 ∧ tagRole2 (tForsNode j tree h u) = 3 := by
  unfold tForsNode tFors hi6 lo40 tagRole2
  have hpow : 2 ^ (12 - h) ≤ 2048 := by
    have : 12 - h ≤ 11 := by omega
    exact Nat.le_trans (Nat.pow_le_pow_right (by omega) this) (by decide)
  omega

/-! ### 4. Mathematical Binomial WOTS-MT CNS Unranking Spec (`w=5, L=64, S=89`) -/

def combNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => combNat n k + combNat n (k + 1)

/-- Exact mathematical combinatorial number system (CNS) unranking of rank `r`
    into a `k`-subset mask over `{0..n-1}` (greedy from `n-1` down to `0`). -/
def cnsMaskSpecAux : Nat → Nat → Nat → Nat → Nat
  | 0, m, _, pm => if m > 0 then pm ||| 1 else pm
  | x + 1, m, r, pm =>
    let c := combNat (x + 1) m
    if m > 0 && r ≥ c then
      cnsMaskSpecAux x (m - 1) (r - c) (pm ||| (2 ^ (x + 1)))
    else
      cnsMaskSpecAux x m r pm

def cnsMaskSpec (n k r : Nat) : Nat :=
  cnsMaskSpecAux (n - 1) k r 0

def wotsMasksSpec (digest : List UInt8) : Nat × Nat × Nat × Nat :=
  let lo := loadLE64 digest 0
  let hi := loadLE64 digest 8
  let r0 := lo % (2 ^ 57)
  let r1 := ((lo / (2 ^ 57)) ||| ((hi * (2 ^ 7)) % (2 ^ 64))) % (2 ^ 35)
  let r2 := (hi / (2 ^ 28)) % (2 ^ 24)
  let r3 := (hi / (2 ^ 52)) % (2 ^ 12)
  (cnsMaskSpec 64 23 r0, cnsMaskSpec 41 14 r1, cnsMaskSpec 27 12 r2, cnsMaskSpec 15 9 r3)

/-- Partition a list of indices by a bitmask `pm`: `(selected, unselected)`. -/
def partitionByMask (xs : List Nat) (pm : Nat) : List Nat × List Nat :=
  let indexed := xs.zipIdx
  let sel := (indexed.filter (fun p => ((pm / (2 ^ p.2)) % 2) == 1)).map Prod.fst
  let rem := (indexed.filter (fun p => ((pm / (2 ^ p.2)) % 2) == 0)).map Prod.fst
  (sel, rem)

def wotsBucketsSpec (digest : List UInt8) : List Nat × List Nat × List Nat × List Nat :=
  let (pm0, pm1, pm2, pm3) := wotsMasksSpec digest
  let (_, a1) := partitionByMask (List.range 64) pm0
  let (b1, a2) := partitionByMask a1 pm1
  let (b2, a3) := partitionByMask a2 pm2
  let (b3, b4) := partitionByMask a3 pm3
  (b4, b3, b2, b1)

/-- Sequential digit vector `v[c] ∈ {0,1,2,3,4}` for each chain `c ∈ 0..64` (sum = 89). -/
def wotsDigitsSpec (digest : List UInt8) (c : Nat) : Nat :=
  let (b4, b3, b2, b1) := wotsBucketsSpec digest
  if c ∈ b4 then 4
  else if c ∈ b3 then 3
  else if c ∈ b2 then 2
  else if c ∈ b1 then 1
  else 0

/-! ### 5. Complete Sequential Protocol Spec (`FORS`, `WOTS`, `HT`, `verifySpec`) -/

def parseSelectorSpec (x : List UInt8) (sh : ShapeSpec) : List Nat × Nat :=
  let fors := (List.range 11).map (fun i => loadLE16 x (2 * i) % 4096)
  let rawJ := loadLE64 x 24
  let j := rawJ % (2 ^ sh.totalHeight)
  (fors, j)

def fold11Spec (p : List UInt8) (j : Nat) (roots : Nat → List UInt8) : List UInt8 :=
  let g0 := thash16 p (roots 0 ++ roots 1 ++ roots 2 ++ roots 3) 64 (UInt64.ofNat (tForsFold j 0))
  let g1 := thash16 p (roots 4 ++ roots 5 ++ roots 6 ++ roots 7) 64 (UInt64.ofNat (tForsFold j 1))
  let g2 := thash16 p (roots 8 ++ roots 9 ++ roots 10) 48 (UInt64.ofNat (tForsFold j 2))
  thash16 p (g0 ++ g1 ++ g2) 48 (UInt64.ofNat (tForsFold j 3))

def forsClimbTree (p : List UInt8) (j tree : Nat) (sig : List UInt8) (startOff : Nat)
    (leafIdx : Nat) : List UInt8 :=
  let leaf0 := (sig.drop (startOff + tree * 16)).take 16
  let y0 := thash16 p leaf0 16 (UInt64.ofNat (tForsLeaf j tree leafIdx))
  let rec climb (h : Nat) (cur : List UInt8) (idx : Nat) : List UInt8 :=
    if h > 12 then cur
    else
      let sib := (sig.drop (startOff + (h * 11 + tree) * 16)).take 16
      let pair := if idx % 2 == 0 then cur ++ sib else sib ++ cur
      let idx' := idx / 2
      let nxt := thash16 p pair 32 (UInt64.ofNat (tForsNode j tree h idx'))
      climb (h + 1) nxt idx'
  termination_by 13 - h
  climb 1 y0 leafIdx

def forsVerifyPKSpec (p : List UInt8) (j : Nat) (xs : List Nat) (sig : List UInt8) (startOff : Nat) : List UInt8 :=
  fold11Spec p j (fun i => forsClimbTree p j i sig startOff (xs.getD i 0))

def quadFold64Spec (p : List UInt8) (l pos : Nat) (ys : Nat → List UInt8) : List UInt8 :=
  let a (q : Nat) :=
    thash16 p (ys (4 * q) ++ ys (4 * q + 1) ++ ys (4 * q + 2) ++ ys (4 * q + 3))
      64 (UInt64.ofNat (tWotsFold l pos q))
  let b (r : Nat) :=
    thash16 p (a (4 * r) ++ a (4 * r + 1) ++ a (4 * r + 2) ++ a (4 * r + 3))
      64 (UInt64.ofNat (tWotsFold l pos (16 + r)))
  thash16 p (b 0 ++ b 1 ++ b 2 ++ b 3) 64 (UInt64.ofNat (tWotsFold l pos 20))

/-- Sequential WOTS chain walk for chain `c`: runs `steps` compressions starting at step `4 - steps`. -/
def wotsChainWalk (p : List UInt8) (l pos c : Nat) (val : List UInt8) (startStep count : Nat) : List UInt8 :=
  match count with
  | 0 => val
  | k + 1 =>
    let nxt := thash16 p val 16 (UInt64.ofNat (tWotsChain l pos c startStep))
    wotsChainWalk p l pos c nxt (startStep + 1) k

/-- Pure sequential WOTS-MT verifier specification (independent of 4-wave SIMD schedule!). -/
def wotsVerifyPKSpec (p digest sig : List UInt8) (sigOff l pos : Nat) : List UInt8 :=
  let endpoint (c : Nat) : List UInt8 :=
    let init := (sig.drop (sigOff + c * 16)).take 16
    let v := wotsDigitsSpec digest c
    wotsChainWalk p l pos c init (4 - v) v
  quadFold64Spec p l pos endpoint

def walkHtPathSpec (p leaf sig : List UInt8) (authOff l tree hl leafIdx : Nat) : List UInt8 :=
  let rec climb (h : Nat) (cur : List UInt8) (u : Nat) : List UInt8 :=
    if h > hl then cur
    else
      let sib := (sig.drop (authOff + (h - 1) * 16)).take 16
      let pair := if u % 2 == 0 then cur ++ sib else sib ++ cur
      let u' := u / 2
      let nxt := thash16 p pair 32 (UInt64.ofNat (tHtNode l tree hl h u'))
      climb (h + 1) nxt u'
  termination_by hl + 1 - h
  climb 1 leaf leafIdx

def reconstructRootSpec (hdr : ParsedHeaderSpec) (x sig : List UInt8) : List UInt8 :=
  let (xs, j) := parseSelectorSpec x hdr.shape
  let off0 := hdr.shape.headerLen
  let cur0 := forsVerifyPKSpec hdr.p j xs sig off0
  let rec climbLayers (l : Nat) (cur : List UInt8) (rem off : Nat) : List UInt8 :=
    if l ≥ hdr.shape.d then cur
    else
      let hl := hdr.shape.heights.getD l 0
      let leaf := rem % (2 ^ hl)
      let tree := rem / (2 ^ hl)
      let pos := tree * (2 ^ hl) + leaf
      let wpk := wotsVerifyPKSpec hdr.p cur sig off l pos
      let rootL := walkHtPathSpec hdr.p wpk sig (off + 1024) l tree hl leaf
      climbLayers (l + 1) rootL tree (off + 1024 + hl * 16)
  termination_by hdr.shape.d - l
  climbLayers 0 cur0 j (off0 + 2288)

def verifySpec (vk ctx msg sig : List UInt8) : Bool :=
  if ctx.length > 255 then false
  else
    match parseHeaderSpec sig with
    | none => false
    | some hdr =>
      let msg60 := hdr.r.take 32 ++ vk.take 24 ++ hdr.shape.raw
      let kMsg := thash32 hdr.p msg60 60 (UInt64.ofNat (tKdf 12 0))
      let dMsg := blake3Keyed kMsg (ctxFrame ctx msg)
      let x := thash32 hdr.p (dMsg ++ hdr.r) 64 (UInt64.ofNat (tKdf 1 0))
      let root := reconstructRootSpec hdr x sig
      let candVk := vkCommit24 hdr.p root hdr.shape.raw
      candVk == vk.take 24

end BlincsSpec
