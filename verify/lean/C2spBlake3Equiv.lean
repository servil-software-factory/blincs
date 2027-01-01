/-
  C2spBlake3Equiv.lean — Standard-axiom (`[propext, Classical.choice, Quot.sound]`) Lean 4.36.0
  mathematical equivalence proof linking `BlincsSpec`'s BLAKE3 specification (`blake3CompressCV`,
  `thash32`, `vkCommit24`, `blake3Keyed`) directly to the official upstream `c2sp.org/BLAKE3`
  Lean specification (`C2spBlake3.lean`, SHA-256 `ef233d05...`, verbatim from
  `servil-software-factory/BLAKE3`).
-/
import C2spBlake3
import BlincsSpec

set_option maxHeartbeats 1600000

namespace C2spBlake3Equiv

/-! ### 1. Word / Byte Codec & Quarter-Round Equivalence -/

private theorem vector_getD_eq {n : Nat} (v : Vector UInt32 n) (i : Fin n) :
    v.toList.getD i.val 0 = v[i] := by
  simp [List.getD_eq_getElem?_getD]

private theorem rotr32_16 (x : UInt32) : BlincsSpec.rotr32 x 16 = Blake3.rotr x 16 := rfl
private theorem rotr32_12 (x : UInt32) : BlincsSpec.rotr32 x 12 = Blake3.rotr x 12 := rfl
private theorem rotr32_8  (x : UInt32) : BlincsSpec.rotr32 x 8  = Blake3.rotr x 8  := rfl
private theorem rotr32_7  (x : UInt32) : BlincsSpec.rotr32 x 7  = Blake3.rotr x 7  := rfl

private theorem gAt_eq_G (v : Vector Blake3.Word 16) (a b c d : Fin 16) (x y : Blake3.Word)
    (hab : a.val ≠ b.val) (hac : a.val ≠ c.val) (had : a.val ≠ d.val)
    (hbc : b.val ≠ c.val) (hbd : b.val ≠ d.val) (hcd : c.val ≠ d.val) :
    (Blake3.G v a b c d x y).toList = BlincsSpec.gAt v.toList a.val b.val c.val d.val x y := by
  let sa1 := v[a] + v[b] + x
  let sd1 := Blake3.rotr (v[d] ^^^ sa1) 16
  let sc1 := v[c] + sd1
  let sb1 := Blake3.rotr (v[b] ^^^ sc1) 12
  let sa2 := sa1 + sb1 + y
  let sd2 := Blake3.rotr (sd1 ^^^ sa2) 8
  let sc2 := sc1 + sd2
  let sb2 := Blake3.rotr (sb1 ^^^ sc2) 7
  have hG : Blake3.G v a b c d x y = (((v.set a sa2).set b sb2).set c sc2).set d sd2 := by
    unfold Blake3.G; simp only [Id.run, pure]
    have get_self {n} (u : Vector Blake3.Word n) (i : Fin n) (w : Blake3.Word) :
        (u.set i w)[i] = w := by simp
    have get_ne {n} (u : Vector Blake3.Word n) (i j : Fin n) (w : Blake3.Word) (h : i.val ≠ j.val) :
        (u.set i w)[j] = u[j] := by simp [h]
    have h1a : (v.set a sa1)[a] = sa1 := get_self ..
    have h1d : (v.set a sa1)[d] = v[d] := get_ne _ a d _ had
    rw [h1a, h1d]
    have h2c : ((v.set a sa1).set d sd1)[c] = v[c] := by
      rw [get_ne _ d c _ hcd.symm, get_ne _ a c _ hac]
    have h2d : ((v.set a sa1).set d sd1)[d] = sd1 := get_self ..
    rw [h2c, h2d]
    have h3b : (((v.set a sa1).set d sd1).set c sc1)[b] = v[b] := by
      rw [get_ne _ c b _ hbc.symm, get_ne _ d b _ hbd.symm, get_ne _ a b _ hab]
    have h3c : (((v.set a sa1).set d sd1).set c sc1)[c] = sc1 := get_self ..
    rw [h3b, h3c]
    have h4a : ((((v.set a sa1).set d sd1).set c sc1).set b sb1)[a] = sa1 := by
      rw [get_ne _ b a _ hab.symm, get_ne _ c a _ hac.symm, get_ne _ d a _ had.symm, get_self]
    have h4b : ((((v.set a sa1).set d sd1).set c sc1).set b sb1)[b] = sb1 := get_self ..
    rw [h4a, h4b]
    have h5d : (((((v.set a sa1).set d sd1).set c sc1).set b sb1).set a sa2)[d] = sd1 := by
      rw [get_ne _ a d _ had, get_ne _ b d _ hbd, get_ne _ c d _ hcd, get_self]
    have h5a : (((((v.set a sa1).set d sd1).set c sc1).set b sb1).set a sa2)[a] = sa2 := get_self ..
    rw [h5d, h5a]
    have h6c : ((((((v.set a sa1).set d sd1).set c sc1).set b sb1).set a sa2).set d sd2)[c] = sc1 := by
      rw [get_ne _ d c _ hcd.symm, get_ne _ a c _ hac, get_ne _ b c _ hbc, get_self]
    have h6d : ((((((v.set a sa1).set d sd1).set c sc1).set b sb1).set a sa2).set d sd2)[d] = sd2 := get_self ..
    rw [h6c, h6d]
    have h7b : (((((((v.set a sa1).set d sd1).set c sc1).set b sb1).set a sa2).set d sd2).set c sc2)[b] = sb1 := by
      rw [get_ne _ c b _ hbc.symm, get_ne _ d b _ hbd.symm, get_ne _ a b _ hab, get_self]
    have h7c : (((((((v.set a sa1).set d sd1).set c sc1).set b sb1).set a sa2).set d sd2).set c sc2)[c] = sc2 := get_self ..
    rw [h7b, h7c]
    apply Vector.ext; intro i hi
    by_cases hia : i = a.val
    · subst hia; simp [hab.symm, hac.symm, had.symm]; rfl
    · by_cases hib : i = b.val
      · subst hib; simp [hbc.symm, hbd.symm]; rfl
      · by_cases hic : i = c.val
        · subst hic; simp [hbc, hcd.symm]; rfl
        · by_cases hid : i = d.val
          · subst hid; simp [hbd, hcd]; rfl
          · simp [Ne.symm hia, Ne.symm hib, Ne.symm hic, Ne.symm hid]
  rw [hG]
  unfold BlincsSpec.gAt
  rw [vector_getD_eq v a, vector_getD_eq v b, vector_getD_eq v c, vector_getD_eq v d]
  simp only [rotr32_16, rotr32_12, rotr32_8, rotr32_7, Vector.toList_set]
  rfl

private def c2spRound (v m : Vector Blake3.Word 16) : Vector Blake3.Word 16 :=
  let v := Blake3.G v 0 4 8 12 m[0] m[1]
  let v := Blake3.G v 1 5 9 13 m[2] m[3]
  let v := Blake3.G v 2 6 10 14 m[4] m[5]
  let v := Blake3.G v 3 7 11 15 m[6] m[7]
  let v := Blake3.G v 0 5 10 15 m[8] m[9]
  let v := Blake3.G v 1 6 11 12 m[10] m[11]
  let v := Blake3.G v 2 7 8 13 m[12] m[13]
  Blake3.G v 3 4 9 14 m[14] m[15]

private theorem c2spRound_eq_blake3Round (v m : Vector Blake3.Word 16) :
    (c2spRound v m).toList = BlincsSpec.blake3Round v.toList m.toList := by
  unfold c2spRound BlincsSpec.blake3Round
  have hm (i : Nat) (hi : i < 16) : m.toList.getD i 0 = m[i] := vector_getD_eq m ⟨i, hi⟩
  simp only [hm 0 (by decide), hm 1 (by decide), hm 2 (by decide), hm 3 (by decide),
    hm 4 (by decide), hm 5 (by decide), hm 6 (by decide), hm 7 (by decide),
    hm 8 (by decide), hm 9 (by decide), hm 10 (by decide), hm 11 (by decide),
    hm 12 (by decide), hm 13 (by decide), hm 14 (by decide), hm 15 (by decide)]
  rw [gAt_eq_G _ 3 4 9 14 _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      gAt_eq_G _ 2 7 8 13 _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      gAt_eq_G _ 1 6 11 12 _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      gAt_eq_G _ 0 5 10 15 _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      gAt_eq_G _ 3 7 11 15 _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      gAt_eq_G _ 2 6 10 14 _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      gAt_eq_G _ 1 5 9 13 _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      gAt_eq_G _ 0 4 8 12 _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  rfl

private theorem permuteWords_eq_PERMUTE (m : Vector Blake3.Word 16) :
    (Blake3.PERMUTE m).toList = BlincsSpec.permuteWords m.toList := by
  unfold Blake3.PERMUTE Blake3.PERMUTATION BlincsSpec.permuteWords BlincsSpec.msgPerm
  apply List.ext_getElem
  · simp
  · intro i hi1 _
    have hi16 : i < 16 := by simpa using hi1
    have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
        i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      (simp [Vector.getElem_toList, List.getD_eq_getElem?_getD]; try rfl)

private theorem compress_for7 (step : Vector Blake3.Word 16 → Vector Blake3.Word 16 → Vector Blake3.Word 16)
    (v m : Vector Blake3.Word 16) :
    (forIn [:7] (v, m) fun _ s => pure (ForInStep.yield (step s.1 s.2, Blake3.PERMUTE s.2)) : Id _).run.1 =
      step (step (step (step (step (step (step v m) (Blake3.PERMUTE m))
        (Blake3.PERMUTE (Blake3.PERMUTE m)))
        (Blake3.PERMUTE (Blake3.PERMUTE (Blake3.PERMUTE m))))
        (Blake3.PERMUTE (Blake3.PERMUTE (Blake3.PERMUTE (Blake3.PERMUTE m)))))
        (Blake3.PERMUTE (Blake3.PERMUTE (Blake3.PERMUTE (Blake3.PERMUTE (Blake3.PERMUTE m))))))
        (Blake3.PERMUTE (Blake3.PERMUTE (Blake3.PERMUTE (Blake3.PERMUTE (Blake3.PERMUTE (Blake3.PERMUTE m)))))) := by
  simp [ForIn.forIn]; rfl

private def ffStep (h : Vector Blake3.Word 8) (i : Fin 8) (s : Vector Blake3.Word 16) :
    Id (ForInStep (Vector Blake3.Word 16)) :=
  let s := s.set (Blake3.lo i) (s[Blake3.lo i] ^^^ s[Blake3.hi i])
  let s := s.set (Blake3.hi i) (s[Blake3.hi i] ^^^ h[i])
  pure (ForInStep.yield s)

private theorem compress_ff_loop (h : Vector Blake3.Word 8) :
    ∀ (l : List (Fin 8)) (_hl : l.Nodup) (v : Vector Blake3.Word 16) (j : Nat) (hj : j < 8),
      ((forIn l v (ffStep h) : Id _).run)[j]'(by omega) =
        if (⟨j, hj⟩ : Fin 8) ∈ l then v[j] ^^^ v[j + 8] else v[j] := by
  intro l
  induction l with
  | nil => intro _ v j hj; simp [ForIn.forIn, Id.run, pure]
  | cons a rest ih =>
    intro hl v j hj
    have hnd : a ∉ rest ∧ rest.Nodup := List.nodup_cons.mp hl
    let v' := (v.set (Blake3.lo a) (v[Blake3.lo a] ^^^ v[Blake3.hi a])).set
      (Blake3.hi a) (((v.set (Blake3.lo a) (v[Blake3.lo a] ^^^ v[Blake3.hi a]))[Blake3.hi a]) ^^^ h[a])
    have hcons : (forIn (a :: rest) v (ffStep h) : Id _).run = (forIn rest v' (ffStep h) : Id _).run := by
      simp only [ForIn.forIn, List.forIn'_cons, Id.run, Bind.bind, pure]; rfl
    rw [hcons, ih hnd.2 v' j hj]
    by_cases hja : (⟨j, hj⟩ : Fin 8) = a
    · subst hja
      have hnot : (⟨j, hj⟩ : Fin 8) ∉ rest := hnd.1
      simp only [hnot, ↓reduceIte, List.mem_cons, true_or]
      simp [v', Blake3.lo, Blake3.hi]
    · have hne : a.val ≠ j := fun h => hja (Fin.ext h.symm)
      have hne8 : a.val + 8 ≠ j := by omega
      have hmem : ((⟨j, hj⟩ : Fin 8) ∈ a :: rest) ↔ ((⟨j, hj⟩ : Fin 8) ∈ rest) := by
        simp [hja]
      simp only [hmem]
      have hv'j : v'[j] = v[j] := by simp [v', Blake3.lo, Blake3.hi, hne, hne8]
      have hv'j8 : v'[j + 8] = v[j + 8] := by
        have h1 : (Blake3.lo a).val ≠ j + 8 := by simp [Blake3.lo]; omega
        have h2 : (Blake3.hi a).val ≠ j + 8 := by simp [Blake3.hi]; omega
        simp only [v', Vector.getElem_set_ne _ _ h2, Vector.getElem_set_ne _ _ h1]
      rw [hv'j, hv'j8]

private theorem compress_ff (h : Vector Blake3.Word 8) (v : Vector Blake3.Word 16) :
    (Blake3.first8 (forIn (List.finRange 8) v (ffStep h) : Id _).run).toList =
    (List.range 8).map (fun i => v.toList.getD i 0 ^^^ v.toList.getD (i + 8) 0) := by
  unfold Blake3.first8
  apply List.ext_getElem
  · simp
  · intro i hi1 _
    have hi8 : i < 8 := by simpa using hi1
    simp only [Vector.getElem_toList, Vector.getElem_ofFn, List.getElem_map, List.getElem_range]
    change ((forIn (List.finRange 8) v (ffStep h) : Id _).run)[i]'(by omega) = _
    rw [compress_ff_loop h (List.finRange 8) (List.nodup_finRange 8) v i hi8]
    simp only [List.mem_finRange, ↓reduceIte]
    have h1 := vector_getD_eq v ⟨i, by omega⟩
    have h2 := vector_getD_eq v ⟨i + 8, by omega⟩
    rw [h1, h2]; rfl

private theorem init16 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : Blake3.Word) :
    ((((((((((((((((Vector.replicate 16 (0 : Blake3.Word)).set 0 a0 (by decide)).set 1 a1 (by decide)).set
      2 a2 (by decide)).set 3 a3 (by decide)).set 4 a4 (by decide)).set 5 a5 (by decide)).set
      6 a6 (by decide)).set 7 a7 (by decide)).set 8 a8 (by decide)).set 9 a9 (by decide)).set
      10 a10 (by decide)).set 11 a11 (by decide)).set 12 a12 (by decide)).set 13 a13 (by decide)).set
      14 a14 (by decide)).set 15 a15 (by decide) =
    #v[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15] := by
  apply Vector.ext; intro i hi
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

private theorem blake3_compress_first8_unroll (h : Vector Blake3.Word 8) (m : Vector Blake3.Word 16)
    (t : Blake3.Counter) (len flags : Blake3.Word) :
    let v0 : Vector Blake3.Word 16 :=
      #v[h[0], h[1], h[2], h[3], h[4], h[5], h[6], h[7],
         Blake3.IV[0], Blake3.IV[1], Blake3.IV[2], Blake3.IV[3],
         Blake3.low t, Blake3.high t, len, flags]
    let v1 := c2spRound v0 m; let m1 := Blake3.PERMUTE m
    let v2 := c2spRound v1 m1; let m2 := Blake3.PERMUTE m1
    let v3 := c2spRound v2 m2; let m3 := Blake3.PERMUTE m2
    let v4 := c2spRound v3 m3; let m4 := Blake3.PERMUTE m3
    let v5 := c2spRound v4 m4; let m5 := Blake3.PERMUTE m4
    let v6 := c2spRound v5 m5; let m6 := Blake3.PERMUTE m5
    let v7 := c2spRound v6 m6
    (Blake3.first8 (Blake3.BLAKE3_COMPRESS h m t len flags)).toList =
      (List.range 8).map (fun i => v7.toList.getD i 0 ^^^ v7.toList.getD (i + 8) 0) := by
  dsimp only
  unfold Blake3.BLAKE3_COMPRESS
  change (Blake3.first8 (forIn (List.finRange 8)
    (forIn [:7] (((((((((((((((((Vector.replicate 16 (0 : Blake3.Word)).set 0 h[0] (by decide)).set 1 h[1] (by decide)).set
      2 h[2] (by decide)).set 3 h[3] (by decide)).set 4 h[4] (by decide)).set 5 h[5] (by decide)).set
      6 h[6] (by decide)).set 7 h[7] (by decide)).set 8 Blake3.IV[0] (by decide)).set 9 Blake3.IV[1] (by decide)).set
      10 Blake3.IV[2] (by decide)).set 11 Blake3.IV[3] (by decide)).set 12 (Blake3.low t) (by decide)).set
      13 (Blake3.high t) (by decide)).set 14 len (by decide)).set 15 flags (by decide), m)
      fun _ s => pure (ForInStep.yield (c2spRound s.1 s.2, Blake3.PERMUTE s.2)) : Id _).run.1
    (ffStep h) : Id _).run).toList = _
  rw [init16, compress_for7, compress_ff]

/-! ### 2. Main Compression Equivalence Theorem (`blake3CompressCV_eq_c2sp`) -/

private theorem byteArray_get!_eq_getD (b : ByteArray) (k : Nat) :
    b.get! k = b.data.toList.getD k 0 := by
  have hba : b.data = b.data.toList.toArray := (@Array.toArray_toList _ b.data).symm
  rw [ByteArray.get!, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
      List.getD_eq_getElem?_getD, hba, List.getElem?_toArray]
  rfl

private theorem wordsLE_eq_bytesToWords (b : ByteArray) (n : Nat) :
    (Blake3.wordsLE b 0 n).toList = BlincsSpec.bytesToWords b.data.toList n := by
  unfold Blake3.wordsLE BlincsSpec.bytesToWords BlincsSpec.loadLE32
  apply List.ext_getElem
  · simp
  · intro i hi1 _
    simp only [Vector.getElem_toList, Vector.getElem_ofFn, List.getElem_map, List.getElem_range,
      Nat.zero_add, byteArray_get!_eq_getD]
    have h0 : (8 * 0 : Nat).toUInt32 = 0 := rfl
    have h1 : (8 * 1 : Nat).toUInt32 = 8 := rfl
    have h2 : (8 * 2 : Nat).toUInt32 = 16 := rfl
    have h3 : (8 * 3 : Nat).toUInt32 = 24 := rfl
    simp only [h0, h1, h2, h3, UInt32.shiftLeft_zero, Nat.add_zero]

private theorem bytesToWords_padBlock64 (bs : List UInt8) (hlen : bs.length ≤ 64) :
    BlincsSpec.bytesToWords (BlincsSpec.padBlock64 bs) 16 = BlincsSpec.bytesToWords bs 16 := by
  unfold BlincsSpec.bytesToWords BlincsSpec.loadLE32 BlincsSpec.padBlock64
  rw [List.take_of_length_le hlen]
  apply List.ext_getElem
  · simp
  · intro i hi1 _
    simp only [List.getElem_map, List.getElem_range]
    have hget : ∀ k, (bs ++ List.replicate (64 - bs.length) 0).getD k 0 = bs.getD k 0 := by
      intro k
      by_cases hk : k < bs.length
      · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]
      · have hge : bs.length ≤ k := Nat.le_of_not_lt hk
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge,
            List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
        by_cases hk2 : k - bs.length < 64 - bs.length
        · simp [hk2]
        · simp [hk2]
    rw [hget (4 * i), hget (4 * i + 1), hget (4 * i + 2), hget (4 * i + 3)]

/-- **Core Compression Equivalence Theorem:** `BlincsSpec.blake3CompressCV` agrees identically
    with the first 8 words of upstream `c2sp.org/BLAKE3`'s `Blake3.BLAKE3_COMPRESS`. -/
theorem blake3CompressCV_eq_c2sp (h : Vector Blake3.Word 8) (b : ByteArray) (hb : b.data.size ≤ 64)
    (len : UInt32) (ctr : UInt64) (flags : UInt32) :
    BlincsSpec.blake3CompressCV h.toList (BlincsSpec.padBlock64 b.data.toList) len ctr flags =
      (Blake3.first8 (Blake3.BLAKE3_COMPRESS h (Blake3.wordsLE b 0 16) ctr len flags)).toList := by
  rw [blake3_compress_first8_unroll]
  unfold BlincsSpec.blake3CompressCV
  have hm0 : BlincsSpec.bytesToWords (BlincsSpec.padBlock64 b.data.toList) 16 =
      (Blake3.wordsLE b 0 16).toList := by
    rw [bytesToWords_padBlock64 _ (by simpa using hb), wordsLE_eq_bytesToWords]
  have hs0 : (List.range 8).map (fun i => h.toList.getD i 0) ++
      [BlincsSpec.IV.getD 0 0, BlincsSpec.IV.getD 1 0, BlincsSpec.IV.getD 2 0, BlincsSpec.IV.getD 3 0,
       ctr.toUInt32, (ctr >>> 32).toUInt32, len, flags] =
      (#v[h[0], h[1], h[2], h[3], h[4], h[5], h[6], h[7],
          Blake3.IV[0], Blake3.IV[1], Blake3.IV[2], Blake3.IV[3],
          Blake3.low ctr, Blake3.high ctr, len, flags] : Vector Blake3.Word 16).toList := by
    apply List.ext_getElem
    · simp
    · intro i hi1 _
      have hi16 : i < 16 := by simpa using hi1
      have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
          i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals simp [BlincsSpec.IV, Blake3.IV, Blake3.low, Blake3.high, List.getD_eq_getElem?_getD]
  dsimp only
  rw [hm0, hs0]
  rw [← c2spRound_eq_blake3Round, ← permuteWords_eq_PERMUTE,
      ← c2spRound_eq_blake3Round, ← permuteWords_eq_PERMUTE,
      ← c2spRound_eq_blake3Round, ← permuteWords_eq_PERMUTE,
      ← c2spRound_eq_blake3Round, ← permuteWords_eq_PERMUTE,
      ← c2spRound_eq_blake3Round, ← permuteWords_eq_PERMUTE,
      ← c2spRound_eq_blake3Round, ← permuteWords_eq_PERMUTE,
      ← c2spRound_eq_blake3Round]

/-- **Single-Block Keyed `thash32` Equivalence Theorem:** `BlincsSpec.thash32` agrees identically
    with upstream `c2sp.org/BLAKE3`'s keyed single-block root compression (`flags = 27`). -/
theorem thash32_eq_c2sp (key inp : List UInt8) (hinp : inp.length ≤ 64) (ctr : UInt64) :
    BlincsSpec.thash32 key inp (UInt32.ofNat inp.length) ctr =
      (Blake3.bytesLE (Blake3.first8 (Blake3.BLAKE3_COMPRESS
        (Blake3.wordsLE ⟨key.toArray⟩ 0 8) (Blake3.wordsLE ⟨inp.toArray⟩ 0 16)
        ctr (UInt32.ofNat inp.length)
        (Blake3.KEYED_HASH ||| Blake3.CHUNK_START ||| Blake3.CHUNK_END ||| Blake3.ROOT))).toList).data.toList := by
  unfold BlincsSpec.thash32
  have hfl : (Blake3.KEYED_HASH ||| Blake3.CHUNK_START ||| Blake3.CHUNK_END ||| Blake3.ROOT) = 27 := by decide
  rw [hfl]
  have hk : BlincsSpec.bytesToWords key 8 = (Blake3.wordsLE ⟨key.toArray⟩ 0 8).toList := by
    rw [wordsLE_eq_bytesToWords]
  have hinp_arr : (⟨inp.toArray⟩ : ByteArray).data.toList = inp := by simp
  have hcomp := blake3CompressCV_eq_c2sp (Blake3.wordsLE ⟨key.toArray⟩ 0 8) ⟨inp.toArray⟩
    (by simpa using hinp) (UInt32.ofNat inp.length) ctr 27
  rw [hinp_arr] at hcomp
  rw [hk, hcomp]
  have hwb (ws : List UInt32) : BlincsSpec.wordsToBytes ws = (Blake3.bytesLE ws).data.toList := by
    unfold BlincsSpec.wordsToBytes Blake3.bytesLE; rfl
  exact hwb _

/-! ### 3. Full Arbitrary-Length Chunk & Merkle-Tree Equivalence (`vkCommit24` & `blake3Keyed`) -/

private theorem wordsToBytes_eq_bytesLE (ws : List UInt32) :
    BlincsSpec.wordsToBytes ws = (Blake3.bytesLE ws).data.toList := rfl

private theorem output32_eq_first8 (n : Blake3.Node) :
    (Blake3.output n 32).data.toList =
      BlincsSpec.wordsToBytes (Blake3.first8
        (Blake3.BLAKE3_COMPRESS n.h n.m 0 n.len (n.flags ||| Blake3.ROOT))).toList := by
  have hbytes (v : Vector Blake3.Word 16) :
      ((Blake3.bytesLE v.toList).extract 0 32).data.toList =
        BlincsSpec.wordsToBytes (Blake3.first8 v).toList := by
    have hex : ((Blake3.bytesLE v.toList).extract 0 32).data.toList =
        (Blake3.bytesLE v.toList).data.toList.take 32 := by
      simp [ByteArray.extract, ByteArray.copySlice]
    rw [hex, ← wordsToBytes_eq_bytesLE]
    have hv_split : v.toList = (Blake3.first8 v).toList ++ v.toList.drop 8 := by
      apply List.ext_getElem
      · simp [Blake3.first8]
      · intro i hi1 _
        have hi16 : i < 16 := by simpa using hi1
        by_cases h8 : i < 8
        · rw [List.getElem_append_left (by simp [Blake3.first8]; exact h8)]
          simp [Blake3.first8, Blake3.lo]
        · rw [List.getElem_append_right (by simp [Blake3.first8]; omega)]
          simp [Blake3.first8, Nat.add_sub_cancel' (by omega : 8 ≤ i)]
    have hwlen : (BlincsSpec.wordsToBytes (Blake3.first8 v).toList).length = 32 := by
      have h4 : ∀ ws : List UInt32, (BlincsSpec.wordsToBytes ws).length = 4 * ws.length := by
        intro ws; induction ws with
        | nil => rfl
        | cons w r ih =>
          unfold BlincsSpec.wordsToBytes at ih ⊢
          rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
          have : (BlincsSpec.storeLE32 w).length = 4 := rfl; omega
      rw [h4, Vector.length_toList]
    rw [hv_split]
    have hfl_len : (List.flatMap BlincsSpec.storeLE32 (Blake3.first8 v).toList).length = 32 := hwlen
    simp only [BlincsSpec.wordsToBytes, List.flatMap_append]
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  unfold Blake3.output
  simp only [show (32 + 63) / 64 = 1 by decide, List.range_succ, List.range_zero, List.nil_append,
    List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
  exact hbytes _

/-- **`vkCommit24` Equivalence Theorem:** `BlincsSpec.vkCommit24` agrees identically with the
    first 24 bytes of upstream `c2sp.org/BLAKE3`'s unkeyed `Blake3.hash` on the 64-byte block
    `BLINCS-VK-v1 || P || root || shape4`. -/
theorem vkCommit24_eq_c2sp_hash (p root s4 : List UInt8)
    (hp : p.length = 32) (hroot : root.length = 16) (hs4 : s4.length = 4) :
    BlincsSpec.vkCommit24 p root s4 =
      ((Blake3.hash ⟨(BlincsSpec.vkDomainBytes ++ p ++ root ++ s4).toArray⟩ 32).data.toList).take 24 := by
  let blk := BlincsSpec.vkDomainBytes ++ p ++ root ++ s4
  have hblk_len : blk.length = 64 := by simp [blk, BlincsSpec.vkDomainBytes, hp, hroot, hs4]
  have hba_size : (⟨blk.toArray⟩ : ByteArray).data.size = 64 := by simpa using hblk_len
  unfold BlincsSpec.vkCommit24
  rw [List.take_of_length_le (by omega : p.length ≤ 32),
      List.take_of_length_le (by omega : root.length ≤ 16),
      List.take_of_length_le (by omega : s4.length ≤ 4)]
  have hiv : BlincsSpec.IV = Blake3.IV.toList := rfl
  have hpad : blk = BlincsSpec.padBlock64 (⟨blk.toArray⟩ : ByteArray).data.toList := by
    unfold BlincsSpec.padBlock64
    have h1 : (⟨blk.toArray⟩ : ByteArray).data.toList = blk := by simp
    rw [h1, List.take_of_length_le (by omega), hblk_len, Nat.sub_self, List.replicate_zero, List.append_nil]
  have hcomp := blake3CompressCV_eq_c2sp Blake3.IV ⟨blk.toArray⟩ (by omega) 64 0 11
  rw [← hiv, ← hpad] at hcomp
  dsimp only
  rw [hcomp]
  unfold Blake3.hash Blake3.blake3
  have hcnt : max 1 (((⟨blk.toArray⟩ : ByteArray).size + 1023) / 1024) = 1 := by
    change max 1 ((blk.toArray.size + 1023) / 1024) = 1
    have : blk.toArray.size = 64 := by simpa using hblk_len
    rw [this]; decide
  have hex : (⟨blk.toArray⟩ : ByteArray).extract 0 1024 = ⟨blk.toArray⟩ := by
    apply ByteArray.ext
    simp [ByteArray.extract, ByteArray.copySlice, hblk_len]
    exact List.take_of_length_le (by omega)
  have hnode : Blake3.chunkNode Blake3.IV 0 ⟨blk.toArray⟩ 0 =
      { h := Blake3.IV, m := Blake3.wordsLE ⟨blk.toArray⟩ 0 16, t := 0, len := 64,
        flags := (0 : Blake3.Word) ||| Blake3.CHUNK_START ||| Blake3.CHUNK_END } := by
    unfold Blake3.chunkNode Blake3.blockCount
    have hsz : (⟨blk.toArray⟩ : ByteArray).size = 64 := hba_size
    simp only [hsz, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
      Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, pure_bind]
    rfl
  have htree : Blake3.tree Blake3.IV 0
      ((Array.range (max 1 (((⟨blk.toArray⟩ : ByteArray).size + 1023) / 1024))).map fun i =>
        Blake3.chunkNode Blake3.IV 0 ((⟨blk.toArray⟩ : ByteArray).extract (1024 * i) (1024 * (i + 1))) i) =
      { h := Blake3.IV, m := Blake3.wordsLE ⟨blk.toArray⟩ 0 16, t := 0, len := 64,
        flags := (0 : Blake3.Word) ||| Blake3.CHUNK_START ||| Blake3.CHUNK_END } := by
    rw [hcnt]
    unfold Blake3.tree Blake3.tree.go
    have hsz1 : ((Array.range 1).map fun i =>
        Blake3.chunkNode Blake3.IV 0 ((⟨blk.toArray⟩ : ByteArray).extract (1024 * i) (1024 * (i + 1))) i).size = 1 := by
      simp
    rw [hsz1]
    simp only [Nat.le_refl, ↓reduceDIte]
    have h0 : ((Array.range 1).map fun i =>
        Blake3.chunkNode Blake3.IV 0 ((⟨blk.toArray⟩ : ByteArray).extract (1024 * i) (1024 * (i + 1))) i)[0]! =
        Blake3.chunkNode Blake3.IV 0 ((⟨blk.toArray⟩ : ByteArray).extract 0 1024) 0 := by
      simp [Array.range]
    rw [h0, hex, hnode]
  dsimp only
  change (BlincsSpec.wordsToBytes _).take 24 =
    (Blake3.output (Blake3.tree Blake3.IV 0
      ((Array.range (max 1 (((⟨blk.toArray⟩ : ByteArray).size + 1023) / 1024))).map fun i =>
        Blake3.chunkNode Blake3.IV 0 ((⟨blk.toArray⟩ : ByteArray).extract (1024 * i) (1024 * (i + 1))) i)) 32).data.toList.take 24
  rw [htree, output32_eq_first8]
  have hfl : ((0 : Blake3.Word) ||| Blake3.CHUNK_START ||| Blake3.CHUNK_END ||| Blake3.ROOT) = 11 := by decide
  rw [hfl]

private theorem largestPow2LtAux_pow2 (n k : Nat) (h1 : 1 ≤ 2 ^ k) (hlt : 2 ^ k < n) :
    ∃ m, BlincsSpec.largestPow2LtAux n (2 ^ k) h1 = 2 ^ m ∧ 2 ^ m < n ∧ n ≤ 2 ^ (m + 1) := by
  unfold BlincsSpec.largestPow2LtAux
  split
  · next h2 =>
    have hpow : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have hlt' : 2 ^ (k + 1) < n := by omega
    simpa only [hpow] using largestPow2LtAux_pow2 n (k + 1) (Nat.two_pow_pos _) hlt'
  · next h2 =>
    exact ⟨k, rfl, hlt, by rw [Nat.pow_succ]; omega⟩
termination_by n - 2 ^ k
decreasing_by
  have _hpos : 0 < 2 ^ k := Nat.two_pow_pos k; omega

/-- **Split Geometry Equivalence Theorem:** `BlincsSpec.largestPow2Lt` agrees identically
    with upstream `c2sp.org/BLAKE3`'s `Blake3.leftCount` for every multi-chunk tree `n ≥ 2`. -/
theorem largestPow2Lt_eq_leftCount (n : Nat) (hn : 2 ≤ n) :
    BlincsSpec.largestPow2Lt n = Blake3.leftCount n := by
  unfold BlincsSpec.largestPow2Lt
  simp only [show ¬ n ≤ 1 by omega, ↓reduceIte]
  obtain ⟨m, hm_eq, hm_lt, hm_ge⟩ := largestPow2LtAux_pow2 n 0 (by decide) (by omega)
  rw [hm_eq]
  have lo : m ≤ (n - 1).log2 := (Nat.le_log2 (by omega)).2 (by omega)
  have hi : (n - 1).log2 < m + 1 := (Nat.log2_lt (by omega)).2 (by omega)
  unfold Blake3.leftCount
  rw [show (n - 1).log2 = m by omega]

private theorem storeLE32_loadLE32_roundtrip (w : UInt32) :
    BlincsSpec.loadLE32 (BlincsSpec.storeLE32 w) 0 = w := by
  unfold BlincsSpec.loadLE32 BlincsSpec.storeLE32
  simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt32.toBitVec_toUInt8,
    UInt8.toBitVec_toUInt32, UInt32.toBitVec_shiftRight]
  have hc : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) := by omega
  rcases hc with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    simp (disch := omega) [decide_eq_true, decide_eq_false]

private theorem wordsLE_wordsToBytes_append (l r : Vector Blake3.Word 8) :
    Blake3.wordsLE ⟨(BlincsSpec.wordsToBytes l.toList ++ BlincsSpec.wordsToBytes r.toList).toArray⟩ 0 16 =
      l ++ r := by
  have hlen (v : Vector Blake3.Word 8) : (BlincsSpec.wordsToBytes v.toList).length = 32 := by
    have h4 : ∀ ws : List UInt32, (BlincsSpec.wordsToBytes ws).length = 4 * ws.length := by
      intro ws; induction ws with
      | nil => rfl
      | cons w rest ih =>
        unfold BlincsSpec.wordsToBytes at ih ⊢
        rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
        have : (BlincsSpec.storeLE32 w).length = 4 := rfl; omega
    rw [h4, Vector.length_toList]
  have hget_wb (v : Vector Blake3.Word 8) (j : Nat) (hj : j < 8) (k : Nat) (hk : k < 4) :
      (BlincsSpec.wordsToBytes v.toList).getD (4 * j + k) 0 = (BlincsSpec.storeLE32 v[j]).getD k 0 := by
    have hgen : ∀ (ws : List UInt32) (idx : Nat) (hidx : idx < ws.length),
        (BlincsSpec.wordsToBytes ws).getD (4 * idx + k) 0 = (BlincsSpec.storeLE32 ws[idx]).getD k 0 := by
      intro ws; induction ws with
      | nil => intro _ hidx; simp at hidx
      | cons w rest ih =>
        intro idx hidx
        cases idx with
        | zero =>
          unfold BlincsSpec.wordsToBytes
          rw [List.flatMap_cons, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by have : (BlincsSpec.storeLE32 w).length = 4 := rfl; omega)]
          simp
        | succ idx' =>
          unfold BlincsSpec.wordsToBytes at ih ⊢
          have h4 : (BlincsSpec.storeLE32 w).length = 4 := rfl
          rw [List.flatMap_cons, List.getD_eq_getElem?_getD,
              List.getElem?_append_right (by omega)]
          rw [show 4 * (idx' + 1) + k - (BlincsSpec.storeLE32 w).length = 4 * idx' + k by omega]
          simpa [List.getD_eq_getElem?_getD] using ih idx' (by simpa using hidx)
    have hget := hgen v.toList j (by simp [hj])
    rwa [Vector.getElem_toList] at hget
  apply Vector.ext; intro i hi
  have hword : (Blake3.wordsLE ⟨(BlincsSpec.wordsToBytes l.toList ++ BlincsSpec.wordsToBytes r.toList).toArray⟩ 0 16)[i] =
      BlincsSpec.loadLE32 (BlincsSpec.wordsToBytes l.toList ++ BlincsSpec.wordsToBytes r.toList) (4 * i) := by
    have heq := wordsLE_eq_bytesToWords
      ⟨(BlincsSpec.wordsToBytes l.toList ++ BlincsSpec.wordsToBytes r.toList).toArray⟩ 16
    have hget := congrArg (fun xs => xs.getD i 0) heq
    rw [vector_getD_eq _ ⟨i, hi⟩] at hget
    simpa [BlincsSpec.bytesToWords, List.getD_eq_getElem?_getD, hi] using hget
  rw [hword]
  by_cases h8 : i < 8
  · have hblk : BlincsSpec.loadLE32 (BlincsSpec.wordsToBytes l.toList ++ BlincsSpec.wordsToBytes r.toList) (4 * i) =
        BlincsSpec.loadLE32 (BlincsSpec.storeLE32 l[i]) 0 := by
      unfold BlincsSpec.loadLE32
      have hbyte (k : Nat) (hk : k < 4) :
          (BlincsSpec.wordsToBytes l.toList ++ BlincsSpec.wordsToBytes r.toList).getD (4 * i + k) 0 =
          (BlincsSpec.storeLE32 l[i]).getD k 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hlen]; omega),
            ← List.getD_eq_getElem?_getD, hget_wb l i h8 k hk]
      have h0 := hbyte 0 (by decide); simp only [Nat.add_zero] at h0
      rw [h0, hbyte 1 (by decide), hbyte 2 (by decide), hbyte 3 (by decide)]
    rw [hblk, storeLE32_loadLE32_roundtrip]
    exact (Vector.getElem_append_left h8).symm
  · have hblk : BlincsSpec.loadLE32 (BlincsSpec.wordsToBytes l.toList ++ BlincsSpec.wordsToBytes r.toList) (4 * i) =
        BlincsSpec.loadLE32 (BlincsSpec.storeLE32 r[i - 8]) 0 := by
      unfold BlincsSpec.loadLE32
      have hbyte (k : Nat) (hk : k < 4) :
          (BlincsSpec.wordsToBytes l.toList ++ BlincsSpec.wordsToBytes r.toList).getD (4 * i + k) 0 =
          (BlincsSpec.storeLE32 r[i - 8]).getD k 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen]; omega),
            hlen, show 4 * i + k - 32 = 4 * (i - 8) + k by omega,
            ← List.getD_eq_getElem?_getD, hget_wb r (i - 8) (by omega) k hk]
      have h0 := hbyte 0 (by decide); simp only [Nat.add_zero] at h0
      rw [h0, hbyte 1 (by decide), hbyte 2 (by decide), hbyte 3 (by decide)]
    rw [hblk, storeLE32_loadLE32_roundtrip]
    exact (Vector.getElem_append_right hi (by omega : 8 ≤ i)).symm

private theorem blake3ParentCV_eq_parentNode (kw l r : Vector Blake3.Word 8) (mode : Blake3.Word) :
    BlincsSpec.blake3ParentCV kw.toList (BlincsSpec.wordsToBytes l.toList) (BlincsSpec.wordsToBytes r.toList) mode 0 =
      BlincsSpec.wordsToBytes (Blake3.parentNode kw mode l r).cv.toList ∧
    BlincsSpec.blake3ParentCV kw.toList (BlincsSpec.wordsToBytes l.toList) (BlincsSpec.wordsToBytes r.toList) mode BlincsSpec.flagRoot =
      (Blake3.output (Blake3.parentNode kw mode l r) 32).data.toList := by
  have hlen (v : Vector Blake3.Word 8) : (BlincsSpec.wordsToBytes v.toList).length = 32 := by
    have h4 : ∀ ws : List UInt32, (BlincsSpec.wordsToBytes ws).length = 4 * ws.length := by
      intro ws; induction ws with
      | nil => rfl
      | cons w rest ih =>
        unfold BlincsSpec.wordsToBytes at ih ⊢
        rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
        have : (BlincsSpec.storeLE32 w).length = 4 := rfl; omega
    rw [h4, Vector.length_toList]
  let blk := BlincsSpec.wordsToBytes l.toList ++ BlincsSpec.wordsToBytes r.toList
  have hblk_len : blk.length = 64 := by simp [blk, hlen]
  have hpad : blk = BlincsSpec.padBlock64 (⟨blk.toArray⟩ : ByteArray).data.toList := by
    unfold BlincsSpec.padBlock64
    have h1 : (⟨blk.toArray⟩ : ByteArray).data.toList = blk := by simp
    rw [h1, List.take_of_length_le (by omega), hblk_len, Nat.sub_self, List.replicate_zero, List.append_nil]
  have ht1 : (BlincsSpec.wordsToBytes l.toList).take 32 = BlincsSpec.wordsToBytes l.toList :=
    List.take_of_length_le (by rw [hlen]; exact Nat.le_refl 32)
  have ht2 : (BlincsSpec.wordsToBytes r.toList).take 32 = BlincsSpec.wordsToBytes r.toList :=
    List.take_of_length_le (by rw [hlen]; exact Nat.le_refl 32)
  have hfl0 : mode ||| BlincsSpec.flagParent ||| 0 = mode ||| Blake3.PARENT := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BlincsSpec.flagParent, Blake3.PARENT]
  have hflr : mode ||| BlincsSpec.flagParent ||| BlincsSpec.flagRoot = mode ||| Blake3.PARENT ||| Blake3.ROOT := rfl
  constructor
  · unfold BlincsSpec.blake3ParentCV Blake3.Node.cv Blake3.parentNode
    rw [ht1, ht2, hfl0]
    have hcomp := blake3CompressCV_eq_c2sp kw ⟨blk.toArray⟩ (by rw [List.size_toArray]; omega) 64 0 (mode ||| Blake3.PARENT)
    rw [← hpad, wordsLE_wordsToBytes_append] at hcomp
    rw [hcomp]
  · unfold BlincsSpec.blake3ParentCV
    rw [ht1, ht2, hflr, output32_eq_first8]
    unfold Blake3.parentNode
    have hcomp := blake3CompressCV_eq_c2sp kw ⟨blk.toArray⟩ (by rw [List.size_toArray]; omega) 64 0 (mode ||| Blake3.PARENT ||| Blake3.ROOT)
    rw [← hpad, wordsLE_wordsToBytes_append] at hcomp
    rw [hcomp]

private theorem wordsLE_drop_eq (xs : List UInt8) (off : Nat) :
    Blake3.wordsLE ⟨xs.toArray⟩ off 16 = Blake3.wordsLE ⟨(xs.drop off).toArray⟩ 0 16 := by
  apply Vector.ext; intro j _
  simp only [Blake3.wordsLE, Vector.getElem_ofFn, Nat.zero_add, byteArray_get!_eq_getD]
  have hg (k : Nat) : (⟨xs.toArray⟩ : ByteArray).data.toList.getD (off + 4 * j + k) 0 =
      (⟨(xs.drop off).toArray⟩ : ByteArray).data.toList.getD (4 * j + k) 0 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
    congr 2; omega
  rw [hg 0, hg 1, hg 2, hg 3]

private theorem wordsLE_take64_eq (xs : List UInt8) :
    Blake3.wordsLE ⟨xs.toArray⟩ 0 16 = Blake3.wordsLE ⟨(xs.take 64).toArray⟩ 0 16 := by
  apply Vector.ext; intro j hj
  simp only [Blake3.wordsLE, Vector.getElem_ofFn, Nat.zero_add, byteArray_get!_eq_getD]
  have hg (k : Nat) (hk : k < 4) : (⟨xs.toArray⟩ : ByteArray).data.toList.getD (4 * j + k) 0 =
      (⟨(xs.take 64).toArray⟩ : ByteArray).data.toList.getD (4 * j + k) 0 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : 4 * j + k < 64)]
  rw [hg 0 (by decide), hg 1 (by decide), hg 2 (by decide), hg 3 (by decide)]

private theorem blake3ChunkBlocks_gen (chunk : List UInt8) (ctr : Nat) (mode endExtra : Blake3.Word)
    (start : Nat) (cv : Vector Blake3.Word 8) (rem : List UInt8)
    (hrem : rem = chunk.drop (64 * start))
    (hvalid : start = 0 ∨ 64 * start < chunk.length) :
    let blocks := Blake3.blockCount chunk.length
    let last := blocks - 1
    let hLast := (List.range' start (last - start)).foldl
      (fun h j => Blake3.first8 (Blake3.BLAKE3_COMPRESS h
        (Blake3.wordsLE ⟨chunk.toArray⟩ (64 * j) 16) ctr.toUInt64 64
        (mode ||| (if j = 0 then Blake3.CHUNK_START else 0) |||
          (if j + 1 = blocks then Blake3.CHUNK_END else 0)))) cv
    BlincsSpec.blake3ChunkBlocks cv.toList rem ctr.toUInt64 mode endExtra (decide (start = 0)) =
      (Blake3.first8 (Blake3.BLAKE3_COMPRESS hLast
        (Blake3.wordsLE ⟨chunk.toArray⟩ (64 * last) 16) ctr.toUInt64
        (chunk.length - 64 * last).toUInt32
        (mode ||| (if last = 0 then Blake3.CHUNK_START else 0) ||| Blake3.CHUNK_END ||| endExtra))).toList := by
  dsimp only
  unfold BlincsSpec.blake3ChunkBlocks
  by_cases hle : rem.length ≤ 64
  · simp only [hle, ↓reduceIte]
    have hrem_len : rem.length = chunk.length - 64 * start := by rw [hrem, List.length_drop]
    have hlast_eq : Blake3.blockCount chunk.length - 1 = start := by
      unfold Blake3.blockCount; rcases hvalid with rfl | hlt <;> omega
    rw [hlast_eq, Nat.sub_self, List.range'_zero, List.foldl_nil, hrem_len]
    have hfl_eq : (mode ||| (if decide (start = 0) = true then BlincsSpec.flagChunkStart else 0) |||
          BlincsSpec.flagChunkEnd ||| endExtra) =
        (mode ||| (if start = 0 then Blake3.CHUNK_START else 0) ||| Blake3.CHUNK_END ||| endExtra) := by
      by_cases hs0 : start = 0 <;> simp [hs0, BlincsSpec.flagChunkStart, BlincsSpec.flagChunkEnd,
        Blake3.CHUNK_START, Blake3.CHUNK_END]
    rw [hfl_eq]
    have hcomp := blake3CompressCV_eq_c2sp cv ⟨rem.toArray⟩ (by rw [List.size_toArray]; exact hle)
      (UInt32.ofNat (chunk.length - 64 * start)) ctr.toUInt64
      (mode ||| (if start = 0 then Blake3.CHUNK_START else 0) ||| Blake3.CHUNK_END ||| endExtra)
    have hrem_arr : (⟨rem.toArray⟩ : ByteArray).data.toList = rem := by simp
    rw [hrem_arr] at hcomp
    rw [hcomp, hrem, ← wordsLE_drop_eq chunk (64 * start)]
  · simp only [hle, ↓reduceIte]
    have hrem_len : rem.length = chunk.length - 64 * start := by rw [hrem, List.length_drop]
    have hlt_last : start < Blake3.blockCount chunk.length - 1 := by
      unfold Blake3.blockCount; omega
    have hne_blk : ¬ (start + 1 = Blake3.blockCount chunk.length) := by omega
    have hfl_step : (mode ||| (if decide (start = 0) = true then BlincsSpec.flagChunkStart else 0)) =
        (mode ||| (if start = 0 then Blake3.CHUNK_START else 0) |||
          (if start + 1 = Blake3.blockCount chunk.length then Blake3.CHUNK_END else 0)) := by
      simp only [hne_blk, ↓reduceIte, UInt32.or_zero]
      by_cases hs0 : start = 0 <;> simp [hs0, BlincsSpec.flagChunkStart, Blake3.CHUNK_START]
    have hpad64 : rem.take 64 = BlincsSpec.padBlock64 (⟨(rem.take 64).toArray⟩ : ByteArray).data.toList := by
      unfold BlincsSpec.padBlock64
      have h1 : (⟨(rem.take 64).toArray⟩ : ByteArray).data.toList = rem.take 64 := by simp
      have hl : (rem.take 64).length = 64 := by rw [List.length_take]; omega
      rw [h1, List.take_take, show min 64 64 = 64 by decide, hl, Nat.sub_self, List.replicate_zero, List.append_nil]
    have hcomp := blake3CompressCV_eq_c2sp cv ⟨(rem.take 64).toArray⟩
      (by rw [List.size_toArray, List.length_take]; omega) 64 ctr.toUInt64
      (mode ||| (if start = 0 then Blake3.CHUNK_START else 0) |||
        (if start + 1 = Blake3.blockCount chunk.length then Blake3.CHUNK_END else 0))
    rw [← hpad64, ← wordsLE_take64_eq rem] at hcomp
    have hwl : Blake3.wordsLE ⟨rem.toArray⟩ 0 16 = Blake3.wordsLE ⟨chunk.toArray⟩ (64 * start) 16 := by
      rw [hrem, ← wordsLE_drop_eq chunk (64 * start)]
    rw [hwl] at hcomp
    rw [hfl_step, hcomp]
    have hstep_r : Blake3.blockCount chunk.length - 1 - start = (Blake3.blockCount chunk.length - 1 - (start + 1)) + 1 := by omega
    rw [hstep_r, List.range'_succ, List.foldl_cons]
    have hdrop : rem.drop 64 = chunk.drop (64 * (start + 1)) := by
      rw [hrem, List.drop_drop, show 64 * start + 64 = 64 * (start + 1) by omega]
    have hdec_false : decide (start + 1 = 0) = false := by simp
    rw [← hdec_false]
    exact blake3ChunkBlocks_gen chunk ctr mode endExtra (start + 1) _ (rem.drop 64) hdrop (Or.inr (by omega))
termination_by rem.length
decreasing_by
  simp only [List.length_drop]; omega

private theorem blake3ChunkCV_eq_chunkNode (kw : Vector Blake3.Word 8) (chunk : List UInt8)
    (ctr : Nat) (mode : Blake3.Word) :
    BlincsSpec.blake3ChunkCV kw.toList chunk (UInt64.ofNat ctr) mode 0 =
      BlincsSpec.wordsToBytes (Blake3.chunkNode kw mode ⟨chunk.toArray⟩ ctr).cv.toList ∧
    (ctr = 0 →
      BlincsSpec.blake3ChunkCV kw.toList chunk (UInt64.ofNat ctr) mode BlincsSpec.flagRoot =
        (Blake3.output (Blake3.chunkNode kw mode ⟨chunk.toArray⟩ ctr) 32).data.toList) := by
  have hnode : Blake3.chunkNode kw mode ⟨chunk.toArray⟩ ctr =
      { h := (List.range' 0 (Blake3.blockCount chunk.length - 1)).foldl
          (fun h j => Blake3.first8 (Blake3.BLAKE3_COMPRESS h
            (Blake3.wordsLE ⟨chunk.toArray⟩ (64 * j) 16) ctr.toUInt64 64
            (mode ||| (if j = 0 then Blake3.CHUNK_START else 0) |||
              (if j + 1 = Blake3.blockCount chunk.length then Blake3.CHUNK_END else 0)))) kw
        m := Blake3.wordsLE ⟨chunk.toArray⟩ (64 * (Blake3.blockCount chunk.length - 1)) 16
        t := ctr.toUInt64
        len := (chunk.length - 64 * (Blake3.blockCount chunk.length - 1)).toUInt32
        flags := mode ||| (if Blake3.blockCount chunk.length - 1 = 0 then Blake3.CHUNK_START else 0) ||| Blake3.CHUNK_END } := by
    have hsz : (⟨chunk.toArray⟩ : ByteArray).size = chunk.length := by simp [ByteArray.size]
    have hpos : 1 ≤ Blake3.blockCount chunk.length := Nat.le_max_left _ _
    have hlast : Blake3.blockCount chunk.length - 1 + 1 = Blake3.blockCount chunk.length := by omega
    unfold Blake3.chunkNode
    simp only [hsz, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
      Std.Legacy.Range.size, Nat.sub_zero, Nat.div_one, pure_bind, hlast, ↓reduceIte]
    rfl
  have hu64 : UInt64.ofNat ctr = ctr.toUInt64 := rfl
  constructor
  · unfold BlincsSpec.blake3ChunkCV Blake3.Node.cv
    have hb := blake3ChunkBlocks_gen chunk ctr mode 0 0 kw chunk (by simp) (Or.inl rfl)
    simp only [Nat.sub_zero, decide_true] at hb
    rw [hu64, hnode, hb, UInt32.or_zero]
  · intro hctr0
    subst hctr0
    unfold BlincsSpec.blake3ChunkCV
    have hb := blake3ChunkBlocks_gen chunk 0 mode BlincsSpec.flagRoot 0 kw chunk (by simp) (Or.inl rfl)
    simp only [Nat.sub_zero, decide_true] at hb
    rw [hu64, hnode, output32_eq_first8, hb]
    rfl

private theorem blake3TreeCV_eq_tree (kw : Vector Blake3.Word 8) (mode : Blake3.Word)
    (allChunks : Array Blake3.Node) (chunks : List (List UInt8)) (startCtr : Nat)
    (hne : 0 < chunks.length)
    (hfit : startCtr + chunks.length ≤ allChunks.size)
    (hmatch : ∀ i (hi : i < chunks.length),
      allChunks[startCtr + i]'(by omega) = Blake3.chunkNode kw mode ⟨(chunks[i]'hi).toArray⟩ (startCtr + i)) :
    BlincsSpec.blake3TreeCV kw.toList chunks startCtr mode false =
      BlincsSpec.wordsToBytes (Blake3.tree.go kw mode allChunks startCtr chunks.length).cv.toList ∧
    (startCtr = 0 →
      BlincsSpec.blake3TreeCV kw.toList chunks startCtr mode true =
        (Blake3.output (Blake3.tree.go kw mode allChunks startCtr chunks.length) 32).data.toList) := by
  by_cases h1 : chunks.length ≤ 1
  · have hlen1 : chunks.length = 1 := by omega
    have hhd : chunks.headD [] = chunks[0]'(by omega) := by
      cases chunks with | nil => simp at hlen1 | cons c _ => rfl
    have hall : allChunks[startCtr]! = Blake3.chunkNode kw mode ⟨(chunks[0]'(by omega)).toArray⟩ startCtr := by
      have hlt : startCtr < allChunks.size := by omega
      rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt, Option.getD_some]
      simpa using hmatch 0 (by omega)
    have hch := blake3ChunkCV_eq_chunkNode kw (chunks[0]'(by omega)) startCtr mode
    constructor
    · unfold BlincsSpec.blake3TreeCV Blake3.tree.go
      simp only [h1, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
      rw [hhd, hall]; exact hch.1
    · intro h0
      unfold BlincsSpec.blake3TreeCV Blake3.tree.go
      simp only [h1, ↓reduceDIte, ↓reduceIte]
      rw [hhd, hall]; exact hch.2 h0
  · have hge2 : 2 ≤ chunks.length := by omega
    let sp := BlincsSpec.largestPow2Lt chunks.length
    have hsp_eq : sp = Blake3.leftCount chunks.length := largestPow2Lt_eq_leftCount chunks.length hge2
    have hsp_lt : sp < chunks.length := by rw [hsp_eq]; exact Blake3.leftCount_lt chunks.length hge2
    have hsp_pos : 0 < sp := by rw [hsp_eq]; exact Blake3.leftCount_pos chunks.length
    have htake_len : (chunks.take sp).length = sp := by rw [List.length_take]; omega
    have hdrop_len : (chunks.drop sp).length = chunks.length - sp := List.length_drop
    have hL := blake3TreeCV_eq_tree kw mode allChunks (chunks.take sp) startCtr (by omega) (by omega)
      (fun i hi => by
        have hisp : i < sp := by omega
        simpa [List.getElem_take] using hmatch i (by omega))
    have hR := blake3TreeCV_eq_tree kw mode allChunks (chunks.drop sp) (startCtr + sp) (by omega) (by omega)
      (fun i hi => by
        have hi2 : sp + i < chunks.length := by omega
        have hidx : startCtr + sp + i = startCtr + (sp + i) := by omega
        simpa [hidx, List.getElem_drop] using hmatch (sp + i) hi2)
    rw [htake_len] at hL
    rw [hdrop_len] at hR
    have hpar := blake3ParentCV_eq_parentNode kw
      (Blake3.tree.go kw mode allChunks startCtr sp).cv
      (Blake3.tree.go kw mode allChunks (startCtr + sp) (chunks.length - sp)).cv mode
    constructor
    · unfold BlincsSpec.blake3TreeCV Blake3.tree.go
      simp only [h1, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
      change BlincsSpec.blake3ParentCV kw.toList (BlincsSpec.blake3TreeCV kw.toList (chunks.take sp) startCtr mode false)
        (BlincsSpec.blake3TreeCV kw.toList (chunks.drop sp) (startCtr + sp) mode false) mode 0 = _
      rw [hL.1, hR.1, ← hsp_eq]
      exact hpar.1
    · intro _
      unfold BlincsSpec.blake3TreeCV Blake3.tree.go
      simp only [h1, ↓reduceDIte, ↓reduceIte]
      change BlincsSpec.blake3ParentCV kw.toList (BlincsSpec.blake3TreeCV kw.toList (chunks.take sp) startCtr mode false)
        (BlincsSpec.blake3TreeCV kw.toList (chunks.drop sp) (startCtr + sp) mode false) mode BlincsSpec.flagRoot = _
      rw [hL.1, hR.1, ← hsp_eq]
      exact hpar.2
termination_by chunks.length
decreasing_by
  · rw [List.length_take]; omega
  · rw [List.length_drop]; omega

private theorem byteArray_extract_toList (xs : List UInt8) (lo hi : Nat) :
    ((⟨xs.toArray⟩ : ByteArray).extract lo hi).data.toList = (xs.drop lo).take (hi - lo) := by
  unfold ByteArray.extract ByteArray.copySlice
  have hempty : (ByteArray.emptyWithCapacity 0).data = #[] := rfl
  simp only [ByteArray.empty, hempty, Array.extract_empty, Array.append_empty, Array.empty_append,
    Array.toList_extract, List.toList_toArray, List.extract_eq_take_drop]
  rw [show lo + (hi - lo) - lo = hi - lo by omega]

private theorem splitChunks1024_spec (msg : List UInt8) :
    (BlincsSpec.splitChunks1024 msg).length = max 1 ((msg.length + 1023) / 1024) ∧
    ∀ i (hi : i < (BlincsSpec.splitChunks1024 msg).length),
      (BlincsSpec.splitChunks1024 msg)[i]'hi =
        ((⟨msg.toArray⟩ : ByteArray).extract (1024 * i) (1024 * (i + 1))).data.toList := by
  unfold BlincsSpec.splitChunks1024
  by_cases hle : msg.length ≤ 1024
  · simp only [hle, ↓reduceIte, List.length_singleton]
    have hcnt : max 1 ((msg.length + 1023) / 1024) = 1 := by omega
    refine ⟨hcnt.symm, fun i hi => ?_⟩
    have hi0 : i = 0 := by omega
    subst hi0
    rw [byteArray_extract_toList]
    simp [List.take_of_length_le hle]
  · simp only [hle, ↓reduceIte, List.length_cons]
    have ih := splitChunks1024_spec (msg.drop 1024)
    have hdl : (msg.drop 1024).length = msg.length - 1024 := List.length_drop
    have hcnt : (BlincsSpec.splitChunks1024 (msg.drop 1024)).length + 1 = max 1 ((msg.length + 1023) / 1024) := by
      rw [ih.1, hdl]; omega
    refine ⟨hcnt, fun i hi => ?_⟩
    cases i with
    | zero =>
      rw [byteArray_extract_toList]; simp
    | succ i' =>
      have hi' : i' < (BlincsSpec.splitChunks1024 (msg.drop 1024)).length := by omega
      simp only [List.getElem_cons_succ]
      rw [ih.2 i' hi', byteArray_extract_toList, byteArray_extract_toList, List.drop_drop,
          show 1024 + 1024 * i' = 1024 * (i' + 1) by omega,
          show 1024 * (i' + 1) - 1024 * i' = 1024 by omega,
          show 1024 * (i' + 1 + 1) - 1024 * (i' + 1) = 1024 by omega]
termination_by msg.length
decreasing_by
  simp only [List.length_drop]; omega

/-- **MAIN ARBITRARY-LENGTH MERKLE-TREE EQUIVALENCE THEOREM:**
    For EVERY 32-byte key `key` and EVERY message `msg : List UInt8` of ANY length
    (empty, single-block, single-chunk, or arbitrary multi-chunk Merkle tree),
    `BlincsSpec.blake3Keyed key msg` equals upstream `c2sp.org/BLAKE3`'s `Blake3.keyed_hash`! -/
theorem blake3Keyed_eq_c2sp_keyed_hash (key msg : List UInt8) :
    BlincsSpec.blake3Keyed key msg =
      (Blake3.keyed_hash ⟨key.toArray⟩ ⟨msg.toArray⟩ 32).data.toList := by
  unfold BlincsSpec.blake3Keyed Blake3.keyed_hash Blake3.blake3 Blake3.tree
  have hk : BlincsSpec.bytesToWords key 8 = (Blake3.wordsLE ⟨key.toArray⟩ 0 8).toList := by
    rw [wordsLE_eq_bytesToWords]
  have hsz : (⟨msg.toArray⟩ : ByteArray).size = msg.length := by simp [ByteArray.size]
  have hsp := splitChunks1024_spec msg
  let count := max 1 ((msg.length + 1023) / 1024)
  let chunksArr := (Array.range count).map fun i =>
    Blake3.chunkNode (Blake3.wordsLE ⟨key.toArray⟩ 0 8) Blake3.KEYED_HASH
      ((⟨msg.toArray⟩ : ByteArray).extract (1024 * i) (1024 * (i + 1))) i
  have htree := blake3TreeCV_eq_tree (Blake3.wordsLE ⟨key.toArray⟩ 0 8) Blake3.KEYED_HASH
    chunksArr (BlincsSpec.splitChunks1024 msg) 0
    (by rw [hsp.1]; exact Nat.le_max_left 1 _)
    (by simp [chunksArr, count, hsp.1])
    (fun i hi => by
      have hi_c : i < count := by simpa [count, ← hsp.1] using hi
      simp only [Nat.zero_add, chunksArr, Array.getElem_map, Array.getElem_range]
      rw [hsp.2 i hi])
  rw [hk, hsz]
  change BlincsSpec.blake3TreeCV (Blake3.wordsLE ⟨key.toArray⟩ 0 8).toList
    (BlincsSpec.splitChunks1024 msg) 0 Blake3.KEYED_HASH true =
    (Blake3.output (Blake3.tree.go (Blake3.wordsLE ⟨key.toArray⟩ 0 8) Blake3.KEYED_HASH chunksArr 0 chunksArr.size) 32).data.toList
  have hsz_eq : chunksArr.size = (BlincsSpec.splitChunks1024 msg).length := by
    simp [chunksArr, count, hsp.1]
  rw [hsz_eq]
  exact htree.2 rfl

end C2spBlake3Equiv
