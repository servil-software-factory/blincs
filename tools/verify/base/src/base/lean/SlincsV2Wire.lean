import SlincsV2Capped

/-! Additional wire and address checks for the packed instantiation. -/
namespace SlincsV2Prob.Wire
open SlincsV2EndToEnd Sample Ledger SlincsV2S1
abbrev Sig := Sig128 Node Seed

def flatten (xs : List Node) := (xs.map Subtype.val).flatten

theorem flatten_len (xs : List Node) : (flatten xs).length = xs.length * 16 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (x.val ++ flatten xs).length = _
    rw [List.length_append,x.property,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem flatten_inj {xs ys : List Node} (h : flatten xs = flatten ys) : xs = ys := by
  have he := congrArg List.length h
  rw [flatten_len,flatten_len] at he
  induction xs generalizing ys with
  | nil => cases ys <;> simp at *
  | cons x xs ih =>
    cases ys with
    | nil => simp at he
    | cons y ys =>
      obtain ⟨h1,h2⟩ := List.append_inj (show x.val ++ flatten xs = y.val ++ flatten ys from h)
        (x.property.trans y.property.symm)
      rw [show x = y from Subtype.ext h1, ih h2 (by simp at he;omega)]

private theorem fields {r : Nat} {f g : Fin r → List UInt8}
    (he : (List.ofFn f).flatten = (List.ofFn g).flatten)
    (hl : ∀ i, (f i).length = (g i).length) : ∀ i, f i = g i := by
  induction r with
  | zero => exact fun i => Fin.elim0 i
  | succ r ih =>
    rw [List.ofFn_succ,List.ofFn_succ,List.flatten_cons,List.flatten_cons] at he
    obtain ⟨h0,ht⟩ := List.append_inj he (hl 0)
    exact Fin.cases h0 (ih ht (fun i => hl i.succ))

private theorem layer {f g : Fin 64 → Node} {x y : List UInt8}
    (e : x ++ concatFinBytes f = y ++ concatFinBytes g) : x = y ∧ f = g := by
  have len (a : Fin 64 → Node) : (concatFinBytes a).length = 64*16 := by
    have h : concatFinBytes a = flatten (List.ofFn a) := by simp [concatFinBytes,flatten]
    rw [h,flatten_len,List.length_ofFn]
  obtain ⟨h1,h2⟩ := List.append_inj' e ((len f).trans (len g).symm)
  exact ⟨h1,funext (fun i => Subtype.ext (fields h2 (fun c => (f c).property.trans (g c).property.symm) i))⟩

private theorem path {f g : List Node} {x y : List UInt8}
    (e : x ++ (f.map Subtype.val).flatten = y ++ (g.map Subtype.val).flatten)
    (h : f.length = g.length) : x = y ∧ f = g := by
  obtain ⟨h1,h2⟩ := List.append_inj' e (show (flatten f).length = (flatten g).length by
    rw [flatten_len,flatten_len,h])
  exact ⟨h1,flatten_inj h2⟩

theorem sig_inj {s v : Sig} (hs : s.wellFormed) (hv : v.wellFormed)
    (h : concreteEncSig s = concreteEncSig v) : s = v := by
  unfold concreteEncSig at h
  have l (i : Fin 3) := (hs.2 i).trans (hv.2 i).symm
  obtain ⟨e,w2⟩ := path h (l 2)
  obtain ⟨e,c2⟩ := layer e
  obtain ⟨e,w1⟩ := path e (l 1)
  obtain ⟨e,c1⟩ := layer e
  obtain ⟨e,w0⟩ := path e (l 0)
  obtain ⟨e,c0⟩ := layer e
  obtain ⟨er,ef⟩ := List.append_inj e (s.rand.property.trans v.rand.property.symm)
  have col (i : Fin 16) : s.forsSk i = v.forsSk i ∧ s.forsAuth i = v.forsAuth i := by
    have p := fields ef (fun i => by
      change ((s.forsSk i).val ++ flatten (s.forsAuth i)).length =
        ((v.forsSk i).val ++ flatten (v.forsAuth i)).length
      rw [List.length_append,List.length_append,(s.forsSk i).property,(v.forsSk i).property,
        flatten_len,flatten_len,hs.1,hv.1]) i
    obtain ⟨ha,hb⟩ := List.append_inj p ((s.forsSk i).property.trans (v.forsSk i).property.symm)
    exact ⟨Subtype.ext ha,flatten_inj hb⟩
  have wc : s.wotsSig = v.wotsSig := by
    funext ⟨i,h⟩; have : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases this with rfl|rfl|rfl <;> assumption
  have wh : s.htAuth = v.htAuth := by
    funext ⟨i,h⟩; have : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases this with rfl|rfl|rfl <;> assumption
  have rand : s.rand = v.rand := Subtype.ext er
  have fk := funext (fun i => (col i).1)
  have fa := funext (fun i => (col i).2)
  cases s; cases v; congr

theorem sig_rt (s : Sig) (hs : s.wellFormed) : concreteDecSig (concreteEncSig s) = some s := by
  have h := concreteEncSig_len s hs.1 (hs.2 0) (hs.2 1) (hs.2 2)
  cases hd : concreteDecSig (concreteEncSig s) with
  | none => simp [concreteDecSig,h] at hd
  | some t =>
    have he := concrete_sig_canon _ _ hd
    have ht : t.wellFormed := by
      unfold concreteDecSig at hd; rw [dite_eq_left h] at hd; cases hd
      constructor
      · intro i; exact List.length_ofFn
      · rintro ⟨l,hl⟩; have : l=0 ∨ l=1 ∨ l=2 := by omega
        rcases this with rfl|rfl|rfl <;> exact List.length_ofFn
    exact congrArg some (sig_inj ht hs he)

theorem honest_bytes {M : Type} (Pi : Prim M) (p : Seed) (v : UserCoins Node) (t : Nat) (r : Seed) (m : M) :
    let root := buildHtRoot2 Pi p (forsLeafHashesOf Pi p v.forsSk) v t
    verifyBytes Pi concreteDecVK concreteDecSig (concreteEncVK (p,root)) m (concreteEncSig (signHybrid Pi p v t r m)) := by
  intro root; have h := signHybrid_verify_true Pi p v t r m
  unfold verifyBytes; rw [concrete_vk_rt,sig_rt _ h.1]; exact h

/-- The same packed counter functions used in Capped.packed. -/
def addr : Slot → Nat
  | .fl j i g => tForsLeaf j i.val g
  | .fn j i h p => tForsNode j i.val h p
  | .fq j l g => tForsQuad j l g
  | .ws l t b c s => tWotsCh l.val t b c.val s
  | .wq l t b h g => tWotsQuad l.val t b h g
  | .ht l t h p => tHtNode l.val t h p

def fits : Slot → Prop
  | .fl j _ g => j < 2^30 ∧ g < 2048
  | .fn j _ h p => j < 2^30 ∧ h < 16 ∧ p < 2048
  | .fq j l g => j < 2^30 ∧ l < 4 ∧ g < 4
  | .ws _ t b _ s => t < 2^22 ∧ b < 2^14 ∧ s < 4
  | .wq _ t b h g => t < 2^22 ∧ b < 2^14 ∧ h < 4 ∧ g < 16
  | .ht _ t h p => t < 2^22 ∧ h < 16 ∧ p < 2^14

private theorem bin_ok {n : Nat} (tag : Nat → Nat → Slot) (ok : ∀ h p, h ≤ n → p < 2^n → fits (tag h p))
    {a : Slot} (ha : a ∈ scheduleBin tag n) : fits a := by
  obtain ⟨h,_,hp⟩ := List.mem_flatMap.mp ha
  obtain ⟨p,hm,rfl⟩ := List.mem_map.mp hp
  apply ok _ _ h.isLt
  exact Nat.lt_of_lt_of_le (List.mem_range.mp hm) (Nat.pow_le_pow_right (by decide) (by omega))

theorem schedule_fits {a : Slot} (ha : a ∈ schedule) : fits a := by
  rcases List.mem_append.mp ha with hf | hw
  · obtain ⟨j,_,hm⟩ := List.mem_flatMap.mp hf
    rcases List.mem_append.mp hm with he|he
    · obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp he
      rcases List.mem_append.mp hi with hg|hg
      · simp only [List.mem_map,List.mem_range] at hg
        obtain ⟨g,hg,rfl⟩ := hg; exact ⟨j.isLt,hg⟩
      · exact bin_ok (n := 11) (.fn j.val i) (fun _ _ h p => ⟨j.isLt,by omega,p⟩) hg
    · simp only [List.mem_append,List.mem_singleton,List.mem_map,List.mem_range] at he
      rcases he with ⟨g,hg,rfl⟩|rfl
      · exact ⟨j.isLt,by decide,hg⟩
      · exact ⟨j.isLt,by decide,by decide⟩
  · obtain ⟨l,_,hl⟩ := List.mem_flatMap.mp hw
    obtain ⟨t,_,ht⟩ := List.mem_flatMap.mp hl
    have small : nTrees l ≤ 2^22 ∧ htHeight l ≤ 14 :=
      (by decide : ∀ i : Fin 3, nTrees i ≤ 2^22 ∧ htHeight i ≤ 14) l
    have tr := Nat.lt_of_lt_of_le t.isLt small.1
    have power := Nat.pow_le_pow_right (by decide : 0 < 2) small.2
    rcases List.mem_append.mp ht with hb|hb
    · obtain ⟨b,_,hk⟩ := List.mem_flatMap.mp hb
      have lf := Nat.lt_of_lt_of_le b.isLt power
      rcases List.mem_append.mp hk with hs | hs
      · obtain ⟨c,_,hc⟩ := List.mem_flatMap.mp hs
        obtain ⟨s,hg,rfl⟩ := List.mem_map.mp hc
        exact ⟨tr,lf,List.mem_range.mp hg⟩
      · simp only [List.mem_append,List.mem_singleton,List.mem_map,List.mem_range] at hs
        rcases hs with ⟨g,hg,rfl⟩|⟨g,hg,rfl⟩|rfl <;> exact ⟨tr,lf,by decide,by omega⟩
    · exact bin_ok (n := htHeight l) (.ht l t.val) (fun _ _ h p => ⟨tr,by omega,Nat.lt_of_lt_of_le p power⟩) hb

theorem counter_range (a : Slot) (ha : fits a) : 2^54 ≤ addr a ∧ addr a < 2^58 := by
  cases a <;> simp only [fits,addr,tForsLeaf,payForsLeaf,tForsNode,payForsNode,tForsQuad,payForsQuad,
    tWotsCh,payWotsCh,tWotsQuad,payWotsQuad,tHtNode,payHtNode] at ha ⊢ <;> omega

set_option maxHeartbeats 800000 in
theorem counter_inj (a b : Slot) (ha : fits a) (hb : fits b) (e : addr a = addr b) : a = b := by
  cases a <;> cases b <;>
    simp only [fits,addr,tForsLeaf,payForsLeaf,tForsNode,payForsNode,tForsQuad,payForsQuad,
      tWotsCh,payWotsCh,tWotsQuad,payWotsQuad,tHtNode,payHtNode] at ha hb e <;>
    first | omega | (congr 1 <;> omega)

private theorem nodup_map_mem {K L : Type} (f : K → L) {ks : List K} (hn : ks.Nodup)
    (h : ∀ x ∈ ks, ∀ y ∈ ks, f x = f y → x = y) : (ks.map f).Nodup := by
  induction ks with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    obtain ⟨ha,ht⟩ := List.nodup_cons.mp hn
    refine List.nodup_cons.mpr ⟨?_,ih ht (fun x hx y hy => h x (by simp [hx]) y (by simp [hy]))⟩
    intro hm; obtain ⟨b,hb,he⟩ := List.mem_map.mp hm
    exact ha (h b (by simp [hb]) a (by simp) he ▸ hb)

theorem packed_keys (U : Nat) :
    ((addresses U).map fun k => (k.1,addr k.2)).Nodup ∧
    ∀ k ∈ addresses U, 2^54 ≤ addr k.2 ∧ addr k.2 < 2^58 := by
  have ok : ∀ k ∈ addresses U, fits k.2 := by
    intro k hk
    obtain ⟨_,_,he⟩ := List.mem_flatMap.mp (((unique_spec _).2.2 _).mp hk)
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he; exact schedule_fits ha
  refine ⟨nodup_map_mem _ (addresses_spec U).1 ?_,fun k h => counter_range _ (ok k h)⟩
  intro x hx y hy e; obtain ⟨h1,h2⟩ := Prod.mk.inj e
  exact Prod.ext h1 (counter_inj _ _ (ok x hx) (ok y hy) h2)

/-- The issued register can have a different order from the canonical
one. It still has distinct packed addresses. Count one request for each
record, each secret pair and the per-user PRF subkey. -/
theorem full_setup {U : Nat} (O : SmTcrPhase1Oracle U Node) (v : Fin U → UserCoins Node) (d : Node) :
    let log := staged O v d 21
    (log.map (fun q => (q.1.1,addr q.1.2))).Nodup ∧
    log.length + (fPairs U).length + (wPairs U).length + U ≤ U * cAllStructural paramsSlincs128 ∧
    U * schedule.length + (fPairs U).length + (wPairs U).length + U = U * cAllStructural paramsSlincs128 := by
  intro log
  constructor
  · let counter := fun q : (Fin U × Slot) × List Node × Option Node => (q.1.1,addr q.1.2)
    have hd : ((register O v d).map counter).Nodup := by
      rw [register,List.map_map]; exact (packed_keys U).1
    exact ((staged_perm O v d).map counter).nodup_iff.mpr hd
  have h : log.length ≤ U * 70656599605247 := (staged_spec O v d).2.1
  rw [(pair_counts U).1,(pair_counts U).2,schedule_len]
  rw [show cAllStructural paramsSlincs128 = 88283280130048 by decide,
      show cPubStructural paramsSlincs128 = 70656599605247 by decide]; omega

variable (H : Capped.Short) (D : Seed → List UInt8 → Seed)

theorem packed_eval (p : Seed) (k : Slot) (xs : List Node) (y : Node)
    (e : evalTcrDom (Capped.packed H D) p (key k).1 (key k).2 xs = some y) :
    (flatten xs).length ≤ 64 ∧ (halves (H p (flatten xs) (addr k))).1 = y := by
  rw [flatten_len]
  cases k <;> rcases xs with _|⟨_,_|⟨_,_|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩⟩⟩ <;> try contradiction
  all_goals
    constructor
    · simp
    · simpa [addr,flatten,Capped.packed,mkConcreteCnsSlincsPrim,evalTcrDom,key,List.append_assoc] using e

/-- Concrete consequence of the typed TCR success predicate used by the
master bound. The very same submitted index selects the packed row. -/
theorem packed_accept {U : Nat} (P : Fin U → Seed) (v : Fin U → UserCoins Node) (z : Nat × List Node)
    (h : let Pi := Capped.packed H D
         Accepted Pi P (staged (realSmTcrOracle Pi P) v Pi.defNode 21) z) :
    let Pi := Capped.packed H D
    let log := staged (realSmTcrOracle Pi P) v Pi.defNode 21
    let rows := log.map (fun q => (q.1.1,addr q.1.2,flatten q.2.1))
    ∃ u t b, rows[z.1]? = some (u,t,b) ∧ 2^54 ≤ t ∧ t < 2^58 ∧
      b.length ≤ 64 ∧ (flatten z.2).length ≤ 64 ∧ flatten z.2 ≠ b ∧
      (halves (H (P u) b t)).1 = (halves (H (P u) (flatten z.2) t)).1 := by
  intro Pi log rows
  obtain ⟨u,k,x,y,hget,hne,htry⟩ := h
  have hm : ((u,k),x,some y) ∈ log := List.mem_of_getElem? hget
  obtain ⟨⟨i,a⟩,hi,he⟩ := List.mem_map.mp ((staged_perm _ _ _).mem_iff.mp hm)
  simp only [Prod.mk.injEq] at he
  obtain ⟨⟨rfl,rfl⟩,rfl,ho⟩ := he
  rw [ask_real] at ho
  have orig := packed_eval H D _ _ _ _ ho
  have alt := packed_eval H D _ _ _ _ htry
  have ha := (packed_keys U).2 _ hi
  refine ⟨i,addr a,_,?_,ha.1,ha.2,orig.1,alt.1,fun e => hne (flatten_inj e),orig.2.trans alt.2.symm⟩
  unfold rows; rw [List.getElem?_map,hget]; rfl

end SlincsV2Prob.Wire

#print axioms SlincsV2Prob.Wire.sig_inj
#print axioms SlincsV2Prob.Wire.sig_rt
#print axioms SlincsV2Prob.Wire.honest_bytes
#print axioms SlincsV2Prob.Wire.schedule_fits
#print axioms SlincsV2Prob.Wire.counter_inj
#print axioms SlincsV2Prob.Wire.packed_keys
#print axioms SlincsV2Prob.Wire.packed_accept
#print axioms SlincsV2Prob.Wire.full_setup
