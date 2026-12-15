import SlincsV2Log

/-! Realizing the TCR ledger by a finite sequence of blind registrations.
A round reads only completed rows. Its batch has one call per fresh key;
neither the input preparation function nor a round's state contains the
oracle. After reveal, only public functions and the ledger are needed. -/
namespace SlincsV2Prob.Ledger
open SlincsV2EndToEnd

private def bin (n h p : Nat) := 0<h ∧ h≤n ∧ p<2^(n-h)
private def fitsKey (l : Fin 3) (t b : Nat) := t < nTrees l ∧ b < 2^htHeight l

def scheduled : Slot → Prop
  | .fl j _ g => j < 2^30 ∧ g<2048
  | .fn j _ h p => j < 2^30 ∧ bin 11 h p
  | .fq j h g => j < 2^30 ∧ ((h=0 ∧ g<4) ∨ (h=1 ∧ g=0))
  | .ws l t b _ s => fitsKey l t b ∧ s<4
  | .wq l t b h g => fitsKey l t b ∧ ((h=0 ∧ g<16) ∨ (h=1 ∧ g<4) ∨ (h=2 ∧ g=0))
  | .ht l t h p => t < nTrees l ∧ bin (htHeight l) h p

private theorem bin_iff {tag : Nat → Nat → Slot} {n : Nat} {a : Slot} :
    a ∈ scheduleBin tag n ↔ ∃ h p, bin n h p ∧ a = tag h p := by
  constructor
  · intro hm; obtain ⟨h,_,ht⟩ := List.mem_flatMap.mp hm
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
    refine ⟨h.val+1,p,⟨by omega,h.isLt,?_⟩,rfl⟩
    rw [show n-(h.val+1)=n-1-h.val by omega]; exact List.mem_range.mp hp
  · rintro ⟨h,p,⟨hn,hh,hp⟩,rfl⟩
    exact block_mem _ ⟨h-1,by omega⟩ (List.mem_map.mpr ⟨p,List.mem_range.mpr
      (by dsimp only; rw [show n-1-(h-1)=n-h by omega]; exact hp),by dsimp only;rw [Nat.sub_add_cancel hn]⟩)

theorem schedule_iff (a : Slot) : a ∈ schedule ↔ scheduled a := by
  constructor
  · intro ha; rcases List.mem_append.mp ha with hf | hw
    · obtain ⟨j,_,hm⟩ := List.mem_flatMap.mp hf
      rcases List.mem_append.mp hm with he|he
      · obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp he
        rcases List.mem_append.mp hi with hg|hg
        · simp only [List.mem_map,List.mem_range] at hg
          obtain ⟨g,hg,rfl⟩ := hg; exact ⟨j.isLt,hg⟩
        · obtain ⟨h,p,hp,rfl⟩ := bin_iff.mp hg; exact ⟨j.isLt,hp⟩
      · simp only [List.mem_append,List.mem_singleton,List.mem_map,List.mem_range] at he
        rcases he with ⟨g,hg,rfl⟩|rfl
        · exact ⟨j.isLt,.inl ⟨rfl,hg⟩⟩
        · exact ⟨j.isLt,.inr ⟨rfl,rfl⟩⟩
    · obtain ⟨l,_,hl⟩ := List.mem_flatMap.mp hw
      obtain ⟨t,_,ht⟩ := List.mem_flatMap.mp hl
      rcases List.mem_append.mp ht with hb|hb
      · obtain ⟨b,_,hk⟩ := List.mem_flatMap.mp hb
        rcases List.mem_append.mp hk with hs | hs
        · obtain ⟨c,_,hc⟩ := List.mem_flatMap.mp hs
          obtain ⟨s,hg,rfl⟩ := List.mem_map.mp hc
          exact ⟨⟨t.isLt,b.isLt⟩,List.mem_range.mp hg⟩
        · simp only [List.mem_append,List.mem_singleton,List.mem_map,List.mem_range] at hs
          rcases hs with ⟨g,hg,rfl⟩|⟨g,hg,rfl⟩|rfl
          · exact ⟨⟨t.isLt,b.isLt⟩,.inl ⟨rfl,hg⟩⟩
          · exact ⟨⟨t.isLt,b.isLt⟩,.inr (.inl ⟨rfl,hg⟩)⟩
          · exact ⟨⟨t.isLt,b.isLt⟩,.inr (.inr ⟨rfl,rfl⟩)⟩
      · obtain ⟨h,p,hp,rfl⟩ := bin_iff.mp hb; exact ⟨t.isLt,hp⟩
  · have w {l : Fin 3} {t b : Nat} {a : Slot} (h : fitsKey l t b) (v : a ∈ scheduleW l t b) :
        a ∈ schedule := List.mem_append_right _ (block_mem _ l (block_mem _ ⟨t,h.1⟩
          (List.mem_append_left _ (block_mem _ ⟨b,h.2⟩ v))))
    cases a with
    | fl j i g => rintro ⟨h,hg⟩; exact mem_slot h (List.mem_append_left _
        (block_mem _ i (List.mem_append_left _ (List.mem_map.mpr ⟨g,List.mem_range.mpr hg,rfl⟩))))
    | fn j i l p => rintro ⟨h,hg⟩; exact mem_slot h (List.mem_append_left _
        (block_mem _ i (List.mem_append_right _ (bin_iff.mpr ⟨l,p,hg,rfl⟩))))
    | fq j l g =>
      rintro ⟨h,hg⟩; apply mem_slot h; apply List.mem_append_right
      rcases hg with ⟨rfl,hg⟩|⟨rfl,rfl⟩ <;> simp_all
    | ws l t b c s => rintro ⟨h,hg⟩; exact w h (List.mem_append_left _
        (block_mem _ c (List.mem_map.mpr ⟨s,List.mem_range.mpr hg,rfl⟩)))
    | wq l t b k g =>
      rintro ⟨h,hg⟩; apply w h; apply List.mem_append_right
      rcases hg with ⟨rfl,hg⟩|⟨rfl,hg⟩|⟨rfl,rfl⟩ <;> simp_all
    | ht l t h p => rintro ⟨ht,hp⟩; exact List.mem_append_right _ (block_mem _ l
        (block_mem _ ⟨t,ht⟩ (List.mem_append_right _ (bin_iff.mpr ⟨h,p,hp,rfl⟩))))

def stage : Slot → Nat
  | .fl .. => 0
  | .fn _ _ h _ => h
  | .fq _ h _ => 12+h
  | .ws _ _ _ _ s => s
  | .wq _ _ _ h _ => 4+h
  | .ht _ _ h _ => 6+h

theorem stage_lt {a : Slot} (ha : a ∈ schedule) : stage a < 21 := by
  have hh : ∀ l : Fin 3, htHeight l ≤ 14 := by decide
  rw [schedule_iff] at ha; cases a <;> simp only [scheduled,stage,bin] at ha ⊢ <;> first | omega | skip
  rename_i l _ _ _; have := hh l; omega

section Layer
variable {N : Type} {U : Nat}

def prepare (d : N) (v : UserCoins N) (read : Slot → N) : Slot → List N
  | .fl j i g => [v.forsSk j i g]
  | .fn j i h p =>
      let child := fun k => if h=1 then read (.fl j i k) else read (.fn j i (h-1) k)
      [child (2*p),child (2*p+1)]
  | .fq j 0 g => quadAt d (List.ofFn fun i : Fin 16 => read (.fn j i 11 0)) g
  | .fq j (h+1) g => quadAt d (List.ofFn fun i : Fin 4 => read (.fq j h i.val)) g
  | .ws l t b c 0 => [v.wotsSk l t b c]
  | .ws l t b c (s+1) => [read (.ws l t b c s)]
  | .wq l t b 0 g => quadAt d (List.ofFn fun i : Fin 64 => read (.ws l t b i 3)) g
  | .wq l t b 1 g => quadAt d (List.ofFn fun i : Fin 16 => read (.wq l t b 0 i.val)) g
  | .wq l t b (_+2) g => quadAt d (List.ofFn fun i : Fin 4 => read (.wq l t b 1 i.val)) g
  | .ht l t h p =>
      let child := fun k => if h=1 then read (.wq l t k 2 0) else read (.ht l t (h-1) k)
      [child (2*p),child (2*p+1)]

private theorem quad_entry (d : N) (H : Nat → Nat → N → N → N → N → N) (h : Nat)
    (xs : List N) (start i : Nat) (hi : i < xs.length / 4) :
    ∃ a b c e, quadAt d xs i = [a,b,c,e] ∧ (quadGroup H h start xs).getD i d = H h (start+i) a b c e := by
  induction i generalizing xs start with
  | zero =>
    rcases xs with _|⟨a,_|⟨b,_|⟨c,_|⟨e,t⟩⟩⟩⟩ <;> try simp at hi
    exact ⟨a,b,c,e,rfl,rfl⟩
  | succ i ih =>
    rcases xs with _|⟨a,_|⟨b,_|⟨c,_|⟨e,t⟩⟩⟩⟩ <;> try simp at hi
    obtain ⟨v,w,y,z,h1,h2⟩ := ih t (start+1) (by omega)
    refine ⟨v,w,y,z,?_,?_⟩
    · simpa [quadAt,List.getD_eq_getElem?_getD,Nat.mul_succ] using h1
    · rw [show start+i.succ=start+1+i by omega]; exact h2

variable (O : SmTcrPhase1Oracle U N) (v : Fin U → UserCoins N) (u : Fin U) (d : N)

def value (a : Slot) := (ask O u (key a).1 (key a).2 (input O v u d a)).getD d

private theorem fq_value (j h i : Nat)
    (hi : i < (quadLayer (O.oForsQuad u j) (fRoots O v u j) h).length/4) :
    value O v u d (.fq j h i) = (quadLayer (O.oForsQuad u j) (fRoots O v u j) (h+1)).getD i d := by
  obtain ⟨a,b,c,e,h1,h2⟩ := quad_entry d (O.oForsQuad u j) h _ 0 i hi
  rw [value,input,h1,quadLayer,h2,Nat.zero_add]; rfl

private theorem wq_value (l : Fin 3) (t b h i : Nat)
    (hi : i < (quadLayer (O.oWotsQuad u l.val t b) (ends O v u l t b) h).length/4) :
    value O v u d (.wq l t b h i) = (quadLayer (O.oWotsQuad u l.val t b) (ends O v u l t b) (h+1)).getD i d := by
  obtain ⟨a,b',c,e,h1,h2⟩ := quad_entry d (O.oWotsQuad u l.val t b) h _ 0 i hi
  rw [value,input,h1,quadLayer,h2,Nat.zero_add]; rfl

private theorem wq_top (l : Fin 3) (t b : Nat) : value O v u d (.wq l t b 2 0) = wpk O v u d l t b := by
  rw [wq_value _ _ _ _ _ _ _ _ _ (by simp [quadLayer,quadGroup_length,ends])]
  unfold wpk quadFold64; simp only [quadLayer]; split <;> rename_i he <;> rw [he] <;> rfl

private theorem chain_top (l : Fin 3) (t b : Nat) (c : Fin 64) (s : Nat) :
    value O v u d (.ws l t b c s) = chainIter (O.oWotsStep u l.val t b c.val) 0 (s+1)
        ((v u).wotsSk l t b c) := by
  rw [chainIter_split,Nat.zero_add]; rfl

private theorem rebuild {xs : List N} {k : Nat} (len : xs.length = k)
    (read : Fin k → N) (eq : ∀ i : Fin k, read i = xs.getD i.val d) : List.ofFn read = xs := by
  apply List.ext_getElem (by rw [List.length_ofFn,len])
  intro i h h'; rw [List.getElem_ofFn,eq,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h']; rfl

private theorem child {h p n : Nat} (hh : bin n h p) {i : Nat} (hi : i=2*p ∨ i=2*p+1) :
    (h=1 → i < 2^n) ∧ (h≠1 → bin n (h-1) i) := by
  unfold bin at *
  have e : 2^(n-(h-1)) = 2^(n-h)*2 := by
    rw [show n-(h-1)=n-h+1 by omega,Nat.pow_succ]
  constructor
  · intro he; rw [he] at e; simp only [Nat.sub_self,Nat.sub_zero] at e; subst h; omega
  · intro; omega

theorem prepare_eq (a : Slot) (ha : scheduled a) (read : Slot → N)
    (prev : ∀ k, scheduled k → stage k < stage a → read k = value O v u d k) :
    prepare d (v u) read a = input O v u d a := by
  cases a with
  | fl => rfl
  | fn j i h p =>
    obtain ⟨hj,hh⟩ := ha
    have e (k : Nat) (hk : k = 2*p ∨ k = 2*p+1) :
        (if h=1 then read (.fl j i k) else read (.fn j i (h-1) k)) =
          merkleBuild (O.oForsNode u j i.val) (flv O v u j i) (h-1) k := by
      by_cases he : h=1
      · rw [ite_eq_left he,prev (.fl j i k) ⟨hj,(child hh hk).1 he⟩ (by simp [stage,he]),he]; rfl
      · rw [ite_eq_right he,prev (.fn j i (h-1) k) ⟨hj,(child hh hk).2 he⟩ (by simp only [stage];unfold bin at hh;omega)]
        obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (show h-1≠0 by unfold bin at hh;omega)
        rw [hm]; rfl
    simp only [prepare,input,children,e _ (.inl rfl),e _ (.inr rfl)]
  | fq j h g =>
    obtain ⟨hj,(⟨rfl,_⟩|⟨rfl,rfl⟩)⟩ := ha
    · apply congrArg (fun xs => quadAt d xs g); rw [quadLayer,fRoots]; apply congrArg List.ofFn; funext i
      exact prev (.fn j i 11 0) ⟨hj,by unfold bin;decide⟩ (by simp [stage])
    · apply congrArg (fun xs => quadAt d xs 0)
      apply rebuild d (by simp [quadLayer,quadGroup_length,fRoots]); intro i
      exact (prev (.fq j 0 i.val) ⟨hj,.inl ⟨rfl,i.isLt⟩⟩ (by simp [stage])).trans
        (fq_value O v u d j 0 i.val (by simpa only [quadLayer,fRoots,List.length_ofFn] using i.isLt))
  | ws l t b c s =>
    cases s with
    | zero => rfl
    | succ s =>
      have hr := prev (.ws l t b c s) ⟨ha.1,Nat.lt_of_succ_lt ha.2⟩ (Nat.lt_succ_self _)
      exact congrArg (fun x => [x]) (hr.trans (chain_top _ _ _ _ _ _ _ _ _))
  | wq l t b h g =>
    obtain ⟨hk,(⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,rfl⟩)⟩ := ha
    · apply congrArg (fun xs => quadAt d xs g); rw [quadLayer,ends]; apply congrArg List.ofFn; funext i
      exact (prev (.ws l t b i 3) ⟨hk,by decide⟩ (by simp [stage])).trans (chain_top _ _ _ _ _ _ _ _ 3)
    · apply congrArg (fun xs => quadAt d xs g)
      apply rebuild d (by simp [quadLayer,quadGroup_length,ends]); intro i
      exact (prev (.wq l t b 0 i.val) ⟨hk,.inl ⟨rfl,i.isLt⟩⟩ (by simp [stage])).trans
        (wq_value O v u d l t b 0 i.val (by simpa only [quadLayer,ends,List.length_ofFn] using i.isLt))
    · apply congrArg (fun xs => quadAt d xs 0)
      apply rebuild d (by simp [quadLayer,quadGroup_length,ends]); intro i
      exact (prev (.wq l t b 1 i.val) ⟨hk,.inr (.inl ⟨rfl,i.isLt⟩)⟩ (by simp [stage])).trans
        (wq_value O v u d l t b 1 i.val
         (by simpa only [quadLayer,quadGroup_length,ends,List.length_ofFn] using i.isLt))
  | ht l t h p =>
    obtain ⟨ht,hh⟩ := ha
    have e (k : Nat) (hk : k = 2*p ∨ k = 2*p+1) :
        (if h=1 then read (.wq l t k 2 0) else read (.ht l t (h-1) k)) =
          merkleBuild (O.oHtNode u l.val t) (wpk O v u d l t) (h-1) k := by
      by_cases he : h=1
      · have hw := prev (.wq l t k 2 0) ⟨⟨ht,(child hh hk).1 he⟩,.inr (.inr ⟨rfl,rfl⟩)⟩ (by simp [stage,he])
        rw [ite_eq_left he,hw,wq_top,he]; rfl
      · rw [ite_eq_right he,prev (.ht l t (h-1) k) ⟨ht,(child hh hk).2 he⟩ (by simp only [stage];unfold bin at hh;omega)]
        obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (show h-1≠0 by unfold bin at hh;omega)
        rw [hm]; rfl
    simp only [prepare,input,children,e _ (.inl rfl),e _ (.inr rfl)]

private def canonical (k : Fin U × Slot) :=
  let xs := input O v k.1 d k.2
  (k,xs,ask O k.1 (key k.2).1 (key k.2).2 xs)

def lookup (old : Rows U N) (a : Slot) :=
  ((old.find? (fun q => decide (q.1=(u,a)))).bind (fun q => q.2.2)).getD d

/-- Exactly one oracle result stored per row. The previous cache is an
immutable list; `prepare` never evaluates the oracle. -/
def issue (old : Rows U N) (k : Fin U × Slot) :=
  let xs := prepare d (v k.1) (lookup k.1 d old) k.2
  (k,xs,ask O k.1 (key k.2).1 (key k.2).2 xs)

def staged : Nat → Rows U N
  | 0 => []
  | n+1 =>
    let old := staged n
    old ++ ((addresses U).filter (fun k => decide (stage k.2=n))).map (issue O v d old)

private def prior (U n : Nat) := (addresses U).filter fun k => decide (stage k.2<n)

private theorem prior_perm (n : Nat) :
    (staged O v d n).Perm ((prior U n).map (canonical O v d)) := by
  induction n with
  | zero => simp [staged,prior]
  | succ n ih =>
    have read (i : Fin U) (k : Slot) (hk : scheduled k) (lt : stage k<n) :
        lookup i d (staged O v d n) k = value O v i d k := by
      let ok := fun r : (Fin U × Slot) × List N × Option N => decide (r.1=(i,k))
      have present : canonical O v d (i,k) ∈ staged O v d n :=
        ih.mem_iff.mpr (List.mem_map_of_mem (List.mem_filter.mpr
          ⟨(addresses_spec U).2.2 i k ((schedule_iff k).mpr hk),decide_eq_true lt⟩))
      unfold lookup
      cases he : (staged O v d n).find? ok with
      | none =>
        exact absurd (show ok (canonical O v d (i,k)) from decide_eq_true rfl)
          (List.find?_eq_none.mp he _ present)
      | some row =>
        have hr := ih.mem_iff.mp (List.mem_of_find?_eq_some he)
        have hsel : ok row := List.find?_some he
        obtain ⟨a,_,rfl⟩ := List.mem_map.mp hr
        have e : a = (i,k) := of_decide_eq_true hsel
        rw [e];rfl
    let current := (addresses U).filter (fun k => decide (stage k.2=n))
    have newRows : current.map (issue O v d (staged O v d n)) = current.map (canonical O v d) := by
      apply List.map_congr_left; rintro ⟨i,a⟩ hm
      obtain ⟨ha,he⟩ := List.mem_filter.mp hm
      obtain ⟨_,_,hk⟩ := List.mem_flatMap.mp (((unique_spec _).2.2 _).mp ha)
      obtain ⟨k,hk,e⟩ := List.mem_map.mp hk
      have h : scheduled a := (schedule_iff _).mp ((Prod.mk.inj e).2 ▸ hk)
      have st : stage a=n := of_decide_eq_true he
      have good := prepare_eq O v i d a h (lookup i d (staged O v d n))
        (fun j hj hl => read i j hj (st ▸ hl))
      simp only [issue,canonical,good]
    have part : (prior U n ++ current).Perm (prior U (n+1)) := by
      let p := fun k : Fin U × Slot => decide (stage k.2<n)
      have a : (prior U (n+1)).filter p = prior U n := by
        rw [prior,List.filter_filter]; apply congrArg (fun g => (addresses U).filter g)
        funext k; simp only [p]; apply Bool.eq_iff_iff.mpr; simp;omega
      have b : (prior U (n+1)).filter (fun k => !p k) = current := by
        rw [prior,List.filter_filter]; apply congrArg (fun g => (addresses U).filter g)
        funext k; simp only [p]; apply Bool.eq_iff_iff.mpr; simp;omega
      rw [← a,← b]; exact List.filter_append_perm _ _
    rw [staged,newRows]
    exact (ih.append_right _).trans (by rw [← List.map_append]; exact part.map _)

theorem staged_perm : (staged O v d 21).Perm (register O v d) := by
  have h : prior U 21 = addresses U := by
    apply List.filter_eq_self.mpr
    rintro ⟨i,a⟩ ha
    obtain ⟨_,_,hk⟩ := List.mem_flatMap.mp (((unique_spec _).2.2 _).mp ha)
    obtain ⟨k,hk,he⟩ := List.mem_map.mp hk
    exact decide_eq_true (stage_lt ((Prod.mk.inj he).2 ▸ hk))
  have ht := prior_perm O v d 21; rw [h] at ht; exact ht

theorem staged_spec :
    ((staged O v d 21).map Prod.fst).Nodup ∧
    (staged O v d 21).length ≤ U * cPubStructural paramsSlincs128 ∧
    ∀ row ∈ staged O v d 21, row.2.2 ≠ none := by
  have hp := staged_perm O v d
  have hs := register_spec O v d
  refine ⟨(hp.map Prod.fst).nodup_iff.mpr hs.1,hp.length_eq.symm ▸ hs.2,?_⟩
  intro r hr; obtain ⟨⟨i,a⟩,_,rfl⟩ := List.mem_map.mp (hp.mem_iff.mp hr)
  cases a <;> simp only [input,key,children,quadAt,ask,ne_eq,reduceCtorEq,not_false_eq_true]
end Layer

section Games
variable {U : Nat} {N Seed Msg Opt Rand : Type} [DecidableEq N]
variable (Pi : SlincsPrim N Seed Msg Opt Rand) (P : Fin U → Seed) (v : Fin U → UserCoins N)

theorem staged_index (u : Fin U) (m : Msg) (s : Sig128 N Rand) (Q : List (Msg × Sig128 N Rand))
    (hbad : BadColForUser Pi (P u) (v u) 0 Q m s) :
    let log := staged (realSmTcrOracle Pi P) v Pi.defNode 21
    ∃ z, submit Pi P v u m s log = some z ∧ Accepted Pi P log z := by
  intro log
  obtain ⟨w,hw,hv⟩ := B_tcr_extract_sound Pi P v 0 Q u m s hbad
  exact ⟨output log w,by rw [submit,hw];rfl,
    recorded_index Pi P v w (extracted_recorded Pi P v u m s w hw) hv log (staged_perm _ _ _)⟩

/-- Phase 2 has no privileged oracle argument. Public functions can be
recomputed under P or evaluated from stored values. -/
def afterReveal (A : MuAdv U N Seed Msg Rand) (r : PrfMsgOracle U Msg Rand) (log : Rows U N) :=
  let e := execG2t Pi P v r 0 A
  MuBadColAt Pi P v 0 e ∧
    ∃ z, submit Pi P v e.2.1 e.2.2.1 e.2.2.2 log = some z ∧ Accepted Pi P log z

def blindWin (A : MuAdv U N Seed Msg Rand) (bad : (Fin U → Seed) → Prop)
    (x : Coins U N Seed Msg Opt Rand) :=
  let v : Fin U → UserCoins N := fun i => ⟨x.1.1 i,x.1.2.1 i,x.1.2.1 i,x.1.2.1 i,x.1.2.1 i⟩
  let log := staged (realSmTcrOracle Pi x.2) v Pi.defNode 21
  ¬ bad x.2 ∧ afterReveal Pi x.2 v A (fun s q => x.1.2.2.2 q.1 (x.1.2.2.1 s) q.2) log

theorem blindWin_iff (A : MuAdv U N Seed Msg Rand) (bad : (Fin U → Seed) → Prop)
    (x : Coins U N Seed Msg Opt Rand) : blindWin Pi A bad x ↔ indexedWin Pi A bad x := by
  dsimp only [blindWin,afterReveal,indexedWin]
  rw [B_tcr_phase2_eq_G2]
  constructor
  · rintro ⟨h,c,_⟩; exact ⟨h,c,B_tcr_index_sound Pi _ _ _ _ _ _ c⟩
  · rintro ⟨h,c,_⟩; exact ⟨h,c,staged_index Pi _ _ _ _ _ _ c⟩
end Games
end SlincsV2Prob.Ledger

#print axioms SlincsV2Prob.Ledger.schedule_iff
#print axioms SlincsV2Prob.Ledger.prepare_eq
#print axioms SlincsV2Prob.Ledger.staged_perm
#print axioms SlincsV2Prob.Ledger.staged_spec
#print axioms SlincsV2Prob.Ledger.staged_index
#print axioms SlincsV2Prob.Ledger.blindWin_iff
