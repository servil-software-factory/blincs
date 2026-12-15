import Returns
open Aeneas Aeneas.Std Result rust_host
open SlincsV2EndToEnd SlincsV2Prob Sample Capped
namespace Source.Optimized.Loans
open Desktop Desktop.Farm

/- These four definitions instrument only the mutable workspace returns.
   `erase_*` is checked against the actual translations on *all* inputs,
   without assuming service laws, well-formed scratch or normal return. -/
def boot (e : Services) (q : Thread) (seed : Block64) : Result (Signet × Thread) := do
  @params.ensure_init (host e.base)
  let (sk,p) ← @params.SecretKey.from_keypair_seed (host e.base) seed
  let r ← @fill e.vec (tilesFor e) q (lowerKey sk) p
  retain { tile := r.2, wood := q.wood } do
    let top_cache : one_time.TopCache := { nodes := r.1.nodes }
    let root ← one_time.TopCache.root top_cache
    let pk ← @params.PublicKey.new (host e.base) p root
    ok { seed, sk, pk, top_cache }

/-- The only two scratch accesses during signing are disjoint: first a
    FORS borrow, then a tile borrow. Both returns survive the call. -/
def both (x : Result ((Leaf × Signature) × rust_farms.few_time.ForsTreeScratch))
    (k : Leaf × Signature → Result (Signature × rust_farms.Tile)) : Result (Signature × Thread) := do
  let p ← x
  let r ← k p.1
  ok (r.1,{ tile := r.2, wood := p.2 })

theorem project_both (x : Result ((Leaf × Signature) × rust_farms.few_time.ForsTreeScratch))
    (k : Leaf × Signature → Result (Signature × rust_farms.Tile)) :
    erase (both x k) = Std.bind (erase x) (fun p => erase (k p)) := by
  simp only [erase,both,Std.bind_assoc,bind_ok]

def step (e : Services) (q : Thread) (s : Signet) (r x : Key) (out : Signature) : Result (Signature × Thread) := do
  let sel ← coding.parse_selector x
  let coords ← params.HtCoords.from_j sel.j
  let i ← params.WIRE_SALT_OFF + params.SALT_LEN
  let (u,back) ← core.array.Array.index_mut
    (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice U8)) out
    { start := params.WIRE_SALT_OFF, «end» := i }
  let src ← Std.lift (Std.Array.to_slice r)
  let salt ← core.slice.Slice.copy_from_slice core.marker.CopyU8 u src
  let out1 := back salt
  both (@forest e.vec (host e.base) q (lowerKey s.sk) (publicKey s.pk) coords.j sel.fors_idx out1)
    fun p => @trees (host e.base) e.vec (tilesFor e) q (lowerKey s.sk) (publicKey s.pk)
      (fromHeap s.top_cache) (fields coords) p.1 p.2

def imprint (e : Services) (q : Thread) (s : Signet) (reply : Result Key) (m : S U8) :
    Result (Signature × Thread) := do
  let o ← randomness.Randomness.draw reply
  let (r,x) ← @content.derive_r_x_from_slice (host e.base) s.sk s.pk o m
  let y ← step e q s r x (Std.Array.repeat 6656#usize 0#u8)
  retain y.2 do
    let pub_eng ← params.PublicKey.engine s.pk engine.Dispatch.OnCore
    let a ← params.PublicKey.impl.root s.pk
    let b ← @one_time.verify_core (host e.base) pub_eng a x y.1
    massert b
    ok y.1

@[instance_reducible] def workers (e : Services) (q : Thread) := wire (host e.base) e.vec (tilesFor e) (pool q)

theorem unpair {A B C : Type} (f : A → B → C) : Std.uncurry f = fun p => f p.1 p.2 := by
  funext p;cases p;rfl

theorem project_make (e : Services) (q : Thread) (sk : SKey) (p : Key) :
    @one_time.build_top_cache (workers e q) sk p =
      Std.bind (erase (@fill e.vec (tilesFor e) q (lowerKey sk) p)) (fun c => ok {nodes := c.nodes}) := by
  rw [project_fill (v := e.vec) (t := tilesFor e)];rfl

theorem erase_boot (e : Services) (q : Thread) (x : Block64) :
    erase (boot e q x) = @Signet.from_seed (host e.base) (workers e q) x := by
  simp only [boot,before,release,unpair,Signet.from_seed,project_make]
  simp only [erase,Std.bind_assoc,bind_ok]

theorem erase_step (e : Services) (q : Thread) (s : Signet) (r x : Key) (z : Signature) :
    erase (step e q s r x z) = @Signet.sign_once (workers e q) s r x z := by
  simp only [step,before,project_both,project_forest,project_trees,unpair,Signet.sign_once]
  rfl

theorem erase_imprint (e : Services) (q : Thread) (s : Signet) (reply : Result Key) (m : S U8) :
    erase (imprint e q s reply m) = @Signet.imprint (host e.base) (workers e q) s reply m := by
  simp only [imprint,before,release,unpair,Signet.imprint,Signet.imprint_with_opt_rand,Signet.sign_from_r_x]
  simp only [← erase_step,erase,Std.bind_assoc,bind_ok]

variable {e : Services}

theorem preserve_boot (h : Matches e) (q : Thread) (hq : Live q) (k p : Seed) :
    ∃ s u, boot e q (material k p) = ok (s,u) ∧ Live u ∧ Represents Blincs.Spec.P k p s := by
  obtain ⟨s,eq,hs⟩ := Desktop.boot (B := host e.base) (w := signer e (memory q hq)) h.lib
    (h.work (memory q hq)).build k p
  obtain ⟨u,hu⟩ := restore ((erase_boot e q (material k p)).trans eq)
  refine ⟨s,u,hu,?_,hs⟩
  let sk : SKey := { sk_seed := buffer k, sk_prf := buffer (Blincs.Spec.P.prfSkPrf k p) }
  obtain ⟨c,w,hc,hw,_⟩ := built h q hq (lowerKey sk) (buffer p)
  dsimp only [sk,Blincs.Spec.P] at hc
  simp only [boot,params.ensure_init,blake3_servil_core.initialize,h.lib.init,bind_ok,
    expand (B := host e.base) h.lib,uncurry_apply_pair,hc] at hu
  rw [← stored hu];exact hw

theorem preserve_step (h : Matches e) (q : Thread) (hq : Live q) (s : Signet) (hs : Bound Blincs.Spec.P s)
    (r x : Key) (z : Signature) : ∃ y u, step e q s r x z = ok (y,u) ∧ Live u := by
  have hj := Select.slot_lt x
  have hz : params.WIRE_SALT_OFF.val = 0 := by unfold params.WIRE_SALT_OFF; rfl
  obtain ⟨b,g,hb,hl,_⟩ := write z params.WIRE_SALT_OFF 32#usize (by rw [hz];simp) (by simp)
  have read := cp b r.to_slice (by rw [hl,hz];simp)
  obtain ⟨⟨v,y⟩,wood,he,_⟩ := planted h q (lowerKey s.sk) (publicKey s.pk) (Select.slot x) (Select.indices x)
    (g r.to_slice) hj (fun i => by rw [elt,Select.indices_val];exact Select.digit_lt x i)
  obtain ⟨o,t,ht,ready,_⟩ := climbed h q hq s hs (Select.slot x) hj v y
  refine ⟨o,⟨t,wood⟩,?_,ready⟩
  dsimp only [coords] at ht
  simp only [step,sel x,bind_ok,coordinates _ hj,uncurry_apply_pair,salt_add,hb,
    Std.lift,read,coords,both,he,ht]

theorem preserve_imprint (h : Matches e) (q : Thread) (hq : Live q) (s : Signet) (hs : Bound Blincs.Spec.P s)
    (o : Key) (m : S U8) : ∃ y u, imprint e q s (ok o) m = ok (y,u) ∧ Live u ∧
      (bytes y).val = Review.Transfer.sig Blincs.Spec.P (bytes s.sk.sk_seed) (bytes s.pk.p) (bytes o) (msg m) := by
  obtain ⟨y,eq,spec⟩ := Desktop.imprint (B := host e.base) (w := signer e (memory q hq))
    h.lib h.wots (h.work (memory q hq)) s hs o m
  obtain ⟨u,hu⟩ := restore ((erase_imprint e q s (ok o) m).trans eq)
  refine ⟨y,u,hu,?_,spec⟩
  let r := Blincs.Spec.P.prfMsg (bytes s.sk.sk_prf) (bytes o) (msg m)
  let x := digest Blincs.Spec.xof Blincs.Spec.hash (bytes s.pk.p) r (msg m)
  obtain ⟨a,v,ev,hv⟩ := preserve_step h q hq s hs (buffer r) x (Std.Array.repeat 6656#usize 0#u8)
  dsimp only [x,r,Blincs.Spec.P] at ev
  simp only [imprint,randomness.Randomness.draw,bind_ok,derive (B := host e.base) h.lib,uncurry_apply_pair,ev] at hu
  rw [← stored hu];exact hv
end Source.Optimized.Loans
#print axioms Source.Optimized.Loans.erase_boot
#print axioms Source.Optimized.Loans.erase_step
#print axioms Source.Optimized.Loans.erase_imprint
#print axioms Source.Optimized.Loans.preserve_boot
#print axioms Source.Optimized.Loans.preserve_imprint
