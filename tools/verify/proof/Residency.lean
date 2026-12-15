import Headers
open Aeneas Aeneas.Std Result rust_host
open SlincsV2EndToEnd SlincsV2Prob Sample Capped
namespace Source.Optimized.Loans
open Desktop
noncomputable section

/-- Allocate the key handles in order. All users and then all queries share
    the same two scratch values. This is the single-thread value semantics:
    no allocator, OS TLS, reentrancy or cross-thread scheduling theorem. -/
def populate (e : Services) : (U : Nat) → (Fin U → Seed) → (Fin U → Seed) → Thread →
    Option ((Fin U → Signet) × Thread)
  | 0, _, _, q => some (Fin.elim0,q)
  | U+1, k, p, q =>
    match done? (generate e q (material (k 0) (p 0))) with
    | none => none
    | some (s,u) =>
      match populate e U (fun i => k i.succ) (fun i => p i.succ) u with
      | none => none
      | some (tail,v) => some (Fin.cons (α := fun _ => Signet) (rust_issue.unpack s) tail,v)

variable {U n per : Nat} {e : Services}

abbrev Strategy (U : Nat) := OracleStrat (Review.Transfer.Query U) Review.Transfer.Raw (Review.Transfer.Output U)

/-- The signet is immutable, not cloned or rebuilt on each call. The *returned*
    workspaces from `imprint` become the next query's inputs regardless of user. -/
def play (e : Services) (h64 : System.Platform.numBits = 64) (bank : Fin U → Signet) (o : Nat → Seed) :
    Thread → Nat → Review.Transfer.Log U → Strategy U → Option (Review.Transfer.Result U × Thread)
  | q, i, l, .done out => some (((i,l),out),q)
  | q, i, l, .ask x next =>
    match done? (imprint e q (bank x.1) (ok (buffer (o i))) (mSlice h64 x.2)) with
    | none => none
    | some (sig,u) =>
      let reply := issued sig
      play e h64 bank o u (i+1) ((x,reply)::l) (next reply)

theorem prepared (h : Matches e) (k p : Fin U → Seed) (q : Thread) (hq : Live q) :
    ∃ bank u, populate e U k p q = some (bank,u) ∧ Live u ∧
      ∀ i, Represents Blincs.Spec.P (k i) (p i) (bank i) := by
  induction U generalizing q with
  | zero => exact ⟨Fin.elim0,q,rfl,hq,fun i => Fin.elim0 i⟩
  | succ U ih =>
    obtain ⟨s,v,hb,_,hv,hs⟩ := preserve_generate h q hq (k 0) (p 0)
    obtain ⟨tail,u,he,hu,ht⟩ := ih (fun i => k i.succ) (fun i => p i.succ) v hv
    refine ⟨Fin.cons (α := fun _ => Signet) (rust_issue.unpack s) tail,u,?_,hu,?_⟩
    · rw [populate,hb,success];simp only [he]
    · intro i
      cases i using Fin.cases with
      | zero => exact hs
      | succ j => simpa only [Fin.cons_succ] using ht j

def reference (k p : Fin U → Seed) (i : Fin U) : Blincs.Game.State :=
  (Blincs.material (k i) (p i),Blincs.B3.buffer (Blincs.Spec.pk (k i) (p i)))

theorem log (h : Matches e) (h64 : System.Platform.numBits = 64) (k p : Fin U → Seed) (o : Nat → Seed)
    (bank : Fin U → Signet) (hb : ∀ i, Represents Blincs.Spec.P (k i) (p i) (bank i))
    (q : Thread) (hq : Live q) (i : Nat) (l : Review.Transfer.Log U) (a : Strategy U) :
    ∃ u, play e h64 bank o q i l a =
      some (runOracle (logOracle (fun j (x : Review.Transfer.Query U) =>
        Review.Transfer.sig Blincs.Spec.P (k x.1) (p x.1) (o j) x.2)) (i,l) a,u) ∧ Live u := by
  induction a generalizing q i l with
  | done out => exact ⟨q,rfl,hq⟩
  | ask x next ih =>
    obtain ⟨y,v,call,hv,wire⟩ := preserve_imprint h q hq (bank x.1) (hb x.1).toBound
      (buffer (o i)) (mSlice h64 x.2)
    rw [(hb x.1).secret,(hb x.1).pub,bytes_buffer,msg_mSlice] at wire
    simp only [play,call,success,emitted,wire,runOracle,logOracle]
    exact ih _ v hv _ _

/-- Same counter, all user/message/signature records and the same adaptive
    output, not just the same success probability. Also returns a live pool. -/
theorem transcript (h : Matches e) (h64 : System.Platform.numBits = 64)
    (k p : Fin U → Seed) (o : Nat → Seed) (q : Thread) (hq : Live q)
    (a : ByteAdv U Msg) :
    ∃ bank v r u, populate e U k p q = some (bank,v) ∧ Live v ∧
      (∀ i, published e (bank i) = Blincs.Game.api.vk (reference k p i)) ∧
      play e h64 bank o v 0 [] (a (fun i => published e (bank i))) = some (r,u) ∧ Live u ∧
      Review.Transfer.execute Blincs.Game.api o (reference k p) 0 []
        (a (fun i => Blincs.Game.api.vk (reference k p i))) = some r := by
  obtain ⟨bank,v,start,hv,hb⟩ := prepared h k p q hq
  have same : ∀ i, published e (bank i) = Blincs.Game.api.vk (reference k p i) := fun i =>
    (exported h _ _ _ (hb i)).trans (Blincs.Game.refines.vk (k i) (p i) _ rfl).symm
  obtain ⟨u,hu,live⟩ := log h h64 k p o bank hb v hv 0 [] (a (fun i => Blincs.Game.api.vk (reference k p i)))
  have eq := Review.Transfer.trace Blincs.Game.refines k p o (reference k p) (fun _ => rfl) 0 []
    (a (fun i => Blincs.Game.api.vk (reference k p i)))
  exact ⟨bank,v,_,u,start,hv,same,by rw [funext same];exact hu,live,eq⟩
end
end Source.Optimized.Loans
#print axioms Source.Optimized.Loans.prepared
#print axioms Source.Optimized.Loans.log
#print axioms Source.Optimized.Loans.transcript
