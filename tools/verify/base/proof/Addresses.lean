import Words
open Aeneas Aeneas.Std Result SlincsV2S1
namespace Source.Addresses
open blincs.params

/-- A Rust counter evaluation succeeds, has exactly the specification value
    (not just the same residue) and lies in the structured 58-bit region. -/
def At (run : Result U64) (n : Nat) : Prop :=
  run = ok (word n) ∧ (word n : U64).val = n ∧ 2^54 ≤ n ∧ n < 2^58

theorem start {r : Result U64} {n : Nat}
    (fit : 2^54 ≤ n ∧ n < 2^58) (h : ∃ a, r = ok a ∧ a.val = n) : At r n := by
  obtain ⟨a,rfl,e⟩ := h
  exact ⟨congrArg ok (asWord e), wval (by change n < 2^64; omega), fit⟩

-- Each extraction has identical semantics, by definitional equality at the
-- shared addresses. Keep the argument types (including the narrow ones).
local macro "address" f:ident d:ident : tactic => `(tactic| (
  refine start (by omega) ?_
  unfold $f:ident
  simp (disch := decide) only [shli, lift, bind_ok]
  refine ⟨_,rfl,?_⟩
  simp [IScalar.toNat, Nat.or_assoc]
  simp (disch := (try unfold $d:ident); simp [Nat.shiftLeft_eq] <;> omega) only [wval]
  simp (disch := omega) only [pack]
  unfold $d:ident
  simp only [valLit]
  omega))

theorem prfF (j : U32) (i : U8) (g : U16) (hj : j.val < 2^30) (hi : i.val < 16)
    (hg : g.val < 1024) : At (t_fors_prf j i g) (tForsPrf j.val i.val g.val) := by
  unfold tForsPrf payForsPrf
  address t_fors_prf DOM_FORS_PRF

theorem leaf (j : U32) (i : U8) (g : U16) (hj : j.val < 2^30) (hi : i.val < 16)
    (hg : g.val < 2048) : At (t_fors_leaf j i g) (tForsLeaf j.val i.val g.val) := by
  unfold tForsLeaf payForsLeaf
  address t_fors_leaf DOM_FORS_LEAF

theorem node (j : U32) (i h : U8) (u : U16) (hj : j.val < 2^30) (hi : i.val < 16)
    (hh : h.val < 16) (hu : u.val < 2048) :
    At (t_fors_node j i h u) (tForsNode j.val i.val h.val u.val) := by
  unfold tForsNode payForsNode
  address t_fors_node DOM_FORS_NODE

theorem foldF (j : U32) (v q : U8) (hj : j.val < 2^30) (hv : v.val < 4) (hq : q.val < 4) :
    At (t_fors_quad j v q) (tForsQuad j.val v.val q.val) := by
  unfold tForsQuad payForsQuad
  address t_fors_quad DOM_FORS_QUAD

theorem prfW (l : U8) (t : U32) (b : U16) (p : U8) (hl : l.val < 3) (ht : t.val < 2^22)
    (hb : b.val < 2^14) (hp : p.val < 32) :
    At (t_wots_prf l t b p) (tWotsPrf l.val t.val b.val p.val) := by
  unfold tWotsPrf payWotsPrf
  address t_wots_prf DOM_WOTS_PRF

theorem chain (l : U8) (t : U32) (b : U16) (c s : U8) (hl : l.val < 3) (ht : t.val < 2^22)
    (hb : b.val < 2^14) (hc : c.val < 64) (hs : s.val < 4) :
    At (t_wots_chain l t b c s) (tWotsCh l.val t.val b.val c.val s.val) := by
  unfold tWotsCh payWotsCh
  address t_wots_chain DOM_WOTS_CHAIN

theorem foldW (l : U8) (t : U32) (b : U16) (v q : U8) (hl : l.val < 3) (ht : t.val < 2^22)
    (hb : b.val < 2^14) (hv : v.val < 4) (hq : q.val < 16) :
    At (t_wots_quad l t b v q) (tWotsQuad l.val t.val b.val v.val q.val) := by
  unfold tWotsQuad payWotsQuad
  address t_wots_quad DOM_WOTS_QUAD

theorem ht (l : U8) (t : U32) (h : U8) (u : U16) (hl : l.val < 3) (ht : t.val < 2^22)
    (hh : h.val < 16) (hu : u.val < 2^14) :
    At (t_ht_node l t h u) (tHtNode l.val t.val h.val u.val) := by
  unfold tHtNode payHtNode
  address t_ht_node DOM_HT_NODE

theorem simple : At t_k_msg tKMsg ∧ At t_h_msg_fin tHMsgFin ∧
    At t_kdf_salt tKdfSalt ∧ At t_sk_prf tSkPrf := by
  unfold At
  repeat' first | apply And.intro | rfl' | decide

/-- The eight standalone implementations and the corresponding eight host
    implementations agree extensionally even outside the specified domains. -/
theorem shared :
    blincs_verify.t_k_msg = t_k_msg ∧ blincs_verify.t_h_msg_fin = t_h_msg_fin ∧
    blincs_verify.t_fors_leaf = t_fors_leaf ∧ blincs_verify.t_fors_node = t_fors_node ∧
    blincs_verify.t_fors_quad = t_fors_quad ∧ blincs_verify.t_wots_chain = t_wots_chain ∧
    blincs_verify.t_wots_quad = t_wots_quad ∧ blincs_verify.t_ht_node = t_ht_node :=
  by repeat' first | apply And.intro | rfl'
end Source.Addresses

#print axioms Source.Addresses.prfF
#print axioms Source.Addresses.leaf
#print axioms Source.Addresses.node
#print axioms Source.Addresses.foldF
#print axioms Source.Addresses.prfW
#print axioms Source.Addresses.chain
#print axioms Source.Addresses.foldW
#print axioms Source.Addresses.ht
#print axioms Source.Addresses.simple
#print axioms Source.Addresses.shared
