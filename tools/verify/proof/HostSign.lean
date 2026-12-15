import HostWire
import Transfer
open Aeneas Aeneas.Std Result rust_host
open SlincsV2EndToEnd SlincsV2S1 SlincsV2Prob Sample Capped
namespace Source.Desktop

def digest (H : Short) (D : Long) (p r : Seed) (m : Msg) : Key :=
  buffer (H p (D (H p r.val tKMsg) m.val).val tHMsgFin)

theorem correct (P : Prim Msg) (k p r : Seed) (m : Msg) :
    slincsVerify P (p,keyGenTopG0 P p (P.prfWots k)) m
      (signLazyG0 P p (P.prfFors k) (P.prfWots k) r m) := by
  let uc : UserCoins Node := ⟨P.prfFors k,P.prfWots k,P.prfWots k,P.prfWots k,P.prfWots k⟩
  have h := signHybrid_verify_true P p uc 0 r m
  dsimp only at h
  have e : buildHtRoot2 P p (forsLeafHashesOf P p uc.forsSk) uc 0 = keyGenTopG0 P p uc.wotsSk := by
    unfold buildHtRoot2 keyGenTopG0
    apply congrFun (congrFun (congrArg (merkleBuild (P.htNode p 2 0)) ?_) 14) 0
    funext lf;unfold wotsPkDigitOblivious hybridWotsPk hybridWotsEnd hybridChainVal;simp
  rw [← signLazyG0_eq_full P p uc r m,e] at h
  exact h

variable {H : Short} {D : Long} [B : blincs_verify.Engine]

/-- Both keyed whole-message calls, each with the std 16 KiB dispatch. -/
theorem derive (lib : Library B H D) (sk : SKey) (pk : PKey) (o : Key) (m : S U8) :
    let r := (packed H D).prfMsg (bytes sk.sk_prf) (bytes o) (msg m)
    content.derive_r_x_from_slice sk pk o m =
      ok (buffer (n := 32#usize) r,digest H D (bytes pk.p) r (msg m)) := by
  simp only [content.derive_r_x_from_slice,params.SecretKey.derive_k_salt,
    params.PublicKey.derive_k_msg,params.PublicKey.finalize_h_msg,params.PublicKey.engine,
    make,bind_ok,Std.lift,kd,km,hf,call lib Addresses.simple.2.2.1,call lib Addresses.simple.1,
    call lib Addresses.simple.2.1,entire lib,bytes_buffer]
  rfl

variable [w : Workers]

/-- The self-check isn't assumed. Use the codec round trip, the published
    honest-signature lemma and the actual shared Rust `verify_core`. -/
theorem release (lib : Library B H D) (ots : WotsLaw B H D) (h : Steps w (packed H D))
    (s : Signet) (hs : Bound (packed H D) s) (r : Key) (m : Msg) :
    let P := packed H D; let k := bytes s.sk.sk_seed; let p := bytes s.pk.p
    let x := digest H D p (bytes r) m
    ∃ out, s.sign_from_r_x r x = ok out ∧ (bytes out).val =
      concreteEncSig (signLazyG0 P p (P.prfFors k) (P.prfWots k) (bytes r) m) := by
  intro P k p x
  obtain ⟨out,call,eq⟩ := once h s hs r x (Std.Array.repeat 6656#usize 0#u8)
  have sel : Select.decode x = P.hMsg p (bytes r) m := Select.hMsg H D p (bytes r) m
  let sig := signLazyG0 P p (P.prfFors k) (P.prfWots k) (bytes r) m
  have wire : (bytes out).val = concreteEncSig sig := by
    unfold sig
    rw [canonical,← sel]
    exact eq
  have honest := correct P k p (bytes r) m
  have view : Layout.view out = sig := by
    have a := Layout.view_dec out
    rw [wire,Wire.sig_rt sig honest.1] at a
    exact Option.some.inj a.symm
  have e : checkedRoot H D s.pk.p x out = bytes s.pk.root := by
    have he : checkedRoot H D s.pk.p x out = verifyRoot P p m (Layout.view out) := by
      have hr : (Layout.view out).rand = bytes r := by rw [view];rfl
      unfold verifyRoot
      rw [hr,← sel]; rfl
    rw [he,view,hs.root_eq]
    exact honest.2
  refine ⟨out,?_,wire⟩
  simp only [Signet.sign_from_r_x,call,bind_ok,params.PublicKey.engine,make,params.PublicKey.impl.root,
    root lib.toHashLaw ots,e,decide_true,show massert True = ok () from rfl]

/-- For every successful external response the actual default-feature API returns
    all 6,656 bytes of the published signature, not just a valid signature. -/
theorem imprint (lib : Library B H D) (ots : WotsLaw B H D) (h : Steps w (packed H D))
    (s : Signet) (hs : Bound (packed H D) s) (o : Key) (m : S U8) :
    ∃ out, s.imprint (ok o) m = ok out ∧ (bytes out).val =
      Review.Transfer.sig (packed H D) (bytes s.sk.sk_seed) (bytes s.pk.p) (bytes o) (msg m) := by
  let r := (packed H D).prfMsg (bytes s.sk.sk_prf) (bytes o) (msg m)
  obtain ⟨out,he,eq⟩ := release lib ots h s hs (buffer r) (msg m)
  rw [bytes_buffer] at he eq
  refine ⟨out,?_,?_⟩
  · simp only [Signet.imprint,randomness.Randomness.draw,bind_ok,Signet.imprint_with_opt_rand,
      derive lib,uncurry_apply_pair]
    exact he
  · unfold r at eq
    rw [hs.prf_eq] at eq
    exact eq
end Source.Desktop
#print axioms Source.Desktop.derive
#print axioms Source.Desktop.release
#print axioms Source.Desktop.imprint
