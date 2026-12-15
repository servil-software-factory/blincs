import Guards
import Harden.Funs
import FastArray

/-! Signing with `glitch-hardening`. Prove the check on arbitrary (even
    different) input arrays, not just on two copies of a deterministic
    signing computation. This is a value property of the extracted Rust. -/
open Aeneas Aeneas.Std Result ControlFlow rust_harden
namespace Source.Hardening

set_option maxRecDepth 12000 in
private theorem wire : params.IMPRINT_LEN = ok 6656#usize := by
  simp only [params.IMPRINT_LEN,params.WIRE_L2_AUTH_OFF,params.WIRE_L2_WOTS_OFF,
    params.WIRE_L1_AUTH_OFF,params.WIRE_L1_WOTS_OFF,params.WIRE_L0_AUTH_OFF,
    params.WIRE_L0_WOTS_OFF,params.WIRE_FORS_OFF,params.WIRE_SALT_OFF,params.SALT_LEN,
    params.FORS_SECTION_LEN,params.FORS_RECORD_LEN,params.FORS_K,params.FORS_A,
    params.WOTS_LAYER_LEN,params.WOTS_LEN,params.H_L2,params.H_L1,params.H_L0,params.N,
    size_add 0#usize 32#usize 32#usize rfl,size_add 1#usize 11#usize 12#usize rfl,
    size_mul 12#usize 16#usize 192#usize rfl,size_mul 16#usize 192#usize 3072#usize rfl,
    size_mul 64#usize 16#usize 1024#usize rfl,size_mul 8#usize 16#usize 128#usize rfl,
    size_mul 14#usize 16#usize 224#usize rfl,size_add 32#usize 3072#usize 3104#usize rfl,
    size_add 3104#usize 1024#usize 4128#usize rfl,size_add 4128#usize 128#usize 4256#usize rfl,
    size_add 4256#usize 1024#usize 5280#usize rfl,size_add 5280#usize 128#usize 5408#usize rfl,
    size_add 5408#usize 1024#usize 6432#usize rfl,size_add 6432#usize 224#usize 6656#usize rfl,bind_ok]

private theorem accum (d a b : U8) : (d ||| (a ^^^ b)) = 0#u8 ↔ d = 0#u8 ∧ a = b := by
  simp only [U8.eq_equiv_bv_eq]
  change (d.bv ||| (a.bv ^^^ b.bv)) = 0#8 ↔ d.bv = 0#8 ∧ a.bv = b.bv
  rw [BitVec.or_eq_zero_iff,BitVec.xor_eq_zero_iff]

private theorem suffix (a b : Signature) (r k : Nat) (d : U8) (len : k + r = 6656) :
    ∃ z, Signet.sign_from_r_x_loop (Fast.spanR k 6656) a b d = ok z ∧
      (z = 0#u8 ↔ d = 0#u8 ∧ ∀ i : Fin 6656, k ≤ i.val → elt a i = elt b i) := by
  induction r generalizing k d with
  | zero =>
    have : k = 6656 := by omega
    subst k
    refine ⟨d,?_,⟨fun h => ⟨h,fun i hi => by omega⟩,And.left⟩⟩
    rw [Signet.sign_from_r_x_loop,loop.eq_1]
    simp only [uncurry_apply_pair,Signet.sign_from_r_x_loop.body,Fast.stop,bind_ok]
  | succ r ih =>
    have hk : k < 6656 := by omega
    let j : Fin 6656 := ⟨k,hk⟩
    have hj : (word k : Usize).val = j.val := wval (small (by omega))
    obtain ⟨z,run,hz⟩ := ih (k+1) (d ||| (elt a j ^^^ elt b j)) (by omega)
    refine ⟨z,?_,?_⟩
    · have step : Signet.sign_from_r_x_loop.body a b (Fast.spanR k 6656) d =
          ok (cont (Fast.spanR (k+1) 6656,d ||| (elt a j ^^^ elt b j))) := by
        simp only [Signet.sign_from_r_x_loop.body,Fast.next k 6656 hk (by decide),
          uncurry_apply_pair,read_elt a _ j hj,read_elt b _ j hj,bind_ok,Std.lift]
      rw [Signet.sign_from_r_x_loop,loop.eq_1]
      simp only [step,bind_ok]
      exact run
    · rw [hz,accum]
      constructor
      · rintro ⟨⟨hd,first⟩,rest⟩
        refine ⟨hd,fun i hi => ?_⟩
        by_cases e : i.val = k
        · exact (show i = j from Fin.ext e) ▸ first
        · exact rest i (by omega)
      · rintro ⟨hd,all⟩
        exact ⟨⟨hd,all j le_rfl⟩,fun i hi => all i (by omega)⟩

/-- Total execution of the extracted comparison, zero exactly on equality
    of all 6656 bytes. No assumption on the signer's two replies. -/
theorem compare (a b : Signature) :
    ∃ d, Signet.sign_from_r_x_loop ⟨0#usize,6656#usize⟩ a b 0#u8 = ok d ∧
      (d = 0#u8 ↔ a = b) := by
  obtain ⟨d,h,hd⟩ := suffix a b 6656 0 0#u8 rfl
  refine ⟨d,?_,?_⟩
  · simp only [Fast.spanR,sz (i := 0) (by decide),sz (i := 6656) (by decide)] at h
    exact h
  · rw [hd]
    constructor
    · exact fun h => arr_eq fun i => h.2 i (Nat.zero_le _)
    · rintro rfl; exact ⟨rfl,fun _ _ => rfl⟩

variable [gate : ReleaseOps]

/-- Name the exact continuation after the two `sign_once` calls so the
    replies can vary independently. `split_sign` checks this factorization
    by definitional equality with the unmodified extraction. -/
noncomputable def after (s : Signet) (x : Key) (a b : Signature) : Result Signature := do
  let second ← core.hint.black_box b
  let n ← params.IMPRINT_LEN
  let diff ← Signet.sign_from_r_x_loop ⟨0#usize,n⟩ a second 0#u8
  let left ← core.hint.black_box diff
  if left = 0#u8 then
    let eng ← params.PublicKey.engine s.pk .OnCore
    let root ← params.PublicKey.impl.root s.pk
    let accepted ← one_time.verify_core eng root x a
    massert accepted
    ok a
  else
    let _ ← core.fmt.Arguments.from_str (toStr "BLINCS glitch-hardening: two signing passes disagreed")
    fail .panic

theorem split_sign (s : Signet) (r x : Key) : s.sign_from_r_x r x = (do
    let a ← s.sign_once r x (Std.Array.repeat 6656#usize 0#u8)
    let b ← s.sign_once r x (Std.Array.repeat 6656#usize 0#u8)
    after s x a b) := by rfl

/-- Any differing pair panics, regardless of the verifier. Equal arrays
    still have to pass the self-check on the first array. -/
theorem gate_reply (s : Signet) (x : Key) (a b : Signature) :
    after s x a b = if a = b then (do
      let accepted ← one_time.verify_core ⟨s.pk.p⟩ s.pk.root x a
      massert accepted
      ok a) else fail .panic := by
  obtain ⟨d,run,zero⟩ := compare a b
  simp only [after,core.hint.black_box,wire,run,bind_ok,zero,
    params.PublicKey.engine,engine.HashEngine.new,params.PublicKey.impl.root,
    blake3_servil_core.throughput.TreeHasher.new,blake3_servil_core.throughput.TreeHasher.on_this_core,
    blincs_verify.blake3_servil_core.throughput.TreeHasher.on_this_core,core.fmt.Arguments.from_str]
  split
  · rfl
  · erw [bind_ok]

theorem disagree (s : Signet) (x : Key) (a b : Signature) (h : a ≠ b) :
    after s x a b = fail .panic := by rw [gate_reply,ite_eq_right h]

/-- In the pure model an identical invocation of a worker has the same
    reply. The two-pass version then has exactly the ordinary result. -/
theorem ordinary_result (s : Signet) (r x : Key) :
    s.sign_from_r_x r x = (ordinary s).sign_from_r_x r x := by
  rw [split_sign]
  simp only [rust_barrier.Signet.sign_from_r_x,rust_barrier.params.PublicKey.engine,
    rust_barrier.engine.HashEngine.new,rust_barrier.params.PublicKey.impl.root,
    rust_barrier.blake3_servil_core.throughput.TreeHasher.new,
    rust_barrier.blake3_servil_core.throughput.TreeHasher.on_this_core,
    blincs_verify.blake3_servil_core.throughput.TreeHasher.on_this_core,bind_ok,
    gate_reply,Signet.sign_once,rust_barrier.Signet.sign_once]
  cases gate.sign (rust_barrier.toHost (ordinary s)) r x (Std.Array.repeat 6656#usize 0#u8) with
  | ret y => simp only [bind_ok,↓reduceIte]; rfl
  | vis eff k =>
    rw [bind_vis,bind_vis]
    congr 1; funext u; cases eff; cases u
  | div => rw [bind_div,bind_div]

theorem public_result (s : Signet) (draw : Result Key) (m : S U8) :
    s.imprint draw m = (ordinary s).imprint draw m := by
  simp only [Signet.imprint,rust_barrier.Signet.imprint,Signet.imprint_with_opt_rand,
    rust_barrier.Signet.imprint_with_opt_rand,ordinary_result]
  rfl

theorem imprint_checked (s : Signet) (draw : Result Key) (m : S U8) (y : Signature) :
    s.imprint draw m = ok y ↔
      ∃ o r x, draw = ok o ∧ content.derive_r_x_from_slice s.sk s.pk o m = ok (r,x) ∧
        s.sign_once r x (Std.Array.repeat 6656#usize 0#u8) = ok y ∧
        one_time.verify_core ⟨s.pk.p⟩ s.pk.root x y = ok true := by
  rw [public_result,Guards.imprint_checked]
  rfl

end Source.Hardening
#print axioms Source.Hardening.compare
#print axioms Source.Hardening.split_sign
#print axioms Source.Hardening.gate_reply
#print axioms Source.Hardening.disagree
#print axioms Source.Hardening.public_result
#print axioms Source.Hardening.imprint_checked
