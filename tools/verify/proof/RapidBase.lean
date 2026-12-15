import Rapid.Funs
import AllTiles
open Aeneas Aeneas.Std Result ControlFlow rust_rapid SlincsV2S1
open SlincsV2Prob.Sample SlincsV2Prob.Capped
namespace Source.Fast

def Job.base (j : Job) : U64 := word (tWotsCh j.l.val j.t j.u 0 0)

theorem Job.baseAddress (j : Job) : params.t_wots_chain (word j.l.val) (word j.t) (word j.u) 0#u8 0#u8 =
    ok j.base := by
  have l := wval (t := .U8) (n := j.l.val) (by change _ < 256;omega)
  have t := wval (t := .U32) (n := j.t) (by have := j.ht;change _ < 2^32;omega)
  have u := wval (t := .U16) (n := j.u) (by have := j.hu;change _ < 2^16;omega)
  rw [params.t_wots_chain,(Addresses.chain _ _ _ _ _ (by rw [l];exact j.l.isLt) (by rw [t];exact j.ht)
    (by rw [u];exact j.hu) (by simp) (by simp)).1,l,t,u,valLit];rfl

theorem Job.shift (j : Job) (k : Nat) :
    (core.convert.num.FromU64U8.from (get j.a k) <<< 2#i32) = ok (word ((j.dest k).val * 4) : U64) := by
  rw [shli _ _ (by decide) (by decide),core.convert.num.FromU64U8.from_val_eq,Nat.shiftLeft_eq]
  rfl

/-- The host hoists the constant prefix of the address: a separate proof
    from the standalone kernel's per-chain call to `t_wots_chain`. -/
theorem Job.pack0 (j : Job) (k : Nat) :
    (j.base ||| (word ((j.dest k).val * 4) : U64)) = word (j.counter k 0) := by
  have := j.ht;have := j.hu;have := j.l.isLt;have := (j.dest k).isLt
  let x := 9*2^46+j.l.val*2^36+j.t*2^14+j.u
  have e : tWotsCh j.l.val j.t j.u 0 0 = x <<< 8 := by unfold x tWotsCh payWotsCh;rw [Nat.shiftLeft_eq];omega
  have wx := wval (t := .U64) (n := tWotsCh j.l.val j.t j.u 0 0) (by
    unfold tWotsCh payWotsCh;change _ < 2^64;omega)
  apply asWord
  rw [UScalar.val_or,base,wx,e,wval (by change _ < 2^64;omega),Source.pack x 8 _ (by omega),
    counter,Review.Wots.addrChain _ _ _ j.ht j.hu _ _ (by decide)]
  unfold x tWotsCh payWotsCh;omega

theorem Job.packD (j : Job) (k : Nat) (d : U64) (hd : d.val < 4) :
    ((word (j.counter k 0) : U64) ||| d) = word (j.counter k d.val) := by
  let x := 9*2^52+j.l.val*2^42+j.t*2^20+j.u*2^6+(j.dest k).val
  have e : j.counter k 0 = x <<< 2 := by
    rw [counter,Review.Wots.addrChain _ _ _ j.ht j.hu _ _ (by decide),Nat.shiftLeft_eq]
    unfold x tWotsCh payWotsCh;omega
  apply asWord
  rw [UScalar.val_or,wval (by have := j.ctrSmall k 0 (by decide);change _ < 2^64;omega),
    e,Source.pack x 2 _ hd,counter,Review.Wots.addrChain _ _ _ j.ht j.hu _ _ hd]
  unfold x tWotsCh payWotsCh;omega

/-- Model the two explicit asserts of HashEngine::compress_many *by using
    that exact extracted function*, not by erasing them from the wave proof. -/
@[instance_reducible] def checked (b : blincs_verify.Engine) : blincs_verify.Engine :=
  {b with many := fun {n} p => @rust_host.engine.HashEngine.compress_many b n ⟨p⟩}

theorem checkedLaw {H : Short} {b : blincs_verify.Engine} (h : ManyLaw b H) : ManyLaw (checked b) H := by
  intro n p x c d width hx hc hn room
  obtain ⟨y,e,r⟩ := h p x c d width hx hc hn room
  refine ⟨y,?_,r⟩
  change @rust_host.engine.HashEngine.compress_many b n ⟨p⟩ x c d = ok y
  simp only [rust_host.engine.HashEngine.compress_many,Desktop.Farm.sameLen x d (hx.trans hc),
    Desktop.Farm.sameLen c d hc,affirm,bind_ok,
    rust_host.blake3_servil_core.throughput.TreeHasher.compress_many_at_trunc16,e]

theorem checkedCall [b : blincs_verify.Engine] (p : Key) {n : Usize} (x : S (A U8 n)) (c : S U64) (d : S Leaf) :
    engine.HashEngine.compress_many ⟨p⟩ x c d = (checked b).many p x c d := rfl
end Source.Fast
#print axioms Source.Fast.Job.pack0
#print axioms Source.Fast.Job.packD
#print axioms Source.Fast.checkedLaw
