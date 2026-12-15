import Dual
open Aeneas Aeneas.Std Result rust_farms
open SlincsV2EndToEnd SlincsV2Prob Sample Capped
namespace Source.Desktop.Farm

/-- Ordinary consecutive compression steps, with a specified counter at the
    start of each lane. There is no reference here to WOTS, FORS or trees. -/
def iter16 (H : Short) (p : Seed) (base steps : Nat) (x : Node) : Node :=
  chainIter (fun i y => trunc H p y.val (base+i)) 0 steps x

def Strided (v : VectorOps) (H : Short) : Prop :=
  ∀ (p : Key) (src : S Leaf) (base : U64) (stride steps : U32) (out : S Leaf) (n : Nat) (f : Nat → Node),
    src.val = line n (cells f) → out.val.length = n → 0 < n → n ≤ 16384 →
    (stride.val = 1 ∨ stride.val = 4) → 0 < steps.val → steps.val ≤ 4 →
    base.val + (n-1)*stride.val + steps.val ≤ 2^58 →
    ∃ z, v.strided p src base stride steps out = ok z ∧
      z.val = line n (cells fun i => iter16 H (bytes p) (base.val + i*stride.val) steps.val (f i))

def Chains (v : VectorOps) (H : Short) : Prop :=
  ∀ (p : Key) (src : S Leaf) (base : S U64) (steps : U32) (out : S Leaf) (n : Nat)
    (f : Nat → Node) (c : Nat → Nat), src.val = line n (cells f) → base.val = line n (fun i => word (c i)) →
    out.val.length = n → 0 < n → n ≤ 64 → 0 < steps.val → steps.val ≤ 4 →
    (∀ i, i < n → c i + steps.val ≤ 2^58) →
    ∃ z, v.chains p src base steps out = ok z ∧
      z.val = line n (cells fun i => iter16 H (bytes p) (c i) steps.val (f i))

/-- The additional large 32- and 64-byte compression batches used on the
    signing path. All calls check inputs and outputs have the same length. -/
def Zipped (B : blincs_verify.Engine) (H : Short) : Prop :=
  ∀ {m : Usize} (p : Key) (src : S (A U8 m)) (cs : S U64) (out : S Leaf) (n : Nat)
    (f : Nat → A U8 m) (c : Nat → Nat), (m.val = 32 ∨ m.val = 64) →
    src.val = line n f → cs.val = line n (fun i => word (c i)) → out.val.length = n →
    0 < n → n ≤ 4096 → (∀ i, i < n → c i < 2^58) →
    ∃ z, B.many p src cs out = ok z ∧
      z.val = line n (cells fun i => trunc H (bytes p) (bytes (f i)).val (c i))

structure Bulk (v : VectorOps) (H : Short) : Prop where
  seq : Sequential v H
  prf : Consecutive v H
  stride : Strided v H
  chains : Chains v H

theorem atMost4 (x : U32) (h : x.val ≤ 4) : x ≤ core.convert.num.FromU32U8.from params.WOTS_STEPS := by
  rw [UScalar.le_equiv];unfold params.WOTS_STEPS;exact h

variable {H : Short}

theorem applyStride [v : VectorOps] (law : Strided v H) (p : Key) (n : Nat) (c : Nat)
    (stride steps : U32) (f : Nat → Node) (x y : S Leaf) (hx : x.val = line n (cells f))
    (hy : y.val.length = n) (hn : 0 < n) (bound : n ≤ 16384) (hs : stride.val = 1 ∨ stride.val = 4)
    (n0 : 0 < steps.val) (n4 : steps.val ≤ 4) (h : c + (n-1)*stride.val + steps.val ≤ 2^58) :
    ∃ z, engine.HashEngine.compress_chains_16_strided ⟨p⟩ x (word c) stride steps y = ok z ∧
      z.val = line n (cells fun i => iter16 H (bytes p) (c + i*stride.val) steps.val (f i)) := by
  have wc : (word c : U64).val = c := wval (show c < 2^64 by omega)
  obtain ⟨z,hz,eq⟩ := law p x (word c) stride steps y n f hx hy hn bound hs n0 n4 (by rwa [wc])
  have len := sameLen x y (by rw [hx,line_len,hy])
  refine ⟨z,?_,by rwa [wc] at eq⟩
  simp only [engine.HashEngine.compress_chains_16_strided,len,yes,bind_ok,Std.lift,atMost4 steps n4,
    blake3_servil_core.throughput.TreeHasher.compress_chains_16_strided_trunc16,hz]

theorem applyMany [B : blincs_verify.Engine] (law : Zipped B H) {m} (p : Key)
    (x : S (A U8 m)) (cs : S U64) (z : S Leaf) (n : Nat) (f : Nat → A U8 m) (c : Nat → Nat)
    (hm : m.val = 32 ∨ m.val = 64) (hx : x.val = line n f) (hc : cs.val = line n fun i => word (c i))
    (hz : z.val.length = n) (hn : 0 < n) (bound : n ≤ 4096) (room : ∀ i, i < n → c i < 2^58) :
    ∃ a, engine.HashEngine.compress_many ⟨p⟩ x cs z = ok a ∧
      a.val = line n (cells fun i => trunc H (bytes p) (bytes (f i)).val (c i)) := by
  obtain ⟨a,e,eq⟩ := law p x cs z n f c hm hx hc hz hn bound room
  have l0 := sameLen x z (by rw [hx,line_len,hz])
  have l1 := sameLen cs z (by rw [hc,line_len,hz])
  exact ⟨a,by simp only [engine.HashEngine.compress_many,l0,l1,yes,bind_ok,
    blake3_servil_core.throughput.TreeHasher.compress_many_at_trunc16,e],eq⟩
end Source.Desktop.Farm
#print axioms Source.Desktop.Farm.applyStride
#print axioms Source.Desktop.Farm.applyMany
