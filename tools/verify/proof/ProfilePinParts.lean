import MerklePair
import Rel.Intake

/-! Both downstream implementations of `SignetId::eq` compare the public
    seed *and* the root. No assumption about a signer, a verifier, or the
    cryptographic strength of the comparison. These are value equations,
    not timing claims. -/
open Aeneas Aeneas.Std Result
namespace Source.Profile.Pin
open rust_intake

private theorem digest (a b : Key) :
    rust_intake.blake3_servil_core.Hash.Insts.CoreCmpPartialEqArrayU832.eq a b = ok (decide (a = b)) :=
  Digest.compared a b

private theorem tails (a b : Leaf) :
    release.blincs.params.ct_eq_16 a b = ok (decide (a = b)) ∧
    release.blincs_verify.ct_eq_16 a b = ok (decide (a = b)) := by
  have left : release.blincs.params.ct_eq_16 = _root_.blincs_verify.ct_eq_16 := by rfl'
  have right : release.blincs_verify.ct_eq_16 = _root_.blincs_verify.ct_eq_16 := by rfl'
  rw [left,right,equal16]; simp only [bytes_inj,and_self]

private theorem fields (x : Public) :
    (Std.Array.repeat 32#usize 0#u8).from_slice (part x.to_slice 0 32) = vk0 x ∧
    (Std.Array.repeat 16#usize 0#u8).from_slice (part x.to_slice 32 (48-32)) = vk1 x := by
  constructor
  · apply restore; simp [vk0]
  · apply restore; simp [vk1]

/-- Missing either part of the check would permit changing the other
    part of the identity while retaining a match. -/
theorem host_parts (a b : Public) :
    release.blincs.params.ct_eq_48 a b =
      ok (decide (vk0 a = vk0 b) && decide (vk1 a = vk1 b)) := by
  simp (disch := simp) only [release.blincs.params.ct_eq_48,Std.lift,Std.Array.to_slice_mut,bind_ok,
    uncurry_apply_pair,leftA,rightA,valLit,cp,fields a,fields b,release.blincs.params.ct_eq_32,
    release.blake3_servil_core.Hash.from_bytes,digest,tails]

theorem standalone_parts (a b : Public) :
    release.blincs_verify.ct_eq_48 a b =
      ok (decide (vk0 a = vk0 b) && decide (vk1 a = vk1 b)) := by
  simp (disch := simp) only [release.blincs_verify.ct_eq_48,Std.lift,Std.Array.to_slice_mut,bind_ok,
    uncurry_apply_pair,leftA,rightA,valLit,cp,fields a,fields b,
    release.blake3_servil_core.Hash.from_bytes,digest,tails]

private theorem joined (a : Public) : (vk0 a).val ++ (vk1 a).val = a.val := by
  simp only [vk0,vk1,take_val,valLit,List.drop_zero,
    List.take_of_length_le (by simp : (a.val.drop 32).length ≤ 16),List.take_append_drop]

theorem identity (a b : Public) :
    (decide (vk0 a = vk0 b) && decide (vk1 a = vk1 b)) = decide (a = b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨p,r⟩; apply Std.Array.ext
    exact (joined a).symm.trans (by rw [p,r,joined])
  · rintro rfl; exact ⟨rfl,rfl⟩

theorem host_eq (a b : rust_intake.blincs.SignetId) :
    release.blincs.SignetId.Insts.CoreCmpPartialEqSignetId.eq a b = ok (decide (a.bytes = b.bytes)) := by
  simp only [release.blincs.SignetId.Insts.CoreCmpPartialEqSignetId.eq,host_parts,identity]

theorem standalone_eq (a b : rust_intake.blincs_verify.SignetId) :
    release.blincs_verify.SignetId.Insts.CoreCmpPartialEqSignetId.eq a b = ok (decide (a.bytes = b.bytes)) := by
  simp only [release.blincs_verify.SignetId.Insts.CoreCmpPartialEqSignetId.eq,standalone_parts,identity]

end Source.Profile.Pin
#print axioms Source.Profile.Pin.host_parts
#print axioms Source.Profile.Pin.standalone_parts
#print axioms Source.Profile.Pin.identity
#print axioms Source.Profile.Pin.host_eq
#print axioms Source.Profile.Pin.standalone_eq
