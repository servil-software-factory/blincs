import KeyLoad
open Aeneas Aeneas.Std Result rust_office
namespace Source.Hardware

/-- Functional bridge for the eight little-endian words presented to the
    lower hash operations. This is not a native pointer re-interpretation. -/
def key (w : Words) : Key := table fun i =>
  let j : Fin 8 := ⟨i.val/4,by have h : i.val < 32 := i.isLt;omega⟩
  word ((elt w j).val / 2^(8*(i.val%4)))

theorem atByte (a : List U8) (i : Nat) (h : i < a.length) :
    (word (le a / 2^(8*i)) : U8) = a[i] := by
  rw [← le_drop,List.drop_eq_getElem_cons h,le_cons]
  apply UScalar.eq_of_val_eq
  rw [valWord,show 2^UScalarTy.U8.numBits = 256 by rfl,Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (a[i]).hBounds

theorem key_cv (p : Key) : key (cv p) = p := by
  apply arr_eq
  intro i
  have hi : i.val < 32 := i.isLt
  have valid : i.val%4 < ((p.val.drop (i.val/4*4)).take 4).length := by
    rw [List.length_take,List.length_drop,show p.val.length = 32 from p.property];omega
  simp only [key,elt_table,cv_le]
  rw [atByte _ _ valid,List.getElem_take,List.getElem_drop]
  unfold elt
  congr 1;omega

theorem keyed : KEYED_HASH = ok 16#u8 := by
  unfold KEYED_HASH
  rw [shli _ _ (by decide) (by decide)];rfl'

def engine (p : Key) (onCore : Bool) : throughput.TreeHasher := {
  domain := { key := cv p, flags := 16#u8 }, on_this_core := onCore }

theorem constructor (p : Key) : throughput.TreeHasher.new (.Keyed p) = ok (engine p false) := by
  simp only [throughput.TreeHasher.new,domain.Domain.from_mode,words,keyed,bind_ok,engine]

theorem on_core (p : Key) (b : Bool) :
    throughput.TreeHasher.impl.on_this_core (engine p b) = ok (engine p true) := rfl

theorem hash_bytes (k : Key) : Hash.as_bytes k = ok k ∧ Hash.from_bytes k = ok k := ⟨rfl,rfl⟩
end Source.Hardware
#print axioms Source.Hardware.key_cv
#print axioms Source.Hardware.constructor
#print axioms Source.Hardware.on_core
