-- Extracted by private/digest_eq.py from the AArch64 asm! template in src/ct.rs.
module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std
namespace Source.Digest

abbrev Operand := Std.Array U8 32#usize

def load (p : Operand) (i : Nat) (h : i+8 ≤ 32) : BitVec 64 :=
  (core.num.U64.from_le_bytes (.from ((p.val.drop i).take 8) (by
    simp only [List.length_take,List.length_drop,p.property,UScalar.ofNatCore_val_eq];omega))).bv

def eq32 (a b : Operand) : Bool :=
  -- ldp {a0}, {a1}, [{a}]
  let a0 := load a 0 (by decide)
  let a1 := load a 8 (by decide)
  -- ldp {b0}, {b1}, [{b}]
  let b0 := load b 0 (by decide)
  let b1 := load b 8 (by decide)
  -- eor {a0}, {a0}, {b0}
  let a0 := a0 ^^^ b0
  -- eor {a1}, {a1}, {b1}
  let a1 := a1 ^^^ b1
  -- orr {a0}, {a0}, {a1}
  let a0 := a0 ||| a1
  -- ldp {a1}, {b0}, [{a}, #16]
  let a1 := load a 16 (by decide)
  let b0 := load a 24 (by decide)
  -- ldp {b1}, {t}, [{b}, #16]
  let b1 := load b 16 (by decide)
  let t := load b 24 (by decide)
  -- eor {a1}, {a1}, {b1}
  let a1 := a1 ^^^ b1
  -- eor {b0}, {b0}, {t}
  let b0 := b0 ^^^ t
  -- orr {a1}, {a1}, {b0}
  let a1 := a1 ||| b0
  -- orr {a0}, {a0}, {a1}
  let a0 := a0 ||| a1
  -- cmp {a0}, #0
  let eq := decide (a0 = 0#64)
  -- cset {out}, eq
  let out : BitVec 64 := if eq then 1#64 else 0#64
  decide (out ≠ 0#64)
end Source.Digest
