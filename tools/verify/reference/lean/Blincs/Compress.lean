/-! Seven-round BLAKE3 compression. A BLINCS call only needs the low eight
words; in particular nothing here computes an extra authenticator from the
unfolded, upper half of the XOF. `CompressProof` relates the scalar code below
to the pinned BLAKE3 specification, for arbitrary inputs and flags. -/

namespace Blincs.B3

/-- Four little-endian words. Also the internal representation of a tree node. -/
structure Row where
  x : UInt32
  y : UInt32
  z : UInt32
  w : UInt32

structure CV where
  lo : Row
  hi : Row

structure Block where
  a : Row
  b : Row
  c : Row
  d : Row

def zero : Row := ⟨0, 0, 0, 0⟩

@[inline] def xorRow (a b : Row) : Row :=
  ⟨a.x ^^^ b.x, a.y ^^^ b.y, a.z ^^^ b.z, a.w ^^^ b.w⟩

@[inline] def rot (x : UInt32) (n : Nat) : UInt32 :=
  (x >>> n.toUInt32) ||| (x <<< (32 - n).toUInt32)

@[inline] def mix (a b c d u v : UInt32) : Row :=
  let a := a + b + u
  let d := rot (d ^^^ a) 16
  let c := c + d
  let b := rot (b ^^^ c) 12
  let a := a + b + v
  let d := rot (d ^^^ a) 8
  let c := c + d
  let b := rot (b ^^^ c) 7
  ⟨a, b, c, d⟩

/-- Each mix returns a column or diagonal. Each half-round scatters its
four results back into row order. -/
@[inline] def columns (s m : Block) : Block :=
  let c0 := mix s.a.x s.b.x s.c.x s.d.x m.a.x m.a.y
  let c1 := mix s.a.y s.b.y s.c.y s.d.y m.a.z m.a.w
  let c2 := mix s.a.z s.b.z s.c.z s.d.z m.b.x m.b.y
  let c3 := mix s.a.w s.b.w s.c.w s.d.w m.b.z m.b.w
  ⟨⟨c0.x, c1.x, c2.x, c3.x⟩, ⟨c0.y, c1.y, c2.y, c3.y⟩,
   ⟨c0.z, c1.z, c2.z, c3.z⟩, ⟨c0.w, c1.w, c2.w, c3.w⟩⟩

@[inline] def diagonals (s m : Block) : Block :=
  let d0 := mix s.a.x s.b.y s.c.z s.d.w m.c.x m.c.y
  let d1 := mix s.a.y s.b.z s.c.w s.d.x m.c.z m.c.w
  let d2 := mix s.a.z s.b.w s.c.x s.d.y m.d.x m.d.y
  let d3 := mix s.a.w s.b.x s.c.y s.d.z m.d.z m.d.w
  ⟨⟨d0.x, d1.x, d2.x, d3.x⟩, ⟨d3.y, d0.y, d1.y, d2.y⟩,
   ⟨d2.z, d3.z, d0.z, d1.z⟩, ⟨d1.w, d2.w, d3.w, d0.w⟩⟩

@[inline] def round (s m : Block) : Block := diagonals (columns s m) m

@[inline] def permute (m : Block) : Block :=
  ⟨⟨m.a.z, m.b.z, m.a.w, m.c.z⟩, ⟨m.b.w, m.a.x, m.b.x, m.d.y⟩,
   ⟨m.a.y, m.c.w, m.d.x, m.b.y⟩, ⟨m.c.y, m.d.z, m.d.w, m.c.x⟩⟩

def rounds : Nat → Block → Block → Block
  | 0, s, _ => s
  | n+1, s, m => rounds n (round s m) (permute m)

@[inline] def initial (h : CV) (t : UInt64) (len flags : UInt32) : Block :=
  ⟨h.lo, h.hi, ⟨0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a⟩,
   ⟨t.toUInt32, (t >>> 32).toUInt32, len, flags⟩⟩

def compress (h : CV) (m : Block) (t : UInt64) (len flags : UInt32) : CV :=
  let v := rounds 7 (initial h t len flags) m
  ⟨xorRow v.a v.c, xorRow v.b v.d⟩

end Blincs.B3
