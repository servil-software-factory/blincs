import Blincs.Compress

/-! Total keyed BLAKE3, without a hash backend. Short structured calls address
one root-output block directly; `keyed` handles arbitrary messages. A message
is never materialized as a list of chunks. -/
namespace Blincs.B3

@[inline] def fromBytes (a b c d : UInt8) : UInt32 :=
  a.toUInt32 ||| (b.toUInt32 <<< 8) ||| (c.toUInt32 <<< 16) ||| (d.toUInt32 <<< 24)

/-- Short blocks have *zero* padding, including the block of an empty chunk. -/
@[inline] def padded (b : ByteArray) (i : Nat) : UInt8 :=
  if h : i < b.size then b[i] else 0

def load (b : ByteArray) (pos : Nat) : UInt32 :=
  fromBytes (padded b pos) (padded b (pos+1)) (padded b (pos+2)) (padded b (pos+3))

def rowAt (b : ByteArray) (pos : Nat) : Row :=
  ⟨load b pos, load b (pos+4), load b (pos+8), load b (pos+12)⟩

def keyAt (b : ByteArray) (pos : Nat) : CV := ⟨rowAt b pos, rowAt b (pos+16)⟩

def blockAt (b : ByteArray) (pos : Nat) : Block :=
  ⟨rowAt b pos, rowAt b (pos+16), rowAt b (pos+32), rowAt b (pos+48)⟩

def buffer (bs : List UInt8) : ByteArray := ⟨bs.toArray⟩

def le (w : UInt32) : List UInt8 :=
  [w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8]

def Row.bytes (r : Row) : List UInt8 := le r.x ++ le r.y ++ le r.z ++ le r.w

def CV.bytes (h : CV) : List UInt8 := h.lo.bytes ++ h.hi.bytes

/-- Exactly the structured call shapes of BLINCS: 0, 16, 32 and 64 bytes.
Each asks only for bytes 0..31 of output block `t` (or its low 16 bytes). -/
def empty (k : CV) (t : Nat) : CV := compress k ⟨zero,zero,zero,zero⟩ t.toUInt64 0 27

def single (k : CV) (a : Row) (t : Nat) : Row :=
  (compress k ⟨a,zero,zero,zero⟩ t.toUInt64 16 27).lo

def pair (k : CV) (a b : Row) (t : Nat) : CV :=
  compress k ⟨a,b,zero,zero⟩ t.toUInt64 32 27

def quad (k : CV) (a b c d : Row) (t : Nat) : Row :=
  (compress k ⟨a,b,c,d⟩ t.toUInt64 64 27).lo

def chunkFlags (j blocks : Nat) : UInt32 :=
  16 ||| (if j = 0 then 1 else 0) ||| (if j + 1 = blocks then 2 else 0)

/-- A root uses output counter zero, and sets ROOT on the last block only. -/
def chunk (k : CV) (b : ByteArray) (i : Nat) (root : Bool) : CV :=
  let n := max 1 ((b.size + 63) / 64)
  let last := n - 1
  let h := (List.range last).foldl (fun cv j =>
    compress cv (blockAt b (64*j)) i.toUInt64 64 (chunkFlags j n)) k
  compress h (blockAt b (64*last)) (if root then 0 else i.toUInt64)
    (b.size - 64*last).toUInt32 (chunkFlags last n ||| (if root then 8 else 0))

/-- Visit the largest full left subtree first. Recurse on indices, never on
mutable or prefilled buffers. The number of live subtree results is logarithmic. -/
def tree (k : CV) (msg : ByteArray) (start n : Nat) (root : Bool) : CV :=
  if n ≤ 1 then
    chunk k (msg.extract (1024*start) (1024*(start+1))) start root
  else
    let split := 2^(n-1).log2
    let l := tree k msg start split false
    let r := tree k msg (start+split) (n-split) false
    compress k ⟨l.lo, l.hi, r.lo, r.hi⟩ 0 64 (if root then 28 else 20)
termination_by n
decreasing_by
  · have := Nat.log2_self_le (n := n-1) (by omega); omega
  · have := Nat.two_pow_pos (n-1).log2; omega

def keyed (k : CV) (msg : ByteArray) : CV :=
  tree k msg 0 (max 1 ((msg.size + 1023) / 1024)) true

end Blincs.B3
