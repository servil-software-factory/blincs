import Blincs.Hash
import Blincs.CompressProof

/-! Exact word/byte conversions, including BLAKE3's zero padding. No bit-vector
solver or external evaluation is needed for these two inverse laws. -/
namespace Blincs.B3
open Blake3

private theorem unpack (a b c d : UInt8) : le (fromBytes a b c d) = [a,b,c,d] := by
  simp only [le, List.cons.injEq]
  refine ⟨?_, ?_, ?_, ?_, trivial⟩ <;>
    apply UInt8.toBitVec_inj.mp <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp (disch := omega) [fromBytes, decide_eq_true, decide_eq_false]

private theorem pack (w : UInt32) :
    fromBytes w.toUInt8 (w >>> 8).toUInt8 (w >>> 16).toUInt8 (w >>> 24).toUInt8 = w := by
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fromBytes, UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt32.toBitVec_shiftRight,
    UInt8.toBitVec_toUInt32, UInt32.toBitVec_toUInt8, BitVec.getLsbD_or,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft']
  by_cases h : i < 8
  · simp (disch := omega) [decide_eq_true]
  by_cases h' : i < 16
  · simp (disch := omega) [decide_eq_true, decide_eq_false]
  by_cases h'' : i < 24 <;> simp (disch := omega) [decide_eq_true, decide_eq_false]

@[simp] theorem buffer_list (xs : List UInt8) : (buffer xs).data.toList = xs :=
  List.toList_toArray

@[simp] theorem buffer_size (xs : List UInt8) : (buffer xs).size = xs.length :=
  List.size_toArray

@[simp] theorem buffer_data (b : ByteArray) : buffer b.data.toList = b := by
  cases b; simp [buffer]

@[simp] theorem row_len (a : Row) : a.bytes.length = 16 := rfl
@[simp] theorem cv_len (k : CV) : k.bytes.length = 32 := rfl

theorem padded_list (xs : List UInt8) (i : Nat) :
    padded (buffer xs) i = xs[i]?.getD 0 := by
  change xs.toArray.getD i 0 = _
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray]

/-- The reference `get!` denotes the default byte for an out-of-range index
in Lean's logic. Our executable uses a bounds test, not a runtime panic. -/
private theorem padded_eq (b : ByteArray) (i : Nat) : padded b i = b.get! i := by
  cases b
  rw [ByteArray.get!, Array.getElem!_eq_getD]
  rfl

private theorem words_eq (b : ByteArray) (start n : Nat) :
    wordsLE b start n = Vector.ofFn (fun i : Fin n => load b (start+4*i.val)) := by
  unfold wordsLE
  apply congrArg Vector.ofFn
  funext i
  simp only [load, fromBytes, padded_eq, Nat.add_zero, Nat.mul_zero,
    show (0 : Nat).toUInt32 = 0 by rfl, UInt32.shiftLeft_zero]
  rfl

theorem keyAt_eq (b : ByteArray) (i : Nat) : (keyAt b i).vec = wordsLE b i 8 := by
  rw [words_eq]; rfl

theorem blockAt_eq (b : ByteArray) (i : Nat) : (blockAt b i).vec = wordsLE b i 16 := by
  rw [words_eq]; rfl

theorem bytes_eq (c : CV) : c.bytes = (bytesLE c.vec.toList).data.toList := by
  unfold bytesLE; rw [List.toList_toArray]; rfl

theorem rowAt_padded (b : ByteArray) (pos : Nat) :
    (rowAt b pos).bytes = List.ofFn (fun i : Fin 16 => padded b (pos+i.val)) := by
  simp only [rowAt, load, Row.bytes, unpack]
  rfl

theorem rowAt_bytes {xs : List UInt8} (hx : xs.length = 16) :
    (rowAt (buffer xs) 0).bytes = xs := by
  rw [rowAt_padded]
  apply List.ext_getElem
  · simp [hx]
  · intro i _ hi
    rw [List.getElem_ofFn]; simp [padded_list, List.getElem?_eq_getElem hi]

theorem keyAt_bytes {xs : List UInt8} (hx : xs.length = 32) :
    (keyAt (buffer xs) 0).bytes = xs := by
  have e (b : ByteArray) : (keyAt b 0).bytes = List.ofFn (fun i : Fin 32 => padded b i.val) := by
    rw [keyAt, CV.bytes, rowAt_padded, rowAt_padded]; rfl
  rw [e]
  apply List.ext_getElem
  · simp [hx]
  · intro i _ hi
    rw [List.getElem_ofFn]; simp [padded_list, List.getElem?_eq_getElem hi]

private theorem row_head (r : Row) (tail : List UInt8) :
    rowAt (buffer (r.bytes ++ tail)) 0 = r := by
  simp only [rowAt, load, padded_list]
  suffices Row.mk
      (fromBytes r.x.toUInt8 (r.x >>> 8).toUInt8 (r.x >>> 16).toUInt8 (r.x >>> 24).toUInt8)
      (fromBytes r.y.toUInt8 (r.y >>> 8).toUInt8 (r.y >>> 16).toUInt8 (r.y >>> 24).toUInt8)
      (fromBytes r.z.toUInt8 (r.z >>> 8).toUInt8 (r.z >>> 16).toUInt8 (r.z >>> 24).toUInt8)
      (fromBytes r.w.toUInt8 (r.w >>> 8).toUInt8 (r.w >>> 16).toUInt8 (r.w >>> 24).toUInt8) = r from this
  rw [pack, pack, pack, pack]

private theorem row_skip (a : Row) (tail : List UInt8) (i : Nat) :
    rowAt (buffer (a.bytes ++ tail)) (16+i) = rowAt (buffer tail) i := by
  have skip (j : Nat) : padded (buffer (a.bytes ++ tail)) (16+j) = padded (buffer tail) j := by
    rw [padded_list, padded_list, List.getElem?_append_right (by simp), row_len, Nat.add_sub_cancel_left]
  simp only [rowAt, load, Nat.add_assoc, skip]

@[simp] theorem read_row (r : Row) : rowAt (buffer r.bytes) 0 = r := by
  simpa using row_head r []

@[simp] theorem read_key (c : CV) : keyAt (buffer c.bytes) 0 = c := by
  change CV.mk (rowAt (buffer (c.lo.bytes ++ c.hi.bytes)) 0)
    (rowAt (buffer (c.lo.bytes ++ c.hi.bytes)) (16+0)) = _
  rw [row_head, row_skip, read_row]

private theorem row_empty (n : Nat) : rowAt (buffer []) n = zero := by
  simp only [rowAt, load, padded_list, List.getElem?_nil, Option.getD_none]; rfl

theorem block_empty : blockAt (buffer []) 0 = ⟨zero,zero,zero,zero⟩ := by
  simp only [blockAt, row_empty]

theorem block_one (r : Row) : blockAt (buffer r.bytes) 0 = ⟨r,zero,zero,zero⟩ := by
  have h (i : Nat) := row_skip r [] i
  simp only [List.append_nil, row_empty] at h
  unfold blockAt
  rw [read_row, h 0, h 16, h 32]

theorem block_two (a b : Row) :
    blockAt (buffer (a.bytes ++ b.bytes)) 0 = ⟨a,b,zero,zero⟩ := by
  have h (i : Nat) := row_skip b [] i
  simp only [List.append_nil, row_empty] at h
  unfold blockAt
  rw [row_head, row_skip a _ 0, row_skip a _ 16, row_skip a _ 32, read_row, h 0, h 16]

theorem block_four (a b c d : Row) :
    blockAt (buffer (a.bytes ++ b.bytes ++ c.bytes ++ d.bytes)) 0 = ⟨a,b,c,d⟩ := by
  simp only [List.append_assoc, blockAt]
  rw [row_head, row_skip a _ 0, row_skip a _ 16, row_skip a _ 32,
      row_head, row_skip b _ 0, row_skip b _ 16, row_head, row_skip c _ 0, read_row]

end Blincs.B3
