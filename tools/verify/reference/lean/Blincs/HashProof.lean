import Blincs.PackProof

/-! The two BLAKE3 interfaces used by BLINCS. Relate both to the *same*
keyed-hash definition, including the XOF seek, partial blocks, empty inputs,
non-power-of-two trees and counter/flag handling at the root. -/
namespace Blincs.B3
open Blake3

private def emit (r : Bool) (node : Blake3.Node) : Vector UInt32 8 :=
  first8 (BLAKE3_COMPRESS node.h node.m (if r then 0 else node.t) node.len
    (node.flags ||| (if r then ROOT else 0)))

private theorem emit_child (v : Blake3.Node) : emit false v = v.cv := by
  simp [emit, Blake3.Node.cv]

private theorem chunk_eq (k : CV) (b : ByteArray) (i : Nat) (r : Bool) :
    (chunk k b i r).vec = emit r (chunkNode k.vec KEYED_HASH b i) := by
  let n := blockCount b.size
  let next := fun (v : CV) j => compress v (blockAt b (64*j)) i.toUInt64 64 (chunkFlags j n)
  let ref := fun v j => first8 (BLAKE3_COMPRESS v (wordsLE b (64*j) 16) i.toUInt64 64 (chunkFlags j n))
  have h : ((List.range (n-1)).foldl next k).vec =
      (List.range' 0 (n-1)).foldl ref k.vec := by
    rw [List.range_eq_range']
    symm; apply List.foldl_hom
    intro x j; unfold ref next; rw [compress_eq, blockAt_eq]
  change (compress ((List.range (n-1)).foldl next k) (blockAt b (64*(n-1)))
      (if r then 0 else i.toUInt64) (b.size - 64*(n-1)).toUInt32
      (chunkFlags (n-1) n ||| (if r then 8 else 0))).vec = _
  rw [compress_eq, h, blockAt_eq]
  simp only [chunkNode, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, pure_bind]
  rfl

private def chunks (k : Vector UInt32 8) (b : ByteArray) : Array Blake3.Node :=
  (Array.range (max 1 ((b.size + 1023) / 1024))).map fun i =>
    chunkNode k KEYED_HASH (b.extract (1024*i) (1024*(i+1))) i

private theorem parent_block (l r : CV) :
    (Block.mk l.lo l.hi r.lo r.hi).vec = l.vec ++ r.vec := by
  apply Vector.toList_inj.mp
  rw [Vector.toList_append]; rfl

private theorem tree_eq (k : CV) (b : ByteArray) (start n : Nat) (r : Bool)
    (hp : 0 < n) (h : start+n ≤ (chunks k.vec b).size) :
    (Blincs.B3.tree k b start n r).vec =
      emit r (Blake3.tree.go k.vec KEYED_HASH (chunks k.vec b) start n) := by
  rw [Blincs.B3.tree, Blake3.tree.go]
  by_cases he : n ≤ 1
  · have hr : start < (chunks k.vec b).size := by omega
    rw [ite_eq_left he, dite_eq_left he, chunk_eq, getElem!_pos (chunks k.vec b) start hr]
    unfold chunks at hr ⊢
    rw [Array.getElem_map _ hr, Array.getElem_range]
  · have hk := leftCount_lt n (by omega)
    have hn := leftCount_pos n
    rw [ite_eq_right he, dite_eq_right he]
    have l := tree_eq k b start (leftCount n) false hn (by omega)
    have rr := tree_eq k b (start+leftCount n) (n-leftCount n) false (by omega) (by omega)
    rw [emit_child] at l rr
    dsimp only
    rw [compress_eq, parent_block, ← l, ← rr]
    cases r <;> simp only [emit, parentNode, leftCount, ↓reduceIte, Bool.false_eq_true,
      show KEYED_HASH ||| PARENT ||| ROOT = 28 by rfl,
      show KEYED_HASH ||| PARENT ||| 0 = 20 by rfl]
termination_by n
decreasing_by all_goals omega

private theorem word_len (ws : List UInt32) : (ws.flatMap le).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => rw [List.flatMap_cons, List.length_append, ih, List.length_cons,
      Nat.mul_succ, Nat.add_comm]; rfl

private theorem first_bytes (v : V) : (v.toList.flatMap le).take 32 = (first8 v).toList.flatMap le := by
  have h : first8 v = v.take 8 := by
    apply Vector.ext; intro i hi; rw [first8, Vector.getElem_ofFn, Vector.getElem_take]; rfl
  rw [h, Vector.toList_take]
  conv => lhs; arg 2; arg 2; rw [← List.take_append_drop 8 v.toList]
  rw [List.flatMap_append, List.take_left' (by rw [word_len]; simp)]

/-- Seeking by whole output blocks. This theorem reasons symbolically about
the XOF prefix; it is never allocated by the implementation. -/
theorem output_seek (v : Blake3.Node) (t : Nat) :
    ((output v (64*t+32)).data.toList.drop (64*t)) =
      (bytesLE (first8 (BLAKE3_COMPRESS v.h v.m t.toUInt64 v.len (v.flags ||| ROOT))).toList).data.toList := by
  let f := fun i : Nat => (BLAKE3_COMPRESS v.h v.m i.toUInt64 v.len (v.flags ||| ROOT)).toList
  have count : (64*t+32+63)/64 = t+1 := by omega
  have plen : (((List.range t).map f).flatten.flatMap le).length = 64*t := by
    rw [word_len, List.length_flatten, List.map_map]
    simp [f, Function.comp_def, List.map_const']; omega
  unfold output bytesLE
  simp only [count, List.range_succ, List.map_append, List.map_cons, List.map_nil,
    List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
    ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop,
    List.toList_toArray, Nat.sub_zero, List.drop_zero, List.drop_take, Nat.add_sub_cancel_left]
  change (((List.map f (List.range t)).flatten ++ f t).flatMap le |>.drop (64*t)).take 32 = _
  rw [List.flatMap_append, List.drop_left' plen]
  exact first_bytes _

/-- Arbitrary-length keyed BLAKE3, including zero bytes and partial chunks. -/
theorem keyed_eq (k : CV) (b : ByteArray) :
    (keyed k b).bytes = (keyed_hash (buffer k.bytes) b 32).data.toList := by
  have hk : wordsLE (buffer k.bytes) 0 8 = k.vec := by rw [← keyAt_eq, read_key]
  have sz : (chunks k.vec b).size = max 1 ((b.size + 1023) / 1024) := by simp [chunks]
  have top := tree_eq k b 0 (chunks k.vec b).size true (by rw [sz]; omega) (by simp)
  let v := Blake3.tree k.vec KEYED_HASH (chunks k.vec b)
  change (Blincs.B3.tree k b 0 (chunks k.vec b).size true).vec = emit true v at top
  rw [sz] at top
  rw [keyed_hash, hk, keyed, bytes_eq, top]
  exact (output_seek v 0).symm

private theorem short_node (k : Vector UInt32 8) (b : ByteArray) (h : b.size ≤ 64) :
    Blake3.tree k KEYED_HASH (chunks k b) =
      ⟨k, wordsLE b 0 16, 0, b.size.toUInt32, 19⟩ := by
  have hs : max 1 ((b.size + 1023) / 1024) = 1 := by omega
  have ht : (chunks k b).size = 1 := by simp [chunks, hs]
  have e : b.extract 0 1024 = b := by
    apply ByteArray.ext; apply Array.toList_inj.mp
    rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop, List.drop_zero]
    exact List.take_of_length_le (by simp; omega)
  have hb : blockCount b.size = 1 := by unfold blockCount; omega
  rw [Blake3.tree, ht, Blake3.tree.go, dite_eq_left (by decide),
    getElem!_pos _ _ (by rw [ht]; decide)]
  unfold chunks
  rw [Array.getElem_map, Array.getElem_range]
  change chunkNode k KEYED_HASH (b.extract 0 1024) 0 = _
  rw [e]
  simp only [chunkNode, hb, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, pure_bind]
  rfl

/-- Exactly the 32-byte window beginning at byte 64*t of keyed BLAKE3 on a
single (possibly empty) block. BLINCS uses 58-bit structured counters. -/
theorem short_eq (k : CV) (b : ByteArray) (t : Nat) (h : b.size ≤ 64) :
    (compress k (blockAt b 0) t.toUInt64 b.size.toUInt32 27).bytes =
      (keyed_hash (buffer k.bytes) b (64*t+32)).data.toList.drop (64*t) := by
  rw [bytes_eq, compress_eq, blockAt_eq, keyed_hash, ← keyAt_eq, read_key]
  change _ = (output (Blake3.tree k.vec KEYED_HASH (chunks k.vec b)) _).data.toList.drop _
  rw [short_node _ _ h, output_seek]
  simp only [show (19 : UInt32) ||| ROOT = 27 by rfl]

end Blincs.B3
