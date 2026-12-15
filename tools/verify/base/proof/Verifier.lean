import Layers

/-! Acceptance and rejection for the in-memory SignetId API, including all
    signature and key bytes. Imports both the Charon/Aeneas translation and
    the unchanged byte verifier used in the security theorem. -/
open Aeneas Aeneas.Std Result blincs_verify
open SlincsV2EndToEnd SlincsV2S1 SlincsV2Prob.Sample SlincsV2Prob.Capped
namespace Source

theorem enumerate {T : Type} {n} (a : A T n) :
    core.iter.traits.iterator.Iterator.enumerate.trait_default
      (core.iter.traits.iterator.IteratorSliceIter T) ⟨a.to_slice,0⟩ = ok (iter a 0) := by
  have e := init a; rw [core.slice.Slice.iter,bind_ok] at e; exact e

theorem record_len : FORS_RECORD_LEN = ok 192#usize := by
  unfold FORS_RECORD_LEN FORS_A N
  rw [size_add _ _ 12#usize rfl,bind_ok,size_mul _ _ 192#usize rfl]

theorem records_read (s : Signature) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Leaf) (Layout.nodes s)
      ⟨2#usize,194#usize⟩ = ok (Layout.records s) := by
  rw [range _ _ _ (by simp) (by simp)]; rfl

theorem from_self {T : Type} {n} (x y : A T n) : x.from_slice y.to_slice = y :=
  restore x _ y (by simp)

theorem scratch : ∃ sc, WotsVerifyScratch.new = ok sc := by
  simp only [WotsVerifyScratch.new]; exact ⟨_,rfl⟩

def checkedRoot (H : Short) (D : Long) (p x : Key) (s : Signature) :=
  Ht.climb H D p s (Select.slot x)
    (verifyForsPk (packed H D) (bytes p) (Select.slot x) (fun i => Select.digit x i.val) (Layout.view s))

variable {H : Short} {D : Long} [B : Engine]

theorem core_result (law : HashLaw B H D) (ots : WotsLaw B H D)
    (p x : Key) (s : Signature) (r : Leaf) :
    verify_slice_from_x p r x s = ok (decide (checkedRoot H D p x s = bytes r)) := by
  have hj := Select.slot_lt x
  have wj : (word (Select.slot x) : U32).val = Select.slot x := wval (show _ < 2^32 by omega)
  have e0 : core.slice.Slice.is_empty (Slice.new U8) = ok true := by simp [core.slice.Slice.is_empty]
  have yes : massert True = ok () := rfl
  have d0 : WIRE_FORS_OFF / N = ok 2#usize := by
    unfold WIRE_FORS_OFF N; exact size_div _ _ _ (by simp) rfl
  have d1 : 192#usize / N = ok 12#usize := by
    unfold N; exact size_div _ _ _ (by simp) rfl
  have m0 : FORS_K * 12#usize = ok 192#usize := by unfold FORS_K; exact size_mul _ _ _ rfl
  have a0 := size_add 2#usize 192#usize 194#usize rfl
  have d : (1#u64 <<< 11#i32) = ok 2048#u64 := by rfl'
  obtain ⟨sc,hs⟩ := scratch
  simp only [verify_slice_from_x,parse_selector,Select.standalone,bind_ok,uncurry_apply_pair,
    Coord.standalone,wj,Std.lift,Layout.chunks,e0,yes,core.slice.Slice.iter,enumerate,
    Fors.all,d0,record_len,d1,m0,a0,records_read,d,Std.Array.to_slice_mut,
    blake3_servil_core.throughput.TreeHasher.compress_merkle_paths_trunc16,FORS_A,
    Fors.forest_call law,from_self,Quad.aggregate law,hs]
  have hl := Ht.layers law ots p s _ hj
  unfold Ht.params at hl
  rw [hl,bind_ok,equal16,bytes_buffer]
  rfl

/-- The API's `R`- and `K_msg`-derived selector input, expressed on the spec side. -/
def challenge (H : Short) (D : Long) (p : Key) (m : S U8) (s : Signature) : Key :=
  buffer (H (bytes p) (D (H (bytes p) (bytes (salt32 s)).val tKMsg) (msg m).val).val tHMsgFin)

omit B in
theorem rooted (H : Short) (D : Long) (p : Key) (m : S U8) (s : Signature) :
    checkedRoot H D p (challenge H D p m s) s = verifyRoot (packed H D) (bytes p) (msg m) (Layout.view s) := by
  have e : Select.decode (challenge H D p m s) =
      (packed H D).hMsg (bytes p) (Layout.view s).rand (msg m) :=
    Select.hMsg H D (bytes p) (bytes (salt32 s)) (msg m)
  unfold verifyRoot; rw [← e]; rfl

omit B in
theorem salt (s : Signature) :
    (Std.Array.repeat 32#usize 0#u8).from_slice (part s.to_slice 0 32) = salt32 s :=
  restore _ _ _ (by simp [salt32])

theorem first (law : HashLaw B H D) (p : Key) (s : Signature) :
    B.compress p (salt32 s).to_slice (word tKMsg) =
    ok (buffer (n := 32#usize) (H (bytes p) (bytes (salt32 s)).val tKMsg)) := by
  rw [law.block _ _ _ (by simp) (by rw [Addresses.simple.1.2.1];exact Addresses.simple.1.2.2.2),
    Addresses.simple.1.2.1]; simp

theorem finish (law : HashLaw B H D) (p : Key) (m : S U8) (s : Signature) :
    B.compress p (Std.Array.to_slice (buffer (n := 32#usize)
      (D (H (bytes p) (bytes (salt32 s)).val tKMsg) (msg m).val))) (word tHMsgFin) =
    ok (challenge H D p m s) := by
  have h := Addresses.simple.2.1
  rw [law.block _ _ _ (by rw [Std.Array.to_slice,Slice.from_val,Std.Array.property,valLit];decide)
    (by rw [h.2.1];exact h.2.2.2), h.2.1]
  simp [challenge,Function.comp_def]

/-- The actual generated entry point. Outer `ok` excludes all Rust panics and
    nontermination; the inner enum returns invalid as well as valid outcomes. -/
theorem result (law : HashLaw B H D) (ots : WotsLaw B H D)
    (k : SignetId) (m : S U8) (s : Signature) :
    k.verify m s = ok (if verifyRoot (packed H D) (bytes (vk0 k.bytes)) (msg m) (Layout.view s) =
        bytes (vk1 k.bytes) then .Ok () else .Err ()) := by
  have a : WIRE_SALT_OFF + SALT_LEN = ok 32#usize := by
    unfold WIRE_SALT_OFF SALT_LEN; exact size_add _ _ _ rfl
  have e : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice U8)) s ⟨WIRE_SALT_OFF,32#usize⟩ =
      ok (part s.to_slice 0 32) := by
    unfold WIRE_SALT_OFF; rw [sectionA _ _ _ (by simp) (by simp)]; rfl
  have c := cp (Std.Array.repeat 32#usize 0#u8).to_slice (part s.to_slice 0 32) (by simp)
  have k1 := Addresses.shared.1.trans Addresses.simple.1.1
  have k2 := Addresses.shared.2.1.trans Addresses.simple.2.1.1
  unfold SignetId.verify
  simp only [split_pk,bind_ok,uncurry_apply_pair,Std.lift,Std.Array.to_slice_mut,a,e,c,salt,k1,k2]
  simp only [whole_call law]
  simp only [blake3_servil_core.throughput.TreeHasher.new,
    blake3_servil_core.throughput.TreeHasher.on_this_core,
    blake3_servil_core.throughput.TreeHasher.compress_at,bind_ok, first law, finish law,
    blake3_servil_core.Hash.as_bytes,bytes_buffer,core_result law ots,rooted]
  simp only [decide_eq_true_eq]; split <;> rfl

/-- Exact success and exact error from the library calls, not merely an
    implication on honest or decodable signatures. -/
abbrev run (k : Public) (m : S U8) (s : Signature) := do
  let id ← SignetId.from_bytes k
  id.verify m s

theorem verify (law : HashLaw B H D) (ots : WotsLaw B H D)
    (k : Public) (m : S U8) (s : Signature) :
    let valid := verifyBytes (packed H D) concreteDecVK concreteDecSig (bytes k).val (msg m) (bytes s).val
    (run k m s = ok (.Ok ()) ↔ valid) ∧ (run k m s = ok (.Err ()) ↔ ¬valid) ∧
    (run k m s = ok (.Ok ()) ∨ run k m s = ok (.Err ())) := by
  intro valid
  have e : valid ↔ verifyRoot (packed H D) (bytes (vk0 k)) (msg m) (Layout.view s) = bytes (vk1 k) := by
    unfold valid verifyBytes; rw [decode_pk,Layout.view_dec]; simp [slincsVerify,Layout.view_wf]
  rw [e]
  simp only [run,SignetId.from_bytes,blake3_servil_core.initialize,law.init,bind_ok,bind_tc_ok,result law ots]
  split <;> rename_i h <;> simp [h]
end Source
#print axioms blincs_verify.SignetId.verify
#print axioms Source.core_result
#print axioms Source.result
#print axioms Source.verify
