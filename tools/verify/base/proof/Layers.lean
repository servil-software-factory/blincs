import Group
open Aeneas Aeneas.Std Result ControlFlow blincs_verify
open SlincsV2EndToEnd SlincsV2S1 SlincsV2Prob.Sample SlincsV2Prob.Capped
namespace Source.Ht
open Layout Coord

abbrev Meta := Usize × Usize × Usize
/- Use precisely the constants that occur in the generated array literal. -/
def params : A Meta 3#usize := .make _ [
    (WIRE_L0_WOTS_OFF,WIRE_L0_AUTH_OFF,H_L0), (WIRE_L1_WOTS_OFF,WIRE_L1_AUTH_OFF,H_L1),
    (WIRE_L2_WOTS_OFF,WIRE_L2_AUTH_OFF,H_L2)]

theorem meta_eq (l : Fin 3) :
    elt params l = (word (wo l),word (ao l),word (htHeight l)) := by
  match l with
  | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ =>
    simp only [elt,params,Std.Array.make_val,wo,ao,htHeight]
    apply Prod.ext
    · apply asWord; rfl'
    · apply Prod.ext <;> apply asWord <;> rfl'

theorem wots_len : WOTS_LAYER_LEN = ok 1024#usize := by
  unfold WOTS_LAYER_LEN WOTS_LEN N
  exact size_mul _ _ _ rfl

theorem wots_end (l : Fin 3) :
    (word (wo l) : Usize) + 1024#usize = ok (word (ao l) : Usize) := by
  have := offsets l
  apply size_add
  rw [wval (small (by omega)),valLit,wval (small (by omega))]; omega

theorem wots_window (s : Signature) (l : Fin 3) :
    core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeUsizeSlice U8))
      s ⟨word (wo l),word (ao l)⟩ = ok (wots s l) := by
  have := offsets l
  have a : (word (wo l) : Usize).val = wo l := wval (small (by omega))
  have b : (word (ao l) : Usize).val = ao l := wval (small (by omega))
  rw [sectionA _ _ _ (by rw [a,b]; omega) (by rw [b,valLit];omega),a,b,
    show ao l - wo l = 1024 by omega]; rfl

theorem auth_start (l : Fin 3) :
    (word (ao l) : Usize) / N = ok (word (ao l/16) : Usize) := by
  have := offsets l
  unfold N; apply size_div _ _ _ (by simp)
  rw [wval (small (by omega)),valLit,wval (small (by omega))]

theorem auth_end (l : Fin 3) : (word (ao l/16) : Usize) + (word (htHeight l) : Usize) =
    ok (word (ao l/16+htHeight l) : Usize) := by
  have := offsets l
  apply size_add
  rw [wval (small (by omega)),wval (small (by omega)),wval (small (by omega))]

theorem auth_window (s : Signature) (l : Fin 3) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Leaf)
      (nodes s) ⟨word (ao l/16),word (ao l/16+htHeight l)⟩ = ok (auth s l) := by
  have := offsets l
  have a : (word (ao l/16) : Usize).val = ao l/16 := wval (small (by omega))
  have b : (word (ao l/16+htHeight l) : Usize).val = ao l/16+htHeight l := wval (small (by omega))
  rw [range _ _ _ (by rw [a,b]; omega) (by rw [b,length_nodes];omega),a,b,Nat.add_sub_cancel_left]; rfl

theorem counter (j : Nat) (hj : j < 2^30) (l : Fin 3) :
    t_ht_node (word l.val) (word (htTree j l)) 1#u8 0#u16 =
    ok (word (tHtNode l.val (htTree j l) 1 0) : U64) := by
  have hv : (word l.val : U8).val = l.val := wval (show _ < 256 by omega)
  have ht : (word (htTree j l) : U32).val = htTree j l := by
    have := Coord.room j hj l; apply wval; change _ < 2^32; omega
  rw [Addresses.shared.2.2.2.2.2.2.2,
    (Addresses.ht _ _ _ _ (by rw [hv];exact l.isLt) (by rw [ht];exact (Coord.room j hj l).1)
      (by simp) (by simp)).1,hv,ht,valLit,valLit]

theorem widen (j : Nat) (hj : j < 2^30) (l : Fin 3) :
    core.convert.num.FromU32U16.from (word (htLeaf j l)) = word (htLeaf j l) := by
  have := Coord.room j hj l
  apply asWord; simp; apply wval; change _ < 2^16; omega

theorem stride : (1#u64 <<< 14#i32) = ok 16384#u64 := by rfl'

variable {H : Short} {D : Long} [B : Engine]

theorem body (law : HashLaw B H D) (ots : WotsLaw B H D) (p : Key) (s : Signature)
    (j : Nat) (hj : j < 2^30) (l : Fin 3) (cur : Node) (sc : WotsVerifyScratch) :
    ∃ sc', verify_slice_from_x_loop1.body p s (trees j) (leaves j) (nodes s)
      (iter params l.val) (buffer cur) sc = ok (cont (iter params (l.val+1),
        buffer (n := 16#usize) (verifyHtLayer (packed H D) (bytes p) j l cur (view s)), sc')) := by
  have h := Coord.room j hj l
  have ws := ots sc p l (htTree j l) (htLeaf j l) (buffer cur) (wots s l) (length_wots s l) h.1 h.2.1
  rw [bytes_buffer, row_eq] at ws
  obtain ⟨sc',e⟩ := ws
  refine ⟨sc',?_⟩
  have h0 : (word l.val : Usize).val = l.val := wval (small (by omega))
  have ht := read_elt (trees j) _ l h0
  have hl := read_elt (leaves j) _ l h0
  unfold elt at ht hl
  rw [ti] at ht; rw [li] at hl
  simp only [verify_slice_from_x_loop1.body, advance params l, bind_ok,uncurry_apply_pair,
    meta_eq,try8 _ (show l.val < 256 by omega),core.result.Result.expect, ht,hl,wots_len,
    wots_end,wots_window,verify_wots_slice_with,e,auth_start,auth_end,auth_window,
    Std.lift,widen j hj,counter j hj,stride,blake3_servil_core.throughput.TreeHasher.compress_merkle_path_trunc16,
    ascent law p j hj s l]
  rfl

/-- A back edge in the actual generated fixed point. Note the existentially
    quantified, *updated* scratch below. -/
theorem layer (law : HashLaw B H D) (ots : WotsLaw B H D) (p : Key) (s : Signature)
    (j : Nat) (hj : j < 2^30) (l : Fin 3) (cur : Node) (sc : WotsVerifyScratch) :
    ∃ sc', verify_slice_from_x_loop1 (iter params l.val) p s (trees j) (leaves j) (nodes s)
      (buffer cur) sc = verify_slice_from_x_loop1 (iter params (l.val+1)) p s
        (trees j) (leaves j) (nodes s)
        (buffer (verifyHtLayer (packed H D) (bytes p) j l cur (view s))) sc' := by
  obtain ⟨sc',e⟩ := body law ots p s j hj l cur sc
  refine ⟨sc',?_⟩
  unfold verify_slice_from_x_loop1; rw [loop.eq_1]; simp only [e,bind_ok]

theorem finish (p : Key) (s : Signature) (j : Nat) (a : Leaf) (sc : WotsVerifyScratch) :
    verify_slice_from_x_loop1 (iter params 3) p s (trees j) (leaves j) (nodes s) a sc = ok a := by
  have e := end_iter params; rw [valLit] at e
  unfold verify_slice_from_x_loop1; rw [loop.eq_1]
  simp only [verify_slice_from_x_loop1.body,e,bind_ok,uncurry_apply_pair]

def climb (H : Short) (D : Long) (p : Key) (s : Signature) (j : Nat) (a : Node) : Node :=
  let up := fun l m => verifyHtLayer (packed H D) (bytes p) j l m (view s)
  up 2 (up 1 (up 0 a))

theorem layers (law : HashLaw B H D) (ots : WotsLaw B H D) (p : Key) (s : Signature)
    (j : Nat) (hj : j < 2^30) (cur : Node) (sc : WotsVerifyScratch) :
    verify_slice_from_x_loop1 (iter params 0) p s (trees j) (leaves j) (nodes s) (buffer cur) sc =
      ok (buffer (n := 16#usize) (climb H D p s j cur)) := by
  let up := fun l m => verifyHtLayer (packed H D) (bytes p) j l m (view s)
  obtain ⟨s0,e0⟩ := layer law ots p s j hj 0 cur sc
  obtain ⟨s1,e1⟩ := layer law ots p s j hj 1 (up 0 cur) s0
  obtain ⟨s2,e2⟩ := layer law ots p s j hj 2 (up 1 (up 0 cur)) s1
  exact e0.trans (e1.trans (e2.trans (finish p s j _ s2)))
end Source.Ht
#print axioms Source.Ht.layer
#print axioms Source.Ht.layers
