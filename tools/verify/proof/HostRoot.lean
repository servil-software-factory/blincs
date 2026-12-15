import HostFields
open Aeneas Aeneas.Std Result ControlFlow rust_host
open SlincsV2EndToEnd SlincsV2S1 SlincsV2Prob.Sample SlincsV2Prob.Capped
namespace Source.Desktop

private theorem lengths {T U : Type} {n : Usize} (a : A T n) (b : A U n) :
    (a.to_slice.len = b.to_slice.len) = True := by
  apply eq_true; apply UScalar.eq_of_val_eq; simp [Slice.len,Std.Array.to_slice]

theorem quad_ctr : params.t_fors_quad = blincs_verify.t_fors_quad := by
  rw [Addresses.shared.2.2.2.2.1]
  unfold params.t_fors_quad blincs.params.t_fors_quad params.DOM_FORS_QUAD blincs.params.DOM_FORS_QUAD
  rfl

variable {H : Short} {D : Long} [B : blincs_verify.Engine]

theorem low (law : HashLaw B H D) (p : Key) (s : S U8) (t : U64)
    (hs : s.val.length ≤ 64) (ht : t.val < 2^58) :
    engine.HashEngine.compress_at_n ⟨p⟩ s t =
      ok (buffer (n := 16#usize) (trunc H (bytes p) (s.val.map byte) t.val)) := by
  simp (disch := simp) only [engine.HashEngine.compress_at_n, engine.HashEngine.compress_at,
    blake3_servil_core.throughput.TreeHasher.compress_at, law.block p s t hs ht, bind_ok,
    blake3_servil_core.Hash.as_bytes, blincs_verify.blake3_servil_core.Hash.as_bytes,
    Std.lift, Std.Array.to_slice_mut, uncurry_apply_pair,params.N,leftA,cp]
  apply congrArg ok; apply restore
  unfold trunc
  rw [← bytes_buffer (n := 32#usize) (H _ _ _), ← low_eq, buffer_bytes]
  simp [low16]

/-- The host dispatch adds two checked lengths to the four-way batch call.
    Prove the complete host implementation agrees with the standalone fold. -/
theorem fold (law : HashLaw B H D) (p : Key) (j : Nat) (hj : j < 2^30) (x : Roots) :
    few_time.fold_fors_quad ⟨p⟩ (word j) x = blincs_verify.fold_fors_quad p (word j) x := by
  obtain ⟨s,hs,he⟩ := Quad.first_view x
  have h : (word (tForsQuad j 1 0) : U64).val = tForsQuad j 1 0 := by
    apply wval; change _ < 2^64; unfold tForsQuad payForsQuad; omega
  let out : Batch Leaf := .repeat _ (.repeat _ 0#u8)
  have hh := law.many p (Quad.group x) (Quad.ctrs j) out (Quad.ctr_room j hj)
  have b : core.slice.Slice.is_empty (Slice.new U8) = ok true := by simp [core.slice.Slice.is_empty]
  have a : massert True = ok () := rfl
  unfold out at hh
  rw [Quad.fold law p j hj]
  simp only [few_time.fold_fors_quad,Std.lift,bind_ok,hs,he,uncurry_apply_pair,b,a,quad_ctr,
    Quad.q0 j hj 0#u8 (by simp), Quad.q0 j hj 1#u8 (by simp),valLit,
    Quad.ctr_add j hj 1#u64 (by simp),Quad.ctr_add j hj 2#u64 (by simp),Quad.ctr_add j hj 3#u64 (by simp),
    Quad.ctr_mk,Std.Array.to_slice_mut,engine.HashEngine.compress_many,lengths,
    blake3_servil_core.throughput.TreeHasher.compress_many_at_trunc16,hh]
  rw [from_self,Quad.finish_view,bind_ok,low law _ _ _ (by simp)
    (by rw [h];unfold tForsQuad payForsQuad;omega),h]
  simp

/-- A step on an arbitrary *incoming* scratch value. The returned scratch is
    precisely what will be fed to the next layer, not reset or forgotten. -/
theorem layer (law : HashLaw B H D) (ots : WotsLaw B H D) (p : Key) (s : Signature)
    (j : Nat) (hj : j < 2^30) (l : Fin 3) (cur : Node) (sc : one_time.WotsVerifyScratch) :
    ∃ sc', one_time.verify_core_loop1 (iter vcMeta l.val) ⟨p⟩ s (Coord.trees j) (Coord.leaves j)
      (Layout.nodes s) (buffer cur) sc = one_time.verify_core_loop1 (iter vcMeta (l.val+1)) ⟨p⟩ s
        (Coord.trees j) (Coord.leaves j) (Layout.nodes s)
        (buffer (verifyHtLayer (packed H D) (bytes p) j l cur (Layout.view s))) sc' := by
  have h := Coord.room j hj l
  have ws := ots (rust_host.pack sc) p l (htTree j l) (htLeaf j l) (buffer cur) (Layout.wots s l)
    (Layout.length_wots s l) h.1 h.2.1
  rw [bytes_buffer, Layout.row_eq] at ws
  obtain ⟨sc',e⟩ := ws
  refine ⟨unpack sc',?_⟩
  have h0 : (word l.val : Usize).val = l.val := wval (small (by omega))
  have ht := read_elt (Coord.trees j) _ l h0
  have hl := read_elt (Coord.leaves j) _ l h0
  unfold elt at ht hl
  rw [Coord.ti] at ht; rw [Coord.li] at hl
  have ha : params.N = blincs_verify.N := by unfold params.N blincs_verify.N; rfl
  have hc : params.t_ht_node = blincs_verify.t_ht_node :=
    t_ht_node_eq.trans Addresses.shared.2.2.2.2.2.2.2.symm
  unfold one_time.verify_core_loop1
  rw [loop.eq_1]
  simp only [one_time.verify_core_loop1.body,advance vcMeta l,vcMeta_eq,bind_ok,
    uncurry_apply_pair,try8 _ (show l.val < 256 by omega),core.result.Result.expect,
    ht,hl,vc_wots_len,Ht.wots_end,Ht.wots_window,one_time.verify_wots_layer_with,e,
    ha,Ht.auth_start,Ht.auth_end,Ht.auth_window,Std.lift,Ht.widen j hj,
    hc,Ht.counter j hj,Ht.stride,engine.HashEngine.compress_merkle_path,
    blake3_servil_core.throughput.TreeHasher.compress_merkle_path_trunc16,Ht.ascent law p j hj s l]
  rfl

theorem layers (law : HashLaw B H D) (ots : WotsLaw B H D) (p : Key) (s : Signature)
    (j : Nat) (hj : j < 2^30) (a : Node) (sc : one_time.WotsVerifyScratch) :
    one_time.verify_core_loop1 (iter vcMeta 0) ⟨p⟩ s (Coord.trees j) (Coord.leaves j)
        (Layout.nodes s) (buffer a) sc = ok (buffer (n := 16#usize) (Ht.climb H D p s j a)) := by
  let up := fun l m => verifyHtLayer (packed H D) (bytes p) j l m (Layout.view s)
  obtain ⟨s0,e0⟩ := layer law ots p s j hj 0 a sc
  obtain ⟨s1,e1⟩ := layer law ots p s j hj 1 (up 0 a) s0
  obtain ⟨s2,e2⟩ := layer law ots p s j hj 2 (up 1 (up 0 a)) s1
  refine e0.trans (e1.trans (e2.trans ?_))
  have e := end_iter vcMeta; rw [valLit] at e
  unfold one_time.verify_core_loop1; rw [loop.eq_1]
  rw [show (2 : Fin 3).val + 1 = 3 by rfl]
  simp only [one_time.verify_core_loop1.body,e,bind_ok,uncurry_apply_pair]
  rfl
end Source.Desktop

namespace Source.Desktop

theorem sel (x : Key) : coding.parse_selector x = ok ⟨Select.indices x,word (Select.slot x)⟩ := by
  unfold coding.parse_selector
  rw [Select.host x,bind_ok]

def coords (j : Nat) : params.HtCoords := ⟨word j,Coord.trees j,Coord.leaves j⟩

theorem coordinates (j : Nat) (hj : j < 2^30) : params.HtCoords.from_j (word j) = ok (coords j) := by
  rw [ht_coords_eq,wval (show j < 2^32 by omega),Nat.mod_eq_of_lt hj]; rfl

variable {H : Short} {D : Long} [B : blincs_verify.Engine]

/-- Both independent host verification and the mandatory pre-release check
    invoke this very same function, with distinct sources of `x`. -/
theorem root (law : HashLaw B H D) (ots : WotsLaw B H D) (p : Key) (r : Leaf) (x : Key) (s : Signature) :
    one_time.verify_core ⟨p⟩ r x s = ok (decide (checkedRoot H D p x s = bytes r)) := by
  have hj := Select.slot_lt x
  have e0 : core.slice.Slice.is_empty (Slice.new U8) = ok true := by simp [core.slice.Slice.is_empty]
  have yes : massert True = ok () := rfl
  have d0 : 32#usize / params.N = ok 2#usize := by unfold params.N; exact size_div _ _ _ (by simp) rfl
  have d1 : 192#usize / params.N = ok 12#usize := by unfold params.N; exact size_div _ _ _ (by simp) rfl
  have m0 : params.FORS_K * 12#usize = ok 192#usize := by unfold params.FORS_K; exact size_mul _ _ _ rfl
  have a0 := size_add 2#usize 192#usize 194#usize rfl
  have d : (1#u64 <<< 11#i32) = ok 2048#u64 := by rfl'
  obtain ⟨sc,hs⟩ : ∃ sc, one_time.WotsVerifyScratch.new = ok sc := ⟨_,rfl⟩
  have hl := layers law ots p s _ hj
  unfold vcMeta at hl
  have h0 := vc_loop0_all x (coords (Select.slot x)) rfl
  simp only [one_time.verify_core,sel x,coordinates _ hj,bind_ok,uncurry_apply_pair,
    Std.lift,Layout.chunks,e0,yes,core.slice.Slice.iter,enumerate,h0,vc_wire_fors,d0,vc_fors_rec,
    d1,m0,a0,records_read,d,Std.Array.to_slice_mut,engine.HashEngine.compress_merkle_paths,
    blake3_servil_core.throughput.TreeHasher.compress_merkle_paths_trunc16,params.FORS_A,
    Fors.forest_call law,from_self,hs,vc_l0_wots,vc_l0_auth,vc_l1_wots,vc_l1_auth,vc_l2_wots,vc_l2_auth]
  simp only [coords,fold law p _ hj,Quad.aggregate law,bind_ok,hl,ct_eq_16_ok]
  apply congrArg ok
  apply decide_eq_decide.mpr
  rw [← bytes_inj,bytes_buffer]; rfl
end Source.Desktop
#print axioms Source.Desktop.fold
#print axioms Source.Desktop.layers
#print axioms Source.Desktop.root
