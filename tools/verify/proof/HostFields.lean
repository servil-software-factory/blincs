import Host.Funs
import Verifier
/- Coordinates, wire constants and the FORS preparation loop adapted from our
   earlier no_std VerifyCoreProof. They now check on the combined std slice. -/
open Aeneas Aeneas.Std Result ControlFlow rust_host
open SlincsV2EndToEnd SlincsV2S1 SlincsV2Prob.Sample SlincsV2Prob.Capped
namespace Source.Desktop

theorem ht_coords_eq (j : U32) :
    params.HtCoords.from_j j =
      ok { j := word (j.val % 2^30),
           tree := Coord.trees (j.val % 2^30),
           leaf := Coord.leaves (j.val % 2^30) } := by
  have hmask : params.HYPER_MASK = ok 1073741823#u32 := by
    have heq : params.HYPER_MASK = blincs.params.HYPER_MASK := by
      unfold params.HYPER_MASK blincs.params.HYPER_MASK params.HYPER_BITS blincs.params.HYPER_BITS
        params.H_L0 blincs.params.H_L0 params.H_L1 blincs.params.H_L1 params.H_L2 blincs.params.H_L2
      rfl'
    rw [heq]; exact Select.host_mask
  have hlow (x : U32) : core.num.tryFromUScalar .U16 (x &&& 255#u32) = ok (.Ok (word (x.val % 256))) := by
    have h255 : (x &&& 255#u32).val = x.val % 256 := Nat.and_two_pow_sub_one_eq_mod _ 8
    rw [narrow _ (by rw [h255]; change _ < 2^16; omega), h255]
  have hhigh (x : U32) : core.num.tryFromUScalar .U16 (word (x.val >>> 16) : U32) =
      ok (.Ok (word (x.val >>> 16))) := by
    have lt : x.val < 2^32 := x.hBounds
    have h : x.val >>> 16 < 2^16 := by rw [Nat.shiftRight_eq_div_pow]; omega
    have e := wval (t := .U32) (n := x.val >>> 16) (by change _ < 2^32; omega)
    rw [narrow _ (by rw [e]; exact h), e]
  have htwo (n : Nat) : n >>> 8 >>> 8 = n >>> 16 := by
    simp only [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
  have hi : (j &&& 1073741823#u32).val = j.val % 2^30 := Nat.and_two_pow_sub_one_eq_mod _ 30
  unfold params.HtCoords.from_j params.H_L0 params.H_L1
  rw [hmask, bind_ok, ← asWord hi, ← hi]
  simp only [Std.lift, bind_ok, U16.Insts.CoreConvertTryFromU32TryFromIntError.try_from,
    hlow, core.result.Result.expect, shr _ 8#usize (by decide : 8#usize.val < UScalarTy.U32.numBits),
    valLit, Coord.drop8, htwo, hhigh]
  rfl'

theorem t_fors_leaf_eq : params.t_fors_leaf = blincs.params.t_fors_leaf := by
  funext j i a
  unfold params.t_fors_leaf blincs.params.t_fors_leaf params.DOM_FORS_LEAF blincs.params.DOM_FORS_LEAF
  rfl

theorem t_fors_node_eq : params.t_fors_node = blincs.params.t_fors_node := by
  funext j i h a
  unfold params.t_fors_node blincs.params.t_fors_node params.DOM_FORS_NODE blincs.params.DOM_FORS_NODE
  rfl

theorem t_ht_node_eq : params.t_ht_node = blincs.params.t_ht_node := by
  funext l t h a
  unfold params.t_ht_node blincs.params.t_ht_node params.DOM_HT_NODE blincs.params.DOM_HT_NODE
  rfl

theorem ct_eq_16_ok (a b : Leaf) : params.ct_eq_16 a b = ok (decide (a = b)) := by
  have e : params.ct_eq_16 = blincs_verify.ct_eq_16 := by
    unfold params.ct_eq_16 blincs_verify.ct_eq_16 params.N blincs_verify.N
    rfl
  rw [e, equal16]
  simp only [bytes_inj]

theorem vc_wire_fors : params.WIRE_FORS_OFF = ok 32#usize := by
  unfold params.WIRE_FORS_OFF params.WIRE_SALT_OFF params.SALT_LEN; exact size_add _ _ _ rfl
theorem vc_fors_rec : params.FORS_RECORD_LEN = ok 192#usize := by
  unfold params.FORS_RECORD_LEN params.FORS_A params.N
  rw [size_add _ _ 12#usize rfl, bind_ok, size_mul _ _ 192#usize rfl]
theorem vc_fors_sec : params.FORS_SECTION_LEN = ok 3072#usize := by
  unfold params.FORS_SECTION_LEN params.FORS_K; rw [vc_fors_rec, bind_ok]; exact size_mul _ _ _ rfl
theorem vc_wots_len : params.WOTS_LAYER_LEN = ok 1024#usize := by
  unfold params.WOTS_LAYER_LEN params.WOTS_LEN params.N; exact size_mul _ _ _ rfl
theorem vc_l0_wots : params.WIRE_L0_WOTS_OFF = ok 3104#usize := by
  unfold params.WIRE_L0_WOTS_OFF; rw [vc_wire_fors, bind_ok, vc_fors_sec, bind_ok]; exact size_add _ _ _ rfl
theorem vc_l0_auth : params.WIRE_L0_AUTH_OFF = ok 4128#usize := by
  unfold params.WIRE_L0_AUTH_OFF; rw [vc_l0_wots, bind_ok, vc_wots_len, bind_ok]; exact size_add _ _ _ rfl
theorem vc_l1_wots : params.WIRE_L1_WOTS_OFF = ok 4256#usize := by
  unfold params.WIRE_L1_WOTS_OFF params.H_L0 params.N
  rw [size_mul _ _ 128#usize rfl, bind_ok, vc_l0_auth, bind_ok]; exact size_add _ _ _ rfl
theorem vc_l1_auth : params.WIRE_L1_AUTH_OFF = ok 5280#usize := by
  unfold params.WIRE_L1_AUTH_OFF; rw [vc_l1_wots, bind_ok, vc_wots_len, bind_ok]; exact size_add _ _ _ rfl
theorem vc_l2_wots : params.WIRE_L2_WOTS_OFF = ok 5408#usize := by
  unfold params.WIRE_L2_WOTS_OFF params.H_L1 params.N
  rw [size_mul _ _ 128#usize rfl, bind_ok, vc_l1_auth, bind_ok]; exact size_add _ _ _ rfl
theorem vc_l2_auth : params.WIRE_L2_AUTH_OFF = ok 6432#usize := by
  unfold params.WIRE_L2_AUTH_OFF; rw [vc_l2_wots, bind_ok, vc_wots_len, bind_ok]; exact size_add _ _ _ rfl

theorem vc_loop0_step (x : Key) (coords : params.HtCoords) (hj : coords.j = word (Select.slot x))
    (i : Fin 16) (a : Fors.Ind) (b c : Fors.Ctrs)
    (ha : agrees i.val a (Fors.idx x)) (hb : agrees i.val b (Fors.leafs x))
    (hc : agrees i.val c (Fors.bases x)) :
    ∃ a' b' c', one_time.verify_core_loop0.body coords (iter (Select.indices x) i.val) a b c =
        ok (cont (iter (Select.indices x) (i.val + 1), a', b', c')) ∧
      agrees (i.val + 1) a' (Fors.idx x) ∧
      agrees (i.val + 1) b' (Fors.leafs x) ∧
      agrees (i.val + 1) c' (Fors.bases x) := by
  obtain ⟨a', ea, ha'⟩ := set_next (n := 16#usize) i a _ ha
  obtain ⟨b', eb, hb'⟩ := set_next (n := 16#usize) i b _ hb
  obtain ⟨c', ec, hc'⟩ := set_next (n := 16#usize) i c _ hc
  refine ⟨a', b', c', ?_, ha', hb', hc'⟩
  have hi : (word i.val : U8).val = i.val := wval (show i.val < 256 by omega)
  have hslot : (word (Select.slot x) : U32).val = Select.slot x :=
    wval (show Select.slot x < 2^32 by have := Select.slot_lt x; omega)
  have hg : (elt (Select.indices x) i).val = Select.digit x i := Select.indices_val x i
  have hx : core.convert.num.FromU32U16.from (elt (Select.indices x) i) = elt (Fors.idx x) i := by
    apply UScalar.eq_of_val_eq; simp [Fors.idx_v, hg]
  have h1 : params.t_fors_leaf coords.j (word i.val) (elt (Select.indices x) i) = ok (elt (Fors.leafs x) i) := by
    rw [hj, t_fors_leaf_eq, (Addresses.leaf _ _ _ (by rw [hslot]; exact Select.slot_lt x)
      (by rw [hi]; exact i.isLt) (by rw [hg]; exact Select.digit_lt x i)).1,
      hi, hslot, hg, Fors.leafs, elt_table]
  have h2 : params.t_fors_node coords.j (word i.val) 1#u8 0#u16 = ok (elt (Fors.bases x) i) := by
    rw [hj, t_fors_node_eq, (Addresses.node _ _ _ _ (by rw [hslot]; exact Select.slot_lt x)
      (by rw [hi]; exact i.isLt) (by simp) (by simp)).1,
      hi, hslot, valLit, valLit, Fors.bases, elt_table]
  simp only [one_time.verify_core_loop0.body, advance (Select.indices x) i, bind_ok,
    uncurry_apply_pair, try8 _ (show i.val < 256 by omega), core.result.Result.expect,
    Std.lift, hx, ea, h1, eb, h2, ec]

theorem vc_loop0_prepared (x : Key) (coords : params.HtCoords) (hj : coords.j = word (Select.slot x))
    (rem k : Nat) (h : k + rem = 16) (a : Fors.Ind) (b c : Fors.Ctrs)
    (ha : agrees k a (Fors.idx x)) (hb : agrees k b (Fors.leafs x)) (hc : agrees k c (Fors.bases x)) :
    one_time.verify_core_loop0 (iter (Select.indices x) k) coords a b c =
      ok (coords, Fors.idx x, Fors.leafs x, Fors.bases x) := by
  induction rem generalizing k a b c with
  | zero =>
    have e : k = 16 := by omega
    subst k
    have ea := arr_eq (fun i => ha i i.isLt)
    have eb := arr_eq (fun i => hb i i.isLt)
    have ec := arr_eq (fun i => hc i i.isLt)
    unfold one_time.verify_core_loop0; rw [loop.eq_1]
    have f := end_iter (Select.indices x); rw [valLit] at f
    simp only [one_time.verify_core_loop0.body, f, bind_ok, uncurry_apply_pair, ea, eb, ec]
  | succ n ih =>
    obtain ⟨a', b', c', e, fa, fb, fc⟩ := vc_loop0_step x coords hj ⟨k, by omega⟩ a b c ha hb hc
    unfold one_time.verify_core_loop0; rw [loop.eq_1]
    simp only [e, bind_ok]
    exact ih (k + 1) (by omega) _ _ _ fa fb fc

theorem vc_loop0_all (x : Key) (coords : params.HtCoords) (hj : coords.j = word (Select.slot x))
    (a : Fors.Ind) (b c : Fors.Ctrs) :
    one_time.verify_core_loop0 (iter (Select.indices x) 0) coords a b c =
      ok (coords, Fors.idx x, Fors.leafs x, Fors.bases x) :=
  vc_loop0_prepared x coords hj 16 0 rfl a b c (by intro i; omega) (by intro i; omega) (by intro i; omega)

def vcMeta : A (Usize × Usize × Usize) 3#usize :=
  .make _ [(3104#usize, 4128#usize, params.H_L0),
           (4256#usize, 5280#usize, params.H_L1),
           (5408#usize, 6432#usize, params.H_L2)]

theorem vcMeta_eq (l : Fin 3) :
    elt vcMeta l = (word (Layout.wo l), word (Layout.ao l), word (htHeight l)) := by
  match l with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ =>
    simp only [elt, vcMeta, Std.Array.make_val, Layout.wo, Layout.ao, htHeight, params.H_L0, params.H_L1, params.H_L2]
    apply Prod.ext
    · apply asWord; rfl'
    · apply Prod.ext <;> apply asWord <;> rfl'

end Source.Desktop
#print axioms Source.Desktop.ht_coords_eq
#print axioms Source.Desktop.ct_eq_16_ok
#print axioms Source.Desktop.vc_loop0_all
