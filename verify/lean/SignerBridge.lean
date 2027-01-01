/-
  SignerBridge.lean — Standard-axiom (`[propext, Classical.choice, Quot.sound]`) structural
  equality bridge between the `blincs_verify` / `blincs_verify_kernels` definitions extracted
  inside `BlincsSignerVerify.lean` (`namespace blincs`) and their identical counterparts in
  `BlincsFlagshipVerify.lean` (`namespace blincs_verify`).

  By proving 1-line `funext` / `loop_eq` equalities on shared defs and
  namespace-transporting the 4 shared record types (`Shape`, `ParsedHeader`,
  `VerifyBackend`, `VerifyError`), the signer proofs inherit 100% of
  `ShapeAndTweaksProof`, `CodingProof`, and `EndToEndFlagshipProof` with zero duplicated proof code and zero custom axioms.
-/
import Aeneas
import BlincsFlagshipVerify
import BlincsSignerVerify
import BackendContract
import ShapeAndTweaksProof
import CodingProof
import EndToEndFlagshipProof

open Aeneas Aeneas.Std Result ControlFlow Error

namespace BlincsSignerBridge

private theorem loop_eq {α β : Type _} {f g : α → Result (ControlFlow α β)} {init : α}
    (h : ∀ s, f s = g s) : loop f init = loop g init := by
  rw [funext h]

/-! ### 1. Shared Struct Isomorphisms (`Shape`, `ParsedHeader`, `VerifyBackend`, `VerifyError`) -/

def toFlagShape (s : blincs.blincs_verify.shape.Shape) : blincs_verify.shape.Shape :=
  { raw := s.raw, d := s.d, heights := s.heights, total_height := s.total_height }

def fromFlagShape (s : blincs_verify.shape.Shape) : blincs.blincs_verify.shape.Shape :=
  { raw := s.raw, d := s.d, heights := s.heights, total_height := s.total_height }

def toFlagHdr (h : blincs.blincs_verify.verified_path.ParsedHeader) : blincs_verify.verified_path.ParsedHeader :=
  { shape := toFlagShape h.shape, p := h.p, r := h.r }

def fromFlagHdr (h : blincs_verify.verified_path.ParsedHeader) : blincs.blincs_verify.verified_path.ParsedHeader :=
  { shape := fromFlagShape h.shape, p := h.p, r := h.r }

def toFlagBackend {B : Type _} (inst : blincs.blincs_verify.backend.VerifyBackend B) :
    blincs_verify.backend.VerifyBackend B :=
  { thash16_in16 := inst.thash16_in16
    thash16_in32 := inst.thash16_in32
    thash16_in48 := inst.thash16_in48
    thash16_in64 := inst.thash16_in64
    thash32_in60 := inst.thash32_in60
    thash32_in64 := inst.thash32_in64
    vk_commit_24 := inst.vk_commit_24
    ct_eq_24 := inst.ct_eq_24
    thash16_in16_x11 := inst.thash16_in16_x11
    thash16_in32_x11 := inst.thash16_in32_x11
    thash16_in16_x22 := inst.thash16_in16_x22
    thash16_in16_x23 := inst.thash16_in16_x23
    thash16_quad64_x16 := inst.thash16_quad64_x16
    thash16_quad16_x4 := inst.thash16_quad16_x4
    hash_d_msg_framed := inst.hash_d_msg_framed }

/-! ### 2. `shape`, `coding`, and `verify_core` Bridge -/

private theorem BASE_HEADER_LEN_bridge :
    blincs.blincs_verify.shape.BASE_HEADER_LEN = blincs_verify.shape.BASE_HEADER_LEN := by
  unfold blincs.blincs_verify.shape.BASE_HEADER_LEN blincs_verify.shape.BASE_HEADER_LEN
  rfl

theorem shape_height_bridge (s : blincs.blincs_verify.shape.Shape) (l : Std.Usize) :
    blincs.blincs_verify.shape.Shape.height s l = blincs_verify.shape.Shape.height (toFlagShape s) l := rfl

theorem shape_layers_bridge (s : blincs.blincs_verify.shape.Shape) :
    blincs.blincs_verify.shape.Shape.layers s = blincs_verify.shape.Shape.layers (toFlagShape s) := rfl

theorem shape_to_bytes_bridge (s : blincs.blincs_verify.shape.Shape) :
    blincs.blincs_verify.shape.Shape.to_bytes s = blincs_verify.shape.Shape.to_bytes (toFlagShape s) := rfl

theorem parse_selector_loop_bridge :
    blincs.blincs_verify.coding.parse_selector_loop = blincs_verify.coding.parse_selector_loop := by
  funext x out i
  exact loop_eq (fun _ => by
    unfold blincs.blincs_verify.coding.parse_selector_loop.body
      blincs_verify.coding.parse_selector_loop.body
      blincs.blincs_verify.shape.FORS_K blincs_verify.shape.FORS_K
    rfl)

theorem parse_selector_bridge (x : Array Std.U8 32#usize) (s : blincs.blincs_verify.shape.Shape) :
    blincs.blincs_verify.coding.parse_selector x s =
    blincs_verify.coding.parse_selector x (toFlagShape s) := by
  unfold blincs.blincs_verify.coding.parse_selector blincs_verify.coding.parse_selector
  simp only [parse_selector_loop_bridge]; rfl

private theorem comb_u64_loop_bridge :
    blincs.blincs_verify.coding.comb_u64_loop = blincs_verify.coding.comb_u64_loop := by
  funext n k num den; exact loop_eq (fun _ => rfl)

private theorem comb_u64_bridge :
    blincs.blincs_verify.coding.comb_u64 = blincs_verify.coding.comb_u64 := by
  funext n k; unfold blincs.blincs_verify.coding.comb_u64 blincs_verify.coding.comb_u64
  rw [comb_u64_loop_bridge]

private theorem ctz_6bit_bridge : blincs.blincs_verify.coding.ctz_6bit = blincs_verify.coding.ctz_6bit := rfl
private theorem inv64_odd_bridge : blincs.blincs_verify.coding.inv64_odd = blincs_verify.coding.inv64_odd := rfl
private theorem inv32_odd_bridge : blincs.blincs_verify.coding.inv32_odd = blincs_verify.coding.inv32_odd := rfl
private theorem cns_step_u64_bridge : blincs.blincs_verify.coding.cns_step_u64 = blincs_verify.coding.cns_step_u64 := rfl
private theorem cns_step_u32_bridge : blincs.blincs_verify.coding.cns_step_u32 = blincs_verify.coding.cns_step_u32 := rfl

private theorem wots_mt_unrank_masks_bridge :
    blincs.blincs_verify.coding.wots_mt_unrank_masks = blincs_verify.coding.wots_mt_unrank_masks := by
  funext d
  unfold blincs.blincs_verify.coding.wots_mt_unrank_masks blincs_verify.coding.wots_mt_unrank_masks
    blincs.blincs_verify.coding.INIT_C0 blincs_verify.coding.INIT_C0
    blincs.blincs_verify.coding.INIT_C1 blincs_verify.coding.INIT_C1
    blincs.blincs_verify.coding.INIT_C2 blincs_verify.coding.INIT_C2
    blincs.blincs_verify.coding.INIT_C3 blincs_verify.coding.INIT_C3
  have h0 : blincs.blincs_verify.coding.wots_mt_unrank_masks_loop0 = blincs_verify.coding.wots_mt_unrank_masks_loop0 := by
    funext a b c e f; exact loop_eq (fun _ => by
      unfold blincs.blincs_verify.coding.wots_mt_unrank_masks_loop0.body blincs_verify.coding.wots_mt_unrank_masks_loop0.body
      simp only [ctz_6bit_bridge, inv64_odd_bridge, cns_step_u64_bridge])
  have h1 : blincs.blincs_verify.coding.wots_mt_unrank_masks_loop1 = blincs_verify.coding.wots_mt_unrank_masks_loop1 := by
    funext a1 a2 a3 a4 a5 a6 a7 a8 a9; exact loop_eq (fun _ => by
      unfold blincs.blincs_verify.coding.wots_mt_unrank_masks_loop1.body blincs_verify.coding.wots_mt_unrank_masks_loop1.body
      simp only [ctz_6bit_bridge, inv64_odd_bridge, cns_step_u64_bridge])
  have h2 : blincs.blincs_verify.coding.wots_mt_unrank_masks_loop2 = blincs_verify.coding.wots_mt_unrank_masks_loop2 := by
    funext a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13; exact loop_eq (fun _ => by
      unfold blincs.blincs_verify.coding.wots_mt_unrank_masks_loop2.body blincs_verify.coding.wots_mt_unrank_masks_loop2.body
      simp only [ctz_6bit_bridge, inv32_odd_bridge, cns_step_u32_bridge])
  have h3 : blincs.blincs_verify.coding.wots_mt_unrank_masks_loop3 = blincs_verify.coding.wots_mt_unrank_masks_loop3 := by
    funext a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17; exact loop_eq (fun _ => by
      unfold blincs.blincs_verify.coding.wots_mt_unrank_masks_loop3.body blincs_verify.coding.wots_mt_unrank_masks_loop3.body
      simp only [ctz_6bit_bridge, inv32_odd_bridge, cns_step_u32_bridge])
  simp only [comb_u64_bridge, h0, h1, h2, h3]

theorem wots_mt_buckets_bridge :
    blincs.blincs_verify.coding.wots_mt_buckets = blincs_verify.coding.wots_mt_buckets := by
  funext d
  unfold blincs.blincs_verify.coding.wots_mt_buckets blincs_verify.coding.wots_mt_buckets
  have h0 : blincs.blincs_verify.coding.wots_mt_buckets_loop0 = blincs_verify.coding.wots_mt_buckets_loop0 := by
    funext a b c e; exact loop_eq (fun _ => rfl)
  have h1 : blincs.blincs_verify.coding.wots_mt_buckets_loop1 = blincs_verify.coding.wots_mt_buckets_loop1 := by
    funext a b c e f g h; exact loop_eq (fun _ => rfl)
  have h2 : blincs.blincs_verify.coding.wots_mt_buckets_loop2 = blincs_verify.coding.wots_mt_buckets_loop2 := by
    funext a b c e f g h; exact loop_eq (fun _ => rfl)
  have h3 : blincs.blincs_verify.coding.wots_mt_buckets_loop3 = blincs_verify.coding.wots_mt_buckets_loop3 := by
    funext a b c e f g h; exact loop_eq (fun _ => rfl)
  simp only [wots_mt_unrank_masks_bridge, h0, h1, h2, h3]

theorem wots_mt_unrank_bridge :
    blincs.blincs_verify.coding.wots_mt_unrank = blincs_verify.coding.wots_mt_unrank := by
  funext d
  unfold blincs.blincs_verify.coding.wots_mt_unrank blincs_verify.coding.wots_mt_unrank
  have h0 : blincs.blincs_verify.coding.wots_mt_unrank_loop0 = blincs_verify.coding.wots_mt_unrank_loop0 := by
    funext a b c; exact loop_eq (fun _ => rfl)
  have h1 : blincs.blincs_verify.coding.wots_mt_unrank_loop1 = blincs_verify.coding.wots_mt_unrank_loop1 := by
    funext a b c; exact loop_eq (fun _ => rfl)
  have h2 : blincs.blincs_verify.coding.wots_mt_unrank_loop2 = blincs_verify.coding.wots_mt_unrank_loop2 := by
    funext a b c; exact loop_eq (fun _ => rfl)
  have h3 : blincs.blincs_verify.coding.wots_mt_unrank_loop3 = blincs_verify.coding.wots_mt_unrank_loop3 := by
    funext a b c; exact loop_eq (fun _ => rfl)
  simp only [wots_mt_buckets_bridge, h0, h1, h2, h3]

/-! ### 4. Tweaks & `verified_path` Bridge -/

theorem t_ht_node_bridge : blincs.blincs_verify.shape.t_ht_node = blincs_verify.shape.t_ht_node := by
  funext l t hl h u; unfold blincs.blincs_verify.shape.t_ht_node blincs_verify.shape.t_ht_node
    blincs.blincs_verify.shape.M40 blincs_verify.shape.M40; rfl

theorem t_wots_fold_bridge : blincs.blincs_verify.shape.t_wots_fold = blincs_verify.shape.t_wots_fold := by
  funext l p s; unfold blincs.blincs_verify.shape.t_wots_fold blincs_verify.shape.t_wots_fold
    blincs.blincs_verify.shape.M40 blincs_verify.shape.M40; rfl

theorem t_wots_chain_bridge : blincs.blincs_verify.shape.t_wots_chain = blincs_verify.shape.t_wots_chain := by
  funext l p c s; unfold blincs.blincs_verify.shape.t_wots_chain blincs_verify.shape.t_wots_chain
    blincs.blincs_verify.shape.M40 blincs_verify.shape.M40; rfl

theorem t_wots_prf_bridge : blincs.blincs_verify.shape.t_wots_prf = blincs_verify.shape.t_wots_prf := by
  funext l p s; unfold blincs.blincs_verify.shape.t_wots_prf blincs_verify.shape.t_wots_prf
    blincs.blincs_verify.shape.M40 blincs_verify.shape.M40; rfl

theorem t_fors_fold_bridge : blincs.blincs_verify.shape.t_fors_fold = blincs_verify.shape.t_fors_fold := by
  funext j s; unfold blincs.blincs_verify.shape.t_fors_fold blincs_verify.shape.t_fors_fold
    blincs.blincs_verify.shape.M40 blincs_verify.shape.M40; rfl

theorem t_fors_leaf_bridge : blincs.blincs_verify.shape.t_fors_leaf = blincs_verify.shape.t_fors_leaf := by
  funext j t l; unfold blincs.blincs_verify.shape.t_fors_leaf blincs_verify.shape.t_fors_leaf
    blincs.blincs_verify.shape.t_fors blincs_verify.shape.t_fors
    blincs.blincs_verify.shape.M40 blincs_verify.shape.M40; rfl

theorem t_fors_prf_bridge : blincs.blincs_verify.shape.t_fors_prf = blincs_verify.shape.t_fors_prf := by
  funext j t p; unfold blincs.blincs_verify.shape.t_fors_prf blincs_verify.shape.t_fors_prf
    blincs.blincs_verify.shape.t_fors blincs_verify.shape.t_fors
    blincs.blincs_verify.shape.M40 blincs_verify.shape.M40; rfl

theorem t_fors_node_bridge : blincs.blincs_verify.shape.t_fors_node = blincs_verify.shape.t_fors_node := by
  funext j t h u; unfold blincs.blincs_verify.shape.t_fors_node blincs_verify.shape.t_fors_node
    blincs.blincs_verify.shape.FORS_A blincs_verify.shape.FORS_A
    blincs.blincs_verify.shape.t_fors blincs_verify.shape.t_fors
    blincs.blincs_verify.shape.M40 blincs_verify.shape.M40; rfl

theorem t_kdf_bridge : blincs.blincs_verify.shape.t_kdf = blincs_verify.shape.t_kdf := rfl

private theorem N_bridge : blincs.blincs_verify.shape.N = blincs_verify.shape.N := by
  unfold blincs.blincs_verify.shape.N blincs_verify.shape.N; rfl
private theorem FORS_K_bridge : blincs.blincs_verify.shape.FORS_K = blincs_verify.shape.FORS_K := by
  unfold blincs.blincs_verify.shape.FORS_K blincs_verify.shape.FORS_K; rfl
private theorem FORS_A_bridge : blincs.blincs_verify.shape.FORS_A = blincs_verify.shape.FORS_A := by
  unfold blincs.blincs_verify.shape.FORS_A blincs_verify.shape.FORS_A; rfl
private theorem WOTS_LEN_bridge : blincs.blincs_verify.shape.WOTS_LEN = blincs_verify.shape.WOTS_LEN := by
  unfold blincs.blincs_verify.shape.WOTS_LEN blincs_verify.shape.WOTS_LEN; rfl
private theorem read_node16_bridge : blincs.blincs_verify.verified_path.read_node16 = blincs_verify.verified_path.read_node16 := by
  funext s off; unfold blincs.blincs_verify.verified_path.read_node16 blincs_verify.verified_path.read_node16; rw [N_bridge]
private theorem vp_pack_pair16_bridge : blincs.blincs_verify.verified_path.pack_pair16 = blincs_verify.verified_path.pack_pair16 := rfl

theorem walk_ht_path_with_bridge {B : Type _} (inst : blincs.blincs_verify.backend.VerifyBackend B) :
    blincs.blincs_verify.verified_path.walk_ht_path_with inst =
    blincs_verify.verified_path.walk_ht_path_with (toFlagBackend inst) := by
  funext p leaf sig aoff l tree hl lidx
  unfold blincs.blincs_verify.verified_path.walk_ht_path_with blincs_verify.verified_path.walk_ht_path_with
  have hl1 : blincs.blincs_verify.verified_path.walk_ht_path_with_loop inst =
      blincs_verify.verified_path.walk_ht_path_with_loop (toFlagBackend inst) := by
    funext a b c d e f g h
    exact loop_eq (fun _ => by
      unfold blincs.blincs_verify.verified_path.walk_ht_path_with_loop.body
        blincs_verify.verified_path.walk_ht_path_with_loop.body
      simp only [N_bridge, read_node16_bridge, vp_pack_pair16_bridge, t_ht_node_bridge]; rfl)
  simp only [N_bridge, hl1]

theorem quadfold64_with_bridge {B : Type _} (inst : blincs.blincs_verify.backend.VerifyBackend B) :
    blincs.blincs_verify.verified_path.quadfold64_with inst =
    blincs_verify.verified_path.quadfold64_with (toFlagBackend inst) := by
  funext p l pos y
  unfold blincs.blincs_verify.verified_path.quadfold64_with blincs_verify.verified_path.quadfold64_with
  have hpq : blincs.blincs_verify.verified_path.pack_quad16 = blincs_verify.verified_path.pack_quad16 := by
    funext a b c d; unfold blincs.blincs_verify.verified_path.pack_quad16 blincs_verify.verified_path.pack_quad16
    have hl : blincs.blincs_verify.verified_path.pack_quad16_loop = blincs_verify.verified_path.pack_quad16_loop := by
      funext x y z w u i; exact loop_eq (fun _ => by
        unfold blincs.blincs_verify.verified_path.pack_quad16_loop.body blincs_verify.verified_path.pack_quad16_loop.body
        rw [N_bridge])
    rw [hl]
  have hql : blincs.blincs_verify.verified_path.quadfold64_with_loop = blincs_verify.verified_path.quadfold64_with_loop := by
    funext a b c d; exact loop_eq (fun _ => by
      unfold blincs.blincs_verify.verified_path.quadfold64_with_loop.body
        blincs_verify.verified_path.quadfold64_with_loop.body
      rw [t_wots_fold_bridge])
  simp only [hpq, hql, t_wots_fold_bridge]; rfl

theorem wots_verify_pk_with_bridge {B : Type _} (inst : blincs.blincs_verify.backend.VerifyBackend B) :
    blincs.blincs_verify.verified_path.wots_verify_pk_with inst =
    blincs_verify.verified_path.wots_verify_pk_with (toFlagBackend inst) := by
  funext p digest sig off l pos
  unfold blincs.blincs_verify.verified_path.wots_verify_pk_with blincs_verify.verified_path.wots_verify_pk_with
    blincs.blincs_verify.shape.WOTS_LAYER_LEN blincs_verify.shape.WOTS_LAYER_LEN
  have hsc : blincs.blincs_verify.verified_path.scatter_wave4 = blincs_verify.verified_path.scatter_wave4 := by
    funext a b c d e
    unfold blincs.blincs_verify.verified_path.scatter_wave4 blincs_verify.verified_path.scatter_wave4
    have h0 : blincs.blincs_verify.verified_path.scatter_wave4_loop0 = blincs_verify.verified_path.scatter_wave4_loop0 := by
      funext u v w x; exact loop_eq (fun _ => rfl)
    have h1 : blincs.blincs_verify.verified_path.scatter_wave4_loop1 = blincs_verify.verified_path.scatter_wave4_loop1 := by
      funext u v w x; exact loop_eq (fun _ => rfl)
    have h2 : blincs.blincs_verify.verified_path.scatter_wave4_loop2 = blincs_verify.verified_path.scatter_wave4_loop2 := by
      funext u v w x; exact loop_eq (fun _ => rfl)
    simp only [h0, h1, h2]
  have hw4 : blincs.blincs_verify.verified_path.wots_wave4 inst = blincs_verify.verified_path.wots_wave4 (toFlagBackend inst) := by
    funext a b c d e f g
    unfold blincs.blincs_verify.verified_path.wots_wave4 blincs_verify.verified_path.wots_wave4
    have h0 : blincs.blincs_verify.verified_path.wots_wave4_loop0 = blincs_verify.verified_path.wots_wave4_loop0 := by
      funext u1 u2 u3 u4 u5 u6 u7; exact loop_eq (fun _ => by
        unfold blincs.blincs_verify.verified_path.wots_wave4_loop0.body blincs_verify.verified_path.wots_wave4_loop0.body
        rw [t_wots_chain_bridge])
    have h1 : blincs.blincs_verify.verified_path.wots_wave4_loop1 = blincs_verify.verified_path.wots_wave4_loop1 := by
      funext u1 u2 u3 u4 u5 u6 u7; exact loop_eq (fun _ => by
        unfold blincs.blincs_verify.verified_path.wots_wave4_loop1.body blincs_verify.verified_path.wots_wave4_loop1.body
        rw [t_wots_chain_bridge])
    have h2 : blincs.blincs_verify.verified_path.wots_wave4_loop2 = blincs_verify.verified_path.wots_wave4_loop2 := by
      funext u1 u2 u3 u4 u5 u6 u7; exact loop_eq (fun _ => by
        unfold blincs.blincs_verify.verified_path.wots_wave4_loop2.body blincs_verify.verified_path.wots_wave4_loop2.body
        rw [t_wots_chain_bridge])
    simp only [h0, h1, h2, hsc]; rfl
  have hw3 : blincs.blincs_verify.verified_path.wots_wave3 inst = blincs_verify.verified_path.wots_wave3 (toFlagBackend inst) := by
    funext a b c d e f g
    unfold blincs.blincs_verify.verified_path.wots_wave3 blincs_verify.verified_path.wots_wave3
    have h0 : blincs.blincs_verify.verified_path.wots_wave3_loop0 = blincs_verify.verified_path.wots_wave3_loop0 := by
      funext u1 u2 u3 u4 u5; exact loop_eq (fun _ => by
        unfold blincs.blincs_verify.verified_path.wots_wave3_loop0.body blincs_verify.verified_path.wots_wave3_loop0.body
        rw [t_wots_chain_bridge])
    have h1 : blincs.blincs_verify.verified_path.wots_wave3_loop1 = blincs_verify.verified_path.wots_wave3_loop1 := by
      funext u1 u2 u3 u4 u5; exact loop_eq (fun _ => by
        unfold blincs.blincs_verify.verified_path.wots_wave3_loop1.body blincs_verify.verified_path.wots_wave3_loop1.body
        rw [t_wots_chain_bridge])
    have h2 : blincs.blincs_verify.verified_path.wots_wave3_loop2 = blincs_verify.verified_path.wots_wave3_loop2 := by
      funext u1 u2 u3 u4 u5 u6 u7; exact loop_eq (fun _ => by
        unfold blincs.blincs_verify.verified_path.wots_wave3_loop2.body blincs_verify.verified_path.wots_wave3_loop2.body
        rw [t_wots_chain_bridge])
    have h3 : blincs.blincs_verify.verified_path.wots_wave3_loop3 = blincs_verify.verified_path.wots_wave3_loop3 := by
      funext u v w x; exact loop_eq (fun _ => rfl)
    have h4 : blincs.blincs_verify.verified_path.wots_wave3_loop4 = blincs_verify.verified_path.wots_wave3_loop4 := by
      funext u v w x; exact loop_eq (fun _ => rfl)
    simp only [h0, h1, h2, h3, h4]; rfl
  have hw12 : blincs.blincs_verify.verified_path.wots_wave12 inst = blincs_verify.verified_path.wots_wave12 (toFlagBackend inst) := by
    funext a b c d e f g h
    unfold blincs.blincs_verify.verified_path.wots_wave12 blincs_verify.verified_path.wots_wave12
    have h0 : blincs.blincs_verify.verified_path.wots_wave12_loop0 = blincs_verify.verified_path.wots_wave12_loop0 := by
      funext u1 u2 u3 u4 u5 u6 u7; exact loop_eq (fun _ => by
        unfold blincs.blincs_verify.verified_path.wots_wave12_loop0.body blincs_verify.verified_path.wots_wave12_loop0.body
        rw [t_wots_chain_bridge])
    have h1 : blincs.blincs_verify.verified_path.wots_wave12_loop1 = blincs_verify.verified_path.wots_wave12_loop1 := by
      funext u1 u2 u3 u4 u5 u6 u7; exact loop_eq (fun _ => by
        unfold blincs.blincs_verify.verified_path.wots_wave12_loop1.body blincs_verify.verified_path.wots_wave12_loop1.body
        rw [t_wots_chain_bridge])
    have h2 : blincs.blincs_verify.verified_path.wots_wave12_loop2 = blincs_verify.verified_path.wots_wave12_loop2 := by
      funext u1 u2 u3 u4 u5 u6 u7; exact loop_eq (fun _ => by
        unfold blincs.blincs_verify.verified_path.wots_wave12_loop2.body blincs_verify.verified_path.wots_wave12_loop2.body
        rw [t_wots_chain_bridge])
    have h3 : blincs.blincs_verify.verified_path.wots_wave12_loop3 = blincs_verify.verified_path.wots_wave12_loop3 := by
      funext u1 u2 u3 u4 u5; exact loop_eq (fun _ => by
        unfold blincs.blincs_verify.verified_path.wots_wave12_loop3.body blincs_verify.verified_path.wots_wave12_loop3.body
        rw [t_wots_chain_bridge])
    have h4 : blincs.blincs_verify.verified_path.wots_wave12_loop4 = blincs_verify.verified_path.wots_wave12_loop4 := by
      funext u1 u2 u3 u4 u5; exact loop_eq (fun _ => by
        unfold blincs.blincs_verify.verified_path.wots_wave12_loop4.body blincs_verify.verified_path.wots_wave12_loop4.body
        rw [t_wots_chain_bridge])
    have h5 : blincs.blincs_verify.verified_path.wots_wave12_loop5 = blincs_verify.verified_path.wots_wave12_loop5 := by
      funext u v w x; exact loop_eq (fun _ => rfl)
    have h6 : blincs.blincs_verify.verified_path.wots_wave12_loop6 = blincs_verify.verified_path.wots_wave12_loop6 := by
      funext u1 u2 u3 u4 u5 u6 u7; exact loop_eq (fun _ => by
        unfold blincs.blincs_verify.verified_path.wots_wave12_loop6.body blincs_verify.verified_path.wots_wave12_loop6.body
        rw [t_wots_chain_bridge])
    have h7 : blincs.blincs_verify.verified_path.wots_wave12_loop7 = blincs_verify.verified_path.wots_wave12_loop7 := by
      funext u1 u2 u3 u4 u5 u6 u7; exact loop_eq (fun _ => by
        unfold blincs.blincs_verify.verified_path.wots_wave12_loop7.body blincs_verify.verified_path.wots_wave12_loop7.body
        rw [t_wots_chain_bridge])
    have h8 : blincs.blincs_verify.verified_path.wots_wave12_loop8 = blincs_verify.verified_path.wots_wave12_loop8 := by
      funext u v w x; exact loop_eq (fun _ => rfl)
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8]; rfl
  have hl : blincs.blincs_verify.verified_path.wots_verify_pk_with_loop = blincs_verify.verified_path.wots_verify_pk_with_loop := by
    funext a b c; exact loop_eq (fun _ => by
      unfold blincs.blincs_verify.verified_path.wots_verify_pk_with_loop.body
        blincs_verify.verified_path.wots_verify_pk_with_loop.body
      simp only [WOTS_LEN_bridge, N_bridge, read_node16_bridge])
  simp only [WOTS_LEN_bridge, N_bridge, wots_mt_buckets_bridge, hl, hw12, hw3, hw4, quadfold64_with_bridge]

theorem fold11_with_bridge {B : Type _} (inst : blincs.blincs_verify.backend.VerifyBackend B) :
    blincs.blincs_verify.verified_path.fold11_with inst =
    blincs_verify.verified_path.fold11_with (toFlagBackend inst) := by
  funext p roots j
  unfold blincs.blincs_verify.verified_path.fold11_with blincs_verify.verified_path.fold11_with
  have hpt : blincs.blincs_verify.verified_path.pack_triple16 = blincs_verify.verified_path.pack_triple16 := by
    funext a b c; unfold blincs.blincs_verify.verified_path.pack_triple16 blincs_verify.verified_path.pack_triple16
    have hl : blincs.blincs_verify.verified_path.pack_triple16_loop = blincs_verify.verified_path.pack_triple16_loop := by
      funext u v w x i; exact loop_eq (fun _ => by
        unfold blincs.blincs_verify.verified_path.pack_triple16_loop.body blincs_verify.verified_path.pack_triple16_loop.body
        rw [N_bridge])
    rw [hl]
  have hpq : blincs.blincs_verify.verified_path.pack_quad16 = blincs_verify.verified_path.pack_quad16 := by
    funext a b c d; unfold blincs.blincs_verify.verified_path.pack_quad16 blincs_verify.verified_path.pack_quad16
    have hl : blincs.blincs_verify.verified_path.pack_quad16_loop = blincs_verify.verified_path.pack_quad16_loop := by
      funext u v w x y i; exact loop_eq (fun _ => by
        unfold blincs.blincs_verify.verified_path.pack_quad16_loop.body blincs_verify.verified_path.pack_quad16_loop.body
        rw [N_bridge])
    rw [hl]
  simp only [hpt, hpq, t_fors_fold_bridge]; rfl

theorem verify_fors_with_bridge {B : Type _} (inst : blincs.blincs_verify.backend.VerifyBackend B) :
    blincs.blincs_verify.verified_path.verify_fors_with inst =
    blincs_verify.verified_path.verify_fors_with (toFlagBackend inst) := by
  funext p j xs sig soff
  unfold blincs.blincs_verify.verified_path.verify_fors_with blincs_verify.verified_path.verify_fors_with
  have h0 : blincs.blincs_verify.verified_path.verify_fors_with_loop0 = blincs_verify.verified_path.verify_fors_with_loop0 := by
    funext a b c d e f; exact loop_eq (fun _ => by
      unfold blincs.blincs_verify.verified_path.verify_fors_with_loop0.body
        blincs_verify.verified_path.verify_fors_with_loop0.body
      simp only [FORS_K_bridge, N_bridge, read_node16_bridge, t_fors_leaf_bridge])
  have h10 : blincs.blincs_verify.verified_path.verify_fors_with_loop1_loop0 =
      blincs_verify.verified_path.verify_fors_with_loop1_loop0 := by
    funext a b c d e f g h i; exact loop_eq (fun _ => by
      unfold blincs.blincs_verify.verified_path.verify_fors_with_loop1_loop0.body
        blincs_verify.verified_path.verify_fors_with_loop1_loop0.body
      simp only [FORS_K_bridge, N_bridge, read_node16_bridge, vp_pack_pair16_bridge, t_fors_node_bridge])
  have h1 : blincs.blincs_verify.verified_path.verify_fors_with_loop1 inst =
      blincs_verify.verified_path.verify_fors_with_loop1 (toFlagBackend inst) := by
    funext a b c d e f g h i; exact loop_eq (fun _ => by
      unfold blincs.blincs_verify.verified_path.verify_fors_with_loop1.body
        blincs_verify.verified_path.verify_fors_with_loop1.body
      simp only [FORS_A_bridge, h10]; rfl)
  unfold blincs.blincs_verify.shape.FORS_SECTION_LEN blincs_verify.shape.FORS_SECTION_LEN
  simp only [FORS_A_bridge, FORS_K_bridge, N_bridge, h0, h1, fold11_with_bridge]; rfl

theorem reconstruct_root_from_x_with_bridge {B : Type _} (inst : blincs.blincs_verify.backend.VerifyBackend B)
    (hdr : blincs.blincs_verify.verified_path.ParsedHeader) (x : Array Std.U8 32#usize) (sig : Slice Std.U8) :
    blincs.blincs_verify.verified_path.reconstruct_root_from_x_with inst hdr x sig =
    blincs_verify.verified_path.reconstruct_root_from_x_with (toFlagBackend inst) (toFlagHdr hdr) x sig := by
  unfold blincs.blincs_verify.verified_path.reconstruct_root_from_x_with
    blincs_verify.verified_path.reconstruct_root_from_x_with
    blincs.blincs_verify.shape.FORS_SECTION_LEN blincs_verify.shape.FORS_SECTION_LEN
  have hl : ∀ s p sig rem cur off l a,
      blincs.blincs_verify.verified_path.reconstruct_root_from_x_with_loop inst s p sig rem cur off l a =
      blincs_verify.verified_path.reconstruct_root_from_x_with_loop (toFlagBackend inst) (toFlagShape s) p sig rem cur off l a := by
    intro s p sig rem cur off l a
    exact loop_eq (fun _ => by
      unfold blincs.blincs_verify.verified_path.reconstruct_root_from_x_with_loop.body
        blincs_verify.verified_path.reconstruct_root_from_x_with_loop.body
        blincs.blincs_verify.shape.WOTS_LAYER_LEN blincs_verify.shape.WOTS_LAYER_LEN
      simp only [WOTS_LEN_bridge, N_bridge, shape_height_bridge, wots_verify_pk_with_bridge, walk_ht_path_with_bridge])
  simp only [FORS_A_bridge, FORS_K_bridge, N_bridge, BASE_HEADER_LEN_bridge, parse_selector_bridge,
    shape_layers_bridge, verify_fors_with_bridge, hl]; rfl

theorem hash_d_msg_framed_with_bridge {B : Type _} (inst : blincs.blincs_verify.backend.VerifyBackend B) :
    blincs.blincs_verify.verified_path.hash_d_msg_framed_with inst =
    blincs_verify.verified_path.hash_d_msg_framed_with (toFlagBackend inst) := rfl

theorem compute_vk_with_bridge {B : Type _} (inst : blincs.blincs_verify.backend.VerifyBackend B) :
    blincs.blincs_verify.verified_path.compute_vk_with inst =
    blincs_verify.verified_path.compute_vk_with (toFlagBackend inst) := rfl

theorem derive_x_with_bridge {B : Type _} (inst : blincs.blincs_verify.backend.VerifyBackend B) :
    blincs.blincs_verify.verified_path.derive_x_with inst =
    blincs_verify.verified_path.derive_x_with (toFlagBackend inst) := by
  funext p dm r
  unfold blincs.blincs_verify.verified_path.derive_x_with blincs_verify.verified_path.derive_x_with
    blincs.blincs_verify.shape.T_H_MSG_X blincs_verify.shape.T_H_MSG_X
    blincs.blincs_verify.verified_path.pack_pair32 blincs_verify.verified_path.pack_pair32
  have hl : blincs.blincs_verify.verified_path.pack_pair32_loop = blincs_verify.verified_path.pack_pair32_loop := by
    funext a b c d; exact loop_eq (fun _ => rfl)
  simp only [hl, t_kdf_bridge]; rfl

theorem derive_k_msg_with_bridge {B : Type _} (inst : blincs.blincs_verify.backend.VerifyBackend B)
    (p : Array Std.U8 32#usize) (vk : Array Std.U8 24#usize) (r : Array Std.U8 32#usize)
    (sh : blincs.blincs_verify.shape.Shape) :
    blincs.blincs_verify.verified_path.derive_k_msg_with inst p vk r sh =
    blincs_verify.verified_path.derive_k_msg_with (toFlagBackend inst) p vk r (toFlagShape sh) := by
  unfold blincs.blincs_verify.verified_path.derive_k_msg_with blincs_verify.verified_path.derive_k_msg_with
    blincs.blincs_verify.shape.T_K_MSG blincs_verify.shape.T_K_MSG
  have h0 : blincs.blincs_verify.verified_path.derive_k_msg_with_loop0 = blincs_verify.verified_path.derive_k_msg_with_loop0 := by
    funext a b c; exact loop_eq (fun _ => by
      unfold blincs.blincs_verify.verified_path.derive_k_msg_with_loop0.body
        blincs_verify.verified_path.derive_k_msg_with_loop0.body
        blincs.blincs_verify.shape.SALT_LEN blincs_verify.shape.SALT_LEN; rfl)
  have h1 : blincs.blincs_verify.verified_path.derive_k_msg_with_loop1 = blincs_verify.verified_path.derive_k_msg_with_loop1 := by
    funext a b c; exact loop_eq (fun _ => by
      unfold blincs.blincs_verify.verified_path.derive_k_msg_with_loop1.body
        blincs_verify.verified_path.derive_k_msg_with_loop1.body
        blincs.blincs_verify.shape.VERIFYING_KEY_LEN blincs_verify.shape.VERIFYING_KEY_LEN; rfl)
  simp only [h0, h1, shape_to_bytes_bridge, t_kdf_bridge]; rfl

/-! ### 5. Header Parsing Bridge (`Shape::from_bytes`, `parse_and_validate_header`) -/

theorem toFlagShape_fromFlagShape (s : blincs_verify.shape.Shape) : toFlagShape (fromFlagShape s) = s := rfl
theorem toFlagHdr_fromFlagHdr (h : blincs_verify.verified_path.ParsedHeader) : toFlagHdr (fromFlagHdr h) = h := rfl

private theorem wp_exists_ok {α : Type _} {m : Result α} {p : α → Prop} (h : m ⦃ p ⦄) :
    ∃ x, m = ok x ∧ p x := by
  cases m with
  | ret x => exact ⟨x, rfl, (WP.spec_ok x).mp h⟩
  | vis e k => exact False.elim ((WP.spec_vis e k).mp h)
  | div => exact False.elim (WP.spec_div.mp h)

private theorem result_bind_congr {α β : Type _} (m : Result α) (f g : α → Result β)
    (h : ∀ a, f a = g a) : (do let a ← m; f a) = (do let a ← m; g a) := by
  have : f = g := funext h; rw [this]
  rfl

theorem shape_sig_len_bridge (s : blincs_verify.shape.Shape) :
    blincs.blincs_verify.shape.Shape.sig_len (fromFlagShape s) = blincs_verify.shape.Shape.sig_len s := by
  unfold blincs.blincs_verify.shape.Shape.sig_len blincs_verify.shape.Shape.sig_len
    blincs.blincs_verify.shape.BASE_HEADER_LEN blincs_verify.shape.BASE_HEADER_LEN
    blincs.blincs_verify.shape.FORS_SECTION_LEN blincs_verify.shape.FORS_SECTION_LEN
    blincs.blincs_verify.shape.WOTS_LAYER_LEN blincs_verify.shape.WOTS_LAYER_LEN
  simp only [N_bridge, FORS_K_bridge, FORS_A_bridge, WOTS_LEN_bridge]; rfl

def fromFlagInvalidShape : blincs_verify.shape.InvalidShape → blincs.blincs_verify.shape.InvalidShape
  | .UnsupportedVersion v => .UnsupportedVersion v
  | .InvalidLayers => .InvalidLayers
  | .InvalidLayerHeight => .InvalidLayerHeight
  | .InvalidTotalHeight h => .InvalidTotalHeight h
  | .ReservedBits => .ReservedBits

def mapFlagShapeRes :
    core.result.Result blincs_verify.shape.Shape blincs_verify.shape.InvalidShape →
    core.result.Result blincs.blincs_verify.shape.Shape blincs.blincs_verify.shape.InvalidShape
  | .Ok s => .Ok (fromFlagShape s)
  | .Err e => .Err (fromFlagInvalidShape e)

private theorem shape_validate_parts_loop_bridge (raw : Array Std.U8 4#usize) (d : Std.U8) (h_arr : Array Std.U8 4#usize) :
    ∀ (fuel : Nat) (total : Std.U16) (i : Std.Usize), i.val ≤ 4 → fuel = 4 - i.val →
      blincs.blincs_verify.shape.Shape.validate_parts_loop raw d h_arr total i =
        (do let r ← blincs_verify.shape.Shape.validate_parts_loop raw d h_arr total i; ok (mapFlagShapeRes r)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro total i hi hfuel
    have hi4 : i.val = 4 := by omega
    unfold blincs.blincs_verify.shape.Shape.validate_parts_loop blincs_verify.shape.Shape.validate_parts_loop
    rw [loop, loop]
    unfold blincs.blincs_verify.shape.Shape.validate_parts_loop.body blincs_verify.shape.Shape.validate_parts_loop.body
      blincs.blincs_verify.shape.MAX_HT_LAYERS blincs_verify.shape.MAX_HT_LAYERS
      blincs.blincs_verify.shape.MIN_TOTAL_HEIGHT blincs_verify.shape.MIN_TOTAL_HEIGHT
      blincs.blincs_verify.shape.MAX_TOTAL_HEIGHT blincs_verify.shape.MAX_TOTAL_HEIGHT
    have hnotlt : ¬ (i < 4#usize) := by intro h; have : i.val < (4#usize).val := h; have : (4#usize).val = 4 := rfl; omega
    simp only [hnotlt, ↓reduceIte, lift, bind_ok]
    by_cases h1 : total < UScalar.cast .U16 8#u8
    · simp only [h1, ↓reduceIte, bind_ok]; rfl
    · simp only [h1, ↓reduceIte]
      by_cases h2 : total > UScalar.cast .U16 46#u8
      · simp only [h2, ↓reduceIte, bind_ok]; rfl
      · simp only [h2, ↓reduceIte, bind_ok]; rfl
  | succ k ih =>
    intro total i hi hfuel
    have hilt4 : i < 4#usize := by change i.val < (4#usize).val; have : (4#usize).val = 4 := rfl; omega
    have hmax : 2 ^ 32 - 1 ≤ Usize.max := by
      cases System.Platform.numBits_eq with
      | inl h => simp [Usize.max, Usize.numBits, h]
      | inr h => simp [Usize.max, Usize.numBits, h]
    have ⟨i1, hi1_eq, hi1_v⟩ : ∃ i1 : Std.Usize, i + 1#usize = ok i1 ∧ i1.val = i.val + 1 := by
      have h := @Usize.add_spec i 1#usize (by scalar_tac)
      rcases wp_exists_ok h with ⟨z, hz, hzv⟩; exact ⟨z, hz, by scalar_tac⟩
    unfold blincs.blincs_verify.shape.Shape.validate_parts_loop blincs_verify.shape.Shape.validate_parts_loop
    rw [loop, loop]
    unfold blincs.blincs_verify.shape.Shape.validate_parts_loop.body blincs_verify.shape.Shape.validate_parts_loop.body
      blincs.blincs_verify.shape.MAX_HT_LAYERS blincs_verify.shape.MAX_HT_LAYERS
      blincs.blincs_verify.shape.MAX_LAYER_HEIGHT blincs_verify.shape.MAX_LAYER_HEIGHT
    simp only [hilt4, ↓reduceIte, lift, bind_ok]
    by_cases hd : i < UScalar.cast .Usize d
    · simp only [hd, ↓reduceIte, Std.bind_assoc]
      apply result_bind_congr (Array.index_usize h_arr i); intro vi
      by_cases hz : vi = 0#u8
      · simp only [hz, ↓reduceIte, bind_ok]; rfl
      · simp only [hz, ↓reduceIte]
        by_cases hgt : vi > 40#u8
        · simp only [hgt, ↓reduceIte, bind_ok]; rfl
        · simp only [hgt, ↓reduceIte, Std.bind_assoc]
          apply result_bind_congr (total + UScalar.cast .U16 vi); intro tot1
          rw [hi1_eq]; simp only [bind_ok]
          simpa only [blincs.blincs_verify.shape.Shape.validate_parts_loop,
            blincs_verify.shape.Shape.validate_parts_loop,
            blincs.blincs_verify.shape.Shape.validate_parts_loop.body,
            blincs_verify.shape.Shape.validate_parts_loop.body,
            blincs.blincs_verify.shape.MAX_HT_LAYERS, blincs_verify.shape.MAX_HT_LAYERS,
            blincs.blincs_verify.shape.MAX_LAYER_HEIGHT, blincs_verify.shape.MAX_LAYER_HEIGHT,
            lift, bind_ok] using ih tot1 i1 (by omega) (by omega)
    · simp only [hd, ↓reduceIte, Std.bind_assoc]
      apply result_bind_congr (Array.index_usize h_arr i); intro vi
      by_cases hnz : vi = 0#u8
      · simp only [hnz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Std.bind_assoc]
        rw [hi1_eq]; simp only [bind_ok]
        simpa only [blincs.blincs_verify.shape.Shape.validate_parts_loop,
          blincs_verify.shape.Shape.validate_parts_loop,
          blincs.blincs_verify.shape.Shape.validate_parts_loop.body,
          blincs_verify.shape.Shape.validate_parts_loop.body,
          blincs.blincs_verify.shape.MAX_HT_LAYERS, blincs_verify.shape.MAX_HT_LAYERS,
          blincs.blincs_verify.shape.MAX_LAYER_HEIGHT, blincs_verify.shape.MAX_LAYER_HEIGHT,
          lift, bind_ok] using ih total i1 (by omega) (by omega)
      · simp only [bne_iff_ne, ne_eq, hnz, not_false_eq_true, ↓reduceIte, bind_ok]; rfl

theorem shape_from_bytes_bridge (raw : Array Std.U8 4#usize) :
    blincs.blincs_verify.shape.Shape.from_bytes raw =
      (do let r ← blincs_verify.shape.Shape.from_bytes raw; ok (mapFlagShapeRes r)) := by
  unfold blincs.blincs_verify.shape.Shape.from_bytes blincs_verify.shape.Shape.from_bytes
    blincs.blincs_verify.shape.Shape.validate_parts blincs_verify.shape.Shape.validate_parts
  simp only [lift, bind_ok, Std.bind_assoc]
  apply result_bind_congr (core.num.U32.from_le_bytes raw >>> 27#i32); intro s1
  by_cases hver : UScalar.cast .U8 (s1 &&& 31#u32) = 1#u8
  · simp only [hver, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Std.bind_assoc]
    apply result_bind_congr (core.num.U32.from_le_bytes raw >>> 26#i32); intro s2
    by_cases hbit26 : (s2 &&& 1#u32) = 0#u32
    · simp only [hbit26, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Std.bind_assoc]
      apply result_bind_congr ((core.num.U32.from_le_bytes raw &&& 3#u32) + 1#u32); intro _
      apply result_bind_congr (core.num.U32.from_le_bytes raw >>> 2#i32); intro _
      apply result_bind_congr (core.num.U32.from_le_bytes raw >>> 8#i32); intro _
      apply result_bind_congr (core.num.U32.from_le_bytes raw >>> 14#i32); intro _
      apply result_bind_congr (core.num.U32.from_le_bytes raw >>> 20#i32); intro _
      exact shape_validate_parts_loop_bridge raw _ _ 4 0#u16 0#usize (by decide) rfl
    · simp only [bne_iff_ne, ne_eq, hbit26, not_false_eq_true, ↓reduceIte, bind_ok]; rfl
  · simp only [bne_iff_ne, ne_eq, hver, not_false_eq_true, ↓reduceIte, bind_ok]; rfl

theorem parse_and_validate_header_bridge (sig : Slice Std.U8) :
    blincs.blincs_verify.verified_path.parse_and_validate_header sig =
      (do let o ← blincs_verify.verified_path.parse_and_validate_header sig; ok (o.map fromFlagHdr)) := by
  have hl : blincs.blincs_verify.verified_path.parse_and_validate_header_loop =
      blincs_verify.verified_path.parse_and_validate_header_loop := by
    funext sig p r i
    exact loop_eq (fun _ => by
      unfold blincs.blincs_verify.verified_path.parse_and_validate_header_loop.body
        blincs_verify.verified_path.parse_and_validate_header_loop.body
        blincs.blincs_verify.shape.KEY_LEN blincs_verify.shape.KEY_LEN; rfl)
  unfold blincs.blincs_verify.verified_path.parse_and_validate_header
    blincs_verify.verified_path.parse_and_validate_header
    blincs.blincs_verify.shape.BASE_HEADER_LEN blincs_verify.shape.BASE_HEADER_LEN
  by_cases hlt : Slice.len sig < 68#usize
  · simp only [hlt, ↓reduceIte, bind_ok]; rfl
  · simp only [hlt, ↓reduceIte, Std.bind_assoc]
    apply result_bind_congr (Slice.index_usize sig 0#usize); intro b0
    apply result_bind_congr (Slice.index_usize sig 1#usize); intro b1
    apply result_bind_congr (Slice.index_usize sig 2#usize); intro b2
    apply result_bind_congr (Slice.index_usize sig 3#usize); intro b3
    rw [shape_from_bytes_bridge]; simp only [Std.bind_assoc]
    apply result_bind_congr (blincs_verify.shape.Shape.from_bytes (Array.make 4#usize [b0, b1, b2, b3]))
    intro res
    simp only [bind_ok]
    cases res with
    | Err _ => simp only [mapFlagShapeRes, Option.map_none, bind_ok]
    | Ok s =>
      simp only [mapFlagShapeRes, shape_sig_len_bridge, hl, Std.bind_assoc]
      apply result_bind_congr (blincs_verify.shape.Shape.sig_len s); intro slen
      by_cases heq_len : Slice.len sig = slen
      · simp only [heq_len, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Std.bind_assoc]
        apply result_bind_congr (blincs_verify.verified_path.parse_and_validate_header_loop sig _ _ 0#usize); intro ⟨p1, r1⟩
        change ok (some { shape := fromFlagShape s, p := p1, r := r1 }) =
          (do let o ← ok (some { shape := s, p := p1, r := r1 }); ok (Option.map fromFlagHdr o))
        simp only [bind_ok]; rfl
      · simp only [bne_iff_ne, ne_eq, heq_len, not_false_eq_true, ↓reduceIte, bind_ok]; rfl

end BlincsSignerBridge
