/-
  HostHypertreeProof.lean — Formal verification of the host wide-SIMD hypertree signer,
  TopCache management, and top-tree frontier construction in `src/one_time.rs` (`--features std`):
    - `one_time.TreeCtx.new`
    - `one_time.eval_subtree_host` (both single-tile `sub_h ≤ 8` and multi-tile `sub_h > 8`
      streaming stack)
    - `params.cache_p_cut`
    - `one_time.reduce_top_cache_upper`
    - `one_time.TopCache.{frontier_len, p_cut, frontier, write_upper_auth_path,
      export_frontier, from_frontier_bytes}`
    - `one_time.compute_frontier_slice` (both `p_cut < 8` and `p_cut ≥ 8`)
    - `one_time.sign_hypertree_host` (including C2 frontier-mismatch fail-stop)

  Zero custom axioms, zero `opaque`, zero `sorry`.
-/
import Aeneas
import BlincsFlagshipVerify
import BlincsHostVerify
import BlincsSpec
import SignerSpec
import BackendContract
import ShapeAndTweaksProof
import ServilVerifyProof
import ServilSignerProof
import SignerCoreProof
import HostContract
import HostForsProof
import HostWotsTileProof

open Aeneas Aeneas.Std Result ControlFlow Error
open BlincsSpec BlincsSignerSpec BlincsFlagshipProof BlincsShapeProof
open BlincsServilVerifyProof BlincsServilSignerProof BlincsHostProof
open BlincsHostForsProof BlincsHostWotsTileProof

set_option linter.concreteInstances false
set_option warn.classDefReducibility false
set_option maxHeartbeats 1600000

namespace BlincsHostHypertreeProof

/-! ### 1. `TreeCtx.new` and Bit/Tile Arithmetic Helpers -/

theorem host_tree_ctx_new_spec [host : Blake3CoreHost] (hCore : Blake3CoreHostSound)
    (sk : BlincsHost.blincs.params.SecretKey)
    (layer : Std.U8) (tree : Std.U64) (full_hl : Std.U8)
    (hlay : layer.val < 4) (hhl_pos : 1 ≤ full_hl.val) (hhl_le : full_hl.val ≤ 40)
    (htree_bd : (tree.val + 1) * 2 ^ full_hl.val ≤ 2 ^ 46) :
    BlincsHost.blincs.one_time.TreeCtx.new sk layer tree full_hl ⦃ ctx =>
      ctx.layer = layer ∧ ctx.tree = tree ∧ ctx.full_hl = full_hl ∧
      TreeCtxValid hCore ctx (bytesToList sk.p) ⦄ := by
  unfold BlincsHost.blincs.one_time.TreeCtx.new
  step with host_pub_bulk_spec hCore sk as ⟨c, hc⟩
  step with host_pub_on_core_spec hCore sk as ⟨c1, hc1⟩
  exact ⟨hc, hc1, hlay, hhl_pos, hhl_le, htree_bd⟩

private theorem two_pow_eq_two_mul {n : Nat} (hn : 1 ≤ n) : 2 ^ n = 2 * 2 ^ (n - 1) := by
  have h1 : n = (n - 1) + 1 := by omega
  conv_lhs => rw [h1, Nat.pow_succ']

private theorem mul_add_pred_div {q d : Nat} (hd : 0 < d) : (q * d + (d - 1)) / d = q := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt (by omega), Nat.zero_add]

private theorem pos_align_mod_2_40 (tree hl off len : Nat)
    (hhl : hl ≤ 40) (hlen : 1 ≤ len) (hoff : off + len ≤ 2 ^ hl) :
    (tree * 2 ^ hl + off) % 2 ^ 40 + len ≤ 2 ^ 40 := by
  have hle2 : 2 ^ hl ≤ 2 ^ 40 := Nat.pow_le_pow_right (by omega : 0 < 2) hhl
  have hdiv : 2 ^ hl ∣ 2 ^ 40 := Nat.pow_dvd_pow 2 hhl
  have hmod1 : (tree * 2 ^ hl) % 2 ^ 40 + 2 ^ hl ≤ 2 ^ 40 := by
    rcases hdiv with ⟨q, hq⟩
    have hq_pos : 0 < q := by
      have hpos40 : 0 < 2 ^ 40 := by decide
      nlinarith
    have hm : (tree * 2 ^ hl) % (2 ^ hl * q) = (tree % q) * 2 ^ hl := by
      rw [Nat.mul_comm (2 ^ hl) q, Nat.mul_mod_mul_right]
    rw [hq, hm]
    have hlt_q : tree % q + 1 ≤ q := Nat.mod_lt _ hq_pos
    have hmul := Nat.mul_le_mul_right (2 ^ hl) hlt_q
    rw [Nat.add_mul, Nat.one_mul] at hmul
    linarith
  have hmod_off : off % 2 ^ 40 = off := Nat.mod_eq_of_lt (by omega)
  have hmod_sum : (tree * 2 ^ hl + off) % 2 ^ 40 = (tree * 2 ^ hl) % 2 ^ 40 + off := by
    rw [Nat.add_mod, hmod_off, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Unique tile index `t` at which the streaming carry loop visits level `k` (`8 ≤ k < sub_h`)
    with `idx = (local_target / 2^k) ^^^ 1`. -/
def hitTile (local_target k : Nat) : Nat :=
  ((local_target / 2 ^ k) ^^^ 1) * 2 ^ (k - 8) + (2 ^ (k - 8) - 1)

theorem xor_one_lt_pow {a n : Nat} (hn : 1 ≤ n) (ha : a < 2 ^ n) :
    a ^^^ 1 < 2 ^ n := by
  have hev := two_pow_eq_two_mul hn
  by_cases hp : a % 2 = 0
  · rw [nat_xor_one_even a hp]; omega
  · have ho : a % 2 = 1 := by omega
    rw [nat_xor_one_odd a ho]; omega

theorem hitTile_lt (local_target sub_h k : Nat) (hk_lo : 8 ≤ k) (hk_hi : k < sub_h)
    (htgt : local_target < 2 ^ sub_h) :
    hitTile local_target k < 2 ^ (sub_h - 8) := by
  unfold hitTile
  have hdiv : local_target / 2 ^ k < 2 ^ (sub_h - k) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))]
    rw [← Nat.pow_add, show sub_h - k + k = sub_h by omega]; exact htgt
  have hxor : (local_target / 2 ^ k) ^^^ 1 < 2 ^ (sub_h - k) :=
    xor_one_lt_pow (by omega) hdiv
  have hxor1 : ((local_target / 2 ^ k) ^^^ 1) + 1 ≤ 2 ^ (sub_h - k) := Nat.succ_le_of_lt hxor
  have hpos : 0 < 2 ^ (k - 8) := Nat.pow_pos (by decide)
  have hmul : (((local_target / 2 ^ k) ^^^ 1) + 1) * 2 ^ (k - 8) ≤ 2 ^ (sub_h - k) * 2 ^ (k - 8) :=
    Nat.mul_le_mul_right _ hxor1
  rw [← Nat.pow_add, show sub_h - k + (k - 8) = sub_h - 8 by omega] at hmul
  rw [Nat.add_mul, Nat.one_mul] at hmul
  omega

/-- If `t = idx * 2^(h-8) + (2^(h-8) - 1)` and `idx % 2 = 0`, then for every `k > h`,
    `t ≠ hitTile local_target k` (because bit `h - 8` of `t` is `0`, while bit `h - 8` of
    `hitTile local_target k` is `1`). -/
theorem ne_hitTile_of_even_stop {t idx h k local_target : Nat}
    (hh : 8 ≤ h) (hkh : h < k)
    (ht : t = idx * 2 ^ (h - 8) + (2 ^ (h - 8) - 1))
    (heven : idx % 2 = 0) :
    t ≠ hitTile local_target k := by
  intro heq
  have hpos_h : 0 < 2 ^ (h - 8) := Nat.pow_pos (by decide)
  have hdiv_t : t / 2 ^ (h - 8) = idx := by rw [ht]; exact mul_add_pred_div hpos_h
  have hdiv_hit : (hitTile local_target k) / 2 ^ (h - 8) % 2 = 1 := by
    unfold hitTile
    have hsplit : 2 ^ (k - 8) = 2 ^ (k - h) * 2 ^ (h - 8) := by
      rw [← Nat.pow_add, show k - h + (h - 8) = k - 8 by omega]
    have hkh1 := two_pow_eq_two_mul (n := k - h) (by omega)
    have hpos_kh : 0 < 2 ^ (k - h) := Nat.pow_pos (by decide)
    have h1 : ((local_target / 2 ^ k) ^^^ 1) * 2 ^ (k - 8) + (2 ^ (k - 8) - 1) =
        (((local_target / 2 ^ k) ^^^ 1) * 2 ^ (k - h) + (2 ^ (k - h) - 1)) * 2 ^ (h - 8) +
        (2 ^ (h - 8) - 1) := by
      rw [hsplit]
      have ha : 2 ^ (k - h) * 2 ^ (h - 8) ≥ 2 ^ (h - 8) := Nat.le_mul_of_pos_left _ hpos_kh
      have hb : (2 ^ (k - h) - 1) * 2 ^ (h - 8) = 2 ^ (k - h) * 2 ^ (h - 8) - 2 ^ (h - 8) := by
        rw [Nat.sub_mul, Nat.one_mul]
      rw [Nat.add_mul, Nat.mul_assoc, hb]; omega
    rw [h1, mul_add_pred_div hpos_h, hkh1]
    have hpos_m : 1 ≤ 2 ^ (k - h - 1) := Nat.one_le_two_pow
    have hodd_q : ((local_target / 2 ^ k) ^^^ 1) * (2 * 2 ^ (k - h - 1)) + (2 * 2 ^ (k - h - 1) - 1) =
        2 * (((local_target / 2 ^ k) ^^^ 1) * 2 ^ (k - h - 1) + 2 ^ (k - h - 1) - 1) + 1 := by
      have : ((local_target / 2 ^ k) ^^^ 1) * (2 * 2 ^ (k - h - 1)) =
          2 * (((local_target / 2 ^ k) ^^^ 1) * 2 ^ (k - h - 1)) := by ring
      omega
    rw [hodd_q]; omega
  rw [heq] at hdiv_t
  omega

/-- If `t = idx * 2^(h-8) + (2^(h-8) - 1)` and `idx % 2 = 0`, then:
    - for `k < h`: `((t + 1) / 2^(k - 8)) % 2 = 0`
    - for `k = h`: `((t + 1) / 2^(h - 8)) % 2 = 1` and `(t + 1) / 2^(h - 8) - 1 = idx`
    - for `k > h`: `(t + 1) / 2^(k - 8) = t / 2^(k - 8)`. -/
theorem succ_tile_bits_at_stop {t idx h : Nat} (hh : 8 ≤ h)
    (ht : t = idx * 2 ^ (h - 8) + (2 ^ (h - 8) - 1)) (heven : idx % 2 = 0) :
    (∀ k, 8 ≤ k → k < h → (t + 1) / 2 ^ (k - 8) % 2 = 0) ∧
    ((t + 1) / 2 ^ (h - 8) = idx + 1) ∧
    (∀ k, h < k → (t + 1) / 2 ^ (k - 8) = t / 2 ^ (k - 8)) := by
  have hpos_h : 0 < 2 ^ (h - 8) := Nat.pow_pos (by decide)
  have ht1 : t + 1 = (idx + 1) * 2 ^ (h - 8) := by
    rw [ht, Nat.add_mul, Nat.one_mul]; omega
  refine ⟨?_, ?_, ?_⟩
  · intro k hk hkh
    have hsplit : 2 ^ (h - 8) = 2 ^ (h - k) * 2 ^ (k - 8) := by
      rw [← Nat.pow_add, show h - k + (k - 8) = h - 8 by omega]
    have h2 := two_pow_eq_two_mul (n := h - k) (by omega)
    rw [ht1, hsplit, ← Nat.mul_assoc, Nat.mul_div_cancel _ (Nat.pow_pos (by decide)), h2]
    have : (idx + 1) * (2 * 2 ^ (h - k - 1)) = 2 * ((idx + 1) * 2 ^ (h - k - 1)) := by ring
    rw [this]; omega
  · rw [ht1, Nat.mul_div_cancel _ hpos_h]
  · intro k hkh
    have hsplit : 2 ^ (k - 8) = 2 ^ (k - h) * 2 ^ (h - 8) := by
      rw [← Nat.pow_add, show k - h + (h - 8) = k - 8 by omega]
    have h2 := two_pow_eq_two_mul (n := k - h) (by omega)
    have hdiv_t : t / 2 ^ (h - 8) = idx := by rw [ht]; exact mul_add_pred_div hpos_h
    rw [hsplit, Nat.mul_comm, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
        hdiv_t, ht1, Nat.mul_div_cancel _ hpos_h, h2]
    have hq : idx / 2 = (idx + 1) / 2 := by omega
    rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hq]

/-! ### 2. `eval_subtree_host` Inner Streaming Carry Loop (`eval_subtree_host_loop0_loop0`) -/

/-- Exact specification of `one_time.eval_subtree_host_loop0_loop0`: starting at height `8`
    with `node = htNodeSpec ... 8 (sub_idx * 2^(sub_h - 8) + t)` and `idx = t`, climbs right
    siblings up the streaming stack, updating `stack` for tile `t + 1`, capturing any auth
    nodes `k ∈ [8, sub_h)` with `hitTile local_target k = t`, and writing `root` when
    `t + 1 = 2^(sub_h - 8)`. -/
theorem host_eval_subtree_inner_spec [host : Blake3CoreHost] (hCore : Blake3CoreHostSound)
    (sk : BlincsHost.blincs.params.SecretKey)
    (layer : Std.U8) (tree : Std.U64) (full_hl : Std.U8)
    (sub_h : Std.Usize) (sub_idx : Std.U64)
    (capture : Bool) (local_target : Std.U64)
    (auth_out : Slice Std.U8)
    (stack : Array (Array Std.U8 16#usize) 40#usize)
    (root : Array Std.U8 16#usize) (pair : Array Std.U8 32#usize)
    (node : Array Std.U8 16#usize) (t : Std.U64)
    (hlay : layer.val < 4) (hhl_le : full_hl.val ≤ 40)
    (hsub_lo : 8 < sub_h.val) (hsub_hi : sub_h.val ≤ full_hl.val)
    (htree_bd : (tree.val + 1) * 2 ^ full_hl.val ≤ 2 ^ 46)
    (hsub_bd : (sub_idx.val + 1) * 2 ^ sub_h.val ≤ 2 ^ full_hl.val)
    (ht_lt : t.val < 2 ^ (sub_h.val - 8))
    (hcap_tgt : capture = true → local_target.val < 2 ^ sub_h.val)
    (hcap_auth : capture = true → auth_out.val.length = sub_h.val * 16)
    (hnode : bytesToList node =
      htNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) layer.val tree.val full_hl.val 8
        (sub_idx.val * 2 ^ (sub_h.val - 8) + t.val))
    (hstack : ∀ k (_hk_lo : 8 ≤ k) (_hk_hi : k < sub_h.val),
      (t.val / 2 ^ (k - 8)) % 2 = 1 →
      bytesToList (stack.val[k]'(by rw [stack.property]; have : (40#usize).val = 40 := rfl; omega)) =
        htNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) layer.val tree.val full_hl.val k
          (sub_idx.val * 2 ^ (sub_h.val - k) + (t.val / 2 ^ (k - 8) - 1)))
    (hauth_lo : capture = true → ∀ k (_hk : k < 8),
      ((sliceToList auth_out).drop (k * 16)).take 16 =
        ((sliceToList auth_out).drop (k * 16)).take 16)
    (hauth_prev : capture = true → ∀ k (_hk_lo : 8 ≤ k) (_hk_hi : k < sub_h.val),
      hitTile local_target.val k < t.val →
      ((sliceToList auth_out).drop (k * 16)).take 16 =
        htNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) layer.val tree.val full_hl.val k
          (sub_idx.val * 2 ^ (sub_h.val - k) + ((local_target.val / 2 ^ k) ^^^ 1))) :
    BlincsHost.blincs.one_time.eval_subtree_host_loop0_loop0
      sk layer tree full_hl sub_h sub_idx capture local_target auth_out stack root pair node
      t BlincsHost.blincs.one_time.HOST_WOTS_TILE_H true ⦃ res =>
      let auth' := res.1
      let stack' := res.2.1
      let root' := res.2.2.1
      auth'.val.length = auth_out.val.length ∧
      (∀ k (_hk_lo : 8 ≤ k) (_hk_hi : k < sub_h.val),
        ((t.val + 1) / 2 ^ (k - 8)) % 2 = 1 →
        bytesToList (stack'.val[k]'(by rw [stack'.property]; have : (40#usize).val = 40 := rfl; omega)) =
          htNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) layer.val tree.val full_hl.val k
            (sub_idx.val * 2 ^ (sub_h.val - k) + ((t.val + 1) / 2 ^ (k - 8) - 1))) ∧
      (t.val + 1 = 2 ^ (sub_h.val - 8) →
        bytesToList root' =
          htNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) layer.val tree.val full_hl.val
            sub_h.val sub_idx.val) ∧
      (capture = true → ∀ k (_hk : k < 8),
        ((sliceToList auth').drop (k * 16)).take 16 =
          ((sliceToList auth_out).drop (k * 16)).take 16) ∧
      (capture = true → ∀ k (_hk_lo : 8 ≤ k) (_hk_hi : k < sub_h.val),
        hitTile local_target.val k < t.val + 1 →
        ((sliceToList auth').drop (k * 16)).take 16 =
          htNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) layer.val tree.val full_hl.val k
            (sub_idx.val * 2 ^ (sub_h.val - k) + ((local_target.val / 2 ^ k) ^^^ 1))) ∧
      (capture = false → auth' = auth_out) ⦄ := by
  have hmax := host_usize_max_ge
  have hbits := host_usize_numBits_ge32
  have hV := rust_servil_verify_backend_sound hCore.sign.verify
  have h8 : BlincsHost.blincs.one_time.HOST_WOTS_TILE_H = 8#usize := by
    unfold BlincsHost.blincs.one_time.HOST_WOTS_TILE_H; rfl
  rw [h8]
  unfold BlincsHost.blincs.one_time.eval_subtree_host_loop0_loop0
  apply loop.spec
    (measure := fun st => sub_h.val - st.2.2.2.2.2.2.1.val + if st.2.2.2.2.2.2.2 then 1 else 0)
    (inv := fun st =>
      let auth1 := st.1
      let stack1 := st.2.1
      let root1 := st.2.2.1
      let node1 := st.2.2.2.2.1
      let idx1 := st.2.2.2.2.2.1
      let h := st.2.2.2.2.2.2.1
      let carrying := st.2.2.2.2.2.2.2
      ∃ (_hh_lo : 8 ≤ h.val) (_hh_hi : h.val ≤ sub_h.val),
      auth1.val.length = auth_out.val.length ∧
      (capture = true → ∀ k (_hk : k < 8),
        ((sliceToList auth1).drop (k * 16)).take 16 =
          ((sliceToList auth_out).drop (k * 16)).take 16) ∧
      (capture = true → ∀ k (_hk_lo : 8 ≤ k) (_hk_hi : k < sub_h.val),
        (hitTile local_target.val k < t.val ∨ (k < h.val ∧ hitTile local_target.val k = t.val)) →
        ((sliceToList auth1).drop (k * 16)).take 16 =
          htNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) layer.val tree.val full_hl.val k
            (sub_idx.val * 2 ^ (sub_h.val - k) + ((local_target.val / 2 ^ k) ^^^ 1))) ∧
      (capture = false → auth1 = auth_out) ∧
      (carrying = true →
        t.val = idx1.val * 2 ^ (h.val - 8) + (2 ^ (h.val - 8) - 1) ∧
        bytesToList node1 =
          htNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) layer.val tree.val full_hl.val h.val
            (sub_idx.val * 2 ^ (sub_h.val - h.val) + idx1.val) ∧
        (∀ k (_hk_lo : h.val ≤ k) (_hk_hi : k < sub_h.val),
          (t.val / 2 ^ (k - 8)) % 2 = 1 →
          bytesToList (stack1.val[k]'(by rw [stack1.property]; have : (40#usize).val = 40 := rfl; omega)) =
            htNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) layer.val tree.val full_hl.val k
              (sub_idx.val * 2 ^ (sub_h.val - k) + (t.val / 2 ^ (k - 8) - 1))) ∧
        (h.val = sub_h.val →
          bytesToList root1 =
            htNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) layer.val tree.val full_hl.val
              sub_h.val sub_idx.val)) ∧
      (carrying = false →
        t.val + 1 < 2 ^ (sub_h.val - 8) ∧
        (∀ k (_hk_lo : 8 ≤ k) (_hk_hi : k < sub_h.val),
          ((t.val + 1) / 2 ^ (k - 8)) % 2 = 1 →
          bytesToList (stack1.val[k]'(by rw [stack1.property]; have : (40#usize).val = 40 := rfl; omega)) =
            htNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) layer.val tree.val full_hl.val k
              (sub_idx.val * 2 ^ (sub_h.val - k) + ((t.val + 1) / 2 ^ (k - 8) - 1))) ∧
        (∀ k (_hk_lo : h.val ≤ k) (_hk_hi : k < sub_h.val), t.val ≠ hitTile local_target.val k)))
  · rintro ⟨auth1, stack1, root1, pair1, node1, idx1, h, carrying⟩
      ⟨hh_lo, hh_hi, hauth1_l, hauth1_lo, hauth1_hi, hauth1_nc, hcarry_t, hcarry_f⟩
    dsimp only at hh_lo hh_hi hauth1_l hauth1_lo hauth1_hi hauth1_nc hcarry_t hcarry_f
    unfold BlincsHost.blincs.one_time.eval_subtree_host_loop0_loop0.body
    by_cases hlt : h < sub_h
    · simp only [hlt, ↓reduceIte]
      cases carrying
      · -- `carrying = false`: exit loop immediately!
        simp only [Bool.false_eq_true, ↓reduceIte]
        rcases hcarry_f rfl with ⟨ht_not_last, hst_next, hno_hit⟩
        apply wp_ok
        refine ⟨hauth1_l, hst_next, fun heq => by omega, hauth1_lo, ?_, hauth1_nc⟩
        intro hcap k hk_lo hk_hi hhit
        by_cases hlt_t : hitTile local_target.val k < t.val
        · exact hauth1_hi hcap k hk_lo hk_hi (Or.inl hlt_t)
        · have heq_t : hitTile local_target.val k = t.val := by omega
          by_cases hkh : k < h.val
          · exact hauth1_hi hcap k hk_lo hk_hi (Or.inr ⟨hkh, heq_t⟩)
          · exact False.elim (hno_hit k (by omega) hk_hi heq_t.symm)
      · -- `carrying = true`: one step at level `h < sub_h`
        simp only [↓reduceIte]
        rcases hcarry_t rfl with ⟨ht_eq, hnode1, hst1, _⟩
        have hh_lt : h.val < sub_h.val := by scalar_tac
        have hpos_h8 : 0 < 2 ^ (h.val - 8) := Nat.pow_pos (by decide)
        have hidx1_lt : idx1.val < 2 ^ (sub_h.val - h.val) := by
          have h1 : idx1.val * 2 ^ (h.val - 8) < 2 ^ (sub_h.val - 8) := by omega
          have h2 : 2 ^ (sub_h.val - 8) = 2 ^ (sub_h.val - h.val) * 2 ^ (h.val - 8) := by
            rw [← Nat.pow_add, show sub_h.val - h.val + (h.val - 8) = sub_h.val - 8 by omega]
          rw [h2] at h1
          exact Nat.lt_of_mul_lt_mul_right h1
        -- Auth-path capture branch at level `h`
        have hauth_step :
            (if capture = true then do
              let i3 ← local_target >>> h
              let i4 ← lift (i3 ^^^ 1#u64)
              if idx1 = i4 then do
                let i5 ← BlincsHost.blincs.blincs_verify.shape.N
                let i6 ← h * i5
                let i7 ← h + 1#usize
                let i8 ← i7 * i5
                let (s, index_mut_back) ← core.slice.index.SliceIndexRangeUsizeSlice.index_mut
                  { start := i6, «end» := i8 } auth1
                let s1 ← lift (Array.to_slice node1)
                let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
                ok (index_mut_back s2)
              else ok auth1
            else ok auth1) ⦃ auth2 =>
            auth2.val.length = auth_out.val.length ∧
            (capture = true → ∀ k (_hk : k < 8),
              ((sliceToList auth2).drop (k * 16)).take 16 =
                ((sliceToList auth_out).drop (k * 16)).take 16) ∧
            (capture = true → ∀ k (_hk_lo : 8 ≤ k) (_hk_hi : k < sub_h.val),
              (hitTile local_target.val k < t.val ∨ (k < h.val + 1 ∧ hitTile local_target.val k = t.val)) →
              ((sliceToList auth2).drop (k * 16)).take 16 =
                htNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) layer.val tree.val full_hl.val k
                  (sub_idx.val * 2 ^ (sub_h.val - k) + ((local_target.val / 2 ^ k) ^^^ 1))) ∧
            (capture = false → auth2 = auth_out) ⦄ := by
          by_cases hcap : capture = true
          · simp only [hcap, ↓reduceIte]
            have hh_lt64 : h.val < 64 := by omega
            step as ⟨i3, hi3⟩
            have hi3_val : i3.val = local_target.val / 2 ^ h.val := by
              rw [hi3, Nat.shiftRight_eq_div_pow]
            simp only [Std.lift, bind_ok]
            have hi4_val : (i3 ^^^ 1#u64).val = (local_target.val / 2 ^ h.val) ^^^ 1 := by
              rw [UScalar.val_xor, hi3_val]; rfl
            by_cases heq_idx : idx1 = i3 ^^^ 1#u64
            · simp only [heq_idx, ↓reduceIte]
              unfold _root_.blincs_verify.shape.N
              step as ⟨i6, hi6⟩
              step as ⟨i7, hi7⟩
              step as ⟨i8, hi8⟩
              have hauth1_len : auth1.val.length = sub_h.val * 16 := by rw [hauth1_l, hcap_auth hcap]
              step with core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
                { start := i6, «end» := i8 } auth1 (by simp; omega)
                as ⟨s, iback, _hs_eq, hs_len, hiback⟩
              step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s
                (Array.to_slice node1) (by
                  have h1 : s.length = 16 := by rw [hs_len]; omega
                  have h2 : (Array.to_slice node1).length = 16 := by simp [Array.to_slice, Slice.length]
                  omega)
                as ⟨s2, hs2_eq⟩
              have hlen2 : (iback s2).val.length = auth_out.val.length := by
                simp [hiback s2, hauth1_l]
              have htake := slice_take16_of_setSlice16 auth1 (iback s2) node1 i6.val
                (by omega) (by rw [hiback s2, hs2_eq]; simp [Slice.setSlice!, Array.to_slice])
              refine ⟨hlen2, ?_, ?_, fun hf => Bool.noConfusion hf⟩
              · intro k hk
                rw [htake.2.2 (k * 16) (by omega) (Or.inl (by omega))]
                exact hauth1_lo hcap k hk
              · intro k hk_lo hk_hi hcond
                by_cases hkh : k = h.val
                · subst hkh
                  have hidx_eq : idx1.val = (local_target.val / 2 ^ h.val) ^^^ 1 := by
                    rw [heq_idx, hi4_val]
                  rw [← hi6, htake.2.1, hnode1, hidx_eq]
                · rw [htake.2.2 (k * 16) (by omega) (by omega)]
                  apply hauth1_hi hcap k hk_lo hk_hi
                  rcases hcond with h1 | ⟨h2, h3⟩
                  · exact Or.inl h1
                  · exact Or.inr ⟨by omega, h3⟩
            · simp only [heq_idx, ↓reduceIte]
              apply wp_ok
              refine ⟨hauth1_l, hauth1_lo hcap, ?_, fun hf => Bool.noConfusion hf⟩
              intro k hk_lo hk_hi hcond
              apply hauth1_hi hcap k hk_lo hk_hi
              rcases hcond with h1 | ⟨h2, h3⟩
              · exact Or.inl h1
              · by_cases hkh : k = h.val
                · subst hkh
                  have hdiv_t : t.val / 2 ^ (h.val - 8) = idx1.val := by
                    rw [ht_eq]; exact mul_add_pred_div hpos_h8
                  have hdiv_hit : hitTile local_target.val h.val / 2 ^ (h.val - 8) =
                      (local_target.val / 2 ^ h.val) ^^^ 1 := by
                    unfold hitTile; exact mul_add_pred_div hpos_h8
                  have hidx_eq : idx1 = i3 ^^^ 1#u64 := by
                    apply UScalar.eq_of_val_eq
                    rw [hi4_val, ← hdiv_hit, h3, hdiv_t]
                  exact False.elim (heq_idx hidx_eq)
                · exact Or.inr ⟨by omega, h3⟩
          · simp only [hcap]
            have hcapf : capture = false := by cases capture <;> simp_all
            apply wp_ok
            refine ⟨hauth1_l, fun hc => Bool.noConfusion hc,
              fun hc => Bool.noConfusion hc, fun _ => hauth1_nc hcapf⟩
        refine res_bind hauth_step ?_
        intro auth2 ⟨hauth2_l, hauth2_lo, hauth2_hi, hauth2_nc⟩
        simp only [Std.lift, bind_ok]
        have hband : (idx1 &&& 1#u64).val = idx1.val % 2 := by
          have ha : (idx1 &&& 1#u64).val = idx1.val &&& (1#u64).val := by simp [UScalar.val_and]
          rw [ha, show (1#u64).val = 1 from rfl, Nat.and_one_is_mod]
        by_cases hpar : idx1 &&& 1#u64 = 0#u64
        · -- Even `idx1`: push `node1` to `stack1[h]` and stop carrying!
          simp only [hpar, ↓reduceIte]
          have hev : idx1.val % 2 = 0 := by rw [← hband, hpar]; rfl
          have hh40 : h.val < 40 := by omega
          step as ⟨stack2, hst2_eq⟩
          step as ⟨h1, hh1⟩
          refine ⟨⟨by omega, by omega, hauth2_l, hauth2_lo,
            fun hcap k hk_lo hk_hi hc => hauth2_hi hcap k hk_lo hk_hi (by simpa [hh1] using hc),
            hauth2_nc, fun hc => Bool.noConfusion hc, fun _ => ?_⟩,
            by change sub_h.val - h1.val + 0 < sub_h.val - h.val + 1; omega⟩
          have hbits_s := succ_tile_bits_at_stop hh_lo ht_eq hev
          have ht_not_last : t.val + 1 < 2 ^ (sub_h.val - 8) := by
            have hidx_succ_lt : idx1.val + 1 < 2 ^ (sub_h.val - h.val) := by
              have h2 := two_pow_eq_two_mul (n := sub_h.val - h.val) (by omega)
              omega
            have ht1 : t.val + 1 = (idx1.val + 1) * 2 ^ (h.val - 8) := by
              rw [ht_eq, Nat.add_mul, Nat.one_mul]; omega
            have hsplit : 2 ^ (sub_h.val - 8) = 2 ^ (sub_h.val - h.val) * 2 ^ (h.val - 8) := by
              rw [← Nat.pow_add, show sub_h.val - h.val + (h.val - 8) = sub_h.val - 8 by omega]
            rw [ht1, hsplit]; exact Nat.mul_lt_mul_of_pos_right hidx_succ_lt hpos_h8
          refine ⟨ht_not_last, ?_, ?_⟩
          · intro k hk_lo hk_hi hbit1
            by_cases hlt_h : k < h.val
            · have := hbits_s.1 k hk_lo hlt_h; omega
            · by_cases heq_h : k = h.val
              · subst heq_h
                have hget : stack2.val[h.val]'(by rw [stack2.property]; have : (40#usize).val = 40 := rfl; omega) = node1 := by
                  simp [hst2_eq, List.getElem_set_self]
                rw [hget, hnode1, hbits_s.2.1]; simp
              · have hgt_h : h.val < k := by omega
                have hget : stack2.val[k]'(by rw [stack2.property]; have : (40#usize).val = 40 := rfl; omega) =
                    stack1.val[k]'(by rw [stack1.property]; have : (40#usize).val = 40 := rfl; omega) := by
                  simp [hst2_eq, List.getElem_set_ne (by omega : h.val ≠ k)]
                have hdiv_eq := hbits_s.2.2 k hgt_h
                rw [hget, hdiv_eq]
                exact hst1 k (by omega) hk_hi (by rw [← hdiv_eq]; exact hbit1)
          · intro k hk_lo _hk_hi
            exact ne_hitTile_of_even_stop hh_lo (by omega) ht_eq hev
        · -- Odd `idx1`: combine `stack1[h]` (left) and `node1` (right) into parent!
          simp only [hpar, ↓reduceIte]
          have hodd : idx1.val % 2 = 1 := by
            have : idx1.val % 2 ≠ 0 := fun h0 => hpar (UScalar.eq_of_val_eq (by rw [hband, h0]; rfl))
            omega
          unfold _root_.blincs_verify.shape.N
          step as ⟨s, iback_p1, _hs_eq, hs_l, hiback_p1⟩
          have hh40 : h.val < 40 := by omega
          step as ⟨left_node, hleft_eq⟩
          step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s (Array.to_slice left_node)
            (by
              have h1 : s.length = 16 := by simpa using hs_l
              have h2 : (Array.to_slice left_node).length = 16 := by simp [Array.to_slice, Slice.length]
              omega) as ⟨s2, hs2_eq⟩
          step as ⟨s3, iback_p2, _hs3_eq, hs3_l, hiback_p2⟩
          step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s3 (Array.to_slice node1)
            (by
              have h1 : s3.length = 16 := by simpa using hs3_l
              have h2 : (Array.to_slice node1).length = 16 := by simp [Array.to_slice, Slice.length]
              omega) as ⟨s5, hs5_eq⟩
          step as ⟨parent_local, hpl⟩
          have hpl_val : parent_local.val = idx1.val / 2 := by
            rw [hpl, Nat.shiftRight_eq_div_pow]
          step as ⟨parent_h, hph⟩
          step as ⟨ish, hish⟩
          have hish_lt64 : ish.val < 64 := by omega
          step as ⟨i6, hi6⟩
          have hi6_val : i6.val = sub_idx.val * 2 ^ (sub_h.val - parent_h.val) := by
            have h1 : sub_idx.val * 2 ^ (sub_h.val - parent_h.val) < 2 ^ 64 := by
              have ha : sub_idx.val * 2 ^ (sub_h.val - parent_h.val) ≤ sub_idx.val * 2 ^ sub_h.val :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega))
              have hb : 2 ^ full_hl.val ≤ 2 ^ 40 := Nat.pow_le_pow_right (by omega : 0 < 2) hhl_le
              have hc : sub_idx.val * 2 ^ sub_h.val ≤ (sub_idx.val + 1) * 2 ^ sub_h.val :=
                Nat.mul_le_mul_right _ (by omega)
              omega
            have h64 : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
            rw [hi6, hish, Nat.shiftLeft_eq, h64, Nat.mod_eq_of_lt h1]
          have hpg_lt_pow : sub_idx.val * 2 ^ (sub_h.val - parent_h.val) + parent_local.val <
              2 ^ (full_hl.val - parent_h.val) := by
            have hpl_lt : parent_local.val < 2 ^ (sub_h.val - parent_h.val) := by
              rw [hpl_val]
              have hsplit : 2 ^ (sub_h.val - h.val) = 2 * 2 ^ (sub_h.val - parent_h.val) := by
                have h1 := two_pow_eq_two_mul (n := sub_h.val - h.val) (by omega)
                rwa [show sub_h.val - h.val - 1 = sub_h.val - parent_h.val by omega] at h1
              omega
            have hmul : (sub_idx.val + 1) * 2 ^ (sub_h.val - parent_h.val) ≤ 2 ^ (full_hl.val - parent_h.val) := by
              have hpos_ph : 0 < 2 ^ parent_h.val := Nat.pow_pos (by decide)
              apply Nat.le_of_mul_le_mul_right _ hpos_ph
              rw [Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add,
                  show sub_h.val - parent_h.val + parent_h.val = sub_h.val by omega,
                  show full_hl.val - parent_h.val + parent_h.val = full_hl.val by omega]
              exact hsub_bd
            rw [Nat.add_mul, Nat.one_mul] at hmul; omega
          have hpg_lt64 : i6.val + parent_local.val ≤ U64.max := by
            have hle : 2 ^ (full_hl.val - parent_h.val) ≤ 2 ^ 40 :=
              Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
            have : U64.max = 2 ^ 64 - 1 := u64_max_eq
            omega
          step as ⟨parent_global, hpg⟩
          unfold BlincsHost.blincs.params.SecretKey.public_seed
          simp only [bind_ok]
          have hphu8 : (UScalar.cast .U8 parent_h).val = parent_h.val := by
            rw [UScalar.cast_val_eq]; have : UScalarTy.U8.numBits = 8 := rfl; rw [this]; omega
          have hq_bd : tree.val * 2 ^ full_hl.val + (2 ^ (full_hl.val - (UScalar.cast .U8 parent_h).val) + parent_global.val) < 2 ^ 46 := by
            rw [hphu8]
            have hpow2 : 2 ^ (full_hl.val - parent_h.val) + 2 ^ (full_hl.val - parent_h.val) =
                2 ^ (full_hl.val - parent_h.val + 1) := by rw [Nat.pow_succ]; omega
            have hle_hl : 2 ^ (full_hl.val - parent_h.val + 1) ≤ 2 ^ full_hl.val :=
              Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
            have htb : tree.val * 2 ^ full_hl.val + 2 ^ full_hl.val ≤ 2 ^ 46 := by
              rw [Nat.succ_mul] at htree_bd; exact htree_bd
            omega
          step with rust_shape_t_ht_node_spec layer tree full_hl (UScalar.cast .U8 parent_h) parent_global
            hlay hhl_le (by omega) (by omega) (by rw [hphu8]; omega) hq_bd as ⟨ctr, hctr_u64, _hctr⟩
          rw [hphu8] at hctr_u64
          step with hV.thash16_in32_spec sk.p (iback_p2 s5) ctr as ⟨node2, hnode2_raw⟩
          have hpair_bytes : bytesToList (iback_p2 s5) = bytesToList left_node ++ bytesToList node1 := by
            unfold bytesToList
            rw [← List.map_append]
            congr 1
            apply List.ext_getElem
            · rw [Array.property, List.length_append, left_node.property, node1.property]; rfl
            · intro j hj1 _
              have hj32 : j < 32 := by rw [Array.property] at hj1; exact hj1
              have hp1_l : (iback_p1 s2).val.length = 32 := (iback_p1 s2).property
              have hpair_l : pair1.val.length = 32 := pair1.property
              have hp2_get : (iback_p2 s5).val[j]'hj1 =
                  ((iback_p1 s2).val.setSlice! 16 s5.val)[j]'(by rw [List.length_setSlice!, hp1_l]; exact hj32) := by
                simp [hiback_p2 s5]
              rw [hp2_get]
              by_cases hj16 : j < 16
              · rw [List.getElem_append_left (by rw [left_node.property]; exact hj16)]
                rw [List.getElem_setSlice!_prefix _ _ _ _ (by omega)]
                have hp1_get : (iback_p1 s2).val[j]'(by rw [hp1_l]; exact hj32) =
                    (pair1.val.setSlice! 0 s2.val)[j]'(by rw [List.length_setSlice!, hpair_l]; exact hj32) := by
                  simp [hiback_p1 s2]
                rw [hp1_get, List.getElem_setSlice!_middle _ _ _ _ ⟨by omega, by simp [hs2_eq, Array.to_slice]; omega, by omega⟩]
                simp [hs2_eq, Array.to_slice]
              · rw [List.getElem_append_right (by rw [left_node.property]; have : (16#usize).val = 16 := rfl; omega)]
                rw [List.getElem_setSlice!_middle _ _ _ _ ⟨by omega, by simp [hs5_eq, Array.to_slice]; omega, by omega⟩]
                simp [hs5_eq, Array.to_slice, left_node.property]
          have hdiv_t : t.val / 2 ^ (h.val - 8) = idx1.val := by
            rw [ht_eq]; exact mul_add_pred_div hpos_h8
          have hleft_spec : bytesToList left_node =
              htNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) layer.val tree.val full_hl.val h.val
                (sub_idx.val * 2 ^ (sub_h.val - h.val) + (idx1.val - 1)) := by
            rw [hleft_eq]
            have h1 := hst1 h.val (le_refl _) hh_lt (by rw [hdiv_t]; exact hodd)
            simpa [hdiv_t] using h1
          have hnode2_spec : bytesToList node2 =
              htNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) layer.val tree.val full_hl.val parent_h.val
                (sub_idx.val * 2 ^ (sub_h.val - parent_h.val) + parent_local.val) := by
            rw [hnode2_raw, hpair_bytes, hleft_spec, hnode1, hctr_u64, hpg, hi6_val]
            have h2pg : 2 * (sub_idx.val * 2 ^ (sub_h.val - parent_h.val) + parent_local.val) =
                sub_idx.val * 2 ^ (sub_h.val - h.val) + (idx1.val - 1) := by
              have hsplit : 2 ^ (sub_h.val - h.val) = 2 * 2 ^ (sub_h.val - parent_h.val) := by
                have h1 := two_pow_eq_two_mul (n := sub_h.val - h.val) (by omega)
                rwa [show sub_h.val - h.val - 1 = sub_h.val - parent_h.val by omega] at h1
              have hr : sub_idx.val * (2 * 2 ^ (sub_h.val - parent_h.val)) =
                  2 * (sub_idx.val * 2 ^ (sub_h.val - parent_h.val)) := by ring
              rw [hsplit, hr, hpl_val]; omega
            have h2pg1 : 2 * (sub_idx.val * 2 ^ (sub_h.val - parent_h.val) + parent_local.val) + 1 =
                sub_idx.val * 2 ^ (sub_h.val - h.val) + idx1.val := by omega
            rw [← h2pg, ← h2pg1, show parent_h.val = h.val + 1 by omega]
            simp [htNodeSpec, merkleNode, htNodeHash]
          have ht_next_eq : t.val = parent_local.val * 2 ^ (parent_h.val - 8) + (2 ^ (parent_h.val - 8) - 1) := by
            have hsplit : 2 ^ (parent_h.val - 8) = 2 * 2 ^ (h.val - 8) := by
              have h1 := two_pow_eq_two_mul (n := parent_h.val - 8) (by omega)
              rwa [show parent_h.val - 8 - 1 = h.val - 8 by omega] at h1
            rw [ht_eq, hpl_val, hsplit]
            have hidx_decomp : idx1.val = 2 * (idx1.val / 2) + 1 := by omega
            have hr : idx1.val * 2 ^ (h.val - 8) =
                (idx1.val / 2) * (2 * 2 ^ (h.val - 8)) + 2 ^ (h.val - 8) := by
              conv_lhs => rw [hidx_decomp]
              ring
            omega
          by_cases htop : parent_h = sub_h
          · simp only [htop, ↓reduceIte, bind_ok]
            apply wp_ok
            dsimp only
            have htop_v : parent_h.val = sub_h.val := congrArg UScalar.val htop
            refine ⟨⟨by omega, by omega, hauth2_l, hauth2_lo,
              fun hcap k hk_lo hk_hi hc => hauth2_hi hcap k hk_lo hk_hi (by
                rcases hc with h1 | ⟨h2, h3⟩
                · exact Or.inl h1
                · exact Or.inr ⟨by omega, h3⟩),
              hauth2_nc, fun _ => ?_, fun hc => Bool.noConfusion hc⟩,
              by change sub_h.val - sub_h.val + 1 < sub_h.val - h.val + 1; omega⟩
            have hpl0 : parent_local.val = 0 := by
              have ht_eq' : t.val = parent_local.val * 2 ^ (sub_h.val - 8) + (2 ^ (sub_h.val - 8) - 1) := by
                rwa [htop_v] at ht_next_eq
              have : parent_local.val * 2 ^ (sub_h.val - 8) + (2 ^ (sub_h.val - 8) - 1) < 2 ^ (sub_h.val - 8) := by
                rw [← ht_eq']; exact ht_lt
              have : 0 < 2 ^ (sub_h.val - 8) := Nat.pow_pos (by decide)
              nlinarith
            refine ⟨by rwa [htop_v] at ht_next_eq, by rwa [htop_v] at hnode2_spec,
              fun k hk_lo hk_hi => by omega, fun _ => ?_⟩
            simpa [htop_v, hpl0] using hnode2_spec
          · simp only [htop, ↓reduceIte, bind_ok]
            apply wp_ok
            dsimp only
            refine ⟨⟨by omega, by omega, hauth2_l, hauth2_lo,
              fun hcap k hk_lo hk_hi hc => hauth2_hi hcap k hk_lo hk_hi (by simpa [hph] using hc),
              hauth2_nc, fun _ => ?_, fun hc => Bool.noConfusion hc⟩,
              by change sub_h.val - parent_h.val + 1 < sub_h.val - h.val + 1; omega⟩
            refine ⟨ht_next_eq, hnode2_spec, fun k hk_lo hk_hi => hst1 k (by omega) hk_hi,
              fun heq => False.elim (htop (UScalar.eq_of_val_eq heq))⟩
    · -- `¬ h < sub_h`, i.e., `h = sub_h`!
      simp only [hlt, ↓reduceIte]
      have hh_eq : h.val = sub_h.val := by scalar_tac
      cases carrying
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rcases hcarry_f rfl with ⟨ht_not_last, hst_next, _⟩
        apply wp_ok
        refine ⟨hauth1_l, hst_next, fun heq => by omega, hauth1_lo, ?_, hauth1_nc⟩
        intro hcap k hk_lo hk_hi hhit
        by_cases hlt_t : hitTile local_target.val k < t.val
        · exact hauth1_hi hcap k hk_lo hk_hi (Or.inl hlt_t)
        · exact hauth1_hi hcap k hk_lo hk_hi (Or.inr ⟨by omega, by omega⟩)
      · simp only [↓reduceIte]
        rcases hcarry_t rfl with ⟨ht_eq, _, _, hroot_eq⟩
        have hidx0 : idx1.val = 0 := by
          have ht_eq' : t.val = idx1.val * 2 ^ (sub_h.val - 8) + (2 ^ (sub_h.val - 8) - 1) := by
            rwa [hh_eq] at ht_eq
          have : idx1.val * 2 ^ (sub_h.val - 8) + (2 ^ (sub_h.val - 8) - 1) < 2 ^ (sub_h.val - 8) := by
            rw [← ht_eq']; exact ht_lt
          have : 0 < 2 ^ (sub_h.val - 8) := Nat.pow_pos (by decide)
          nlinarith
        have ht_last : t.val + 1 = 2 ^ (sub_h.val - 8) := by
          rw [ht_eq, hh_eq, hidx0, Nat.zero_mul, Nat.zero_add]
          have : 1 ≤ 2 ^ (sub_h.val - 8) := Nat.one_le_two_pow
          omega
        apply wp_ok
        refine ⟨hauth1_l, ?_, fun _ => hroot_eq hh_eq, hauth1_lo, ?_, hauth1_nc⟩
        · intro k hk_lo hk_hi hbit1
          rw [ht_last] at hbit1
          have hsplit : 2 ^ (sub_h.val - 8) = 2 ^ (sub_h.val - k) * 2 ^ (k - 8) := by
            rw [← Nat.pow_add, show sub_h.val - k + (k - 8) = sub_h.val - 8 by omega]
          have h2 : 2 ^ (sub_h.val - k) = 2 * 2 ^ (sub_h.val - k - 1) :=
            two_pow_eq_two_mul (by omega)
          rw [hsplit, Nat.mul_div_cancel _ (Nat.pow_pos (by decide)), h2] at hbit1
          omega
        · intro hcap k hk_lo hk_hi hhit
          by_cases hlt_t : hitTile local_target.val k < t.val
          · exact hauth1_hi hcap k hk_lo hk_hi (Or.inl hlt_t)
          · exact hauth1_hi hcap k hk_lo hk_hi (Or.inr ⟨by omega, by omega⟩)
  · dsimp only
    refine ⟨by scalar_tac, by scalar_tac, rfl, fun _ _ _ => rfl,
      fun hcap k hk_lo hk_hi hc => by
        rcases hc with h1 | ⟨h2, _⟩
        · exact hauth_prev hcap k hk_lo hk_hi h1
        · have : (8#usize).val = 8 := rfl; omega,
      fun _ => rfl,
      fun _ => ⟨by simp [show (8#usize).val = 8 from rfl], hnode,
        fun k hk_lo hk_hi => hstack k (by have : (8#usize).val = 8 := rfl; omega) hk_hi,
        fun heq => by have : (8#usize).val = 8 := rfl; omega⟩,
      fun hf => Bool.noConfusion hf⟩

/-! ### 3. Main Host Subtree Evaluator (`one_time.eval_subtree_host`, Both `sub_h ≤ 8` and `sub_h > 8`) -/

/-- **Main Host Subtree Theorem (`one_time.eval_subtree_host`):**
    For any valid subtree height `1 ≤ sub_h ≤ ctx.full_hl` and aligned subtree index `sub_idx`,
    computes `root = htNodeSpec skTree p ctx.layer ctx.tree ctx.full_hl sub_h sub_idx`,
    preserves `WorkspaceValid ws'`, and when `capture = true` with `local_target < 2^sub_h`:
    - writes all 64 WOTS+ signature elements for leaf `tree * 2^full_hl + sub_idx * 2^sub_h + local_target`
      and `digest` into `wots_out'[0..1024]`
    - writes all `sub_h` authentication-path nodes (`0..sub_h-1`) into `auth_out'[0..sub_h*16]`.
    When `capture = false`, `wots_out' = wots_out` and `auth_out' = auth_out`. -/
theorem host_eval_subtree_host_spec [host : Blake3CoreHost] (hCore : Blake3CoreHostSound)
    (ws : BlincsHost.blincs.params.SigningWorkspace) (hws : WorkspaceValid ws)
    (sk : BlincsHost.blincs.params.SecretKey)
    (ctx : BlincsHost.blincs.one_time.TreeCtx)
    (hctx : TreeCtxValid hCore ctx (bytesToList sk.p))
    (sub_h : Std.Usize) (sub_idx : Std.U64)
    (capture : Bool) (local_target : Std.U64) (digest : Array Std.U8 16#usize)
    (wots_out : Slice Std.U8) (auth_out : Slice Std.U8)
    (hsub_pos : 1 ≤ sub_h.val) (hsub_le : sub_h.val ≤ ctx.full_hl.val)
    (hsub_bd : (sub_idx.val + 1) * 2 ^ sub_h.val ≤ 2 ^ ctx.full_hl.val)
    (hcap_tgt : capture = true → local_target.val < 2 ^ sub_h.val)
    (hcap_wots : capture = true → wots_out.val.length = 1024)
    (hcap_auth : capture = true → auth_out.val.length = sub_h.val * 16) :
    BlincsHost.blincs.one_time.eval_subtree_host
      ws sk ctx sub_h sub_idx capture local_target digest wots_out auth_out ⦃ res =>
      let root := res.1
      let ws' := res.2.1
      let wots_out' := res.2.2.1
      let auth_out' := res.2.2.2
      ∃ (_hws' : WorkspaceValid ws'),
      bytesToList root =
        htNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) ctx.layer.val ctx.tree.val
          ctx.full_hl.val sub_h.val sub_idx.val ∧
      wots_out'.val.length = wots_out.val.length ∧
      auth_out'.val.length = auth_out.val.length ∧
      (capture = true → ∀ c (_hc : c < 64),
        ((sliceToList wots_out').drop (c * 16)).take 16 =
          wotsSignElemSpec (bytesToList sk.sk_tree) (bytesToList sk.p) ctx.layer.val
            (ctx.tree.val * 2 ^ ctx.full_hl.val + sub_idx.val * 2 ^ sub_h.val + local_target.val)
            (bytesToList digest) c) ∧
      (capture = true → ∀ h (_hh : h < sub_h.val),
        ((sliceToList auth_out').drop (h * 16)).take 16 =
          htNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) ctx.layer.val ctx.tree.val
            ctx.full_hl.val h (sub_idx.val * 2 ^ (sub_h.val - h) + ((local_target.val / 2 ^ h) ^^^ 1))) ∧
      (capture = false → wots_out' = wots_out ∧ auth_out' = auth_out) ⦄ := by
  have hmax := host_usize_max_ge
  have hbits := host_usize_numBits_ge32
  have hhl_le := hctx.hl_le
  have htree_bd := hctx.tree_bd
  have hhl_u64 : (UScalar.cast .Usize ctx.full_hl).val = ctx.full_hl.val := by
    rw [UScalar.cast_val_eq]; have : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
    have hpow : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by omega : 0 < 2) hbits
    rw [this, Nat.mod_eq_of_lt (by omega)]
  unfold BlincsHost.blincs.one_time.eval_subtree_host
  have hge1 : sub_h ≥ 1#usize := by scalar_tac
  have hle_hl : sub_h ≤ UScalar.cast .Usize ctx.full_hl := by scalar_tac
  simp only [massert, hge1, hle_hl, Std.lift, bind_ok, ↓reduceIte]
  have h8 : BlincsHost.blincs.one_time.HOST_WOTS_TILE_H = 8#usize := by
    unfold BlincsHost.blincs.one_time.HOST_WOTS_TILE_H; rfl
  rw [h8]
  -- Shared assertion check for `if capture then ... else ok ()`
  have hcap_assert :
      (if capture = true then do
        let left_val := Slice.len wots_out
        let i3 ← BlincsHost.blincs.blincs_verify.shape.WOTS_LAYER_LEN
        massert (left_val = i3)
        let left_val1 := Slice.len auth_out
        let i4 ← BlincsHost.blincs.blincs_verify.shape.N
        let right_val ← sub_h * i4
        massert (left_val1 = right_val)
      else ok ()) ⦃ _ => True ⦄ := by
    by_cases hcap : capture = true
    · simp only [hcap, ↓reduceIte]
      step with host_wots_layer_len_eq as ⟨i3, hi3⟩
      have hw : Slice.len wots_out = i3 := by
        apply UScalar.eq_of_val_eq; rw [hi3]; simpa [Slice.len] using hcap_wots hcap
      simp only [massert, hw, ↓reduceIte, bind_ok]
      unfold _root_.blincs_verify.shape.N
      step as ⟨rv, hrv⟩
      have ha : Slice.len auth_out = rv := by
        apply UScalar.eq_of_val_eq; rw [hrv]; simpa [Slice.len] using hcap_auth hcap
      simp only [ha, ↓reduceIte]; exact wp_ok () _ trivial
    · simp only [hcap]; exact wp_ok () _ trivial
  simp only [massert, bind_ok] at hcap_assert
  by_cases hsmall : sub_h ≤ 8#usize
  · -- Branch 1: `sub_h ≤ 8` (single tile!)
    simp only [hsmall, ↓reduceIte]
    have hsub_le8 : sub_h.val ≤ 8 := by scalar_tac
    have hsub_lt_bits : sub_h.val < System.Platform.numBits := by omega
    step as ⟨n_leaves, hn_leaves⟩
    have hn_eq : n_leaves.val = 2 ^ sub_h.val := by
      have hsz : 2 ^ 32 ≤ Usize.size := by
        have := Nat.pow_le_pow_right (by omega : 0 < 2) hbits
        simpa [Usize.size, Usize.numBits] using this
      have hle256 : 2 ^ sub_h.val ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega : 0 < 2) hsub_le8
      rw [hn_leaves, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (by omega)]
    have hhl_lt64 : ctx.full_hl.val < 64 := by omega
    have hsub_lt64 : sub_h.val < 64 := by omega
    step as ⟨i1, hi1⟩
    have hi1_val : i1.val = ctx.tree.val * 2 ^ ctx.full_hl.val := by
      have h1 : ctx.tree.val * 2 ^ ctx.full_hl.val < 2 ^ 64 := by
        have : ctx.tree.val * 2 ^ ctx.full_hl.val ≤ (ctx.tree.val + 1) * 2 ^ ctx.full_hl.val :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      have h64 : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
      rw [hi1, Nat.shiftLeft_eq, h64, Nat.mod_eq_of_lt h1]
    step as ⟨i2, hi2⟩
    have hi2_val : i2.val = sub_idx.val * 2 ^ sub_h.val := by
      have h1 : sub_idx.val * 2 ^ sub_h.val < 2 ^ 64 := by
        have hle1 : sub_idx.val * 2 ^ sub_h.val ≤ (sub_idx.val + 1) * 2 ^ sub_h.val :=
          Nat.mul_le_mul_right _ (by omega)
        have hle2 : 2 ^ ctx.full_hl.val ≤ 2 ^ 40 := Nat.pow_le_pow_right (by omega : 0 < 2) hhl_le
        omega
      have h64 : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
      rw [hi2, Nat.shiftLeft_eq, h64, Nat.mod_eq_of_lt h1]
    have hpos_le64 : i1.val + i2.val ≤ U64.max := by
      have hle : i1.val + i2.val + 2 ^ sub_h.val ≤ 2 ^ 46 := by
        rw [hi1_val, hi2_val]
        rw [Nat.add_mul, Nat.one_mul] at htree_bd hsub_bd; omega
      have : U64.max = 2 ^ 64 - 1 := u64_max_eq
      omega
    step as ⟨pos_start, hpos⟩
    refine res_bind hcap_assert ?_
    intro _ _
    have hpos_align : pos_start.val % 2 ^ 40 + n_leaves.val ≤ 2 ^ 40 := by
      rw [hpos, hi1_val, hi2_val, hn_eq]
      exact pos_align_mod_2_40 ctx.tree.val ctx.full_hl.val (sub_idx.val * 2 ^ sub_h.val)
        (2 ^ sub_h.val) hhl_le Nat.one_le_two_pow (by rw [Nat.add_mul, Nat.one_mul] at hsub_bd; exact hsub_bd)
    have hrel_val : capture = true → (UScalar.cast .Usize local_target).val = local_target.val := by
      intro hcap
      have ht := hcap_tgt hcap
      have hle256 : 2 ^ sub_h.val ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega : 0 < 2) hsub_le8
      rw [UScalar.cast_val_eq]
      have hsz : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits :=
        Nat.pow_le_pow_right (by omega : 0 < 2) hbits
      exact Nat.mod_eq_of_lt (by omega)
    step with host_gen_wots_leaves_tile_spec hCore ws hws sk ctx hctx pos_start n_leaves capture
      (UScalar.cast .Usize local_target) digest wots_out
      (by have : 1 ≤ 2 ^ sub_h.val := Nat.one_le_two_pow; omega)
      (by have : 2 ^ sub_h.val ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega : 0 < 2) hsub_le8; omega)
      (by rw [hpos, hi1_val, hi2_val, hn_eq]; rw [Nat.add_mul, Nat.one_mul] at htree_bd hsub_bd; omega)
      hpos_align
      (fun hc => by rw [hrel_val hc, hn_eq]; exact hcap_tgt hc) hcap_wots
      as ⟨ws1, wots_out1, hws1, hwots1_l, hws1_leaves, hwots1_wr, hwots1_nc⟩
    let root_arr := Array.repeat 1#usize (Array.repeat 16#usize 0#u8)
    have hro_len : (Array.to_slice_mut root_arr).1.val.length = 1 := by
      simp [Array.to_slice_mut, root_arr]
    refine res_bind (host_reduce_levels_in_place_spec hCore ws1 hws1 ctx (bytesToList sk.sk_tree)
      (bytesToList sk.p) hctx sub_h sub_idx capture (UScalar.cast .Usize local_target) auth_out
      (Array.to_slice_mut root_arr).1 hsub_pos hsub_le8 hsub_le (by omega)
      (by rw [hro_len, Nat.one_mul, ← hn_eq]; have : 2 ^ sub_h.val ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega : 0 < 2) hsub_le8; omega)
      (by rw [hro_len]; exact hsub_bd)
      (fun hc => by rw [hro_len, Nat.one_mul, hrel_val hc]; exact hcap_tgt hc)
      (fun hc => by rw [hcap_auth hc])
      (fun u hu => by
        rw [hro_len, Nat.one_mul] at hu
        have h1 := hws1_leaves u (by omega)
        rw [h1, hpos, hi1_val, hi2_val]
        simp [htNodeSpec, merkleNode, Nat.add_assoc])) ?_
    rintro ⟨ws2, auth_out1, s1⟩ ⟨hws2, hauth1_l, hs1_l, hs1_elem, hauth1_wr, _hauth1_tail, hauth1_nc⟩
    dsimp only at hws2 hauth1_l hs1_l hs1_elem hauth1_wr hauth1_nc
    step as ⟨root2, hroot2⟩
    refine ⟨hws2, ?_, hwots1_l, hauth1_l, ?_, ?_, fun hf => ⟨hwots1_nc hf, hauth1_nc hf⟩⟩
    · have hget : root2 = s1.val[0]'(by rw [hs1_l, hro_len]; decide) := by
        have h1 : ((Array.repeat 1#usize (Array.repeat 16#usize 0#u8)).from_slice s1).val = s1.val := by
          simp [Array.from_slice, hs1_l, hro_len]
        simp only [hroot2, h1]
      rw [hget]
      simpa using hs1_elem 0 (by rw [hro_len]; decide)
    · intro hcap c hc
      have h1 := hwots1_wr hcap c hc
      rwa [hpos, hi1_val, hi2_val, hrel_val hcap] at h1
    · intro hcap h hh
      have h1 := hauth1_wr hcap h hh
      rwa [hrel_val hcap] at h1
  · -- Branch 2: `sub_h > 8` (multi-tile streaming stack!)
    simp only [hsmall, ↓reduceIte]
    have hsub_gt8 : 8 < sub_h.val := by scalar_tac
    refine res_bind hcap_assert ?_
    intro _ _
    step as ⟨i1, hi1⟩
    have hi1_lt64 : i1.val < 64 := by omega
    step as ⟨n_tiles, hnt⟩
    have hnt_val : n_tiles.val = 2 ^ (sub_h.val - 8) := by
      have h1 : 2 ^ (sub_h.val - 8) < 2 ^ 64 := by
        have : 2 ^ (sub_h.val - 8) ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
        omega
      have h64 : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
      rw [hnt, hi1, Nat.shiftLeft_eq, Nat.one_mul, h64, Nat.mod_eq_of_lt h1]
    step as ⟨target_tile, htt⟩
    have htt_val : target_tile.val = local_target.val / 256 := by
      rw [htt, Nat.shiftRight_eq_div_pow]
    step with host_wots_tile_eq as ⟨i2, hi2⟩
    subst hi2
    step as ⟨i3, hi3⟩
    have hi3_val : i3.val = 255 := by have : (256#usize).val = 256 := rfl; omega
    have htit_val : (UScalar.cast .Usize (local_target &&& UScalar.cast .U64 i3)).val = local_target.val % 256 := by
      have hi4 : (UScalar.cast .U64 i3).val = 255 := by
        rw [UScalar.cast_val_eq, hi3_val]; rfl
      have hand : (local_target &&& UScalar.cast .U64 i3).val = local_target.val % 256 := by
        have h1 : (local_target &&& UScalar.cast .U64 i3).val = local_target.val &&& 255 := by
          rw [UScalar.val_and, hi4]
        rw [h1, show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      rw [UScalar.cast_val_eq, hand]
      have hsz : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by omega : 0 < 2) hbits
      exact Nat.mod_eq_of_lt (by omega)
    -- Outer tile loop `eval_subtree_host_loop0` (`t = 0 .. n_tiles`)
    unfold BlincsHost.blincs.one_time.eval_subtree_host_loop0
    apply loop.spec
      (measure := fun st => n_tiles.val - st.2.2.2.2.2.2.val)
      (inv := fun st =>
        let ws1 := st.1
        let wots1 := st.2.1
        let auth1 := st.2.2.1
        let stack1 := st.2.2.2.1
        let root1 := st.2.2.2.2.1
        let t := st.2.2.2.2.2.2
        ∃ (_hws1 : WorkspaceValid ws1) (_ht_le : t.val ≤ n_tiles.val),
        wots1.val.length = wots_out.val.length ∧
        auth1.val.length = auth_out.val.length ∧
        (∀ k (_hk_lo : 8 ≤ k) (_hk_hi : k < sub_h.val),
          (t.val / 2 ^ (k - 8)) % 2 = 1 →
          bytesToList (stack1.val[k]'(by rw [stack1.property]; have : (40#usize).val = 40 := rfl; omega)) =
            htNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) ctx.layer.val ctx.tree.val
              ctx.full_hl.val k (sub_idx.val * 2 ^ (sub_h.val - k) + (t.val / 2 ^ (k - 8) - 1))) ∧
        (t.val = n_tiles.val →
          bytesToList root1 =
            htNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) ctx.layer.val ctx.tree.val
              ctx.full_hl.val sub_h.val sub_idx.val) ∧
        (capture = true → target_tile.val < t.val → ∀ c (_hc : c < 64),
          ((sliceToList wots1).drop (c * 16)).take 16 =
            wotsSignElemSpec (bytesToList sk.sk_tree) (bytesToList sk.p) ctx.layer.val
              (ctx.tree.val * 2 ^ ctx.full_hl.val + sub_idx.val * 2 ^ sub_h.val + local_target.val)
              (bytesToList digest) c) ∧
        (capture = true → target_tile.val < t.val → ∀ k (_hk : k < 8),
          ((sliceToList auth1).drop (k * 16)).take 16 =
            htNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) ctx.layer.val ctx.tree.val
              ctx.full_hl.val k (sub_idx.val * 2 ^ (sub_h.val - k) + ((local_target.val / 2 ^ k) ^^^ 1))) ∧
        (capture = true → ∀ k (_hk_lo : 8 ≤ k) (_hk_hi : k < sub_h.val),
          hitTile local_target.val k < t.val →
          ((sliceToList auth1).drop (k * 16)).take 16 =
            htNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) ctx.layer.val ctx.tree.val
              ctx.full_hl.val k (sub_idx.val * 2 ^ (sub_h.val - k) + ((local_target.val / 2 ^ k) ^^^ 1))) ∧
        (capture = false → wots1 = wots_out ∧ auth1 = auth_out))
    · rintro ⟨ws1, wots1, auth1, stack1, root1, pair1, t⟩
        ⟨hws1, ht_le, hwots1_l, hauth1_l, hst1, hroot1, hwots1_wr, hauth1_lo, hauth1_hi, hnc1⟩
      dsimp only at hws1 ht_le hwots1_l hauth1_l hst1 hroot1 hwots1_wr hauth1_lo hauth1_hi hnc1
      unfold BlincsHost.blincs.one_time.eval_subtree_host_loop0.body
      by_cases ht_lt : t < n_tiles
      · simp only [ht_lt, ↓reduceIte]
        have ht_lt_nat : t.val < 2 ^ (sub_h.val - 8) := by rw [← hnt_val]; scalar_tac
        rw [h8]
        step as ⟨i4, hi4⟩
        have hi4_lt64 : i4.val < 64 := by omega
        step as ⟨i5, hi5⟩
        have hi5_val : i5.val = sub_idx.val * 2 ^ (sub_h.val - 8) := by
          have h1 : sub_idx.val * 2 ^ (sub_h.val - 8) < 2 ^ 64 := by
            have ha : sub_idx.val * 2 ^ (sub_h.val - 8) ≤ (sub_idx.val + 1) * 2 ^ sub_h.val :=
              Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega))
            have hb : 2 ^ ctx.full_hl.val ≤ 2 ^ 40 := Nat.pow_le_pow_right (by omega : 0 < 2) hhl_le
            omega
          have h64 : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
          rw [hi5, hi4, Nat.shiftLeft_eq, h64, Nat.mod_eq_of_lt h1]
        have hgti_bd : (sub_idx.val * 2 ^ (sub_h.val - 8) + t.val + 1) * 256 ≤ 2 ^ ctx.full_hl.val := by
          have h1 : sub_idx.val * 2 ^ (sub_h.val - 8) + t.val + 1 ≤ (sub_idx.val + 1) * 2 ^ (sub_h.val - 8) := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          have h2 := Nat.mul_le_mul_right 256 h1
          have hsplit : 2 ^ (sub_h.val - 8) * 256 = 2 ^ sub_h.val := by
            rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_add, show sub_h.val - 8 + 8 = sub_h.val by omega]
          rw [Nat.mul_assoc, hsplit] at h2
          exact h2.trans hsub_bd
        have hgti_le64 : i5.val + t.val ≤ U64.max := by
          have : 2 ^ ctx.full_hl.val ≤ 2 ^ 40 := Nat.pow_le_pow_right (by omega : 0 < 2) hhl_le
          have : U64.max = 2 ^ 64 - 1 := u64_max_eq
          omega
        step as ⟨global_tile_idx, hgti⟩
        have hhl_lt64 : ctx.full_hl.val < 64 := by omega
        step as ⟨i6, hi6⟩
        have hi6_val : i6.val = ctx.tree.val * 2 ^ ctx.full_hl.val := by
          have h1 : ctx.tree.val * 2 ^ ctx.full_hl.val < 2 ^ 64 := by
            have : ctx.tree.val * 2 ^ ctx.full_hl.val ≤ (ctx.tree.val + 1) * 2 ^ ctx.full_hl.val :=
              Nat.mul_le_mul_right _ (by omega)
            omega
          have h64 : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
          rw [hi6, Nat.shiftLeft_eq, h64, Nat.mod_eq_of_lt h1]
        step as ⟨i7, hi7⟩
        have hi7_val : i7.val = global_tile_idx.val * 256 := by
          have h1 : global_tile_idx.val * 256 < 2 ^ 64 := by
            have : 2 ^ ctx.full_hl.val ≤ 2 ^ 40 := Nat.pow_le_pow_right (by omega : 0 < 2) hhl_le
            omega
          have h64 : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
          rw [hi7, Nat.shiftLeft_eq, show (2 ^ 8 : Nat) = 256 from rfl, h64, Nat.mod_eq_of_lt h1]
        have hpos_le64 : i6.val + i7.val ≤ U64.max := by
          have : i6.val + i7.val + 256 ≤ 2 ^ 46 := by
            rw [hi6_val, hi7_val, hgti, hi5_val]
            rw [Nat.add_mul, Nat.one_mul] at htree_bd
            omega
          have : U64.max = 2 ^ 64 - 1 := u64_max_eq
          omega
        step as ⟨pos_start, hpos⟩
        -- `is_target_tile = (capture && decide (t = target_tile))`
        have hpos_align : pos_start.val % 2 ^ 40 + 256 ≤ 2 ^ 40 := by
          rw [hpos, hi6_val, hi7_val, hgti, hi5_val]
          exact pos_align_mod_2_40 ctx.tree.val ctx.full_hl.val
            ((sub_idx.val * 2 ^ (sub_h.val - 8) + t.val) * 256) 256 hhl_le (by decide) (by omega)
        -- Step `is_target_tile`, `gen_wots_leaves_tile`, `reduce_levels_in_place`, inner carry loop
        let is_tgt : Bool := if capture = true then decide (t = target_tile) else false
        have hist_step : (if capture = true then ok (decide (t = target_tile)) else ok false) ⦃ b => b = is_tgt ⦄ := by
          cases capture <;> exact wp_ok _ _ rfl
        refine res_bind hist_step ?_
        intro is_target_tile hist_eq
        subst hist_eq
        have hctx_eq : BlincsHost.blincs.one_time.TreeCtx.mk ctx.pub_bulk ctx.pub_oc
            ctx.layer ctx.tree ctx.full_hl = ctx := by
          cases ctx; rfl
        rw [hctx_eq]
        step with host_gen_wots_leaves_tile_spec hCore ws1 hws1 sk ctx hctx pos_start 256#usize
          is_tgt (UScalar.cast .Usize (local_target &&& UScalar.cast .U64 i3)) digest wots1
          (by decide) (by decide)
          (by rw [hpos, hi6_val, hi7_val, hgti, hi5_val, show (256#usize).val = 256 from rfl]; rw [Nat.add_mul, Nat.one_mul] at htree_bd; omega)
          hpos_align
          (fun _ => by rw [htit_val, show (256#usize).val = 256 from rfl]; exact Nat.mod_lt _ (by decide))
          (fun ht => by
            have hcap : capture = true := by cases capture <;> simp [is_tgt] at ht ⊢
            rw [hwots1_l, hcap_wots hcap])
          as ⟨ws2, wots2, hws2, hwots2_l, hws2_leaves, hwots2_wr, hwots2_nc⟩
        let tile_root := Array.repeat 1#usize (Array.repeat 16#usize 0#u8)
        have hred_branch :
            (if is_tgt = true then do
              let i9 ← 8#usize * _root_.blincs_verify.shape.N
              let (s, index_mut_back) ← core.slice.index.SliceIndexRangeToUsizeSlice.index_mut { «end» := i9 } auth1
              let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut tile_root)
              let (ws3, s2, s3) ← BlincsHost.blincs.one_time.reduce_levels_in_place ws2 ctx 8#usize
                global_tile_idx true (UScalar.cast .Usize (local_target &&& UScalar.cast .U64 i3)) s s1
              ok (ws3, index_mut_back s2, to_slice_mut_back s3)
            else do
              let (s, to_slice_mut_back) ← lift (Array.to_slice_mut tile_root)
              let (ws3, auth_out2, s1) ← BlincsHost.blincs.one_time.reduce_levels_in_place ws2 ctx 8#usize
                global_tile_idx false 0#usize auth1 s
              ok (ws3, auth_out2, to_slice_mut_back s1)) ⦃ r =>
            let ws3 := r.1
            let auth2 := r.2.1
            let tr2 := r.2.2
            ∃ (_hws3 : WorkspaceValid ws3),
            auth2.val.length = auth_out.val.length ∧
            bytesToList (tr2.val[0]'(by rw [tr2.property]; decide)) =
              htNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) ctx.layer.val ctx.tree.val
                ctx.full_hl.val 8 (sub_idx.val * 2 ^ (sub_h.val - 8) + t.val) ∧
            (capture = true → target_tile.val < t.val + 1 → ∀ k (_hk : k < 8),
              ((sliceToList auth2).drop (k * 16)).take 16 =
                htNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) ctx.layer.val ctx.tree.val
                  ctx.full_hl.val k (sub_idx.val * 2 ^ (sub_h.val - k) + ((local_target.val / 2 ^ k) ^^^ 1))) ∧
            (capture = true → ∀ k (_hk_lo : 8 ≤ k) (_hk_hi : k < sub_h.val),
              hitTile local_target.val k < t.val →
              ((sliceToList auth2).drop (k * 16)).take 16 =
                htNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) ctx.layer.val ctx.tree.val
                  ctx.full_hl.val k (sub_idx.val * 2 ^ (sub_h.val - k) + ((local_target.val / 2 ^ k) ^^^ 1))) ∧
            (capture = false → auth2 = auth_out) ⦄ := by
          have hro_len : (Array.to_slice_mut tile_root).1.val.length = 1 := by
            simp [Array.to_slice_mut, tile_root]
          by_cases hit : is_tgt = true
          · simp only [hit, ↓reduceIte]
            have hcap : capture = true := by cases capture <;> simp [is_tgt] at hit ⊢
            have ht_eq_tgt : t = target_tile := by simpa [is_tgt, hcap] using hit
            unfold _root_.blincs_verify.shape.N
            step as ⟨i9, hi9⟩
            have hauth1_len : auth1.val.length = sub_h.val * 16 := by rw [hauth1_l, hcap_auth hcap]
            step with core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := i9 } auth1
              (by simp; omega) as ⟨s, iback, _hs_eq, hs_len, hiback⟩
            simp only [Std.lift, bind_ok]
            refine res_bind (host_reduce_levels_in_place_spec hCore ws2 hws2 ctx (bytesToList sk.sk_tree)
              (bytesToList sk.p) hctx 8#usize global_tile_idx true
              (UScalar.cast .Usize (local_target &&& UScalar.cast .U64 i3)) s (Array.to_slice_mut tile_root).1
              (by decide) (by decide) (by rw [show (8#usize).val = 8 from rfl]; omega) (by omega)
              (by rw [hro_len, Nat.one_mul, show (8#usize).val = 8 from rfl]; decide)
              (by rw [hro_len, hgti, hi5_val]; exact hgti_bd)
              (fun _ => by rw [htit_val, hro_len, Nat.one_mul, show (8#usize).val = 8 from rfl]; exact Nat.mod_lt _ (by decide))
              (fun _ => by have hs128 : s.val.length = i9.val := by simpa [Slice.length] using hs_len
                           have h8v : (8#usize).val = 8 := rfl; omega)
              (fun u hu => by
                rw [hro_len, Nat.one_mul, show (8#usize).val = 8 from rfl] at hu
                have h1 := hws2_leaves u (by omega)
                rw [h1, hpos, hi6_val, hi7_val]
                simp [htNodeSpec, merkleNode, Nat.add_assoc])) ?_
            rintro ⟨ws3, s2, s3⟩ ⟨hws3, hs2_l, hs3_l, hs3_elem, hs2_wr, _hs2_tail, _hs2_nc⟩
            dsimp only at hws3 hs2_l hs3_l hs3_elem hs2_wr
            apply wp_ok; dsimp only
            have hauth2_l : (iback s2).val.length = auth_out.val.length := by
              simp [hiback s2, hauth1_l]
            have htr : bytesToList ((Array.to_slice_mut tile_root).2 s3).val[0] =
                htNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) ctx.layer.val ctx.tree.val
                  ctx.full_hl.val 8 (sub_idx.val * 2 ^ (sub_h.val - 8) + t.val) := by
              have h1 : ((Array.to_slice_mut tile_root).2 s3).val = s3.val := by
                simp [Array.to_slice_mut, tile_root, hs3_l]
              have hget : ((Array.to_slice_mut tile_root).2 s3).val[0] = s3.val[0]'(by rw [hs3_l, hro_len]; decide) := by
                simp [h1]
              rw [hget]
              simpa [hgti, hi5_val] using hs3_elem 0 (by rw [hro_len]; decide)
            have hs2_len128 : s2.val.length = 128 := by
              have hs_l128 : s.val.length = i9.val := by simpa [Slice.length] using hs_len
              omega
            refine ⟨hws3, hauth2_l, htr, ?_, ?_, fun hf => by rw [hcap] at hf; exact Bool.noConfusion hf⟩
            · intro _ _ k hk
              have h1 := hs2_wr rfl k hk
              have hslice_eq : ((sliceToList (iback s2)).drop (k * 16)).take 16 =
                  ((sliceToList s2).drop (k * 16)).take 16 := by
                unfold sliceToList
                apply List.ext_getElem
                · simp [List.length_take, List.length_drop, hauth2_l, hcap_auth hcap, hs2_len128]; omega
                · intro j hj1 hj2
                  have hj16 : j < 16 := by
                    simp [List.length_take, List.length_drop, hauth2_l, hcap_auth hcap] at hj1; omega
                  simp only [List.getElem_take, List.getElem_drop, List.getElem_map]
                  congr 1
                  have hget : (iback s2).val[k * 16 + j]'(by rw [hauth2_l, hcap_auth hcap]; omega) =
                      (auth1.val.setSlice! 0 s2.val)[k * 16 + j]'(by rw [List.length_setSlice!, hauth1_len]; omega) := by
                    simp [hiback s2]
                  rw [hget]
                  exact List.getElem_setSlice!_middle auth1.val s2.val 0 (k * 16 + j)
                    ⟨by omega, by omega, by omega⟩
              rw [hslice_eq, h1, htit_val, hgti, hi5_val, show (8#usize).val = 8 from rfl]
              have hidx_eq : (sub_idx.val * 2 ^ (sub_h.val - 8) + t.val) * 2 ^ (8 - k) +
                  ((local_target.val % 256 / 2 ^ k) ^^^ 1) =
                  sub_idx.val * 2 ^ (sub_h.val - k) + ((local_target.val / 2 ^ k) ^^^ 1) := by
                have hsplit : 2 ^ (sub_h.val - 8) * 2 ^ (8 - k) = 2 ^ (sub_h.val - k) := by
                  rw [← Nat.pow_add, show sub_h.val - 8 + (8 - k) = sub_h.val - k by omega]
                have h256 : 256 = 2 ^ (8 - k) * 2 ^ k := by
                  rw [← Nat.pow_add, show 8 - k + k = 8 by omega]
                have hlt_decomp : local_target.val / 2 ^ k =
                    t.val * 2 ^ (8 - k) + local_target.val % 256 / 2 ^ k := by
                  have ht_v : t.val = local_target.val / 256 := by rw [ht_eq_tgt, htt_val]
                  have hmod_div : local_target.val = (t.val * 2 ^ (8 - k)) * 2 ^ k + local_target.val % 256 := by
                    rw [Nat.mul_assoc, ← h256, ht_v]; omega
                  have hpos_k : 0 < 2 ^ k := Nat.pow_pos (by decide)
                  conv_lhs => rw [hmod_div]
                  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos_k, Nat.add_comm]
                have hpar_eq : (t.val * 2 ^ (8 - k) + local_target.val % 256 / 2 ^ k) ^^^ 1 =
                    t.val * 2 ^ (8 - k) + ((local_target.val % 256 / 2 ^ k) ^^^ 1) := by
                  have h2 := two_pow_eq_two_mul (n := 8 - k) (by omega)
                  have hev : (t.val * 2 ^ (8 - k)) % 2 = 0 := by
                    rw [h2, show t.val * (2 * 2 ^ (8 - k - 1)) = 2 * (t.val * 2 ^ (8 - k - 1)) by ring]; omega
                  by_cases hp : (local_target.val % 256 / 2 ^ k) % 2 = 0
                  · rw [nat_xor_one_even _ (by omega), nat_xor_one_even _ hp]; omega
                  · have ho : (local_target.val % 256 / 2 ^ k) % 2 = 1 := by omega
                    have hm_pos : 1 ≤ local_target.val % 256 / 2 ^ k :=
                      Nat.pos_of_ne_zero (fun h0 => by rw [h0] at ho; exact Nat.zero_ne_one ho)
                    have ho_sum : (t.val * 2 ^ (8 - k) + local_target.val % 256 / 2 ^ k) % 2 = 1 := by omega
                    rw [nat_xor_one_odd _ ho_sum, nat_xor_one_odd _ ho]; omega
                rw [hlt_decomp, hpar_eq, Nat.add_mul, Nat.mul_assoc, hsplit]; omega
              rw [hidx_eq]
            · intro _ k hk_lo hk_hi hhit
              have hslice_eq : ((sliceToList (iback s2)).drop (k * 16)).take 16 =
                  ((sliceToList auth1).drop (k * 16)).take 16 := by
                unfold sliceToList
                apply List.ext_getElem
                · simp [List.length_take, List.length_drop, hauth2_l, hauth1_len, hcap_auth hcap]
                · intro j hj1 hj2
                  have hj16 : j < 16 := by
                    simp [List.length_take, List.length_drop, hauth2_l, hcap_auth hcap] at hj1; omega
                  simp only [List.getElem_take, List.getElem_drop, List.getElem_map]
                  congr 1
                  have hget : (iback s2).val[k * 16 + j]'(by rw [hauth2_l, hcap_auth hcap]; omega) =
                      (auth1.val.setSlice! 0 s2.val)[k * 16 + j]'(by rw [List.length_setSlice!, hauth1_len]; omega) := by
                    simp [hiback s2]
                  rw [hget]
                  exact List.getElem_setSlice!_suffix auth1.val s2.val 0 (k * 16 + j) (by omega)
              rw [hslice_eq]
              exact hauth1_hi hcap k hk_lo hk_hi hhit
          · have hitf : is_tgt = false := Bool.eq_false_iff.mpr hit
            simp only [hitf, Bool.false_eq_true, ↓reduceIte, Std.lift, bind_ok]
            refine res_bind (host_reduce_levels_in_place_spec hCore ws2 hws2 ctx (bytesToList sk.sk_tree)
              (bytesToList sk.p) hctx 8#usize global_tile_idx false 0#usize auth1
              (Array.to_slice_mut tile_root).1
              (by decide) (by decide) (by rw [show (8#usize).val = 8 from rfl]; omega) (by omega)
              (by rw [hro_len, Nat.one_mul, show (8#usize).val = 8 from rfl]; decide)
              (by rw [hro_len, hgti, hi5_val]; exact hgti_bd)
              (fun hf => Bool.noConfusion hf) (fun hf => Bool.noConfusion hf)
              (fun u hu => by
                rw [hro_len, Nat.one_mul, show (8#usize).val = 8 from rfl] at hu
                have h1 := hws2_leaves u (by omega)
                rw [h1, hpos, hi6_val, hi7_val]
                simp [htNodeSpec, merkleNode, Nat.add_assoc])) ?_
            rintro ⟨ws3, auth2, s1⟩ ⟨hws3, hauth2_l, hs1_l, hs1_elem, _ha_wr, _ha_tail, hauth2_nc⟩
            dsimp only at hws3 hauth2_l hs1_l hs1_elem hauth2_nc
            have hauth2_eq : auth2 = auth1 := hauth2_nc rfl
            subst hauth2_eq
            apply wp_ok; dsimp only
            have htr : bytesToList ((Array.to_slice_mut tile_root).2 s1).val[0] =
                htNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) ctx.layer.val ctx.tree.val
                  ctx.full_hl.val 8 (sub_idx.val * 2 ^ (sub_h.val - 8) + t.val) := by
              have h1 : ((Array.to_slice_mut tile_root).2 s1).val = s1.val := by
                simp [Array.to_slice_mut, tile_root, hs1_l]
              have hget : ((Array.to_slice_mut tile_root).2 s1).val[0] = s1.val[0]'(by rw [hs1_l, hro_len]; decide) := by
                simp [h1]
              rw [hget]
              simpa [hgti, hi5_val] using hs1_elem 0 (by rw [hro_len]; decide)
            refine ⟨hws3, hauth1_l, htr, ?_, hauth1_hi, fun hf => (hnc1 hf).2⟩
            intro hcap htt_lt k hk
            have ht_ne : t ≠ target_tile := fun heq => hit (by simp [is_tgt, hcap, heq])
            have htt_lt' : target_tile.val < t.val := by
              have : t.val ≠ target_tile.val := fun hv => ht_ne (UScalar.eq_of_val_eq hv)
              omega
            exact hauth1_lo hcap htt_lt' k hk
        refine res_bind hred_branch ?_
        rintro ⟨ws3, auth2, tile_root1⟩ ⟨hws3, hauth2_l, htr1, hauth2_lo, hauth2_hi, hauth2_nc⟩
        dsimp only at hws3 hauth2_l htr1 hauth2_lo hauth2_hi hauth2_nc
        step as ⟨node, hnode_eq⟩
        have hnode_spec : bytesToList node =
            htNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) ctx.layer.val ctx.tree.val
              ctx.full_hl.val 8 (sub_idx.val * 2 ^ (sub_h.val - 8) + t.val) := by
          rw [hnode_eq]; exact htr1
        rw [← h8]
        step with host_eval_subtree_inner_spec hCore sk ctx.layer ctx.tree ctx.full_hl sub_h sub_idx
          capture local_target auth2 stack1 root1 pair1 node t
          hctx.layer_lt hhl_le hsub_gt8 hsub_le htree_bd hsub_bd ht_lt_nat
          hcap_tgt (fun hc => by rw [hauth2_l, hcap_auth hc]) hnode_spec hst1 (fun _ _ _ => rfl) hauth2_hi
          as ⟨auth3, stack2, root2, pair2, hauth3_l, hst2, hroot2, hauth3_lo, hauth3_hi, hauth3_nc⟩
        have ht1_le64 : t.val + 1 ≤ U64.max := by
          have : 2 ^ (sub_h.val - 8) ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
          have : U64.max = 2 ^ 64 - 1 := u64_max_eq
          omega
        step as ⟨t1, ht1⟩
        refine ⟨⟨hws3, by omega, by omega, by omega,
          by simpa [ht1] using hst2,
          fun heq => hroot2 (by omega),
          ?_, ?_, by simpa [ht1] using hauth3_hi,
          fun hf => ⟨by rw [hwots2_nc (by simp [hf])]; exact (hnc1 hf).1,
                     by rw [hauth3_nc hf]; exact hauth2_nc hf⟩⟩,
          by change n_tiles.val - t1.val < n_tiles.val - t.val; omega⟩
        · intro hcap htt_lt c hc
          by_cases heq : t = target_tile
          · have hit : is_tgt = true := by simp [is_tgt, hcap, heq]
            have h1 := hwots2_wr hit c hc
            rw [hpos, hi6_val, hi7_val, hgti, hi5_val, htit_val, heq, htt_val] at h1
            have hidx : ctx.tree.val * 2 ^ ctx.full_hl.val +
                (sub_idx.val * 2 ^ (sub_h.val - 8) + local_target.val / 256) * 256 + local_target.val % 256 =
                ctx.tree.val * 2 ^ ctx.full_hl.val + sub_idx.val * 2 ^ sub_h.val + local_target.val := by
              have hsplit : 2 ^ (sub_h.val - 8) * 256 = 2 ^ sub_h.val := by
                rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_add, show sub_h.val - 8 + 8 = sub_h.val by omega]
              rw [Nat.add_mul, Nat.mul_assoc, hsplit]; omega
            rwa [hidx] at h1
          · have hnot : is_tgt = false := by simp [is_tgt, hcap, heq]
            rw [hwots2_nc hnot]
            have htt_lt' : target_tile.val < t.val := by
              have : t.val ≠ target_tile.val := fun hv => heq (UScalar.eq_of_val_eq hv)
              omega
            exact hwots1_wr hcap htt_lt' c hc
        · intro hcap htt_lt k hk
          rw [hauth3_lo hcap k hk]
          exact hauth2_lo hcap (by omega) k hk
      · -- Loop exit: `t = n_tiles`!
        simp only [ht_lt, ↓reduceIte]
        have ht_eq : t.val = n_tiles.val := by scalar_tac
        apply wp_ok; dsimp only
        refine ⟨hws1, hroot1 ht_eq, hwots1_l, hauth1_l, ?_, ?_, hnc1⟩
        · intro hcap c hc
          have htt_lt : target_tile.val < t.val := by
            rw [ht_eq, hnt_val, htt_val]
            rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 256)]
            rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_add, show sub_h.val - 8 + 8 = sub_h.val by omega]
            exact hcap_tgt hcap
          exact hwots1_wr hcap htt_lt c hc
        · intro hcap k hk
          by_cases hk8 : k < 8
          · have htt_lt : target_tile.val < t.val := by
              rw [ht_eq, hnt_val, htt_val]
              rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 256)]
              rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_add, show sub_h.val - 8 + 8 = sub_h.val by omega]
              exact hcap_tgt hcap
            exact hauth1_lo hcap htt_lt k hk8
          · have hhit_lt : hitTile local_target.val k < t.val := by
              rw [ht_eq, hnt_val]
              exact hitTile_lt local_target.val sub_h.val k (by omega) hk (hcap_tgt hcap)
            exact hauth1_hi hcap k (by omega) hk hhit_lt
    · -- Initial loop state `t = 0`:
      dsimp only
      refine ⟨hws, by scalar_tac, rfl, rfl,
        fun k _ _ h1 => by simp [show (0#u64).val = 0 from rfl] at h1,
        fun h0 => by have : 0 < 2 ^ (sub_h.val - 8) := Nat.pow_pos (by decide); have : (0#u64).val = 0 := rfl; omega,
        fun _ h0 => by have : (0#u64).val = 0 := rfl; omega,
        fun _ h0 => by have : (0#u64).val = 0 := rfl; omega,
        fun _ _ _ _ h0 => by have : (0#u64).val = 0 := rfl; omega,
        fun _ => ⟨rfl, rfl⟩⟩

/-! ### 4. `TopCacheValid`, `params.cache_p_cut`, `reduce_top_cache_upper`, and Accessors -/

/-- Exact validity invariant for a host `TopCache` (`src/one_time.rs`) relative to
    `(skTree, p, top_layer, h_top)`:
    - `1 ≤ tc.p_cut ≤ h_top` and `h_top - tc.p_cut ≤ 14` (so `n_frontier = 2^(h_top - p_cut) ≤ 16384`)
    - `tc.nodes.length = 2 * 2^(h_top - p_cut)` (1-indexed binary heap layout)
    - For every level `h ∈ [tc.p_cut, h_top]` and node index `u < 2^(h_top - h)`,
      `tc.nodes[2^(h_top - h) + u] = htNodeSpec skTree p top_layer 0 h_top h u`. -/
structure TopCacheValid (skTree p : List UInt8) (top_layer h_top : Nat)
    (tc : BlincsHost.blincs.one_time.TopCache) : Prop where
  p_cut_pos : 1 ≤ tc.p_cut.val
  p_cut_le : tc.p_cut.val ≤ h_top
  cache_h_le : h_top - tc.p_cut.val ≤ 14
  nodes_len : tc.nodes.val.length = 2 * 2 ^ (h_top - tc.p_cut.val)
  node_eq : ∀ h (_hh_lo : tc.p_cut.val ≤ h) (_hh_hi : h ≤ h_top) u (_hu : u < 2 ^ (h_top - h)),
    bytesToList (tc.nodes.val[2 ^ (h_top - h) + u]'(by
      have hpow : 2 ^ (h_top - h) ≤ 2 ^ (h_top - tc.p_cut.val) :=
        Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
      rw [nodes_len]; omega)) =
      htNodeSpec skTree p top_layer 0 h_top h u

/-- Specification of `params.cache_p_cut`: for `1 ≤ h_top ≤ 40`, computes `p_cut` with
    `1 ≤ p_cut ≤ h_top` and `h_top - p_cut ≤ 14`. -/
theorem host_cache_p_cut_spec (h_top : Std.Usize)
    (h_pos : 1 ≤ h_top.val) (h_le : h_top.val ≤ 40) :
    BlincsHost.blincs.params.cache_p_cut h_top ⦃ p_cut =>
      1 ≤ p_cut.val ∧ p_cut.val ≤ h_top.val ∧ h_top.val - p_cut.val ≤ 14 ∧
      p_cut.val = if h_top.val > 6 then h_top.val - min (h_top.val - 6) 14 else h_top.val ⦄ := by
  unfold BlincsHost.blincs.params.cache_p_cut
    BlincsHost.blincs.params.MIN_CACHE_CUT_H BlincsHost.blincs.params.MAX_CACHE_LEVELS
  have h6 : (6#usize).val = 6 := rfl
  have h14 : (14#usize).val = 14 := rfl
  have h0 : (0#usize).val = 0 := rfl
  by_cases hgt : h_top > 6#usize
  · simp only [hgt, ↓reduceIte]
    have hgt_nat : h_top.val > 6 := by scalar_tac
    step as ⟨avail, havail⟩
    by_cases hlt : avail < 14#usize
    · simp only [hlt, ↓reduceIte, bind_ok]
      have hlt_nat : avail.val < 14 := by scalar_tac
      step as ⟨p_cut, hp⟩
      refine ⟨by omega, by omega, by omega, ?_⟩
      simp only [hgt_nat, ↓reduceIte]
      have hmin : min (h_top.val - 6) 14 = h_top.val - 6 := by omega
      omega
    · simp only [hlt, ↓reduceIte, bind_ok]
      have hge_nat : 14 ≤ avail.val := by scalar_tac
      step as ⟨p_cut, hp⟩
      refine ⟨by omega, by omega, by omega, ?_⟩
      simp only [hgt_nat, ↓reduceIte]
      have hmin : min (h_top.val - 6) 14 = 14 := by omega
      omega
  · simp only [hgt, ↓reduceIte, bind_ok]
    have hle_nat : ¬ (h_top.val > 6) := by scalar_tac
    step as ⟨p_cut, hp⟩
    refine ⟨by omega, by omega, by omega, ?_⟩
    simp only [hle_nat, ↓reduceIte]; omega

/-- Specification of `one_time.reduce_top_cache_upper`: given a 1-indexed binary heap `nodes`
    of length `2 * 2^(h_top - p_cut)` whose frontier `nodes[n_frontier .. 2*n_frontier]` holds
    `htNodeSpec skTree p top_layer 0 h_top p_cut u`, reduces levels `p_cut + 1 .. h_top` in
    place so all upper levels `[p_cut, h_top]` match `htNodeSpec` (with root at `nodes'[1]`). -/
theorem host_reduce_top_cache_upper_spec [host : Blake3CoreHost] (hCore : Blake3CoreHostSound)
    (sk : BlincsHost.blincs.params.SecretKey)
    (top_layer : Std.U8) (h_top p_cut : Std.Usize)
    (nodes : Slice (Array Std.U8 16#usize))
    (hlay : top_layer.val < 4) (hht_pos : 1 ≤ h_top.val) (hht_le : h_top.val ≤ 40)
    (hpc_pos : 1 ≤ p_cut.val) (hpc_le : p_cut.val ≤ h_top.val)
    (hch_le : h_top.val - p_cut.val ≤ 14)
    (hlen : nodes.val.length = 2 * 2 ^ (h_top.val - p_cut.val))
    (hfront : ∀ u (_hu : u < 2 ^ (h_top.val - p_cut.val)),
      bytesToList (nodes.val[2 ^ (h_top.val - p_cut.val) + u]'(by omega)) =
        htNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) top_layer.val 0 h_top.val p_cut.val u) :
    BlincsHost.blincs.one_time.reduce_top_cache_upper sk top_layer h_top p_cut nodes ⦃ nodes' =>
      ∃ (_hl : nodes'.val.length = 2 * 2 ^ (h_top.val - p_cut.val)),
      ∀ h (_hh_lo : p_cut.val ≤ h) (_hh_hi : h ≤ h_top.val) u (_hu : u < 2 ^ (h_top.val - h)),
        bytesToList (nodes'.val[2 ^ (h_top.val - h) + u]'(by
          have hpow : 2 ^ (h_top.val - h) ≤ 2 ^ (h_top.val - p_cut.val) :=
            Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
          omega)) =
          htNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) top_layer.val 0 h_top.val h u ⦄ := by
  have hmax := host_usize_max_ge
  have hbits := host_usize_numBits_ge32
  unfold BlincsHost.blincs.one_time.reduce_top_cache_upper
  step with host_pub_bulk_spec hCore sk as ⟨pub_bulk, hpb⟩
  step with host_pub_on_core_spec hCore sk as ⟨pub_oc, hpoc⟩
  step as ⟨h0, hh0⟩
  unfold BlincsHost.blincs.one_time.reduce_top_cache_upper_loop
  apply loop.spec
    (measure := fun st => h_top.val + 1 - st.2.val)
    (inv := fun st =>
      let ns := st.1
      let h := st.2
      ∃ (_hh_lo : p_cut.val + 1 ≤ h.val) (_hh_hi : h.val ≤ h_top.val + 1)
        (_hl : ns.val.length = 2 * 2 ^ (h_top.val - p_cut.val)),
      ∀ k (_hk_lo : p_cut.val ≤ k) (_hk_hi : k < h.val) u (_hu : u < 2 ^ (h_top.val - k)),
        bytesToList (ns.val[2 ^ (h_top.val - k) + u]'(by
          have hpow : 2 ^ (h_top.val - k) ≤ 2 ^ (h_top.val - p_cut.val) :=
            Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
          omega)) =
          htNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) top_layer.val 0 h_top.val k u)
  · rintro ⟨ns, h⟩ ⟨hh_lo, hh_hi, hns_l, hns_eq⟩
    dsimp only at hh_lo hh_hi hns_l hns_eq
    unfold BlincsHost.blincs.one_time.reduce_top_cache_upper_loop.body
    by_cases hle : h ≤ h_top
    · simp only [hle, ↓reduceIte]
      have hh_le : h.val ≤ h_top.val := by scalar_tac
      step as ⟨ish, hish⟩
      have hish_lt_bits : ish.val < System.Platform.numBits := by omega
      step as ⟨np, hnp⟩
      have hnp_val : np.val = 2 ^ (h_top.val - h.val) := by
        have hsz : 2 ^ 32 ≤ Usize.size := by
          have := Nat.pow_le_pow_right (by omega : 0 < 2) hbits
          simpa [Usize.size, Usize.numBits] using this
        have hle14 : 2 ^ (h_top.val - h.val) ≤ 2 ^ 14 :=
          Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
        rw [hnp, hish, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (by omega)]
      have hnp_le_nf : np.val ≤ 2 ^ (h_top.val - p_cut.val) := by
        rw [hnp_val]; exact Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
      have h2np_le_nf : 2 * np.val ≤ 2 ^ (h_top.val - p_cut.val) := by
        rw [hnp_val]
        have h1 : 2 * 2 ^ (h_top.val - h.val) = 2 ^ (h_top.val - h.val + 1) := by
          rw [Nat.pow_succ']
        rw [h1]; exact Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
      have hnf_le14 : 2 ^ (h_top.val - p_cut.val) ≤ 2 ^ 14 :=
        Nat.pow_le_pow_right (by omega : 0 < 2) hch_le
      step as ⟨child_start, hcs⟩
      step as ⟨parents, children, split_back, hp_len, hc_len, hp_eq, hc_eq, hsb⟩
      have hp_l : parents.val.length = 2 * np.val := by simpa [Slice.length, hcs] using hp_len
      have hc_l : children.val.length = ns.val.length - 2 * np.val := by
        simpa [Slice.length, hcs] using hc_len
      step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := child_start }
        children (by simp [Slice.length]; omega) as ⟨s, hs_eq, hs_len⟩
      have hs_l : s.val.length = 2 * np.val := by simpa [Slice.length, hcs] using hs_len
      step with host_as_flattened16_spec s (by omega) as ⟨s1, hs1⟩
      step with host_as_chunks32_flat_spec s s1 np.val hs1 hs_l as ⟨pairs, _rem, hpairs_l, hpairs_elem⟩
      let th := if np ≥ 64#usize then pub_bulk else pub_oc
      have hth_spec : hCore.sign.verify.CompSpec th (.keyed (bytesToList sk.p)) := by
        dsimp only [th]; split_ifs <;> assumption
      have hth_step : (if np ≥ 64#usize then ok pub_bulk else ok pub_oc) ⦃ c => c = th ⦄ := by
        dsimp only [th]; split_ifs <;> exact wp_ok _ _ rfl
      refine res_bind hth_step ?_
      intro c hc_c; subst hc_c
      simp only [Std.lift, bind_ok]
      have hht8 : (UScalar.cast .U8 h_top).val = h_top.val := by
        rw [UScalar.cast_val_eq]; have : UScalarTy.U8.numBits = 8 := rfl; rw [this]; omega
      have hh8 : (UScalar.cast .U8 h).val = h.val := by
        rw [UScalar.cast_val_eq]; have : UScalarTy.U8.numBits = 8 := rfl; rw [this]; omega
      have hq_bd : (0#u64).val * 2 ^ (UScalar.cast .U8 h_top).val +
          (2 ^ ((UScalar.cast .U8 h_top).val - (UScalar.cast .U8 h).val) + (0#u64).val) < 2 ^ 46 := by
        rw [hht8, hh8]; simp only [show (0#u64).val = 0 from rfl, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
        have : 2 ^ (h_top.val - h.val) ≤ 2 ^ 40 := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
        omega
      step with rust_shape_t_ht_node_spec top_layer 0#u64 (UScalar.cast .U8 h_top) (UScalar.cast .U8 h) 0#u64
        hlay (by rw [hht8]; omega) (by rw [hh8]; omega) (by rw [hht8, hh8]; omega)
        (by rw [hht8, hh8]; simp [show (0#u64).val = 0 from rfl])
        hq_bd as ⟨base_ctr, _, hbase_ctr⟩
      rw [hht8, hh8] at hbase_ctr
      step as ⟨i4, hi4⟩
      step with core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
        { start := np, «end» := i4 } parents (by simp; omega)
        as ⟨s2, iback, _hs2_eq, hs2_len, hiback⟩
      have hs2_l : s2.val.length = np.val := by simpa [Slice.length, hi4] using hs2_len
      have hctr_bd : base_ctr.val + np.val ≤ 2 ^ 64 := by
        rw [hbase_ctr]; unfold tHtNode hi6 lo40; dsimp only; omega
      step with hCore.compressor_compress_many_32_sequential_trunc16_keyed th (bytesToList sk.p)
        pairs base_ctr s2 hth_spec (by omega) (by omega) as ⟨s3, hs3_l, hs3_elem⟩
      step as ⟨h1, hh1⟩
      have hsb_res := hsb (iback s3) children
        (by simp [hiback s3, hp_l, Slice.length, hcs]) (by simpa [Slice.length, hcs] using hc_l)
      have hns1_l : (split_back (iback s3, children)).val.length = 2 * 2 ^ (h_top.val - p_cut.val) := by
        rw [hsb_res.1, List.length_append]
        have : (iback s3).val.length = 2 * np.val := by simp [hiback s3, hp_l]
        omega
      refine ⟨⟨by omega, by omega, hns1_l, ?_⟩, by change h_top.val + 1 - h1.val < h_top.val + 1 - h.val; omega⟩
      intro k hk_lo hk_hi u hu
      have hget_append : ∀ idx (hidx : idx < 2 * 2 ^ (h_top.val - p_cut.val)),
          (split_back (iback s3, children)).val[idx]'(by omega) =
            if hlt_cs : idx < 2 * np.val then (iback s3).val[idx]'(by simp [hiback s3, hp_l]; exact hlt_cs)
            else children.val[idx - 2 * np.val]'(by omega) := by
        intro idx hidx
        have h1 : (split_back (iback s3, children)).val[idx]'(by omega) =
            ((iback s3).val ++ children.val)[idx]'(by rw [← hsb_res.1]; omega) := by simp [hsb_res.1]
        rw [h1]
        have hib_l : (iback s3).val.length = 2 * np.val := by simp [hiback s3, hp_l]
        by_cases hlt_cs : idx < 2 * np.val
        · simp only [hlt_cs, ↓reduceDIte]
          exact List.getElem_append_left (by omega)
        · simp only [hlt_cs, ↓reduceDIte]
          rw [List.getElem_append_right (by omega)]; simp [hib_l]
      by_cases hkh : k = h.val
      · subst hkh
        have hidx_lt : 2 ^ (h_top.val - h.val) + u < 2 * np.val := by omega
        have h1 := hget_append (2 ^ (h_top.val - h.val) + u) (by omega)
        simp only [hidx_lt, ↓reduceDIte] at h1
        rw [h1]
        have hget_s3 : (iback s3).val[2 ^ (h_top.val - h.val) + u]'(by simp [hiback s3, hp_l]; omega) = s3.val[u]'(by omega) := by
          have ha : (iback s3).val[2 ^ (h_top.val - h.val) + u]'(by simp [hiback s3, hp_l]; omega) =
              (parents.val.setSlice! np.val s3.val)[np.val + u]'(by rw [List.length_setSlice!, hp_l]; omega) := by
            simp [hiback s3, hnp_val]
          rw [ha]
          have hmid := List.getElem_setSlice!_middle parents.val s3.val np.val (np.val + u)
            ⟨by omega, by omega, by omega⟩
          simpa [Nat.add_sub_cancel_left] using hmid
        rw [hget_s3, hs3_elem u (by omega), hpairs_elem u (by omega)]
        have hs_get : ∀ m (hm : m < 2 * np.val),
            bytesToList (s.val[m]'(by omega)) =
              htNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) top_layer.val 0 h_top.val (h.val - 1) m := by
          intro m hm
          have hget_s : s.val[m]'(by omega) = ns.val[2 * np.val + m]'(by omega) := by
            have ha : s.val[m]'(by omega) = (List.slice 0 (2 * np.val) children.val)[m]'(by rw [← hcs, ← hs_eq]; omega) := by
              simp [hs_eq, hcs]
            rw [ha]; simp only [List.slice, List.getElem_take, List.getElem_drop, Nat.zero_add]
            simp [hc_eq, hcs]
          have hpow_prev : 2 ^ (h_top.val - (h.val - 1)) = 2 * np.val := by
            rw [hnp_val, ← Nat.pow_succ']; congr 1; omega
          rw [hget_s]
          have hprev := hns_eq (h.val - 1) (by omega) (by omega) m (by omega)
          simpa [hpow_prev] using hprev
        rw [hs_get (2 * u) (by omega), hs_get (2 * u + 1) (by omega), hbase_ctr]
        rw [tHtNode_add_offset top_layer.val 0 h_top.val h.val 0 u (by omega) hh_le hht_le (by omega)]
        rw [Nat.zero_add, show h.val = (h.val - 1) + 1 by omega]
        simp [htNodeSpec, merkleNode, htNodeHash]
      · -- `k < h.val`: untouched in `children` (index `2^(h_top - k) + u ≥ 2 * np`)!
        have hlt_h : k < h.val := by omega
        have hge_cs : ¬ (2 ^ (h_top.val - k) + u < 2 * np.val) := by
          have hpow : 2 * np.val ≤ 2 ^ (h_top.val - k) := by
            rw [hnp_val, ← Nat.pow_succ']
            exact Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
          omega
        have h1 := hget_append (2 ^ (h_top.val - k) + u) (by
          have : 2 ^ (h_top.val - k) ≤ 2 ^ (h_top.val - p_cut.val) :=
            Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
          omega)
        simp only [hge_cs, ↓reduceDIte] at h1
        rw [h1]
        have hpow_le : 2 ^ (h_top.val - k) ≤ 2 ^ (h_top.val - p_cut.val) :=
          Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
        have hget_c : children.val[2 ^ (h_top.val - k) + u - 2 * np.val]'(by omega) =
            ns.val[2 ^ (h_top.val - k) + u]'(by omega) := by
          simp only [hc_eq, hcs, List.getElem_drop]
          congr 1; omega
        rw [hget_c]
        exact hns_eq k hk_lo hlt_h u hu
    · -- Loop exit: `h = h_top + 1`!
      simp only [hle, ↓reduceIte]
      have hh_eq : h.val = h_top.val + 1 := by scalar_tac
      apply wp_ok
      refine ⟨hns_l, fun k hk_lo hk_hi u hu => hns_eq k hk_lo (by omega) u hu⟩
  · dsimp only
    refine ⟨by omega, by omega, hlen, fun k hk_lo hk_hi u hu => ?_⟩
    have hkeq : k = p_cut.val := by omega
    subst hkeq; exact hfront u hu

theorem host_top_cache_frontier_len_spec {skTree p : List UInt8} {top_layer h_top : Nat}
    (tc : BlincsHost.blincs.one_time.TopCache)
    (htc : TopCacheValid skTree p top_layer h_top tc) :
    BlincsHost.blincs.one_time.TopCache.frontier_len tc ⦃ nf =>
      nf.val = 2 ^ (h_top - tc.p_cut.val) ⦄ := by
  unfold BlincsHost.blincs.one_time.TopCache.frontier_len
  step as ⟨nf, hnf⟩
  rw [hnf]; simp [Slice.len, htc.nodes_len]

theorem host_top_cache_p_cut_spec (tc : BlincsHost.blincs.one_time.TopCache) :
    BlincsHost.blincs.one_time.TopCache.impl.p_cut tc ⦃ r => r = tc.p_cut ⦄ := by
  unfold BlincsHost.blincs.one_time.TopCache.impl.p_cut
  exact wp_ok _ _ rfl

theorem host_top_cache_frontier_spec {skTree p : List UInt8} {top_layer h_top : Nat}
    (tc : BlincsHost.blincs.one_time.TopCache)
    (htc : TopCacheValid skTree p top_layer h_top tc)
    (sub_idx : Std.Usize) (hsub : sub_idx.val < 2 ^ (h_top - tc.p_cut.val)) :
    BlincsHost.blincs.one_time.TopCache.frontier tc sub_idx ⦃ a =>
      bytesToList a = htNodeSpec skTree p top_layer 0 h_top tc.p_cut.val sub_idx.val ⦄ := by
  have hmax := host_usize_max_ge
  have hnf14 : 2 ^ (h_top - tc.p_cut.val) ≤ 2 ^ 14 :=
    Nat.pow_le_pow_right (by omega : 0 < 2) htc.cache_h_le
  unfold BlincsHost.blincs.one_time.TopCache.frontier
  step with host_top_cache_frontier_len_spec tc htc as ⟨nf, hnf⟩
  step as ⟨i1, hi1⟩
  have hi1_lt : i1.val < tc.nodes.val.length := by rw [htc.nodes_len]; omega
  step as ⟨a, ha⟩
  rw [ha]; simpa [hi1, hnf] using htc.node_eq tc.p_cut.val (le_refl _) htc.p_cut_le sub_idx.val hsub

/-! ### 5. `TopCache::{write_upper_auth_path, export_frontier, from_frontier_bytes}` and `compute_frontier_slice` -/

/-- Exact specification of `one_time.TopCache.write_upper_auth_path`: writes the
    `h_top - tc.p_cut` upper authentication-path sibling nodes for subtree `start_idx` into
    `upper_auth_out[0 .. (h_top - p_cut) * 16]`, checking `slot = 1` at loop termination. -/
theorem host_top_cache_write_upper_auth_path_spec {skTree p : List UInt8} {top_layer h_top : Nat}
    (tc : BlincsHost.blincs.one_time.TopCache)
    (htc : TopCacheValid skTree p top_layer h_top tc)
    (start_idx : Std.Usize) (upper_auth_out : Slice Std.U8)
    (hstart : start_idx.val < 2 ^ (h_top - tc.p_cut.val))
    (hlen : upper_auth_out.val.length = (h_top - tc.p_cut.val) * 16) :
    BlincsHost.blincs.one_time.TopCache.write_upper_auth_path tc start_idx upper_auth_out ⦃ out =>
      out.val.length = (h_top - tc.p_cut.val) * 16 ∧
      ∀ k (_hk : k < h_top - tc.p_cut.val),
        ((sliceToList out).drop (k * 16)).take 16 =
          htNodeSpec skTree p top_layer 0 h_top (tc.p_cut.val + k)
            ((start_idx.val / 2 ^ k) ^^^ 1) ⦄ := by
  have hmax := host_usize_max_ge
  have hbits := host_usize_numBits_ge32
  have hnf14 : 2 ^ (h_top - tc.p_cut.val) ≤ 2 ^ 14 :=
    Nat.pow_le_pow_right (by omega : 0 < 2) htc.cache_h_le
  unfold BlincsHost.blincs.one_time.TopCache.write_upper_auth_path
  step with host_top_cache_frontier_len_spec tc htc as ⟨nf, hnf⟩
  step as ⟨slot0, hslot0⟩
  have hloop :
      BlincsHost.blincs.one_time.TopCache.write_upper_auth_path_loop tc upper_auth_out slot0 0#usize ⦃ res =>
        res.1.val.length = (h_top - tc.p_cut.val) * 16 ∧
        res.2 = 1#usize ∧
        ∀ k (_hk : k < h_top - tc.p_cut.val),
          ((sliceToList res.1).drop (k * 16)).take 16 =
            htNodeSpec skTree p top_layer 0 h_top (tc.p_cut.val + k)
              ((start_idx.val / 2 ^ k) ^^^ 1) ⦄ := by
    unfold BlincsHost.blincs.one_time.TopCache.write_upper_auth_path_loop
    apply loop.spec
      (measure := fun st => (h_top - tc.p_cut.val) * 16 - st.2.2.val)
      (inv := fun st =>
        let buf := st.1
        let slot := st.2.1
        let off := st.2.2
        ∃ (k : Nat) (_hk_le : k ≤ h_top - tc.p_cut.val),
        off.val = k * 16 ∧
        buf.val.length = (h_top - tc.p_cut.val) * 16 ∧
        slot.val = 2 ^ (h_top - (tc.p_cut.val + k)) + start_idx.val / 2 ^ k ∧
        ∀ j (_hj : j < k),
          ((sliceToList buf).drop (j * 16)).take 16 =
            htNodeSpec skTree p top_layer 0 h_top (tc.p_cut.val + j)
              ((start_idx.val / 2 ^ j) ^^^ 1))
    · rintro ⟨buf, slot, off⟩ ⟨k, hk_le, hoff_eq, hbuf_l, hslot_eq, hprev⟩
      dsimp only at hoff_eq hbuf_l hslot_eq hprev
      have hch := htc.cache_h_le
      unfold BlincsHost.blincs.one_time.TopCache.write_upper_auth_path_loop.body
      dsimp only
      unfold BlincsHost.blincs.blincs_verify.shape.N _root_.blincs_verify.shape.N
      simp only [bind_ok]
      step as ⟨i1, hi1⟩
      by_cases hle : i1 ≤ Slice.len buf
      · simp only [hle, ↓reduceIte]
        have hk_lt : k < h_top - tc.p_cut.val := by
          have : i1.val ≤ buf.val.length := by simpa [Slice.len] using hle
          omega
        step as ⟨i3, hi3⟩
        step with core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
          { start := off, «end» := i3 } buf (by simp; omega)
          as ⟨s, iback, _hs_eq, hs_len, hiback⟩
        simp only [Std.lift, bind_ok]
        have hxor_slot : (slot ^^^ 1#usize).val =
            2 ^ (h_top - (tc.p_cut.val + k)) + ((start_idx.val / 2 ^ k) ^^^ 1) := by
          have hpow2 := two_pow_eq_two_mul (n := h_top - (tc.p_cut.val + k)) (by omega)
          have hev : (2 ^ (h_top - (tc.p_cut.val + k))) % 2 = 0 := by rw [hpow2]; omega
          rw [UScalar.val_xor, show (1#usize).val = 1 from rfl, hslot_eq]
          by_cases hp : (start_idx.val / 2 ^ k) % 2 = 0
          · rw [nat_xor_one_even _ (by omega), nat_xor_one_even _ hp]; omega
          · have ho : (start_idx.val / 2 ^ k) % 2 = 1 := by omega
            have hpos_m : 1 ≤ start_idx.val / 2 ^ k :=
              Nat.pos_of_ne_zero (fun h0 => by rw [h0] at ho; exact Nat.zero_ne_one ho)
            rw [nat_xor_one_odd _ (by omega), nat_xor_one_odd _ ho]; omega
        have hdiv_lt : start_idx.val / 2 ^ k < 2 ^ (h_top - (tc.p_cut.val + k)) := by
          rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))]
          rw [← Nat.pow_add, show h_top - (tc.p_cut.val + k) + k = h_top - tc.p_cut.val by omega]
          exact hstart
        have hxor_lt : (start_idx.val / 2 ^ k) ^^^ 1 < 2 ^ (h_top - (tc.p_cut.val + k)) :=
          xor_one_lt_pow (by omega) hdiv_lt
        have hpow_le_nf : 2 ^ (h_top - (tc.p_cut.val + k)) ≤ 2 ^ (h_top - tc.p_cut.val) :=
          Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
        have hidx_lt : (slot ^^^ 1#usize).val < tc.nodes.val.length := by
          rw [htc.nodes_len, hxor_slot]; omega
        step as ⟨a, ha⟩
        step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s (Array.to_slice a)
          (by have h1 : s.length = 16 := by rw [hs_len]; omega
              have h2 : (Array.to_slice a).length = 16 := by simp [Array.to_slice, Slice.length]
              omega) as ⟨s2, hs2_eq⟩
        have h1_lt_bits : (1#i32).val.toNat < System.Platform.numBits := by
          have : (1#i32).val = 1 := rfl; rw [this]; omega
        step as ⟨slot1, hslot1⟩
        step as ⟨off1, hoff1⟩
        have hbuf1_l : (iback s2).val.length = (h_top - tc.p_cut.val) * 16 := by
          simp [hiback s2, hbuf_l]
        have htake := slice_take16_of_setSlice16 buf (iback s2) a off.val
          (by omega) (by rw [hiback s2, hs2_eq]; simp [Slice.setSlice!, Array.to_slice])
        have hslot1_eq : slot1.val =
            2 ^ (h_top - (tc.p_cut.val + (k + 1))) + start_idx.val / 2 ^ (k + 1) := by
          have hpow2 : 2 ^ (h_top - (tc.p_cut.val + k)) = 2 * 2 ^ (h_top - (tc.p_cut.val + (k + 1))) := by
            have h1 := two_pow_eq_two_mul (n := h_top - (tc.p_cut.val + k)) (by omega)
            rwa [show h_top - (tc.p_cut.val + k) - 1 = h_top - (tc.p_cut.val + (k + 1)) by omega] at h1
          rw [hslot1, Nat.shiftRight_eq_div_pow, show (2 ^ 1 : Nat) = 2 from rfl, hslot_eq, hpow2]
          rw [Nat.mul_add_div (by decide : 0 < 2), Nat.div_div_eq_div_mul, ← Nat.pow_succ]
        refine ⟨⟨k + 1, by omega, by omega, hbuf1_l, hslot1_eq, ?_⟩,
          by change (h_top - tc.p_cut.val) * 16 - off1.val < (h_top - tc.p_cut.val) * 16 - off.val; omega⟩
        intro j hj
        by_cases hjk : j = k
        · subst hjk
          rw [← hoff_eq, htake.2.1, ha]
          simpa [hxor_slot] using htc.node_eq (tc.p_cut.val + j) (by omega) (by omega)
            ((start_idx.val / 2 ^ j) ^^^ 1) hxor_lt
        · rw [htake.2.2 (j * 16) (by omega) (Or.inl (by omega))]
          exact hprev j (by omega)
      · simp only [hle, ↓reduceIte]
        have hk_eq : k = h_top - tc.p_cut.val := by
          have : ¬ (i1.val ≤ buf.val.length) := fun h => hle (by simpa [Slice.len] using h)
          omega
        have hslot_one : slot = 1#usize := by
          apply UScalar.eq_of_val_eq
          have hdiv0 : start_idx.val / 2 ^ k = 0 := Nat.div_eq_of_lt (by rw [hk_eq]; exact hstart)
          rw [hslot_eq, hdiv0, show h_top - (tc.p_cut.val + k) = 0 by omega]; rfl
        apply wp_ok
        exact ⟨hbuf_l, hslot_one, fun j hj => hprev j (by omega)⟩
    · dsimp only
      refine ⟨0, Nat.zero_le _, by simp, hlen, by simp [hslot0, hnf], fun _ hj => by omega⟩
  step with hloop as ⟨out, slot1, hout_l, hslot1, hout_elem⟩
  simp only [massert, hslot1, ↓reduceIte, bind_ok]
  exact wp_ok _ _ ⟨hout_l, hout_elem⟩

private theorem slice_from_val {T : Type _} (l : List T) (hl : l.length ≤ Usize.max) :
    (Slice.from l hl).val = l := by
  have hln : ∀ (xs : List T), (Data.ListN.ListN.fromList xs).toList = xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons a t ih => simp [Data.ListN.ListN.fromList, Data.ListN.ListN.toList, ih]
  simp only [Slice.from, Slice.val]
  exact hln l

/-- Exact specification of `one_time.TopCache.export_frontier`: returns the flat
    `2^(h_top - p_cut) * 16`-byte frontier slice matching `htNodeSpec ... p_cut u`
    for every `u < 2^(h_top - p_cut)`. -/
theorem host_top_cache_export_frontier_spec {skTree p : List UInt8} {top_layer h_top : Nat}
    (tc : BlincsHost.blincs.one_time.TopCache)
    (htc : TopCacheValid skTree p top_layer h_top tc) :
    BlincsHost.blincs.one_time.TopCache.export_frontier tc ⦃ out =>
      out.val.length = 2 ^ (h_top - tc.p_cut.val) * 16 ∧
      ∀ u (_hu : u < 2 ^ (h_top - tc.p_cut.val)),
        ((sliceToList out).drop (u * 16)).take 16 =
          htNodeSpec skTree p top_layer 0 h_top tc.p_cut.val u ⦄ := by
  have hmax := host_usize_max_ge
  have hnf14 : 2 ^ (h_top - tc.p_cut.val) ≤ 2 ^ 14 :=
    Nat.pow_le_pow_right (by omega : 0 < 2) htc.cache_h_le
  unfold BlincsHost.blincs.one_time.TopCache.export_frontier
  step with host_top_cache_frontier_len_spec tc htc as ⟨nf, hnf⟩
  step with core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec { start := nf } tc.nodes
    (by simp [Slice.length, htc.nodes_len]; omega) as ⟨s, hs_eq, hs_len⟩
  have hs_l : s.val.length = 2 ^ (h_top - tc.p_cut.val) := by
    have : s.val.length = tc.nodes.val.length - nf.val := by simpa [Slice.length] using hs_len
    rw [htc.nodes_len, hnf] at this; omega
  step with host_as_flattened16_spec s (by omega) as ⟨s1, hs1⟩
  step as ⟨v, hv⟩
  unfold BlincsHost.blincs.alloc.vec.Vec.into_boxed_slice
  apply wp_ok
  have hout_val : (Slice.from v.val v.property).val = s.val.flatMap Array.val := by
    have hv_val : v.val = s1.val := by rw [hv]; rfl
    rw [slice_from_val, hv_val, hs1]
  have hout_l : (Slice.from v.val v.property).val.length = 2 ^ (h_top - tc.p_cut.val) * 16 := by
    rw [hout_val, flatMap_arr_len, hs_l]; rfl
  refine ⟨hout_l, fun u hu => ?_⟩
  have hflat : ((sliceToList (Slice.from v.val v.property)).drop (u * 16)).take 16 =
      bytesToList (s.val[u]'(by omega)) := by
    unfold sliceToList bytesToList
    rw [hout_val]
    have hfl_l : (s.val.flatMap Array.val).length = s.val.length * 16 := by
      rw [flatMap_arr_len]; rfl
    apply List.ext_getElem
    · simp [List.length_take, List.length_drop, hfl_l, hs_l]; omega
    · intro j hj1 hj2
      have hj16 : j < 16 := by simp [Array.property] at hj2; exact hj2
      simp only [List.getElem_take, List.getElem_drop, List.getElem_map]
      congr 1
      have hfg := flatMap_arr16_getElem s.val (u * 16 + j) (by rw [hfl_l]; omega)
      have hd : (u * 16 + j) / 16 = u := by omega
      have hm : (u * 16 + j) % 16 = j := by omega
      simpa [hd, hm] using hfg
  have hget_s : s.val[u]'(by omega) = tc.nodes.val[2 ^ (h_top - tc.p_cut.val) + u]'(by rw [htc.nodes_len]; omega) := by
    simp only [hs_eq, List.getElem_drop, hnf]
  rw [hflat, hget_s]
  exact htc.node_eq tc.p_cut.val (le_refl _) htc.p_cut_le u hu

private theorem host_as_flattened_mut16_spec (src : Slice (Array Std.U8 16#usize))
    (hbound : src.val.length * 16 ≤ Usize.max) :
    BlincsHost.blincs.core.slice.SliceArray.as_flattened_mut src ⦃ p =>
      p.1.val.length = src.val.length * 16 ∧
      ∀ flat' : Slice Std.U8, flat'.val.length = src.val.length * 16 →
        ∃ (_ : (p.2 flat').val.length = src.val.length),
        ∀ k (hk : k < src.val.length),
          ((p.2 flat').val[k]'(by omega)).val = (flat'.val.drop (k * 16)).take 16 ⦄ := by
  have hfl_len : (src.val.flatMap Array.val).length = src.val.length * 16 := by
    rw [flatMap_arr_len]; rfl
  unfold BlincsHost.blincs.core.slice.SliceArray.as_flattened_mut
    _root_.blincs.core.slice.SliceArray.as_flattened_mut
  have hle : (src.val.flatMap Array.val).length ≤ Usize.max := by omega
  simp only [hle, ↓reduceDIte]; apply wp_ok
  refine ⟨by rw [Slice.from_val]; exact hfl_len, fun flat' hfl' => ?_⟩
  have h16 : 0 < (16#usize).val := by decide
  simp only [h16, ↓reduceDIte, Slice.from_val]
  have hcl := (BlincsVerifyCoreHelpers.chunkListAux_lengths 16#usize h16 flat'.val).1
  have h16v : (16#usize).val = 16 := rfl
  have hcl_m : (BlincsVerifyCoreHelpers.chunkListAux 16#usize h16 flat'.val).1.length = src.val.length := by
    rw [hcl, hfl', h16v]; omega
  refine ⟨hcl_m, fun k hk => ?_⟩
  have hg := BlincsVerifyCoreHelpers.chunkListAux_fst_getElem 16#usize h16 flat'.val k (by omega)
  simpa [h16v] using hg

/-- Exact specification of `one_time.TopCache.from_frontier_bytes`:
    1. **Fail-closed on length mismatch:** if `cache_bytes.length ≠ 2^(h_top - p_cut) * 16`, returns `Err ()`.
    2. **Soundness & completeness on canonical frontier:** if `cache_bytes.length = 2^(h_top - p_cut) * 16`
       and every 16-byte chunk `u` equals `htNodeSpec skTree p (d-1) 0 h_top p_cut u`, then:
       - returns `Ok tc` with `TopCacheValid skTree p (d-1) 0 h_top tc` and `tc.p_cut = p_cut`
         **if and only if** `bytesToList verifying_key = vkCommit24 p (htNodeSpec skTree p (d-1) 0 h_top h_top 0) shape.raw`!
       - returns `Err ()` otherwise (fail-closed VK check via `ct_eq_24`). -/
theorem host_top_cache_from_frontier_bytes_spec [host : Blake3CoreHost] (hCore : Blake3CoreHostSound)
    (sk : BlincsHost.blincs.params.SecretKey) (hshape : ShapeValid sk.shape)
    (verifying_key : Array Std.U8 24#usize) (cache_bytes : Slice Std.U8) :
    let top_layer := sk.shape.d.val - 1
    let h_top := (shapeToSpec sk.shape).heights.getD top_layer 0
    let p_cut_nat := if h_top > 6 then h_top - min (h_top - 6) 14 else h_top
    let n_front := 2 ^ (h_top - p_cut_nat)
    BlincsHost.blincs.one_time.TopCache.from_frontier_bytes sk verifying_key cache_bytes ⦃ res =>
      (cache_bytes.val.length ≠ n_front * 16 → res = core.result.Result.Err ()) ∧
      (cache_bytes.val.length = n_front * 16 →
        (∀ u (_hu : u < n_front),
          ((sliceToList cache_bytes).drop (u * 16)).take 16 =
            htNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) top_layer 0 h_top p_cut_nat u) →
        if bytesToList verifying_key =
            vkCommit24 (bytesToList sk.p)
              (htNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) top_layer 0 h_top h_top 0)
              (bytesToList sk.shape.raw)
        then ∃ tc, res = core.result.Result.Ok tc ∧ tc.p_cut.val = p_cut_nat ∧
          TopCacheValid (bytesToList sk.sk_tree) (bytesToList sk.p) top_layer h_top tc
        else res = core.result.Result.Err ()) ⦄ := by
  intro top_layer h_top p_cut_nat n_front
  have hmax := host_usize_max_ge
  have hbits := host_usize_numBits_ge32
  have ⟨hd1, hd4, _, _, hslots, _⟩ := hshape
  have hht_bounds : 1 ≤ h_top ∧ h_top ≤ 40 := by
    have htl_lt4 : top_layer < 4 := by omega
    have hslot := hslots top_layer htl_lt4
    have htl_lt : top_layer < sk.shape.d.val := by omega
    simp only [htl_lt, ↓reduceIte] at hslot
    have hget : h_top = (sk.shape.heights.val[top_layer]'(by rw [sk.shape.heights.property]; exact htl_lt4)).val := by
      unfold h_top shapeToSpec
      rw [List.getD_eq_getElem _ _ (by simp [sk.shape.heights.property]; exact htl_lt4), List.getElem_map]
    omega
  have hV := rust_servil_verify_backend_sound hCore.sign.verify
  unfold BlincsHost.blincs.one_time.TopCache.from_frontier_bytes
    BlincsHost.blincs.params.SecretKey.impl.shape
  simp only [bind_ok]
  step with rust_shape_layers_spec sk.shape hshape as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  simp only [Std.lift, bind_ok]
  have htl8 : (UScalar.cast .U8 i1).val = top_layer := by
    rw [UScalar.cast_val_eq]; have : UScalarTy.U8.numBits = 8 := rfl; rw [this, Nat.mod_eq_of_lt (by omega)]; omega
  have htl_us : (UScalar.cast .Usize (UScalar.cast .U8 i1)).val = top_layer := by
    rw [UScalar.cast_val_eq, htl8]
    have hsz : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by omega : 0 < 2) hbits
    exact Nat.mod_eq_of_lt (by omega)
  step with rust_shape_height_spec sk.shape hshape (UScalar.cast .Usize (UScalar.cast .U8 i1)) (by omega)
    as ⟨i3, hi3⟩
  rw [htl_us] at hi3
  have hht_us : (UScalar.cast .Usize i3).val = h_top := by
    rw [UScalar.cast_val_eq, hi3]
    have hsz : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by omega : 0 < 2) hbits
    exact Nat.mod_eq_of_lt (by omega)
  step with host_cache_p_cut_spec (UScalar.cast .Usize i3) (by omega) (by omega)
    as ⟨p_cut, hpc_pos, hpc_le, hch_le, hpc_eq⟩
  rw [hht_us] at hpc_le hch_le hpc_eq
  step as ⟨i4, hi4⟩
  have hi4_lt_bits : i4.val < System.Platform.numBits := by omega
  step as ⟨n_frontier, hnf⟩
  have hnf_val : n_frontier.val = n_front := by
    have hsz : 2 ^ 32 ≤ Usize.size := by
      have := Nat.pow_le_pow_right (by omega : 0 < 2) hbits
      simpa [Usize.size, Usize.numBits] using this
    have hle14 : 2 ^ (h_top - p_cut.val) ≤ 2 ^ 14 := Nat.pow_le_pow_right (by omega : 0 < 2) hch_le
    rw [hnf, hi4, hht_us, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (by omega)]
    exact congrArg (fun x => 2 ^ (h_top - x)) hpc_eq
  have hnf14 : n_front ≤ 2 ^ 14 := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
  unfold _root_.blincs_verify.shape.N
  step as ⟨i7, hi7⟩
  by_cases hne : (Slice.len cache_bytes != i7) = true
  · simp only [hne, ↓reduceIte]
    apply wp_ok
    have hlen_ne : cache_bytes.val.length ≠ n_front * 16 := by
      intro heq
      have heq_u : Slice.len cache_bytes = i7 := by
        apply UScalar.eq_of_val_eq
        rw [hi7, hnf_val]; simpa [Slice.len] using heq
      rw [heq_u] at hne; simp at hne
    exact ⟨fun _ => rfl, fun h => False.elim (hlen_ne h)⟩
  · have hnef : (Slice.len cache_bytes != i7) = false := Bool.eq_false_iff.mpr hne
    simp only [hnef, Bool.false_eq_true, ↓reduceIte]
    have hlen_eq : cache_bytes.val.length = n_front * 16 := by
      have heq : Slice.len cache_bytes = i7 := by simpa [bne] using hnef
      have hv : (Slice.len cache_bytes).val = i7.val := congrArg UScalar.val heq
      simpa [Slice.len, hi7, hnf_val] using hv
    step as ⟨i8, hi8⟩
    step as ⟨v, hv_eq⟩
    · have hlc : ∀ (xs : List Std.U8),
          List.mapM_with_length (liftFun1 core.clone.impls.CloneU8.clone) xs = ok ⟨xs, rfl⟩ := by
        intro xs; induction xs with
        | nil => rfl
        | cons a t ih =>
          simp [List.mapM_with_length, liftFun1, core.clone.impls.CloneU8.clone, ih, Bind.bind, Pure.pure]
      simp [core.array.CloneArray.clone, Array.clone, List.clone, hlc]
      decide
    unfold BlincsHost.blincs.alloc.vec.Vec.into_boxed_slice
    simp only [bind_ok]
    have hnodes_l : (Slice.from v.val v.property).val.length = 2 * n_front := by
      rw [slice_from_val, hv_eq, List.length_replicate]; omega
    step with core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec
      { start := n_frontier } (Slice.from v.val v.property) (by dsimp only; rw [Slice.length, hnodes_l]; omega)
      as ⟨s, iback, _hs_eq, hs_len, hiback⟩
    have hs_l : s.val.length = n_front := by
      have : s.val.length = (Slice.from v.val v.property).val.length - n_frontier.val := by
        simpa [Slice.length] using hs_len
      omega
    step with host_as_flattened_mut16_spec s (by omega) as ⟨s1, fback, hs1_l, hfback⟩
    step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s1 cache_bytes
      (by simp [Slice.length, hs1_l, hlen_eq, hs_l]) as ⟨s2, hs2_eq⟩
    have hfb := hfback s2 (by rw [hs2_eq]; omega)
    have hnf_pc : 2 ^ (h_top - p_cut.val) = n_front :=
      congrArg (fun x => 2 ^ (h_top - x)) hpc_eq
    have hnodes1_l : (iback (fback s2)).val.length = 2 * 2 ^ (h_top - p_cut.val) := by
      rw [hiback (fback s2), List.length_setSlice!, hnodes_l, hnf_pc]
    by_cases hvalid_front :
        ∀ u (_hu : u < n_front),
          ((sliceToList cache_bytes).drop (u * 16)).take 16 =
            htNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) top_layer 0 h_top p_cut_nat u
    · -- Canonical frontier: run `reduce_top_cache_upper` + `compute_vk_with` + `ct_eq_24`!
      have hfront_loaded : ∀ u (_hu : u < 2 ^ (h_top - p_cut.val)),
          bytesToList ((iback (fback s2)).val[2 ^ (h_top - p_cut.val) + u]'(by rw [hnodes1_l]; omega)) =
            htNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) (UScalar.cast .U8 i1).val 0
              (UScalar.cast .Usize i3).val p_cut.val u := by
        intro u hu
        have hu_nf : u < n_front := by rwa [hpc_eq] at hu
        have hget : (iback (fback s2)).val[2 ^ (h_top - p_cut.val) + u]'(by rw [hnodes1_l]; omega) =
            (fback s2).val[u]'(by rw [hfb.1, hs_l]; exact hu_nf) := by
          have ha : (iback (fback s2)).val[2 ^ (h_top - p_cut.val) + u]'(by rw [hnodes1_l]; omega) =
              ((Slice.from v.val v.property).val.setSlice! n_frontier.val (fback s2).val)[n_frontier.val + u]'(by
                rw [List.length_setSlice!, hnodes_l]; omega) := by
            simp [hiback (fback s2), hnf_val, hnf_pc]
          rw [ha]
          have hmid := List.getElem_setSlice!_middle (Slice.from v.val v.property).val (fback s2).val
            n_frontier.val (n_frontier.val + u) ⟨by omega, by rw [hfb.1, hs_l, hnf_val]; omega, by rw [hnodes_l]; omega⟩
          simpa [Nat.add_sub_cancel_left] using hmid
        rw [hget, htl8, hht_us, hpc_eq]
        have helem := hfb.2 u (by rw [hs_l]; exact hu_nf)
        have hcb_eq : bytesToList ((fback s2).val[u]'(by rw [hfb.1, hs_l]; exact hu_nf)) =
            ((sliceToList cache_bytes).drop (u * 16)).take 16 := by
          unfold bytesToList sliceToList
          rw [helem, hs2_eq, List.map_take, List.map_drop]
        rw [hcb_eq]
        exact hvalid_front u hu_nf
      step with host_reduce_top_cache_upper_spec hCore sk (UScalar.cast .U8 i1) (UScalar.cast .Usize i3) p_cut
        (iback (fback s2)) (by rw [htl8]; omega) (by rw [hht_us]; omega) (by rw [hht_us]; omega)
        hpc_pos (by rw [hht_us]; exact hpc_le) (by rw [hht_us]; exact hch_le)
        (by rw [hnodes1_l, hht_us]) (by simpa [hht_us] using hfront_loaded)
        as ⟨nodes2, hnodes2_l_raw, hnodes2_eq⟩
      have hnodes2_l : nodes2.val.length = 2 * 2 ^ (h_top - p_cut.val) := by rwa [hht_us] at hnodes2_l_raw
      unfold BlincsHost.blincs.params.SecretKey.public_seed
      simp only [bind_ok]
      have h1_lt : (1#usize).val < nodes2.val.length := by
        have : 1 ≤ 2 ^ (h_top - p_cut.val) := Nat.one_le_two_pow
        have : (1#usize).val = 1 := rfl
        omega
      step as ⟨root_node, hroot_eq⟩
      unfold BlincsHost.blincs.blincs_verify.shape.Shape.to_bytes _root_.blincs_verify.shape.Shape.to_bytes
      simp only [bind_ok]
      have hvk_step :
          BlincsHost.blincs.blincs_verify.verified_path.compute_vk_with
            BlincsHost.blincs.blincs_verify.backend.Blake3ServilBackend.Insts.Blincs_verifyBackendVerifyBackend
            sk.p root_node sk.shape.raw ⦃ dvk =>
            bytesToList dvk = vkCommit24 (bytesToList sk.p) (bytesToList root_node) (bytesToList sk.shape.raw) ⦄ := by
        unfold BlincsHost.blincs.blincs_verify.verified_path.compute_vk_with
          BlincsHost.blincs.toVerifyBackend _root_.blincs_verify.verified_path.compute_vk_with
        exact hV.vk_commit_24_spec sk.p root_node sk.shape.raw
      step with hvk_step as ⟨derived_vk, hdvk⟩
      step with hV.ct_eq_24_spec derived_vk verifying_key as ⟨b, hb⟩
      have hroot_spec : bytesToList root_node =
          htNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) top_layer 0 h_top h_top 0 := by
        rw [hroot_eq]
        have h1 := hnodes2_eq h_top hpc_le (by rw [hht_us]) 0 (by rw [hht_us]; simp)
        simpa [htl8, hht_us] using h1
      rw [hroot_spec] at hdvk
      by_cases hvk_eq : bytesToList verifying_key =
          vkCommit24 (bytesToList sk.p)
            (htNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) top_layer 0 h_top h_top 0)
            (bytesToList sk.shape.raw)
      · have hb_t : b = true := by rw [hb, hdvk, hvk_eq]; simp
        simp only [hb_t, ↓reduceIte]
        apply wp_ok
        refine ⟨fun h => False.elim (h hlen_eq), fun _ _ => ?_⟩
        simp only [hvk_eq, ↓reduceIte]
        refine ⟨{ p_cut := p_cut, nodes := nodes2 }, rfl, hpc_eq, ?_⟩
        refine ⟨hpc_pos, hpc_le, hch_le, hnodes2_l, ?_⟩
        intro h hh_lo hh_hi u hu
        have h1 := hnodes2_eq h hh_lo (by rw [hht_us]; exact hh_hi) u (by rw [hht_us]; exact hu)
        simpa [htl8, hht_us] using h1
      · have hb_f : b = false := by
          rw [hb, hdvk]; exact beq_false_of_ne (fun heq => hvk_eq heq.symm)
        simp only [hb_f, Bool.false_eq_true, ↓reduceIte]
        apply wp_ok
        refine ⟨fun h => False.elim (h hlen_eq), fun _ _ => ?_⟩
        simp only [hvk_eq, ↓reduceIte]
    · -- Non-canonical frontier: `from_frontier_bytes` still terminates cleanly (never panics!)
      -- and the vacuous implication `hvalid_front → ...` holds trivially!
      -- Step through `reduce_top_cache_upper` termination only? Even simpler:
      -- notice the theorem statement is an implication `hvalid_front → ...`, so we only need
      -- termination of `reduce_top_cache_upper` on arbitrary `nodes`!
      -- Wait: let's prove termination directly for ANY `nodes` of length `2 * 2^(h_top - p_cut)`!
      have hterm :
          BlincsHost.blincs.one_time.reduce_top_cache_upper sk (UScalar.cast .U8 i1) (UScalar.cast .Usize i3) p_cut
            (iback (fback s2)) ⦃ nodes2 => nodes2.val.length = 2 * 2 ^ (h_top - p_cut.val) ⦄ := by
        unfold BlincsHost.blincs.one_time.reduce_top_cache_upper
        step with host_pub_bulk_spec hCore sk as ⟨pub_bulk, hpb⟩
        step with host_pub_on_core_spec hCore sk as ⟨pub_oc, hpoc⟩
        step as ⟨h0, hh0⟩
        unfold BlincsHost.blincs.one_time.reduce_top_cache_upper_loop
        apply loop.spec (measure := fun st => h_top + 1 - st.2.val)
          (inv := fun st =>
            p_cut.val + 1 ≤ st.2.val ∧ st.2.val ≤ h_top + 1 ∧
            st.1.val.length = 2 * 2 ^ (h_top - p_cut.val))
        · rintro ⟨ns, h⟩ ⟨hh_lo, hh_hi, hns_l⟩
          dsimp only at hh_lo hh_hi hns_l
          unfold BlincsHost.blincs.one_time.reduce_top_cache_upper_loop.body
          by_cases hle : h ≤ UScalar.cast .Usize i3
          · simp only [hle, ↓reduceIte]
            have hh_le : h.val ≤ h_top := by rw [← hht_us]; scalar_tac
            step as ⟨ish, hish⟩
            have hish_lt_bits : ish.val < System.Platform.numBits := by omega
            step as ⟨np, hnp⟩
            have hnp_val : np.val = 2 ^ (h_top - h.val) := by
              have hsz : 2 ^ 32 ≤ Usize.size := by
                have := Nat.pow_le_pow_right (by omega : 0 < 2) hbits
                simpa [Usize.size, Usize.numBits] using this
              have hle14 : 2 ^ (h_top - h.val) ≤ 2 ^ 14 :=
                Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
              rw [hnp, hish, hht_us, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (by omega)]
            have h2np_le_nf : 2 * np.val ≤ 2 ^ (h_top - p_cut.val) := by
              rw [hnp_val, ← Nat.pow_succ']
              exact Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
            have hnf14' : 2 ^ (h_top - p_cut.val) ≤ 2 ^ 14 :=
              Nat.pow_le_pow_right (by omega : 0 < 2) hch_le
            step as ⟨child_start, hcs⟩
            step as ⟨parents, children, split_back, hp_len, hc_len, _hp_eq, _hc_eq, hsb⟩
            have hp_l : parents.val.length = 2 * np.val := by simpa [Slice.length, hcs] using hp_len
            have hc_l : children.val.length = ns.val.length - 2 * np.val := by
              simpa [Slice.length, hcs] using hc_len
            step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := child_start }
              children (by simp [Slice.length]; omega) as ⟨s0, _hs0_eq, hs0_len⟩
            have hs0_l : s0.val.length = 2 * np.val := by simpa [Slice.length, hcs] using hs0_len
            step with host_as_flattened16_spec s0 (by omega) as ⟨s1', hs1'⟩
            step with host_as_chunks32_flat_spec s0 s1' np.val hs1' hs0_l as ⟨pairs, _rem, hpairs_l, _⟩
            let th := if np ≥ 64#usize then pub_bulk else pub_oc
            have hth_spec : hCore.sign.verify.CompSpec th (.keyed (bytesToList sk.p)) := by
              dsimp only [th]; split_ifs <;> assumption
            have hth_step : (if np ≥ 64#usize then ok pub_bulk else ok pub_oc) ⦃ c => c = th ⦄ := by
              dsimp only [th]; split_ifs <;> exact wp_ok _ _ rfl
            refine res_bind hth_step ?_
            intro c hc_c; subst hc_c
            simp only [Std.lift, bind_ok]
            have hht8 : (UScalar.cast .U8 (UScalar.cast .Usize i3)).val = h_top := by
              rw [UScalar.cast_val_eq, hht_us]; have : UScalarTy.U8.numBits = 8 := rfl; rw [this]; omega
            have hh8 : (UScalar.cast .U8 h).val = h.val := by
              rw [UScalar.cast_val_eq]; have : UScalarTy.U8.numBits = 8 := rfl; rw [this]; omega
            have hq_bd : (0#u64).val * 2 ^ (UScalar.cast .U8 (UScalar.cast .Usize i3)).val +
                (2 ^ ((UScalar.cast .U8 (UScalar.cast .Usize i3)).val - (UScalar.cast .U8 h).val) + (0#u64).val) < 2 ^ 46 := by
              rw [hht8, hh8]; simp only [show (0#u64).val = 0 from rfl, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
              have : 2 ^ (h_top - h.val) ≤ 2 ^ 40 := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
              omega
            step with rust_shape_t_ht_node_spec (UScalar.cast .U8 i1) 0#u64
              (UScalar.cast .U8 (UScalar.cast .Usize i3)) (UScalar.cast .U8 h) 0#u64
              (by rw [htl8]; omega) (by rw [hht8]; omega) (by rw [hh8]; omega)
              (by rw [hht8, hh8]; omega) (by rw [hht8, hh8]; simp [show (0#u64).val = 0 from rfl])
              hq_bd as ⟨base_ctr, _, hbase_ctr⟩
            rw [hht8, hh8, htl8] at hbase_ctr
            step as ⟨i4', hi4'⟩
            step with core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
              { start := np, «end» := i4' } parents (by simp; omega)
              as ⟨s2', iback', _hs2'_eq, hs2'_len, hiback'⟩
            have hs2'_l : s2'.val.length = np.val := by simpa [Slice.length, hi4'] using hs2'_len
            have hctr_bd : base_ctr.val + np.val ≤ 2 ^ 64 := by
              rw [hbase_ctr]; unfold tHtNode hi6 lo40; dsimp only; omega
            step with hCore.compressor_compress_many_32_sequential_trunc16_keyed th (bytesToList sk.p)
              pairs base_ctr s2' hth_spec (by omega) (by omega) as ⟨s3', _hs3'_l, _⟩
            step as ⟨h1, hh1⟩
            have hsb_res := hsb (iback' s3') children
              (by simp [hiback' s3', hp_l, Slice.length, hcs]) (by simpa [Slice.length, hcs] using hc_l)
            refine ⟨by omega, by omega, ?_, by change h_top + 1 - h1.val < h_top + 1 - h.val; omega⟩
            rw [hsb_res.1, List.length_append]
            have : (iback' s3').val.length = 2 * np.val := by simp [hiback' s3', hp_l]
            omega
          · simp only [hle, ↓reduceIte]; apply wp_ok; exact hns_l
        · dsimp only; exact ⟨by omega, by omega, hnodes1_l⟩
      step with hterm as ⟨nodes2, hnodes2_l⟩
      unfold BlincsHost.blincs.params.SecretKey.public_seed
      simp only [bind_ok]
      have h1_lt : (1#usize).val < nodes2.val.length := by
        have hpos : 1 ≤ 2 ^ (h_top - p_cut.val) := Nat.one_le_two_pow
        have h1v : (1#usize).val = 1 := rfl
        rw [hnodes2_l]; change 1 < 2 * 2 ^ (h_top - p_cut.val); omega
      step as ⟨root_node, _⟩
      unfold BlincsHost.blincs.blincs_verify.shape.Shape.to_bytes _root_.blincs_verify.shape.Shape.to_bytes
      simp only [bind_ok]
      have hvk_step :
          BlincsHost.blincs.blincs_verify.verified_path.compute_vk_with
            BlincsHost.blincs.blincs_verify.backend.Blake3ServilBackend.Insts.Blincs_verifyBackendVerifyBackend
            sk.p root_node sk.shape.raw ⦃ _ => True ⦄ := by
        unfold BlincsHost.blincs.blincs_verify.verified_path.compute_vk_with
          BlincsHost.blincs.toVerifyBackend _root_.blincs_verify.verified_path.compute_vk_with
        exact res_mono (hV.vk_commit_24_spec sk.p root_node sk.shape.raw) (fun _ _ => trivial)
      step with hvk_step as ⟨derived_vk⟩
      step with hV.ct_eq_24_spec derived_vk verifying_key as ⟨b, _⟩
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        apply wp_ok
        exact ⟨fun h => False.elim (h hlen_eq), fun _ h => False.elim (hvalid_front h)⟩
      · simp only [↓reduceIte]
        apply wp_ok
        exact ⟨fun h => False.elim (h hlen_eq), fun _ h => False.elim (hvalid_front h)⟩

/-- Exact specification of `one_time.compute_frontier_slice`: computes the slice of top-tree
    frontier subtree roots `[start_sub .. start_sub + dst_frontier.length]` at height `p_cut`
    for `ctx.tree = 0`, covering both the fast multi-subtree-per-tile path (`p_cut < 8`) and
    the per-subtree `eval_subtree_host` path (`p_cut ≥ 8`). -/
theorem host_compute_frontier_slice_spec [host : Blake3CoreHost] (hCore : Blake3CoreHostSound)
    (ws : BlincsHost.blincs.params.SigningWorkspace) (hws : WorkspaceValid ws)
    (sk : BlincsHost.blincs.params.SecretKey)
    (ctx : BlincsHost.blincs.one_time.TreeCtx)
    (hctx : TreeCtxValid hCore ctx (bytesToList sk.p))
    (htree0 : ctx.tree = 0#u64)
    (p_cut start_sub : Std.Usize) (dst_frontier : Slice (Array Std.U8 16#usize))
    (hpc_pos : 1 ≤ p_cut.val) (hpc_le : p_cut.val ≤ ctx.full_hl.val)
    (hsub_bd : (start_sub.val + dst_frontier.val.length) * 2 ^ p_cut.val ≤ 2 ^ ctx.full_hl.val)
    (hstart_bd : start_sub.val + dst_frontier.val.length ≤ 2 ^ 14) :
    BlincsHost.blincs.one_time.compute_frontier_slice ws sk ctx p_cut start_sub dst_frontier ⦃ res =>
      ∃ (_hws' : WorkspaceValid res.1) (_hl : res.2.val.length = dst_frontier.val.length),
      ∀ u (_hu : u < dst_frontier.val.length),
        bytesToList (res.2.val[u]'(by omega)) =
          htNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) ctx.layer.val 0
            ctx.full_hl.val p_cut.val (start_sub.val + u) ⦄ := by
  have hmax := host_usize_max_ge
  have hbits := host_usize_numBits_ge32
  have hhl_le := hctx.hl_le
  have htree0_v : ctx.tree.val = 0 := by rw [htree0]; rfl
  have h8 : BlincsHost.blincs.one_time.HOST_WOTS_TILE_H = 8#usize := by
    unfold BlincsHost.blincs.one_time.HOST_WOTS_TILE_H; rfl
  unfold BlincsHost.blincs.one_time.compute_frontier_slice
  rw [h8]
  by_cases hlt8 : p_cut < 8#usize
  · -- Path 1: `p_cut < 8` (pack `subs_per_tile = 256 >>> p_cut` subtrees per 256-leaf tile!)
    simp only [hlt8, ↓reduceIte]
    have hpc_lt8 : p_cut.val < 8 := by scalar_tac
    step with host_wots_tile_eq as ⟨i_tile, hi_tile⟩
    subst hi_tile
    have hpc_lt_bits : p_cut.val < System.Platform.numBits := by omega
    step as ⟨subs_per_tile, hspt⟩
    have hspt_val : subs_per_tile.val = 2 ^ (8 - p_cut.val) := by
      rw [hspt, show (256 : Nat) = 2 ^ 8 from rfl, Nat.shiftRight_eq_div_pow]
      have hsplit : 2 ^ 8 = 2 ^ (8 - p_cut.val) * 2 ^ p_cut.val := by
        rw [← Nat.pow_add, show 8 - p_cut.val + p_cut.val = 8 by omega]
      rw [hsplit, Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]
    have hspt_pos : 1 ≤ subs_per_tile.val := by rw [hspt_val]; exact Nat.one_le_two_pow
    unfold BlincsHost.blincs.one_time.compute_frontier_slice_loop0
    apply loop.spec
      (measure := fun st => dst_frontier.val.length - st.2.2.2.2.val)
      (inv := fun st =>
        let ws1 := st.1
        let dst1 := st.2.1
        let off := st.2.2.2.2
        ∃ (_hws1 : WorkspaceValid ws1) (_hoff_le : off.val ≤ dst_frontier.val.length)
          (_hdst1_l : dst1.val.length = dst_frontier.val.length),
        ∀ u (_hu : u < off.val),
          bytesToList (dst1.val[u]'(by omega)) =
            htNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) ctx.layer.val 0
              ctx.full_hl.val p_cut.val (start_sub.val + u))
    · rintro ⟨ws1, dst1, ew, ea, off⟩ ⟨hws1, hoff_le, hdst1_l, hprev⟩
      dsimp only at hws1 hoff_le hdst1_l hprev
      unfold BlincsHost.blincs.one_time.compute_frontier_slice_loop0.body
      by_cases hoff_lt : off < Slice.len dst1
      · simp only [hoff_lt, ↓reduceIte]
        have hoff_lt_nat : off.val < dst_frontier.val.length := by
          have : off.val < dst1.val.length := by simpa [Slice.len] using hoff_lt
          omega
        step as ⟨rem, hrem⟩
        have hrem_val : rem.val = dst_frontier.val.length - off.val := by
          rw [hrem]; simp [Slice.len, hdst1_l]
        let cl_val := if rem < subs_per_tile then rem else subs_per_tile
        have hcl_step : (if rem < subs_per_tile then ok rem else ok subs_per_tile) ⦃ c => c = cl_val ⦄ := by
          dsimp only [cl_val]; split_ifs <;> exact wp_ok _ _ rfl
        refine res_bind hcl_step ?_
        intro chunk_len hcl_eq; subst hcl_eq
        have hcl_bounds : 1 ≤ cl_val.val ∧ cl_val.val ≤ rem.val ∧ cl_val.val ≤ subs_per_tile.val := by
          dsimp only [cl_val]; split_ifs with h
          · have : rem.val < subs_per_tile.val := by scalar_tac
            omega
          · have : subs_per_tile.val ≤ rem.val := by scalar_tac
            omega
        step as ⟨i2, hi2⟩
        simp only [Std.lift, bind_ok]
        have hcs_val : (UScalar.cast .U64 i2).val = start_sub.val + off.val := by
          rw [UScalar.cast_val_eq, hi2]
          have : 2 ^ 64 = 2 ^ UScalarTy.U64.numBits := rfl
          exact Nat.mod_eq_of_lt (by omega)
        have hnl_le256 : cl_val.val * 2 ^ p_cut.val ≤ 256 := by
          have h1 := Nat.mul_le_mul_right (2 ^ p_cut.val) hcl_bounds.2.2
          rw [hspt_val, ← Nat.pow_add, show 8 - p_cut.val + p_cut.val = 8 by omega] at h1
          exact h1
        step as ⟨n_leaves, hnl⟩
        have hnl_val : n_leaves.val = cl_val.val * 2 ^ p_cut.val := by
          have hsz : 2 ^ 32 ≤ Usize.size := by
            have := Nat.pow_le_pow_right (by omega : 0 < 2) hbits
            simpa [Usize.size, Usize.numBits] using this
          rw [hnl, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
        have hpc_lt64 : p_cut.val < 64 := by omega
        step as ⟨pos_start, hpos⟩
        have hpos_val : pos_start.val = (start_sub.val + off.val) * 2 ^ p_cut.val := by
          have h1 : (start_sub.val + off.val) * 2 ^ p_cut.val < 2 ^ 64 := by
            have ha : (start_sub.val + off.val) * 2 ^ p_cut.val ≤ 2 ^ ctx.full_hl.val :=
              (Nat.mul_le_mul_right _ (by omega)).trans hsub_bd
            have hb : 2 ^ ctx.full_hl.val ≤ 2 ^ 40 := Nat.pow_le_pow_right (by omega : 0 < 2) hhl_le
            omega
          have h64 : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
          rw [hpos, hcs_val, Nat.shiftLeft_eq, h64, Nat.mod_eq_of_lt h1]
        have hpos_le_hl : pos_start.val + n_leaves.val ≤ 2 ^ ctx.full_hl.val := by
          rw [hpos_val, hnl_val, ← Nat.add_mul]
          exact (Nat.mul_le_mul_right _ (by omega)).trans hsub_bd
        have hnl_pos : 1 ≤ n_leaves.val := by
          have : 1 ≤ 2 ^ p_cut.val := Nat.one_le_two_pow; rw [hnl_val]; nlinarith
        have hpos_align : pos_start.val % 2 ^ 40 + n_leaves.val ≤ 2 ^ 40 := by
          have hle40 : 2 ^ ctx.full_hl.val ≤ 2 ^ 40 := Nat.pow_le_pow_right (by omega : 0 < 2) hhl_le
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        refine res_bind (host_gen_wots_leaves_tile_spec hCore ws1 hws1 sk ctx hctx pos_start n_leaves
          false 0#usize (Array.repeat 16#usize 0#u8) (Array.to_slice_mut ew).1
          hnl_pos (by omega)
          (by have : 2 ^ ctx.full_hl.val ≤ 2 ^ 40 := Nat.pow_le_pow_right (by omega : 0 < 2) hhl_le; omega)
          hpos_align (fun hf => Bool.noConfusion hf) (fun hf => Bool.noConfusion hf)) ?_
        rintro ⟨ws2, s1⟩ ⟨hws2, _hs1_l, hws2_leaves, _hw_wr, _hw_nc⟩
        dsimp only at hws2 hws2_leaves
        refine res_bind (UScalar.add_spec (x := off) (y := cl_val)
          (by have : 2 ^ 32 - 1 ≤ UScalar.max UScalarTy.Usize := by
                have := Nat.pow_le_pow_right (by omega : 0 < 2) hbits
                simp only [UScalar.max, UScalarTy.numBits]; omega
              omega)) ?_
        intro i4 hi4
        step with core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
          { start := off, «end» := i4 } dst1 (by simp; omega)
          as ⟨s3, iback, _hs3_eq, hs3_len, hiback⟩
        have hs3_l : s3.val.length = cl_val.val := by
          have : s3.val.length = i4.val - off.val := by simpa [Slice.length] using hs3_len
          omega
        refine res_bind (host_reduce_levels_in_place_spec hCore ws2 hws2 ctx (bytesToList sk.sk_tree)
          (bytesToList sk.p) hctx p_cut (UScalar.cast .U64 i2) false 0#usize (Array.to_slice_mut ea).1 s3
          hpc_pos (by omega) hpc_le (by omega) (by rw [hs3_l]; omega)
          (by rw [hs3_l, hcs_val]; exact (Nat.mul_le_mul_right _ (by omega)).trans hsub_bd)
          (fun hf => Bool.noConfusion hf) (fun hf => Bool.noConfusion hf)
          (fun u hu => by
            rw [hs3_l] at hu
            have h1 := hws2_leaves u (by omega)
            rw [h1, hpos_val, hcs_val, htree0_v]
            simp [htNodeSpec, merkleNode])) ?_
        rintro ⟨ws3, s4, s5⟩ ⟨hws3, _hs4_l, hs5_l, hs5_elem, _ha_wr, _ha_tail, _ha_nc⟩
        dsimp only at hws3 hs5_l hs5_elem
        have hdst2_l : (iback s5).val.length = dst_frontier.val.length := by
          simp [hiback s5, hdst1_l]
        apply wp_ok; dsimp only
        refine ⟨⟨hws3, by omega, hdst2_l, ?_⟩,
          by change dst_frontier.val.length - i4.val < dst_frontier.val.length - off.val; omega⟩
        intro u hu
        have hget_ib : (iback s5).val[u]'(by omega) =
            (dst1.val.setSlice! off.val s5.val)[u]'(by rw [List.length_setSlice!, hdst1_l]; omega) := by
          simp [hiback s5]
        rw [hget_ib]
        by_cases hlt_off : u < off.val
        · rw [List.getElem_setSlice!_prefix dst1.val s5.val off.val u ⟨hlt_off, by omega⟩]
          exact hprev u hlt_off
        · rw [List.getElem_setSlice!_middle dst1.val s5.val off.val u ⟨by omega, by omega, by omega⟩]
          have h1 := hs5_elem (u - off.val) (by omega)
          rw [htree0_v, hcs_val, show start_sub.val + off.val + (u - off.val) = start_sub.val + u by omega] at h1
          exact h1
      · simp only [hoff_lt, ↓reduceIte]
        have hoff_eq : off.val = dst_frontier.val.length := by
          have : ¬ (off.val < dst1.val.length) := fun h => hoff_lt (by simpa [Slice.len] using h)
          omega
        apply wp_ok
        exact ⟨hws1, hdst1_l, fun u hu => hprev u (by omega)⟩
    · dsimp only
      exact ⟨hws, Nat.zero_le _, rfl, fun _ hu => by have : (0#usize).val = 0 := rfl; omega⟩
  · -- Path 2: `p_cut ≥ 8` (one `eval_subtree_host` per frontier subtree!)
    simp only [hlt8, ↓reduceIte]
    unfold BlincsHost.blincs.one_time.compute_frontier_slice_loop1
    apply loop.spec
      (measure := fun st => dst_frontier.val.length - st.2.2.2.2.val)
      (inv := fun st =>
        let ws1 := st.1
        let dst1 := st.2.1
        let rel := st.2.2.2.2
        ∃ (_hws1 : WorkspaceValid ws1) (_hrel_le : rel.val ≤ dst_frontier.val.length)
          (_hdst1_l : dst1.val.length = dst_frontier.val.length),
        ∀ u (_hu : u < rel.val),
          bytesToList (dst1.val[u]'(by omega)) =
            htNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) ctx.layer.val 0
              ctx.full_hl.val p_cut.val (start_sub.val + u))
    · rintro ⟨ws1, dst1, ew, ea, rel⟩ ⟨hws1, hrel_le, hdst1_l, hprev⟩
      dsimp only at hws1 hrel_le hdst1_l hprev
      unfold BlincsHost.blincs.one_time.compute_frontier_slice_loop1.body
      by_cases hrel_lt : rel < Slice.len dst1
      · simp only [hrel_lt, ↓reduceIte]
        have hrel_lt_nat : rel.val < dst_frontier.val.length := by
          have : rel.val < dst1.val.length := by simpa [Slice.len] using hrel_lt
          omega
        step as ⟨i1, hi1⟩
        simp only [Std.lift, bind_ok]
        have hi2_val : (UScalar.cast .U64 i1).val = start_sub.val + rel.val := by
          rw [UScalar.cast_val_eq, hi1]
          have : 2 ^ 64 = 2 ^ UScalarTy.U64.numBits := rfl
          exact Nat.mod_eq_of_lt (by omega)
        refine res_bind (host_eval_subtree_host_spec hCore ws1 hws1 sk ctx hctx p_cut
          (UScalar.cast .U64 i1) false 0#u64 (Array.repeat 16#usize 0#u8)
          (Array.to_slice_mut ew).1 (Array.to_slice_mut ea).1
          hpc_pos hpc_le
          (by rw [hi2_val]; exact (Nat.mul_le_mul_right _ (by omega)).trans hsub_bd)
          (fun hf => Bool.noConfusion hf) (fun hf => Bool.noConfusion hf) (fun hf => Bool.noConfusion hf)) ?_
        rintro ⟨a, ws2, s2, s3⟩ ⟨hws2, ha_spec, _hs2_l, _hs3_l, _hw_wr, _ha_wr, _hnc⟩
        dsimp only at hws2 ha_spec
        step as ⟨dst2, hdst2_eq⟩
        step as ⟨rel1, hrel1⟩
        have hdst2_l : dst2.val.length = dst_frontier.val.length := by
          rw [hdst2_eq]; simp [Slice.set, hdst1_l]
        refine ⟨⟨hws2, by omega, hdst2_l, ?_⟩,
          by change dst_frontier.val.length - rel1.val < dst_frontier.val.length - rel.val; omega⟩
        intro u hu
        by_cases hureq : u = rel.val
        · subst hureq
          have hget : dst2.val[rel.val]'(by omega) = a := by
            simp [hdst2_eq, Slice.set, Slice.setAtNat]
          rw [hget, ha_spec, htree0_v, hi2_val]
        · have hget : dst2.val[u]'(by omega) = dst1.val[u]'(by omega) := by
            simp [hdst2_eq, Slice.set, Slice.setAtNat, List.getElem_set_ne (by omega : rel.val ≠ u)]
          rw [hget]; exact hprev u (by omega)
      · simp only [hrel_lt, ↓reduceIte]
        have hrel_eq : rel.val = dst_frontier.val.length := by
          have : ¬ (rel.val < dst1.val.length) := fun h => hrel_lt (by simpa [Slice.len] using h)
          omega
        apply wp_ok
        exact ⟨hws1, hdst1_l, fun u hu => hprev u (by omega)⟩
    · dsimp only
      exact ⟨hws, Nat.zero_le _, rfl, fun _ hu => by have : (0#usize).val = 0 := rfl; omega⟩

/-! ### 6. Full Host Hypertree Signer (`one_time.sign_hypertree_host`, ALL `1 ≤ d ≤ 4` Shapes) -/

/-- Cumulative height sum of hypertree layers `0 .. l-1`. -/
def htSumH (sh : ShapeSpec) : Nat → Nat
  | 0 => 0
  | l + 1 => htSumH sh l + sh.heights.getD l 0

/-- Byte offset of hypertree layer `l` inside `ht_out` (`0` for `l = 0`). -/
def htLayerOff (sh : ShapeSpec) : Nat → Nat
  | 0 => 0
  | l + 1 => htLayerOff sh l + (1024 + sh.heights.getD l 0 * 16)

/-- Remaining global leaf index entering hypertree layer `l`. -/
def htRemAt (sh : ShapeSpec) (j l : Nat) : Nat :=
  j / 2 ^ htSumH sh l

/-- Digest signed by hypertree layer `l`: `forsRoot` at `l = 0`, and the root of layer `l - 1`'s
    Merkle tree at `l > 0`. -/
def htDigestAt (skTree p forsRoot : List UInt8) (sh : ShapeSpec) (j : Nat) : Nat → List UInt8
  | 0 => forsRoot
  | l + 1 =>
    let hl := sh.heights.getD l 0
    let tree := htRemAt sh j l / 2 ^ hl
    htNodeSpec skTree p l tree hl hl 0

theorem htSumH_eq_totalHeight (s : _root_.blincs_verify.shape.Shape) (hs : ShapeValid s) :
    htSumH (shapeToSpec s) s.d.val = s.total_height.val := by
  rcases hs with ⟨hd1, hd4, _, _, _, htot⟩
  have hget : ∀ i (hi : i < 4),
      (shapeToSpec s).heights.getD i 0 =
        (s.heights.val[i]'(by rw [s.heights.property]; exact hi)).val := by
    intro i hi; unfold shapeToSpec
    rw [List.getD_eq_getElem _ _ (by simp [s.heights.property]; exact hi), List.getElem_map]
  have hd_cases : s.d.val = 1 ∨ s.d.val = 2 ∨ s.d.val = 3 ∨ s.d.val = 4 := by omega
  rcases hd_cases with h | h | h | h <;>
    (simp only [htSumH, h, htot, hget 0 (by decide), hget 1 (by decide),
      hget 2 (by decide), hget 3 (by decide)]; simp)

theorem htLayerOff_eq (sh : ShapeSpec) (l : Nat) :
    htLayerOff sh l = l * 1024 + htSumH sh l * 16 := by
  induction l with
  | zero => rfl
  | succ k ih =>
    simp only [htLayerOff, htSumH, ih]
    ring

theorem htLayerOff_total (s : _root_.blincs_verify.shape.Shape) (hs : ShapeValid s) :
    htLayerOff (shapeToSpec s) s.d.val = s.d.val * 1024 + s.total_height.val * 16 := by
  rw [htLayerOff_eq, htSumH_eq_totalHeight s hs]

theorem htSumH_mono (sh : ShapeSpec) {a b : Nat} (h : a ≤ b) :
    htSumH sh a ≤ htSumH sh b := by
  induction h with
  | refl => exact le_refl _
  | step _ ih => simp only [htSumH]; omega

theorem htLayerOff_mono (sh : ShapeSpec) {a b : Nat} (h : a ≤ b) :
    htLayerOff sh a ≤ htLayerOff sh b := by
  induction h with
  | refl => exact le_refl _
  | step _ ih => simp only [htLayerOff]; omega

theorem htRemAt_succ (sh : ShapeSpec) (j l : Nat) :
    htRemAt sh j (l + 1) = htRemAt sh j l / 2 ^ sh.heights.getD l 0 := by
  unfold htRemAt
  simp only [htSumH, Nat.pow_add, Nat.div_div_eq_div_mul]

/-- Helper for `BlincsHost.blincs.one_time.sign_hypertree_host_loop` across layers `0 .. d - 2`. -/
private theorem host_sign_hypertree_loop_spec [host : Blake3CoreHost] (hCore : Blake3CoreHostSound)
    (ws : BlincsHost.blincs.params.SigningWorkspace) (hws : WorkspaceValid ws)
    (sk : BlincsHost.blincs.params.SecretKey) (hshape : ShapeValid sk.shape)
    (ht_out : Slice Std.U8) (top_layer : Std.Usize)
    (fors_root : Array Std.U8 16#usize) (j : Std.U64)
    (htl_eq : top_layer.val = sk.shape.d.val - 1)
    (hj_lt : j.val < 2 ^ sk.shape.total_height.val)
    (hht_len : ht_out.val.length = sk.shape.d.val * 1024 + sk.shape.total_height.val * 16) :
    let sh := shapeToSpec sk.shape
    BlincsHost.blincs.one_time.sign_hypertree_host_loop
      ws sk ht_out sk.shape top_layer fors_root j 0#usize 0#usize ⦃ res =>
      let ws1 := res.1
      let ht_out1 := res.2.1
      let cur_digest := res.2.2.1
      let leaf_top := res.2.2.2.1
      let off := res.2.2.2.2
      ∃ (_hws1 : WorkspaceValid ws1),
      ht_out1.val.length = ht_out.val.length ∧
      bytesToList cur_digest = htDigestAt (bytesToList sk.sk_tree) (bytesToList sk.p)
        (bytesToList fors_root) sh j.val top_layer.val ∧
      leaf_top.val = htRemAt sh j.val top_layer.val ∧
      off.val = htLayerOff sh top_layer.val ∧
      ∀ l (_hl : l < top_layer.val),
        let h_l := sh.heights.getD l 0
        let off_l := htLayerOff sh l
        let rem_l := htRemAt sh j.val l
        let leaf_l := rem_l % 2 ^ h_l
        let tree_l := rem_l / 2 ^ h_l
        (∀ c (_hc : c < 64),
          ((sliceToList ht_out1).drop (off_l + c * 16)).take 16 =
            wotsSignElemSpec (bytesToList sk.sk_tree) (bytesToList sk.p) l
              (tree_l * 2 ^ h_l + leaf_l)
              (htDigestAt (bytesToList sk.sk_tree) (bytesToList sk.p) (bytesToList fors_root) sh j.val l) c) ∧
        (∀ k (_hk : k < h_l),
          ((sliceToList ht_out1).drop (off_l + 1024 + k * 16)).take 16 =
            htNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) l tree_l h_l k
              ((leaf_l / 2 ^ k) ^^^ 1)) ⦄ := by
  intro sh
  have hmax := host_usize_max_ge
  have hbits := host_usize_numBits_ge32
  have ⟨hd1, hd4, htot8, htot46, hslots, _⟩ := hshape
  have htot_sum : htSumH sh sk.shape.d.val = sk.shape.total_height.val :=
    htSumH_eq_totalHeight sk.shape hshape
  have htot_off : htLayerOff sh sk.shape.d.val = ht_out.val.length := by
    rw [htLayerOff_total sk.shape hshape, hht_len]
  unfold BlincsHost.blincs.one_time.sign_hypertree_host_loop
  apply loop.spec
    (measure := fun st => top_layer.val - st.2.2.2.2.2.val)
    (inv := fun st =>
      let ws1 := st.1
      let ht1 := st.2.1
      let cur := st.2.2.1
      let rem := st.2.2.2.1
      let off := st.2.2.2.2.1
      let l := st.2.2.2.2.2
      ∃ (_hws1 : WorkspaceValid ws1) (_hl_le : l.val ≤ top_layer.val),
      ht1.val.length = ht_out.val.length ∧
      bytesToList cur = htDigestAt (bytesToList sk.sk_tree) (bytesToList sk.p)
        (bytesToList fors_root) sh j.val l.val ∧
      rem.val = htRemAt sh j.val l.val ∧
      off.val = htLayerOff sh l.val ∧
      ∀ l0 (_hl0 : l0 < l.val),
        let h_l := sh.heights.getD l0 0
        let off_l := htLayerOff sh l0
        let rem_l := htRemAt sh j.val l0
        let leaf_l := rem_l % 2 ^ h_l
        let tree_l := rem_l / 2 ^ h_l
        (∀ c (_hc : c < 64),
          ((sliceToList ht1).drop (off_l + c * 16)).take 16 =
            wotsSignElemSpec (bytesToList sk.sk_tree) (bytesToList sk.p) l0
              (tree_l * 2 ^ h_l + leaf_l)
              (htDigestAt (bytesToList sk.sk_tree) (bytesToList sk.p) (bytesToList fors_root) sh j.val l0) c) ∧
        (∀ k (_hk : k < h_l),
          ((sliceToList ht1).drop (off_l + 1024 + k * 16)).take 16 =
            htNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) l0 tree_l h_l k
              ((leaf_l / 2 ^ k) ^^^ 1)))
  · rintro ⟨ws1, ht1, cur, rem, off, l⟩ ⟨hws1, hl_le, hht1_l, hcur, hrem, hoff, hprev⟩
    dsimp only at hws1 hl_le hht1_l hcur hrem hoff hprev
    unfold BlincsHost.blincs.one_time.sign_hypertree_host_loop.body
    by_cases hlt : l < top_layer
    · simp only [hlt, ↓reduceIte]
      have hl_lt : l.val < top_layer.val := by scalar_tac
      have hl_lt4 : l.val < 4 := by omega
      have hhl_bounds : 1 ≤ sh.heights.getD l.val 0 ∧ sh.heights.getD l.val 0 ≤ 40 := by
        have hslot := hslots l.val hl_lt4
        have hld : l.val < sk.shape.d.val := by omega
        simp only [hld, ↓reduceIte] at hslot
        have hget : sh.heights.getD l.val 0 =
            (sk.shape.heights.val[l.val]'(by rw [sk.shape.heights.property]; exact hl_lt4)).val := by
          unfold sh shapeToSpec
          rw [List.getD_eq_getElem _ _ (by simp [sk.shape.heights.property]; exact hl_lt4), List.getElem_map]
        omega
      step with rust_shape_height_spec sk.shape hshape l hl_lt4 as ⟨h_u8, hh_u8_raw⟩
      have hh_u8 : h_u8.val = sh.heights.getD l.val 0 := hh_u8_raw
      simp only [Std.lift, bind_ok]
      have hhl_us : (UScalar.cast .Usize h_u8).val = sh.heights.getD l.val 0 := by
        rw [UScalar.cast_val_eq, hh_u8]
        have hsz : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by omega : 0 < 2) hbits
        exact Nat.mod_eq_of_lt (by omega)
      have hhl_lt64 : (UScalar.cast .Usize h_u8).val < 64 := by omega
      step as ⟨i1, hi1⟩
      have hi1_val : i1.val = 2 ^ sh.heights.getD l.val 0 := by
        have hle40 : 2 ^ sh.heights.getD l.val 0 ≤ 2 ^ 40 :=
          Nat.pow_le_pow_right (by omega : 0 < 2) hhl_bounds.2
        have h64 : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
        rw [hi1, hhl_us, Nat.shiftLeft_eq, Nat.one_mul, h64, Nat.mod_eq_of_lt (by omega)]
      have hi1_pos : 1 ≤ i1.val := by rw [hi1_val]; exact Nat.one_le_two_pow
      step as ⟨i2, hi2⟩
      have hleaf_val : (rem &&& i2).val = rem.val % 2 ^ sh.heights.getD l.val 0 := by
        rw [UScalar.val_and, hi2, hi1_val, Nat.and_two_pow_sub_one_eq_mod]
      step as ⟨tree, htree⟩
      have htree_val : tree.val = rem.val / 2 ^ sh.heights.getD l.val 0 := by
        rw [htree, hhl_us, Nat.shiftRight_eq_div_pow]
      unfold _root_.blincs_verify.shape.N
      step as ⟨i4, hi4⟩
      step with host_wots_layer_len_eq as ⟨i5, hi5⟩
      subst hi5
      step as ⟨layer_len, hll⟩
      have hll_val : layer_len.val = 1024 + sh.heights.getD l.val 0 * 16 := by
        have : (1024#usize).val = 1024 := rfl; omega
      have hnext_off_le : off.val + layer_len.val ≤ ht_out.val.length := by
        have h1 : off.val + layer_len.val = htLayerOff sh (l.val + 1) := by
          simp only [htLayerOff, hoff, hll_val]
        rw [h1, ← htot_off]; exact htLayerOff_mono sh (by omega)
      step as ⟨i6, hi6⟩
      step with core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
        { start := off, «end» := i6 } ht1 (by simp; omega)
        as ⟨s, iback, _hs_eq, hs_len, hiback⟩
      have hs_l : s.val.length = layer_len.val := by
        have : s.val.length = i6.val - off.val := by simpa [Slice.length] using hs_len
        omega
      have h1024_le : (1024#usize).val ≤ s.val.length := by
        rw [hs_l, hll_val]; have : (1024#usize).val = 1024 := rfl; omega
      step as ⟨wots_out, auth_out, sback, hw_len, ha_len, _hw_eq, _ha_eq, hsback⟩
      have hw_l : wots_out.val.length = 1024 := by simpa [Slice.length] using hw_len
      have ha_l : auth_out.val.length = sh.heights.getD l.val 0 * 16 := by
        have : auth_out.val.length = s.val.length - 1024 := by simpa [Slice.length] using ha_len
        omega
      have hl_u8 : (UScalar.cast .U8 l).val = l.val := by
        rw [UScalar.cast_val_eq]; have : UScalarTy.U8.numBits = 8 := rfl; rw [this]; omega
      have hhl_u8' : (UScalar.cast .U8 (UScalar.cast .Usize h_u8)).val = sh.heights.getD l.val 0 := by
        rw [UScalar.cast_val_eq, hhl_us]; have : UScalarTy.U8.numBits = 8 := rfl; rw [this]; omega
      have htree_bd : (tree.val + 1) * 2 ^ sh.heights.getD l.val 0 ≤ 2 ^ 46 := by
        have hrem_lt : rem.val < 2 ^ (sk.shape.total_height.val - htSumH sh l.val) := by
          rw [hrem, htRemAt, Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))]
          have hsum_le : htSumH sh l.val ≤ sk.shape.total_height.val := by
            rw [← htot_sum]; exact htSumH_mono sh (by omega)
          rw [← Nat.pow_add, show sk.shape.total_height.val - htSumH sh l.val + htSumH sh l.val =
            sk.shape.total_height.val by omega]
          exact hj_lt
        have hsum_next : htSumH sh (l.val + 1) ≤ sk.shape.total_height.val := by
          rw [← htot_sum]; exact htSumH_mono sh (by omega)
        have hrem_le46 : rem.val < 2 ^ 46 :=
          lt_of_lt_of_le hrem_lt (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega))
        have hdiv_lt : tree.val < 2 ^ (sk.shape.total_height.val - htSumH sh (l.val + 1)) := by
          rw [htree_val, Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))]
          rw [← Nat.pow_add]
          have heq : sk.shape.total_height.val - htSumH sh (l.val + 1) + sh.heights.getD l.val 0 =
              sk.shape.total_height.val - htSumH sh l.val := by
            simp only [htSumH] at hsum_next ⊢; omega
          rw [heq]; exact hrem_lt
        have hmul := Nat.mul_le_mul_right (2 ^ sh.heights.getD l.val 0) (Nat.succ_le_of_lt hdiv_lt)
        rw [← Nat.pow_add] at hmul
        have hle46 : sk.shape.total_height.val - htSumH sh (l.val + 1) + sh.heights.getD l.val 0 ≤ 46 := by
          simp only [htSumH] at hsum_next ⊢; omega
        exact hmul.trans (Nat.pow_le_pow_right (by omega : 0 < 2) hle46)
      step with host_tree_ctx_new_spec hCore sk (UScalar.cast .U8 l) tree (UScalar.cast .U8 (UScalar.cast .Usize h_u8))
        (by omega) (by omega) (by omega) (by rwa [hhl_u8']) as ⟨ctx, hctx_l, hctx_t, hctx_hl, hctx_v⟩
      refine res_bind (host_eval_subtree_host_spec hCore ws1 hws1 sk ctx hctx_v (UScalar.cast .Usize h_u8) 0#u64
        true (rem &&& i2) cur wots_out auth_out
        (by omega) (by rw [hctx_hl, hhl_u8', hhl_us]) (by rw [hctx_hl, hhl_u8', hhl_us]; simp)
        (fun _ => by rw [hleaf_val, hhl_us]; exact Nat.mod_lt _ (Nat.pow_pos (by decide)))
        (fun _ => hw_l) (fun _ => by rw [ha_l, hhl_us])) ?_
      rintro ⟨cur1, ws2, wots1, auth1⟩ ⟨hws2, hcur1, hw1_l, ha1_l, hw1_wr, ha1_wr, _hnc⟩
      dsimp only at hws2 hcur1 hw1_l ha1_l hw1_wr ha1_wr
      have h1v : (1#usize).val = 1 := rfl
      refine res_bind (UScalar.add_spec (x := l) (y := 1#usize) (by
        have : 2 ^ 32 - 1 ≤ UScalar.max UScalarTy.Usize := by
          have := Nat.pow_le_pow_right (by omega : 0 < 2) hbits
          simp only [UScalar.max, UScalarTy.numBits]; omega
        omega)) ?_
      intro l1 hl1_raw
      have hl1 : l1.val = l.val + 1 := by rw [hl1_raw, h1v]
      apply wp_ok; dsimp only
      have hsb_res := hsback wots1 auth1 (by rw [Slice.length, hw1_l, hw_l])
        (by have : auth1.val.length = s.val.length - 1024 := by omega
            simpa [Slice.length] using this)
      have hht2_l : (iback (sback (wots1, auth1))).val.length = ht_out.val.length := by
        simp [hiback _, hht1_l]
      have hcur1_spec : bytesToList cur1 = htDigestAt (bytesToList sk.sk_tree) (bytesToList sk.p)
          (bytesToList fors_root) sh j.val l1.val := by
        rw [hl1, hcur1, hctx_l, hctx_t, hctx_hl, hl_u8, hhl_u8', hhl_us, htree_val, hrem]
        simp [htDigestAt]
      have htree_rem : tree.val = htRemAt sh j.val l1.val := by
        rw [hl1, htRemAt_succ, htree_val, hrem]
      have hi6_off : i6.val = htLayerOff sh l1.val := by
        rw [hl1, htLayerOff, hi6, hoff, hll_val]
      refine ⟨⟨hws2, by omega, hht2_l, hcur1_spec, htree_rem, hi6_off, ?_⟩,
        by change top_layer.val - l1.val < top_layer.val - l.val; omega⟩
      intro l0 hl0
      have hsb_len : (sback (wots1, auth1)).val.length = layer_len.val := by
        rw [hsb_res.1, List.length_append, hw1_l, ha1_l, hw_l, ha_l, hll_val]
      have hslice_mid : ∀ pos (hpos_lo : off.val ≤ pos) (hpos_hi : pos + 16 ≤ off.val + layer_len.val),
          ((sliceToList (iback (sback (wots1, auth1)))).drop pos).take 16 =
            ((sliceToList (sback (wots1, auth1))).drop (pos - off.val)).take 16 := by
        intro pos hpos_lo hpos_hi
        unfold sliceToList
        apply List.ext_getElem
        · simp [List.length_take, List.length_drop, hht2_l, hsb_len]; omega
        · intro m hm1 hm2
          have hm16 : m < 16 := by simp [List.length_take, List.length_drop, hht2_l] at hm1; omega
          simp only [List.getElem_take, List.getElem_drop, List.getElem_map]
          congr 1
          have hget : (iback (sback (wots1, auth1))).val[pos + m]'(by rw [hht2_l]; omega) =
              (ht1.val.setSlice! off.val (sback (wots1, auth1)).val)[pos + m]'(by
                rw [List.length_setSlice!, hht1_l]; omega) := by simp [hiback _]
          rw [hget, List.getElem_setSlice!_middle ht1.val _ off.val (pos + m)
            ⟨by omega, by rw [hsb_len]; omega, by rw [hht1_l]; omega⟩]
          congr 1; omega
      have hslice_pre : ∀ pos (hpos_hi : pos + 16 ≤ off.val),
          ((sliceToList (iback (sback (wots1, auth1)))).drop pos).take 16 =
            ((sliceToList ht1).drop pos).take 16 := by
        intro pos hpos_hi
        unfold sliceToList
        apply List.ext_getElem
        · simp [List.length_take, List.length_drop, hht2_l, hht1_l]
        · intro m hm1 hm2
          have hm16 : m < 16 := by simp [List.length_take, List.length_drop, hht2_l] at hm1; omega
          simp only [List.getElem_take, List.getElem_drop, List.getElem_map]
          congr 1
          have hget : (iback (sback (wots1, auth1))).val[pos + m]'(by rw [hht2_l]; omega) =
              (ht1.val.setSlice! off.val (sback (wots1, auth1)).val)[pos + m]'(by
                rw [List.length_setSlice!, hht1_l]; omega) := by simp [hiback _]
          rw [hget, List.getElem_setSlice!_prefix ht1.val _ off.val (pos + m) ⟨by omega, by rw [hht1_l]; omega⟩]
      by_cases hl0_eq : l0 = l.val
      · subst hl0_eq
        constructor
        · intro c hc
          rw [← hoff, hslice_mid (off.val + c * 16) (by omega) (by omega), Nat.add_sub_cancel_left]
          have hw_split : ((sliceToList (sback (wots1, auth1))).drop (c * 16)).take 16 =
              ((sliceToList wots1).drop (c * 16)).take 16 := by
            unfold sliceToList
            rw [hsb_res.1, List.map_append, List.drop_append_of_le_length (by simp [hw1_l, hw_l]; omega),
                List.take_append_of_le_length (by simp [hw1_l, hw_l]; omega)]
          rw [hw_split]
          have h1 := hw1_wr rfl c hc
          rw [hctx_l, hctx_t, hctx_hl, hl_u8, hhl_u8', hhl_us, htree_val, hleaf_val, hrem, hcur] at h1
          simpa using h1
        · intro k hk
          rw [← hoff, hslice_mid (off.val + 1024 + k * 16) (by omega) (by omega),
              show off.val + 1024 + k * 16 - off.val = 1024 + k * 16 by omega]
          have ha_split : ((sliceToList (sback (wots1, auth1))).drop (1024 + k * 16)).take 16 =
              ((sliceToList auth1).drop (k * 16)).take 16 := by
            unfold sliceToList
            rw [hsb_res.1, List.map_append, List.drop_append]
            have hwlen : (List.map u8ToUInt8 wots1.val).length = 1024 := by simp [hw1_l, hw_l]
            rw [hwlen, List.drop_eq_nil_of_le (by omega), List.nil_append, Nat.add_sub_cancel_left]
          rw [ha_split]
          have h1 := ha1_wr rfl k (by rw [hhl_us]; exact hk)
          rw [hctx_l, hctx_t, hctx_hl, hl_u8, hhl_u8', hhl_us, htree_val, hleaf_val, hrem] at h1
          simpa using h1
      · have hl0_lt : l0 < l.val := by omega
        have hoff_le_l : htLayerOff sh (l0 + 1) ≤ off.val := by
          rw [hoff]; exact htLayerOff_mono sh (by omega)
        have h1 := hprev l0 hl0_lt
        constructor
        · intro c hc
          rw [hslice_pre _ (by simp only [htLayerOff] at hoff_le_l; omega)]
          exact h1.1 c hc
        · intro k hk
          rw [hslice_pre _ (by simp only [htLayerOff] at hoff_le_l; omega)]
          exact h1.2 k hk
    · simp only [hlt, ↓reduceIte]
      have hl_eq : l.val = top_layer.val := by scalar_tac
      apply wp_ok
      refine ⟨hws1, hht1_l, by rwa [hl_eq] at hcur, by rwa [hl_eq] at hrem, by rwa [hl_eq] at hoff,
        fun l0 hl0 => hprev l0 (by omega)⟩
  · dsimp only
    refine ⟨hws, Nat.zero_le _, rfl, by simp [htDigestAt], by simp [htRemAt, htSumH],
      by simp [htLayerOff], fun _ hl0 => by have : (0#usize).val = 0 := rfl; omega⟩

private theorem u8_eq_of_bv_eq {x y : Std.U8} (h : x.bv = y.bv) : x = y := by
  cases x; cases y; cases h; rfl

/-- Exact specification of `BlincsHost` constant-time 16-byte equality (`ct_eq_16`). -/
theorem host_ct_eq_16_spec (a b : Array Std.U8 16#usize) :
    BlincsHost.blincs.blincs_verify.backend.Blake3ServilBackend.Insts.BlincsBackendSignBackend.ct_eq_16 a b
      ⦃ eq => eq = (bytesToList a == bytesToList b) ⦄ := by
  have hmax := host_usize_max_ge
  unfold BlincsHost.blincs.blincs_verify.backend.Blake3ServilBackend.Insts.BlincsBackendSignBackend.ct_eq_16
    BlincsHost.blincs.core.hint.black_box
  have hloop :
      BlincsHost.blincs.blincs_verify.backend.Blake3ServilBackend.Insts.BlincsBackendSignBackend.ct_eq_16_loop
        a b 0#u8 0#usize ⦃ diff =>
        (diff = 0#u8) ↔ (bytesToList a = bytesToList b) ⦄ := by
    unfold BlincsHost.blincs.blincs_verify.backend.Blake3ServilBackend.Insts.BlincsBackendSignBackend.ct_eq_16_loop
    apply loop.spec (measure := fun st => 16 - st.2.val)
      (inv := fun st =>
        ∃ (_hi : st.2.val ≤ 16),
        (st.1 = 0#u8) ↔
          ∀ k (_hk : k < st.2.val),
            a.val[k]'(by rw [a.property]; have : (16#usize).val = 16 := rfl; omega) =
            b.val[k]'(by rw [b.property]; have : (16#usize).val = 16 := rfl; omega))
    · rintro ⟨diff, i⟩ ⟨hi, hinv⟩
      dsimp only at hi hinv
      unfold BlincsHost.blincs.blincs_verify.backend.Blake3ServilBackend.Insts.BlincsBackendSignBackend.ct_eq_16_loop.body
      by_cases hlt : i < 16#usize
      · simp only [hlt, ↓reduceIte]
        have hi_lt : i.val < 16 := by scalar_tac
        step as ⟨a_i, ha_i⟩
        step as ⟨b_i, hb_i⟩
        simp only [Std.lift, bind_ok]
        step as ⟨i4, hi4⟩
        refine ⟨⟨by omega, ?_⟩, by change 16 - i4.val < 16 - i.val; omega⟩
        have hbv0 : ∀ x y : Std.U8, (x ||| y) = 0#u8 ↔ x = 0#u8 ∧ y = 0#u8 := by
          intro x y
          constructor
          · intro h
            have hbv : x.bv ||| y.bv = 0#8 := by
              have h1 := congrArg UScalar.bv h
              simpa [UScalar.bv_or] using h1
            constructor <;> (apply u8_eq_of_bv_eq; change _ = 0#8; bv_decide)
          · rintro ⟨hx, hy⟩; subst hx; subst hy; rfl
        have hxor0 : ∀ x y : Std.U8, (x ^^^ y) = 0#u8 ↔ x = y := by
          intro x y
          constructor
          · intro h
            have hbv : x.bv ^^^ y.bv = 0#8 := by
              have h1 := congrArg UScalar.bv h
              simpa [UScalar.bv_xor] using h1
            apply u8_eq_of_bv_eq; bv_decide
          · intro h; subst h; apply u8_eq_of_bv_eq
            simp [UScalar.bv_xor]
        rw [hbv0, hxor0, hinv, ha_i, hb_i]
        constructor
        · rintro ⟨h1, h2⟩ k hk
          by_cases hki : k = i.val
          · subst hki; exact h2
          · exact h1 k (by omega)
        · intro h
          exact ⟨fun k hk => h k (by omega), h i.val (by omega)⟩
      · simp only [hlt, ↓reduceIte]
        have hi16 : i.val = 16 := by scalar_tac
        have h16v : (16#usize).val = 16 := rfl
        apply wp_ok; dsimp only
        rw [hinv]
        constructor
        · intro h
          unfold bytesToList
          congr 1
          apply List.ext_getElem
          · rw [a.property, b.property]
          · intro k hk1 _; exact h k (by rw [a.property, h16v] at hk1; omega)
        · intro h k hk
          have heq : a.val.map u8ToUInt8 = b.val.map u8ToUInt8 := h
          have hk_a : k < a.val.length := by rw [a.property, h16v]; omega
          have hget : u8ToUInt8 (a.val[k]'hk_a) = u8ToUInt8 (b.val[k]'(by rw [b.property, h16v]; omega)) := by
            have := congrArg (fun l => l[k]?) heq
            simpa [List.getElem?_eq_getElem, hk_a, b.property, h16v, (by omega : k < 16)] using this
          unfold u8ToUInt8 at hget
          exact u8_eq_of_bv_eq (congrArg UInt8.toBitVec hget)
    · dsimp only
      exact ⟨by decide, ⟨fun _ _ hk => by have : (0#usize).val = 0 := rfl; omega, fun _ => rfl⟩⟩
  step with hloop as ⟨diff, hdiff⟩
  by_cases h : bytesToList a = bytesToList b
  · have hd : diff = 0#u8 := hdiff.mpr h
    simp [hd, h]
  · have hd : diff ≠ 0#u8 := fun h0 => h (hdiff.mp h0)
    simp [hd, h]

/-- **Main Host Hypertree Signer Theorem (`one_time.sign_hypertree_host`):**
    For ANY valid Option 3 + Design X shape (`ShapeValid sk.shape`, `1 ≤ d ≤ 4`, `1 ≤ h_l ≤ 40`,
    `8 ≤ H ≤ 46`), any valid `SigningWorkspace`, any valid `TopCache` matching the top layer
    `d - 1`, any `j < 2^H`, any `fors_root`, and any `ht_out` of exact length `d * 1024 + H * 16`:
    - `sign_hypertree_host` succeeds without triggering the C2 `std::process::abort` fail-stop
      (because `eval_subtree_host` recomputes the exact frontier root stored in `top_cache`)
    - preserves `WorkspaceValid ws'` and `ht_out'.length = ht_out.length`
    - writes EVERY layer `l ∈ [0, d)`'s 64 WOTS+ signature elements (`1024` bytes) AND `h_l`
      Merkle authentication-path nodes (`h_l * 16` bytes) in exact BLINCS wire layout! -/
theorem host_sign_hypertree_host_spec [host : Blake3CoreHost] (hCore : Blake3CoreHostSound)
    (ws : BlincsHost.blincs.params.SigningWorkspace) (hws : WorkspaceValid ws)
    (sk : BlincsHost.blincs.params.SecretKey) (hshape : ShapeValid sk.shape)
    (top_cache : BlincsHost.blincs.one_time.TopCache)
    (htc : TopCacheValid (bytesToList sk.sk_tree) (bytesToList sk.p)
      (sk.shape.d.val - 1) ((shapeToSpec sk.shape).heights.getD (sk.shape.d.val - 1) 0) top_cache)
    (j : Std.U64) (fors_root : Array Std.U8 16#usize) (ht_out : Slice Std.U8)
    (hj_lt : j.val < 2 ^ sk.shape.total_height.val)
    (hht_len : ht_out.val.length = sk.shape.d.val * 1024 + sk.shape.total_height.val * 16) :
    let sh := shapeToSpec sk.shape
    BlincsHost.blincs.one_time.sign_hypertree_host ws sk top_cache j fors_root ht_out ⦃ res =>
      ∃ (_hws' : WorkspaceValid res.1),
      res.2.val.length = ht_out.val.length ∧
      ∀ l (_hl : l < sk.shape.d.val),
        let h_l := sh.heights.getD l 0
        let off_l := htLayerOff sh l
        let rem_l := htRemAt sh j.val l
        let leaf_l := rem_l % 2 ^ h_l
        let tree_l := rem_l / 2 ^ h_l
        (∀ c (_hc : c < 64),
          ((sliceToList res.2).drop (off_l + c * 16)).take 16 =
            wotsSignElemSpec (bytesToList sk.sk_tree) (bytesToList sk.p) l
              (tree_l * 2 ^ h_l + leaf_l)
              (htDigestAt (bytesToList sk.sk_tree) (bytesToList sk.p) (bytesToList fors_root) sh j.val l) c) ∧
        (∀ k (_hk : k < h_l),
          ((sliceToList res.2).drop (off_l + 1024 + k * 16)).take 16 =
            htNodeSpec (bytesToList sk.sk_tree) (bytesToList sk.p) l tree_l h_l k
              ((leaf_l / 2 ^ k) ^^^ 1)) ⦄ := by
  intro sh
  have hmax := host_usize_max_ge
  have hbits := host_usize_numBits_ge32
  have ⟨hd1, hd4, htot8, htot46, hslots, _⟩ := hshape
  have htot_sum : htSumH sh sk.shape.d.val = sk.shape.total_height.val :=
    htSumH_eq_totalHeight sk.shape hshape
  have htot_off : htLayerOff sh sk.shape.d.val = ht_out.val.length := by
    rw [htLayerOff_total sk.shape hshape, hht_len]
  let top_l := sk.shape.d.val - 1
  let h_top_nat := sh.heights.getD top_l 0
  have hht_bounds : 1 ≤ h_top_nat ∧ h_top_nat ≤ 40 := by
    have htl_lt4 : top_l < 4 := by omega
    have hslot := hslots top_l htl_lt4
    have htl_lt : top_l < sk.shape.d.val := by omega
    simp only [htl_lt, ↓reduceIte] at hslot
    have hget : h_top_nat = (sk.shape.heights.val[top_l]'(by rw [sk.shape.heights.property]; exact htl_lt4)).val := by
      unfold h_top_nat sh shapeToSpec
      rw [List.getD_eq_getElem _ _ (by simp [sk.shape.heights.property]; exact htl_lt4), List.getElem_map]
    omega
  unfold BlincsHost.blincs.one_time.sign_hypertree_host
    BlincsHost.blincs.params.SecretKey.impl.shape
  simp only [bind_ok]
  step with rust_shape_layers_spec sk.shape hshape as ⟨d_u, hd_u⟩
  step as ⟨top_layer, htl⟩
  have htl_val : top_layer.val = top_l := by omega
  step with host_sign_hypertree_loop_spec hCore ws hws sk hshape ht_out top_layer fors_root j
    htl_val hj_lt hht_len
    as ⟨ws1, ht1, cur_digest, leaf_top, off, hws1, hht1_l, hcur, hlt_rem, hoff, hprev⟩
  step with rust_shape_height_spec sk.shape hshape top_layer (by omega) as ⟨h_top_u8, hh_top_u8_raw⟩
  have hh_top_u8 : h_top_u8.val = h_top_nat := by rw [htl_val] at hh_top_u8_raw; exact hh_top_u8_raw
  simp only [Std.lift, bind_ok]
  have hht_us : (UScalar.cast .Usize h_top_u8).val = h_top_nat := by
    rw [UScalar.cast_val_eq, hh_top_u8]
    have hsz : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by omega : 0 < 2) hbits
    exact Nat.mod_eq_of_lt (by omega)
  unfold _root_.blincs_verify.shape.N
  step as ⟨i2, hi2⟩
  step with host_wots_layer_len_eq as ⟨i3, hi3⟩
  subst hi3
  step as ⟨top_len, htop_len⟩
  have htop_len_val : top_len.val = 1024 + h_top_nat * 16 := by
    have : (1024#usize).val = 1024 := rfl; omega
  have hi4_eq_tot : off.val + top_len.val = ht_out.val.length := by
    have h1 : sk.shape.d.val = top_l + 1 := by omega
    rw [← htot_off, h1, htLayerOff, hoff, htl_val, htop_len_val]
  step as ⟨i4, hi4⟩
  step with core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
    { start := off, «end» := i4 } ht1 (by simp; omega)
    as ⟨s, iback, _hs_eq, hs_len, hiback⟩
  have hs_l : s.val.length = top_len.val := by
    have : s.val.length = i4.val - off.val := by simpa [Slice.length] using hs_len
    omega
  have h1024_le : (1024#usize).val ≤ s.val.length := by
    rw [hs_l, htop_len_val]; have : (1024#usize).val = 1024 := rfl; omega
  step as ⟨wots_top, auth_top, sback, hwt_len, hat_len, _hwt_eq, _hat_eq, hsback⟩
  have hwt_l : wots_top.val.length = 1024 := by simpa [Slice.length] using hwt_len
  have hat_l : auth_top.val.length = h_top_nat * 16 := by
    have : auth_top.val.length = s.val.length - 1024 := by simpa [Slice.length] using hat_len
    omega
  step with host_top_cache_p_cut_spec top_cache as ⟨p_cut, hpc_eq⟩
  subst hpc_eq
  have hpc_pos := htc.p_cut_pos
  have hpc_le : top_cache.p_cut.val ≤ h_top_nat := htc.p_cut_le
  have hch_le : h_top_nat - top_cache.p_cut.val ≤ 14 := htc.cache_h_le
  have hpc_lt64 : top_cache.p_cut.val < 64 := by omega
  step as ⟨sub_idx, hsub_idx⟩
  have hsub_idx_val : sub_idx.val = leaf_top.val / 2 ^ top_cache.p_cut.val := by
    rw [hsub_idx, Nat.shiftRight_eq_div_pow]
  step as ⟨i5, hi5⟩
  have hi5_val : i5.val = 2 ^ top_cache.p_cut.val := by
    have hle40 : 2 ^ top_cache.p_cut.val ≤ 2 ^ 40 := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
    have h64 : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
    rw [hi5, Nat.shiftLeft_eq, Nat.one_mul, h64, Nat.mod_eq_of_lt (by omega)]
  have hi5_pos : 1 ≤ i5.val := by rw [hi5_val]; exact Nat.one_le_two_pow
  refine res_bind (UScalar.sub_spec (x := i5) (y := 1#u64) (by
    have : (1#u64).val = 1 := rfl; omega)) ?_
  intro i6 hi6_raw
  have hi6 : i6.val = i5.val - 1 := by rw [hi6_raw.1]; rfl
  have hlt_val : (leaf_top &&& i6).val = leaf_top.val % 2 ^ top_cache.p_cut.val := by
    rw [UScalar.val_and, hi6, hi5_val, Nat.and_two_pow_sub_one_eq_mod]
  refine res_bind (UScalar.mul_spec (x := top_cache.p_cut) (y := 16#usize) (by
    have : 2 ^ 32 - 1 ≤ UScalar.max UScalarTy.Usize := by
      have := Nat.pow_le_pow_right (by omega : 0 < 2) hbits
      simp only [UScalar.max, UScalarTy.numBits]; omega
    rw [show (16#usize).val = 16 from rfl]; omega)) ?_
  intro i7 hi7_raw
  have hi7 : i7.val = top_cache.p_cut.val * 16 := by rw [hi7_raw]; rfl
  have hi7_le : i7.val ≤ auth_top.val.length := by rw [hat_l, hi7]; omega
  step as ⟨lower_auth, upper_auth, aback, hla_len, hua_len, _hla_eq, _hua_eq, haback⟩
  have hla_l : lower_auth.val.length = top_cache.p_cut.val * 16 := by simpa [Slice.length, hi7] using hla_len
  have hua_l : upper_auth.val.length = (h_top_nat - top_cache.p_cut.val) * 16 := by
    have : upper_auth.val.length = auth_top.val.length - i7.val := by simpa [Slice.length] using hua_len
    omega
  have htl_u8 : (UScalar.cast .U8 top_layer).val = top_l := by
    rw [UScalar.cast_val_eq, htl_val]; have : UScalarTy.U8.numBits = 8 := rfl; rw [this]; omega
  have hht_u8' : (UScalar.cast .U8 (UScalar.cast .Usize h_top_u8)).val = h_top_nat := by
    rw [UScalar.cast_val_eq, hht_us]; have : UScalarTy.U8.numBits = 8 := rfl; rw [this]; omega
  have hleaf_top_lt : leaf_top.val < 2 ^ h_top_nat := by
    rw [hlt_rem, htl_val, htRemAt, Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))]
    have hsum_top : htSumH sh top_l + h_top_nat = sk.shape.total_height.val := by
      have h1 : sk.shape.d.val = top_l + 1 := by omega
      rw [← htot_sum, h1, htSumH]
    rw [← Nat.pow_add, Nat.add_comm, hsum_top]
    exact hj_lt
  have hsub_idx_lt : sub_idx.val < 2 ^ (h_top_nat - top_cache.p_cut.val) := by
    rw [hsub_idx_val, Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))]
    rw [← Nat.pow_add, show h_top_nat - top_cache.p_cut.val + top_cache.p_cut.val = h_top_nat by omega]
    exact hleaf_top_lt
  have hsub_bd : (sub_idx.val + 1) * 2 ^ top_cache.p_cut.val ≤ 2 ^ h_top_nat := by
    have hmul := Nat.mul_le_mul_right (2 ^ top_cache.p_cut.val) (Nat.succ_le_of_lt hsub_idx_lt)
    rw [← Nat.pow_add, show h_top_nat - top_cache.p_cut.val + top_cache.p_cut.val = h_top_nat by omega] at hmul
    exact hmul
  step with host_tree_ctx_new_spec hCore sk (UScalar.cast .U8 top_layer) 0#u64
    (UScalar.cast .U8 (UScalar.cast .Usize h_top_u8))
    (by omega) (by omega) (by omega)
    (by rw [hht_u8', show (0#u64).val = 0 from rfl, Nat.zero_add, Nat.one_mul]
        exact Nat.pow_le_pow_right (by omega : 0 < 2) (by omega))
    as ⟨ctx, hctx_l, hctx_t, hctx_hl, hctx_v⟩
  refine res_bind (host_eval_subtree_host_spec hCore ws1 hws1 sk ctx hctx_v top_cache.p_cut sub_idx
    true (leaf_top &&& i6) cur_digest wots_top lower_auth
    hpc_pos (by rw [hctx_hl, hht_u8']; exact hpc_le) (by rw [hctx_hl, hht_u8']; exact hsub_bd)
    (fun _ => by rw [hlt_val]; exact Nat.mod_lt _ (Nat.pow_pos (by decide)))
    (fun _ => hwt_l) (fun _ => hla_l)) ?_
  rintro ⟨sub_root, ws2, wots_top1, lower_auth1⟩
    ⟨hws2, hsub_root, hwt1_l, hla1_l, hwt1_wr, hla1_wr, _hnc⟩
  dsimp only at hws2 hsub_root hwt1_l hla1_l hwt1_wr hla1_wr
  have hsub_us : (UScalar.cast .Usize sub_idx).val = sub_idx.val := by
    rw [UScalar.cast_val_eq]
    have hnf14 : 2 ^ (h_top_nat - top_cache.p_cut.val) ≤ 2 ^ 14 :=
      Nat.pow_le_pow_right (by omega : 0 < 2) hch_le
    have hsz : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by omega : 0 < 2) hbits
    exact Nat.mod_eq_of_lt (by omega)
  step with host_top_cache_frontier_spec top_cache htc (UScalar.cast .Usize sub_idx)
    (by rw [hsub_us]; exact hsub_idx_lt) as ⟨front_a, hfront_a⟩
  step with host_ct_eq_16_spec sub_root front_a as ⟨b_eq, hb_eq⟩
  have hsub_eq_front : bytesToList sub_root = bytesToList front_a := by
    rw [hsub_root, hfront_a, hctx_l, hctx_t, hctx_hl, htl_u8, hht_u8', hsub_us,
        show (0#u64).val = 0 from rfl]
  have hb_true : b_eq = true := by rw [hb_eq, hsub_eq_front]; simp
  simp only [hb_true, ↓reduceIte, bind_ok]
  -- C2 check passed (`abort` unreachable on `TopCacheValid`!) -> write upper auth path
  step with host_top_cache_write_upper_auth_path_spec top_cache htc (UScalar.cast .Usize sub_idx) upper_auth
    (by rw [hsub_us]; exact hsub_idx_lt) hua_l as ⟨upper_auth1, hua1_l_raw, hua1_elem⟩
  have hua1_l : upper_auth1.val.length = (h_top_nat - top_cache.p_cut.val) * 16 := hua1_l_raw
  have hab_res := haback lower_auth1 upper_auth1 (by rw [Slice.length, hla1_l, hla_l, hi7])
    (by have : upper_auth1.val.length = auth_top.val.length - i7.val := by omega
        simpa [Slice.length] using this)
  have hsb_res := hsback wots_top1 (aback (lower_auth1, upper_auth1))
    (by rw [Slice.length, hwt1_l, hwt_l])
    (by have : (aback (lower_auth1, upper_auth1)).val.length = s.val.length - 1024 := by
          rw [hab_res.1, List.length_append, hla1_l, hla_l, hua1_l]; omega
        simpa [Slice.length] using this)
  have hht2_l : (iback (sback (wots_top1, aback (lower_auth1, upper_auth1)))).val.length = ht_out.val.length := by
    simp [hiback _, hht1_l]
  have hi4_eq_rv : i4 = Slice.len (iback (sback (wots_top1, aback (lower_auth1, upper_auth1)))) := by
    apply UScalar.eq_of_val_eq
    simp only [Slice.len, hht2_l, hi4, hi4_eq_tot]; rfl
  simp only [massert, hi4_eq_rv, ↓reduceIte, bind_ok]
  apply wp_ok
  refine ⟨hws2, hht2_l, ?_⟩
  intro l hl
  have hsb_len : (sback (wots_top1, aback (lower_auth1, upper_auth1))).val.length = top_len.val := by
    rw [hsb_res.1, List.length_append, hwt1_l, hwt_l, hab_res.1, List.length_append, hla1_l, hla_l, hua1_l]
    omega
  have hslice_mid : ∀ pos (hpos_lo : off.val ≤ pos) (hpos_hi : pos + 16 ≤ off.val + top_len.val),
      ((sliceToList (iback (sback (wots_top1, aback (lower_auth1, upper_auth1))))).drop pos).take 16 =
        ((sliceToList (sback (wots_top1, aback (lower_auth1, upper_auth1)))).drop (pos - off.val)).take 16 := by
    intro pos hpos_lo hpos_hi
    unfold sliceToList
    apply List.ext_getElem
    · simp [List.length_take, List.length_drop, hht2_l, hsb_len]; omega
    · intro m hm1 hm2
      have hm16 : m < 16 := by simp [List.length_take, List.length_drop, hht2_l] at hm1; omega
      simp only [List.getElem_take, List.getElem_drop, List.getElem_map]
      congr 1
      have hget : (iback (sback (wots_top1, aback (lower_auth1, upper_auth1)))).val[pos + m]'(by rw [hht2_l]; omega) =
          (ht1.val.setSlice! off.val (sback (wots_top1, aback (lower_auth1, upper_auth1))).val)[pos + m]'(by
            rw [List.length_setSlice!, hht1_l]; omega) := by simp [hiback _]
      rw [hget, List.getElem_setSlice!_middle ht1.val _ off.val (pos + m)
        ⟨by omega, by rw [hsb_len]; omega, by rw [hht1_l]; omega⟩]
      congr 1; omega
  have hslice_pre : ∀ pos (hpos_hi : pos + 16 ≤ off.val),
      ((sliceToList (iback (sback (wots_top1, aback (lower_auth1, upper_auth1))))).drop pos).take 16 =
        ((sliceToList ht1).drop pos).take 16 := by
    intro pos hpos_hi
    unfold sliceToList
    apply List.ext_getElem
    · simp [List.length_take, List.length_drop, hht2_l, hht1_l]
    · intro m hm1 hm2
      have hm16 : m < 16 := by simp [List.length_take, List.length_drop, hht2_l] at hm1; omega
      simp only [List.getElem_take, List.getElem_drop, List.getElem_map]
      congr 1
      have hget : (iback (sback (wots_top1, aback (lower_auth1, upper_auth1)))).val[pos + m]'(by rw [hht2_l]; omega) =
          (ht1.val.setSlice! off.val (sback (wots_top1, aback (lower_auth1, upper_auth1))).val)[pos + m]'(by
            rw [List.length_setSlice!, hht1_l]; omega) := by simp [hiback _]
      rw [hget, List.getElem_setSlice!_prefix ht1.val _ off.val (pos + m) ⟨by omega, by rw [hht1_l]; omega⟩]
  by_cases hl_top : l = top_l
  · subst hl_top
    have hrem_mod : htRemAt sh j.val top_l % 2 ^ h_top_nat = leaf_top.val := by
      rw [← htl_val, ← hlt_rem, Nat.mod_eq_of_lt hleaf_top_lt]
    have hrem_div : htRemAt sh j.val top_l / 2 ^ h_top_nat = 0 := by
      rw [← htl_val, ← hlt_rem, Nat.div_eq_of_lt hleaf_top_lt]
    constructor
    · intro c hc
      have hoff_eq : htLayerOff sh top_l = off.val := by rw [hoff, htl_val]
      rw [hoff_eq, hslice_mid (off.val + c * 16) (by omega) (by omega), Nat.add_sub_cancel_left]
      have hw_split : ((sliceToList (sback (wots_top1, aback (lower_auth1, upper_auth1)))).drop (c * 16)).take 16 =
          ((sliceToList wots_top1).drop (c * 16)).take 16 := by
        unfold sliceToList
        rw [hsb_res.1, List.map_append, List.drop_append_of_le_length (by simp [hwt1_l, hwt_l]; omega),
            List.take_append_of_le_length (by simp [hwt1_l, hwt_l]; omega)]
      rw [hw_split]
      have h1 := hwt1_wr rfl c hc
      rw [hctx_l, hctx_t, hctx_hl, htl_u8, hht_u8', hcur, htl_val, hsub_idx_val, hlt_val,
          show (0#u64).val = 0 from rfl, Nat.zero_mul, Nat.zero_add] at h1
      have hleaf_decomp : leaf_top.val / 2 ^ top_cache.p_cut.val * 2 ^ top_cache.p_cut.val +
          leaf_top.val % 2 ^ top_cache.p_cut.val = leaf_top.val := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod leaf_top.val (2 ^ top_cache.p_cut.val)
      rw [hleaf_decomp] at h1
      change ((sliceToList wots_top1).drop (c * 16)).take 16 =
        wotsSignElemSpec (bytesToList sk.sk_tree) (bytesToList sk.p) top_l
          (htRemAt sh j.val top_l / 2 ^ h_top_nat * 2 ^ h_top_nat + htRemAt sh j.val top_l % 2 ^ h_top_nat)
          (htDigestAt (bytesToList sk.sk_tree) (bytesToList sk.p) (bytesToList fors_root) sh j.val top_l) c
      rw [hrem_div, hrem_mod, Nat.zero_mul, Nat.zero_add]
      exact h1
    · intro k hk
      have hoff_eq : htLayerOff sh top_l = off.val := by rw [hoff, htl_val]
      rw [hoff_eq, hslice_mid (off.val + 1024 + k * 16) (by omega) (by omega),
          show off.val + 1024 + k * 16 - off.val = 1024 + k * 16 by omega]
      have ha_split : ((sliceToList (sback (wots_top1, aback (lower_auth1, upper_auth1)))).drop (1024 + k * 16)).take 16 =
          ((sliceToList (aback (lower_auth1, upper_auth1))).drop (k * 16)).take 16 := by
        unfold sliceToList
        rw [hsb_res.1, List.map_append, List.drop_append]
        have hwlen : (List.map u8ToUInt8 wots_top1.val).length = 1024 := by simp [hwt1_l, hwt_l]
        rw [hwlen, List.drop_eq_nil_of_le (by omega), List.nil_append, Nat.add_sub_cancel_left]
      rw [ha_split]
      by_cases hk_pc : k < top_cache.p_cut.val
      · have hlo_split : ((sliceToList (aback (lower_auth1, upper_auth1))).drop (k * 16)).take 16 =
            ((sliceToList lower_auth1).drop (k * 16)).take 16 := by
          unfold sliceToList
          rw [hab_res.1, List.map_append,
              List.drop_append_of_le_length (by simp [hla1_l, hla_l]; omega),
              List.take_append_of_le_length (by simp [hla1_l, hla_l]; omega)]
        rw [hlo_split]
        have h1 := hla1_wr rfl k hk_pc
        rw [hctx_l, hctx_t, hctx_hl, htl_u8, hht_u8', show (0#u64).val = 0 from rfl,
            hsub_idx_val, hlt_val] at h1
        have hidx_eq : leaf_top.val / 2 ^ top_cache.p_cut.val * 2 ^ (top_cache.p_cut.val - k) +
            ((leaf_top.val % 2 ^ top_cache.p_cut.val / 2 ^ k) ^^^ 1) =
            (leaf_top.val / 2 ^ k) ^^^ 1 := by
          have hpow : 2 ^ top_cache.p_cut.val = 2 ^ (top_cache.p_cut.val - k) * 2 ^ k := by
            rw [← Nat.pow_add, show top_cache.p_cut.val - k + k = top_cache.p_cut.val by omega]
          have hdiv_d : leaf_top.val / 2 ^ k =
              leaf_top.val / 2 ^ top_cache.p_cut.val * 2 ^ (top_cache.p_cut.val - k) +
              leaf_top.val % 2 ^ top_cache.p_cut.val / 2 ^ k := by
            have hmd : leaf_top.val =
                (leaf_top.val / 2 ^ top_cache.p_cut.val * 2 ^ (top_cache.p_cut.val - k)) * 2 ^ k +
                leaf_top.val % 2 ^ top_cache.p_cut.val := by
              rw [Nat.mul_assoc, ← hpow, Nat.mul_comm]; exact (Nat.div_add_mod _ _).symm
            conv_lhs => rw [hmd]
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.add_comm]
          have h2 := two_pow_eq_two_mul (n := top_cache.p_cut.val - k) (by omega)
          have hev : (leaf_top.val / 2 ^ top_cache.p_cut.val * 2 ^ (top_cache.p_cut.val - k)) % 2 = 0 := by
            rw [h2, show leaf_top.val / 2 ^ top_cache.p_cut.val * (2 * 2 ^ (top_cache.p_cut.val - k - 1)) =
              2 * (leaf_top.val / 2 ^ top_cache.p_cut.val * 2 ^ (top_cache.p_cut.val - k - 1)) by ring]
            omega
          rw [hdiv_d]
          by_cases hp : (leaf_top.val % 2 ^ top_cache.p_cut.val / 2 ^ k) % 2 = 0
          · rw [nat_xor_one_even (leaf_top.val % 2 ^ top_cache.p_cut.val / 2 ^ k) hp,
                nat_xor_one_even _ (by omega)]; omega
          · have ho : (leaf_top.val % 2 ^ top_cache.p_cut.val / 2 ^ k) % 2 = 1 := by omega
            have hm_pos : 1 ≤ leaf_top.val % 2 ^ top_cache.p_cut.val / 2 ^ k :=
              Nat.pos_of_ne_zero (fun h0 => by rw [h0] at ho; exact Nat.zero_ne_one ho)
            rw [nat_xor_one_odd (leaf_top.val % 2 ^ top_cache.p_cut.val / 2 ^ k) ho,
                nat_xor_one_odd _ (by omega)]; omega
        rw [h1, hidx_eq, hrem_mod, hrem_div]
      · have hhi_split : ((sliceToList (aback (lower_auth1, upper_auth1))).drop (k * 16)).take 16 =
            ((sliceToList upper_auth1).drop ((k - top_cache.p_cut.val) * 16)).take 16 := by
          unfold sliceToList
          rw [hab_res.1, List.map_append, List.drop_append]
          have hllen : (List.map u8ToUInt8 lower_auth1.val).length = top_cache.p_cut.val * 16 := by
            simp [hla1_l, hla_l]
          rw [hllen, List.drop_eq_nil_of_le (by omega), List.nil_append]
          congr 2; rw [Nat.sub_mul]
        rw [hhi_split]
        have h1 := hua1_elem (k - top_cache.p_cut.val) (by change k - top_cache.p_cut.val < h_top_nat - top_cache.p_cut.val; omega)
        rw [hsub_us, hsub_idx_val, Nat.div_div_eq_div_mul, ← Nat.pow_add,
            show top_cache.p_cut.val + (k - top_cache.p_cut.val) = k by omega] at h1
        rw [h1, hrem_mod, hrem_div]
  · have hl_lt : l < top_layer.val := by omega
    have hoff_le_l : htLayerOff sh (l + 1) ≤ off.val := by
      rw [hoff]; exact htLayerOff_mono sh (by omega)
    have h1 := hprev l hl_lt
    constructor
    · intro c hc
      rw [hslice_pre _ (by simp only [htLayerOff] at hoff_le_l; omega)]
      exact h1.1 c hc
    · intro k hk
      rw [hslice_pre _ (by simp only [htLayerOff] at hoff_le_l; omega)]
      exact h1.2 k hk

end BlincsHostHypertreeProof
