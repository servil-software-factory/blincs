import Cached
open Aeneas Aeneas.Std Result rust_cache
open SlincsV2EndToEnd SlincsV2S1 SlincsV2Prob Sample Capped
namespace Source.Desktop.Lookup

variable {H : Short} {D : Long} [B : blincs_verify.Engine]

theorem ascent (lib : HashLaw B H D) (p : Key) (k : Seed) (i : Nat) (hi : i < 2^14)
    (a : Auth) (ha : a.val.map bytes = l2CachedAuthG0 (packed H D) (bytes p) ((packed H D).prfWots k) i) :
    B.ascend p (buffer (topNode (packed H D) k (bytes p) 0 i)) a.to_slice (word i)
      (word (tHtNode 2 0 1 0)) 16384#u64 =
      ok (buffer (n := 16#usize) (keyGenTopG0 (packed H D) (bytes p) ((packed H D).prfWots k))) := by
  let c := tHtNode 2 0 1 0
  have hc : (word c : U64).val = c := wval (by decide : c < 2^64)
  have hw : (word i : U32).val = i := wval (show i < 2^32 by omega)
  have ha' : a.to_slice.val.map bytes = a.val.map bytes := by simp
  have hroom : Room a.to_slice.val.length (word i : U32).val (word c : U64).val 16384#u64.val := by
    rw [hc,hw,valLit,show a.to_slice.val.length = 14 by simp]
    unfold Room c tHtNode payHtNode;omega
  rw [lib.ascend _ _ _ _ _ _ (by simp) hroom,ha',ha,bytes_buffer,hc,hw,valLit]
  let F := (packed H D).htNode (bytes p) 2 0
  have hf (h u : Nat) (x y : Node) : F (h+1) u x y =
      trunc H (bytes p) (x.val ++ y.val) (c + h * 16384 + u) := by
    rw [show c+h*16384+u = tHtNode 2 0 (h+1) u by unfold c tHtNode payHtNode;omega];rfl
  have e := rise_eq H (bytes p) c 16384 F hf 0
  rw [Nat.zero_mul,Nat.add_zero] at e
  rw [e]
  exact congrArg (fun x => ok (buffer (n := 16#usize) x))
    (merkleEval_merkleAuth F (tileLeaf (packed H D) k (bytes p) 2 0) 14 i hi)

/-- For ANY valid 512 KiB heap and valid index: the two actual `assert!`s
    (cached root binding and authentication path) hold, and Rust returns the
    canonical fourteen siblings. No cache authentication oracle. -/
theorem verified (lib : HashLaw B H D) (p : Key) (k : Seed) (c : Cache) (r : Leaf)
    (hc : Heap (packed H D) k (bytes p) c)
    (hr : bytes r = keyGenTopG0 (packed H D) (bytes p) ((packed H D).prfWots k))
    (i : Nat) (hi : i < 2^14) :
    ∃ a, one_time.TopCache.auth_verified ⟨c.nodes⟩ ⟨p⟩ (word i) r = ok a ∧
      a.val.map bytes = l2CachedAuthG0 (packed H D) (bytes p) ((packed H D).prfWots k) i := by
  let a := Std.Array.repeat 14#usize (Std.Array.repeat 16#usize 0#u8)
  obtain ⟨e,he,ha⟩ := collect hc a i hi
  have h1 := cache_root hc
  rw [← hr,buffer_bytes,rust_host.one_time.TopCache.root] at h1
  have last := ascent lib p k i hi _ ha
  rw [← hr,buffer_bytes] at last
  have ctr : params.t_ht_node 2#u8 0#u32 1#u8 0#u16 = ok (word (tHtNode 2 0 1 0)) := by
    rw [params.t_ht_node,t_ht_node_eq]
    exact (Addresses.ht _ _ _ _ (by simp) (by simp) (by simp) (by simp)).1
  have i0 : one_time.TopCache.node ⟨c.nodes⟩ 0#usize (word i) =
      ok (buffer (n := 16#usize) (topNode (packed H D) k (bytes p) 0 i)) := read hc (h := 0) (by decide) hi
  have hw : (word i : Usize).val = i := wval (small (by omega))
  have yes : massert True = ok () := rfl
  refine ⟨a.from_slice e.iter.slice,?_,ha⟩
  unfold a at he last ⊢
  simp only [one_time.TopCache.auth_verified,h1,bind_ok,params.ct_eq_16,ct_eq_16_ok,
    decide_true,yes,Std.lift,Std.Array.to_slice_mut,uncurry_apply_pair,core.slice.Slice.iter_mut,
    rust_cache.core.iter.traits.iterator.Iterator.enumerate.trait_default,he,i0,
    core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from,
    narrow (t := .U32) (word i : Usize) (by rw [hw];change i < 2^32;omega),hw,
    core.result.Result.expect,ctr,Ht.stride,engine.HashEngine.compress_merkle_path,
    blake3_servil_core.throughput.TreeHasher.compress_merkle_path_trunc16,last]

omit B in
/-- Wrong expected root fails at the first check. This one needs no hash
    assumption or path precondition; it is not a claim about faults. -/
theorem wrong_root (B' : blincs_verify.Engine) (c : Cache) (p : Key) (i : Usize) (r r' : Leaf)
    (hc : c.root = ok r) (hne : r ≠ r') :
    @one_time.TopCache.auth_verified B' ⟨c.nodes⟩ ⟨p⟩ i r' = fail .assertionFailure := by
  unfold rust_host.one_time.TopCache.root at hc
  simp only [one_time.TopCache.auth_verified,hc,bind_ok,params.ct_eq_16,ct_eq_16_ok,
    decide_eq_false hne,Bool.false_eq_true,massert,↓reduceIte,bind_fail]
end Source.Desktop.Lookup
#print axioms Source.Desktop.Lookup.verified
#print axioms Source.Desktop.Lookup.wrong_root
