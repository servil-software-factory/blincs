import Connect
import Storage.Funs
open Aeneas Aeneas.Std Result
open SlincsV2EndToEnd SlincsV2Prob Sample Capped
namespace Source.Optimized
open Desktop Desktop.Farm

/-- Instantiate the scratch carriers of the TLS adapters from the real
    `new` / `new_boxed` translation. Allocation is the Aeneas value model. -/
def prepare : Result rust_farms.Pool := do
  let s ← rust_storage.one_time.WotsTileScratch.new
  let r ← rust_storage.few_time.ForsTreeScratch.new_boxed
  let tile : rust_farms.Tile := { raw := s.raw, cur := s.cur, mid0 := s.mid0, mid1 := s.mid1, ctrs := s.ctrs }
  let wood : rust_farms.few_time.ForsTreeScratch := {
    raw := r.raw, cur := r.cur, next := r.next, tree_cur := r.tree_cur,
    top_a := r.top_a, top_b := r.top_b, top_ctrs := r.top_ctrs }
  ok { upper := tile, lower := tile, forest := wood }

open rust_storage in
theorem allocated : ∃ q : Memory, prepare = ok q.val := by
  obtain ⟨a,ea,ha⟩ := allocate 16384#usize
  obtain ⟨b,eb,hb⟩ := allocate 4096#usize
  obtain ⟨c,ec,hc⟩ := allocate 1024#usize
  obtain ⟨cs,e,_,l⟩ := succeeds (alloc.vec.from_elem_global_spec core.clone.CloneU64 0#u64 4096#usize (by simp))
  have tile : ∃ u, one_time.WotsTileScratch.new = ok u ∧
      Space (rust_farms.one_time.WotsTileScratch.mk u.raw u.cur u.mid0 u.mid1 u.ctrs) := by
    refine ⟨⟨a,a,b,c,cs⟩,?_,⟨ha,ha,hb,hc,l⟩⟩
    simp only [one_time.WotsTileScratch.new,one_time.HOST_WOTS_TILE,params.WOTS_LEN,
      size_mul 256#usize 64#usize 16384#usize rfl,size_mul 256#usize 16#usize 4096#usize rfl,
      size_mul 256#usize 4#usize 1024#usize rfl,ea,eb,ec,e,bind_ok]
  obtain ⟨u,eu,hu⟩ := tile
  obtain ⟨r,er⟩ : ∃ r, few_time.ForsTreeScratch.new_boxed = ok r := ⟨_,rfl⟩
  let w := rust_farms.one_time.WotsTileScratch.mk u.raw u.cur u.mid0 u.mid1 u.ctrs
  let f := rust_farms.few_time.ForsTreeScratch.mk r.raw r.cur r.next r.tree_cur r.top_a r.top_b r.top_ctrs
  refine ⟨⟨⟨w,w,f⟩,⟨hu,hu⟩⟩,?_⟩
  simp only [prepare,eu,bind_ok,er,w,f]

noncomputable def fresh : Memory := Classical.choose allocated

theorem fresh_ok : prepare = ok fresh.val := Classical.choose_spec allocated

variable {e : Services} {H : Short} {D : Long}

open rust_farms in
/-- The callback that builds the lowest two rows returns a reusable buffer.
    The higher levels use no tile scratch. -/
theorem upper_preserves (h : Conforms e H D) (sk : params.SecretKey) (p : Key)
    (a x b : Bank) (sc : Tile) (ha : a.val.length = 256) (hx : x.val.length = 32768)
    (hb : b.val.length = 128) (ready : Space sc) :
    ∃ c d f sc', @one_time.build_top_cache.closure.Insts.CoreOpsFunctionFnOnceTupleMut7WotsTileScratchTuple.call_once
      e.vec (tiled (host e.base) e.vec) (Top.pack sk p a x b) sc = ok (c,d,f,sc') ∧ Space sc' := by
  let t := tiled (host e.base) e.vec
  have use : Tiles t (packed H D) := tiles (B := host e.base) (v := e.vec) h.bulk h.large
  obtain ⟨a',x',b',sc',eq,_,hr⟩ := Top.all (v := e.vec) (t := t) h.bulk.seq use sk p 64 0 rfl
    a x b sc ha hb ready ⟨hx,Run.zero _ _ _,Run.zero _ _ _⟩
  simp only [Fast.spanR,sz (i := 0) (by decide),sz (i := 64) (by decide)] at eq
  refine ⟨Top.pack sk p a' x b,Top.pack sk p a x' b,Top.pack sk p a x b',sc',?_,hr⟩
  unfold t at eq
  simp only [one_time.build_top_cache.closure.Insts.CoreOpsFunctionFnOnceTupleMut7WotsTileScratchTuple.call_once,
    Top.pack,Top.leaf_count,bind_ok,Top.count,eq,uncurry_apply_pair]

open rust_farms in
theorem lower_preserves (h : Conforms e H D) (sc : Tile) (ready : Space sc)
    (z : Signature) (sk : params.SecretKey) (p : Key) (j : Nat) (hj : j < 2^30) (m : Leaf) :
    ∃ value c sc', @dynamic e.vec (tiled (host e.base) e.vec) (packet z sk p j m) sc =
      ok (value,c,sc') ∧ Space sc' := by
  let t := tiled (host e.base) e.vec
  have use : Tiles t (packed H D) := tiles (B := host e.base) (v := e.vec) h.bulk h.large
  have dy := layers (v := e.vec) (t := t) h.bulk.seq use
  obtain ⟨_,_,e1,l,_⟩ := lower (v := e.vec) (t := t) dy sc ready z sk p j hj m
  exact ⟨_,_,_,e1,l⟩

/-- Even if one choice of valid TLS scratch is replaced by another (different
    thread, freshly allocated, or a cache full of unrelated data), the output
    is identical. Neither memory is accessed as an oracle for any secret. -/
theorem independent (h : Conforms e H D) (q r : Memory) (s : rust_host.Signet)
    (hs : Bound (packed H D) s) (o : Key) (m : S U8) :
    @rust_host.Signet.imprint (host e.base) (signer e q) s (ok o) m =
      @rust_host.Signet.imprint (host e.base) (signer e r) s (ok o) m := by
  obtain ⟨a,ha,ea⟩ := Desktop.imprint (B := host e.base) (w := signer e q) h.lib h.wots (h.work q) s hs o m
  obtain ⟨b,hb,eb⟩ := Desktop.imprint (B := host e.base) (w := signer e r) h.lib h.wots (h.work r) s hs o m
  rw [ha,hb,bytes_inj.mp (Subtype.ext (ea.trans eb.symm))]
end Source.Optimized
#print axioms Source.Optimized.allocated
#print axioms Source.Optimized.upper_preserves
#print axioms Source.Optimized.lower_preserves
#print axioms Source.Optimized.independent
