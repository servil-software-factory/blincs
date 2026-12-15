import Collapse
open Aeneas Aeneas.Std Result rust_lanes
open SlincsV2EndToEnd SlincsV2Prob Sample Capped
namespace Source.Desktop.Farm
namespace Chunk

theorem allowed : massert (256#usize ≤ one_time.HOST_WOTS_TILE) = ok () := by
  simp only [one_time.HOST_WOTS_TILE,le_refl,yes]

theorem nchains : 256#usize * params.WOTS_LEN = ok 16384#usize := by
  unfold params.WOTS_LEN;exact size_mul _ _ _ rfl

theorem outLen (s : S Leaf) (l : s.val.length = 256) : s.len = 256#usize :=
  UScalar.eq_of_val_eq (by rw [Slice.len_val,Slice.length,l,valLit])

variable (g : Chunk) [v : VectorOps] [B : blincs_verify.Engine]

theorem grabs (bulk : Bulk v g.H) (zip : Zipped B g.H) (s : Scratch) (hs : Space (saveTile s))
    (a : S Leaf) (la : a.val.length = 256) (u : Nat) (hu : u < 256)
    (m : Leaf) (z : S U8) (hz : z.val.length = 1024) :
    ∃ y sw result, one_time.gen_wots_leaves_tile s g.sk ⟨g.p⟩ ⟨g.p⟩ (word g.l.val) (word g.t)
      (word g.start) 256#usize (some (word u,m,z)) a = ok (y,some (word u,m,sw),result) ∧
      Space (saveTile y) ∧ sw.val.map byte = otsBytes g.P g.k (bytes g.p) g.l g.t (g.start+u) (bytes m) ∧
      result.val = line 256 (fun i => cells (tileLeaf g.P g.k (bytes g.p) g.l g.t) (g.start+i)) := by
  obtain ⟨x,f,b,e0,e1,begin⟩ := g.expand bulk.prf s hs
  obtain ⟨t,sw,act,done,wire⟩ := g.active bulk.stride _ begin u hu m z hz
  obtain ⟨y,result,last,h1,h2⟩ := g.finish zip t done a la (some (word u,m,sw))
  refine ⟨y,sw,result,?_,h1,wire,h2⟩
  rw [assembled]
  simp only [endsR,allowed,outLen a la,yes,nchains,e0,e1,act,bind_ok,uncurry_apply_pair,last]

theorem whole (bulk : Bulk v g.H) (zip : Zipped B g.H) (s : Scratch) (hs : Space (saveTile s))
    (a : S Leaf) (la : a.val.length = 256) :
    ∃ y result, one_time.gen_wots_leaves_tile s g.sk ⟨g.p⟩ ⟨g.p⟩ (word g.l.val) (word g.t)
      (word g.start) 256#usize none a = ok (y,none,result) ∧ Space (saveTile y) ∧
      result.val = line 256 (fun i => cells (tileLeaf g.P g.k (bytes g.p) g.l g.t) (g.start+i)) := by
  obtain ⟨x,f,b,e0,e1,init⟩ := g.expand bulk.prf s hs
  have len : (f b).val.length = 16384 := init.room.raw
  have cur : s.cur.val.length = 16384 := hs.cur
  obtain ⟨raw,h0,eq⟩ := vTake (f b) 16384 len.ge
  obtain ⟨dst,put,h1,l,w⟩ := vFront s.cur 16384 cur.ge
  have eraw : raw.val = line 16384 (fun j => cells g.raw (0*64+j)) := by
    rw [eq,List.take_of_length_le len.le];simp only [Nat.zero_mul,Nat.zero_add];exact init.raw
  obtain ⟨z,hz,ez⟩ := g.complete bulk.stride 0 16384 (by decide) (by decide) (by decide) raw dst eraw l
  have ll : z.val.length = 16384 := by rw [ez,line_len]
  have out : (put z).val = z.val := replaceAll cur w z ll
  let t := {s with raw := f b,cur := put z}
  have done : g.Ended t := by
    refine ⟨⟨len,?_,hs.m0,hs.m1,hs.ctr⟩,?_⟩
    · change (put z).val.length = _;rw [out,ll]
    · change (put z).val = _;rw [out,ez];simp only [Nat.zero_mul,Nat.zero_add]
  obtain ⟨y,result,last,h2,h3⟩ := g.finish zip t done a la none
  refine ⟨y,result,?_,h2,h3⟩
  rw [sz (i := 16384) (by decide)] at h0 h1
  rw [assembled]
  simp only [endsR,allowed,outLen a la,yes,nchains,e0,e1,h0,g.chainBase,Std.lift,four,h1,hz,
    bind_ok,uncurry_apply_pair]
  exact last
end Chunk

variable {H : Short} {D : Long} [B : blincs_verify.Engine] [v : VectorOps]

/-- Eliminate the WOTS tile assumptions in both cached and dynamic layers.
    Arbitrary incoming buffers of the specified sizes, including nonzero
    contents. All 256 public leaves and any 1,024-byte capture are returned. -/
theorem tiles (bulk : Bulk v H) (zip : Zipped B H) : Tiles (tiled B v) (packed H D) := by
  constructor
  · intro sc sk p l tree u m z out hs _ ht hu hz lo k
    let g : Chunk := ⟨H,D,⟨sk.sk_seed,sk.sk_prf⟩,p,l,tree,0,ht,by decide⟩
    obtain ⟨y,w,ys,e,a,b,c⟩ := g.grabs bulk zip (loadTile sc) hs out lo u hu m z hz
    refine ⟨saveTile y,w,ys,?_,a,?_,?_⟩
    · change (do
        let (s,d,z) ← @one_time.gen_wots_leaves_tile B v (loadTile sc) g.sk ⟨p⟩ ⟨p⟩
          (word l.val) (word tree) 0#u16 256#usize (some (word u,m,z)) out
        ok (saveTile s,d,z)) = _
      dsimp only [g] at e ⊢
      rw [show (0#u16 : U16) = word 0 by rfl,e,bind_tc_ok]
    · dsimp only [g] at b;rw [Nat.zero_add u] at b;exact b
    · dsimp only [g] at c;simp only [Nat.zero_add] at c;exact c
  · intro sc sk p start out hs room lo
    let g : Chunk := ⟨H,D,⟨sk.sk_seed,sk.sk_prf⟩,p,2,0,start,by decide,room⟩
    obtain ⟨y,ys,e,a,c⟩ := g.whole bulk zip (loadTile sc) hs out lo
    refine ⟨saveTile y,ys,?_,a,c⟩
    change (do
      let (s,d,z) ← @one_time.gen_wots_leaves_tile B v (loadTile sc) g.sk ⟨p⟩ ⟨p⟩
        (word g.l.val) (word g.t) (word start) 256#usize none out
      ok (saveTile s,d,z)) = _
    dsimp only [g] at e ⊢;rw [e,bind_tc_ok]

/-- No remaining signer worker in `Steps` is assumed. This does not include
    the different table decoder used in the host *verification* self-check. -/
theorem completeStages [q : rust_farms.Pool] (lib : HashLaw B H D) (bulk : Bulk v H) (zip : Zipped B H)
    (ready : Ready q) : Steps (wire B v (tiled B v) q) (packed H D) :=
  reduced (t := tiled B v) lib bulk zip (tiles bulk zip) (labels B v H D) ready
end Source.Desktop.Farm
#print axioms Source.Desktop.Farm.tiles
#print axioms Source.Desktop.Farm.completeStages
