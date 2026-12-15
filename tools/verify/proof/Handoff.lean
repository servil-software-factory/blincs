import LowPair
open Aeneas Aeneas.Std Result rust_farms
open SlincsV2EndToEnd SlincsV2Prob Sample Capped
namespace Source.Desktop.Farm

variable {P : Prim Msg} [v : VectorOps] [t : TileOps] [q : Pool]

/-- The exact Rust closure dispatcher, with one retained capture (`out`). -/
theorem releaseLower (layers : Layers v t P) (ready : Ready q)
    (z : Signature) (sk : params.SecretKey) (p : Key) (j : Nat) (hj : j < 2^30) (m : Leaf) :
    let k := bytes sk.sk_seed; let b := bytes p
    ∃ y, one_time.WotsTileScratch.with
      one_time.sign_hypertree_host.closure.Insts.CoreOpsFunctionFnOnceTupleMut12WotsTileScratchPairArrayU816ArrayU816
      (packet z sk p j m) = ok ((rootAt P k b j 0,rootAt P k b j 1),packet y sk p j m) ∧
      (bytes y).val.take 5408 = (bytes z).val.take 3104 ++ two P k b j m := by
  intro k b
  obtain ⟨y,sc,e,_,ye⟩ := lower layers q.lower ready.lower z sk p j hj m
  refine ⟨y,?_,ye⟩
  change (do
    let x ← dynamic (packet z sk p j m) q.lower
    ok (x.1,x.2.1)) = _
  rw [e,bind_tc_ok]

variable {H : Short} {D : Long} [B : blincs_verify.Engine]

theorem signLayers (lib : HashLaw B H D) (dyn : Layers v t (packed H D))
    (bucket : Bucket v t (packed H D)) (ready : Ready q)
    (sk : params.SecretKey) (pk : params.PublicKey) (c : Cache) (j : Nat)
    (m : Leaf) (z : Signature) (hj : j < 2^30)
    (hc : Heap (packed H D) (bytes sk.sk_seed) (bytes pk.p) c)
    (hr : bytes pk.root = keyGenTopG0 (packed H D) (bytes pk.p) ((packed H D).prfWots (bytes sk.sk_seed))) :
    ∃ out, one_time.sign_hypertree_host sk pk (fromHeap c) (fields (coords j)) m z = ok out ∧
      (bytes out).val = (bytes z).val.take 3104 ++
        htBytes (packed H D) (bytes sk.sk_seed) (bytes pk.p) j (bytes m) := by
  let P := packed H D;let k := bytes sk.sk_seed;let b := bytes pk.p
  obtain ⟨y,e,ey⟩ := releaseLower dyn ready z sk pk.p j hj m
  have hu := (Coord.room j hj 2).2.1
  let r := rootAt P k b j 1
  obtain ⟨sw,fw,ew,lw',bw⟩ := write y 5408#usize 6432#usize (by simp) (by simp)
  obtain ⟨s,hs,eq⟩ := bucket sk pk.p 2 0 (htLeaf j 2) r sw (by decide) hu (by rw [lw'];rfl)
  have lens := mapped eq (ots_len ..)
  obtain ⟨auth,ha,pathEq⟩ := Lookup.verified lib pk.p k c pk.root hc hr _ hu
  obtain ⟨sa,fa,ea,la,ba⟩ := write (fw s) 6432#usize 6656#usize (by simp) (by simp)
  obtain ⟨vv,ev,nv,wireEq⟩ := flatten auth
  have cpv := cp sa vv (by rw [la,nv];rfl)
  refine ⟨fa vv,?_,?_⟩
  · have h224 : params.H_L2 * params.N = ok 224#usize := by
      unfold params.H_L2 params.N;exact size_mul _ _ _ rfl
    change one_time.wots_sign_host_layer sk ⟨pk.p⟩ 2#u8 0#u32 (word (htLeaf j 2)) r sw = _ at hs
    dsimp only [packet] at e
    dsimp only [r,k,b,P] at hs
    simp only [one_time.sign_hypertree_host,params.PublicKey.engine,new,bind_ok,fields,coords,e,
      l2,lw,leaves j 2 2#usize rfl,size_add 5408#usize 1024#usize 6432#usize rfl,
      Std.lift,wide _ (lt_trans hu (by decide)),params.PublicKey.impl.root,
      fromHeap,one_time.TopCache.auth_verified,ha,h224,a2,size_add 6432#usize 224#usize 6656#usize rfl,ev]
    change (do
      let (s',back) ← core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice U8)) y ⟨5408#usize,6432#usize⟩
      let w ← one_time.wots_sign_host_layer sk ⟨pk.p⟩ 2#u8 0#u32 (word (htLeaf j 2))
        (rootAt P k b j 1) s'
      let (a',back') ← core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice U8)) (back w) ⟨6432#usize,6656#usize⟩
      let a ← core.slice.Slice.copy_from_slice core.marker.CopyU8 a' vv
      ok (back' a)) = _
    simp only [ew,hs,ea,cpv,P,k,b,bind_tc_ok]
  · have e1 := wrote (i := 5408) (x := y) (y := fw s) (s := s) (bw s) (by omega)
    have e2 := wrote (i := 6432) (x := fw s) (y := fa vv) (s := vv) (ba vv) (by omega)
    have endEq : (bytes (fw s)).val.drop (6432+vv.val.length) = [] := by
      apply List.drop_eq_nil_of_le;rw [(bytes (fw s)).property,nv];decide
    have len : ((bytes y).val.take 5408 ++ s.val.map byte).length = 6432 := by
      rw [List.length_append,List.length_take,(bytes y).property,List.length_map,lens];rfl
    rw [e2,endEq,List.append_nil,e1,List.take_left' len,ey,eq,wireEq,pathEq]
    simp only [r,rootAt,P,k,b,bytes_buffer,htBytes,two,rowAt,List.append_assoc]
    rfl

/-- Discharge the complete hypertree orchestration obligation, including
    actual `auth_verified`, the two dynamic calls, all 3,552 suffix bytes and
    preservation of all 3,104 bytes previously written. -/
theorem treesLaw (lib : HashLaw B H D) (dyn : Layers v t (packed H D))
    (bucket : Bucket v t (packed H D)) (ready : Ready q) :
    EmitsTrees (wire B v t q) (packed H D) := by
  intro sk pk c j m z k p hj hc hr
  exact signLayers lib dyn bucket ready (lowerKey sk) (publicKey pk) c j m z hj hc hr
end Source.Desktop.Farm
#print axioms Source.Desktop.Farm.releaseLower
#print axioms Source.Desktop.Farm.treesLaw
