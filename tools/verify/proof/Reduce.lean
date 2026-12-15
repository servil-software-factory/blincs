import Dynamic
open Aeneas Aeneas.Std Result ControlFlow rust_farms
open SlincsV2EndToEnd SlincsV2Prob Sample Capped
namespace Source.Desktop.Farm
variable {H : Short} [v : VectorOps]
namespace Dyn

theorem finish (seq : Sequential v H) (D : Long) (p : Key) (k : Seed) (l : Fin 3)
    (t u : Nat) (ht : t < 2^22) (hu : u < 256) (r h : Nat) (hh : h+r = 8)
    (auth : S U8) (a : Left) (b : Right)
    (ha : live r (cells (stage (packed H D) k (bytes p) l t h)) a b)
    (hwt : Written ((packed H D).htNode (bytes p) l.val t) (tileLeaf (packed H D) k (bytes p) l t) u h auth) :
    ∃ au a', one_time.build_dyn_layer_256_loop (Fast.spanR h 8) ⟨p⟩ ⟨p⟩ (word l.val) (word t) (word u)
      auth a b (word (2^r)) (even r) = ok (au,a',1#usize,true) ∧
      Std.Array.index_usize a' 0#usize = ok (cells (stage (packed H D) k (bytes p) l t 8) 0) ∧
      au.val.map byte = Wire.flatten (merkleAuth ((packed H D).htNode (bytes p) l.val t)
        (tileLeaf (packed H D) k (bytes p) l t) 8 u) := by
  induction r generalizing h auth a b with
  | zero =>
    have : h = 8 := by omega
    subst h
    simp only [live,show even 0 = true by rfl,↓reduceIte] at ha
    refine ⟨auth,a,?_,ha.read 0 (by decide) _ rfl,?_⟩
    · unfold one_time.build_dyn_layer_256_loop;rw [loop.eq_1]
      simp only [one_time.build_dyn_layer_256_loop.body,Fast.stop,bind_ok,uncurry_apply_pair]
      rw [show (word (2^0) : Usize) = 1#usize from sz (i := 1) (by decide)]; rfl
    · have w := hwt.2
      rw [List.take_of_length_le (by rw [List.length_map,hwt.1])] at w
      exact w
  | succ r ih =>
    obtain ⟨au,a1,b1,e,live1,wa⟩ := advance seq D p k l t u h r ht hu hh auth a b ha hwt
    obtain ⟨u',a',endEq,root,wire⟩ := ih (h+1) (by omega) au a1 b1 live1 wa
    refine ⟨u',a',?_,root,wire⟩
    unfold one_time.build_dyn_layer_256_loop
    rw [loop.eq_1];simp only [e,bind_ok]
    exact endEq
end Dyn

/-- The actual 256-leaf construction for both dynamic layers. All eight
    alternating reductions, including the final `stride == 1` check, are now
    accounted for. Only leaf tile production and vector hashing are needed. -/
theorem layers {D : Long} [t : TileOps] (seq : Sequential v H) (tile : Tiles t (packed H D)) :
    Layers v t (packed H D) := by
  intro sc sk p l tree u m w a ready hl ht hu hw ha k
  have height : htHeight l = 8 := by
    match l with
    | ⟨0,_⟩ | ⟨1,_⟩ => rfl
    | ⟨2,_⟩ => have : (2 : Nat) < 2 := hl;omega
  let left : Dyn.Left := .repeat _ (.repeat _ 0#u8)
  let right : Dyn.Right := .repeat _ (.repeat _ 0#u8)
  obtain ⟨sc',sw,data,hc,r',wt,hd⟩ := tile.capture sc sk p l tree u m w left.to_slice ready hl ht hu hw (by simp)
  have len : data.val.length = 256#usize.val := by rw [hd,line_len];rfl
  have live : Dyn.live 8 (cells (stage (packed H D) k (bytes p) l tree 0)) (left.from_slice data) right := by
    simp only [Dyn.live,show Dyn.even 8 = true by rfl,↓reduceIte,Std.Array.from_slice_val _ _ len,hd]
    exact full _ _
  obtain ⟨au,a',e,root,eq⟩ := Dyn.finish seq D p k l tree u ht hu 8 0 rfl a (left.from_slice data) right
    live ⟨ha,by simp [merkleAuthFrom,Wire.flatten]⟩
  refine ⟨sc',sw,au,?_,r',wt,?_⟩
  · have shift : (1#usize <<< 8#usize) = ok 256#usize := by
      rw [shl _ _ (by rw [valLit,UScalarTy.Usize_numBits_eq];rcases System.Platform.numBits_eq with e|e <;> omega),
        valLit,valLit,show (1 <<< 8 : Nat) = 256 from rfl,sz (i := 256) (by decide)]
    have i0 : params.L0_LEAVES = ok 256#usize := by unfold params.L0_LEAVES params.H_L0;exact shift
    have i1 : params.L1_LEAVES = ok 256#usize := by unfold params.L1_LEAVES params.H_L1;exact shift
    have i2 : 8#usize * params.N = ok 128#usize := by unfold params.N;exact size_mul _ _ _ rfl
    have i3 : a.len = Usize.wrapping_mul 8#usize params.N := by
      apply UScalar.eq_of_val_eq
      rw [Slice.len_val,Slice.length,ha,Usize.wrapping_mul_val_eq,params.N,valLit,valLit,UScalar.size,
        Nat.mod_eq_of_lt (small (by decide))]
    simp only [Fast.spanR,sz (i := 0) (by decide),sz (i := 8) (by decide),
      show (word (2^8) : Usize) = 256#usize from sz (i := 256) (by decide),show Dyn.even 8 = true from rfl] at e
    unfold left at hc e;unfold right at e
    simp only [one_time.build_dyn_layer_256,i0,i1,i2,i3,yes,bind_ok,uncurry_apply_pair,Std.lift,
      Std.Array.to_slice_mut,one_time.gen_wots_leaves_tile,hc,e,root,subRoot,height]
    rfl
  · rw [path,height];exact eq
end Source.Desktop.Farm
#print axioms Source.Desktop.Farm.Dyn.finish
#print axioms Source.Desktop.Farm.layers
