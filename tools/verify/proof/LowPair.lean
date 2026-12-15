import Farm
open Aeneas Aeneas.Std Result rust_farms
open SlincsV2EndToEnd SlincsV2Prob Sample Capped
namespace Source.Desktop.Farm

-- Name just the actual translated FnOnce::call_once, not a mathematical body.
abbrev dynamic [v : VectorOps] [t : TileOps] :=
  @one_time.sign_hypertree_host.closure.Insts.CoreOpsFunctionFnOnceTupleMut12WotsTileScratchPairArrayU816ArrayU816.call_once v t

def packet (z : Signature) (sk : params.SecretKey) (p : Key) (j : Nat) (m : Leaf) : Sign :=
  (z,sk,⟨p⟩,⟨p⟩,Coord.trees j,Coord.leaves j,m)

def rootAt (P : Prim Msg) (k p : Seed) (j : Nat) (l : Fin 3) : Leaf :=
  buffer (subRoot P k p l (htTree j l))

def rowAt (P : Prim Msg) (k p : Seed) (j : Nat) (l : Fin 3) (m : Node) : List UInt8 :=
  otsBytes P k p l (htTree j l) (htLeaf j l) m ++ Wire.flatten (path P k p l (htTree j l) (htLeaf j l))

def two (P : Prim Msg) (k p : Seed) (j : Nat) (m : Leaf) :=
  rowAt P k p j 0 (bytes m) ++ rowAt P k p j 1 (subRoot P k p 0 (htTree j 0))

theorem two_len (P : Prim Msg) (k p : Seed) (j : Nat) (m : Leaf) :
    (two P k p j m).length = 2304 := by
  simp only [two,rowAt,List.length_append,ots_len,Wire.flatten_len,path_len];rfl

theorem trees (j : Nat) (l : Fin 3) (n : Usize) (hn : n.val = l.val) :
    Std.Array.index_usize (Coord.trees j) n = ok (word (htTree j l)) := by
  have e := read_elt (Coord.trees j) n l hn
  unfold elt at e;rw [Coord.ti] at e;exact e

theorem leaves (j : Nat) (l : Fin 3) (n : Usize) (hn : n.val = l.val) :
    Std.Array.index_usize (Coord.leaves j) n = ok (word (htLeaf j l)) := by
  have e := read_elt (Coord.leaves j) n l hn
  unfold elt at e;rw [Coord.li] at e;exact e

variable {P : Prim Msg} [v : VectorOps] [t : TileOps]

/-- Prove the captured `out` update, including the four split-at-mut borrow
    restorations. Layer one receives the root and scratch left by layer zero. -/
theorem lower (layers : Layers v t P) (sc : Tile) (ready : Space sc)
    (z : Signature) (sk : params.SecretKey) (p : Key) (j : Nat) (hj : j < 2^30) (m : Leaf) :
    let k := bytes sk.sk_seed; let b := bytes p
    ∃ y sc', dynamic (packet z sk p j m) sc =
      ok ((rootAt P k b j 0,rootAt P k b j 1),packet y sk p j m,sc') ∧ Space sc' ∧
      (bytes y).val.take 5408 = (bytes z).val.take 3104 ++ two P k b j m := by
  intro k b
  obtain ⟨s,f,start,len,back⟩ := writeFrom z 3104#usize (by simp)
  obtain ⟨w0,x,f0,e0,hw0,hx,b0⟩ := splitAt s 1024#usize 2528 (by rw [len];simp)
  obtain ⟨a0,y,f1,e1,ha0,hy,b1⟩ := splitAt x 128#usize 2400 (by rw [hx];simp)
  obtain ⟨w1,r,f2,e2,hw1,hr,b2⟩ := splitAt y 1024#usize 1376 (by rw [hy];simp)
  obtain ⟨a1,d,f3,e3,ha1,hd,b3⟩ := splitAt r 128#usize 1248 (by rw [hr];simp)
  simp only [valLit,Nat.reduceAdd] at hw0 ha0 hw1 ha1 b0 b1 b2 b3
  have h0 := Coord.room j hj 0;have h1 := Coord.room j hj 1
  obtain ⟨sc0,u0,v0,c0,q0,h00,h01⟩ := layers sc sk p 0 _ _ m w0 a0 ready (by decide) h0.1 h0.2.2 hw0 ha0
  obtain ⟨sc1,u1,v1,c1,q1,h10,h11⟩ := layers sc0 sk p 1 _ _ (rootAt P k b j 0) w1 a1 q0
    (by decide) h1.1 h1.2.2 hw1 ha1
  obtain ⟨l3,z3⟩ := b3 v1 d (mapped h11 (by rw [Wire.flatten_len,path_len];rfl)) hd
  obtain ⟨l2',z2⟩ := b2 u1 _ (mapped h10 (ots_len ..)) l3
  obtain ⟨l1,z1⟩ := b1 v0 _ (mapped h01 (by rw [Wire.flatten_len,path_len];rfl)) l2'
  obtain ⟨l0',z0⟩ := b0 u0 _ (mapped h00 (ots_len ..)) l1
  let reply := f0 (u0,f1 (v0,f2 (u1,f3 (v1,d))))
  refine ⟨f reply,sc1,?_,q1,?_⟩
  · have n0 : params.H_L0 * params.N = ok 128#usize := by
      unfold params.H_L0 params.N;exact size_mul _ _ _ rfl
    have n1 : params.H_L1 * params.N = ok 128#usize := by
      unfold params.H_L1 params.N;exact size_mul _ _ _ rfl
    change one_time.build_dyn_layer_256 sc sk _ _ 0#u8 _ _ m w0 a0 =
      ok (rootAt P k b j 0,sc0,u0,v0) at c0
    change one_time.build_dyn_layer_256 sc0 sk _ _ 1#u8 _ _ (rootAt P k b j 0) w1 a1 =
      ok (rootAt P k b j 1,sc1,u1,v1) at c1
    simp only [dynamic,packet,reply,
      one_time.sign_hypertree_host.closure.Insts.CoreOpsFunctionFnOnceTupleMut12WotsTileScratchPairArrayU816ArrayU816.call_once,
      l0,start,lw,n0,n1,e0,e1,e2,e3,bind_ok,uncurry_apply_pair,
      trees j 0 0#usize rfl,trees j 1 1#usize rfl,leaves j 0 0#usize rfl,leaves j 1 1#usize rfl,
      Std.lift,wide _ (lt_trans h0.2.1 (by decide)),wide _ (lt_trans h1.2.1 (by decide)),c0,c1]
  · have hwrite : (f reply).val = z.val.setSlice! 3104 reply.val := back reply
    rw [wrote hwrite (by rw [show reply.val.length = 3552 from l0'])]
    have hr' : reply.val.map byte = two P k b j m ++ d.val.map byte := by
      rw [show reply.val.map byte = _ from z0,z1,z2,z3,h00,h01,h10,h11,rootAt,bytes_buffer]
      simp only [two,rowAt,k,b,List.append_assoc]
    rw [hr',← List.append_assoc, List.take_append_of_le_length (by
      rw [List.length_append,List.length_append,List.length_take,(bytes z).property,two_len,List.length_map,hd];decide),
      List.take_left' (by rw [List.length_append,List.length_take,(bytes z).property,two_len];rfl)]
end Source.Desktop.Farm
#print axioms Source.Desktop.Farm.lower
