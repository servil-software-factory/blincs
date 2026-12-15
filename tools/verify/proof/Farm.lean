import Farms.Funs
import Auth
import HostReal
open Aeneas Aeneas.Std Result rust_farms
open SlincsV2EndToEnd SlincsV2Prob Sample Capped
namespace Source.Desktop.Farm

/-- These are the actual lengths of WotsTileScratch::new. No assumption on
    cell values: it is permissible to reuse entirely unrelated tile contents. -/
structure Space (a : Tile) : Prop where
  raw : a.raw.val.length = 16384
  cur : a.cur.val.length = 16384
  m0 : a.mid0.val.length = 4096
  m1 : a.mid1.val.length = 1024
  ctr : a.ctrs.val.length = 4096

structure Ready (q : Pool) : Prop where
  upper : Space q.upper
  lower : Space q.lower

def lowerKey (sk : SKey) : params.SecretKey := { sk_seed := sk.sk_seed, sk_prf := sk.sk_prf }
def publicKey (pk : PKey) : params.PublicKey := { p := pk.p, root := pk.root }
def fromHeap (c : Cache) : one_time.TopCache := { nodes := c.nodes }
def fields (x : rust_host.params.HtCoords) : params.HtCoords := { j := x.j, tree := x.tree, leaf := x.leaf }

/-- All three calls are now wired to real translations, on exactly the
    default-feature desktop candidate. In particular the FORS and two lower
    subtrees are not delegated to the no_std compact signer. -/
@[instance_reducible] def wire (B : blincs_verify.Engine) (v : VectorOps) (t : TileOps) (q : Pool) :
    rust_host.Workers where
  make sk p := do
    let c ← @one_time.build_top_cache v t q (lowerKey sk) p
    ok ⟨c.nodes⟩
  fors sk pk := @few_time.fors_sign_host B v q (lowerKey sk) (publicKey pk)
  trees sk pk c x := @one_time.sign_hypertree_host B v t q (lowerKey sk) (publicKey pk) (fromHeap c) (fields x)

/-- Helpers to discharge the two nested, split-slice worker calls. -/
def Layers (v : VectorOps) (t : TileOps) (P : Prim Msg) : Prop :=
  ∀ (sc : Tile) (sk : params.SecretKey) (p : Key) (l : Fin 3) (tree u : Nat) (m : Leaf) (w a : S U8),
    Space sc → l.val < 2 → tree < 2^22 → u < 256 → w.val.length = 1024 → a.val.length = 128 →
    let k := bytes sk.sk_seed
    ∃ sc' sw sa, @one_time.build_dyn_layer_256 v t sc sk ⟨p⟩ ⟨p⟩ (word l.val) (word tree) (word u) m w a =
      ok (buffer (n := 16#usize) (subRoot P k (bytes p) l tree),sc',sw,sa) ∧
      Space sc' ∧ sw.val.map byte = otsBytes P k (bytes p) l tree u (bytes m) ∧
      sa.val.map byte = Wire.flatten (path P k (bytes p) l tree u)

def Bucket (v : VectorOps) (t : TileOps) (P : Prim Msg) : Prop :=
  ∀ (sk : params.SecretKey) (p : Key) (l : Fin 3) (tree u : Nat) (m : Leaf) (w : S U8),
    tree < 2^22 → u < 2^14 → w.val.length = 1024 →
    ∃ sw, @one_time.wots_sign_host_layer v t sk ⟨p⟩ (word l.val) (word tree) (word u) m w = ok sw ∧
      sw.val.map byte = otsBytes P (bytes sk.sk_seed) (bytes p) l tree u (bytes m)

theorem new (p : Key) (d : engine.Dispatch) : engine.HashEngine.new p d = ok ⟨p⟩ := by
  cases d <;> simp only [engine.HashEngine.new,blake3_servil_core.throughput.TreeHasher.new,
    blake3_servil_core.throughput.TreeHasher.on_this_core,
    blincs_verify.blake3_servil_core.throughput.TreeHasher.on_this_core,bind_ok]

theorem l0 : params.WIRE_L0_WOTS_OFF = ok 3104#usize := by
  rw [show params.WIRE_L0_WOTS_OFF = rust_host.params.WIRE_L0_WOTS_OFF by rfl']; exact vc_l0_wots

theorem lw : params.WOTS_LAYER_LEN = ok 1024#usize := by
  rw [show params.WOTS_LAYER_LEN = rust_host.params.WOTS_LAYER_LEN by rfl'];exact vc_wots_len

theorem l2 : params.WIRE_L2_WOTS_OFF = ok 5408#usize := by
  rw [show params.WIRE_L2_WOTS_OFF = rust_host.params.WIRE_L2_WOTS_OFF by rfl'];exact vc_l2_wots

theorem a2 : params.WIRE_L2_AUTH_OFF = ok 6432#usize := by
  rw [show params.WIRE_L2_AUTH_OFF = rust_host.params.WIRE_L2_AUTH_OFF by rfl'];exact vc_l2_auth

theorem wide (i : Nat) (h : i < 2^16) : core.convert.num.FromUsizeU16.from (word i) = word i := by
  apply asWord; simp;exact wval h

theorem splitAt (s : S U8) (n : Usize) (k : Nat) (len : s.val.length = n.val+k) :
    ∃ (a b : S U8) (f : S U8 × S U8 → S U8), core.slice.Slice.split_at_mut s n = ok ((a,b),f) ∧
      a.val.length = n.val ∧ b.val.length = k ∧
      ∀ x y : S U8, x.val.length = n.val → y.val.length = k →
        (f (x,y)).val.length = n.val+k ∧ (f (x,y)).val.map byte = x.val.map byte ++ y.val.map byte := by
  have eq : s.length = n.val+k := len
  obtain ⟨⟨⟨a,b⟩,f⟩,hf,la,lb,_,_,back⟩ := succeeds (core.slice.Slice.split_at_mut.spec s n (by omega))
  have e : s.length - n.val = k := by omega
  refine ⟨a,b,f,hf,la,lb.trans e,?_⟩
  intro x y hx hy
  obtain ⟨hval,hsize⟩ := back x y hx (hy.trans e.symm)
  exact ⟨hsize.trans eq,by rw [hval,List.map_append]⟩

/-- The prefix is exact as soon as its last mutable-view return is applied. -/
theorem wrote {x y : Signature} {i : Nat} {s : S U8} (h : y.val = x.val.setSlice! i s.val)
    (fit : i + s.val.length ≤ 6656) :
    (bytes y).val = (bytes x).val.take i ++ s.val.map byte ++ (bytes x).val.drop (i+s.val.length) := by
  have e : min s.val.length (x.val.length-i) = s.val.length := by
    have : x.val.length = 6656 := x.property
    omega
  simp only [bytes_val,h,List.setSlice!,e,List.take_of_length_le (Nat.le_refl _),List.map_append,
    List.map_take,List.map_drop]

theorem mapped {s : S U8} {z : List UInt8} {n : Nat} (e : s.val.map byte = z) (l : z.length = n) :
    s.val.length = n := by rw [← e,List.length_map] at l;exact l

theorem flatten (a : Lookup.Auth) : ∃ s : S U8,
    core.slice.SliceArray.as_flattened a.to_slice = ok s ∧
    s.val.length = 224 ∧ s.val.map byte = Wire.flatten (a.val.map bytes) := by
  have len : (a.to_slice.val.map Std.Array.val).flatten.length = 224 := by rw [flat_len];simp
  have h : (a.to_slice.val.map Std.Array.val).flatten.length ≤ Usize.max := by
    have := size32; rw [UScalarTy.Usize_numBits_eq] at this
    rw [len,Usize.max_def,Usize.numBits_eq];omega
  refine ⟨Slice.from _ h,?_,by rw [Slice.from_val,len],?_⟩
  · rw [core.slice.SliceArray.as_flattened,dite_eq_left h]
  · simp only [Slice.from_val,Std.Array.to_slice,List.map_flatten,List.map_map,Wire.flatten,Function.comp_def]
    rfl
end Source.Desktop.Farm
#print axioms Source.Desktop.Farm.wire
