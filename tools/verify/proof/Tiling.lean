import Ping
open Aeneas Aeneas.Std Result rust_lanes
open SlincsV2EndToEnd SlincsV2S1 SlincsV2Prob Sample Capped
namespace Source.Desktop.Farm

abbrev Scratch := one_time.WotsTileScratch
def loadTile (s : rust_farms.Tile) : Scratch :=
  { raw := s.raw, cur := s.cur, mid0 := s.mid0, mid1 := s.mid1, ctrs := s.ctrs }
def saveTile (s : Scratch) : rust_farms.Tile :=
  { raw := s.raw, cur := s.cur, mid0 := s.mid0, mid1 := s.mid1, ctrs := s.ctrs }

theorem roundTrip (s : rust_farms.Tile) : saveTile (loadTile s) = s := rfl

/-- Explicit adapters to the candidate's factored active leaf and the host
    digit function. Every field of the returned TLS state is passed back. -/
@[instance_reducible] def tiled (B : blincs_verify.Engine) (v : VectorOps) : rust_farms.TileOps where
  digits := rust_digits.coding.wots_mt_unrank
  tile sc sk bulk core l t u count cap out := do
    let (sc',cap',xs) ← @one_time.gen_wots_leaves_tile B v (loadTile sc) { sk_seed := sk.sk_seed, sk_prf := sk.sk_prf }
      ⟨bulk.hasher⟩ ⟨core.hasher⟩ l t u count cap out
    ok (saveTile sc',cap',xs)

theorem labels (B : blincs_verify.Engine) (v : VectorOps) (H : Short) (D : Long) :
    DigitsLaw (tiled B v) (packed H D) := fun x => Unrank.digits H D x

structure Chunk where
  H : Short
  D : Long
  sk : params.SecretKey
  p : Key
  l : Fin 3
  t : Nat
  start : Nat
  ht : t < 2^22
  room : start+256 ≤ 16384

namespace Chunk
variable (g : Chunk)
def P := packed g.H g.D
def k := bytes g.sk.sk_seed
def raw := dual g.H g.k (tWotsPrf g.l.val g.t g.start 0)
def first (i : Nat) := tWotsCh g.l.val g.t (g.start+i) 0 0
def endpt (i : Nat) := iter16 g.H (bytes g.p) (g.first 0 + i*4) 4 (g.raw i)
def addr (i : Nat) (hi : i < 256) (m : Leaf) : Chain :=
  ⟨g.H,g.D,g.k,g.p,g.l,g.t,g.start+i,m,g.ht,by have := g.room;omega⟩

theorem init_eq (i : Nat) (hi : i < 256) (m : Leaf) (j : Nat) :
    g.raw (i*64+j) = (g.addr i hi m).init j := by
  have e : tWotsPrf g.l.val g.t g.start 0+(i*64+j)/2 = tWotsPrf g.l.val g.t (g.start+i) 0+j/2 := by
    unfold tWotsPrf payWotsPrf;omega
  simp only [raw,Chain.init,dual,lane,addr,Chain.prf,e,show (i*64+j)%2 = j%2 by omega]

theorem end_eq (i : Nat) (hi : i < 256) (m : Leaf) (j : Nat) :
    g.endpt (i*64+j) = (g.addr i hi m).point 4 j := by
  rw [endpt,g.init_eq _ hi m,Chain.point,show g.first 0 + (i*64+j)*4 = (g.addr i hi m).ctr j by
    simp only [first,Chain.ctr,addr,tWotsCh,payWotsCh];omega];rfl

theorem chain0 (i : Nat) (hi : i < 256) :
    params.t_wots_chain (word g.l.val) (word g.t) (word (g.start+i)) 0#u8 0#u8 = ok (word (g.first i)) :=
  (g.addr i hi (.repeat _ 0#u8)).ctrAt 0 (by decide)

theorem chainBase : params.t_wots_chain (word g.l.val) (word g.t) (word g.start) 0#u8 0#u8 =
    ok (word (g.first 0)) := g.chain0 0 (by decide)

theorem addOffset (i : Nat) (hi : i < 256) :
    (word g.start : U16) + (word i : U16) = ok (word (g.start+i) : U16) := by
  have := g.room
  have a := wval (t := .U16) (n := g.start) (by change _ < 2^16;omega)
  have b := wval (t := .U16) (n := i) (by change _ < 2^16;omega)
  rw [addW _ _ (by rw [a,b];change _ < 2^16;omega),a,b]

theorem scale (i : Nat) (hi : i ≤ 256) : (word i : Usize) * params.WOTS_LEN = ok (word (i*64) : Usize) := by
  unfold params.WOTS_LEN;rw [times _ _ (by omega) (by rw [valLit];omega),valLit]

theorem four : core.convert.num.FromU32U8.from params.WOTS_STEPS = 4#u32 := by rfl'

structure Begun (s : Scratch) : Prop where
  room : Space (saveTile s)
  raw : s.raw.val = line 16384 (cells g.raw)

structure Ended (s : Scratch) : Prop where
  room : Space (saveTile s)
  cur : s.cur.val = line 16384 (cells g.endpt)

variable [v : VectorOps]

theorem expand (law : Consecutive v g.H) (s : Scratch) (hs : Space (saveTile s)) :
    ∃ (out : S Leaf) (back : S Leaf → Bank) (z : S Leaf),
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice Leaf) s.raw ⟨16384#usize⟩ = ok (out,back) ∧
      g.sk.wots_prf_range (word g.l.val) (word g.t) (word g.start) 0#u8 out = ok z ∧
      g.Begun {s with raw := back z} := by
  have len : s.raw.val.length = 16384 := hs.raw
  obtain ⟨out,f,e,l,b⟩ := vFront s.raw 16384 len.ge
  rw [sz (i := 16384) (by decide)] at e
  have := g.ht;have := g.room;have := g.l.isLt
  let sk : rust_farms.params.SecretKey := { sk_seed := g.sk.sk_seed, sk_prf := g.sk.sk_prf }
  let c := tWotsPrf g.l.val g.t g.start 0
  obtain ⟨z,ez,hz⟩ := fill law sk c 8192 (by decide) (by decide)
    (by unfold c tWotsPrf payWotsPrf;omega) out l
  have ct : rust_farms.params.t_wots_prf (word g.l.val) (word g.t) (word g.start) 0#u8 = ok (word c) :=
    (g.addr 0 (by decide) (.repeat _ 0#u8)).seedAddr
  have lz : z.val.length = 16384 := by rw [hz,line_len]
  have val : (f z).val = z.val := by
    rw [b,placed _ _ _ (by omega),List.take_zero,List.nil_append,List.drop_eq_nil_of_le (by omega),List.append_nil]
  refine ⟨out,f,z,e,?_,⟨⟨?_,hs.cur,hs.m0,hs.m1,hs.ctr⟩,?_⟩⟩
  · change sk.wots_prf_range _ _ _ _ out = ok z
    rw [rust_farms.params.SecretKey.wots_prf_range,ct,bind_ok,ez]
  · change (f z).val.length = _;rw [val,lz]
  · change (f z).val = _;rw [val,hz];rfl

/-- Arbitrary contiguous subrange of chains, including unaligned prefixes
    and suffixes adjacent to the captured leaf. -/
theorem complete (law : Strided v g.H) (i n : Nat) (hi : i < 256) (pos : 0 < n)
    (max : i*64+n ≤ 16384) (x y : S Leaf) (hx : x.val = line n (fun j => cells g.raw (i*64+j)))
    (hy : y.val.length = n) :
    ∃ z, engine.HashEngine.compress_chains_16_strided ⟨g.p⟩ x (word (g.first i)) 4#u32 4#u32 y = ok z ∧
      z.val = line n (fun j => cells g.endpt (i*64+j)) := by
  have := g.ht;have := g.room;have := g.l.isLt
  obtain ⟨z,e,eq⟩ := applyStride law g.p n (g.first i) 4#u32 4#u32 (fun j => g.raw (i*64+j)) x y hx hy
    pos (by omega) (.inr rfl) (by decide) (by decide) (by rw [valLit];unfold first tWotsCh payWotsCh;omega)
  refine ⟨z,e,?_⟩
  rw [eq,valLit];apply line_eq
  intro j _;simp only [cells,endpt]
  rw [show g.first i+j*4 = g.first 0+(i*64+j)*4 by unfold first tWotsCh payWotsCh;omega]
end Chunk
end Source.Desktop.Farm
#print axioms Source.Desktop.Farm.Chunk.expand
#print axioms Source.Desktop.Farm.Chunk.complete
