import ForestOut
open Aeneas Aeneas.Std Result rust_farms
open SlincsV2EndToEnd SlincsV2S1 SlincsV2Prob Sample Capped
namespace Source.Desktop.Farm

abbrev Digits := A U8 64#usize
abbrev Band := A Leaf 64#usize

def DigitsLaw (t : TileOps) (P : Prim Msg) : Prop := ∀ m : Leaf,
  ∃ data, t.digits m = ok data ∧ ∀ i : Fin 64, (elt data i).val = verStepOf P (bytes m) i

/-- A single WOTS address, with the digest that selects the capture points. -/
structure Chain where
  H : Short
  D : Long
  k : Seed
  p : Key
  l : Fin 3
  t : Nat
  u : Nat
  m : Leaf
  ht : t < 2^22
  hu : u < 2^14

namespace Chain
variable (g : Chain)
def P := packed g.H g.D
def ctr (i : Nat) := tWotsCh g.l.val g.t g.u i 0
def prf := tWotsPrf g.l.val g.t g.u 0
def init := dual g.H g.k g.prf
def point (h i : Nat) := iter16 g.H (bytes g.p) (g.ctr i) h (g.init i)
def cut (i : Nat) := cutPointOf g.P (bytes g.m) (Fast.pos 64 i)
def answer (i : Nat) := g.point (g.cut i) i
def Reads (a : Digits) := ∀ i : Fin 64, (elt a i).val = verStepOf g.P (bytes g.m) i

theorem small (i : Nat) : g.cut i ≤ 4 := cutPointOf_le4 ..

theorem atDigit {a : Digits} (r : g.Reads a) (i : Fin 64) :
    (elt a i).val ≤ 4 ∧ g.cut i.val = 4-(elt a i).val := by
  rw [r,cut,cutPointOf,Fast.pos_fin];exact ⟨verStepOf_le4 ..,rfl⟩

theorem fits (i : Nat) (hi : i < 64) : g.ctr i + 4 ≤ 2^58 := by
  have := g.ht;have := g.hu;have := g.l.isLt
  unfold ctr tWotsCh payWotsCh;omega

theorem base (i : Nat) (hi : i < 64) :
    params.t_wots_chain (word g.l.val) (word g.t) (word g.u) (word i) 0#u8 = ok (word (g.ctr i)) := by
  have l := wval (t := .U8) (n := g.l.val) (by change _ < 256;omega)
  have t := wval (t := .U32) (n := g.t) (by have := g.ht;change _ < 2^32;omega)
  have u := wval (t := .U16) (n := g.u) (by have := g.hu;change _ < 2^16;omega)
  have c := wval (t := .U8) (n := i) (by change _ < 256;omega)
  rw [show params.t_wots_chain = blincs.params.t_wots_chain by rfl',
    (Addresses.chain _ _ _ _ _ (by rw [l];exact g.l.isLt) (by rw [t];exact g.ht)
      (by rw [u];exact g.hu) (by rwa [c]) (by simp)).1,l,t,u,c,valLit];rfl

theorem seedAddr : params.t_wots_prf (word g.l.val) (word g.t) (word g.u) 0#u8 = ok (word g.prf) := by
  have l := wval (t := .U8) (n := g.l.val) (by change _ < 256;omega)
  have t := wval (t := .U32) (n := g.t) (by have := g.ht;change _ < 2^32;omega)
  have u := wval (t := .U16) (n := g.u) (by have := g.hu;change _ < 2^16;omega)
  rw [show params.t_wots_prf = blincs.params.t_wots_prf by rfl',
    (Addresses.prfW _ _ _ _ (by rw [l];exact g.l.isLt) (by rw [t];exact g.ht)
      (by rw [u];exact g.hu) (by simp)).1,l,t,u,valLit];rfl

theorem take_prfs [v : VectorOps] (law : Consecutive v g.H) (sk : params.SecretKey) (key : bytes sk.sk_seed = g.k)
    (a : Band) : ∃ x, sk.wots_prf_range (word g.l.val) (word g.t) (word g.u) 0#u8 a.to_slice = ok x ∧
    Run (a.from_slice x).val 0 64 (cells g.init) := by
  have := g.ht;have := g.hu;have := g.l.isLt
  obtain ⟨x,e,eq⟩ := fill law sk g.prf 32 (by decide) (by decide)
    (by unfold prf tWotsPrf payWotsPrf;omega) a.to_slice (by simp)
  rw [key] at eq
  refine ⟨x,?_,?_⟩
  · rw [params.SecretKey.wots_prf_range,g.seedAddr,bind_ok,e]
  · rw [Std.Array.from_slice_val _ _ (by rw [eq,line_len];rfl),eq];exact full _ _

theorem agree (h : Nat) (i : Fin 64) : g.point h i.val =
    chainIter (g.P.wotsStep (bytes g.p) g.l.val g.t g.u i.val) 0 h (g.P.prfWots g.k g.l g.t g.u i) := by
  have e : (fun (s : Nat) (x : Node) => trunc g.H (bytes g.p) x.val (g.ctr i.val+s)) =
      g.P.wotsStep (bytes g.p) g.l.val g.t g.u i.val := by
    funext s x
    rw [show g.ctr i.val+s = tWotsCh g.l.val g.t g.u i.val s by unfold ctr tWotsCh payWotsCh;omega];rfl
  have a : g.init i.val = g.P.prfWots g.k g.l g.t g.u i := by
    unfold init dual
    rw [show g.prf+i.val/2 = tWotsPrf g.l.val g.t g.u (i.val/2) by unfold prf tWotsPrf payWotsPrf;omega];rfl
  rw [point,iter16,e,a]

theorem agrees (i : Fin 64) : g.answer i.val = signedNode g.P g.k (bytes g.p) g.l g.t g.u (bytes g.m) i := by
  rw [answer,g.agree,cut,Fast.pos_fin];rfl

/-- Arbitrary order partial filling of the signature, used by both the
    four buckets and the tile's independent four-wave signing capture. -/
structure Filled (s : S U8) (set : Nat → Prop) : Prop where
  len : s.val.length = 1024
  hit : ∀ i, i < 64 → set i → Segment (s.val.map byte) (i*16) (g.answer i).val

variable {g} {s s' : S U8} {seen done : Nat → Prop}

theorem Filled.into (f : g.Filled s seen) (e : ∀ i, i < 64 → done i → seen i) : g.Filled s done :=
  ⟨f.len,fun i hi a => f.hit i hi (e i hi a)⟩

theorem Filled.total (f : g.Filled s seen) (h : ∀ i, i < 64 → seen i) :
    s.val.map byte = otsBytes g.P g.k (bytes g.p) g.l g.t g.u (bytes g.m) := by
  have e := separated (s.val.map byte) 0 16 64 (fun i => (g.answer i).val)
    (fun i _ => (g.answer i).property) (by intro i hi; rw [Nat.zero_add];exact f.hit i hi (h i hi))
  rw [List.drop_zero,List.take_of_length_le (by rw [List.length_map,f.len])] at e
  rw [e,otsBytes,concatFinBytes]
  apply congrArg List.flatten;apply congrArg List.ofFn;funext i;exact congrArg Subtype.val (g.agrees i)

set_option maxHeartbeats 900000 in
theorem Filled.next (f : g.Filled s seen) {c : Nat} (hc : c < 64)
    (e : s'.val = s.val.setSlice! (c*16) (buffer (n := 16#usize) (g.answer c)).val)
    (h : ∀ i, i < 64 → done i → seen i ∨ i = c) : g.Filled s' done := by
  have room : c*16+(g.answer c).val.length ≤ (s.val.map byte).length := by
    rw [(g.answer c).property,List.length_map,f.len];omega
  refine ⟨by rw [e,List.length_setSlice!,f.len],?_⟩
  intro i hi hn
  have v : (buffer (n := 16#usize) (g.answer c)).val.map byte = (g.answer c).val :=
    congrArg Subtype.val (bytes_buffer (n := 16#usize) (g.answer c))
  rw [e,List.map_setSlice!,v]
  by_cases eq : i = c
  · subst i;exact piece _ _ _ room
  · apply (f.hit i hi ((h i hi hn).resolve_right eq)).preserve _ _ room
    rw [(g.answer i).property,(g.answer c).property];omega

theorem sink (s : S U8) (hs : s.val.length = 1024) (i : Nat) (hi : i < 64) (x : Leaf) :
    ∃ (r : S U8) (back : S U8 → S U8), core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeUsizeSlice U8) s ⟨word (i*16),word ((i+1)*16)⟩ = ok (r,back) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 r x.to_slice = ok x.to_slice ∧
      (back x.to_slice).val = s.val.setSlice! (i*16) x.val := by
  have b := wval (t := .Usize) (n := i*16) (Source.small (by omega))
  have e := wval (t := .Usize) (n := (i+1)*16) (Source.small (by omega))
  obtain ⟨r,f,q,l,eq⟩ := segment s (word (i*16)) (word ((i+1)*16)) (by rw [b,e];omega) (by rw [e];omega)
  exact ⟨r,f,q,cp _ _ (by rw [l,e,b];simp;omega),by rw [eq,b,Std.Array.val_to_slice]⟩
end Chain
end Source.Desktop.Farm
#print axioms Source.Desktop.Farm.Chain.take_prfs
#print axioms Source.Desktop.Farm.Chain.Filled.total
