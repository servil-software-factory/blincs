import HostCheck
open Aeneas Aeneas.Std Result rust_host
open SlincsV2EndToEnd SlincsV2S1 SlincsV2Prob SlincsV2Prob.Sample SlincsV2Prob.Capped
namespace Source.Desktop

abbrev Cache := one_time.TopCache
abbrev PKey := params.PublicKey
abbrev SKey := params.SecretKey

def tileLeaf (P : Prim Msg) (k p : Seed) (l : Fin 3) (t : Nat) (u : Nat) : Node :=
  wotsPkDigitOblivious P p (P.prfWots k) l t u

def topNode (P : Prim Msg) (k p : Seed) :=
  merkleBuild (P.htNode p 2 0) (tileLeaf P k p 2 0)

/-- No assumption on unused slot zero. Actual slots, not an oracle on tree coordinates. -/
structure Heap (P : Prim Msg) (k p : Seed) (c : Cache) : Prop where
  size : c.nodes.val.length = 32768
  node : ∀ h u : Nat, h ≤ 14 → u < 2^(14-h) →
    c.nodes.val[2^(14-h)+u]? = some (buffer (n := 16#usize) (topNode P k p h u))

def Builds (w : Workers) (P : Prim Msg) : Prop :=
  ∀ (sk : SKey) (p : Key), ∃ c, w.make sk p = ok c ∧ Heap P (bytes sk.sk_seed) (bytes p) c

structure Bound (P : Prim Msg) (s : Signet) : Prop where
  prf_eq : bytes s.sk.sk_prf = P.prfSkPrf (bytes s.sk.sk_seed) (bytes s.pk.p)
  root_eq : bytes s.pk.root = keyGenTopG0 P (bytes s.pk.p) (P.prfWots (bytes s.sk.sk_seed))
  cache : Heap P (bytes s.sk.sk_seed) (bytes s.pk.p) s.top_cache

def material (k p : Seed) : Block64 :=
  .from ((k.val ++ p.val).map octet) (by simp [k.property,p.property])

structure Represents (P : Prim Msg) (k p : Seed) (s : Signet) : Prop extends Bound P s where
  saved : s.seed = material k p
  secret : bytes s.sk.sk_seed = k
  pub : bytes s.pk.p = p

theorem read_node {P : Prim Msg} {k p : Seed} {c : Cache} (h : Heap P k p c)
    (i u : Nat) (hi : i ≤ 14) (hu : u < 2^(14-i)) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Leaf) c.nodes (word (2^(14-i)+u)) =
      ok (buffer (n := 16#usize) (topNode P k p i u)) := by
  have hp : 2^(14-i) ≤ 2^14 := Nat.pow_le_pow_right (by decide) (by omega)
  rw [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize,wval (small (by omega))]
  rw [alloc.vec.Vec.getElem?_Nat_eq,h.node i u hi hu]

theorem cache_root {P : Prim Msg} {k p : Seed} {c : Cache} (h : Heap P k p c) :
    c.root = ok (buffer (n := 16#usize) (keyGenTopG0 P p (P.prfWots k))) := by
  have e := read_node h 14 0 (by decide) (by decide)
  rw [show (word (2^(14-14)+0) : Usize) = 1#usize by exact sz (i := 1) (by decide)] at e
  exact e

theorem writeFrom {n} (x : A U8 n) (a : Usize) (ha : a.val ≤ n.val) :
    ∃ (s : S U8) (back : S U8 → A U8 n),
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeFromUsizeSlice U8)) x ⟨a⟩ = ok (s, back) ∧
      s.val.length = n.val - a.val ∧ ∀ y, (back y).val = x.val.setSlice! a.val y.val := by
  obtain ⟨⟨s, f⟩, e, _, hs, hf⟩ := succeeds (Std.Array.index_mut_SliceIndexRangeFromUsizeSlice x ⟨a⟩
    (UScalar.le_equiv _ _ |>.mpr ha))
  exact ⟨s, f, e, hs, hf⟩

variable {H : Short} {D : Long} [B : blincs_verify.Engine]

/-- The exact two 32-byte halves in the security game, with no pre-expanded key. -/
theorem expand (lib : Library B H D) (k p : Seed) :
    params.SecretKey.from_keypair_seed (material k p) =
      ok (⟨buffer k,buffer (n := 32#usize) ((packed H D).prfSkPrf k p)⟩,buffer (n := 32#usize) p) := by
  set z := material k p
  have hk : (k.val.map octet).length = 32 := by simp [k.property]
  have f : (Std.Array.repeat 32#usize 0#u8).from_slice (part z.to_slice 0 32) =
      buffer (n := 32#usize) k := by
    apply restore
    simp [z,material,buffer,List.take_left' hk]
  have g : (Std.Array.repeat 32#usize 0#u8).from_slice (part z.to_slice 32 32) =
      buffer (n := 32#usize) p := by
    apply restore
    simp [z,material,buffer,List.drop_left' hk,p.property]
  have c0 := cp (Std.Array.repeat 32#usize 0#u8).to_slice (part z.to_slice 0 32) (by simp)
  have c1 := cp (Std.Array.repeat 32#usize 0#u8).to_slice (part z.to_slice 32 32) (by simp)
  simp only [params.SecretKey.from_keypair_seed,params.ensure_init,blake3_servil_core.initialize,
    lib.init,bind_ok,Std.lift,Std.Array.to_slice_mut,uncurry_apply_pair,params.KEY_LEN,
    leftA z 32#usize (by simp),rightA z 32#usize (by simp),valLit,show (64-32 : Nat) = 32 by rfl,
    c0,c1,f,g,make,prf,call lib Addresses.simple.2.2.2,bytes_buffer]
  rfl

/-- The fixed-size Rust public encoder, including the actual copies and re-import. -/
theorem identifier (lib : Library B H D) (s : Signet) :
    ∃ id, s.id = ok id ∧ (bytes id.bytes).val = concreteEncVK (bytes s.pk.p,bytes s.pk.root) := by
  have hk : params.KEY_LEN.val = 32 := by unfold params.KEY_LEN; simp
  obtain ⟨s0,b0,h0,hs0,hb0⟩ := write0 (Std.Array.repeat 48#usize 0#u8) params.KEY_LEN (by rw [hk];simp)
  obtain ⟨s1,b1,h1,hs1,hb1⟩ := writeFrom (b0 s.pk.p.to_slice) params.KEY_LEN (by rw [hk];simp)
  have hval : (b1 s.pk.root.to_slice).val = s.pk.p.val ++ s.pk.root.val := by
    rw [hb1,hb0,hk];simp [List.setSlice!,List.take_of_length_le]
  refine ⟨⟨b1 s.pk.root.to_slice⟩,?_,?_⟩
  · simp only [Signet.id,params.PublicKey.pk_bytes,SignetId.from_bytes,params.ensure_init,
      h0,bind_ok,uncurry_apply_pair,Std.lift,cp s0 s.pk.p.to_slice (by rw [hs0,hk];simp),
      h1,cp s1 s.pk.root.to_slice (by rw [hs1,hk];simp),blake3_servil_core.initialize,lib.init]
  · simp [bytes,concreteEncVK,hval]

theorem boot [w : Workers] (lib : Library B H D) (build : Builds w (packed H D)) (k p : Seed) :
    ∃ s, Signet.from_seed (material k p) = ok s ∧ Represents (packed H D) k p s := by
  let sk : SKey := ⟨buffer k,buffer ((packed H D).prfSkPrf k p)⟩
  obtain ⟨c,hc,valid⟩ := build sk (buffer p)
  let top := keyGenTopG0 (packed H D) p ((packed H D).prfWots k)
  have he := cache_root valid
  simp only [sk,bytes_buffer] at valid hc he
  refine ⟨⟨material k p,sk,⟨buffer p,buffer top⟩,c⟩,?_,?_⟩
  · simp only [Signet.from_seed,params.ensure_init,blake3_servil_core.initialize,lib.init,
      bind_ok,uncurry_apply_pair,expand lib,one_time.build_top_cache,hc,he,params.PublicKey.new]
    rfl
  · exact ⟨⟨by simp [sk],by simp [sk,top],by simpa only [sk,bytes_buffer] using valid⟩,rfl,bytes_buffer _,bytes_buffer _⟩
end Source.Desktop
#print axioms Source.Desktop.expand
#print axioms Source.Desktop.identifier
#print axioms Source.Desktop.boot
