import Underlying
open Aeneas Aeneas.Std Result rust_office
open SlincsV2EndToEnd SlincsV2Prob Sample Capped
namespace Source.Hardware
open throughput Optimized

namespace Values

/-- In this witness a wrong output width or flag fails rather than being
    silently ignored. The witness is *not* the implementation of ffi_packed. -/
def keyedOnly {α : Type} (f : U8) (z : Result α) : Result α :=
  if f = 16#u8 then z else fail .panic

def width {T : Usize → Type} (i j : Usize) (z : T j) : Result (T i) :=
  if h : i = j then ok (h.symm ▸ z) else fail .panic

theorem same {T : Usize → Type} (i : Usize) (z : T i) : width (T := T) i i z = ok z := by
  simp [width]

def wordBlock (n : Usize) (x : S U8) (t : U64) (w : Words) (f : U8) : Result (A U8 n) := keyedOnly f do
  let a ← concrete.base.compress (key w) x t
  width (T := A U8) n 32#usize a

abbrev Blocks (n : Usize) := S (A U8 n)

def guarded {n : Usize} (m : Usize) (k : Blocks m → Result (Blocks m)) (out : Blocks n) : Result (Blocks n) :=
  if h : n = m then cast (congrArg (fun j => Result (Blocks j)) h.symm) (k (cast (congrArg Blocks h) out))
  else fail .panic

theorem correct (n : Usize) (k : Blocks n → Result (Blocks n)) (x : Blocks n) :
    guarded n k x = k x := by simp [guarded]

/- Pure witnesses only for the new NEON calls made by the keyed hot path.
   In particular `two` returns *unrooted* chaining values, not the answer.
   `combine` only sees a serialized parent block, not the original input. -/
private def unpack (p : Key) := Blincs.Wire.readSeed (bytes p)
private def encode (v : Blincs.B3.CV) : Key := buffer (Blincs.Wire.seed v)
private def single (p : Key) (x : S U8) : Key :=
  encode (Blincs.B3.tree (unpack p) (Blincs.B3.buffer (msg x).val) 0 1 true)
private def two (p : Key) (x : S U8) : A Key 2#usize :=
  let sub := Blincs.B3.tree (unpack p) (Blincs.B3.buffer (msg x).val)
  Std.Array.make 2#usize [encode (sub 0 1 false),encode (sub 1 1 false)]
private def combine (p : Key) (block : Block64) : Words :=
  let data := Blincs.B3.blockAt (Blincs.B3.buffer (bytes block).val) 0
  cv (encode (Blincs.B3.compress (unpack p) data 0 64 28))

private theorem parent_data (l r : Blincs.B3.CV) :
    Blincs.B3.blockAt (Blincs.B3.buffer (bytes (Encoding.joined (encode l) (encode r))).val) 0 =
      ⟨l.lo,l.hi,r.lo,r.hi⟩ := by
  have eq : (bytes (Encoding.joined (encode l) (encode r))).val = l.bytes ++ r.bytes := by
    have enc (v : Blincs.B3.CV) : (encode v).val.map byte = v.bytes := by
      exact congrArg Subtype.val (bytes_buffer (n := 32#usize) (Blincs.Wire.seed v))
    simp only [bytes_val,Encoding.joined,Std.Array.from_val,List.map_append,enc]
  rw [eq,Blincs.B3.CV.bytes,Blincs.B3.CV.bytes,← List.append_assoc,Blincs.B3.block_four]

private theorem digest (p : Key) (x : S U8) :
    concrete.base.digest p x = ok (encode (Blincs.B3.keyed (unpack p) (Blincs.B3.buffer (msg x).val))) := by
  have h := Blincs.Proof.keyed (unpack p) (msg x).val
  simp only [unpack,Blincs.Wire.seed_readSeed] at h
  change ok (buffer (n := 32#usize) (Blincs.Spec.hash (bytes p) (msg x).val)) = _
  rw [h];rfl

@[instance_reducible] def model (detected : Arch) (busy : Bool) : Gears where
  ensure := ok ()
  detected := detected
  busy := busy
  cold x w f := keyedOnly f (concrete.base.digest (key w) x)
  root x w f := keyedOnly f (concrete.base.digest (key w) x)
  chunk x w t f last _ := keyedOnly f
    (if t = 0#u64 ∧ last = 10#u8 then ok (single (key w) x) else fail .panic)
  children x w t f := keyedOnly f
    (if t = 0#u64 then ok (two (key w) x) else fail .panic)
  parent w block n t f :=
    if n = 64#u8 ∧ t = 0#u64 ∧ f = 28#u8 then ok (combine (key w) block) else fail .panic
  serial x w f _ := keyedOnly f (concrete.base.digest (key w) x)
  one n x t w f _ := wordBlock n x t w f
  many x c w f out _ := keyedOnly f (guarded 16#usize (concrete.base.many (key w) x c) out)
  seq32 x t w f out _ := keyedOnly f (guarded 16#usize (concrete.vec.seq32 (key w) x t) out)
  counters x t w f out _ := keyedOnly f (guarded 32#usize (concrete.vec.consecutive (key w) x t) out)
  chains x c s w f out _ := keyedOnly f (concrete.vec.chains (key w) x c s out)
  strided x t d s w f out _ := keyedOnly f (concrete.vec.strided (key w) x t d s out)
  path v x i t d w f _ := keyedOnly f (concrete.base.ascend (key w) v x i t d)
  paths x n ht i l t d w f out _ := keyedOnly f (concrete.base.forest (key w) x n ht i l t d out)

theorem message (a a' : Arch) (busy : Bool) :
    messageRoute (model a busy) a' = concrete.base.digest := by
  funext p x
  have size : (Blincs.B3.buffer (msg x).val).size = x.val.length := by simp [msg]
  unfold messageRoute model
  split
  · simp only [keyedOnly,↓reduceIte,key_cv]
  split
  · rename_i h
    have cnt : max 1 (((Blincs.B3.buffer (msg x).val).size + 1023) / 1024) = 1 := by omega
    rw [digest,Blincs.B3.keyed,cnt]
    simp only [keyedOnly,↓reduceIte,key_cv,and_self,single]
  split
  · rename_i gt h
    have cnt : max 1 (((Blincs.B3.buffer (msg x).val).size + 1023) / 1024) = 2 := by omega
    rw [digest,Blincs.B3.keyed,cnt,Blincs.B3.tree,ite_eq_right (by decide : ¬ (2:Nat) ≤ 1)]
    simp only [keyedOnly,↓reduceIte,key_cv,and_self,bind_ok,combine]
    let sub := Blincs.B3.tree (unpack p) (Blincs.B3.buffer (msg x).val)
    have left : elt (two p x) ⟨0,by decide⟩ = encode (sub 0 1 false) := by rfl'
    have right : elt (two p x) ⟨1,by decide⟩ = encode (sub 1 1 false) := by rfl'
    rw [left,right,parent_data];rfl
  · simp only [keyedOnly,↓reduceIte,key_cv]

theorem abi_eq (a a' : Arch) (busy : Bool) : abi (model a busy) a' = concrete := by
  simp only [abi,message]
  unfold model
  simp only [wordBlock,keyedOnly,↓reduceIte,correct,key_cv,same,Std.bind_pure]
  rfl

/-- The hypotheses are jointly satisfiable, even across different detected
    platforms and busy-flag replies. -/
theorem lower (a : Arch) (busy : Bool) : Lower (model a busy) := by
  constructor
  · intro a';rw [abi_eq];exact matchesConcrete
  · intro p x
    change concrete.base.digest (key (cv p)) x = _
    rw [key_cv];exact matchesConcrete.hash p x

theorem service (a : Arch) (busy : Bool) (b : Policy) :
    publicAPI (model a busy) b = concrete := by
  rw [forwarding]
  let r := routed (model a busy) b
  have d : r.base.digest = concrete.base.digest := by
    funext p x
    exact ((lower a busy).message b p x).trans (matchesConcrete.hash p x).symm
  calc
    _ = {r with base := {r.base with digest := concrete.base.digest}} := by rw [← d]
    _ = _ := by simp +instances only [r,routed,abi_eq];rfl
end Values
end Source.Hardware
#print axioms Source.Hardware.Values.message
#print axioms Source.Hardware.Values.abi_eq
#print axioms Source.Hardware.Values.lower
#print axioms Source.Hardware.Values.service
