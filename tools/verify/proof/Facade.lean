import Venue
import Running
open Aeneas Aeneas.Std Result rust_office
open SlincsV2EndToEnd SlincsV2Prob Sample Capped
namespace Source.Hardware
open throughput Optimized

/- Pointwise value independence for both choices, using a fixed pure policy
   on call arguments, not a history-dependent trace. No assumption that the
   schedules are identical or that both whole-message APIs share a symbol. -/
structure Policy where
  one : Key → S U8 → U64 → Bool
  message : Key → S U8 → Option Bool -- none: cold; some b: TreeHasher::hash
  many : {m : Usize} → Key → S (A U8 m) → S U64 → S Leaf → Bool
  path : Key → Leaf → S Leaf → U32 → U64 → U64 → Bool
  paths : Key → S Leaf → Usize → Usize → S U32 → Option (S U64) → S U64 → U64 → S Leaf → Bool
  seq32 : Key → S Key → U64 → S Leaf → Bool
  range : Key → S U8 → U64 → S Key → Bool
  chains : Key → S Leaf → S U64 → U32 → S Leaf → Bool
  strided : Key → S Leaf → U64 → U32 → U32 → S Leaf → Bool

def uniform (b : Bool) : Policy where
  one _ _ _ := b
  message _ _ := some b
  many _ _ _ _ := b
  path _ _ _ _ _ _ := b
  paths _ _ _ _ _ _ _ _ _ := b
  seq32 _ _ _ _ := b
  range _ _ _ _ := b
  chains _ _ _ _ _ := b
  strided _ _ _ _ _ _ := b

/-- The exported 0.20 functions. The carrier for `new` and `on_this_core` is
    `engine`, by `constructor` and `on_core`. The 0.20 Hash newtype is exactly
    the byte vector; see `hash_bytes` and `Digest.replacement`. -/
def publicAPI (g : Gears) (b : Policy) : Services where
  base := {
    init := @rust_office.initialize g
    compress p x t := @TreeHasher.compress_at g (engine p (b.one p x t)) x t
    digest p x := match b.message p x with
      | none => @convenience.hash_with g (.Keyed p) x
      | some f => @TreeHasher.hash g (engine p f) x
    many p x ts out := @TreeHasher.compress_many_at_trunc16 g _ (engine p (b.many p x ts out)) x ts out
    ascend p a x i t d := @TreeHasher.compress_merkle_path_trunc16 g (engine p (b.path p a x i t d)) a x i t d
    forest p x n h i l t d out := @TreeHasher.compress_merkle_paths_trunc16 g
      (engine p (b.paths p x n h i l t d out)) x n h i l t d out }
  vec := {
    seq32 p x t out := @TreeHasher.compress_many_32_sequential_trunc16 g (engine p (b.seq32 p x t out)) x t out
    consecutive p x t out := @TreeHasher.compress_counter_range g (engine p (b.range p x t out)) x t out
    chains p x c s out := @TreeHasher.compress_chains_16_trunc16 g (engine p (b.chains p x c s out)) x c s out
    strided p x c d s out := @TreeHasher.compress_chains_16_strided_trunc16 g
      (engine p (b.strided p x c d s out)) x c d s out }

/-- The lower interface where the BLAKE3 computations remain contracted:
    key words, KEYED_HASH, exact input, sizes, counters, output buffers and
    architecture. This uses no BLINCS function and no public TreeHasher method.
    `Self-test.ensure` is assumed to succeed, not to prove any other contract. -/
def abi (g : Gears) (a : Arch) : Services where
  base := {
    init := g.ensure
    compress p x t := g.one 32#usize x t (cv p) 16#u8 a
    digest := messageRoute g a
    many p x ts out := g.many x ts (cv p) 16#u8 out a
    ascend p v x i t d := g.path v x i t d (cv p) 16#u8 a
    forest p x n h i l t d out := g.paths x n h i l t d (cv p) 16#u8 out a }
  vec := {
    seq32 p x t out := g.seq32 x t (cv p) 16#u8 out a
    consecutive p x t out := g.counters x t (cv p) 16#u8 out a
    chains p x c s out := g.chains x c s (cv p) 16#u8 out a
    strided p x c d s out := g.strided x c d s (cv p) 16#u8 out a }

/-- Reached-shape contracts on `ffi_packed::*`, the single-block root,
    NEON one/two-chunk and serial routes in `abi`, plus the cold route.
    The short-message mathematical fact is independent (`Fast.Concrete.short`). -/
structure Lower (g : Gears) : Prop where
  each : ∀ a, Matches (abi g a)
  cold : ∀ (p : Key) (x : S U8), g.cold x (cv p) 16#u8 =
    ok (buffer (n := 32#usize) (Blincs.Spec.hash (bytes p) (msg x).val))

def routed (g : Gears) (b : Policy) : Services where
  base := {
    init := g.ensure
    compress p x t := (abi g (selected g (b.one p x t))).base.compress p x t
    digest p x := match b.message p x with
      | none => g.cold x (cv p) 16#u8
      | some f => (abi g (choice g f x.len)).base.digest p x
    many p x ts out := (abi g (selected g (b.many p x ts out))).base.many p x ts out
    ascend p v x i t d := (abi g (selected g (b.path p v x i t d))).base.ascend p v x i t d
    forest p x n h i l t d out := (abi g (selected g (b.paths p x n h i l t d out))).base.forest p x n h i l t d out }
  vec := {
    seq32 p x t out := (abi g (selected g (b.seq32 p x t out))).vec.seq32 p x t out
    consecutive p x t out := (abi g (selected g (b.range p x t out))).vec.consecutive p x t out
    chains p x c s out := (abi g (selected g (b.chains p x c s out))).vec.chains p x c s out
    strided p x c d s out := (abi g (selected g (b.strided p x c d s out))).vec.strided p x c d s out }

/-- Unconditional forwarding theorem. All packed messages, indexed lanes,
    biases, output sizes, flags, selected platforms and scratch returns. -/
theorem forwarding (g : Gears) (b : Policy) : publicAPI g b = routed g b := by
  simp only [publicAPI,TreeHasher.compress_at,TreeHasher.compress_many_at_trunc16,
    TreeHasher.compress_merkle_path_trunc16,TreeHasher.compress_merkle_paths_trunc16,
    TreeHasher.compress_many_32_sequential_trunc16,TreeHasher.compress_counter_range,
    TreeHasher.compress_chains_16_trunc16,TreeHasher.compress_chains_16_strided_trunc16,
    domain.Domain.impl.key,domain.Domain.impl.flags,platform_choice,bind_ok,Hash.from_bytes,
    Std.bind_pure,cold,hot]
  rfl
end Source.Hardware
#print axioms Source.Hardware.forwarding
