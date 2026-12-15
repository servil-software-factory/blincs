module
public import Farms.Types
@[expose] public section
open Aeneas Aeneas.Std
namespace rust_farms

abbrev Tile := one_time.WotsTileScratch
abbrev Grab := Option (Usize × blincs_verify.Block × Slice U8)

class TileOps where
  digits : blincs_verify.Block → Result (Std.Array U8 64#usize)
  tile : Tile → params.SecretKey → engine.HashEngine → engine.HashEngine → U8 → U32 →
    U16 → Usize → Grab → Slice blincs_verify.Block → Result (Tile × Grab × Slice blincs_verify.Block)

/-- Explicit arbitrary preexisting scratch for each of the three scoped TLS
    borrows. No memory allocation, scheduling, re-entrancy or TLS claim. -/
class Pool where
  upper : Tile
  lower : Tile
  forest : few_time.ForsTreeScratch

/- The generic prelude's FnOnce omits the returns of mutable captures. Give
   each of the three generated closure bodies precisely its translated type.
   `release` keeps each returned capture in order and ends only the exclusive
   borrow of the pool. In particular, all actual callbacks are evaluated. -/
class Borrow (C S R : Type) where
  internal : Type
  external : Type
  start : Pool → S
  release : internal → external

abbrev Wood := few_time.fors_sign_host.closure
abbrev Build := one_time.build_top_cache.closure
abbrev Sign := one_time.sign_hypertree_host.closure
abbrev Pair := blincs_verify.Block × blincs_verify.Block

instance forestShape : Borrow Wood few_time.ForsTreeScratch Unit where
  internal := Wood × Wood × few_time.ForsTreeScratch
  external := Unit × Wood × Wood
  start := @Pool.forest
  release := fun (x,y,_) => ((),x,y)
instance buildShape : Borrow Build Tile Unit where
  internal := Build × Build × Build × Tile
  external := Unit × Build × Build × Build
  start := @Pool.upper
  release := fun (x,y,z,_) => ((),x,y,z)
instance signShape : Borrow Sign Tile Pair where
  internal := Pair × Sign × Tile
  external := Pair × Sign
  start := @Pool.lower
  release := fun (pair,z,_) => (pair,z)

structure core.ops.function.FnOnce (C S R : Type) [sh : Borrow C S R] where
  call_once : C → S → Result sh.internal

variable [lib : blincs_verify.Engine] [acc : VectorOps] [alg : TileOps] [pool : Pool]

def one_time.WotsTileScratch.with {C R : Type} [sh : Borrow C Tile R]
    (f : core.ops.function.FnOnce C Tile R) (c : C) : Result sh.external := do
  let result ← f.call_once c (sh.start pool)
  .ok (sh.release result)

def few_time.ForsTreeScratch.with {C R : Type} [sh : Borrow C few_time.ForsTreeScratch R]
    (f : core.ops.function.FnOnce C few_time.ForsTreeScratch R) (c : C) : Result sh.external := do
  let result ← f.call_once c (sh.start pool)
  .ok (sh.release result)

abbrev coding.wots_mt_unrank := alg.digits
abbrev one_time.gen_wots_leaves_tile := alg.tile

def one_time.TopCache.auth_verified (c : one_time.TopCache) (eng : engine.HashEngine)
    (i : Usize) (r : blincs_verify.Block) :=
  rust_cache.one_time.TopCache.auth_verified ⟨c.nodes⟩ ⟨eng.hasher⟩ i r

namespace blake3_servil_core
abbrev Hash.as_bytes := blincs_verify.blake3_servil_core.Hash.as_bytes
namespace throughput.TreeHasher
def new (m : Mode) : Result blincs_verify.K := match m with
  | .Keyed k => .ok k
  | _ => .fail .panic
abbrev on_this_core := blincs_verify.blake3_servil_core.throughput.TreeHasher.on_this_core
abbrev compress_at := lib.compress
abbrev compress_many_at_trunc16 {n : Usize} := lib.many (n := n)
abbrev compress_many_32_sequential_trunc16 := acc.seq32
abbrev compress_counter_range := acc.consecutive
abbrev compress_chains_16_trunc16 := acc.chains
abbrev compress_chains_16_strided_trunc16 := acc.strided
end throughput.TreeHasher
end blake3_servil_core
end rust_farms
