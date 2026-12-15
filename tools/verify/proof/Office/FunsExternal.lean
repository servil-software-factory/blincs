module
public import Office.Types
@[expose] public section
open Aeneas Aeneas.Std Result
namespace rust_office

/- Aeneas's Zip dictionary models two shared iterators, with no writeback.
   This specialization uses the prelude's actual IterMut.next and Iter.next,
   called left then right. The shared item has no backwards contribution.
   Both iterators here have length eight. -/
namespace core.iter
open Aeneas.Std.core.iter
structure traits.iterator.Iterator (I : Type u) (T : Type v) where
  next : I → Result (Option T × I × (I → Option T → I))

@[trait_default] def traits.iterator.Iterator.zip.trait_default {I T J U X : Type _}
    (_ : traits.iterator.Iterator I T) (d : Aeneas.Std.core.iter.traits.collect.IntoIterator X U J)
    (it : I) (s : X) : Result (adapters.zip.Zip I J × (adapters.zip.Zip I J → I)) := do
  let jt ← d.into_iter s
  ok (⟨it,jt⟩,fun z => z.fst)

def adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next {I T J U : Type _}
    (l : traits.iterator.Iterator I T) (r : Aeneas.Std.core.iter.traits.iterator.Iterator J U)
    (s : adapters.zip.Zip I J) : Result (Option (T × U) × adapters.zip.Zip I J ×
      (adapters.zip.Zip I J → Option (T × U) → adapters.zip.Zip I J)) := do
  let (a,i,f) ← l.next s.fst
  let back := fun (z : adapters.zip.Zip I J) (v : Option (T × U)) =>
    { z with fst := f z.fst (v.map Prod.fst) }
  match a with
  | none => ok (none,⟨i,s.snd⟩,back)
  | some x =>
    let (b,j) ← r.next s.snd
    match b with
    | none => ok (none,⟨i,j⟩,back)
    | some y => ok (some (x,y),⟨i,j⟩,back)
end core.iter

/- The ChunksExactMut value model used by BLAKE3's Encode proof. A
   writeback replaces just this loan in the buffer left by later loans. -/
def core.slice.Slice.chunks_exact_mut {T : Type} (s : Slice T) (w : Usize) :
    Result (core.slice.iter.ChunksExactMut T × (core.slice.iter.ChunksExactMut T → Slice T)) :=
  if w.val = 0 then fail .panic else ok (⟨s,w.val,0⟩,fun it => it.buf)

def window {T : Type} (s : Slice T) (i w : Nat) : Slice T :=
  .from ((s.val.drop i).take w) (by
    rw [List.length_take,List.length_drop]
    exact le_trans (Nat.min_le_right ..) (le_trans (Nat.sub_le ..) s.property))

def core.slice.iter.ChunksExactMut.Insts.CoreIterTraitsIteratorIteratorMutASlice.next
    {T : Type} (it : core.slice.iter.ChunksExactMut T) :
    Result (Option (Slice T) × core.slice.iter.ChunksExactMut T ×
      (core.slice.iter.ChunksExactMut T → Option (Slice T) → core.slice.iter.ChunksExactMut T)) :=
  if it.offset + it.width ≤ it.buf.val.length then
    let back (rest : core.slice.iter.ChunksExactMut T) (value : Option (Slice T)) :=
      match value with
      | none => rest
      | some chunk => { rest with buf := rest.buf.setSlice! it.offset chunk.val }
    ok (some (window it.buf it.offset it.width), {it with offset := it.offset + it.width}, back)
  else ok (none,it,fun rest _ => rest)

abbrev Words := Std.Array U32 8#usize
abbrev Block := Std.Array U8 16#usize
abbrev Arch := platform.Platform

/-- Inputs to the lower Rust wrapper slice. In particular the packed calls
    now receive eight CV words, a separate domain byte and a platform. No
    reconstructed client keys, fixed flags or assumed schedule at this level. -/
class Gears where
  ensure : Result Unit
  detected : Arch
  busy : Bool
  cold : Slice U8 → Words → U8 → Result Hash
  root : Slice U8 → Words → U8 → Result Hash
  chunk : Slice U8 → Words → U64 → U8 → U8 → Hash → Result Hash
  children : Slice U8 → Words → U64 → U8 → Result (Std.Array Hash 2#usize)
  parent : Words → Std.Array U8 64#usize → U8 → U64 → U8 → Result Words
  serial : Slice U8 → Words → U8 → Arch → Result Hash
  one : (n : Usize) → Slice U8 → U64 → Words → U8 → Arch → Result (Std.Array U8 n)
  many : {m n : Usize} → Slice (Std.Array U8 m) → Slice U64 → Words → U8 → Slice (Std.Array U8 n) →
    Arch → Result (Slice (Std.Array U8 n))
  seq32 : {n : Usize} → Slice (Std.Array U8 32#usize) → U64 → Words → U8 → Slice (Std.Array U8 n) →
    Arch → Result (Slice (Std.Array U8 n))
  counters : {n : Usize} → Slice U8 → U64 → Words → U8 → Slice (Std.Array U8 n) →
    Arch → Result (Slice (Std.Array U8 n))
  chains : Slice Block → Slice U64 → U32 → Words → U8 → Slice Block → Arch → Result (Slice Block)
  strided : Slice Block → U64 → U32 → U32 → Words → U8 → Slice Block → Arch → Result (Slice Block)
  path : Block → Slice Block → U32 → U64 → U64 → Words → U8 → Arch → Result Block
  paths : Slice Block → Usize → Usize → Slice U32 → Option (Slice U64) → Slice U64 → U64 →
    Words → U8 → Slice Block → Arch → Result (Slice Block)

variable [io : Gears]

def core.mem.maybe_uninit.MaybeUninit.uninit (T : Type _) : Result (Option T) := ok none
def core.mem.maybe_uninit.MaybeUninit.write {T : Type _} (_ : Option T) (x : T) : Result (T × (T → Option T)) :=
  ok (x,some)

/- Replies to relaxed operations on the advisory accelerator flag. The load
   may return either Boolean. The theorem holds for every per-call choice. -/
def core.sync.atomic.AtomicBoolAlign1U8.new (b : Bool) : Result platform.Busy := ok b
def core.sync.atomic.AtomicBoolAlign1U8.load (_ : platform.Busy) (_ : core.sync.atomic.Ordering) := ok io.busy
def core.sync.atomic.AtomicBoolAlign1U8.store (_ : platform.Busy) (_ : Bool) (_ : core.sync.atomic.Ordering) := ok ()

def platform.Platform.detect := ok io.detected
abbrev self_test.ensure := io.ensure
abbrev hash_serial_cold := io.cold
abbrev hash_one_block_root := io.root
abbrev hash_serial_on := io.serial
abbrev neon_hybrid.hash_chunk_slice_unrolled := io.chunk
abbrev neon_hybrid.hash_two_chunks_unrolled := io.children
abbrev neon_hybrid.compress_in_place_unrolled := io.parent
/- Only Mode.Keyed is in scope. Invoking the key-derivation context is fatal. -/
def throughput.context_key (_ : Str) : Result ContextKey := .fail .panic

namespace ffi_packed
abbrev compress_one_at := io.one
abbrev compress_many_at_on {N OUT : Usize} := io.many (m := N) (n := OUT)
abbrev compress_many_32_seq_on {OUT : Usize} := io.seq32 (n := OUT)
abbrev compress_counter_range_on {OUT : Usize} := io.counters (n := OUT)
abbrev compress_chains_16_on := io.chains
abbrev compress_chains_16_strided_on := io.strided
abbrev compress_merkle_path_on := io.path
abbrev compress_merkle_paths_on := io.paths
end ffi_packed
end rust_office
