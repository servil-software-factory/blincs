module
public import Streams.Types
@[expose] public section
open Aeneas Aeneas.Std
namespace rust_streams

abbrev Key := blincs_verify.K
abbrev State := blake3_servil_core.incremental.Hasher
abbrev Digest := Key → List U8 → Result Key

/-- The only new hash service is the incremental finalize result. The
    other slots are filled by the host workers in the corresponding profile.
    No slot for any sink operation, pass, comparison or streaming method. -/
class Calls where
  init : Result Unit
  digest : Digest
  salt : rust_host.params.SecretKey → Key → Result Key
  message : rust_host.params.PublicKey → Key → Result Key
  final : rust_host.params.PublicKey → Key → Result Key
  sign : rust_host.Signet → Key → Key → Result rust_host.Imprint
  split : rust_host.SignetId → Result (Key × blincs_verify.Block)
  first : Result U64
  last : Result U64
  compress : Key → Slice U8 → U64 → Result Key
  check : rust_host.engine.HashEngine → blincs_verify.Block → Key → rust_host.Imprint → Result Bool

/-- Aeneas returns the mutated sink *and* a writeback for its inner loans.
    The generic library Fn and FnMut types lack both. Only the descriptors
    used for producers here are specialized. FnOnce is not a feed site. -/
structure FeedMut (F : Type u) (A : Type v) (B : Type w) where
  FnOnceInst : core.ops.function.FnOnce F A B
  call_mut : F → A → Result (B × F × A × (A → A))

structure FeedFn (F : Type u) (A : Type v) (B : Type w) where
  FnMutInst : FeedMut F A B
  call : F → A → Result (B × A × (A → A))

-- A shared reference delegates to `Fn::call`, without changing the
-- reference itself. Both the resulting sink and its writeback pass through.
namespace Shared0F.Insts
variable {A : Type u} {F : Type v} {B : Type w}

def CoreOpsFunctionFnOnce.call_once (inst : FeedFn F A B) (f : F) (a : A) : Result B := do
  let (x,_,_) ← inst.call f a
  .ok x

def CoreOpsFunctionFnMut.call_mut (inst : FeedFn F A B) (f : F) (a : A) :
    Result (B × F × A × (A → A)) := do
  let (x,s,back) ← inst.call f a
  .ok (x,f,s,back)

def CoreOpsFunctionFn.call (inst : FeedFn F A B) := inst.call
end Shared0F.Insts

def core.option.Option.and_then {T : Type u} {U : Type v} {F : Type w}
    (inst : core.ops.function.FnOnce F T (Option U)) (o : Option T) (f : F) : Result (Option U) :=
  match o with
  | none => .ok none
  | some x => inst.call_once f x

def core.result.Result.ok {T : Type u} {E : Type v} : core.result.Result T E → Result (Option T)
  | .Ok x => .ok (some x)
  | .Err _ => .ok none

/-- A shared slice iterator from `chunks`, not `chunks_exact`: return a
    final short region, never an empty one. -/
def core.slice.Slice.chunks {T : Type u} (s : Slice T) (width : Usize) : Result (core.slice.iter.Chunks T) :=
  if width.val = 0 then .fail .panic else .ok ⟨s,width⟩

def front {T : Type u} (s : Slice T) (n : Nat) : Slice T :=
  .from (s.val.take n) (by rw [List.length_take]; exact (min_le_right ..).trans s.property)

def tail {T : Type u} (s : Slice T) (n : Nat) : Slice T :=
  .from (s.val.drop n) (by rw [List.length_drop]; exact (Nat.sub_le ..).trans s.property)

def core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next {T : Type u}
    (it : core.slice.iter.Chunks T) : Result (Option (Slice T) × core.slice.iter.Chunks T) :=
  if it.rest.val.length = 0 then .ok (none,it)
  else .ok (some (front it.rest it.width.val),⟨tail it.rest it.width.val,it.width⟩)

/- Value interpretation of the borrowed BLAKE3 handle. A legal update
    appends the supplied slice once; an excessive update cannot succeed.
    The BLINCS caller must prove that it never makes such an update. -/
namespace blake3_servil_core.incremental.Hasher

def new (m : blake3_servil_core.Mode) (hint : Option U64) : Result State :=
  match m,hint with
  | .Keyed k,none => .ok ⟨k,[]⟩
  | _,_ => .fail .panic

def update (h : State) (s : Slice U8) : Result (State × (State → State)) :=
  if h.seen.length + s.val.length < 2^64 then .ok (⟨h.key,h.seen ++ s.val⟩,id) else .fail .panic
end blake3_servil_core.incremental.Hasher

def randomness.Randomness.draw (answer : _root_.randomness.Randomness) := answer

def toHost (s : Signet) : rust_host.Signet :=
  ⟨s.seed,⟨s.sk.sk_seed,s.sk.sk_prf⟩,⟨s.pk.p,s.pk.root⟩,⟨s.top_cache.nodes⟩⟩

variable [svc : Calls]
def params.SecretKey.derive_k_salt (sk : params.SecretKey) := svc.salt ⟨sk.sk_seed,sk.sk_prf⟩
def params.PublicKey.derive_k_msg (pk : params.PublicKey) := svc.message ⟨pk.p,pk.root⟩
def params.PublicKey.finalize_h_msg (pk : params.PublicKey) := svc.final ⟨pk.p,pk.root⟩
def Signet.sign_from_r_x (s : Signet) := svc.sign (toHost s)
def SignetId.split (s : SignetId) := svc.split ⟨s.bytes⟩
abbrev params.t_k_msg := svc.first
abbrev params.t_h_msg_fin := svc.last
def one_time.verify_core (eng : engine.HashEngine) := svc.check ⟨eng.hasher⟩

namespace blake3_servil_core
abbrev «initialize» := svc.init
def incremental.Hasher.finalize (h : State) := svc.digest h.key h.seen
abbrev Hash.as_bytes := blincs_verify.blake3_servil_core.Hash.as_bytes
abbrev Hash.from_bytes := blincs_verify.blake3_servil_core.Hash.from_bytes
abbrev Hash.Insts.CoreCmpPartialEqArrayU832.eq :=
  blincs_verify.blake3_servil_core.Hash.Insts.CoreCmpPartialEqArrayU832.eq

def throughput.TreeHasher.new : Mode → Result Key
  | .Keyed k => .ok k
  | _ => .fail .panic
abbrev throughput.TreeHasher.on_this_core := blincs_verify.blake3_servil_core.throughput.TreeHasher.on_this_core
abbrev throughput.TreeHasher.compress_at := svc.compress
end blake3_servil_core
end rust_streams
