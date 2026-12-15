module
public import Startup.Types
@[expose] public section
open Aeneas Aeneas.Std Result
namespace rust_startup

abbrev Order := core.sync.atomic.Ordering
abbrev CAS (T : Type) := T → T → Order → Order → Result (core.result.Result T T)

/-- Observations at the runtime boundary. No implicit assumption that the
    platform is already installed. Different replies to different attempts
    would need a stateful runtime model, not asserted here. -/
class Signals where
  load : Order → Result U16
  publish : CAS U16
  pid : Result I32
  enter : CAS U64
  finish : U64 → Order → Result Unit
  checks : Result (platform.Platform × Usize)

/-- The ONLY transmute in this slice is u8 to this repr(u8) enum. Values
    other than a legal tag are outside the model; the proofs exclude reaching
    them. This is not a model assigning Rust semantics to an invalid value. -/
class ByteTag (T : Type) where
  decode : U8 → Result T

instance : ByteTag platform.Platform where
  decode x := if x = 6#u8 then ok .NEON else if x = 7#u8 then ok .SME2 else fail .panic

def core.intrinsics.transmute (D : Type) [ByteTag D] (x : U8) : Result D := ByteTag.decode x

def core.mem.forget {T : Type} (_ : T) := ok ()

def core.sync.atomic.AtomicU64Align8U64.new (v : U64) : Result U64 := ok v
def core.sync.atomic.AtomicU16Align2U16.new (v : U16) : Result U16 := ok v

variable [env : Signals]
def core.sync.atomic.AtomicU16Align2U16.load (_ : U16) := env.load
def core.sync.atomic.AtomicU16Align2U16.compare_exchange_weak (_ : U16) := env.publish
def core.sync.atomic.AtomicU64Align8U64.compare_exchange (_ : U64) := env.enter
def core.sync.atomic.AtomicU64Align8U64.store (_ : U64) := env.finish
abbrev self_test.ensure_slow.getpid := env.pid
abbrev self_test.run_checks := env.checks

/- Force failure on out-of-scope paths. The checked uncontended paths do not
   take the wait branch or drop the `Failed` panic guard. -/
def self_test.ensure_slow.usleep (_ : U32) : Result I32 := fail .panic
def self_test.Failed.Insts.CoreOpsDropDrop.drop (_ : self_test.Failed) : Result self_test.Failed := fail .panic
end rust_startup
