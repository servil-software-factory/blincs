module
public import Intake.Types
public import Compare.Funs
public import Host.Funs
public import BlincsVerify.Funs
@[expose] public section
open Aeneas Aeneas.Std
namespace rust_intake

-- The extracted 0.20 Hash comparison, not a key-equality oracle.
abbrev blake3_servil_core.Hash.Insts.CoreCmpPartialEqArrayU832.eq :=
  rust_compare.blake3_servil_core.Hash.Insts.CoreCmpPartialEqArrayU832.eq

/-- `initialize` is shared by the two callers. The two WOTS kernels are not. -/
class Board where
  main : _root_.blincs_verify.Engine
  small : _root_.blincs_verify.Engine
variable [api : Board]
abbrev blake3_servil_core.«initialize» := api.main.init

def blincs.SignetId.verify (s : blincs.SignetId) (m : Slice U8) (y : blincs.Imprint) :=
  @rust_host.SignetId.verify api.main { bytes := s.bytes } m y

def blincs_verify.SignetId.verify (s : blincs_verify.SignetId) (m : Slice U8) (y : Std.Array U8 6656#usize) :=
  @_root_.blincs_verify.SignetId.verify api.small { bytes := s.bytes } m y
end rust_intake
