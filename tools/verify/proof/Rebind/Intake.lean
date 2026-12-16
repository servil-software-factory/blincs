module
public import Intake.FunsExternal
public import Rel.Host
public import Rel.BlincsVerify
@[expose] public section
open Aeneas Aeneas.Std
namespace rust_intake.release

variable [api : Board]

def blincs.SignetId.verify (s : blincs.SignetId) (m : Slice U8) (y : blincs.Imprint) :=
  @rust_host.release.SignetId.verify api.main { bytes := s.bytes } m y

def blincs_verify.SignetId.verify (s : blincs_verify.SignetId) (m : Slice U8) (y : Std.Array U8 6656#usize) :=
  @_root_.blincs_verify.release.SignetId.verify api.small { bytes := s.bytes } m y

end rust_intake.release
