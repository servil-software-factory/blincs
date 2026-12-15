module
public import Blockgate.Types
public import Office.Funs
@[expose] public section
open Aeneas Aeneas.Std
namespace rust_blockgate

/-- Selectively expose the 0.20 one-block dispatch. No agreement assumed
    between `root`, `one`, and the general-purpose `long` reply. Platform
    detection returns a platform; startup is allowed to fail. -/
class Routes where
  ready : Result Unit
  station : platform.Platform
  root : Slice U8 → rust_office.Words → U8 → Result Hash
  one : (n : Usize) → Slice U8 → U64 → rust_office.Words → U8 → platform.Platform → Result (Std.Array U8 n)
  long : throughput.TreeHasher → Slice U8 → Result Hash

variable [gate : Routes]
abbrev self_test.ensure := gate.ready
def platform.Platform.detect : Result platform.Platform := .ok gate.station
abbrev hash_one_block_root := gate.root
abbrev throughput.TreeHasher.hash_long := gate.long
abbrev ffi_packed.compress_one_at := gate.one

/-- The constructor is from the dev `Office` extraction. When reading
    a release result, this is the explicit keyed constructor model. -/
def fromOffice (t : rust_office.throughput.TreeHasher) : throughput.TreeHasher :=
  ⟨⟨t.domain.key,t.domain.flags⟩,t.on_this_core⟩

def prepare (key : Hash) : Result throughput.TreeHasher := do
  let t ← rust_office.throughput.TreeHasher.new (.Keyed key)
  .ok (fromOffice t)
end rust_blockgate
