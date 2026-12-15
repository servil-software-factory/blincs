module
public import Host.Types
@[expose] public section
open Aeneas Aeneas.Std

namespace rust_host

/-- The three remaining std signer boundaries. All Rust arguments are retained,
    including initial wire contents and the actual cache carried by the handle. -/
class Workers where
  make : params.SecretKey → blincs_verify.K → Result one_time.TopCache
  fors : params.SecretKey → params.PublicKey → U32 → Std.Array U16 16#usize →
    Imprint → Result (blincs_verify.Block × Imprint)
  trees : params.SecretKey → params.PublicKey → one_time.TopCache → params.HtCoords →
    blincs_verify.Block → Imprint → Result Imprint

variable [lib : blincs_verify.Engine] [ops : Workers]
abbrev one_time.build_top_cache := ops.make
abbrev few_time.fors_sign_host := ops.fors
abbrev one_time.sign_hypertree_host := ops.trees

def randomness.Randomness.draw (answer : _root_.randomness.Randomness) := answer

/-- The same root crate's actual extracted selector, in its separate IterMut slice. -/
def coding.parse_selector (x : blincs_verify.K) : Result coding.Selector := do
  let s ← blincs.coding.parse_selector x
  .ok ⟨s.fors_idx,s.j⟩

/-- A value isomorphism (all six fields), NOT an identification of the algorithms.
    Which WOTS function supplies `lib.wots` must be justified separately for host. -/
def pack (s : one_time.WotsVerifyScratch) : blincs_verify.WotsVerifyScratch :=
  { endpoints := s.endpoints, w_a := s.w_a, w_b := s.w_b, w_ctr := s.w_ctr, mid16 := s.mid16, mid4 := s.mid4 }
def unpack (s : blincs_verify.WotsVerifyScratch) : one_time.WotsVerifyScratch :=
  { endpoints := s.endpoints, w_a := s.w_a, w_b := s.w_b, w_ctr := s.w_ctr, mid16 := s.mid16, mid4 := s.mid4 }

def one_time.verify_wots_layer_with (sc : one_time.WotsVerifyScratch) (eng : engine.HashEngine)
    (layer : U8) (tree : U32) (leaf : U16) (m : blincs_verify.Block) (v : Slice U8) :
    Result (blincs_verify.Block × one_time.WotsVerifyScratch) := do
  let (pk,sc') ← lib.wots (pack sc) eng.hasher layer tree leaf m v
  .ok (pk,unpack sc')

namespace blake3_servil_core
abbrev «initialize» := lib.init
abbrev Hash.as_bytes := blincs_verify.blake3_servil_core.Hash.as_bytes
abbrev Hash.from_bytes := blincs_verify.blake3_servil_core.Hash.from_bytes
abbrev Hash.Insts.CoreCmpPartialEqArrayU832.eq :=
  blincs_verify.blake3_servil_core.Hash.Insts.CoreCmpPartialEqArrayU832.eq
namespace throughput.TreeHasher
def new (m : Mode) : Result blincs_verify.K :=
  match m with
  | .Keyed k => .ok k
  | _ => .fail .panic
abbrev on_this_core := blincs_verify.blake3_servil_core.throughput.TreeHasher.on_this_core
abbrev hash := lib.hash
abbrev compress_at := lib.compress
abbrev compress_many_at_trunc16 {n : Usize} := lib.many (n := n)
abbrev compress_merkle_path_trunc16 := lib.ascend
abbrev compress_merkle_paths_trunc16 := lib.forest
end throughput.TreeHasher
end blake3_servil_core
end rust_host
