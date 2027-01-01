/-
  BlincsHost/FunsExternal.lean — Universally quantified `blake3_servil_core` (`0.21.0`)
  public API hooks (`Blake3CoreHost extends Blake3CoreSignHost`) + direct forwarding of
  all `blincs_verify::*` items to live-extracted `BlincsVerify.Funs` + constructive Rust
  `core`/`alloc`/`std` primitives on the `--features std` host wide-SIMD signer extraction.

  Zero custom axioms and zero `opaque` declarations.
-/
import Aeneas
import BlincsVerify.Funs
import BlincsSigner.FunsExternal
import BlincsHost.Types
open Aeneas Aeneas.Std Result ControlFlow Error

/-- Exact namespace transport from host-extracted `blake3_servil_core.Mode` to verifier `Mode`. -/
def blincsHostToVerifyMode :
    BlincsHost.blincs.blake3_servil_core.Mode → blincs_verify.blake3_servil_core.Mode
  | .Plain => .Plain
  | .Keyed k => .Keyed k
  | .DeriveKey s => .DeriveKey s
  | .DeriveKeyWith ck => .DeriveKeyWith ck

/-- Universally quantified host interface extending `Blake3CoreSignHost` with the 1 additional
    public `blake3-servil-core` (`0.21.0`) batch API invoked by host wide-SIMD signing loops:
    - `Compressor::compress_many_32_sequential_trunc16` -/
class Blake3CoreHost extends Blake3CoreSignHost where
  compressor_compress_many_32_sequential_trunc16 :
    _root_.blake3_servil_core.throughput.Compressor →
    Slice (Array Std.U8 32#usize) → Std.U64 →
    Slice (Array Std.U8 16#usize) → Result (Slice (Array Std.U8 16#usize))

namespace BlincsHost
namespace blincs

/-- Exact mathematical identity for `core::hint::black_box` (optimization barrier only). -/
def core.hint.black_box {T : Type _} (x : T) : Result T := ok x

/-- Constructive exact model of `core::slice::as_flattened` (`&[[T; N]] -> &[T]`). -/
def core.slice.SliceArray.as_flattened {T : Type _} {N : Std.Usize}
    (s : Slice (Array T N)) : Result (Slice T) :=
  _root_.blincs_verify.core.slice.SliceArray.as_flattened s

/-- Constructive exact model of `core::slice::as_chunks::<N>` (`&[T] -> (&[[T; N]], &[T])`). -/
def core.slice.Slice.as_chunks {T : Type _} (N : Std.Usize)
    (s : Slice T) : Result ((Slice (Array T N)) × (Slice T)) :=
  _root_.blincs_verify.core.slice.Slice.as_chunks N s

/-- Constructive model of `core::slice::as_chunks_mut::<N>`. -/
def core.slice.Slice.as_chunks_mut {T : Type _} (N : Std.Usize)
    (s : Slice T) :
    Result (((Slice (Array T N)) × (Slice T)) ×
      (((Slice (Array T N)) × (Slice T)) → Slice T)) :=
  _root_.blincs.core.slice.Slice.as_chunks_mut N s

/-- Constructive model of `core::slice::as_flattened_mut`. -/
def core.slice.SliceArray.as_flattened_mut {T : Type _} {N : Std.Usize}
    (s : Slice (Array T N)) : Result ((Slice T) × (Slice T → Slice (Array T N))) :=
  _root_.blincs.core.slice.SliceArray.as_flattened_mut s

/-- Constructive crash-only model of `std::process::abort` (`fail .panic`). -/
def std.process.abort : Result Never := fail .panic

/-- Constructive exact model of `alloc::vec::Vec::into_boxed_slice`. -/
def alloc.vec.Vec.into_boxed_slice {T : Type _} (_A : Type _)
    (v : alloc.vec.Vec T) : Result (Slice T) :=
  ok (Slice.from v.val v.property)

/-- Transport a host-extracted `VerifyBackend` dictionary to live-extracted `BlincsVerify`. -/
def toVerifyBackend {B : Type _}
    (inst : blincs_verify.backend.VerifyBackend B) :
    _root_.blincs_verify.backend.VerifyBackend B where
  thash16_in16 := inst.thash16_in16
  thash16_in32 := inst.thash16_in32
  thash16_in48 := inst.thash16_in48
  thash16_in64 := inst.thash16_in64
  thash32_in60 := inst.thash32_in60
  thash32_in64 := inst.thash32_in64
  vk_commit_24 := inst.vk_commit_24
  ct_eq_24 := inst.ct_eq_24
  thash16_in16_x11 := inst.thash16_in16_x11
  thash16_in32_x11 := inst.thash16_in32_x11
  thash16_in16_x22 := inst.thash16_in16_x22
  thash16_in16_x23 := inst.thash16_in16_x23
  thash16_quad64_x16 := inst.thash16_quad64_x16
  thash16_quad16_x4 := inst.thash16_quad16_x4
  hash_d_msg_framed := inst.hash_d_msg_framed

/-- Transport a host-extracted `ParsedHeader` to live-extracted `BlincsVerify`. -/
def toVerifyParsedHeader (h : blincs_verify.verified_path.ParsedHeader) :
    _root_.blincs_verify.verified_path.ParsedHeader where
  shape := h.shape
  p := h.p
  r := h.r

/-- Transport a live-extracted `BlincsVerify.ParsedHeader` to host-extracted `ParsedHeader`. -/
def fromVerifyParsedHeader (h : _root_.blincs_verify.verified_path.ParsedHeader) :
    blincs_verify.verified_path.ParsedHeader where
  shape := h.shape
  p := h.p
  r := h.r

section
set_option linter.concreteInstances false
variable [host : Blake3CoreHost]

abbrev blake3_servil_core.Hash.as_bytes :=
  host.hash_as_bytes
abbrev blake3_servil_core.throughput.Compressor.new (m : blake3_servil_core.Mode) :=
  host.compressor_new (blincsHostToVerifyMode m)
abbrev blake3_servil_core.throughput.Compressor.on_this_core :=
  host.compressor_on_this_core
abbrev blake3_servil_core.throughput.Compressor.compress_at :=
  host.compressor_compress_at
abbrev blake3_servil_core.throughput.Compressor.compress_many_at_trunc16 {N : Std.Usize} :=
  @host.compressor_compress_many_at_trunc16 N
abbrev blake3_servil_core.throughput.Compressor.compress_many_32_sequential_trunc16 :=
  host.compressor_compress_many_32_sequential_trunc16
abbrev blake3_servil_core.throughput.Compressor.compress_counter_range :=
  host.compressor_compress_counter_range
abbrev blake3_servil_core.throughput.Compressor.compress_chains_16_strided_trunc16 :=
  host.compressor_compress_chains_16_strided_trunc16

-- Direct forwarding of live-extracted `crates/blincs-verify` items:
abbrev blincs_verify.backend.hash_framed :=
  _root_.blincs_verify.backend.hash_framed
abbrev blincs_verify.backend.Blake3ServilBackend.Insts.Blincs_verifyBackendVerifyBackend.thash16_in16 :=
  _root_.blincs_verify.backend.Blake3ServilBackend.Insts.Blincs_verifyBackendVerifyBackend.thash16_in16
abbrev blincs_verify.backend.Blake3ServilBackend.Insts.Blincs_verifyBackendVerifyBackend.thash16_in32 :=
  _root_.blincs_verify.backend.Blake3ServilBackend.Insts.Blincs_verifyBackendVerifyBackend.thash16_in32
abbrev blincs_verify.backend.Blake3ServilBackend.Insts.Blincs_verifyBackendVerifyBackend.thash16_in48 :=
  _root_.blincs_verify.backend.Blake3ServilBackend.Insts.Blincs_verifyBackendVerifyBackend.thash16_in48
abbrev blincs_verify.backend.Blake3ServilBackend.Insts.Blincs_verifyBackendVerifyBackend.thash16_in64 :=
  _root_.blincs_verify.backend.Blake3ServilBackend.Insts.Blincs_verifyBackendVerifyBackend.thash16_in64
abbrev blincs_verify.backend.Blake3ServilBackend.Insts.Blincs_verifyBackendVerifyBackend.thash32_in60 :=
  _root_.blincs_verify.backend.Blake3ServilBackend.Insts.Blincs_verifyBackendVerifyBackend.thash32_in60
abbrev blincs_verify.backend.Blake3ServilBackend.Insts.Blincs_verifyBackendVerifyBackend.thash32_in64 :=
  _root_.blincs_verify.backend.Blake3ServilBackend.Insts.Blincs_verifyBackendVerifyBackend.thash32_in64
abbrev blincs_verify.backend.Blake3ServilBackend.Insts.Blincs_verifyBackendVerifyBackend.vk_commit_24 :=
  _root_.blincs_verify.backend.Blake3ServilBackend.Insts.Blincs_verifyBackendVerifyBackend.vk_commit_24
abbrev blincs_verify.backend.Blake3ServilBackend.Insts.Blincs_verifyBackendVerifyBackend.ct_eq_24 :=
  _root_.blincs_verify.backend.Blake3ServilBackend.Insts.Blincs_verifyBackendVerifyBackend.ct_eq_24
abbrev blincs_verify.backend.Blake3ServilBackend.Insts.Blincs_verifyBackendVerifyBackend.thash16_in16_x11 :=
  _root_.blincs_verify.backend.Blake3ServilBackend.Insts.Blincs_verifyBackendVerifyBackend.thash16_in16_x11
abbrev blincs_verify.backend.Blake3ServilBackend.Insts.Blincs_verifyBackendVerifyBackend.thash16_in32_x11 :=
  _root_.blincs_verify.backend.Blake3ServilBackend.Insts.Blincs_verifyBackendVerifyBackend.thash16_in32_x11
abbrev blincs_verify.backend.Blake3ServilBackend.Insts.Blincs_verifyBackendVerifyBackend.thash16_in16_x22 :=
  _root_.blincs_verify.backend.Blake3ServilBackend.Insts.Blincs_verifyBackendVerifyBackend.thash16_in16_x22
abbrev blincs_verify.backend.Blake3ServilBackend.Insts.Blincs_verifyBackendVerifyBackend.thash16_in16_x23 :=
  _root_.blincs_verify.backend.Blake3ServilBackend.Insts.Blincs_verifyBackendVerifyBackend.thash16_in16_x23
abbrev blincs_verify.backend.Blake3ServilBackend.Insts.Blincs_verifyBackendVerifyBackend.thash16_quad64_x16 :=
  _root_.blincs_verify.backend.Blake3ServilBackend.Insts.Blincs_verifyBackendVerifyBackend.thash16_quad64_x16
abbrev blincs_verify.backend.Blake3ServilBackend.Insts.Blincs_verifyBackendVerifyBackend.thash16_quad16_x4 :=
  _root_.blincs_verify.backend.Blake3ServilBackend.Insts.Blincs_verifyBackendVerifyBackend.thash16_quad16_x4
abbrev blincs_verify.backend.Blake3ServilBackend.Insts.Blincs_verifyBackendVerifyBackend.hash_d_msg_framed :=
  _root_.blincs_verify.backend.Blake3ServilBackend.Insts.Blincs_verifyBackendVerifyBackend.hash_d_msg_framed

abbrev blincs_verify.coding.parse_selector := _root_.blincs_verify.coding.parse_selector
abbrev blincs_verify.coding.wots_mt_unrank := _root_.blincs_verify.coding.wots_mt_unrank
abbrev blincs_verify.shape.N : Result Std.Usize := ok _root_.blincs_verify.shape.N
abbrev blincs_verify.shape.FORS_K : Result Std.Usize := ok _root_.blincs_verify.shape.FORS_K
abbrev blincs_verify.shape.FORS_A : Result Std.Usize := ok _root_.blincs_verify.shape.FORS_A
abbrev blincs_verify.shape.FORS_SECTION_LEN : Result Std.Usize := _root_.blincs_verify.shape.FORS_SECTION_LEN
abbrev blincs_verify.shape.WOTS_LEN : Result Std.Usize := ok _root_.blincs_verify.shape.WOTS_LEN
abbrev blincs_verify.shape.WOTS_LAYER_LEN : Result Std.Usize := _root_.blincs_verify.shape.WOTS_LAYER_LEN
abbrev blincs_verify.shape.BASE_HEADER_LEN : Result Std.Usize := ok _root_.blincs_verify.shape.BASE_HEADER_LEN
abbrev blincs_verify.shape.MAX_CTX_LEN : Result Std.Usize := ok _root_.blincs_verify.shape.MAX_CTX_LEN
abbrev blincs_verify.shape.SALT_LEN : Result Std.Usize := ok _root_.blincs_verify.shape.SALT_LEN
abbrev blincs_verify.shape.t_kdf := _root_.blincs_verify.shape.t_kdf
abbrev blincs_verify.shape.t_wots_chain := _root_.blincs_verify.shape.t_wots_chain
abbrev blincs_verify.shape.t_wots_prf := _root_.blincs_verify.shape.t_wots_prf
abbrev blincs_verify.shape.t_wots_fold := _root_.blincs_verify.shape.t_wots_fold
abbrev blincs_verify.shape.t_ht_node := _root_.blincs_verify.shape.t_ht_node
abbrev blincs_verify.shape.t_fors_prf := _root_.blincs_verify.shape.t_fors_prf
abbrev blincs_verify.shape.t_fors_leaf := _root_.blincs_verify.shape.t_fors_leaf
abbrev blincs_verify.shape.t_fors_node := _root_.blincs_verify.shape.t_fors_node
abbrev blincs_verify.shape.Shape.from_bytes := _root_.blincs_verify.shape.Shape.from_bytes
abbrev blincs_verify.shape.Shape.sig_len := _root_.blincs_verify.shape.Shape.sig_len
abbrev blincs_verify.shape.Shape.to_bytes := _root_.blincs_verify.shape.Shape.to_bytes
abbrev blincs_verify.shape.Shape.layers := _root_.blincs_verify.shape.Shape.layers
abbrev blincs_verify.shape.Shape.height := _root_.blincs_verify.shape.Shape.height
abbrev blincs_verify.VerifyingKey.as_bytes := _root_.blincs_verify.VerifyingKey.as_bytes

def blincs_verify.verified_path.parse_and_validate_header (sig : Slice Std.U8) :
    Result (Option blincs_verify.verified_path.ParsedHeader) := do
  let opt ← _root_.blincs_verify.verified_path.parse_and_validate_header sig
  ok (opt.map fromVerifyParsedHeader)

def blincs_verify.verified_path.reconstruct_root_from_x_with {B : Type _}
    (inst : blincs_verify.backend.VerifyBackend B)
    (hdr : blincs_verify.verified_path.ParsedHeader)
    (x : Array Std.U8 32#usize) (sig : Slice Std.U8) : Result (Array Std.U8 16#usize) :=
  _root_.blincs_verify.verified_path.reconstruct_root_from_x_with
    (toVerifyBackend inst) (toVerifyParsedHeader hdr) x sig

def blincs_verify.verified_path.derive_k_msg_with {B : Type _}
    (inst : blincs_verify.backend.VerifyBackend B)
    (p : Array Std.U8 32#usize) (vk : Array Std.U8 24#usize)
    (r : Array Std.U8 32#usize) (sh : blincs_verify.shape.Shape) : Result (Array Std.U8 32#usize) :=
  _root_.blincs_verify.verified_path.derive_k_msg_with (toVerifyBackend inst) p vk r sh

def blincs_verify.verified_path.derive_x_with {B : Type _}
    (inst : blincs_verify.backend.VerifyBackend B)
    (p : Array Std.U8 32#usize) (d_msg : Array Std.U8 32#usize)
    (r : Array Std.U8 32#usize) : Result (Array Std.U8 32#usize) :=
  _root_.blincs_verify.verified_path.derive_x_with (toVerifyBackend inst) p d_msg r

def blincs_verify.verified_path.hash_d_msg_framed_with {B : Type _}
    (inst : blincs_verify.backend.VerifyBackend B)
    (k_msg : Array Std.U8 32#usize) (ctx msg : Slice Std.U8) : Result (Array Std.U8 32#usize) :=
  _root_.blincs_verify.verified_path.hash_d_msg_framed_with (toVerifyBackend inst) k_msg ctx msg

def blincs_verify.verified_path.compute_vk_with {B : Type _}
    (inst : blincs_verify.backend.VerifyBackend B)
    (p : Array Std.U8 32#usize) (root : Array Std.U8 16#usize)
    (shape4 : Array Std.U8 4#usize) : Result (Array Std.U8 24#usize) :=
  _root_.blincs_verify.verified_path.compute_vk_with (toVerifyBackend inst) p root shape4

def blincs_verify.verified_path.fold11_with {B : Type _}
    (inst : blincs_verify.backend.VerifyBackend B)
    (p : Array Std.U8 32#usize) (j : Std.U64)
    (roots : Array (Array Std.U8 16#usize) 11#usize) : Result (Array Std.U8 16#usize) :=
  _root_.blincs_verify.verified_path.fold11_with (toVerifyBackend inst) p j roots

end

end blincs
end BlincsHost
