module
public import BlincsVerify.Types
public import Selector.Funs
public import Compare.Funs
@[expose] public section
open Aeneas Aeneas.Std

/- Concrete Rust-core value semantics of `as_chunks` and `as_flattened`, the
   two slice views missing in this version of the Lean prelude. Last incomplete
   chunk is returned, not silently padded. Zero size / overflow fail. -/
namespace Views
def block {T : Type u} (n : Usize) (s : Slice T) (i : Fin (s.val.length / n.val)) :
    Std.Array T n :=
  .from ((s.val.drop (i.val * n.val)).take n.val) (by
    have h := Nat.mul_le_mul_right n.val i.isLt
    have h' := Nat.div_mul_le_self s.val.length n.val
    rw [Nat.succ_mul] at h
    simp only [List.length_take, List.length_drop]; omega)

def chunks {T : Type u} (n : Usize) (s : Slice T) : Slice (Std.Array T n) :=
  .from (List.ofFn (block n s)) (by
    rw [List.length_ofFn]; exact Nat.le_trans (Nat.div_le_self ..) s.property)

def tail {T : Type u} (n : Usize) (s : Slice T) : Slice T :=
  .from (s.val.drop (s.val.length / n.val * n.val)) (by
    rw [List.length_drop]; exact Nat.le_trans (Nat.sub_le ..) s.property)
end Views

def core.slice.Slice.as_chunks {T : Type u} (n : Usize) (s : Slice T) :
    Result (Slice (Std.Array T n) × Slice T) :=
  if n.val = 0 then .fail .panic else .ok (Views.chunks n s, Views.tail n s)

def core.slice.SliceArray.as_flattened {T : Type u} {n : Usize} (s : Slice (Std.Array T n)) :
    Result (Slice T) :=
  let l := (s.val.map Std.Array.val).flatten
  if h : l.length ≤ Usize.max then .ok (.from l h) else .fail .panic

/- Aeneas translates mutable and shared Iterator instances to different Rust
   borrow types. Link the separately extracted mutable specialization here. -/
namespace blincs_verify
abbrev parse_selector := selector.parse_selector

abbrev K := Std.Array U8 32#usize
abbrev Block := Std.Array U8 16#usize

/- External calls, with all arguments, return errors and scratch threading.
   NO default instance. Theorems must quantify over implementations. The keyed
   engine is observed at its key and the Hash at its 32 bytes; initialization,
   dispatch, key selection, equality and byte access are value-level models. -/
class Engine where
  init : Result Unit
  compress : K → Slice U8 → U64 → Result K
  hash : K → Slice U8 → Result K
  many : {n : Usize} → K → Slice (Std.Array U8 n) → Slice U64 → Slice Block → Result (Slice Block)
  ascend : K → Block → Slice Block → U32 → U64 → U64 → Result Block
  forest : K → Slice Block → Usize → Usize → Slice U32 → Option (Slice U64) →
    Slice U64 → U64 → Slice Block → Result (Slice Block)
  wots : WotsVerifyScratch → K → U8 → U32 → U16 → Block → Slice U8 →
    Result (Block × WotsVerifyScratch)

variable [B : Engine]
abbrev verify_wots_slice_with := B.wots
namespace blake3_servil_core
abbrev «initialize» := B.init
def convenience.hash_with (m : Mode) (s : Slice U8) : Result K :=
  match m with
  | .Keyed k => B.hash k s
  | _ => .fail .panic

def Hash.from_bytes (x : K) : Result K := .ok x
def Hash.as_bytes (x : K) : Result K := .ok x
/- Real 0.20 Rust PartialEq; its comparison leaf runs the functional
   interpretation of the AArch64 template. `Digest.compared` proves its law. -/
abbrev Hash.Insts.CoreCmpPartialEqArrayU832.eq :=
  rust_compare.blake3_servil_core.Hash.Insts.CoreCmpPartialEqArrayU832.eq
namespace throughput.TreeHasher
def new (m : Mode) : Result K :=
  match m with
  | .Keyed k => .ok k
  | _ => .fail .panic
def on_this_core (k : K) : Result K := .ok k
abbrev compress_at := B.compress
abbrev compress_many_at_trunc16 {n : Usize} := B.many (n := n)
abbrev compress_merkle_path_trunc16 := B.ascend
abbrev compress_merkle_paths_trunc16 := B.forest
end throughput.TreeHasher
end blake3_servil_core
end blincs_verify
