module
public import Cache.Funs
public import Wave.FunsExternal
@[expose] public section
open Aeneas Aeneas.Std

def U16.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from (x : Usize) :=
  core.num.tryFromUScalar .U16 x

/- The complete chunks, any final remainder and a writeback. In the proofs,
   writes have exactly the old length, and the overflow fallback is unreachable. -/
def core.slice.Slice.as_chunks_mut {T : Type u} (n : Usize) (s : Slice T) :
    Result (((Slice (Std.Array T n)) × (Slice T)) ×
      (((Slice (Std.Array T n)) × (Slice T)) → Slice T)) :=
  if n.val = 0 then .fail .panic
  else
    let back : (Slice (Std.Array T n) × Slice T) → Slice T := fun (c, t) =>
      let flat := (c.val.map Std.Array.val).flatten ++ t.val
      if h : flat.length ≤ Usize.max then .from flat h else s
    .ok ((Views.chunks n s, Views.tail n s), back)

def core.slice.SliceArray.as_flattened_mut {T : Type u} {n : Usize} (s : Slice (Std.Array T n)) :
    Result ((Slice T) × (Slice T → Slice (Std.Array T n))) :=
  let l := (s.val.map Std.Array.val).flatten
  if h : l.length ≤ Usize.max then
    let back : Slice T → Slice (Std.Array T n) := fun flat =>
      if n.val = 0 then s else Views.chunks n flat
    .ok (.from l h, back)
  else .fail .panic

/-- Four additional vector services in the signer. Retain error, slice length,
    lane-order and scratch semantics; no high-level WOTS, PRF or tree operation. -/
class VectorOps where
  seq32 : blincs_verify.K → Slice blincs_verify.K → U64 → Slice blincs_verify.Block →
    Result (Slice blincs_verify.Block)
  consecutive : blincs_verify.K → Slice U8 → U64 → Slice blincs_verify.K → Result (Slice blincs_verify.K)
  chains : blincs_verify.K → Slice blincs_verify.Block → Slice U64 → U32 → Slice blincs_verify.Block →
    Result (Slice blincs_verify.Block)
  strided : blincs_verify.K → Slice blincs_verify.Block → U64 → U32 → U32 → Slice blincs_verify.Block →
    Result (Slice blincs_verify.Block)
