import Blincs.API
import Lean.Data.Json

/-! Native conformance executable, *not* linked into the command-line tool.
It is the only executable that feeds caller-specified signing coins. -/
namespace Blincs.Tests
open Lean B3

private def check (ok : Bool) (what : String) : IO Unit :=
  unless ok do throw (IO.userError s!"mismatch: {what}")

private def field [FromJson α] (j : Json) (k : String) : IO α :=
  IO.ofExcept (j.getObjValAs? α k)

private def entries (j : Json) (k : String) (n : Nat) : IO (Array Json) := do
  let a : Array Json ← field j k
  check (a.size == n) s!"{k} count"
  return a

private def digit (c : Char) : IO Nat := do
  if '0' ≤ c && c ≤ '9' then return c.toNat - '0'.toNat
  if 'a' ≤ c && c ≤ 'f' then return c.toNat - 'a'.toNat + 10
  throw (IO.userError "invalid hex")

private def bytes (j : Json) (k : String) : IO ByteArray := do
  let s : String ← field j k
  let mut hi := none
  let mut out := ByteArray.empty
  for c in s.toList do
    let x ← digit c
    match hi with
    | some h => out := out.push (16*h+x).toUInt8; hi := none
    | none => hi := some x
  check hi.isNone "odd hex length"
  return out

private def counter (j : Json) : IO UInt64 := do
  let s : String ← field j "counter_t_hex"
  check (s.startsWith "0x") "counter prefix"
  let mut n := 0
  for c in s.toList.drop 2 do n := n*16 + (← digit c)
  check (n < 2^58) "counter range"
  return n.toUInt64

private def payload (n : Nat) : ByteArray := ⟨(Array.range n).map (fun i => (i%251).toUInt8)⟩

def primitives (b3 kat : Json) : IO Unit := do
  let k := keyAt (← field (α := String) b3 "key").toUTF8 0
  for v in ← entries b3 "cases" 35 do
    let n ← field (α := Nat) v "input_len"
    let want ← bytes v "keyed_hash"
    check (buffer (keyed k (payload n)).bytes == want.extract 0 32) s!"BLAKE3 keyed vector {n}"
  for d in ← entries kat "domain_kats" 14 do
    let key := keyAt (← bytes d "key") 0
    let b ← bytes d "input"
    let mode : String ← field d "mode"
    let got ← match mode with
      | "xof" => pure (compress key (blockAt b 0) (← counter d) b.size.toUInt32 27)
      | "keyed" => pure (keyed key b)
      | _ => throw (IO.userError "unknown domain mode")
    check (buffer (got.bytes.take (← field d "out_len")) == (← bytes d "output")) "domain"
  for d in ← entries kat "chunk_kats" 5 do
    let key := keyAt (← bytes d "key") 0
    let got := keyed key (payload (← field d "msg_len"))
    check (buffer got.bytes == (← bytes d "output")) "chunk"
  let w : Json ← field kat "wots_mt_kat"
  let ds := Core.digits (rowAt (← bytes w "digest16") 0)
  check (ds.toList == (← field w "digits")) "WOTS-MT"
  IO.println "PASS 35 keyed BLAKE3 vectors (0..102400 bytes), 12 domains + 2 message calls, 5 chunks, WOTS-MT"

private def flip (b : ByteArray) (i : Nat) : IO ByteArray := do
  if h : i < b.size then return b.set i (b[i] ^^^ 1)
  throw (IO.userError "test offset out of range")

/-- The 29 negative checks per vector in the published reference. -/
private def negatives (pk msg sig : ByteArray) : IO Unit := do
  check (!verify (pk.extract 0 47) msg sig && !verify (pk.push 0) msg sig) "key length"
  check (!verify pk msg (sig.extract 0 6655) && !verify pk msg (sig.push 0)) "signature length"
  for i in [0,15,31,32,47,48,223,224,1500,3103,3104,4127,4128,4255,4256,5279,5280,5407,5408,6431,6432,6655] do
    check (!verify pk msg (← flip sig i)) s!"signature byte {i}"
  for i in [0,32] do check (!verify (← flip pk i) msg sig) s!"key byte {i}"
  let bad ← if msg.size == 0 then pure (msg.push 0) else flip msg 0
  check (!verify pk bad sig) "changed message"

private def aborts (r : Reply) : Bool := match r with | .abort => true | _ => false

private def failures (raw pk : ByteArray) : IO Unit := do
  for bad in [none, some (payload 63), some (payload 65)] do
    check (aborts (run .keygen bad)) "keygen entropy"
  for bad in [none, some (payload 31), some (payload 33)] do
    check (aborts (run (.sign raw pk .empty) bad)) "sign entropy"
  let draw := some (payload 32)
  for n in [63,65] do
    check (aborts (run (.publicKey (payload n)) none)) "malformed seed on import"
    check (aborts (run (.sign (payload n) pk .empty) draw)) "malformed seed on sign"
  for bad in [pk.push 0, pk.extract 0 47, ← flip pk 0, ← flip pk 32] do
    check (aborts (run (.sign raw bad .empty) draw)) "mismatched public key"
  IO.println "PASS 14 abort cases (draw failure, length, public-seed and root binding)"

def signatures (kat : Json) : IO Unit := do
  let raw ← bytes kat "keypair_seed"
  let pk ← bytes kat "pk"
  let .keypair raw' vk := run .keygen (some raw) | throw (IO.userError "keygen rejected")
  check (raw' == raw && vk == pk && vk.size == 48) "keygen bytes"
  let some s := Signer.ofSeed raw | throw (IO.userError "seed import failed")
  check (s.publicKey == pk) "imported public key"
  check (buffer s.sk.bytes == (← bytes kat "sk_seed")) "seed halves: secret"
  check (buffer s.p.bytes == (← bytes kat "P")) "seed halves: public"
  check (buffer s.top.root.bytes == (← bytes kat "root")) "L2 root"
  check (buffer (Core.wotsPk s.sk s.p 2 0 0).bytes == (← bytes kat "l2_leaf0")) "L2 leaf 0"
  check (buffer (Core.wotsPk s.sk s.p 2 0 1).bytes == (← bytes kat "l2_leaf1")) "L2 leaf 1"
  check (buffer (pair s.sk s.p.lo s.p.hi SlincsV2S1.tSkPrf).bytes == (← bytes kat "sk_prf")) "sk_prf"
  for v in ← entries kat "vectors" 3 do
    let m ← bytes v "msg_hex"
    let o ← bytes v "opt_rand"
    let want ← bytes v "sig_hex"
    let some coins := Wire.fixed 32 o | throw (IO.userError "coins length")
    let some cached := s.issue m coins | throw (IO.userError "cached sign rejected")
    let .bytes bs := run (.sign raw pk m) (some o) | throw (IO.userError "one-shot sign rejected")
    check (bs.size == 6656 && bs == want && cached == want) "complete signature"
    let .checked true := run (.verify pk m want) none | throw (IO.userError "KAT rejected")
    let r := Core.salt s.sk s.p (Wire.readSeed coins) m
    let (j,idx) := Core.challenge s.p r m
    let d := keyed (pair s.p r.lo r.hi SlincsV2S1.tKMsg) m
    let x := pair s.p d.lo d.hi SlincsV2S1.tHMsgFin
    check (buffer d.bytes == (← bytes v "D_msg") && buffer x.bytes == (← bytes v "digest32")) "digest"
    check (buffer r.bytes == (← bytes v "R") && j == (← field v "ht_idx")) "R and J"
    check (List.ofFn idx == (← field v "fors_indices")) "FORS indices"
    let some sv := SlincsV2EndToEnd.concreteDecSig bs.data.toList | throw (IO.userError "decode")
    let sig := Wire.readSig sv
    let f := Core.recoverForest s.p j idx sig
    let l0 := Core.recoverLayer s.p j 0 f sig
    let l1 := Core.recoverLayer s.p j 1 l0 sig
    check (buffer f.bytes == (← bytes v "fors_root")) "FORS root"
    check (buffer l0.bytes == (← bytes v "l0_root")) "L0 root"
    check (buffer l1.bytes == (← bytes v "l1_root")) "L1 root"
    negatives pk m bs
    IO.println s!"PASS {m.size}-byte message, cached and one-shot 6656-byte signatures, verify, 29 negatives"
  failures raw pk

end Blincs.Tests

def main (args : List String) : IO Unit := do
  let [b3, kat] := args | throw (IO.userError "expected BLAKE3 and BLINCS KAT files")
  let vectors ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile b3))
  let cases ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile kat))
  Blincs.Tests.primitives vectors cases
  Blincs.Tests.signatures cases
