import Blincs.Core

/-! Executable, byte-oriented BLINCS. The trust boundary is a byte snapshot
and, for key generation and signing, the result of *one* draw from the host
CSPRNG. The CLI has no option for supplying the draw. -/
namespace Blincs
open B3 SlincsV2EndToEnd

namespace Wire
abbrev Sig := Sig128 (Bytes 16) (Bytes 32)

def node (r : Row) : Bytes 16 := ⟨r.bytes, rfl⟩
def seed (k : CV) : Bytes 32 := ⟨k.bytes, rfl⟩
def readNode (x : Bytes 16) : Row := rowAt (buffer x.val) 0
def readSeed (x : Bytes 32) : CV := keyAt (buffer x.val) 0

def view (s : Core.Signature) : Sig :=
  { rand := seed s.rand
    forsSk := fun i => node (s.forsSk i)
    forsAuth := fun i => (s.forsAuth i).map node
    wotsSig := fun l c => node (s.wotsSig l c)
    htAuth := fun l => (s.htAuth l).map node }

def readSig (s : Sig) : Core.Signature :=
  { rand := readSeed s.rand
    forsSk := fun i => readNode (s.forsSk i)
    forsAuth := fun i => (s.forsAuth i).map readNode
    wotsSig := fun l c => readNode (s.wotsSig l c)
    htAuth := fun l => (s.htAuth l).map readNode }

/-- Check length *before* converting to the small fixed-size vector. -/
def fixed (n : Nat) (x : ByteArray) : Option (Bytes n) :=
  if h : x.size = n then some ⟨x.data.toList, by simpa using h⟩ else none

def splitSeed (x : Bytes 64) : Bytes 32 × Bytes 32 :=
  (sliceBytes x.val 0 32 (by rw [x.property]; decide),
   sliceBytes x.val 32 32 (by rw [x.property]; decide))

/-- Reduce all four word differences before the one final comparison. -/
def same (a b : Row) : Bool :=
  let d := xorRow a b
  (d.x ||| d.y ||| d.z ||| d.w) == 0

end Wire

open Wire

/-- False also covers malformed lengths, on both key and signature. -/
def verify (pk msg sig : ByteArray) : Bool :=
  if pk.size = 48 ∧ sig.size = 6656 ∧ msg.size < 2^64 then
    match concreteDecVK pk.data.toList, concreteDecSig sig.data.toList with
    | some (p, root), some s => same (Core.recover (readSeed p) msg (readSig s)) (readNode root)
    | _, _ => false
  else false

/-- An in-memory signing session. The invariant on the full L2 cache is
part of the type: no unverified cache bytes can be supplied. -/
structure Signer where
  private mk ::
  sk : CV
  p : CV
  top : Tree Row
  computed : top = Core.topTree sk p

namespace Signer

def prepare (material : Bytes 64) : Signer :=
  let (a,b) := splitSeed material
  let sk := readSeed a
  let p := readSeed b
  ⟨sk, p, Core.topTree sk p, rfl⟩

def ofSeed (raw : ByteArray) : Option Signer := (fixed 64 raw).map prepare

def publicKey (s : Signer) : ByteArray := buffer (concreteEncVK (seed s.p, node s.top.root))

def matchesKey (s : Signer) (pk : ByteArray) : Bool :=
  match concreteDecVK pk.data.toList with
  | some (p,r) => decide (p = seed s.p) && same s.top.root (readNode r)
  | none => false

/-- Explicit coins are for conformance tests and for the result of the
production entropy draw only. Re-read the *encoded bytes* in a full verify
before releasing any signature. -/
def issue (s : Signer) (msg : ByteArray) (coins : Bytes 32) : Option ByteArray :=
  if msg.size < 2^64 then
    let sig := buffer (concreteEncSig (view (Core.sign s.sk s.p s.top (readSeed coins) msg)))
    if verify s.publicKey msg sig then some sig else none
  else none

end Signer

/-- Deterministic public-key recovery from the single 64-byte keypair seed. -/
def publicKey (raw : ByteArray) : Option ByteArray :=
  (Signer.ofSeed raw).map Signer.publicKey

/-- Fail on an error or an incomplete/oversized draw. -/
def keygen (entropy : Option ByteArray) : Option (ByteArray × ByteArray) := do
  let raw ← entropy
  let pk ← publicKey raw
  return (raw, pk)

/-- No external cache. Rebuild the top tree, check the *entire* claimed
public key, and only then sign. Both halves of the seed are always supplied
together. -/
def sign (raw pk msg : ByteArray) (entropy : Option ByteArray) : Option ByteArray := do
  let draw ← entropy
  let coins ← fixed 32 draw
  guard (pk.size = 48 ∧ msg.size < 2^64)
  let s ← Signer.ofSeed raw
  guard (s.matchesKey pk)
  s.issue msg coins

/-- The exact requests made by the CLI, after file reads. -/
inductive Request where
  | keygen
  | publicKey (material : ByteArray)
  | sign (material pk msg : ByteArray)
  | verify (pk msg sig : ByteArray)

inductive Reply where
  | keypair (material pk : ByteArray)
  | bytes (value : ByteArray)
  | checked (valid : Bool)
  | abort

def run (q : Request) (entropy : Option ByteArray) : Reply :=
  match q with
  | .keygen => match keygen entropy with
    | some (material, pk) => .keypair material pk
    | none => .abort
  | .publicKey material => ((publicKey material).map Reply.bytes).getD .abort
  | .sign material pk msg => ((sign material pk msg entropy).map Reply.bytes).getD .abort
  | .verify pk msg sig => .checked (verify pk msg sig)

end Blincs
