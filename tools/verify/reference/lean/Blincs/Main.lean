import Blincs.Command
import Std.Internal.UV.System

/-! Small host boundary. The OS supplies the bytes and entropy and is
responsible for storing the bytes we write. Use ordinary files in a private,
trusted directory, with no concurrent writers. -/
namespace Blincs.Tool

private def helpText := "BLINCS — verified functional reference\n\n\
  blincs keygen NEW_DIR                 create NEW_DIR/seed and NEW_DIR/pk\n\
  blincs public SEED NEW_PK             recover the public key\n\
  blincs sign SEED PK MESSAGE NEW_SIG   draw fresh coins, sign and self-check\n\
  blincs verify PK MESSAGE SIG          exit 0 valid, 1 invalid, 2 error\n\n\
Use raw binary files under a private directory. Outputs must not exist.\n\
For conformance and research; no side-channel or secret-erasure guarantee."

private def snapshot (path : System.FilePath) : IO ByteArray := do
  let before ← path.symlinkMetadata
  unless before.type == .file do throw (IO.userError "expected a regular input file")
  let data ← IO.FS.readBinFile path
  let after ← path.symlinkMetadata
  unless after.type == .file && data.size == before.byteSize.toNat &&
      before.byteSize == after.byteSize && before.modified == after.modified do
    throw (IO.userError "input length mismatch or file changed while reading")
  return data

/-- libuv's OS-backed cryptographic random byte API. Do not substitute
`IO.rand`. No fallback on an error, a dropped promise or a short draw. -/
private def draw (n : UInt64) : IO (Option ByteArray) := do
  let result ← Std.Internal.UV.System.random n
  match result.result?.get with
  | some (.ok bytes) => return some bytes
  | _ => return none

private def save (path : System.FilePath) (bytes : ByteArray) : IO Unit :=
  IO.FS.withFile path .writeNew fun handle => do
    IO.setAccessRights path {user := {read := true, write := true}}
    handle.write bytes
    handle.flush

/-- Interpret one operation at a time. Any exception aborts execution. -/
def perform : Script → IO UInt32
  | .read file next => do perform (next (← snapshot file))
  | .draw n next => do perform (next (← draw n))
  | .keypair dir raw pk => do
    let path := System.FilePath.mk dir
    IO.FS.createDir path
    IO.setAccessRights path {user := {read := true, write := true, execution := true}}
    save (path / "seed") raw
    save (path / "pk") pk
    return 0
  | .save file data => do save file data; return 0
  | .checked true => do IO.println "valid"; return 0
  | .checked false => do IO.println "invalid"; return 1
  | .abort => do IO.eprintln "blincs: invalid input, key mismatch, randomness or self-check failure"; return 2
  | .help => do IO.println helpText; return 0
  | .usage => do IO.eprintln helpText; return 2

def start (script : Script) : IO UInt32 := do
  try perform script
  catch e => IO.eprintln s!"blincs: {e}"; return 2

end Blincs.Tool

def main (args : List String) : IO UInt32 := Blincs.Tool.start (Blincs.Tool.plan args)
