import Blincs.API

/-! A pure description of the entire command, down to file names, read order,
entropy requests, output bytes and verification decisions. `Main` interprets
one such script. `CommandProof` proves the four scripts for every response to
every request, without assuming that the files have valid contents. -/
namespace Blincs.Tool

inductive Script where
  | read (file : String) (next : ByteArray → Script)
  | draw (n : UInt64) (next : Option ByteArray → Script)
  | keypair (dir : String) (material pk : ByteArray)
  | save (file : String) (data : ByteArray)
  | checked (valid : Bool)
  | abort
  | help
  | usage

/-- No code path accepts user-supplied signing coins. -/
def plan : List String → Script
  | ["keygen", dir] => .draw 64 fun entropy =>
      match run .keygen entropy with
      | .keypair raw pk => .keypair dir raw pk
      | _ => .abort
  | ["public", seed, out] => .read seed fun raw =>
      match run (.publicKey raw) none with
      | .bytes pk => .save out pk
      | _ => .abort
  | ["sign", seed, key, message, out] => .read seed fun raw =>
      .read key fun pk => .read message fun msg => .draw 32 fun entropy =>
        match run (.sign raw pk msg) entropy with
        | .bytes sig => .save out sig
        | _ => .abort
  | ["verify", key, message, signature] => .read key fun pk =>
      .read message fun msg => .read signature fun sig =>
        match run (.verify pk msg sig) none with
        | .checked ok => .checked ok
        | _ => .abort
  | ["--help"] => .help
  | _ => .usage

end Blincs.Tool
