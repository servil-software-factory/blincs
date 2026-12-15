import Page0
import Page1
import Page2
import Page3
import ByteRows
import Bin.Funs
import RapidFinal
open Aeneas Aeneas.Std Result
namespace Source.Const

/-- Little-endian, fixed-width words of the 3 compiler-evaluated tables.
    The private reader checks two Charon serializations and embeds each
    byte exactly once in the hexadecimal text of Page0..Page3 and ByteRows. -/
def page (a b c d i : Nat) : Nat := if i = 0 then a else if i = 1 then b else if i = 2 then c else d

def bin (n k : Nat) := ((page rows0 rows1 rows2 rows3 (n/16)) >>> (((n%16)*24+k)*64)) % 2^64
def last (r : Nat) := ((page tail0 tail1 tail2 tail3 (r/1024)) >>> ((r%1024)*16)) % 2^16
def pos (x i : Nat) := (positions >>> ((x*8+i)*8)) % 256

@[instance_reducible] def data : rust_bin.Data where
  binom := table (fun n => table (fun k => word (bin n.val k.val)))
  tails := table (fun i => word (last i.val))
  scatter := table (fun x => table (fun i => word (pos x.val i.val)))

/-- End-to-end computation connects the separately checked tables, not a
    hypothetical table generator, to the opaque declarations in this slice. -/
@[instance_reducible] def lookup : rust_rapid.TableOps where
  active := @rust_bin.coding.wots_mt_unrank_active data

theorem bin_lt (n k : Nat) : bin n k < 2^64 := Nat.mod_lt _ (by decide)
theorem last_lt (r : Nat) : last r < 2^16 := Nat.mod_lt _ (by decide)
theorem pos_lt (x i : Nat) : pos x i < 256 := Nat.mod_lt _ (by decide)
end Source.Const
