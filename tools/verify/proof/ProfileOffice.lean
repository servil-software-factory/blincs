import Preserve
import Rel.Office
import Integrated

/-! Equality, not just normal-return preservation, at the Rust BLAKE3
    boundary. Both wrappers use the same arbitrary lower replies. -/
open Aeneas Aeneas.Std Result rust_office
namespace Source.Profile.Office
open Hardware Optimized throughput

set_option maxRecDepth 12000

private theorem limit : Std.lift (Usize.wrapping_mul 2#usize release.CHUNK_LEN) =
    (2#usize * CHUNK_LEN : Result Usize) := by
  unfold CHUNK_LEN release.CHUNK_LEN
  have eq := size_mul 2#usize 1024#usize 2048#usize rfl
  have wrapped := (Keeps.mul 2#usize 1024#usize).ret eq
  exact wrapped.trans eq.symm

theorem long (g : Gears) : @release.throughput.TreeHasher.hash_long g = @TreeHasher.hash_long g := by
  funext k x
  simp only [release.throughput.TreeHasher.hash_long,TreeHasher.hash_long,limit]
  rfl'

theorem hash (g : Gears) : @release.throughput.TreeHasher.hash g = @TreeHasher.hash g := by
  funext k x
  simp only [release.throughput.TreeHasher.hash,TreeHasher.hash,long]
  rfl'

def acquire (p : Key) (b : Bool) : Result TreeHasher := do
  let t ← release.throughput.TreeHasher.new (.Keyed p)
  if b then release.throughput.TreeHasher.impl.on_this_core t else ok t

def withKey {α : Type} (p : Key) (b : Bool) (work : TreeHasher → Result α) := do
  let t ← acquire p b
  work t

def read (f : Result Hash) : Result Key := do
  let h ← f
  release.Hash.as_bytes h

/-- Use the original dispatch policy but the release extractions of all
    ten exported methods, including the keyed constructor and byte views. -/
def linked (g : Gears) (b : Policy) : Services where
  base := {
    init := @release.initialize g
    compress p x t := read (withKey p (b.one p x t) (fun y => @release.throughput.TreeHasher.compress_at g y x t))
    digest p x := match b.message p x with
      | none => read (@release.convenience.hash_with g (.Keyed p) x)
      | some f => read (withKey p f (fun y => @release.throughput.TreeHasher.hash g y x))
    many p x ts out := withKey p (b.many p x ts out) fun y =>
      @release.throughput.TreeHasher.compress_many_at_trunc16 g _ y x ts out
    ascend p v x i t d := withKey p (b.path p v x i t d) fun y =>
      @release.throughput.TreeHasher.compress_merkle_path_trunc16 g y v x i t d
    forest p x n h i l t d out := withKey p (b.paths p x n h i l t d out) fun y =>
      @release.throughput.TreeHasher.compress_merkle_paths_trunc16 g y x n h i l t d out }
  vec := {
    seq32 p x t out := withKey p (b.seq32 p x t out) fun y =>
      @release.throughput.TreeHasher.compress_many_32_sequential_trunc16 g y x t out
    consecutive p x t out := withKey p (b.range p x t out) fun y =>
      @release.throughput.TreeHasher.compress_counter_range g y x t out
    chains p x c s out := withKey p (b.chains p x c s out) fun y =>
      @release.throughput.TreeHasher.compress_chains_16_trunc16 g y x c s out
    strided p x c d s out := withKey p (b.strided p x c d s out) fun y =>
      @release.throughput.TreeHasher.compress_chains_16_strided_trunc16 g y x c d s out }

theorem same (g : Gears) (b : Policy) : linked g b = Hardware.linked g b := by
  simp only [linked,Hardware.linked,hash]
  rfl'

theorem law {g : Gears} (h : Lower g) (b : Policy) : Matches (linked g b) := by
  rw [same]; exact Hardware.law h b

end Source.Profile.Office
#print axioms Source.Profile.Office.long
#print axioms Source.Profile.Office.same
#print axioms Source.Profile.Office.law
