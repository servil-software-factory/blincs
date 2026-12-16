import Preserve
import Rel.Storage
import Loans

open Aeneas Aeneas.Std Result rust_storage
namespace Source.Profile.Memory
open Optimized

theorem allocate : Keeps one_time.WotsTileScratch.new release.one_time.WotsTileScratch.new := by
  simp only [one_time.WotsTileScratch.new,release.one_time.WotsTileScratch.new,global_simps]
  follow_profile

def prepare : Result rust_farms.Pool := do
  let s ← release.one_time.WotsTileScratch.new
  let r ← release.few_time.ForsTreeScratch.new_boxed
  let tile : rust_farms.Tile := { raw := s.raw, cur := s.cur, mid0 := s.mid0, mid1 := s.mid1, ctrs := s.ctrs }
  let wood : rust_farms.few_time.ForsTreeScratch := {
    raw := r.raw, cur := r.cur, next := r.next, tree_cur := r.tree_cur,
    top_a := r.top_a, top_b := r.top_b, top_ctrs := r.top_ctrs }
  ok { upper := tile, lower := tile, forest := wood }

/-- The same initial state for the re-use model, including both vector
    capacities. Successful allocation is modeled, not guaranteed by the OS. -/
theorem start : prepare = ok (Loans.pool Loans.start) := by
  refine Keeps.ret ?_ Loans.starts
  unfold prepare Optimized.prepare
  apply Keeps.step allocate
  intro; exact Keeps.same _

end Source.Profile.Memory
#print axioms Source.Profile.Memory.start
