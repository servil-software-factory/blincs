import Preserve
import Rel.Blincs
import Rel.BlincsVerify
import MerklePair

/-! Root crate selector, WOTS address words and left/right sibling order. -/
open Aeneas Aeneas.Std Result blincs
namespace Source.Profile.Root

set_option maxHeartbeats 900000
set_option maxRecDepth 16000

theorem parse (x) : Keeps (coding.parse_selector x) (release.coding.parse_selector x) := by
  simp only [coding.parse_selector,release.coding.parse_selector,global_simps]
  follow_profile
  simp only [coding.parse_selector_loop,release.coding.parse_selector_loop,
    coding.parse_selector_loop.body,release.coding.parse_selector_loop.body,global_simps]
  follow_profile

theorem chain (l t u c s) : Keeps (params.t_wots_chain l t u c s) (release.params.t_wots_chain l t u c s) := by
  simp only [params.t_wots_chain,release.params.t_wots_chain,global_simps]
  follow_profile

theorem quad (l t u h q) : Keeps (params.t_wots_quad l t u h q) (release.params.t_wots_quad l t u h q) := by
  simp only [params.t_wots_quad,release.params.t_wots_quad,global_simps]
  follow_profile

theorem pair_host (x : Key) (a b : Leaf) (bit : Usize) :
    release.one_time.pack_merkle_pair x a b bit = ok (if bit.val % 2 = 0 then pair a b else pair b a) := by
  refine Keeps.ret ?_ (ordered_host x a b bit)
  simp only [one_time.pack_merkle_pair,release.one_time.pack_merkle_pair,global_simps]
  follow_profile

theorem pair_standalone (x : Key) (a b : Leaf) (right : Bool) :
    blincs_verify.release.order_pair x a b right = ok (if right then pair b a else pair a b) := by
  refine Keeps.ret ?_ (ordered x a b right)
  simp only [blincs_verify.order_pair,blincs_verify.release.order_pair,global_simps]
  follow_profile

end Source.Profile.Root
#print axioms Source.Profile.Root.pair_host
#print axioms Source.Profile.Root.pair_standalone
#print axioms Source.Profile.Root.parse
