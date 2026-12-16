import ProfileRapid
import PublicCalls

/-! The std verifier's message dispatch and tree walk use their own
    release arithmetic, not the standalone verifier's implementation. -/
open Aeneas Aeneas.Std Result rust_host
namespace Source.Profile.Host
open Optimized

set_option maxHeartbeats 2450000
set_option maxRecDepth 20000

theorem selector (x) : Keeps (coding.parse_selector x) (release.coding.parse_selector x) := by
  unfold coding.parse_selector release.coding.parse_selector
  apply Keeps.step (Root.parse x)
  intro; exact Keeps.same _

theorem coords (j) : Keeps (params.HtCoords.from_j j) (release.params.HtCoords.from_j j) := by
  simp only [params.HtCoords.from_j,release.params.HtCoords.from_j,global_simps]
  follow_profile

theorem node (l t h i) : Keeps (params.t_ht_node l t h i) (release.params.t_ht_node l t h i) := by
  simp only [params.t_ht_node,release.params.t_ht_node,global_simps]
  follow_profile

private theorem leaf (j t i) : Keeps (params.t_fors_leaf j t i) (release.params.t_fors_leaf j t i) := by
  simp only [params.t_fors_leaf,release.params.t_fors_leaf,global_simps]
  follow_profile

private theorem fork (j t h i) : Keeps (params.t_fors_node j t h i) (release.params.t_fors_node j t h i) := by
  simp only [params.t_fors_node,release.params.t_fors_node,global_simps]
  follow_profile

private theorem quad (j l i) : Keeps (params.t_fors_quad j l i) (release.params.t_fors_quad j l i) := by
  simp only [params.t_fors_quad,release.params.t_fors_quad,global_simps]
  follow_profile

private theorem fors (it c indices leaves nodes) :
    Keeps (one_time.verify_core_loop0 it c indices leaves nodes)
      (release.one_time.verify_core_loop0 it c indices leaves nodes) := by
  walk_profile one_time.verify_core_loop0 / release.one_time.verify_core_loop0
  · exact leaf ..
  · exact fork ..

section
variable [lib : blincs_verify.Engine]

private theorem fold (p j roots) :
    Keeps (few_time.fold_fors_quad p j roots) (release.few_time.fold_fors_quad p j roots) := by
  unfold few_time.fold_fors_quad release.few_time.fold_fors_quad
  follow_profile
  all_goals first | with_reducible apply quad | with_unfolding_all exact Keeps.same _

private theorem layers (it p sig trees leaves chunks cur sc) :
    Keeps (one_time.verify_core_loop1 it p sig trees leaves chunks cur sc)
      (release.one_time.verify_core_loop1 it p sig trees leaves chunks cur sc) := by
  simp only [one_time.verify_core_loop1,release.one_time.verify_core_loop1,
    one_time.verify_core_loop1.body,release.one_time.verify_core_loop1.body,global_simps]
  follow_profile
  · exact node ..
  · exact Keeps.same _

theorem core (p root x sig) : Keeps (one_time.verify_core p root x sig)
    (release.one_time.verify_core p root x sig) := by
  simp only [one_time.verify_core,release.one_time.verify_core,global_simps]
  follow_profile
  · exact selector _
  · exact coords _
  · exact fors ..
  · exact Keeps.same _
  · exact fold ..
  · with_unfolding_all exact Keeps.same _
  · exact layers ..
  · with_unfolding_all exact Keeps.same _

omit lib in
theorem kmsg : Keeps params.t_k_msg release.params.t_k_msg := by
  simp only [params.t_k_msg,release.params.t_k_msg,global_simps]
  exact Keeps.shli ..

omit lib in
theorem fin : Keeps params.t_h_msg_fin release.params.t_h_msg_fin := by
  simp only [params.t_h_msg_fin,release.params.t_h_msg_fin,global_simps]
  exact Keeps.shli ..

theorem check (id m s) : Keeps (SignetId.verify_bytes id m s) (release.SignetId.verify_bytes id m s) := by
  simp only [SignetId.verify_bytes,release.SignetId.verify_bytes,global_simps]
  follow_profile
  all_goals first
    | with_reducible apply core
    | exact kmsg
    | exact fin
    | with_unfolding_all exact Keeps.same _
end

/-- Instantiate both halves with the actual WOTS implementation and tables
    for that profile. The old proof supplies totality on every candidate. -/
theorem result {e : Services} (h : Matches e) (id : SignetId) (m : S U8) (s : Signature) :
    @release.SignetId.verify_bytes (Rapid.install e.base) id m s =
      @SignetId.verify_bytes (host e.base) id m s := by
  rw [Desktop.byBytes (B := host e.base) h.lib h.wots]
  exact (@check (Rapid.install e.base) id m s).ret
    (Desktop.byBytes (B := Rapid.install e.base) (Rapid.lib h) (Rapid.wots h) id m s)

theorem decision {e : Services} (h : Matches e) (id : SignetId) (m : S U8) (s : Signature) :
    let a := Blincs.verify (Blincs.B3.buffer (bytes id.bytes).val) (Blincs.B3.buffer (msg m).val)
      (Blincs.B3.buffer (bytes s).val)
    @release.SignetId.verify_bytes (Rapid.install e.base) id m s = ok (if a then .Ok () else .Err ()) :=
  (result h id m s).trans (verify_bytes h id m s)

end Source.Profile.Host
#print axioms Source.Profile.Host.core
#print axioms Source.Profile.Host.check
#print axioms Source.Profile.Host.result
#print axioms Source.Profile.Host.decision
