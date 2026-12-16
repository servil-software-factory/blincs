import Preserve
import Farms.Funs
import Rel.Farms

/-! FORS in the host release build. Preserve the complete signature
    fragment, roots and updated scratch, through the nested walks. -/
open Aeneas Aeneas.Std Result rust_farms
namespace Source.Profile.Forest
open few_time.fors_sign_host.closure.Insts.CoreOpsFunctionFnOnceTupleMut11ForsTreeScratchTuple

set_option maxRecDepth 23000
set_option maxHeartbeats 3800000

private theorem leaf (j t i) : Keeps (params.t_fors_leaf j t i) (release.params.t_fors_leaf j t i) := by
  simp only [params.t_fors_leaf,release.params.t_fors_leaf,global_simps]
  follow_profile

private theorem fork (j t h i) : Keeps (params.t_fors_node j t h i) (release.params.t_fors_node j t h i) := by
  simp only [params.t_fors_node,release.params.t_fors_node,global_simps]
  follow_profile

private theorem quad (j l i) : Keeps (params.t_fors_quad j l i) (release.params.t_fors_quad j l i) := by
  simp only [params.t_fors_quad,release.params.t_fors_quad,global_simps]
  follow_profile

private theorem prf (j t i) : Keeps (params.t_fors_prf j t i) (release.params.t_fors_prf j t i) := by
  simp only [params.t_fors_prf,release.params.t_fors_prf,global_simps]
  follow_profile

private theorem range [v : VectorOps] (sk j t i out) :
    Keeps (params.SecretKey.fors_prf_range sk j t i out)
      (release.params.SecretKey.fors_prf_range sk j t i out) := by
  unfold params.SecretKey.fors_prf_range release.params.SecretKey.fors_prf_range
  apply Keeps.step (prf ..)
  intro; with_unfolding_all exact Keeps.same _

/-- Select only the corresponding Rust closure loops, using the given
    suffix relative to the respective `FnOnce` implementations. -/
macro "fors_profile " f:ident : tactic => do
  let d := `rust_farms.few_time.fors_sign_host.closure.Insts.CoreOpsFunctionFnOnceTupleMut11ForsTreeScratchTuple
  let r := `rust_farms.release.few_time.fors_sign_host.closure.Insts.CoreOpsFunctionFnOnceTupleMut11ForsTreeScratchTuple
  let a := Lean.mkIdentFrom f (d ++ f.getId)
  let b := Lean.mkIdentFrom f (r ++ f.getId)
  let x := Lean.mkIdentFrom f (a.getId ++ `body)
  let y := Lean.mkIdentFrom f (b.getId ++ `body)
  `(tactic| (unfold $a:ident $b:ident $x:ident $y:ident; try simp only [global_simps]; follow_profile))

private theorem trees [v : VectorOps] (it j p indices out raw cur next sc top start) :
    Keeps (call_once_loop0_loop0 it j p indices out raw cur next sc top start)
      (release.few_time.fors_sign_host.closure.Insts.CoreOpsFunctionFnOnceTupleMut11ForsTreeScratchTuple.call_once_loop0_loop0
        it j p indices out raw cur next sc top start) := by
  fors_profile call_once_loop0_loop0
  all_goals first
    | with_reducible apply fork
    | (fors_profile call_once_loop0_loop0_loop0
       all_goals first | with_reducible apply fork | exact Keeps.same _)
    | exact Keeps.same _

private theorem chunks [v : VectorOps] (it sk j p indices out sc) :
    Keeps (call_once_loop0 it sk j p indices out sc)
      (release.few_time.fors_sign_host.closure.Insts.CoreOpsFunctionFnOnceTupleMut11ForsTreeScratchTuple.call_once_loop0
        it sk j p indices out sc) := by
  fors_profile call_once_loop0
  · exact range ..
  · exact leaf ..
  · with_unfolding_all exact Keeps.same _
  · exact trees ..

private theorem top [b : blincs_verify.Engine] (it j p indices out q sc stride side) :
    Keeps (call_once_loop1 it j p indices out q sc stride side)
      (release.few_time.fors_sign_host.closure.Insts.CoreOpsFunctionFnOnceTupleMut11ForsTreeScratchTuple.call_once_loop1
        it j p indices out q sc stride side) := by
  fors_profile call_once_loop1
  · fors_profile call_once_loop1_loop0
    · exact fork ..
    · fors_profile call_once_loop1_loop0_loop0
      -- The position calculation crosses the counter addition. Preserve
      -- both by their values before proving the same array update.
      apply Keeps.checked (Keeps.mul ..)
      apply Keeps.checked (Keeps.add ..)
      exact Keeps.same _
  · fors_profile call_once_loop1_loop1
  · exact Keeps.same _
  · fors_profile call_once_loop1_loop2
  · exact Keeps.same _

abbrev fill := @release.few_time.fors_sign_host.closure.Insts.CoreOpsFunctionFnOnceTupleMut11ForsTreeScratchTuple.call_once

theorem capture [b : blincs_verify.Engine] [v : VectorOps] (c sc) : Keeps (call_once c sc) (fill c sc) := by
  simp only [fill,call_once,
    release.few_time.fors_sign_host.closure.Insts.CoreOpsFunctionFnOnceTupleMut11ForsTreeScratchTuple.call_once,
    global_simps]
  follow_profile
  · exact chunks ..
  · exact top ..

theorem fold [b : blincs_verify.Engine] (p j roots) :
    Keeps (few_time.fold_fors_quad p j roots) (release.few_time.fold_fors_quad p j roots) := by
  unfold few_time.fold_fors_quad release.few_time.fold_fors_quad
  follow_profile
  all_goals first | with_reducible apply quad | with_unfolding_all exact Keeps.same _

theorem sign [b : blincs_verify.Engine] [v : VectorOps] [q : Pool] (sk pk j indices out) :
    Keeps (few_time.fors_sign_host sk pk j indices out) (release.few_time.fors_sign_host sk pk j indices out) := by
  simp only [few_time.fors_sign_host,release.few_time.fors_sign_host,few_time.ForsTreeScratch.with]
  follow_profile
  · exact Keeps.same _
  · exact Keeps.same _
  · exact capture ..
  · exact fold ..

end Source.Profile.Forest
#print axioms Source.Profile.Forest.capture
#print axioms Source.Profile.Forest.sign
