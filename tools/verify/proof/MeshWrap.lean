import MeshPass

/-! The dev and release captures have separate loop bodies. A successful
    dev computation has exactly the same returned full array and root. -/
open Aeneas Aeneas.Std Result rust_mesh
namespace Source.Compact.Mesh
open Profile
set_option maxRecDepth 18000
set_option maxHeartbeats 2800000

private theorem copies (it x target b off) :
    Keeps (few_time.fors_sign_compact_loop0_loop0_loop0 it x target b off)
      (release.few_time.fors_sign_compact_loop0_loop0_loop0 it x target b off) := by
  simp only [few_time.fors_sign_compact_loop0_loop0_loop0,release.few_time.fors_sign_compact_loop0_loop0_loop0,
    few_time.fors_sign_compact_loop0_loop0_loop0.body,release.few_time.fors_sign_compact_loop0_loop0_loop0.body,
    global_simps]
  follow_profile

variable [io : Operations]

private theorem walk (it f j x e i target b r a k) :
    Keeps (few_time.fors_sign_compact_loop0_loop0_loop1_loop0 it f j x e i target b r a k)
      (release.few_time.fors_sign_compact_loop0_loop0_loop1_loop0 it f j x e i target b r a k) := by
  simp only [few_time.fors_sign_compact_loop0_loop0_loop1_loop0,
    release.few_time.fors_sign_compact_loop0_loop0_loop1_loop0,
    few_time.fors_sign_compact_loop0_loop0_loop1_loop0.body,
    release.few_time.fors_sign_compact_loop0_loop0_loop1_loop0.body,global_simps]
  follow_profile

private theorem carry (it j x e i target b s r off) :
    Keeps (few_time.fors_sign_compact_loop0_loop0_loop1 it j x e i target b s r off)
      (release.few_time.fors_sign_compact_loop0_loop0_loop1 it j x e i target b s r off) := by
  walk_profile few_time.fors_sign_compact_loop0_loop0_loop1 / release.few_time.fors_sign_compact_loop0_loop0_loop1
  with_reducible apply walk

private theorem group (it sk j x e i target b s r u v) :
    Keeps (few_time.fors_sign_compact_loop0_loop0 it sk j x e i target b s r u v)
      (release.few_time.fors_sign_compact_loop0_loop0 it sk j x e i target b s r u v) := by
  walk_profile few_time.fors_sign_compact_loop0_loop0 / release.few_time.fors_sign_compact_loop0_loop0
  · with_reducible apply copies
  · with_reducible apply carry

private theorem outer (it sk j x e r) :
    Keeps (few_time.fors_sign_compact_loop0 it sk j x e r)
      (release.few_time.fors_sign_compact_loop0 it sk j x e r) := by
  simp only [few_time.fors_sign_compact_loop0,release.few_time.fors_sign_compact_loop0,
    few_time.fors_sign_compact_loop0.body,release.few_time.fors_sign_compact_loop0.body,global_simps]
  follow_profile
  with_reducible apply group

theorem same (sk pk j indices x) :
    Keeps (few_time.fors_sign_compact sk pk j indices x)
      (release.few_time.fors_sign_compact sk pk j indices x) := by
  simp only [few_time.fors_sign_compact,release.few_time.fors_sign_compact,
    show params.PublicKey.engine = release.params.PublicKey.engine by rfl']
  follow_profile
  with_reducible apply outer
end Source.Compact.Mesh
#print axioms Source.Compact.Mesh.same
