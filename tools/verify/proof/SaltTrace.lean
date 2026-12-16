import SaltFields
open Aeneas Aeneas.Std Result rust_restore
namespace Source.Compact

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable [lib : blincs_verify.Engine] [ops : Workers]

theorem carried {F : Type} (d : Reader F) (s : Handle) (r x : Key) (read : F) (start y : Signature)
    (run : release.compact.CompactSignet.sign_once d s r x read start = ok y) :
    ∃ j indices initial node after, ops.fors s.sk s.pk j indices initial = ok (node,after) ∧
      initial.val.take 32 = r.val ∧ y.val.take 32 = after.val.take 32 := by
  obtain ⟨view,f,salt,copy,stored⟩ := writeSalt start r
  have plus : Usize.wrapping_add 0#usize 32#usize = 32#usize :=
    ok_injective ((Profile.Keeps.add ..).ret (size_add _ _ _ rfl))
  simp only [release.compact.CompactSignet.sign_once,release.params.PublicKey.impl.root,compare16,
    release.params.PublicKey.engine,keyed,selector,coordinates,Std.lift,bind_ok,
    target,wide,sub_leaves,mask,split_leaf x,release.params.COMPACT_CACHE_MIN_H,
    release.params.H_L2,release.params.N,quotient,upper_start,release.params.WIRE_SALT_OFF,
    release.params.SALT_LEN,plus,salt,uncurry_apply_pair,copy,sites,few_time.fors_sign_compact] at run
  simp only [Guards.finishes,Prod.exists,uncurry_apply_pair,ok.injEq,decide_eq_true_iff] at run
  obtain ⟨_,_,_,_, left,after,tree,run⟩ := run
  refine ⟨_,_,_,left,after,tree,stored,?_⟩
  obtain ⟨_,_, _,_, _,_, _,_, w0, _,_,a,_, run⟩ := run
  obtain ⟨_,_,a0, _,_, z,_, run⟩ := run
  obtain ⟨_,_, _,_, _,_, w1, _,_,b,_, run⟩ := run
  obtain ⟨_,_,a1, _,_, u,_, run⟩ := run
  obtain ⟨_,_, w2, _,_,c,_,run⟩ := run
  obtain ⟨_,_,_,_, _,_,a2, _,_, v,_, _,_,steps, _,_,rfl⟩ := run
  have idx : leaf x / 128 < 2^7 := by have := leaf_lt x;omega
  obtain ⟨xs,_,wire⟩ := path 7 7 _ rfl idx steps
  rw [wire,List.take_append_of_le_length (by simp [offset]),List.take_take,Nat.min_eq_left (by simp [offset]),
    keepsSalt a2 (by decide) v,keepsSalt w2 (by decide) c,
    keepsSalt a1 (by decide) u,keepsSalt w1 (by decide) b,
    keepsSalt a0 (by decide) z,keepsSalt w0 (by decide) a]
end Source.Compact
#print axioms Source.Compact.carried
