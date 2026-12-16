import Aeneas

/-! Success-preserving simulation between checked and wrapping Rust.
    A normal Rust return includes negative answers and returned errors.
    Crucially, nothing here transfers through a checked overflow: it is
    the separate total-correctness theorem on dev which excludes those. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace Source.Profile

structure Keeps {α : Type} (dev rel : Result α) : Prop where
  ret : ∀ {a}, dev = ok a → rel = ok a

namespace Keeps
variable {α β : Type}

theorem same (x : Result α) : Keeps x x := ⟨fun h => h⟩

theorem step {x y : Result α} {f g : α → Result β} (h : Keeps x y)
    (tail : ∀ v, Keeps (f v) (g v)) : Keeps (Std.bind x f) (Std.bind y g) := by
  constructor
  intro a run
  cases x with
  | ret v => rw [h.ret rfl,bind_ok]; exact (tail v).ret (by rwa [bind_ok] at run)
  | vis e k => rw [bind_vis] at run; exact absurd run vis_not_ok
  | div => rw [bind_div] at run; exact absurd run div_not_ok

/-- Release can repeat a pure expression instead of referring to its
    temporary. Instantiate *both* continuations with the proved value. -/
theorem value {x : Result α} {v : α} {f g : α → Result β} (h : Keeps x (ok v))
    (tail : Keeps (f v) (g v)) : Keeps (Std.bind x f) (Std.bind (ok v) g) := by
  constructor
  intro a run
  cases x with
  | ret u =>
    have eq := ok_injective (h.ret rfl)
    subst u
    rw [bind_ok] at run ⊢
    exact tail.ret run
  | vis e k => rw [bind_vis] at run; exact absurd run vis_not_ok
  | div => rw [bind_div] at run; exact absurd run div_not_ok

section
unseal Result
private theorem admissible (r : Result α) : Lean.Order.admissible (fun d => Keeps d r) := by
  intro c hc all
  constructor
  intro a run
  exact (all (ok a) (Data.Coinductive.ITree.csup_ret_mem hc run)).ret rfl
end

/-- Actual Aeneas least fixed points. No bound on iterations, no
    assumption that a changed loop body terminates, no fuel parameter. -/
theorem iterate {d r : α → Result (ControlFlow α β)}
    (sim : ∀ s, Keeps (d s) (r s)) (x : α) : Keeps (loop d x) (loop r x) := by
  let inv := fun (f : α → Result β) => ∀ s, Keeps (f s) (loop r s)
  have adm : Lean.Order.admissible inv := Lean.Order.admissible_pi_apply _ fun _ => admissible _
  refine Std.loop.fixpoint_induct d inv adm ?_ x
  intro f ih s
  rw [loop.eq_1 r]
  apply step (sim s)
  intro v
  cases v with
  | done a => exact same _
  | cont z => exact ih z

variable {t : UScalarTy}

private theorem eq {x y : UScalar t} (h : x.bv = y.bv) : x = y := by
  cases x; cases y; congr

theorem add (x y : UScalar t) : Keeps (x + y) (ok (UScalar.wrapping_add x y)) := by
  constructor
  intro a run
  have h := UScalar.add_equiv x y
  rw [run,Result.match.ok] at h
  apply congrArg ok; apply eq
  rw [UScalar.wrapping_add_bv_eq,h.2.2]

theorem sub (x y : UScalar t) : Keeps (x - y) (ok (UScalar.wrapping_sub x y)) := by
  constructor
  intro a run
  have h := UScalar.sub_equiv x y
  rw [run,Result.match.ok] at h
  apply congrArg ok; apply eq
  rw [UScalar.wrapping_sub_bv_eq,h.2.2]

theorem mul (x y : UScalar t) : Keeps (x * y) (ok (UScalar.wrapping_mul x y)) := by
  constructor
  intro a run
  have h := UScalar.mul_equiv x y
  change UScalar.mul x y = _ at run
  rw [run,Result.match.ok] at h
  apply congrArg ok; apply eq
  rw [UScalar.wrapping_mul_bv_eq,h.2.2]

/-- Aeneas uses U32 for the shift operand of a wrapping shift, but
    translates mixed-width `<<`/`>>` without converting the count. These
    conversions preserve the low bits used by Rust at every word width. -/
private theorem divides (t : UScalarTy) : t.numBits ∣ 2^32 := by
  cases t <;> try decide
  rw [UScalarTy.Usize_numBits_eq]
  rcases System.Platform.numBits_eq with h|h <;> rw [h] <;> decide

theorem unsigned_count (t : UScalarTy) {u} (s : UScalar u) :
    (UScalar.cast .U32 s).val % t.numBits = s.val % t.numBits := by
  rw [UScalar.cast_val_eq,UScalarTy.U32_numBits_eq,Nat.mod_mod_of_dvd _ (divides t)]

theorem signed_count (t : UScalarTy) {u} (s : IScalar u) :
    (IScalar.hcast .U32 s).val % t.numBits = (s.val % (t.numBits : Int)).toNat := by
  rw [IScalar.hcast_val_eq,UScalarTy.U32_numBits_eq]
  have d : (t.numBits : Int) ∣ 2^32 := by exact_mod_cast divides t
  rw [← Int.emod_emod_of_dvd s.val d]
  have pos : (0 : Int) < 2^32 := by decide
  have nonneg := Int.emod_nonneg s.val (ne_of_gt pos)
  generalize h : s.val % (2^32 : Int) = a at *
  rw [← Int.toNat_of_nonneg nonneg,← Int.natCast_emod]
  simp only [Int.toNat_natCast]

private theorem positive_count {u} (s : IScalar u) (h : s.val ≥ 0) :
    (IScalar.hcast .U32 s).val % t.numBits = s.toNat % t.numBits := by
  rw [signed_count,← Int.toNat_of_nonneg h,← Int.natCast_emod,Int.toNat_natCast]

private theorem left (x : UScalar t) (s : Nat) (c : U32)
    (sameBits : c.val % t.numBits = s % t.numBits) :
    Keeps (x.shiftLeft s) (ok (UScalar.wrapping_shl x c)) := by
  constructor
  intro a run
  unfold UScalar.shiftLeft at run
  split at run
  · rename_i lt
    cases ok_injective run
    apply congrArg ok; apply eq
    rw [UScalar.wrapping_shl_bv_eq,sameBits,Nat.mod_eq_of_lt lt]
  · exact absurd run fail_not_ok

private theorem right (x : UScalar t) (s : Nat) (c : U32)
    (sameBits : c.val % t.numBits = s % t.numBits) :
    Keeps (x.shiftRight s) (ok (UScalar.wrapping_shr x c)) := by
  constructor
  intro a run
  unfold UScalar.shiftRight at run
  split at run
  · rename_i lt
    cases ok_injective run
    apply congrArg ok; apply eq
    rw [UScalar.wrapping_shr_bv_eq,sameBits,Nat.mod_eq_of_lt lt]
  · exact absurd run fail_not_ok

theorem shl {u} (x : UScalar t) (s : UScalar u) :
    Keeps (x <<< s) (ok (UScalar.wrapping_shl x (UScalar.cast .U32 s))) :=
  left x s.val _ (unsigned_count _ s)

theorem shr {u} (x : UScalar t) (s : UScalar u) :
    Keeps (x >>> s) (ok (UScalar.wrapping_shr x (UScalar.cast .U32 s))) :=
  right x s.val _ (unsigned_count _ s)

theorem shli {u} (x : UScalar t) (s : IScalar u) :
    Keeps (x <<< s) (ok (UScalar.wrapping_shl x (IScalar.hcast .U32 s))) := by
  constructor
  intro a run
  change UScalar.shiftLeft_IScalar x s = _ at run
  unfold UScalar.shiftLeft_IScalar at run
  split at run
  · rename_i nonneg
    exact (left x s.toNat _ (positive_count s nonneg)).ret run
  · exact absurd run fail_not_ok

theorem shri {u} (x : UScalar t) (s : IScalar u) :
    Keeps (x >>> s) (ok (UScalar.wrapping_shr x (IScalar.hcast .U32 s))) := by
  constructor
  intro a run
  change UScalar.shiftRight_IScalar x s = _ at run
  unfold UScalar.shiftRight_IScalar at run
  split at run
  · rename_i nonneg
    exact (right x s.toNat _ (positive_count s nonneg)).ret run
  · exact absurd run fail_not_ok

theorem unpack {γ : Type} {f g : α → β → Result γ} {x : α × β}
    (h : Keeps (f x.1 x.2) (g x.1 x.2)) : Keeps (Std.uncurry f x) (Std.uncurry g x) := by
  cases x; exact h

theorem branch {p : Prop} [Decidable p] {a b c d : Result α} (left : Keeps a c)
    (right : Keeps b d) : Keeps (if p then a else b) (if p then c else d) := by
  split <;> assumption

theorem lifted {x : Result α} {v : α} {f g : α → Result β} (h : Keeps x (ok v))
    (tail : Keeps (f v) (g v)) : Keeps (Std.bind x f) (Std.bind (Std.lift v) g) :=
  value h tail

/-- A checked subcomputation can be accounted for even if the release
    expression was already evaluated (e.g. reordered pure index arithmetic). -/
theorem checked {x : Result α} {v : α} {f : α → Result β} {r : Result β} (h : Keeps x (ok v))
    (tail : Keeps (f v) r) : Keeps (Std.bind x f) r := by
  simpa only [bind_ok] using value (g := fun _ => r) h tail

/-- Use exactly the same computed index in both tails, even when the
    release translation repeats the sum rather than naming a temporary. -/
theorem index {x y : Usize} {f g : Usize → Result α}
    (tail : Keeps (f (Usize.wrapping_add x y)) (g (Usize.wrapping_add x y))) :
    Keeps (Std.bind (x + y) f) (Std.bind (Std.lift (Usize.wrapping_add x y)) g) :=
  lifted (add x y) tail

theorem repeatIndex {x y : Usize} {d : Result α} {g : Usize → Result α}
    (tail : Keeps d (g (Usize.wrapping_add x y))) :
    Keeps d (Std.bind (Std.lift (Usize.wrapping_add x y)) g) := by
  rw [Std.lift,bind_ok]; exact tail

theorem offset {x y : Usize} {f g : Usize → Result α}
    (tail : Keeps (f (Usize.wrapping_sub x y)) (g (Usize.wrapping_sub x y))) :
    Keeps (Std.bind (x - y) f) (Std.bind (Std.lift (Usize.wrapping_sub x y)) g) :=
  lifted (sub x y) tail

theorem repeatOffset {x y : Usize} {d : Result α} {g : Usize → Result α}
    (tail : Keeps d (g (Usize.wrapping_sub x y))) :
    Keeps d (Std.bind (Std.lift (Usize.wrapping_sub x y)) g) := by
  rw [Std.lift,bind_ok]; exact tail

theorem scale {x y : Usize} {f g : Usize → Result α}
    (tail : Keeps (f (Usize.wrapping_mul x y)) (g (Usize.wrapping_mul x y))) :
    Keeps (Std.bind (x * y) f) (Std.bind (Std.lift (Usize.wrapping_mul x y)) g) :=
  lifted (mul x y) tail

theorem repeatScale {x y : Usize} {d : Result α} {g : Usize → Result α}
    (tail : Keeps d (g (Usize.wrapping_mul x y))) :
    Keeps d (Std.bind (Std.lift (Usize.wrapping_mul x y)) g) := by
  rw [Std.lift,bind_ok]; exact tail

/-- Match the checked head before unfolding any of the callee on the right. -/
theorem castRight {x y z : Result α} (sim : Keeps x y) (h : y = z) : Keeps x z := h ▸ sim

end Keeps

/-- Open the width-specific Aeneas wrappers but not the underlying shift.
    A changed count should leave a comparison between two small operands,
    never evaluate a symbolic BitVec shift to try to close the goal. -/
macro "same_shift" : tactic => `(tactic|
  (delta Std.lift U8.wrapping_shl U16.wrapping_shl U32.wrapping_shl U64.wrapping_shl
    U128.wrapping_shl Usize.wrapping_shl U8.wrapping_shr U16.wrapping_shr U32.wrapping_shr
    U64.wrapping_shr U128.wrapping_shr Usize.wrapping_shr
   with_reducible exact Eq.refl _))

/-- Structural rules for two translated monadic computations. Unmatched
    calls remain proof goals to discharge with the corresponding callee
    theorem. In particular no arithmetic premise is added to the caller. -/
macro "follow_profile" : tactic => `(tactic|
  repeat' first
  | with_reducible exact Keeps.same _
  | with_reducible apply Keeps.index
  | with_reducible apply Keeps.offset
  | with_reducible apply Keeps.scale
  | with_reducible apply Keeps.repeatIndex
  | with_reducible apply Keeps.repeatOffset
  | with_reducible apply Keeps.repeatScale
  | with_reducible apply Keeps.step
  | with_reducible apply Keeps.unpack
  | with_reducible apply Keeps.branch
  | with_reducible apply Keeps.iterate
  | intro v
  | (with_reducible apply Keeps.castRight (Keeps.add ..)); rfl
  | (with_reducible apply Keeps.castRight (Keeps.sub ..)); rfl
  | (with_reducible apply Keeps.castRight (Keeps.mul ..)); rfl
  | (with_reducible apply Keeps.castRight (Keeps.shli ..)); same_shift
  | (with_reducible apply Keeps.castRight (Keeps.shri ..)); same_shift
  | (with_reducible apply Keeps.castRight (Keeps.shl ..)); same_shift
  | (with_reducible apply Keeps.castRight (Keeps.shr ..)); same_shift
  | dsimp only [Std.uncurry]
  | (split <;> rename_i h <;> try rw [h]))

/-- Unfold the two named loops and their two step functions. -/
macro "walk_profile " f:ident " / " g:ident : tactic => do
  let left := Lean.mkIdentFrom f (f.getId ++ `body)
  let right := Lean.mkIdentFrom g (g.getId ++ `body)
  `(tactic| (unfold $f:ident $g:ident $left:ident $right:ident; follow_profile))

end Source.Profile
