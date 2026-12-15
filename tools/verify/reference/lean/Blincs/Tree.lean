import SlincsV2EndToEnd

/-! One build supports both a root and any authentication path. The top
level lives for the lifetime of the key. The smaller trees can be reclaimed
as soon as we have taken the two results. No external cache is loaded. -/
namespace Blincs
open SlincsV2EndToEnd

inductive Tree (α : Type) where
  | leaf (val : α)
  | fork (val : α) (left right : Tree α)

namespace Tree
variable {α : Type}

def root : Tree α → α
  | .leaf a | .fork a _ _ => a

/-- A complete tree of height `h` with global node index `u` at height `h`. -/
def build (join : Nat → Nat → α → α → α) (leafAt : Nat → α) : Nat → Nat → Tree α
  | 0, u => .leaf (leafAt u)
  | h+1, u =>
    let l := build join leafAt h (2*u)
    let r := build join leafAt h (2*u+1)
    .fork (join (h+1) u l.root r.root) l r

/-- Descend on the public index; return siblings from the bottom up. -/
def path : Tree α → Nat → Nat → List α
  | .leaf _, _, _ => []
  | .fork _ l r, height, i =>
    let h := height - 1
    if i / 2^h % 2 = 0 then l.path h i ++ [r.root] else r.path h i ++ [l.root]

variable (join : Nat → Nat → α → α → α) (f : Nat → α)

theorem root_build (h u : Nat) : (build join f h u).root = merkleBuild join f h u := by
  induction h generalizing u with
  | zero => rfl
  | succ h ih => rw [build, root, ih, ih, merkleBuild]

private theorem snoc (n a i : Nat) :
    merkleAuthFrom join f a (n+1) i = merkleAuthFrom join f a n i ++
      [merkleBuild join f (a+n) (if i / 2^n % 2 = 0 then i / 2^n + 1 else i / 2^n - 1)] := by
  induction n generalizing a i with
  | zero => simp [merkleAuthFrom]
  | succ n ih =>
    have h : i / 2 / 2^n = i / 2^(n+1) := by
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
    rw [merkleAuthFrom, ih, h, merkleAuthFrom, List.cons_append, show a+1+n = a+(n+1) by omega]

theorem path_build (h i u : Nat) (hu : i / 2^h = u) :
    (build join f h u).path h i = merkleAuth join f h i := by
  unfold merkleAuth
  induction h generalizing u with
  | zero => rfl
  | succ h ih =>
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul] at hu
    rw [build, path, Nat.add_sub_cancel, snoc, Nat.zero_add]
    split
    · have a : i / 2^h = 2*u := by omega
      rw [ih _ a, root_build, a]
    · have a : i / 2^h = 2*u+1 := by omega
      rw [ih _ a, root_build, a, Nat.add_sub_cancel]

end Tree
end Blincs
