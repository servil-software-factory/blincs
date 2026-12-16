/-! Compare the two Charon spellings of the innermost compact FORS
    loop up to the next iteration of *either* enclosing loop. Work atoms
    include their original operand and unwind data. Branch indices select
    original decision operands. This is an instruction-order check, not
    a semantics of MIR, the borrow checker or any of the atoms. -/
namespace Source.Compact.Exits

inductive Code
  | work (ops : List Nat)
  | branch (id : Nat) (left right : Code)
  | seq (head tail : Code)
  | leave
  | again

inductive Edge
  | inner
  | outer
  | invalid
  deriving DecidableEq

inductive Tree
  | act (id : Nat) (rest : Tree)
  | branch (id : Nat) (left right : Tree)
  | jump (to : Edge)

def Code.expand (code : Code) (next resume exit : Tree) : Tree := match code with
  | .work ids => ids.foldr Tree.act next
  | .branch k a b => .branch k (a.expand next resume exit) (b.expand next resume exit)
  | .seq a b => a.expand (b.expand next resume exit) resume exit
  | .leave => exit
  | .again => resume

def Tree.paths (endAt : Edge) : Tree → Nat
  | .act _ t => t.paths endAt
  | .branch _ a b => a.paths endAt + b.paths endAt
  | .jump dest => if dest = endAt then 1 else 0

structure Program where
  iteration : Code
  following : Code

def Program.unroll (p : Program) : Tree :=
  let bad := Tree.jump .invalid
  p.iteration.expand bad (.jump .inner) (p.following.expand bad (.jump .outer) bad)

def Preserved (before after : Program) : Prop :=
  before.unroll = after.unroll ∧ after.unroll.paths .invalid = 0 ∧
    after.unroll.paths .inner = 4 ∧ after.unroll.paths .outer = 3
end Source.Compact.Exits
