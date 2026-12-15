import Blincs.Compress
import Blincs.Spec.Blake3

/-! No assumption on the hash. Split the BLAKE3 pseudocode at a round boundary,
so the kernel need never unfold seven rounds of ARX expressions at once. -/
namespace Blincs.B3
open Blake3

abbrev V := Vector UInt32 16

def CV.vec (h : CV) : Vector UInt32 8 :=
  #v[h.lo.x, h.lo.y, h.lo.z, h.lo.w, h.hi.x, h.hi.y, h.hi.z, h.hi.w]

def Block.vec (s : Block) : V :=
  #v[s.a.x, s.a.y, s.a.z, s.a.w, s.b.x, s.b.y, s.b.z, s.b.w,
     s.c.x, s.c.y, s.c.z, s.c.w, s.d.x, s.d.y, s.d.z, s.d.w]

private abbrev Quarter := V → Fin 16 → Fin 16 → Fin 16 → Fin 16 → Word → Word → V

private def columnStep (g : Quarter) (v m : V) : V :=
  let v := g v 0 4 8 12 m[0] m[1]
  let v := g v 1 5 9 13 m[2] m[3]
  let v := g v 2 6 10 14 m[4] m[5]
  g v 3 7 11 15 m[6] m[7]

private def diagonalStep (g : Quarter) (v m : V) : V :=
  let v := g v 0 5 10 15 m[8] m[9]
  let v := g v 1 6 11 12 m[10] m[11]
  let v := g v 2 7 8 13 m[12] m[13]
  g v 3 4 9 14 m[14] m[15]

private def step (v m : V) : V := diagonalStep G (columnStep G v m) m

private def repeatStep (f : V → V → V) : Nat → V → V → V
  | 0, v, _ => v
  | n+1, v, m => repeatStep f n (f v m) (PERMUTE m)

set_option maxRecDepth 4096
set_option maxHeartbeats 600000

private theorem permute_ok (m : Block) : (permute m).vec = PERMUTE m.vec := by rfl

-- Work one G at a time: after each call, return to the literal vector
-- representation rather than normalizing a chain of 64 dependent `set`s.
private theorem col0 (s : Block) (x y : UInt32) : G s.vec 0 4 8 12 x y =
    (let q := mix s.a.x s.b.x s.c.x s.d.x x y
     Block.mk {s.a with x := q.x} {s.b with x := q.y} {s.c with x := q.z} {s.d with x := q.w}).vec := rfl
private theorem col1 (s : Block) (x y : UInt32) : G s.vec 1 5 9 13 x y =
    (let q := mix s.a.y s.b.y s.c.y s.d.y x y
     Block.mk {s.a with y := q.x} {s.b with y := q.y} {s.c with y := q.z} {s.d with y := q.w}).vec := rfl
private theorem col2 (s : Block) (x y : UInt32) : G s.vec 2 6 10 14 x y =
    (let q := mix s.a.z s.b.z s.c.z s.d.z x y
     Block.mk {s.a with z := q.x} {s.b with z := q.y} {s.c with z := q.z} {s.d with z := q.w}).vec := rfl
private theorem col3 (s : Block) (x y : UInt32) : G s.vec 3 7 11 15 x y =
    (let q := mix s.a.w s.b.w s.c.w s.d.w x y
     Block.mk {s.a with w := q.x} {s.b with w := q.y} {s.c with w := q.z} {s.d with w := q.w}).vec := rfl
private theorem diag0 (s : Block) (x y : UInt32) : G s.vec 0 5 10 15 x y =
    (let q := mix s.a.x s.b.y s.c.z s.d.w x y
     Block.mk {s.a with x := q.x} {s.b with y := q.y} {s.c with z := q.z} {s.d with w := q.w}).vec := rfl
private theorem diag1 (s : Block) (x y : UInt32) : G s.vec 1 6 11 12 x y =
    (let q := mix s.a.y s.b.z s.c.w s.d.x x y
     Block.mk {s.a with y := q.x} {s.b with z := q.y} {s.c with w := q.z} {s.d with x := q.w}).vec := rfl
private theorem diag2 (s : Block) (x y : UInt32) : G s.vec 2 7 8 13 x y =
    (let q := mix s.a.z s.b.w s.c.x s.d.y x y
     Block.mk {s.a with z := q.x} {s.b with w := q.y} {s.c with x := q.z} {s.d with y := q.w}).vec := rfl
private theorem diag3 (s : Block) (x y : UInt32) : G s.vec 3 4 9 14 x y =
    (let q := mix s.a.w s.b.x s.c.y s.d.z x y
     Block.mk {s.a with w := q.x} {s.b with x := q.y} {s.c with y := q.z} {s.d with z := q.w}).vec := rfl

private theorem columns_ok (s m : Block) : (columns s m).vec = columnStep G s.vec m.vec := by
  have a := col0; have b := col1; have c := col2; have d := col3
  generalize G = g at a b c d ⊢
  unfold columns
  generalize mix = f at a b c d ⊢
  as_aux_lemma =>
    unfold columnStep
    dsimp only
    rw [a, b, c, d]
    rfl

private theorem diagonals_ok (s m : Block) : (diagonals s m).vec = diagonalStep G s.vec m.vec := by
  have a := diag0; have b := diag1; have c := diag2; have d := diag3
  generalize G = g at a b c d ⊢
  unfold diagonals
  generalize mix = f at a b c d ⊢
  as_aux_lemma =>
    unfold diagonalStep
    dsimp only
    rw [a, b, c, d]
    rfl

private theorem round_ok (s m : Block) : (round s m).vec = step s.vec m.vec := by
  rw [round, step, diagonals_ok, columns_ok]

private theorem rounds_ok (n : Nat) (s m : Block) :
    (rounds n s m).vec = repeatStep step n s.vec m.vec := by
  induction n generalizing s m with
  | zero => rfl
  | succ i ih => rw [rounds, repeatStep, ih, round_ok, permute_ok]

private def seven (f : V → V → V) (v m : V) : V := Id.run do
  let mut v := v
  let mut m := m
  for _ in [0:7] do
    v := f v m
    m := PERMUTE m
  return v

private theorem seven_eq (f : V → V → V) (v m : V) :
    seven f v m = repeatStep f 7 v m := by
  simp only [seven, Std.Legacy.Range.forIn_eq_forIn_range']
  rfl

private def ff (h : Vector UInt32 8) (v : V) (i : Fin 8) : V :=
  let v := v.set (lo i) (v[lo i] ^^^ v[hi i])
  v.set (hi i) (v[hi i] ^^^ h[i])

private def finish (f : V → Fin 8 → V) (v : V) : V := Id.run do
  let mut v := v
  for i in List.finRange 8 do v := f v i
  return v

private theorem finish_eq (f : V → Fin 8 → V) (v : V) : finish f v =
    f (f (f (f (f (f (f (f v 0) 1) 2) 3) 4) 5) 6) 7 := by rfl

private theorem read_ff (h : Vector UInt32 8) (v : V) (i : Fin 8)
    (j : Nat) (hj : j < 16) :
    (ff h v i)[j] = if i.val = j then v[i.val] ^^^ v[i.val + 8]
      else if i.val + 8 = j then v[i.val + 8] ^^^ h[i] else v[j] := by
  unfold ff
  have rd (a : V) (k : Fin 16) : a[k] = a[k.val] := rfl
  simp only [rd, Vector.getElem_set, lo, hi]
  by_cases h₀ : i.val = j
  · simp only [ite_eq_left h₀, ite_eq_right (show i.val + 8 ≠ j by omega)]
  · simp only [ite_eq_right h₀, ite_eq_right (show i.val ≠ i.val + 8 by omega)]

private theorem folded (h : Vector UInt32 8) (s : Block) :
    first8 (finish (ff h) s.vec) = (CV.mk (xorRow s.a s.c) (xorRow s.b s.d)).vec := by
  have fst (v : V) : first8 v = #v[v[0],v[1],v[2],v[3],v[4],v[5],v[6],v[7]] := rfl
  rw [finish_eq, fst]
  simp [read_ff]
  rfl

private theorem spec (h : CV) (m : Block) (t : UInt64) (len flags : UInt32) :
    BLAKE3_COMPRESS h.vec m.vec t len flags =
      finish (ff h.vec) (seven step (initial h t len flags).vec m.vec) := by rfl

/-- All eight folded words for every state, message block, counter, length and flag word. -/
theorem compress_eq (h : CV) (m : Block) (t : UInt64) (len flags : UInt32) :
    (compress h m t len flags).vec = first8 (BLAKE3_COMPRESS h.vec m.vec t len flags) := by
  rw [spec, seven_eq, ← rounds_ok, folded]
  rfl

end Blincs.B3
