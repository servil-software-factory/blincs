import FlashStep

/-! The C3 value is recomputed from the same seven siblings that go on the
    wire. A cache may supply arbitrary bytes; its callback and the low-level
    compression slot must report each of these values for a normal return. -/
open Aeneas Aeneas.Std Result ControlFlow rust_restore SlincsV2S1
namespace Source.Compact
open Desktop.Lookup

variable [lib : blincs_verify.Engine]

/-- Index the path by the number of edges left to the root. At depth
    n+1 in the heap, nodes start at slot 2^(n+1) and the parent index
    is floor(i/2). No slot zero, and no whole-tree assumption. -/
inductive Path (fetch : Usize → Result Leaf) (p : Key) :
    Nat → Nat → Leaf → List Leaf → Leaf → Prop
  | root {r} : Path fetch p 0 0 r [] r
  | next {n i cur a digest path root}
      (slot : fetch (word (2^(n+1) + sib i)) = ok a)
      (hash : lib.compress p (children i cur a).to_slice (word (tHtNode 2 0 (14-n) (i/2))) = ok digest)
      (more : Path fetch p n (i/2) (low16 digest) path root) :
      Path fetch p (n+1) i cur (a::path) root

theorem Path.length {fetch p n i cur path root} (run : Path fetch p n i cur path root) :
    path.length = n := by induction run <;> simp_all

variable {F : Type} {d : Reader F} {read : F} {p : Key}

private theorem finished (d : Reader F) (read : F) (p : Key) (start : Signature) (cur : Leaf) :
    release.compact.CompactSignet.sign_once_loop d 6432#usize (Fast.spanR 14 14) read start ⟨p⟩ cur (word 0) =
      ok (start,cur) := by
  unfold release.compact.CompactSignet.sign_once_loop
  rw [loop.eq_1]
  simp only [release.compact.CompactSignet.sign_once_loop.body,Fast.stop,bind_ok,uncurry_apply_pair]

/-- The checked profile's range, child order and assertions are not
    premises: this inverts an actual successful release loop. -/
theorem path {start out : Signature} {cur root : Leaf} (n h i : Nat) (height : h+n = 14) (index : i < 2^n)
    (run : release.compact.CompactSignet.sign_once_loop d 6432#usize (Fast.spanR h 14)
      read start ⟨p⟩ cur (word i) = ok (out,root)) :
    ∃ xs, Path (d.call read) p n i cur xs root ∧
      out.val = start.val.take (offset h) ++ (xs.map Std.Array.val).flatten := by
  induction n generalizing h i cur start with
  | zero =>
    have top : h = 14 := by omega
    have head : i = 0 := by simp at index; omega
    subst h i
    rw [finished] at run
    cases ok_injective run
    exact ⟨[],.root,by simp [offset,List.take_of_length_le]⟩
  | succ n ih =>
    have width : 14-h = n+1 := by omega
    obtain ⟨put,stored,body⟩ := step p start cur h i (by omega) (by rwa [width])
    have one := body d read
    unfold release.compact.CompactSignet.sign_once_loop at run
    rw [loop.eq_1] at run
    simp only [one,Std.bind_assoc] at run
    obtain ⟨a,hit,stage⟩ := Guards.finishes.mp run
    obtain ⟨digest,hash,next⟩ := Guards.finishes.mp stage
    simp only [bind_ok] at next
    have up : i/2 < 2^n := by rw [Nat.pow_succ] at index;omega
    obtain ⟨xs,more,wire⟩ := ih (h+1) (i/2) (by omega) up next
    rw [width] at hit
    rw [show h+1 = 14-n by omega] at hash
    refine ⟨a::xs,.next hit hash more,?_⟩
    rw [wire,stored,List.map_cons,List.flatten_cons,List.append_assoc]

/-- Conversely there is no hidden demand for another sibling or a hash
    beyond the root. A supplied path with these replies runs to completion. -/
theorem of_path {n i cur xs root} (relay : Path (d.call read) p n i cur xs root)
    (h : Nat) (height : h+n = 14) (index : i < 2^n) (start : Signature) :
    ∃ out, release.compact.CompactSignet.sign_once_loop d 6432#usize (Fast.spanR h 14)
      read start ⟨p⟩ cur (word i) = ok (out,root) := by
  induction relay generalizing h start with
  | root =>
    have top : h = 14 := by omega
    subst h; exact ⟨_,finished d read p start _⟩
  | @next n i cur a digest xs root hit hash _ ih =>
    have width : 14-h = n+1 := by omega
    obtain ⟨put,_,body⟩ := step p start cur h i (by omega) (by rwa [width])
    have one := body d read
    have up : i/2 < 2^n := by rw [Nat.pow_succ] at index;omega
    obtain ⟨out,more⟩ := ih (h+1) (by omega) up (put a)
    rw [show 14-n = h+1 by omega] at hash
    refine ⟨out,?_⟩
    unfold release.compact.CompactSignet.sign_once_loop
    rw [loop.eq_1]
    simp only [one,width,hit,bind_ok,hash]
    exact more

end Source.Compact
#print axioms Source.Compact.Path.length
#print axioms Source.Compact.path
#print axioms Source.Compact.of_path
