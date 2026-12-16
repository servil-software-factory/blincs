import FlashSlots

/-! With a fixed signing request, changing the cache can prevent a
    return. Two *different* returned signatures, however, would exhibit
    a collision in the 16-byte output of a particular parent operation.
    This is an implication, not a bound on its probability. -/
open Aeneas Aeneas.Std Result rust_restore SlincsV2S1
namespace Source.Compact
open Desktop.Lookup

private theorem unpack {a b c d : Leaf} (h : pair a b = pair c d) : a = c ∧ b = d := by
  have e : a.val ++ b.val = c.val ++ d.val := by simpa [pair] using congrArg Std.Array.val h
  obtain ⟨l,r⟩ := List.append_inj e (by simp)
  exact ⟨Std.Array.ext _ _ l,Std.Array.ext _ _ r⟩

private theorem ordered {i : Nat} {a b c d : Leaf} (h : children i a b = children i c d) :
    a = c ∧ b = d := by
  by_cases even : i % 2 = 0
  · simp only [children,even,↓reduceIte] at h;exact unpack h
  · simp only [children,even,↓reduceIte] at h;exact (unpack h).symm

variable [lib : blincs_verify.Engine]

/-- Distinct ordered 32-byte pairs, same public seed and layer-2 node
    address, equal first 16 output bytes. Never require the full 32-byte
    outputs to agree. The operation is the one supplied to this signer. -/
def Collision (p : Key) : Prop :=
  ∃ (h j : Nat) (l r a b : Key), 7 < h ∧ h ≤ 14 ∧ j < 2^(14-h) ∧ l ≠ r ∧
    lib.compress p l.to_slice (word (tHtNode 2 0 h j)) = ok a ∧
    lib.compress p r.to_slice (word (tHtNode 2 0 h j)) = ok b ∧ low16 a = low16 b

theorem Path.compare {p n i u us v vs top} {f g : Usize → Result Leaf}
    (height : n ≤ 7) (index : i < 2^n)
    (a : Path f p n i u us top) (b : Path g p n i v vs top) :
    (u = v ∧ ∀ j ∈ siblings n i, f (word j) = g (word j)) ∨ Collision p := by
  induction a generalizing v vs with
  | root => cases b;left;simp [siblings]
  | @next n i cur x d xs root hit hash _ ih =>
    cases b with
    | @next _ _ _ y e ys _ got other more =>
      have up : i/2 < 2^n := by rw [Nat.pow_succ] at index;omega
      rcases ih (by omega) up more with ⟨eq,agree⟩ | col
      · by_cases same : children i cur x = children i v y
        · obtain ⟨node,sib_eq⟩ := ordered same
          left;refine ⟨node,?_⟩
          intro j hj
          rw [siblings] at hj
          rcases List.mem_cons.mp hj with rfl | h
          · rw [hit,got,sib_eq]
          · exact agree j h
        · right
          exact ⟨14-n,i/2,_,_,d,e,by omega,by omega,by rwa [show 14-(14-n) = n by omega],same,hash,other,eq⟩
      · exact .inr col

variable [ops : Workers] {F G : Type} (d : Reader F) (a : F) (e : Reader G) (b : G)

theorem agreement {s : Handle} {x : Key} {y z : Signature} {f g : Usize → Result Leaf}
    (left : Auth s f x y) (right : Auth s g x z) :
    (∀ j ∈ slots x, f (word j) = g (word j)) ∨ Collision s.pk.p := by
  obtain ⟨root,_,_,_,_,_,_,_,block,trail,_⟩ := left
  obtain ⟨root',_,_,_,_,_,_,_,block',trail',_⟩ := right
  rcases Path.compare (by decide) (by have := leaf_lt x;omega) trail trail' with ⟨sub,rest⟩ | h
  · left;intro j hj
    simp only [slots,List.mem_cons] at hj
    rcases hj with rfl | rfl | h
    · rw [sz (i := 1) (by decide),root,root']
    · rw [block,block',sub]
    · exact rest j h
  · exact .inr h

/-- No assumption of a truthful reader, honest signing, or honest
    self-verification. All non-cache services (including derivation) are
    the same in both attempts, not assumed to implement any specification. -/
theorem stable (s : Handle) (o : Key) (m : S U8) (start y z : Signature)
    (l : release.compact.CompactSignet.imprint_into d s o m a start = ok y)
    (r : release.compact.CompactSignet.imprint_into e s o m b start = ok z) :
    y = z ∨ Collision s.pk.p := by
  obtain ⟨salt,x,ds,left,_⟩ := (imprint d a ..).mp l
  obtain ⟨_,_,dt,right,_⟩ := (imprint e b ..).mp r
  rw [ds] at dt;cases ok_injective dt
  rcases agreement (checks _ _ _ _ _ _ _ left) (checks _ _ _ _ _ _ _ right) with same | col
  · left;rw [locality d a e b _ _ _ _ same,right] at left;exact (ok_injective left).symm
  · exact .inr col

end Source.Compact
#print axioms Source.Compact.Path.compare
#print axioms Source.Compact.agreement
#print axioms Source.Compact.stable
