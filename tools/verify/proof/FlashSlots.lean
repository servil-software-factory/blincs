import FlashChecks

/-! Which parts of the cache can affect one attempt? The index list
    depends only on the selector. Even a failed attempt is unchanged by
    changing the reader outside those positions. -/
open Aeneas Aeneas.Std Result rust_restore
namespace Source.Compact
open Desktop.Lookup

set_option maxRecDepth 22000
set_option maxHeartbeats 1700000

def siblings : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, i => (2^(n+1) + sib i) :: siblings n (i/2)

def slots (x : Key) : List Nat :=
  let i := leaf x / 128
  1 :: (128+i) :: siblings 7 i

private theorem shape (n i : Nat) (hi : i < 2^n) :
    (siblings n i).length = n ∧ (siblings n i).Nodup ∧
    ∀ j ∈ siblings n i, 2 ≤ j ∧ j < 2^(n+1) ∧ j ≠ 2^n + i := by
  induction n generalizing i with
  | zero => simp [siblings]
  | succ n ih =>
    have up : i/2 < 2^n := by rw [Nat.pow_succ] at hi;omega
    obtain ⟨len,uniq,range⟩ := ih _ up
    have neq : sib i ≠ i := by unfold sib;split <;> omega
    have fit := sib_lt hi
    rw [siblings,List.length_cons,len,List.nodup_cons]
    refine ⟨rfl,⟨fun h => ?_,uniq⟩,?_⟩
    · have := range _ h;omega
    intro j hj
    rw [Nat.pow_succ 2 (n+1)]
    rcases List.mem_cons.mp hj with h | h
    · have low : 2 ≤ 2^(n+1) := by rw [Nat.pow_succ];have := Nat.two_pow_pos n;omega
      omega
    · have := range j h;omega

/-- Nine distinct indices from 1 through 255; never the unused slot zero. -/
theorem slot_set (x : Key) :
    (slots x).length = 9 ∧ (slots x).Nodup ∧ ∀ j ∈ slots x, 1 ≤ j ∧ j < 256 := by
  obtain ⟨len,uniq,range⟩ := shape 7 (leaf x / 128) (by have := leaf_lt x;omega)
  have := leaf_lt x
  simp only [slots,List.length_cons,len,List.nodup_cons,List.mem_cons]
  refine ⟨trivial,⟨?_,?_,uniq⟩,?_⟩
  · rintro (h | h)
    · omega
    · have := range _ h;omega
  · intro h;have := range _ h;omega
  rintro j (h | h | h)
  · omega
  · omega
  · have := range _ h;omega

private theorem common {α β : Type} {k : Result α} {f g : α → Result β}
    (h : ∀ v, f v = g v) : Std.bind k f = Std.bind k g := congrArg (Std.bind k) (funext h)

variable [lib : blincs_verify.Engine] {F G : Type} (d : Reader F) (a : F) (e : Reader G) (b : G)

private theorem loop_local (p : Key) (start : Signature) (cur : Leaf) (n h i : Nat)
    (height : h+n = 14) (index : i < 2^n)
    (same : ∀ j ∈ siblings n i, d.call a (word j) = e.call b (word j)) :
    release.compact.CompactSignet.sign_once_loop d 6432#usize (Fast.spanR h 14) a start ⟨p⟩ cur (word i) =
    release.compact.CompactSignet.sign_once_loop e 6432#usize (Fast.spanR h 14) b start ⟨p⟩ cur (word i) := by
  induction n generalizing h i cur start with
  | zero =>
    have top : h = 14 := by omega
    subst h
    unfold release.compact.CompactSignet.sign_once_loop
    conv => lhs;rw [loop.eq_1]
    conv => rhs;rw [loop.eq_1]
    simp only [release.compact.CompactSignet.sign_once_loop.body,Fast.stop,bind_ok,uncurry_apply_pair]
  | succ n ih =>
    have width : 14-h = n+1 := by omega
    have up : i/2 < 2^n := by rw [Nat.pow_succ] at index;omega
    obtain ⟨put,_,body⟩ := step p start cur h i (by omega) (by rwa [width])
    rw [siblings] at same
    have first := same _ List.mem_cons_self
    unfold release.compact.CompactSignet.sign_once_loop
    conv => lhs;rw [loop.eq_1]
    conv => rhs;rw [loop.eq_1]
    simp only [body,width,first,Std.bind_assoc,bind_ok]
    apply common;intro other
    apply common;intro digest
    exact ih (put other) (low16 digest) (h+1) _ (by omega) up fun j hj => same j (List.mem_cons_of_mem _ hj)

variable [ops : Workers]

theorem locality (s : Handle) (r x : Key) (start : Signature)
    (same : ∀ j ∈ slots x, d.call a (word j) = e.call b (word j)) :
    release.compact.CompactSignet.sign_once d s r x a start =
      release.compact.CompactSignet.sign_once e s r x b start := by
  have root : d.call a 1#usize = e.call b 1#usize := by
    simpa only [sz (i := 1) (by decide)] using same 1 (by simp [slots])
  have block := same (128 + leaf x / 128) (by simp [slots])
  have upper (out cur) := loop_local d a e b s.pk.p out cur 7 7 (leaf x / 128) rfl
    (by have := leaf_lt x;omega) (fun j hj => same j (by simp [slots,hj]))
  simp only [release.compact.CompactSignet.sign_once,root,release.params.PublicKey.engine,keyed,
    selector,coordinates,Std.lift,bind_ok,target,wide,release.params.COMPACT_CACHE_MIN_H,
    release.params.H_L2,quotient,split_leaf x,upper_start,block,upper]

end Source.Compact
#print axioms Source.Compact.slot_set
#print axioms Source.Compact.locality
