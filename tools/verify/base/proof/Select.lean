import Octets
open Aeneas Aeneas.Std Result ControlFlow
open SlincsV2EndToEnd SlincsV2Prob SlincsV2Prob.Sample SlincsV2Prob.Capped
namespace Source.Select

abbrev E := MutEnum.E (core.slice.iter.IterMut U16)
def it (s : S U16) (k : Nat) : E := ⟨⟨s,k⟩, word k⟩
def push (k : Nat) (a : U16) (e : E) : E :=
  ⟨⟨e.iter.slice.setAtNat k a,e.iter.i⟩,e.count⟩

def slot (x : Key) := le x.val / 2^176 % 2^30
def digit (x : Key) (i : Nat) := le x.val / 2^(11*i) % 2^11
theorem slot_lt (x : Key) : slot x < 2^30 := Nat.mod_lt _ (by decide)
theorem digit_lt (x : Key) (i : Nat) : digit x i < 2^11 := Nat.mod_lt _ (by decide)
def indices (x : Key) : A U16 16#usize := .from
  (List.ofFn fun i : Fin 16 => word (digit x i.val)) (by simp)

theorem mask : selector.FORS_MASK = ok 2047#u16 := by
  unfold selector.FORS_MASK selector.FORS_A
  rw [shl _ _ (by simp),bind_ok,subW _ _ (by simp [valWord])]; rfl'

theorem host_mask : blincs.params.HYPER_MASK = ok 1073741823#u32 := by
  unfold blincs.params.HYPER_MASK blincs.params.HYPER_BITS
    blincs.params.H_L0 blincs.params.H_L1 blincs.params.H_L2
  rw [addW _ _ (small (by simp)),bind_ok,addW _ _ (small (by rw [wval (small (by simp))]; simp)),bind_ok]
  simp (disch := apply small; decide) only [valLit,wval]
  rw [shl _ _ (by rw [wval (small (by decide))]; decide),bind_ok,wval (small (by decide))]
  rfl'

theorem loop_eq : blincs.coding.parse_selector_loop = selector.parse_selector_loop := by rfl'

theorem next {s : S U16} (len : s.val.length = 16) {k : Nat} (hk : k < 16) :
    selector.core.iter.adapters.enumerate.IteratorEnumerate.next
      (selector.core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIteratorMutAT U16) (it s k) =
    ok (some (word k,s.val[k]'(by omega)), it s (k+1), fun e v =>
      match v with | some (_,a) => push k a e | none => e) := by
  have h : k < s.len.val := by simp [len,hk]
  simp only [selector.core.iter.adapters.enumerate.IteratorEnumerate.next,MutEnum.next,
    it,core.slice.iter.IteratorIterMut.next,h, ↓reduceDIte,bind_ok,uncurry_apply_pair]
  have hw : (word k : Usize).val = k := wval (small (by omega))
  rw [addW _ _ (small (by rw [hw,valLit]; omega)),bind_ok,hw,valLit]
  congr 3; funext e v; cases v <;> rfl

theorem finished {s : S U16} (len : s.val.length = 16) (x : Key) (back : E → E) :
    selector.parse_selector_loop.body x (it s 16) back = ok (done (back (it s 16))) := by
  have h : ¬ 16 < s.len.val := by simp [len]
  simp only [selector.parse_selector_loop.body,
    selector.core.iter.adapters.enumerate.IteratorEnumerate.next,MutEnum.next,
    it,core.slice.iter.IteratorIterMut.next,h, ↓reduceDIte,bind_ok,uncurry_apply_pair]

private theorem read3 (l : List U8) (z : Nat) (h : z/8+2 < l.length) :
    le [l[z/8]'(by omega),l[z/8+1]'(by omega),l[z/8+2]]
      / 2^(z%8) % 2048 = le l / 2^z % 2^11 := by
  rw [← window l z 3 11 (by omega) (by omega)]
  have g : (l.drop (z/8)).take 3 = [l[z/8]'(by omega),l[z/8+1]'(by omega),l[z/8+2]] := by
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
      List.drop_eq_getElem_cons (by omega)]; rfl
  rw [g]; rfl

private theorem band7 (u : Usize) : (u &&& 7#usize).val = u.val % 8 :=
  Nat.and_two_pow_sub_one_eq_mod _ 3

private theorem trunc11 (a : U32) (off : Nat) :
    ((word (a.val >>> off) : U32) &&& core.convert.num.FromU32U16.from 2047#u16).val =
      a.val / 2^off % 2048 := by
  have h : a.val >>> off < 2^32 := lt_of_le_of_lt (Nat.shiftRight_le _ _) a.hBounds
  rw [UScalar.val_and,wval h,Nat.shiftRight_eq_div_pow]
  exact Nat.and_two_pow_sub_one_eq_mod _ 11

private theorem three (a b c : U8) :
    (a.val ||| (word (b.val <<< 8) : U32).val ||| (word (c.val <<< 16) : U32).val) =
      le [a,b,c] := by
  have hb : b.val < 256 := b.hBounds
  have hc : c.val < 256 := c.hBounds
  rw [wval (by rw [Nat.shiftLeft_eq]; change _ < 2^32; omega),
    wval (by rw [Nat.shiftLeft_eq]; change _ < 2^32; omega)]
  exact lo11 a b c

theorem body {s : S U16} (len : s.val.length = 16) (x : Key) {k : Nat} (hk : k < 16)
    (back : E → E) : selector.parse_selector_loop.body x (it s k) back =
    ok (cont (it s (k+1),fun e => back (push k (word (digit x k)) e))) := by
  have wk : (word k : Usize).val = k := wval (small (by omega))
  have h : 11*k/8 + 2 < x.val.length := by rw [x.property,valLit]; omega
  simp only [selector.parse_selector_loop.body, next len hk,bind_ok,uncurry_apply_pair,Std.lift,
    selector.FORS_A,mask]
  rw [mulW _ _ (small (by rw [wk,valLit]; omega)),bind_ok,wk,valLit,Nat.mul_comm k]
  rw [shri _ _ (by decide) (by cases System.Platform.numBits_eq <;> simp [*]),bind_ok,
    show 3#i32.toNat = 3 from rfl, Nat.shiftRight_eq_div_pow, wval (small (by omega))]
  have wb : (word (11*k/2^3) : Usize).val = 11*k/8 := wval (small (by omega))
  simp (disch := (try apply small); rw [wb,valLit]; omega) only [addW,bind_ok]
  simp only [wb,valLit]
  simp (disch := simp only [wval (small (show 11*k/8+1 < 2^32 by omega)),
    wval (small (show 11*k/8+2 < 2^32 by omega)),wb,valLit]; omega) only [ix,bind_ok]
  simp (disch := decide) only [shli,bind_ok]
  rw [shr _ _ (by rw [band7]; change _ < 32; omega),bind_ok]
  have w1 : (word (11*k) : Usize).val = 11*k := wval (small (by omega))
  have we : (word (11*k/8) : Usize).val = 11*k/8 := wb
  have wa : (word (11*k/8+1) : Usize).val = 11*k/8+1 := wval (small (by omega))
  have wc : (word (11*k/8+2) : Usize).val = 11*k/8+2 := wval (small (by omega))
  simp only [U16.Insts.CoreConvertTryFromU32TryFromIntError.try_from,band7,w1,
    show 2^3 = 8 from rfl,we,wa,wc]
  rw [narrow _ (by rw [trunc11]; change _ < 2^16; omega),bind_ok,trunc11]
  simp [IScalar.toNat,three, read3 _ _ h, core.result.Result.expect, digit]

/-- Higher-order loop invariant: every pending borrow return is preserved.
    On the way back from the exhausted iterator the suffix is filled exactly. -/
theorem fill (x : Key) (s : S U16) (len : s.val.length = 16)
    (rem k : Nat) (h : k + rem = 16) (back : E → E) :
    ∃ e, selector.parse_selector_loop (it s k) back x = ok (back e) ∧
      e.iter.slice.val.length = 16 ∧
      ∀ i : Nat, k ≤ i → i < 16 → e.iter.slice.val[i]? = some (word (digit x i)) := by
  induction rem generalizing k back with
  | zero =>
    have k16 : k = 16 := by omega
    subst k
    refine ⟨it s 16, ?_,len,by intros; omega⟩
    unfold selector.parse_selector_loop
    rw [loop.eq_1]; simp only [finished len,bind_ok]
  | succ n ih =>
    obtain ⟨e,he,l,q⟩ := ih (k+1) (by omega) (fun e => back (push k (word (digit x k)) e))
    refine ⟨push k (word (digit x k)) e,?_,?_,?_⟩
    · unfold selector.parse_selector_loop
      rw [loop.eq_1]
      simp only [body len x (show k < 16 by omega),bind_ok]
      exact he
    · simp [push,Slice.setAtNat,l]
    · intro i ki hi
      by_cases hki : k = i
      · subst i; simp [push,Slice.setAtNat,l,show k < 16 by omega]
      · simpa [push,Slice.setAtNat,List.getElem?_set,hki,Ne.symm hki] using q i (by omega) hi

theorem fill0 (x : Key) (a : A U16 16#usize) :
    ∃ e, selector.parse_selector_loop ⟨⟨a.to_slice,0⟩,0#usize⟩ (fun e => e) x = ok e ∧
         a.from_slice e.iter.slice = indices x := by
  obtain ⟨e,he,l,q⟩ := fill x a.to_slice (by simp) 16 0 rfl id
  refine ⟨e,?_,?_⟩
  · exact he
  · apply Std.Array.ext
    rw [Std.Array.from_slice_val _ _ l]
    unfold indices
    rw [Std.Array.from_val]
    apply List.ext_getElem (by simp [l])
    intro i h _
    rw [List.getElem_ofFn]; exact Option.some.inj ((List.getElem?_eq_getElem h).symm.trans
        (q i (Nat.zero_le _) (by omega)))

private theorem slot_eq (x : Key) :
    (core.num.U32.from_le_bytes (Std.Array.make 4#usize
      [x.val[22]'(by simp), x.val[23]'(by simp),x.val[24]'(by simp),x.val[25]'(by simp)])
      &&& 1073741823#u32) = word (slot x) := by
  apply asWord
  rw [UScalar.val_and,fromLE32, Std.Array.make_val]
  have q := window x.val 176 4 30 (by simp) (by decide)
  have g : (x.val.drop 22).take 4 = [x.val[22]'(by simp),x.val[23]'(by simp),
      x.val[24]'(by simp),x.val[25]'(by simp)] := by
    rw [List.drop_eq_getElem_cons (by simp),List.drop_eq_getElem_cons (by simp),
      List.drop_eq_getElem_cons (by simp),List.drop_eq_getElem_cons (by simp)]; rfl
  rw [← g,show 1073741823#u32.val = 2^30-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
  simpa [slot] using q

theorem standalone (x : Key) :
    selector.parse_selector x = ok (indices x,word (slot x)) := by
  obtain ⟨e,he,ha⟩ := fill0 x (Std.Array.repeat 16#usize 0#u16)
  have hm : selector.HYPER_MASK = ok 1073741823#u32 := by
    unfold selector.HYPER_MASK; rw [shli _ _ (by decide) (by decide), bind_ok]; rfl'
  simp (disch := simp) only [selector.parse_selector,Std.Array.to_slice_mut,Std.lift,bind_ok,
    uncurry_apply_pair,core.slice.Slice.iter_mut,
    selector.core.iter.traits.iterator.Iterator.enumerate.trait_default,he,ha,ix,hm]
  simp only [valLit,slot_eq]

theorem host (x : Key) :
    blincs.coding.parse_selector x = ok ⟨indices x,word (slot x)⟩ := by
  obtain ⟨e,he,ha⟩ := fill0 x (Std.Array.repeat 16#usize 0#u16)
  simp (disch := simp) only [blincs.coding.parse_selector,Std.Array.to_slice_mut,Std.lift,bind_ok,
    uncurry_apply_pair,core.slice.Slice.iter_mut,
    blincs.core.iter.traits.iterator.Iterator.enumerate.trait_default,loop_eq,he,ha,ix,host_mask]
  simp only [valLit,slot_eq]

theorem indices_val (x : Key) (i : Fin 16) :
    ((indices x).val[i.val]'(by simp)).val = digit x i := by
  have h := digit_lt x i
  simp only [indices, Std.Array.from_val,List.getElem_ofFn]
  apply wval; change digit x i.val < 2^16; omega

def decode (x : Key) : Nat × (Fin 16 → Nat) := (slot x,fun i => digit x i.val)

theorem decoded (x : Key) :
    ((word (slot x) : U32).val, fun i : Fin 16 => ((indices x).val[i.val]'(by simp)).val) = decode x := by
  have h := slot_lt x
  simp only [decode, indices_val, wval (show slot x < 2^UScalarTy.U32.numBits by change _ < 2^32; omega)]

theorem hMsg (H : Short) (D : Seed → List UInt8 → Seed) (p r : Seed) (m : Msg) :
    let x : Key := buffer (H p (D (H p r.val SlincsV2S1.tKMsg) m.val).val SlincsV2S1.tHMsgFin)
    decode x = (packed H D).hMsg p r m := by
  intro x
  have e : le x.val = bytesToNatLE (H p (D (H p r.val SlincsV2S1.tKMsg) m.val).val SlincsV2S1.tHMsgFin).val := by
    change bytesToNatLE (bytes x).val = _; rw [show bytes x = _ from bytes_buffer _]
  unfold decode slot digit
  rw [e]; rfl
end Source.Select

#print axioms Source.Select.body
#print axioms Source.Select.fill
#print axioms Source.Select.standalone
#print axioms Source.Select.host
#print axioms Source.Select.decoded
#print axioms Source.Select.hMsg
