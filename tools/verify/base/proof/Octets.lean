import Words
open Aeneas Aeneas.Std SlincsV2EndToEnd SlincsV2Prob SlincsV2Prob.Sample SlincsV2Prob.Capped
namespace Source

def byte (x : U8) : UInt8 := .ofBitVec x.bv
def octet (x : UInt8) : U8 := ⟨x.toBitVec⟩
@[simp] theorem to_from (x : UInt8) : byte (octet x) = x := rfl
@[simp] theorem from_to (x : U8) : octet (byte x) = x := rfl
@[simp] theorem byte_num (x : U8) : (byte x).toNat = x.val := rfl

def bytes {n} (a : A U8 n) : Bytes n.val := ⟨a.val.map byte,by simp⟩
def buffer {n : Usize} (b : Bytes n.val) : A U8 n := .from (b.val.map octet) (by simp [b.property])
@[simp] theorem bytes_val {n} (a : A U8 n) : (bytes a).val = a.val.map byte := rfl
@[simp] theorem buffer_val {n : Usize} (b : Bytes n.val) : (buffer b : A U8 n).val = b.val.map octet := by
  simp [buffer]
@[simp] theorem bytes_buffer {n : Usize} (b : Bytes n.val) : bytes (buffer b : A U8 n) = b := by
  apply Subtype.ext; simp [Function.comp_def]
@[simp] theorem buffer_bytes {n} (a : A U8 n) : buffer (bytes a) = a := by
  apply Std.Array.ext; simp [Function.comp_def]

theorem bytes_inj {n} {a b : A U8 n} : bytes a = bytes b ↔ a = b := by
  constructor
  · intro h; simpa using congrArg (@buffer n) h
  · exact congrArg bytes

def msg (m : S U8) : Msg := ⟨m.val.map byte, by
  rw [List.length_map]; simpa using ubnd m.len⟩

def le (l : List U8) := bytesToNatLE (l.map byte)
theorem le_lt (l : List U8) : le l < 2^(8*l.length) := by
  simpa [le, Nat.pow_mul, show 2^8 = 256 from rfl] using bytesToNatLE_lt (l.map byte)

theorem le_cons (a : U8) (l : List U8) : le (a::l) = a.val + 256 * le l := rfl

theorem le_drop (l : List U8) (i : Nat) : le (l.drop i) = le l / 2^(8*i) := by
  induction i generalizing l with
  | zero => simp
  | succ i ih =>
    cases l with
    | nil => simp [le, bytesToNatLE]
    | cons a l =>
      have ha : a.val < 256 := a.hBounds
      rw [List.drop_succ_cons,ih,le_cons,Nat.mul_succ,Nat.add_comm (8*i),Nat.pow_add,← Nat.div_div_eq_div_mul]
      congr 1; omega

theorem le_app (l r : List U8) : le (l ++ r) = le l + 2^(8*l.length) * le r := by
  induction l with
  | nil => simp [le,bytesToNatLE]
  | cons a l ih =>
    rw [List.cons_append,le_cons,ih,le_cons,List.length_cons,Nat.mul_succ,Nat.pow_add]; ring

theorem le_take (l : List U8) (k : Nat) (h : k ≤ l.length) :
    le (l.take k) = le l % 2^(8*k) := by
  have e := le_app (l.take k) (l.drop k)
  rw [List.take_append_drop, List.length_take, Nat.min_eq_left h] at e
  have g := le_lt (l.take k)
  rw [List.length_take, Nat.min_eq_left h] at g
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt g]

/-- Aeneas's recursively zero-extending, shifting OR decoder is precisely the
    little-endian integer used in the reduction, at every input length. -/
theorem fromLE (l : List U8) : (BitVec.fromLEBytes (l.map U8.bv)).toNat = le l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.map_cons,BitVec.fromLEBytes,BitVec.toNat_or,BitVec.toNat_shiftLeft,
        BitVec.toNat_setWidth,BitVec.toNat_setWidth,ih,List.length_cons,List.length_map,
        Nat.mul_succ,Nat.pow_add,le_cons]
    have hb : b.bv.toNat < 256 := b.hBounds
    have hl := le_lt l
    rw [Nat.mod_eq_of_lt (by change b.bv.toNat < 2^(8*l.length) * 256; omega),
        Nat.mod_eq_of_lt (show le l < 2^(8*l.length)*256 by omega),
        Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega), Nat.or_comm, pack _ _ _ hb]
    change le l * 256 + b.val = _; omega

theorem fromLE32 (a : A U8 4#usize) : (core.num.U32.from_le_bytes a).val = le a.val := by
  unfold core.num.U32.from_le_bytes UScalar.val
  rw [BitVec.toNat_cast]; exact fromLE _
theorem fromLE64 (a : A U8 8#usize) : (core.num.U64.from_le_bytes a).val = le a.val := by
  unfold core.num.U64.from_le_bytes UScalar.val
  rw [BitVec.toNat_cast]; exact fromLE _

/-- Window truncation: only the bytes actually loaded are needed. -/
theorem window (l : List U8) (z k width : Nat) (hk : z/8+k ≤ l.length)
    (hw : z%8 + width ≤ 8*k) :
    le ((l.drop (z/8)).take k) / 2^(z%8) % 2^width = le l / 2^z % 2^width := by
  rw [le_take _ _ (by simp only [List.length_drop]; omega),le_drop,
    ← Nat.mod_mul_right_div_self, ← Nat.pow_add, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ hw),
    Nat.pow_add, Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, ← Nat.pow_add,
    Nat.div_add_mod]

theorem lo11 (a b c : U8) :
    (a.val ||| (b.val <<< 8) ||| (c.val <<< 16)) = le [a,b,c] := by
  have ha : a.val < 256 := a.hBounds
  have hb : b.val < 256 := b.hBounds
  rw [Nat.or_comm, Nat.or_comm a.val, pack b.val 8 a.val ha, pack _ _ _ (by omega)]
  simp only [le_cons, show le [] = 0 from rfl]; omega
end Source

#print axioms Source.fromLE
#print axioms Source.window
