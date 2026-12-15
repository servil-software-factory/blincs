import Startup.Funs
import Completion
open Aeneas Aeneas.Std Result rust_startup
namespace Source.Startup

abbrev Platform := platform.Platform

def code : Platform → U8
  | .NEON => 6#u8
  | .SME2 => 7#u8

def station : Platform → rust_office.Arch
  | .NEON => .NEON
  | .SME2 => .SME2

theorem discriminants (p : Platform) :
    UScalar.cast .U8 (read_discriminant p) = code p ∧
    UScalar.cast .U8 (read_discriminant (station p)) = code p ∧
    core.intrinsics.transmute platform.Platform (code p) = ok p := by
  cases p <;> exact ⟨by rfl',by rfl',by rfl'⟩

def register (hi lo : U8) : U16 := word (256*hi.val+lo.val)

theorem val (hi lo : U8) : (register hi lo).val = 256*hi.val+lo.val := by
  have h : hi.val < 256 := hi.hBounds
  have l : lo.val < 256 := lo.hBounds
  exact wval (show 256*hi.val+lo.val < 65536 by omega)

theorem entire (x : U16) : ∃ hi lo, x = register hi lo := by
  have h : x.val < 65536 := x.hBounds
  refine ⟨word (x.val/256),word (x.val%256),UScalar.eq_of_val_eq ?_⟩
  rw [val,wval (show x.val / 256 < 256 by omega),wval (show x.val % 256 < 256 by omega)]
  omega

theorem low (hi lo : U8) : low_byte_u16 (register hi lo) = ok lo := by
  rw [low_byte_u16,Std.lift,bind_ok,ix _ _ (by simp)]
  apply congrArg ok
  apply UScalar.eq_of_val_eq
  simp only [core.num.U16.to_le_bytes,Std.Array.from_val,valLit,List.getElem_map,
    BitVec.toLEBytes.eq_1 (register hi lo).bv]
  change ((register hi lo).bv.setWidth 8).toNat = _
  rw [BitVec.toNat_setWidth]
  change (register hi lo).val % 256 = _
  rw [val,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt (show lo.val < 256 from lo.hBounds)]

theorem keep (hi lo : U8) : ((register hi lo) &&& 65280#u16).val = 256*hi.val := by
  rw [UScalar.val_and,val,valLit]
  have hlo : lo.val < 256 := lo.hBounds
  have hhi : hi.val < 256 := hi.hBounds
  let n := 256*hi.val + lo.val
  have h1 : (n &&& 65280) % 2^8 = 0 := by rw [Nat.and_mod_two_pow];exact Nat.and_zero _
  have h2 : (n &&& 65280) / 2^8 = hi.val := by
    rw [Nat.and_div_two_pow]
    change n / 256 &&& (2^8 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod]
    unfold n;omega
  change (n &&& 65280) = _
  omega

theorem publish (hi prev next : U8) :
    platform.with_platform (register hi prev) next = ok (register hi next) := by
  have b : next.val < 256 := next.hBounds
  have c : hi.val < 256 := hi.hBounds
  have v : (UScalar.cast .U16 next).val = next.val := by
    rw [UScalar.cast_val_eq];apply Nat.mod_eq_of_lt;change _ < 65536;omega
  simp only [platform.with_platform,Std.lift,bind_ok]
  rw [addW _ _ (by rw [keep,v];change _ < 65536;omega),keep,v];rfl

/-- Both the table-of-discriminants and the little-endian read of the actual
    stored tag are checked. Transmuting any other byte is not justified. -/
theorem valid (hi : U8) (p : Platform) :
    platform.is_initialized_word (register hi (code p)) = ok true := by
  rw [platform.is_initialized_word,low,bind_ok]
  cases p <;> rfl'

theorem empty (hi : U8) : platform.is_initialized_word (register hi 0#u8) = ok false := by
  rw [platform.is_initialized_word,low,bind_ok];rfl'
end Source.Startup
#print axioms Source.Startup.discriminants
#print axioms Source.Startup.entire
#print axioms Source.Startup.low
#print axioms Source.Startup.publish
