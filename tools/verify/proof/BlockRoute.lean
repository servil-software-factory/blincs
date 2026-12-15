import Blockgate.Funs
import KeyReturn

/-! The two Rust profiles have the same 0.20 dispatch. `prepare` installs
    the separately verified dev constructor as the keyed value model. -/
open Aeneas Aeneas.Std Result rust_blockgate
namespace Source.BlockRoute
open throughput

def keyed (p : Key) (here : Bool) : TreeHasher := ⟨⟨Hardware.cv p,16#u8⟩,here⟩

theorem prepared (p : Key) : prepare p = ok (keyed p false) := by
  rw [prepare,Hardware.constructor,bind_ok]; rfl

theorem pinned (p : Key) : TreeHasher.impl.on_this_core (keyed p false) = ok (keyed p true) := rfl

theorem own (g : Routes) : @platform.Platform.own_core g = ok .NEON := by
  simp only [platform.Platform.own_core,platform.Platform.detect,bind_ok]
  cases g.station <;> simp [bind_ok]

/-- Exact cut at 64, including the empty and full blocks. The replies on
    either side may fail, and need not implement the same algorithm. -/
theorem hash (g : Routes) (t : TreeHasher) (m : S U8) :
    @TreeHasher.hash g t m =
      if m.val.length ≤ 64 then g.root m t.domain.key t.domain.flags else g.long t m := by
  have e : m.len ≤ BLOCK_LEN ↔ m.val.length ≤ 64 := by
    rw [UScalar.le_equiv,Slice.len_val,BLOCK_LEN]; rfl
  simp only [TreeHasher.hash,e,platform.Platform.detect,domain.Domain.impl.key,
    domain.Domain.impl.flags,bind_ok,hash_one_block_root,TreeHasher.hash_long]

/-- The keyed, on-this-core path hands the original bytes and counter
    to the 32-byte packed operation. No successful reply is assumed. -/
theorem compress (g : Routes) (p : Key) (m : S U8) (counter : U64) :
    @TreeHasher.compress_at g (keyed p true) m counter =
      g.one 32#usize m counter (Hardware.cv p) 16#u8 .NEON := by
  simp only [TreeHasher.compress_at,TreeHasher.platform,keyed,↓reduceIte,own,
    domain.Domain.impl.key,domain.Domain.impl.flags,bind_ok,Hash.from_bytes,
    ffi_packed.compress_one_at,Std.bind_pure]

end Source.BlockRoute
#print axioms Source.BlockRoute.hash
#print axioms Source.BlockRoute.compress
