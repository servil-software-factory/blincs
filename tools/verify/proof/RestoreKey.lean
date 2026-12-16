import Restore.Funs
import Rel.Restore
import HostKey
import Guards

/-! Restoring an external identifier is not key generation. The two
    halves of a seed have different purposes. The constructor tests only
    the public one against the first 32 bytes of the supplied identifier. -/
open Aeneas Aeneas.Std Result rust_restore
open SlincsV2EndToEnd SlincsV2S1
namespace Source.Compact

abbrev Handle := compact.CompactSignet
abbrev Reply := core.result.Result Handle compact.SeedIdMismatch

def privatePart (x : Block64) := takeBuf x 0 32#usize (by simp)
def publicPart (x : Block64) := takeBuf x 32 32#usize (by simp)
def identifier (p : Key) (r : Leaf) : Public := .from (p.val ++ r.val) (by simp)

theorem halves (p : Key) (r : Leaf) :
    vk0 (identifier p r) = p ∧ vk1 (identifier p r) = r := by
  constructor <;> apply Std.Array.ext <;> simp [vk0,vk1,identifier]

theorem join (ref : Public) : identifier (vk0 ref) (vk1 ref) = ref := by
  apply Std.Array.ext
  simp only [identifier,Std.Array.from_val,vk0,vk1,take_val,valLit,List.drop_zero,
    List.take_of_length_le (by simp : (ref.val.drop 32).length ≤ 16),List.take_append_drop]

theorem compare (x y : Key) : release.params.ct_eq_32 x y = ok (decide (x = y)) := by
  simp only [release.params.ct_eq_32,blake3_servil_core.Hash.from_bytes,
    blincs_verify.blake3_servil_core.Hash.from_bytes,bind_ok,
    blake3_servil_core.Hash.Insts.CoreCmpPartialEqArrayU832.eq,Digest.compared]

theorem keyed (k : Key) : release.engine.HashEngine.new k engine.Dispatch.OnCore = ok ⟨k⟩ := by
  simp only [release.engine.HashEngine.new,blake3_servil_core.throughput.TreeHasher.new,
    blake3_servil_core.throughput.TreeHasher.on_this_core,
    blincs_verify.blake3_servil_core.throughput.TreeHasher.on_this_core,bind_ok]

private theorem splitKey (x : Block64) :
    (Std.Array.repeat 32#usize 0#u8).from_slice (part x.to_slice 0 32) = privatePart x ∧
    (Std.Array.repeat 32#usize 0#u8).from_slice (part x.to_slice 32 (64-32)) = publicPart x := by
  constructor <;> apply restore <;> simp [privatePart,publicPart]

private theorem splitId (ref : Public) :
    (Std.Array.repeat 32#usize 0#u8).from_slice (part ref.to_slice 0 32) = vk0 ref ∧
    (Std.Array.repeat 16#usize 0#u8).from_slice (part ref.to_slice 32 (48-32)) = vk1 ref := by
  constructor <;> apply restore <;> simp [vk0,vk1]

variable [lib : blincs_verify.Engine]

/-- One startup reply and one compression reply, not an assumption about
    their correctness. Key is bytes 0..32, compression input is 32..64. -/
def derived (x : Block64) := lib.compress (privatePart x) (publicPart x).to_slice (word tSkPrf)

def handle (x : Block64) (f : Key) (root : Leaf) : Handle :=
  ⟨x,⟨privatePart x,f⟩,⟨publicPart x,root⟩⟩

theorem expand (x : Block64) :
    release.params.SecretKey.from_keypair_seed x = (do
      let _ ← lib.init
      let f ← derived x
      ok (⟨privatePart x,f⟩,publicPart x)) := by
  have tweak : release.params.t_sk_prf = ok (word tSkPrf) := by rfl'
  simp (disch := simp) only [release.params.SecretKey.from_keypair_seed,release.params.ensure_init,
    blake3_servil_core.initialize,Std.lift,Std.Array.to_slice_mut,bind_ok,uncurry_apply_pair,
    release.params.KEY_LEN,leftA,rightA,valLit,cp,splitKey,
    keyed,tweak,release.engine.HashEngine.compress_at,blake3_servil_core.throughput.TreeHasher.compress_at,
    blake3_servil_core.Hash.as_bytes,blincs_verify.blake3_servil_core.Hash.as_bytes,Std.bind_assoc,
    derived]

theorem install (x : Block64) (id : SignetId) :
    release.compact.CompactSignet.try_from_seed_and_id x id = (do
      let _ ← lib.init
      let _ ← lib.init
      let f ← derived x
      if publicPart x = vk0 id.bytes then
        let _ ← lib.init
        ok (.Ok (handle x f (vk1 id.bytes)))
      else ok (.Err ())) := by
  simp (disch := simp) only [release.compact.CompactSignet.try_from_seed_and_id,
    release.params.ensure_init,blake3_servil_core.initialize,expand,release.SignetId.as_bytes,Std.lift,
    Std.Array.to_slice_mut,bind_ok,uncurry_apply_pair,release.params.KEY_LEN,leftA,rightA,valLit,cp,
    splitId,compare,decide_eq_true_eq,release.params.PublicKey.new,Std.bind_assoc,handle]

/-- An arbitrary initialization or compression failure cannot lead to a
    successful load, even with the right public prefix. Conversely every
    supplied root is accepted once those checks and the prefix match. -/
theorem loaded (x : Block64) (id : SignetId) (s : Handle) :
    release.compact.CompactSignet.try_from_seed_and_id x id = ok (.Ok s) ↔
      lib.init = ok () ∧ publicPart x = vk0 id.bytes ∧
      ∃ f, derived x = ok f ∧ s = handle x f (vk1 id.bytes) := by
  rw [install]
  by_cases same : publicPart x = vk0 id.bytes <;> simp [same,Guards.finishes]
  constructor
  · rintro ⟨⟨⟨⟩,init⟩,f,call,_,eq⟩; exact ⟨init,f,call,eq.symm⟩
  · rintro ⟨init,f,call,eq⟩; exact ⟨⟨(),init⟩,f,call,⟨(),init⟩,eq.symm⟩

/-- Distinguish the two public constructors. A mismatch gives the typed
    error or `expect` panic, not the same kind of return from each. -/
theorem mismatch (x : Block64) (id : SignetId) (f : Key) (ready : lib.init = ok ())
    (call : derived x = ok f) (bad : publicPart x ≠ vk0 id.bytes) :
    release.compact.CompactSignet.try_from_seed_and_id x id = ok (.Err ()) ∧
    release.compact.CompactSignet.from_seed_and_id x id = fail .panic := by
  simp only [release.compact.CompactSignet.from_seed_and_id,install,ready,call,
    bad,↓reduceIte,bind_ok,core.result.Result.expect,and_self]

end Source.Compact
#print axioms Source.Compact.compare
#print axioms Source.Compact.expand
#print axioms Source.Compact.install
#print axioms Source.Compact.loaded
#print axioms Source.Compact.mismatch
