import Preserve
import Rel.Startup
import BringUp

/-! Equality in the startup monitor's value model, without assuming
    concurrent progress or the correctness of platform detection. -/
open Aeneas Aeneas.Std Result rust_startup
namespace Source.Profile.Startup
open Source.Startup

set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

theorem publish_word : release.platform.with_platform = platform.with_platform := by
  funext x p
  obtain ⟨hi,lo,rfl⟩ := entire x
  rw [publish]
  refine Keeps.ret ?_ (publish hi lo p)
  unfold platform.with_platform release.platform.with_platform
  follow_profile

private theorem setPlatform (s : Signals) :
    @release.platform.Platform.record s = @platform.Platform.record s := by
  funext p
  simp only [release.platform.Platform.record,platform.Platform.record,
    release.platform.Platform.record_loop,platform.Platform.record_loop,
    release.platform.Platform.record_loop.body,platform.Platform.record_loop.body,publish_word]
  rfl'

private theorem winner (s : Signals) : @release.self_test.run s = @self_test.run s := by
  simp only [release.self_test.run,self_test.run,setPlatform]

private theorem body (s : Signals) :
    @release.self_test.ensure_slow_loop.body s = @self_test.ensure_slow_loop.body s := by
  funext tag expected
  simp only [release.self_test.ensure_slow_loop.body,self_test.ensure_slow_loop.body,winner]
  rfl'

private theorem wait (s : Signals) : @release.self_test.ensure_slow s = @self_test.ensure_slow s := by
  have bit : 1#u64 <<< 32#i32 = ok 4294967296#u64 := by
    rw [shli _ _ (by decide) (by decide)];rfl'
  have wrap : Std.lift (U64.wrapping_shl 1#u64 (IScalar.hcast .U32 32#i32)) = ok 4294967296#u64 :=
    (Keeps.shli 1#u64 32#i32).ret bit
  simp only [release.self_test.ensure_slow,self_test.ensure_slow,wrap,bit,
    release.self_test.ensure_slow_loop,self_test.ensure_slow_loop,body]

theorem ensure (s : Signals) : @release.self_test.ensure s = @self_test.ensure s := by
  simp only [release.self_test.ensure,self_test.ensure,wait]
  rfl'

def boot (g : rust_office.Gears) (pid : I32) (hi : U8) (p : Platform) (n : Usize) (wanted : U16) :
    Result rust_office.Gears := do
  @release.self_test.ensure (cold pid hi p n wanted)
  let a ← @release.platform.Platform.detect (warm wanted)
  ok {g with ensure := @release.self_test.ensure (warm wanted), detected := station a}

theorem boot_eq : boot = Source.Startup.boot := by
  funext g pid hi p n wanted
  simp only [boot,Source.Startup.boot,ensure]
  rfl'

theorem observed (g : rust_office.Gears) (pid : I32) (hi : U8) (p : Platform) (n : Usize) (x : U16)
    (g' : rust_office.Gears) : boot g pid hi p n x = ok g' ↔ x = register hi (code p) ∧ g' = after g hi p := by
  rw [boot_eq,Source.Startup.observed]

end Source.Profile.Startup
#print axioms Source.Profile.Startup.publish_word
#print axioms Source.Profile.Startup.ensure
#print axioms Source.Profile.Startup.observed
