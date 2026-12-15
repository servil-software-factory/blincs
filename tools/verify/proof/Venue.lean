import WordWrite
open Aeneas Aeneas.Std Result rust_office
namespace Source.Hardware
open throughput

/- One machine reply, one relaxed load reply. All four combinations quantified
   independently of the input. Neither an atomic nor a timing model. -/
def selected (g : Gears) (onCore : Bool) : Arch := if onCore then .NEON else g.detected

def granted (arch : Arch) (big busy : Bool) : platform.Sme2Turn :=
  match arch with
  | .NEON => ⟨.NEON,false⟩
  | .SME2 => if big then (if busy then ⟨.NEON,false⟩ else ⟨.SME2,true⟩) else ⟨.SME2,false⟩

theorem single (g : Gears) : @platform.Platform.own_core g = ok .NEON := by
  simp only [platform.Platform.own_core,platform.Platform.detect,bind_ok]
  cases g.detected <;> simp [bind_ok]

theorem platform_choice (g : Gears) (p : Key) (b : Bool) :
    @TreeHasher.platform g (engine p b) = ok (selected g b) := by
  cases b <;> simp [TreeHasher.platform,engine,selected,single,platform.Platform.detect]

theorem threshold : SME2_SIZED_LEN = ok 16384#usize := by
  unfold SME2_SIZED_LEN CHUNK_LEN;exact size_mul _ _ _ rfl

theorem take (g : Gears) (a : Arch) (big : Bool) :
    @platform.Sme2Turn.take g a big = ok (granted a big g.busy) := by
  cases a <;> cases big <;> cases h : g.busy <;>
    simp [platform.Sme2Turn.take,granted,platform.SME2_BUSY,core.sync.atomic.AtomicBoolAlign1U8.new,
      core.sync.atomic.AtomicBoolAlign1U8.load,core.sync.atomic.AtomicBoolAlign1U8.store,h,trace.ran]

def choice (g : Gears) (b : Bool) (n : Usize) : Arch :=
  (granted (selected g b) (decide (n ≥ 16384#usize)) g.busy).platform

theorem route (g : Gears) (p : Key) (b : Bool) (n : Usize) :
    @TreeHasher.turn g (engine p b) n = ok (granted (selected g b) (decide (n ≥ 16384#usize)) g.busy) := by
  simp only [TreeHasher.turn,threshold,bind_ok,TreeHasher.turn_if,platform_choice,take]

/-- Actual cold keyed hash route, including the `MaybeUninit::write` call. -/
theorem cold (g : Gears) (p : Key) (x : S U8) :
    @convenience.hash_with g (.Keyed p) x = g.cold x (cv p) 16#u8 := by
  simp only [convenience.hash_with,core.mem.maybe_uninit.MaybeUninit.uninit,Mode.key,Mode.key_and_flags,
    domain.Domain.from_mode,words,keyed,bind_ok,domain.Domain.impl.key,domain.Domain.impl.flags,
    uncurry_apply_pair,core.mem.maybe_uninit.MaybeUninit.write,hash_serial_cold]

/-- This is a *specification* of the 0.20 dispatch at the NEON worker
    boundary. It does not invoke the Rust `hash_long` or parent helper. -/
def messageRoute (g : Gears) (a : Arch) (p : Key) (x : S U8) : Result Key :=
  if x.val.length ≤ 64 then g.root x (cv p) 16#u8
  else if x.val.length ≤ 1024 then
    g.chunk x (cv p) 0#u64 16#u8 10#u8 (Std.Array.repeat 32#usize 0#u8)
  else if x.val.length ≤ 2048 then
    Std.bind (g.children x (cv p) 0#u64 16#u8) fun pair =>
      let block := Encoding.joined (elt pair ⟨0,by decide⟩) (elt pair ⟨1,by decide⟩)
      Std.bind (g.parent (cv p) block 64#u8 0#u64 28#u8) (fun v => ok (key v))
  else g.serial x (cv p) 16#u8 a

theorem hot (g : Gears) (p : Key) (b : Bool) (x : S U8) :
    @TreeHasher.hash g (engine p b) x = messageRoute g (choice g b x.len) p x := by
  have e : x.len ≤ BLOCK_LEN ↔ x.val.length ≤ 64 := by
    rw [UScalar.le_equiv,Slice.len_val,BLOCK_LEN];rfl
  have one : x.len ≤ CHUNK_LEN ↔ x.val.length ≤ 1024 := by
    rw [UScalar.le_equiv,Slice.len_val,CHUNK_LEN];rfl
  have dbl : 2#usize * CHUNK_LEN = ok 2048#usize := by
    unfold CHUNK_LEN; exact size_mul _ _ _ rfl
  have two : x.len ≤ 2048#usize ↔ x.val.length ≤ 2048 := by
    rw [UScalar.le_equiv,Slice.len_val];rfl
  have ce : CHUNK_END = ok 2#u8 := by unfold CHUNK_END; rw [shli _ _ (by decide) (by decide)];rfl'
  have par : PARENT = ok 4#u8 := by unfold PARENT; rw [shli _ _ (by decide) (by decide)];rfl'
  have root : ROOT = ok 8#u8 := by unfold ROOT; rw [shli _ _ (by decide) (by decide)];rfl'
  have left (v : A Key 2#usize) := ix v 0#usize (by decide)
  have right (v : A Key 2#usize) := ix v 1#usize (by decide)
  simp only [TreeHasher.hash,e,platform.Platform.detect,TreeHasher.hash_long,route,bind_ok,
    domain.Domain.impl.key,domain.Domain.impl.flags,platform.Sme2Turn.impl.platform,
    one,two,dbl,ce,par,root,Std.lift,left,right,Encoding.parent,Std.bind_pure]
  simp only [engine,show 2#u8 ||| 8#u8 = 10#u8 by decide,
    show 16#u8 ||| 4#u8 ||| 8#u8 = 28#u8 by decide]
  rfl'
end Source.Hardware
#print axioms Source.Hardware.platform_choice
#print axioms Source.Hardware.route
#print axioms Source.Hardware.cold
#print axioms Source.Hardware.hot
