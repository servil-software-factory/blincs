import Register
open Aeneas Aeneas.Std Result ControlFlow rust_startup
namespace Source.Startup

/- Each monitor accepts only the expected reply/operation in an uncontended
   execution. Any flag waiting, spurious weak-CAS failure, unwinding or actual
   interrupt is outside this model. In particular `run_checks` is supplied,
   not a proof of the native self-test. -/
def reads (v : U16) : Order → Result U16
  | .Acquire | .Relaxed => ok v
  | _ => fail .panic

/-- The 0.20 Unix once-barrier stores the process ID *and* a running bit.
    The monitor checks every bit of the tag, for any `getpid` reply. -/
def running (pid : I32) : U64 := word (2^32 + pid.bv.toNat)

theorem running_val (pid : I32) : (running pid).val = 2^32 + pid.bv.toNat := by
  have h : pid.bv.toNat < 2^32 := pid.bv.isLt
  exact wval (show 2^32 + pid.bv.toNat < 2^64 by omega)

private theorem tag (pid : I32) :
    (4294967296#u64 ||| core.convert.num.FromU64U32.from ⟨pid.bv⟩) = running pid := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.val_or,core.convert.num.FromU64U32.from_val_eq,running_val,valLit]
  exact pack 1 32 pid.bv.toNat pid.bv.isLt

def latch (pid : I32) : CAS U64
  | x,y,.Acquire,.Acquire =>
    if x = 0#u64 ∧ y = running pid then ok (.Ok 0#u64) else fail .panic
  | _,_,_,_ => fail .panic

def finish : U64 → Order → Result Unit
  | x,.Release => if x = 2#u64 then ok () else fail .panic
  | _,_ => fail .panic

def write (before expected : U16) : CAS U16
  | x,y,.Release,.Relaxed => if x = before ∧ y = expected then ok (.Ok before) else fail .assertionFailure
  | _,_,_,_ => fail .panic

@[instance_reducible] def cold (pid : I32) (hi : U8) (p : Platform) (count : Usize) (expected : U16) : Signals where
  load := reads (register hi 0#u8)
  publish := write (register hi 0#u8) expected
  pid := ok pid
  enter := latch pid
  finish := finish
  checks := ok (p,count)

@[instance_reducible] def warm (published : U16) : Signals where
  load := reads published
  pid := fail .panic
  publish _ _ _ _ := fail .panic
  enter _ _ _ _ := fail .panic
  finish _ _ := fail .panic
  checks := fail .panic

theorem record_body (s : Signals) (hi old : U8) (p : Platform) :
    @platform.Platform.record_loop.body s 0#u16 p (register hi old) = (do
      let r ← s.publish (register hi old) (register hi (code p)) .Release .Relaxed
      match r with
      | .Ok _ => ok (done ())
      | .Err now => ok (cont now)) := by
  have tag : UScalar.cast .U8 (platform.Platform.read_discriminant p) = code p := (discriminants p).1
  simp only [platform.Platform.record_loop.body,Std.lift,tag,publish,bind_ok,
    core.sync.atomic.AtomicU16Align2U16.compare_exchange_weak]
  rfl'

theorem record (pid : I32) (hi : U8) (p : Platform) (n : Usize) (expected : U16) :
    @platform.Platform.record (cold pid hi p n expected) p =
      if register hi (code p) = expected then ok () else fail .assertionFailure := by
  simp only [platform.Platform.record,platform.DETECTED,core.sync.atomic.AtomicU16Align2U16.new,
    core.sync.atomic.AtomicU16Align2U16.load,bind_ok]
  have ro : (cold pid hi p n expected).load .Relaxed = ok (register hi 0#u8) := rfl
  rw [ro,bind_ok]
  unfold platform.Platform.record_loop
  rw [loop.eq_1]
  simp +instances only [record_body,cold,write,true_and]
  split <;> simp only [bind_ok,bind_fail]

theorem slow (s : Signals) (pid : I32) (reply : s.pid = ok pid) :
    @self_test.ensure_slow s = @self_test.ensure_slow_loop s (running pid) 0#u64 := by
  have bit : 1#u64 <<< 32#i32 = ok 4294967296#u64 := by
    rw [shli _ _ (by decide) (by decide)];rfl'
  simp only [self_test.ensure_slow,bit,self_test.ensure_slow.getpid,reply,bind_ok,
    core.num.I32.cast_unsigned,Std.lift,tag]

/-- One failed acquire in a fork child. A different owner's tag cannot
    be confused with completion, and is the expected value of the next CAS.
    This is a single step, not a fairness or progress assumption. -/
theorem foreign_owner (s : Signals) (pid owner : I32)
    (diff : owner.bv.toNat ≠ pid.bv.toNat)
    (obs : s.enter 0#u64 (running pid) .Acquire .Acquire = ok (.Err (running owner))) :
    @self_test.ensure_slow_loop.body s (running pid) 0#u64 = ok (cont (running owner)) := by
  have other : running owner ≠ running pid := by
    intro eq
    have h := congrArg UScalar.val eq
    rw [running_val,running_val] at h; omega
  have ne : (running owner).val ≠ 2 := by rw [running_val]; omega
  simp only [self_test.ensure_slow_loop.body,self_test.INIT_STATE,core.sync.atomic.AtomicU64Align8U64.new,
    core.sync.atomic.AtomicU64Align8U64.compare_exchange,bind_ok,obs,other,↓reduceIte]
  split
  · rename_i _ h
    apply False.elim; apply ne; rw [h]; rfl
  · rfl

theorem start (pid : I32) (hi : U8) (p : Platform) (n : Usize) (expected : U16) :
    @self_test.ensure (cold pid hi p n expected) =
      if register hi (code p) = expected then ok () else fail .assertionFailure := by
  let s := cold pid hi p n expected
  have first : @platform.is_initialized s = ok false := by
    simp only [platform.is_initialized,platform.DETECTED,core.sync.atomic.AtomicU16Align2U16.new,
      core.sync.atomic.AtomicU16Align2U16.load,bind_ok]
    have ro : s.load .Acquire = ok (register hi 0#u8) := rfl
    rw [ro,bind_ok,empty]
  have load : @self_test.run s =
      if register hi (code p) = expected then ok n else fail .assertionFailure := by
    have ready : @self_test.run_checks s = ok (p,n) := rfl
    simp only [self_test.run,ready,bind_ok,uncurry_apply_pair,record]
    split <;> simp only [bind_ok,bind_fail]
  have cas : @core.sync.atomic.AtomicU64Align8U64.compare_exchange s 0#u64 0#u64 (running pid) .Acquire .Acquire =
      ok (.Ok 0#u64) := by
    change latch pid 0#u64 (running pid) .Acquire .Acquire = _
    simp [latch]
  have endOp : @core.sync.atomic.AtomicU64Align8U64.store s 0#u64 2#u64 .Release = ok () := by rfl'
  simp only [self_test.ensure,first,bind_ok,Bool.false_eq_true,↓reduceIte,slow s pid rfl,
    self_test.ensure_slow_loop]
  rw [loop.eq_1]
  simp only [self_test.ensure_slow_loop.body,self_test.INIT_STATE,core.sync.atomic.AtomicU64Align8U64.new,
    bind_ok,cas,load,core.mem.forget,endOp]
  split <;> simp only [bind_ok,bind_fail]

/-- In particular this successful cold execution cannot have skipped the
    `record` CAS: the monitor rejects every other requested write. -/
theorem published_iff (pid : I32) (hi : U8) (p : Platform) (n : Usize) (x : U16) :
    @self_test.ensure (cold pid hi p n x) = ok () ↔ x = register hi (code p) := by
  rw [start];split <;> simp_all [eq_comm]

theorem reused (hi : U8) (p : Platform) :
    @self_test.ensure (warm (register hi (code p))) = ok () := by
  have seen : @platform.is_initialized (warm (register hi (code p))) = ok true := by
    simp only [platform.is_initialized,platform.DETECTED,core.sync.atomic.AtomicU16Align2U16.new,
      core.sync.atomic.AtomicU16Align2U16.load,bind_ok]
    have ro : (warm (register hi (code p))).load .Acquire = ok (register hi (code p)) := rfl
    rw [ro,bind_ok,valid]
  simp only [self_test.ensure,seen,bind_ok,↓reduceIte]

theorem detect (hi : U8) (p : Platform) :
    @platform.Platform.detect (warm (register hi (code p))) = ok p := by
  have l : @core.sync.atomic.AtomicU16Align2U16.load (warm (register hi (code p))) 0#u16 .Relaxed =
      ok (register hi (code p)) := rfl
  have ne : code p ≠ 0#u8 := by cases p <;> decide
  simp only [platform.Platform.detect,platform.DETECTED,core.sync.atomic.AtomicU16Align2U16.new,
    bind_ok,l,low,ne,↓reduceIte,(discriminants p).2.2]

theorem premature (pid : I32) (hi : U8) (p : Platform) (n : Usize) (x : U16) :
    @platform.Platform.detect (cold pid hi p n x) = fail .panic := by
  have l : @core.sync.atomic.AtomicU16Align2U16.load (cold pid hi p n x) 0#u16 .Relaxed = ok (register hi 0#u8) := rfl
  simp only [platform.Platform.detect,platform.DETECTED,core.sync.atomic.AtomicU16Align2U16.new,
    bind_ok,l,low,↓reduceIte,platform.not_initialized,bind_fail]
end Source.Startup
#print axioms Source.Startup.record_body
#print axioms Source.Startup.foreign_owner
#print axioms Source.Startup.published_iff
#print axioms Source.Startup.reused
#print axioms Source.Startup.detect
#print axioms Source.Startup.premature
