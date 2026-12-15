import LowerModel
open Aeneas Aeneas.Std Result rust_office
open SlincsV2EndToEnd SlincsV2Prob Sample Capped
namespace Source.Hardware
open throughput Optimized

/-- Build the actual 0.20 Rust key carrier. `false` is Bulk, `true` is OnCore. -/
def acquire (p : Key) (b : Bool) : Result TreeHasher := do
  let t ← TreeHasher.new (.Keyed p)
  if b then TreeHasher.impl.on_this_core t else ok t

theorem acquired (p : Key) (b : Bool) : acquire p b = ok (engine p b) := by
  cases b <;> simp [acquire,constructor,on_core]

def withKey {α : Type} (p : Key) (b : Bool) (work : TreeHasher → Result α) := do
  let t ← acquire p b
  work t

def readHash (f : Result Hash) : Result Key := do
  let d ← f
  Hash.as_bytes d

/-- Reify the keyed methods that the client slices use. Re-creating the key
    carrier here is extensional, not a cost or allocation claim. -/
def linked (g : Gears) (b : Policy) : Services where
  base := {
    init := @rust_office.initialize g
    compress p x t := readHash (withKey p (b.one p x t) (fun y => @TreeHasher.compress_at g y x t))
    digest p x := match b.message p x with
      | none => readHash (@convenience.hash_with g (.Keyed p) x)
      | some f => readHash (withKey p f (fun y => @TreeHasher.hash g y x))
    many p x ts out := withKey p (b.many p x ts out) fun y => @TreeHasher.compress_many_at_trunc16 g _ y x ts out
    ascend p v x i t d := withKey p (b.path p v x i t d) fun y => @TreeHasher.compress_merkle_path_trunc16 g y v x i t d
    forest p x n h i l t d out := withKey p (b.paths p x n h i l t d out) fun y =>
      @TreeHasher.compress_merkle_paths_trunc16 g y x n h i l t d out }
  vec := {
    seq32 p x t out := withKey p (b.seq32 p x t out) fun y => @TreeHasher.compress_many_32_sequential_trunc16 g y x t out
    consecutive p x t out := withKey p (b.range p x t out) fun y => @TreeHasher.compress_counter_range g y x t out
    chains p x c s out := withKey p (b.chains p x c s out) fun y => @TreeHasher.compress_chains_16_trunc16 g y x c s out
    strided p x c d s out := withKey p (b.strided p x c d s out) fun y =>
      @TreeHasher.compress_chains_16_strided_trunc16 g y x c d s out }

theorem unpacking (g : Gears) (b : Policy) : linked g b = publicAPI g b := by
  simp only [linked,withKey,acquired,bind_tc_ok,readHash,Hash.as_bytes,Std.bind_pure]
  rfl

theorem compare (x y : Key) : (do
      let h ← Hash.from_bytes x
      rust_compare.same h y) = blincs_verify.blake3_servil_core.Hash.Insts.CoreCmpPartialEqArrayU832.eq x y := by
  simp only [Hash.from_bytes,bind_ok,rust_compare.same,Digest.replacement]

theorem law {g : Gears} (h : Lower g) (b : Policy) : Matches (linked g b) := by
  rw [unpacking];exact h.matches b

theorem model_eq (a : Arch) (busy : Bool) (b : Policy) : linked (Values.model a busy) b = concrete :=
  (unpacking _ _).trans (Values.service a busy b)

/-- The input seed and hedge are successful replies, not claims about the
    native random source. This includes the real std `generate` control flow,
    and the unchanged downstream crate's two independent slice clients. -/
theorem exchange {g : Gears} (h : Lower g) (b : Policy) (x : Block64) (o : Key) (m : S U8) :
    let e := linked g b; let B := host e.base; let w := signer e fresh
    let seed := Blincs.B3.buffer (bytes x).val; let coin := Blincs.B3.buffer (bytes o).val
    ∃ (s : rust_host.Signet) (id : rust_host.SignetId) (y : Signature),
      @rust_issue.Signet.generate B w (ok (.Ok x)) = ok (.Ok (rust_issue.wrap s)) ∧
      @rust_host.Signet.from_seed B w x = ok s ∧ rust_host.Signet.impl.seed s = ok x ∧
      @rust_host.Signet.id B s = ok id ∧ @rust_host.Signet.imprint B w s (ok o) m = ok y ∧
      Blincs.keygen (some seed) = some (seed,Blincs.B3.buffer (bytes id.bytes).val) ∧
      Blincs.sign seed (Blincs.B3.buffer (bytes id.bytes).val) (Blincs.B3.buffer (msg m).val) (some coin) =
        some (Blincs.B3.buffer (bytes y).val) ∧
      @rust_host.SignetId.verify_bytes B id m y = ok (.Ok ()) ∧
      @rust_intake.host (board e) id.bytes.to_slice m y.to_slice = ok true ∧
      @rust_intake.standalone (board e) id.bytes.to_slice m y.to_slice = ok true := by
  let e := linked g b
  have l := law h b
  obtain ⟨k,p,rfl⟩ := all_material x
  obtain ⟨s,hs,rep⟩ := Desktop.boot (B := host e.base) (w := signer e fresh) l.lib (l.work fresh).build k p
  obtain ⟨s',_,_,make,hs',_⟩ := generate l fresh (Desktop.material k p)
  have eq : s' = s := ok_injective (hs'.symm.trans hs)
  subst s'
  obtain ⟨id,hi,ei⟩ := Desktop.identifier (B := host e.base) l.lib s
  obtain ⟨y,hy,ey⟩ := Desktop.imprint (B := host e.base) (w := signer e fresh)
    l.lib l.wots (l.work fresh) s rep.toBound o m
  rw [rep.root_eq,rep.pub,rep.secret] at ei
  rw [rep.pub,rep.secret] at ey
  change (bytes id.bytes).val = Blincs.Spec.pk k p at ei
  change (bytes y).val = Blincs.Spec.sig k p (bytes o) (msg m) at ey
  have accepted : Wire.answer (bytes id.bytes).val (msg m) (bytes y).val = true := by
    rw [ei,ey];exact Blincs.Proof.honest_verify ..
  have both := slices l id.bytes.to_slice m y.to_slice
  have args : ∀ {n} (z : A U8 n), Wire.raw z.to_slice = (bytes z).val := by
    intro n z;simp only [Wire.raw,Std.Array.val_to_slice,bytes_val]
  rw [args,args,accepted] at both
  have raw : Blincs.B3.buffer (bytes (Desktop.material k p)).val = Blincs.material k p := by
    simp [Desktop.material,Blincs.material,Function.comp_def]
  refine ⟨s,id,y,make,hs,by rw [rust_host.Signet.impl.seed,rep.saved],hi,hy,?_,?_,?_,both⟩
  · rw [raw,ei];exact Blincs.keygen_ok ..
  · rw [raw,ei,ey];exact Blincs.sign_ok ..
  · have pass := verify_bytes l id m y
    unfold Wire.answer at accepted
    simp only [accepted,ite_true] at pass
    exact pass
end Source.Hardware
#print axioms Source.Hardware.acquired
#print axioms Source.Hardware.unpacking
#print axioms Source.Hardware.compare
#print axioms Source.Hardware.law
#print axioms Source.Hardware.model_eq
#print axioms Source.Hardware.exchange
