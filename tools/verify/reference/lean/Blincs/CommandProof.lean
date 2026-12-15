import Blincs.Main
import Blincs.Correctness

/-! Specify the file and randomness protocol independently of the executable
parser. Scripts with equal continuations prescribe the same effects for *every*
response, not only those files/draws that happen to pass conformance tests. -/
namespace Blincs
open Tool

open scoped Classical in
noncomputable def Spec.script : List String → Script
  | ["keygen", dir] => .draw 64 fun entropy =>
    match entropy with
    | some raw => match derive raw with
      | some vk => .keypair dir raw vk
      | none => .abort
    | none => .abort
  | ["public", seed, out] => .read seed fun raw =>
    match derive raw with
    | some vk => .save out vk
    | none => .abort
  | ["sign", seed, key, message, out] => .read seed fun raw =>
    .read key fun vk => .read message fun msg => .draw 32 fun entropy =>
      match issue raw vk msg entropy with
      | some sig => .save out sig
      | none => .abort
  | ["verify", key, message, signature] => .read key fun vk =>
    .read message fun msg => .read signature fun sig => .checked (decide (accepts vk msg sig))
  | ["--help"] => .help
  | _ => .usage

theorem plan_exact (args : List String) : plan args = Spec.script args := by
  rw [plan.eq_def]
  split
  · rw [Spec.script.eq_1]
    apply congrArg (Script.draw _); funext entropy
    rw [run_exact]
    cases entropy with
    | none => rfl
    | some raw => cases h : Spec.derive raw <;> simp [Spec.answer, h]
  · rw [Spec.script.eq_2]
    apply congrArg (Script.read _); funext raw
    rw [run_exact, Spec.answer]
    cases Spec.derive raw <;> rfl
  · rw [Spec.script.eq_3]
    apply congrArg (Script.read _); funext raw
    apply congrArg (Script.read _); funext vk
    apply congrArg (Script.read _); funext msg
    apply congrArg (Script.draw _); funext entropy
    rw [run_exact, Spec.answer]
    cases Spec.issue raw vk msg entropy <;> rfl
  · simp only [Spec.script.eq_4, run_exact, Spec.answer]
  · rw [Spec.script.eq_5]
  · rw [Spec.script.eq_6] <;> assumption

/-- The `main` compiled by the native build uses the prescribed script.
This is an equality of Lean programs *with the same host interpreter*;
it does not axiomatize successful OS operations or verify the compiler. -/
theorem main_exact (args : List String) : main args = start (Spec.script args) :=
  congrArg start (plan_exact args)

end Blincs
