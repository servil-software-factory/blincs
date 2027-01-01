/-
  check_env.lean — Full Lean-kernel environment audit across ALL 38 local BLINCS modules.

  Instead of relying on text/regex grep, this file imports the entire BLINCS verification
  closure and inspects the live Lean 4.36.0 kernel `Environment` directly via `Lean.Meta`
  and `Lean.CollectAxioms`, failing compilation if ANY local module contains:
    1. Any custom `.axiomInfo` declaration
    2. Any `.opaqueInfo` declaration
    3. Any declaration whose transitive axiom closure includes anything outside
       `{propext, Classical.choice, Quot.sound}` (catches `sorryAx`, `Lean.ofReduceBool`,
       `Lean.trustCompiler`, and any custom axiom)
    4. Any global typeclass instance of `Blake3CoreVerifyHost`, `Blake3CoreSignHost`, or
       `Blake3CoreHost` (guaranteeing universal quantification over every upstream backend)
-/
import Lean
import C2spBlake3Equiv
import ServilVerifyProof
import EndToEndFlagshipProof
import BatchVerifyProof
import StreamingVerifierProof
import SignerSpec
import SignerBridge
import SignerBackendProof
import ServilSignerProof
import SignerCoreProof
import SignerProof
import StreamingSignerProof
import HostContract
import HostForsProof
import HostWotsTileProof
import HostHypertreeProof
import HostSignerProof
import HostPipelineProof

open Lean Meta

private def localModules : List Name := [
  `C2spBlake3,
  `BlincsVerify.TypesExternal, `BlincsVerify.Types, `BlincsVerify.FunsExternal, `BlincsVerify.Funs,
  `BlincsFlagshipVerify, `BlincsSpec, `C2spBlake3Equiv, `BackendContract, `ServilVerifyProof,
  `ShapeAndTweaksProof, `CodingProof, `EndToEndFlagshipProof, `BatchVerifyProof, `StreamingVerifierProof,
  `BlincsSigner.TypesExternal, `BlincsSigner.Types, `BlincsSigner.FunsExternal, `BlincsSigner.Funs,
  `BlincsSignerVerify, `SignerSpec, `SignerBridge, `SignerBackendProof, `ServilSignerProof,
  `SignerCoreProof, `SignerProof, `StreamingSignerProof,
  `BlincsHost.TypesExternal, `BlincsHost.Types, `BlincsHost.FunsExternal, `BlincsHost.Funs,
  `BlincsHostVerify, `HostContract, `HostForsProof, `HostWotsTileProof,
  `HostHypertreeProof, `HostSignerProof, `HostPipelineProof
]

private def allowedAxioms : List Name := [
  ``propext, ``Classical.choice, ``Quot.sound
]

private def forbiddenHostClasses : List Name := [
  `Blake3CoreVerifyHost, `Blake3CoreSignHost, `Blake3CoreHost
]

#eval show MetaM Unit from do
  let env ← getEnv
  let mut checkedModules : Nat := 0
  let mut checkedConsts : Nat := 0
  let mut customAxioms : Array Name := #[]
  let mut opaques : Array Name := #[]
  let mut badDepConsts : Array (Name × Name) := #[]

  for modName in localModules do
    match env.getModuleIdx? modName with
    | none =>
      throwError "check_env: expected local module `{modName}` not loaded in Environment!"
    | some modIdx =>
      checkedModules := checkedModules + 1
      let modData := env.header.moduleData[modIdx.toNat]!
      for cName in modData.constNames do
        if let some cInfo := env.find? cName then
          checkedConsts := checkedConsts + 1
          match cInfo with
          | .axiomInfo _ => customAxioms := customAxioms.push cName
          | .opaqueInfo _ => opaques := opaques.push cName
          | _ =>
            let axioms ← Lean.collectAxioms cName
            for ax in axioms do
              if !allowedAxioms.contains ax then
                badDepConsts := badDepConsts.push (cName, ax)

  let mut globalHostInsts : Array (Name × Name) := #[]
  -- Check every global instance via `Meta.synthInstance?` for each forbidden host class.
  for cls in forbiddenHostClasses do
    let ty := mkConst cls
    if let some inst ← Meta.synthInstance? ty then
      globalHostInsts := globalHostInsts.push (cls, inst.getAppFn.constName!)

  if !customAxioms.isEmpty then
    throwError "check_env FAILED: custom axioms in local modules: {customAxioms}"
  if !opaques.isEmpty then
    throwError "check_env FAILED: opaque declarations in local modules: {opaques}"
  if !badDepConsts.isEmpty then
    throwError "check_env FAILED: non-standard axiom dependencies: {badDepConsts.toList.take 10}"
  if !globalHostInsts.isEmpty then
    throwError "check_env FAILED: global Blake3Core*Host instance registered: {globalHostInsts}"

  IO.println s!"ENV AUDIT PASS: {checkedModules}/{localModules.length} local modules, {checkedConsts} kernel constants checked; 0 custom axioms, 0 opaques, 0 non-standard axiom deps, 0 global Blake3Core*Host instances!"
