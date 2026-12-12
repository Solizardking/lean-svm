import Examples.ScalarValidatorAddInput
import LeanSVM.Compiler.CertifiedExecutionGate

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  match LeanSVM.Compiler.CertifiedExecutionGate.compileChecked env `entry with
  | .error msg => throwError "Production certified execution gate: {msg}"
  | .ok r =>
    logInfo "Production certified execution gate accepted"
    let m ← match LeanSVM.Compiler.LowerExtract.extractMono env `entry with
      | .ok m => pure m
      | .error msg => throwError "{msg}"
    let changed := { r with elfBytes := r.elfBytes.set! 0 0 }
    if LeanSVM.Compiler.CertifiedExecutionGate.checkResult m changed then
      throwError "Mutated ELF accepted"
    else
      logInfo "Mutated production ELF rejected"
