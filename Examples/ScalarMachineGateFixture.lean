import Examples.ScalarValidatorAddInput
import LeanSVM.Compiler.ScalarMachineGate

open Lean Elab Command
open LeanSVM.Compiler

run_cmd do
  let env ← getEnv
  let m ← match LowerExtract.extractMono env `entry with
    | .ok m => pure m
    | .error msg => throwError "{msg}"
  let r ← match compileEntrypointCertified env `entry with
    | .ok r => pure r
    | .error msg => throwError "{msg}"
  logInfo m!"Actual certified instructions: {repr r.insns}"
  unless ScalarMachineGate.check m r do
    throwError "Scalar machine gate rejected actual production output"
  logInfo "Production scalar machine gate accepted"
  let mutated := { r with insns := r.insns.push .exit }
  if ScalarMachineGate.checkMachine mutated then
    throwError "Machine checker accepted trailing instruction mutation"
  logInfo "Machine instruction mutation rejected"
