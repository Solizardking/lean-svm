import Examples.GuardedDivInput
import LeanSVM.Compiler.LoweringDivModRule

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  match LeanSVM.Compiler.LoweringDivModRule.checkedLower .div env `entry with
  | .ok _ => logInfo "Production guarded div accepted"
  | .error msg => throwError "Production guarded div rejected: {msg}"
