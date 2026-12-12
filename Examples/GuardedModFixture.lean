import Examples.GuardedModInput
import LeanSVM.Compiler.LoweringDivModRule

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  match LeanSVM.Compiler.LoweringDivModRule.checkedLower .mod env `entry with
  | .ok _ => logInfo "Production guarded mod accepted"
  | .error msg => throwError "Production guarded mod rejected: {msg}"
