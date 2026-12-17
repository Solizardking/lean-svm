/-
  LeanSVM.Verify.MetaTacticCore
  Shared `MetaM` tactic primitives (`tryRefl`, `tryAssumption`, `tryReflOrAssumption`,
  `tryBasicClose`, `applyConstR`, `tryApplyConst`, `tryOmega`, `tryDecide`, `simpOnlyCtx`,
  `simpOnlyAll?`, `dsimpTargetOnly?`, `headZeta`, `zetaTarget`) replacing hot-loop `evalTactic`
  elaboration across `Verify/`.
-/
import Lean

set_option autoImplicit false

namespace LeanSVM.Verify.MetaTacticCore

open Lean Meta

/-- Run `x`, keeping its `MetaM` state changes only when it returns `true` (errors roll back). -/
def tryCommit (x : MetaM Bool) : MetaM Bool :=
  commitWhen (try x catch _ => pure false)

/-- Run the closing `MetaM` action `x`, returning `true` on success and rolling back otherwise. -/
def tryClose (x : MetaM Unit) : MetaM Bool :=
  tryCommit (x *> pure true)

/-- Try closing `g` by `rfl` (`MVarId.applyRfl`), rolling back on failure. -/
def tryRefl (g : MVarId) : MetaM Bool :=
  tryClose do
    g.checkNotAssigned `rfl
    g.applyRfl

/-- Try closing `g` by `assumption` (`MVarId.assumptionCore`), rolling back on failure. -/
def tryAssumption (g : MVarId) : MetaM Bool :=
  tryCommit g.assumptionCore

/-- Try closing `g` by `rfl`, falling back to `assumption`. -/
def tryReflOrAssumption (g : MVarId) : MetaM Bool :=
  tryRefl g <||> tryAssumption g

/-- `apply` the constant `lem` with fresh universe level metavariables (`mkConstWithFreshMVarLevels`)
    at `.reducible` transparency. -/
def applyConstR (g : MVarId) (lem : Name) : MetaM (List MVarId) :=
  withReducible (g.applyConst lem)

/-- Try `g.applyConst lem` at default transparency, returning `none` and rolling back on failure. -/
def tryApplyConst (g : MVarId) (lem : Name) : MetaM (Option (List MVarId)) :=
  observing? (g.applyConst lem)

/-- `MetaM`-native `omega` over all local hypotheses of `g` (no syntax quotation or elaboration). -/
def omegaGoal (g : MVarId) : MetaM Unit := do
  g.checkNotAssigned `omega
  let some g ← g.falseOrByContra | return
  g.withContext do
    let type ← g.getType
    let pf ← mkFreshExprSyntheticOpaqueMVar type
    Elab.Tactic.Omega.omega (← getLocalHyps).toList pf.mvarId!
    g.assign (← mkAuxTheorem type (← instantiateMVars pf) (zetaDelta := true))

/-- Try closing `g` via `omegaGoal`, rolling back on failure. -/
def tryOmega (g : MVarId) : MetaM Bool :=
  tryClose (omegaGoal g)

/-- Try closing closed decidable goal `g` via kernel-free `decide`, rolling back on failure. -/
def tryDecide (g : MVarId) : MetaM Bool := tryCommit <| g.withContext do
  g.checkNotAssigned `decide
  let mut ty ← instantiateMVars (← g.getType)
  if ty.hasFVar then ty ← zetaReduce ty
  if ty.hasMVar || ty.hasFVar then return false
  let dec ← mkDecide ty
  let r ← withAtLeastTransparency .default (whnf dec)
  unless r.isConstOf ``true do return false
  let eq := mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Bool) dec (mkConst ``Bool.true)
  g.assign (mkApp3 (mkConst ``of_decide_eq_true) ty dec.appArg! (mkExpectedPropHint reflBoolTrue eq))
  return true

/-- Try closing `g` by `rfl`, `assumption`, `decide`, or `omega`, rolling back on failure. -/
def tryBasicClose (g : MVarId) : MetaM Bool :=
  tryRefl g <||> tryAssumption g <||> tryDecide g <||> tryOmega g

/-- `Simp.Context` of a non-failing `simp only [names]`: theorems rewrite, other constants unfold. -/
def simpOnlyCtx (names : Array Name) (zetaDelta : Bool := false) : MetaM Simp.Context := do
  let mut thms : SimpTheorems := {}
  for n in #[``eq_self, ``iff_self] ++ names do
    thms ← if ← isProp (← getConstInfo n).type then thms.addConst n else thms.addDeclToUnfold n
  Simp.mkContext { zetaDelta, failIfUnchanged := false } #[thms] (← getSimpCongrTheorems)

/-- `try simp only [names] at *` in `MetaM` (`none` when `simp` closes the goal). -/
def simpOnlyAll? (g : MVarId) (names : Array Name) (zetaDelta : Bool := false) :
    MetaM (Option MVarId) := do
  let (res, _) ← simpGoal g (← simpOnlyCtx names zetaDelta) (fvarIdsToSimp := ← g.getNondepPropHyps)
  return res.map (·.2)

/-- Pure-`MetaM` `dsimp only` on the target of `g` (`zeta`/`beta`/`proj`/`iota` enabled,
    empty `SimpTheorems`, returns `none` when `dsimpGoal` closes `g`). -/
def dsimpTargetOnly? (g : MVarId) : MetaM (Option MVarId) := do
  let ctx ← Simp.mkContext
    { zeta := true, beta := true, proj := true, iota := true, failIfUnchanged := false }
    #[] (← getSimpCongrTheorems)
  return (← dsimpGoal g ctx).1

/-- `e` without metadata and with its leading `let`s zeta-reduced. -/
def headZeta (e : Expr) : Expr := Id.run do
  let mut e := e.consumeMData
  while e.isLet do
    e := (e.letBody!.instantiate1 e.letValue!).consumeMData
  return e

/-- Zeta-reduce the leading `let`s of the target of `g` (`g` itself when there is none). -/
def zetaTarget (g : MVarId) : MetaM MVarId := do
  let tgt := (← instantiateMVars (← g.getType)).consumeMData
  if tgt.isLet then g.replaceTargetDefEq (headZeta tgt) else return g

end LeanSVM.Verify.MetaTacticCore
