/-
  LeanSVM.Verify.StepWp
  Core `@[step_wp]` rules registered in the `DiscrTree`, portable `MetaM`-native `svm_waterfall`
  multi-strategy portfolio (`assumption`, `rfl`, `svm_autocong`, read-over-write
  framing, `SepHeap`, `omega`), all-or-nothing `wp_run`, progress-preserving `wp_vcgen`
  (`set_option trace.svm.wp true` traces rules fired and stuck VCs), and `SolanaM` regression benchmarks.
-/
import LeanSVM.Verify.StepWpRules
import LeanSVM.Verify.AutoCong
import LeanSVM.Verify.SepHeap

set_option autoImplicit false

namespace LeanSVM.Verify.StepWp

open LeanSVM LeanSVM.Verify LeanSVM.Verify.AutoCong LeanSVM.Verify.SepHeap Std.Do

/-! ### 1. Core `@[step_wp]` `DiscrTree` Rules for `SolanaM` Primitives -/

attribute [step_wp]
  step_wp_require step_wp_loadU8 step_wp_loadU16 step_wp_loadU32 step_wp_loadU64
  step_wp_storeU8 step_wp_storeU16 step_wp_storeU32 step_wp_storeU64
  step_wp_checkedAdd64 step_wp_checkedSub64 step_wp_getClockSlot
  step_wp_stackAlloc step_wp_readDataU64 step_wp_writeDataU64

/-! ### 2. `MetaM` Waterfall Portfolio, `StepWp` VC Generator & `wp_run` / `wp_vcgen` Tactics -/

section TacticEngine
open Lean Meta Elab Tactic

private def splitAndHyps (g : MVarId) : MetaM MVarId := do
  let mut cur := g
  for _ in List.range 16 do
    let hit? ← cur.withContext do
      let mut hit : Option FVarId := none
      for ld in (← getLCtx) do
        if !ld.isImplementationDetail && (← instantiateMVars ld.type).consumeMData.isAppOfArity ``And 2 then
          hit := some ld.fvarId
          break
      return hit
    let some fv := hit? | break
    let #[sub] ← cur.cases fv | break
    cur := sub.mvarId
  return cur

private def prepLeafHyps (g : MVarId) : MetaM MVarId := do
  let mut cur := g
  let proofs ← cur.withContext do
    let lctx ← getLCtx
    let mut out : Array Expr := #[]
    for ld in lctx do
      if !ld.isImplementationDetail then
        if let .forallE _ domTy (.forallE _ dom _ _) _ := (← instantiateMVars ld.type).consumeMData then
          if domTy.isConstOf ``SvmState then
            for ld2 in lctx do
              if !ld2.isImplementationDetail && ld2.fvarId != ld.fvarId then
                let t2 ← instantiateMVars ld2.type
                if t2.isApp && t2.getAppFn == dom.getAppFn then
                  let arg := t2.appArg!
                  let domInst := dom.instantiate1 arg
                  try
                    if ← withReducible (isDefEq domInst t2) then
                      let cand := mkApp2 ld.toExpr arg ld2.toExpr
                      Meta.check cand
                      let ty ← inferType cand
                      if !(← hasAssignableMVar ty) && !(← hasAssignableMVar cand) then
                        out := out.push cand
                  catch _ => pure ()
    return out
  for pf in proofs do
    if let some g' ← observing? (do
        return (← (← cur.assert `hFwd (← cur.withContext (inferType pf)) pf).intro1P).2) then
      cur := g'
  splitAndHyps cur

/-- `try simp only [names] at *` in `MetaM` (`none` when `simp` closes the goal). -/
private def simpOnlyAll? (g : MVarId) (names : Array Name) : MetaM (Option MVarId) := do
  let (res, _) ← simpGoal g (← simpOnlyCtx names) (fvarIdsToSimp := ← g.getNondepPropHyps)
  return res.map (·.2)

private def closeRfl (g : MVarId) : MetaM Bool :=
  tryClose g.applyRfl

private def solveSideTac (g : MVarId) : MetaM Bool := tryCommit do
  if ← g.assumptionCore then return true
  let some g ← simpOnlyAll? g #[``spansDisjoint, ``UInt64.add_zero, ``UInt64.sub_zero,
    ``decide_eq_false_iff_not, ``decide_eq_true_eq, ``UInt64.lt_iff_toNat_lt, ``UInt64.le_iff_toNat_le,
    ``UInt64.toNat_add, ``UInt64.toNat_sub, ``UInt64.toNat_ofNat] | return true
  g.assumptionCore <||> tryClose (omegaGoal g)

private def closeSide (g : MVarId) : MetaM Bool :=
  g.isAssigned <||> solveSideTac g

private def tryApplySameHead (g : MVarId) : MetaM Bool := do
  let cands ← g.withContext do
    let th := (← instantiateMVars (← g.getType)).consumeMData.getAppFn
    return (← getLCtx).foldl (init := #[]) fun out ld =>
      if !ld.isImplementationDetail && ld.type.consumeMData.isForall &&
          ld.type.consumeMData.getForallBody.consumeMData.getAppFn == th then
        out.push ld.fvarId
      else out
  cands.anyM fun fv => tryCommit do
    (← withReducible (g.apply (mkFVar fv))).allM fun sg => closeSide sg <||> withReducible (closeRfl sg)

/-- Rewrite the target of `g` with `heq` (built in the context of `g`) as `rw` does:
    the rewritten goal and the side goals. -/
private def rwTarget (g : MVarId) (heq : MetaM Expr) (symm : Bool := false) : MetaM (MVarId × List MVarId) :=
  g.withContext do
    let res ← g.rewrite (← instantiateMVars (← g.getType)) (← heq) symm
    return (← g.replaceTargetEq res.eNew res.eqProof, res.mvarIds)

/-- Read-over-write rewrite rules for `g`: same-address, disjoint-span, and one
    `readU64_eq_of_outside_span` instance per local `inSpan` frame hypothesis. -/
private def readWriteRules (g : MVarId) : MetaM (Array (MetaM Expr)) := g.withContext do
  let mut out := #[mkConstWithFreshMVarLevels ``readU64_writeU64_same',
    mkConstWithFreshMVarLevels ``readU64_writeU64_disjoint_span]
  for ld in (← getLCtx) do
    if !ld.isImplementationDetail then
      let t := (← instantiateMVars ld.type).consumeMData
      if t.isForall && (t.find? fun e => e.isConstOf ``inSpan).isSome then
        out := out.push do
          let lem ← mkConstWithFreshMVarLevels ``readU64_eq_of_outside_span
          let (mvs, _, _) ← forallMetaTelescope (← inferType lem)
          if !(← isDefEq mvs[6]! ld.toExpr) then throwError "frame hypothesis mismatch"
          instantiateMVars (mkAppN lem mvs)
  return out

/-- Close `g` by its leaf closers, else commit the first read-over-write rewrite whose side goals
    all close and continue on the rewritten goal. -/
private def closeReadWrite : Nat → MVarId → MetaM Bool
  | 0, _ => return false
  | fuel + 1, g =>
    closeSide g <||> closeRfl g <||> tryApplySameHead g <||> do
      for rule in ← readWriteRules g do
        if let some main ← observing? (do
            let (main, sides) ← rwTarget g rule
            if ← sides.allM closeSide then return main else throwError "stuck side goal") then
          return ← withReducible (closeRfl main) <||> closeReadWrite fuel main
      return false

private def trySimpReadWrite (g : MVarId) : MetaM Bool := tryCommit do
  let some g ← simpOnlyAll? g #[``UInt64.add_zero, ``UInt64.sub_zero] | return true
  closeReadWrite 8 g

/-- `intro` one binder and eliminate an introduced variable equation by `FVarId` (`Meta.subst?`),
    which is immune to duplicate or hygienic user names. -/
private def introSubst (g : MVarId) : MetaM MVarId := do
  let (fv, g) ← g.intro1P
  g.withContext do
    if let some (_, lhs, rhs) := (← instantiateMVars (← fv.getType)).consumeMData.eq? then
      if lhs.isFVar || rhs.isFVar then return (← subst? g fv).getD g
    return g

/-- Bounded `samth/waterfall`-style portfolio: zeta-reduces leading `let`s, splits `∀`/`→`/`∧`,
    forward-chains `SvmState` invariants, then tries `rfl`, `contradiction`, `assumption`, `omega`,
    `SepHeap`, RW, `svm_autocong`.
    Closes `g` and returns `true`, or returns `false` with the `MetaM` state untouched. -/
def tryWaterfallGoal : Nat → MVarId → MetaM Bool
  | 0, _ => return false
  | depth + 1, g => do
    let tgt := (← instantiateMVars (← g.getType)).consumeMData
    if !(← g.withContext (isProp tgt)) then return false
    if tgt.isLet then return ← tryCommit (do tryWaterfallGoal depth (← zetaTarget g))
    if ← g.assumptionCore then return true
    if tgt.isAppOfArity ``True 0 then
      g.assign (mkConst ``True.intro)
      return true
    if tgt.isAppOfArity ``And 2 then
      if ← tryCommit (do (← applyConstR g ``And.intro).allM (tryWaterfallGoal depth)) then return true
    if tgt.isForall then
      if ← tryCommit (do tryWaterfallGoal depth (← introSubst g)) then return true
    tryCommit do
      let g ← prepLeafHyps g
      let ifEq (x : MetaM Bool) : MetaM Bool := if tgt.isEq then x else pure false
      ifEq (withReducible (closeRfl g)) <||> tryClose g.contradiction <||>
        solveSideTac g <||> tryCommit (do
          let h :: _ ← applyConstR g ``sep_ptsTo_lookup | return false
          h.assumptionCore) <||>
        tryApplySameHead g <||> trySimpReadWrite g <||> ifEq (closeAutoCong g)

/-- `e` is a `StepWp` judgement beneath leading `∀`/`→`/`let` binders. -/
private def isStepWpGoalAux : Nat → Expr → Bool
  | 0, e => e.headBeta.isAppOfArity ``StepWp 5
  | k + 1, .mdata _ e => isStepWpGoalAux k e
  | k + 1, .forallE _ _ e _ => isStepWpGoalAux k e
  | k + 1, .letE _ _ v e _ => isStepWpGoalAux k (e.instantiate1 v).headBeta
  | _, e => e.headBeta.isAppOfArity ``StepWp 5

private abbrev isStepWpGoal (e : Expr) : Bool := isStepWpGoalAux 16 e

private def combRules : Array (Name × Nat × Name) :=
  #[(``Bind.bind, 6, ``step_wp_bind), (``SolanaM.bind, 4, ``step_wp_solana_bind),
    (``Pure.pure, 3, ``step_wp_pure_ret), (``SolanaM.pure, 2, ``step_wp_solana_pure),
    (``SolanaM.fail, 2, ``step_wp_fail), (``ite, 5, ``step_wp_ite)]

/-- Commit `let`-zeta/`intro`/`subst`/`∧`-splitting on a VC and return the atoms the waterfall
    cannot close (the waterfall runs once per atom). -/
private partial def residualVCs (depth : Nat) (g : MVarId) : MetaM (Array MVarId) := do
  if ← g.assumptionCore then return #[]
  let tgt := (← instantiateMVars (← g.getType)).consumeMData
  if tgt.isLet then residualVCs depth (← zetaTarget g)
  else if tgt.isAppOfArity ``And 2 then
    (← applyConstR g ``And.intro).toArray.flatMapM (residualVCs depth)
  else if tgt.isForall then residualVCs depth (← introSubst g)
  else if ← tryWaterfallGoal depth g then return #[]
  else return #[g]

/-- Discharge the non-`StepWp` VC `g` with the waterfall: `keep = false` throws when it is stuck,
    `keep = true` returns its residual atoms. -/
private def stepWpLeaf (keep : Bool) (depth : Nat) (g : MVarId) : MetaM (Array MVarId) := do
  if keep then return ← residualVCs depth g
  if ← tryWaterfallGoal depth g then return #[]
  trace[svm.wp] "stuck VC{indentD g}"
  throwError "stuck VC"

/-- `StepWp` VC generator over `do`-blocks, returning the VCs left open.
    `keep = false` (`wp_run`): backtracking search over the rule alternatives that throws unless
    every VC is closed. `keep = true` (`wp_vcgen`): commits the first applicable alternative at
    each step (newest `@[step_wp]` rule first) and returns the stuck VCs. -/
private def stepWpGoal (keep : Bool) : Nat → MVarId → MetaM (Array MVarId)
  | 0, g => stepWpLeaf keep 10 g
  | fuel + 1, g => do
    let tgt := (← instantiateMVars (← g.getType)).consumeMData
    if !isStepWpGoal tgt then return ← stepWpLeaf keep 8 g
    if ← g.assumptionCore then return #[]
    let continueOn (g' : MVarId) : MetaM (Array MVarId) := do
      let vcs ← stepWpGoal keep fuel g'
      if vcs == #[g'] then throwError "no rule applies after unfolding" else return vcs
    let mut alts : Array (MetaM (Array MVarId)) := #[]
    if tgt.isLet then alts := alts.push do continueOn (← zetaTarget g)
    if tgt.isForall then alts := alts.push do stepWpGoal keep fuel (← introSubst g)
    if tgt.isAppOfArity ``StepWp 5 then
      let m := (tgt.getArg! 1).consumeMData.headBeta
      let retarget (m' : Expr) : MetaM (Array MVarId) := do
        continueOn (← g.replaceTargetDefEq (mkAppN tgt.getAppFn (tgt.getAppArgs.set! 1 m')))
      let runRule (lem : Name) : MetaM (Array MVarId) := do
        let subGoals ← applyConstR g lem
        trace[svm.wp] "rule {.ofConstName lem}"
        let mut vcs := #[]
        for sg in subGoals do
          if !(← sg.isAssigned) then vcs := vcs ++ (← stepWpGoal keep fuel sg)
        return vcs
      if let .letE _ _ v b _ := m then alts := alts.push (retarget (b.instantiate1 v))
      for (fn, ar, lem) in combRules do
        if m.isAppOfArity fn ar then alts := alts.push (runRule lem)
      let cands ← g.withContext (getStepWpMatches (← getEnv) m)
      alts := alts ++ cands.reverse.map runRule
      if cands.isEmpty then
        alts := alts.push do
          let some m' ← g.withContext (unfoldDefinition? m) | throwError "not unfoldable"
          retarget m'
    for alt in alts do
      if let some vcs ← observing? alt then return vcs
    if keep then return #[g] else throwError "no applicable StepWp rule"

/-- Run the `StepWp` engine on `g`, first zeta-reducing leading `let`s and exposing a
    `Std.Do.Triple` as `StepWp`. Throws when no step makes progress. -/
private def runStepWp (keep : Bool) (g : MVarId) : MetaM (Array MVarId) := do
  let g ← zetaTarget g
  let g ← if (← instantiateMVars (← g.getType)).consumeMData.isAppOf ``Triple then
    pure (← rwTarget g (mkConstWithFreshMVarLevels ``StepWp_iff_triple) (symm := true)).1 else pure g
  let vcs ← stepWpGoal keep 64 g
  if vcs == #[g] then throwError "no progress" else return vcs

/-- Portable `samth/waterfall`-style portfolio tactic preserving sibling goals. -/
elab "svm_waterfall" : tactic => do
  match ← getGoals with
  | [] => throwError "svm_waterfall: no goals"
  | g :: rest =>
    if !(← tryWaterfallGoal 10 g) then throwError "svm_waterfall: could not close goal"
    setGoals rest

/-- `DiscrTree`-indexed `StepWp` + `svm_waterfall` tactic stepping cleanly through `do`-blocks. -/
elab "wp_run" : tactic => do
  match ← getGoals with
  | [] => throwError "wp_run: no goals"
  | g :: rest =>
    try discard (runStepWp false g)
    catch _ => throwError "wp_run: could not discharge StepWp goal"
    setGoals rest

/-- Progress-preserving `wp_run`: steps through the `do`-block with the same rules, commits every
    solved step, and leaves each VC the waterfall cannot close (after `intro`/`subst`/`∧`-splitting)
    as a subgoal. `set_option trace.svm.wp true` shows the rules fired and the stuck VCs. -/
elab "wp_vcgen" : tactic => do
  match ← getGoals with
  | [] => throwError "wp_vcgen: no goals"
  | g :: rest =>
    let some vcs ← observing? (runStepWp true g) | throwError "wp_vcgen: no progress"
    for vc in vcs do
      trace[svm.wp] "stuck VC{indentD (.ofGoal vc)}"
    setGoals (vcs.toList ++ rest)
end TacticEngine
/-! ### 3. Regression Tests, Custom `@[step_wp]` Rule & Heartbeat Check -/
private def handlerFeeStamp (ptr val : UInt64) : SolanaM UInt64 := do
  SolanaM.require (val > 0) Err.invalidArgument
  let prev ← loadU64 ptr 0
  let total ← checkedAdd64 prev val
  let slot ← getClockSlot
  storeU64 ptr 8 total
  storeU64 ptr 16 slot
  let unchanged ← loadU64 ptr 0
  return unchanged

/-- 1-line `wp_run` proof over a 7-step `do`-block (with `getClockSlot` stack + `storeU64` + frame). -/
theorem test_wp_run_handlerFeeStamp (ptr val : UInt64) :
    StepWp (handlerFeeStamp ptr val)
      (fun s => val.toNat > 0 ∧ ptr.toNat + 24 ≤ 2 ^ 64 ∧
        (s.readU64 ptr).toNat + val.toNat < 2 ^ 64 ∧
        40 ≤ s.stackSp.toNat ∧ s.stackSp - 40 ≠ 0 ∧
        s.stackSp.toNat < ACC_MEM_LO.toNat ∧ s.stackSp.toNat % 8 = 0 ∧
        (ptr.toNat + 24 ≤ (s.stackSp - 40).toNat ∨ s.stackSp.toNat ≤ ptr.toNat))
      (fun r s' => r = s'.readU64 ptr ∧ s'.readU64 (ptr + 8) = r + val)
      (fun _ _ => False) := by
  wp_run

@[step_wp]
theorem step_wp_handlerFeeStamp (ptr val : UInt64) (P : SvmState → Prop)
    (Qok : UInt64 → SvmState → Prop) (Qerr : UInt64 → SvmState → Prop)
    (hBound : ∀ s, P s → val.toNat > 0 ∧ ptr.toNat + 24 ≤ 2 ^ 64 ∧
      (s.readU64 ptr).toNat + val.toNat < 2 ^ 64 ∧
      40 ≤ s.stackSp.toNat ∧ s.stackSp - 40 ≠ 0 ∧
      s.stackSp.toNat < ACC_MEM_LO.toNat ∧ s.stackSp.toNat % 8 = 0 ∧
      (ptr.toNat + 24 ≤ (s.stackSp - 40).toNat ∨ s.stackSp.toNat ≤ ptr.toNat))
    (hOk : ∀ (s s' : SvmState), P s → s'.slot = s.slot → s'.stackSp = s.stackSp - 40 →
      (∀ x : UInt64, ¬ inSpan (s.stackSp - 40) 40 x → s'.mem x = s.mem x) →
      Qok (s.readU64 ptr)
        ((s'.writeU64 (ptr + 8) (s.readU64 ptr + val)).writeU64 (ptr + 16) s.slot)) :
    StepWp (handlerFeeStamp ptr val) P Qok Qerr := by
  wp_run

theorem test_composed_custom_step_wp (ptr val : UInt64) :
    StepWp (do
        let _ ← handlerFeeStamp ptr val
        loadU64 ptr 0)
      (fun s => val.toNat > 0 ∧ ptr.toNat + 24 ≤ 2 ^ 64 ∧
        (s.readU64 ptr).toNat + val.toNat < 2 ^ 64 ∧
        40 ≤ s.stackSp.toNat ∧ s.stackSp - 40 ≠ 0 ∧
        s.stackSp.toNat < ACC_MEM_LO.toNat ∧ s.stackSp.toNat % 8 = 0 ∧
        (ptr.toNat + 24 ≤ (s.stackSp - 40).toNat ∨ s.stackSp.toNat ≤ ptr.toNat))
      (fun r s' => r = s'.readU64 ptr ∧ s'.readU64 (ptr + 8) = r + val)
      (fun _ _ => False) := by
  wp_run

theorem test_triple_wp_run (ptr : UInt64) :
    ⦃fun s => ⌜ptr.toNat + 16 ≤ 2 ^ 64 ∧ (s.readU64 ptr).toNat + 5 < 2 ^ 64⌝⦄
      (do
        let a ← loadU64 ptr 0
        let b ← checkedAdd64 a 5
        storeU64 ptr 8 b
        loadU64 ptr 0)
    ⦃post⟨fun r s' => ⌜s'.readU64 (ptr + 8) = r + 5⌝, fun _ _ => ⌜False⌝⟩⦄ := by
  wp_run

theorem test_waterfall_sibling_preserved (p q : Ptr) (v : UInt64) (s : SvmState)
    (hp : p.toNat + 8 ≤ 2 ^ 64) (hq : q.toNat + 8 ≤ 2 ^ 64)
    (hDisj : q.toNat + 8 ≤ p.toNat ∨ p.toNat + 8 ≤ q.toNat) (a : Nat) (ha : a < 10) :
    s.readU64 p = (s.writeU64 q v).readU64 p ∧ a < 20 := by
  constructor
  svm_waterfall
  svm_waterfall

theorem test_waterfall_illtyped_fwd_guard (P : SvmState → SvmState → Prop) (a b : SvmState)
    (_h : ∀ s : SvmState, P s s → False) (_hab : P a b) (x : Nat) (hx : x < 10) : x < 20 := by
  svm_waterfall

example : True := by
  fail_if_success
    have : StepWp (SolanaM.require false 1) (fun _ => True) (fun _ _ => True) (fun _ _ => False) := by
      wp_run
    trivial
  trivial

/-! #### `MetaM`-native engine regressions: `FVarId` `subst`, universe levels, `wp_vcgen`, `trace.svm.wp` -/

example (P : Nat → Prop) : ∀ x : Nat, x = 1 → ∀ x : Nat, x = 2 → P 2 → P x := by
  svm_waterfall

example (P : Nat → Prop) : ∀ x y : Nat, x = y → P x → P y := by
  svm_waterfall

/-- Two hypotheses named `_h`: `subst _h` by user name resolves to the later `_h : P y` and fails,
    whereas the engine substitutes the equation it introduced by `FVarId`. -/
example (P : Nat → Prop) (y : Nat) : ∀ x : Nat, ∀ _h : x = y, ∀ _h : P y, P x := by
  fail_if_success
    intro x _h _h
    subst _h
  svm_waterfall

/-- An earlier `_h : P y` carries the user name of the later equation `_h : x = y`. -/
example (P : Nat → Prop) (y : Nat) (_h : P y) : ∀ x : Nat, ∀ _h : x = y, P x := by
  svm_waterfall

/-! #### Leading `let`: zeta-reduced before classifying targets and before splitting `∧` -/

example (p q : Ptr) (v : UInt64) (s : SvmState)
    (hp : p.toNat + 8 ≤ 2 ^ 64) (hq : q.toNat + 8 ≤ 2 ^ 64)
    (hDisj : q.toNat + 8 ≤ p.toNat ∨ p.toNat + 8 ≤ q.toNat) (a : Nat) (ha : a < 10) :
    let t := s.writeU64 q v
    s.readU64 p = t.readU64 p ∧ a < 20 := by
  svm_waterfall

example (P : Nat → Prop) (a : Nat) :
    let b := a
    ∀ x : Nat, x = b → P b → P x := by
  svm_waterfall

example (ptr : UInt64) :
    let m : SolanaM UInt64 := loadU64 ptr 0
    StepWp m (fun _ => ptr.toNat + 8 ≤ 2 ^ 64) (fun r s' => r = s'.readU64 ptr) (fun _ _ => False) := by
  wp_run

example (ptr : UInt64) :
    let k : UInt64 := 5
    ⦃fun s => ⌜ptr.toNat + 16 ≤ 2 ^ 64 ∧ (s.readU64 ptr).toNat + 5 < 2 ^ 64⌝⦄
      (do
        let a ← loadU64 ptr 0
        checkedAdd64 a k)
    ⦃post⟨fun r s' => ⌜r = s'.readU64 ptr + 5⌝, fun _ _ => ⌜False⌝⟩⦄ := by
  wp_run

example (ptr : UInt64) :
    let m : SolanaM UInt64 := loadU64 ptr 0
    StepWp m (fun _ => ptr.toNat + 8 ≤ 2 ^ 64) (fun r s' => r = s'.readU64 ptr) (fun _ _ => False) := by
  wp_vcgen

/-- `wp_vcgen` splits the conjunction beneath the `let` and leaves exactly the stuck conjunct. -/
example (p : Prop) [Decidable p] (hp : p) (a : Nat) :
    let b := a + 1
    a < b ∧ (decide p = false → False) ∧ b ≤ a + 1 := by
  wp_vcgen
  next hFalse => exact of_decide_eq_false hFalse hp

example {k : Pubkey} {a : ChainAcct} {R : HeapPred} {h : PartialHeap} (hSep : ((k ↦ a) ∗ R) h) :
    h k = some a := by
  svm_waterfall

private def tagged.{u} {ι : Sort u} (_tag : ι) (v : UInt64) : SolanaM UInt64 := SolanaM.pure v

@[step_wp]
theorem step_wp_tagged.{u} {ι : Sort u} (tag : ι) (v : UInt64) (P : SvmState → Prop)
    (Qok Qerr : UInt64 → SvmState → Prop) (h : ∀ s, P s → Qok v s) :
    StepWp (tagged tag v) P Qok Qerr :=
  step_wp_solana_pure v P Qok Qerr h

example : StepWp (tagged Nat 5) (fun _ => True) (fun r _ => r = 5) (fun _ _ => False) := by
  wp_run

private def guardedBump (p : Prop) [Decidable p] (ptr : UInt64) : SolanaM UInt64 := do
  let prev ← loadU64 ptr 0
  let next ← checkedAdd64 prev 1
  SolanaM.require (decide p) Err.invalidArgument
  storeU64 ptr 8 next
  loadU64 ptr 8

/-- `wp_run` is all-or-nothing on the one VC it cannot close (`decide p = false → False`), whereas
    `wp_vcgen` commits the other steps and leaves exactly that VC. -/
theorem test_wp_vcgen_partial_progress (p : Prop) [Decidable p] (hp : p) (ptr : UInt64) :
    StepWp (guardedBump p ptr)
      (fun s => ptr.toNat + 16 ≤ 2 ^ 64 ∧ (s.readU64 ptr).toNat + 1 < 2 ^ 64)
      (fun r s' => r = s'.readU64 ptr + 1)
      (fun _ _ => False) := by
  fail_if_success wp_run
  wp_vcgen
  next hFalse => exact of_decide_eq_false hFalse hp

theorem test_wp_vcgen_closes_triple (ptr : UInt64) :
    ⦃fun s => ⌜ptr.toNat + 16 ≤ 2 ^ 64 ∧ (s.readU64 ptr).toNat + 5 < 2 ^ 64⌝⦄
      (do
        let a ← loadU64 ptr 0
        let b ← checkedAdd64 a 5
        storeU64 ptr 8 b
        loadU64 ptr 0)
    ⦃post⟨fun r s' => ⌜s'.readU64 (ptr + 8) = r + 5⌝, fun _ _ => ⌜False⌝⟩⦄ := by
  wp_vcgen

/--
trace: [svm.wp] rule step_wp_require
[svm.wp] stuck VC
      case hErr
      p : Prop
      inst✝ : Decidable p
      hp : p
      s : SvmState
      a✝¹ : True
      a✝ : decide p = false
      ⊢ False
-/
#guard_msgs in
set_option trace.svm.wp true in
example (p : Prop) [Decidable p] (hp : p) :
    StepWp (SolanaM.require (decide p) 7) (fun _ => True) (fun _ _ => True) (fun _ _ => False) := by
  wp_vcgen
  next hFalse => exact of_decide_eq_false hFalse hp

example (p : Prop) (h : p ∨ p) : p := by
  fail_if_success wp_vcgen
  exact h.elim id id

private def customByte (s : SvmState) (p : Ptr) : UInt8 := s.readU8 p

@[auto_cong_agree]
private theorem customByte_agree {F : SvmFootprint} {s₁ s₂ : SvmState} {p : Ptr}
    (hHas : HasSpan F p 1) (hAg : AgreeOn F s₁ s₂) : customByte s₁ p = customByte s₂ p :=
  readU8_agree hHas hAg

private def customPoke (s : SvmState) (q : Ptr) (v : UInt8) : SvmState := s.writeU8 q v

@[auto_cong_write]
private theorem AgreeOn_customPoke {F : SvmFootprint} (s : SvmState) (q : Ptr) (v : UInt8)
    (hDisj : ¬ InFootprintMem F.memSpans q) : AgreeOn F s (customPoke s q v) :=
  AgreeOn_writeU8 s q v hDisj

theorem test_downstream_autocong_ext (s : SvmState) (p q : Ptr) (v : UInt8) (hne : p ≠ q) :
    customByte s p = customByte (customPoke s q v) p := by
  svm_autocong

theorem test_downstream_waterfall_autocong (s : SvmState) (p q : Ptr) (v : UInt8) (hne : p ≠ q) :
    customByte s p = customByte (customPoke s q v) p := by
  svm_waterfall

theorem test_downstream_autocong_fallback_congr (s : SvmState) (p q : Ptr) (h : p = q) :
    customByte s p = customByte s q := by
  svm_autocong

end LeanSVM.Verify.StepWp

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM
  (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.StepWp.")
