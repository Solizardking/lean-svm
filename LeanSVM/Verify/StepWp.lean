/-
  LeanSVM.Verify.StepWp
  Core `@[step_wp]` rules registered in the `DiscrTree`, portable `svm_waterfall`
  multi-strategy portfolio (`assumption`, `rfl`, `svm_autocong`, read-over-write
  framing, `SepHeap`, `omega`), `wp_run` tactic, and `SolanaM` regression benchmarks.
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

/-! ### 2. Portable `svm_waterfall` Portfolio & `wp_run` Tactic -/

section TacticEngine
open Lean Meta Elab Tactic

private def tryTacBool (tac : TacticM Unit) (g : MVarId) : TacticM Bool := do
  let st ← saveState
  try
    setGoals [g]
    tac
    if (← getGoals).isEmpty then return true
  catch _ => pure ()
  restoreState st
  return false

/-- MetaM-native `rfl` leaf closer (issue #88, item 2): verbatim the body of the builtin
    `rfl` tactic, without syntax quotation + `evalTactic` dispatch on every waterfall
    branch. -/
private def rflTac : TacticM Unit :=
  liftMetaTactic fun m => do withAssignableSyntheticOpaque m.refl; return []

/-- MetaM-native `contradiction` leaf closer (issue #88, item 2): verbatim the body of
    the builtin `contradiction` tactic. -/
private def contradictionTac : TacticM Unit :=
  liftMetaTactic fun m => do m.contradiction; return []

private partial def splitAndHyps (g : MVarId) : TacticM MVarId := do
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

private def prepLeafHyps (g : MVarId) : TacticM MVarId := do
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
                      let ty ← Meta.inferType cand
                      if !(← Meta.hasAssignableMVar ty) && !(← Meta.hasAssignableMVar cand) then
                        out := out.push cand
                  catch _ => pure ()
    return out
  for pf in proofs do
    let st ← saveState
    try
      let g1 ← cur.assert `hFwd (← cur.withContext (Meta.inferType pf)) pf
      let (_, g2) ← g1.intro1P
      cur := g2
    catch _ => restoreState st
  splitAndHyps cur

private def solveSideTac (g : MVarId) : TacticM Bool :=
  tryTacBool (do
    if ← g.assumptionCore then return
    evalTactic (← `(tactic|
      try simp only [spansDisjoint, u64_add_0, UInt64.add_zero, UInt64.sub_zero,
        decide_eq_false_iff_not, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le,
        UInt64.toNat_add, UInt64.toNat_sub, UInt64.toNat_ofNat] at *))
    if ← (← getMainGoal).assumptionCore then return
    Lean.Elab.Tactic.Omega.omegaDefault) g

private def tryApplySameHead (g : MVarId) : TacticM Bool := do
  let cands ← g.withContext do
    let th := (← instantiateMVars (← g.getType)).consumeMData.getAppFn
    return (← getLCtx).foldl (init := #[]) fun out ld =>
      if !ld.isImplementationDetail && ld.type.consumeMData.isForall &&
          ld.type.consumeMData.getForallBody.consumeMData.getAppFn == th then
        out.push ld.fvarId
      else out
  for fv in cands do
    let st ← saveState
    try
      setGoals [g]
      let sub ← withReducible (g.apply (mkFVar fv))
      let mut ok := true
      for sg in sub do
        if !(← sg.isAssigned) && !(← sg.assumptionCore) && !(← solveSideTac sg) &&
           !(← withReducible (tryTacBool rflTac sg)) then
          ok := false
          break
      if ok then return true
    catch _ => pure ()
    restoreState st
  return false

private def tryRwOutsideSpan (cur : MVarId) : TacticM Bool := do
  let memHyps ← cur.withContext do
    let mut out : Array Expr := #[]
    for ld in (← getLCtx) do
      if !ld.isImplementationDetail then
        let t := (← instantiateMVars ld.type).consumeMData
        if t.isForall && (t.find? fun e => e.isConstOf ``inSpan).isSome then out := out.push ld.toExpr
    return out
  for hMem in memHyps do
    let st ← saveState
    try
      let (g1, sides) ← cur.withContext do
        let (mvs, _, _) ← forallMetaTelescope (← Meta.inferType (mkConst ``readU64_eq_of_outside_span))
        if !(← isDefEq (← Meta.inferType mvs[6]!) (← Meta.inferType hMem)) then throwError "mismatch"
        mvs[6]!.mvarId!.assign hMem
        let lem ← instantiateMVars (mkAppN (mkConst ``readU64_eq_of_outside_span) mvs)
        let res ← cur.rewrite (← instantiateMVars (← cur.getType)) lem
        return (← cur.replaceTargetEq res.eNew res.eqProof, res.mvarIds)
      setGoals (g1 :: sides)
      return true
    catch _ => restoreState st
  return false

private def tryRwStep (cur : MVarId) : TacticM (Option MVarId) := do
  for tac in [
    (evalTactic (← `(tactic| rw [readU64_writeU64_same']))),
    (evalTactic (← `(tactic| rw [readU64_writeU64_disjoint_span]))),
    (do if !(← tryRwOutsideSpan cur) then throwError "no hMem")
  ] do
    let st ← saveState
    try
      setGoals [cur]
      tac
      match ← getGoals with
      | [] => return none
      | main :: sides =>
        let mut ok := true
        for sg in sides do
          if !(← sg.isAssigned) && !(← sg.assumptionCore) && !(← solveSideTac sg) then
            ok := false
            break
        if ok then return some main
    catch _ => pure ()
    restoreState st
  return some cur

private def trySimpReadWrite (g : MVarId) : TacticM Bool :=
  tryTacBool (do
    setGoals [g]
    evalTactic (← `(tactic| try simp only [u64_add_0, UInt64.add_zero, UInt64.sub_zero] at *))
    for _ in List.range 8 do
      match ← getGoals with
      | [] => break
      | [cur] =>
        if (← cur.isAssigned) || (← cur.assumptionCore) || (← solveSideTac cur) ||
           (← tryTacBool rflTac cur) || (← tryApplySameHead cur) then
          setGoals []
          break
        match ← tryRwStep cur with
        | none =>
          setGoals []
          break
        | some main => if main == cur then break else setGoals [main]
      | _ => break) g

private def introAndContinue (g : MVarId) (k : MVarId → TacticM Bool) : TacticM Bool := do
  let st ← saveState
  try
    let (fv, g') ← g.intro1P
    setGoals [g']
    g'.withContext do
      if let some (_, lhs, rhs) := (← instantiateMVars (← fv.getType)).consumeMData.eq? then
        if lhs.isFVar || rhs.isFVar then
          -- `Meta.subst` on the `FVarId` itself (issue #88, item 2): the previous
          -- `` `(tactic| subst $(mkIdent (← fv.getUserName))) `` round-trip broke whenever
          -- two local declarations shared a user name or the binder was hygienic.
          -- `observing?` restores the Meta state if `subst` fails part-way, so a failed
          -- attempt cannot leak partial metavariable assignments into the fallback goal.
          match ← observing? (Meta.subst g' fv) with
          | some g'' => setGoals [g'']
          | none => setGoals [g']
    if ← (← getGoals).allM (fun s => do if ← s.isAssigned then return true else k s) then
      return true
  catch _ => pure ()
  restoreState st
  return false

/-- Bounded `samth/waterfall`-style portfolio: splits `∀`/`→`/`∧`, forward-chains `SvmState`
    invariants, then tries `assumption`, `rfl`, `contradiction`, `omega`, `SepHeap`, RW, `svm_autocong`. -/
partial def tryWaterfallGoal : Nat → MVarId → TacticM Bool
  | 0, _ => return false
  | depth + 1, g => do
    setGoals [g]
    let tgt := (← g.withContext (do instantiateMVars (← g.getType))).consumeMData
    if !(← g.withContext (Meta.isProp tgt)) then return false
    if ← g.assumptionCore then return true
    if tgt.isAppOfArity ``True 0 then
      g.assign (mkConst ``True.intro)
      return true
    if tgt.isAppOfArity ``And 2 then
      let st ← saveState
      try
        let gs ← g.apply (mkConst ``And.intro)
        if ← gs.allM (fun s => do if ← s.isAssigned then return true else tryWaterfallGoal depth s) then
          return true
      catch _ => pure ()
      restoreState st
    if tgt.isForall then
      if ← introAndContinue g (tryWaterfallGoal depth) then return true
    let g ← prepLeafHyps g
    setGoals [g]
    if ← g.assumptionCore then return true
    if tgt.isEq then
      if ← withReducible (tryTacBool rflTac g) then return true
    if ← tryTacBool contradictionTac g then return true
    if ← solveSideTac g then return true
    if ← tryTacBool (evalTactic (← `(tactic| exact sep_ptsTo_lookup (by assumption)))) g then return true
    if ← tryApplySameHead g then return true
    if ← trySimpReadWrite g then return true
    if tgt.isEq then return ← tryTacBool (evalTactic (← `(tactic| svm_autocong))) g
    return false

private partial def isStepWpGoal (e : Expr) : Bool :=
  let b := e.consumeMData
  if b.isAppOfArity ``StepWp 5 then true
  else if let .forallE _ _ body _ := b then isStepWpGoal body
  else false

private def combRules : Array (Name × Nat × Name) :=
  #[(``Bind.bind, 6, ``step_wp_bind), (``SolanaM.bind, 4, ``step_wp_solana_bind),
    (``Pure.pure, 3, ``step_wp_pure_ret), (``SolanaM.pure, 2, ``step_wp_solana_pure),
    (``SolanaM.fail, 2, ``step_wp_fail), (``ite, 5, ``step_wp_ite)]

private partial def stepWpGoal : Nat → MVarId → TacticM Bool
  | 0, g => tryWaterfallGoal 10 g
  | fuel + 1, g => do
    setGoals [g]
    let tgt := (← g.withContext (do instantiateMVars (← g.getType))).consumeMData
    if ← g.assumptionCore then return true
    if !isStepWpGoal tgt then return ← tryWaterfallGoal 8 g
    if tgt.isForall then
      if ← introAndContinue g (stepWpGoal fuel) then return true
    if tgt.isAppOfArity ``StepWp 5 then
      let m := (tgt.getArg! 1).consumeMData.headBeta
      if let .letE _ _ v b _ := m then
        let st ← saveState
        try
          let g' ← g.replaceTargetDefEq (mkAppN tgt.getAppFn (tgt.getAppArgs.set! 1 (b.instantiate1 v)))
          if ← stepWpGoal fuel g' then return true
        catch _ => pure ()
        restoreState st
      let runRule (lem : Name) : TacticM Bool := do
        let st ← saveState
        try
          setGoals [g]
          let subGoals ← g.apply (mkConst lem)
          if ← subGoals.allM (fun sg => do
              if ← sg.isAssigned then return true else stepWpGoal fuel sg) then
            return true
        catch _ => pure ()
        restoreState st
        return false
      for (fn, ar, lem) in combRules do
        if m.isAppOfArity fn ar then
          if ← runRule lem then return true
      let cands ← g.withContext (getStepWpMatches (← getEnv) m)
      for lem in cands.reverse do
        if ← runRule lem then return true
      if cands.isEmpty then
        if let some mUnfolded ← g.withContext (unfoldDefinition? m) then
          let st ← saveState
          try
            let g' ← g.replaceTargetDefEq (mkAppN tgt.getAppFn (tgt.getAppArgs.set! 1 mUnfolded))
            if ← stepWpGoal fuel g' then return true
          catch _ => pure ()
          restoreState st
    return false

/-- Portable `samth/waterfall`-style portfolio tactic preserving sibling goals. -/
elab "svm_waterfall" : tactic => do
  let s0 ← saveState
  match ← getGoals with
  | [] => throwError "svm_waterfall: no goals"
  | g :: rest =>
    if !(← tryWaterfallGoal 10 g) then
      restoreState s0
      throwError "svm_waterfall: could not close goal"
    setGoals rest

/-- `DiscrTree`-indexed `StepWp` + `svm_waterfall` tactic stepping cleanly through `do`-blocks. -/
elab "wp_run" : tactic => do
  let s0 ← saveState
  match ← getGoals with
  | [] => throwError "wp_run: no goals"
  | g :: rest =>
    setGoals [g]
    let tgt := (← g.withContext (do instantiateMVars (← g.getType))).consumeMData
    if tgt.isAppOf ``Triple then evalTactic (← `(tactic| rw [← StepWp_iff_triple]))
    if !(← stepWpGoal 64 (← getMainGoal)) then
      restoreState s0
      throwError "wp_run: could not discharge StepWp goal"
    setGoals rest
/-! #### Opt-in progress-preserving tactics (issue #88, item 1)

The strict tactics above retain their existing behavior. These tactics commit
deterministic structural steps, then run the existing leaf solver transactionally.
They leave residual goals for the caller rather than claiming success at closing
them. The worklist has a shared visit budget; Lean's normal heartbeat limit
still applies to individual elaboration operations.
-/

initialize registerTraceClass `svm.wp

private def progressRule (g : MVarId) (lem : Name) : TacticM (Option (List MVarId)) := do
  let st ← saveState
  try
    let gs ← g.apply (mkConst lem)
    trace[svm.wp] "applied {lem}"
    return some gs
  catch _ =>
    restoreState st
    return none

private def progressStep (wp : Bool) (g : MVarId) : TacticM (Option (List MVarId)) := do
  let tgt ← g.withContext do return (← instantiateMVars (← g.getType)).consumeMData
  -- A successful assumption may close the goal without producing children.
  if ← g.assumptionCore then return some []
  if tgt.isAppOfArity ``And 2 then
    return ← progressRule g ``And.intro
  if tgt.isForall then
    let st ← saveState
    try
      let (fv, g') ← g.intro1P
      let g' ← g'.withContext do
        if let some (_, lhs, rhs) := (← instantiateMVars (← fv.getType)).consumeMData.eq? then
          if lhs.isFVar || rhs.isFVar then
            if let some g'' ← observing? (Meta.subst g' fv) then
              return g''
        return g'
      trace[svm.wp] "introduced binder"
      return some [g']
    catch _ =>
      restoreState st
      return none
  if wp && tgt.isAppOfArity ``StepWp 5 then
    let m := (tgt.getArg! 1).consumeMData.headBeta
    -- A syntactically identified combinator has a designated rule.
    for (fn, ar, lem) in combRules do
      if m.isAppOfArity fn ar then
        return ← progressRule g lem
    let cands ← g.withContext (getStepWpMatches (← getEnv) m)
    -- Do not commit to an ambiguous registry match. Leave the whole VC.
    if cands.size == 1 then return ← progressRule g cands[0]!
    return none
  -- The strict waterfall may assign metavariables before reporting failure.
  -- Only retain the assignments if the entire leaf was closed.
  let st ← saveState
  try
    if ← tryWaterfallGoal 8 g then return some []
  catch _ => pure ()
  restoreState st
  return none

private def progressWorklist (wp : Bool) :
    Nat → List MVarId → Array MVarId → TacticM (List MVarId)
  | 0, pending, stuck => return stuck.toList ++ pending
  | _ + 1, [], stuck => return stuck.toList
  | fuel + 1, g :: pending, stuck => do
    if ← g.isAssigned then
      progressWorklist wp fuel pending stuck
    else
      setGoals [g]
      match ← progressStep wp g with
      | some children => progressWorklist wp fuel (children ++ pending) stuck
      | none =>
        g.withContext do
          trace[svm.wp] "residual goal: {← g.getType}"
        progressWorklist wp fuel pending (stuck.push g)

private def runProgress (wp : Bool) : TacticM Unit := do
  match ← getGoals with
  | [] => throwError "no goals"
  | g :: rest =>
    setGoals [g]
    if wp then
      let tgt ← g.withContext do return (← instantiateMVars (← g.getType)).consumeMData
      if tgt.isAppOf ``Triple then
        evalTactic (← `(tactic| rw [← StepWp_iff_triple]))
    let pending ← getGoals
    let residual ← progressWorklist wp 128 pending #[]
    let goals ← (residual ++ rest).filterM fun sg => return !(← sg.isAssigned)
    setGoals goals
    trace[svm.wp] "{residual.length} residual worklist entries"

 /-- Normalize and attempt leaf proofs while retaining unsolved VCs. -/
elab "svm_waterfall_progress" : tactic => runProgress false

/-- Step through unambiguous WP rules; retain unsolved VCs and sibling goals. -/
elab "wp_run_progress" : tactic => runProgress true

/-- The strict tactic cannot close the whole conjunction; the opt-in tactic
    should discharge True and leave exactly the classical proposition. -/
theorem test_waterfall_progress (p : Prop) : True ∧ (p ∨ ¬ p) := by
  fail_if_success svm_waterfall
  svm_waterfall_progress
  exact Classical.em p

/-- The opt-in tactic should retain the pure rule and the introduced binders
    even when the remaining proposition needs a manual proof. -/
theorem test_wp_run_progress (p : Prop) :
    StepWp (SolanaM.pure ()) (fun _ => True) (fun _ _ => True ∧ (p ∨ ¬ p))
      (fun _ _ => False) := by
  fail_if_success wp_run
  wp_run_progress
  exact Classical.em p

/-- Existing sibling goals must not be consumed by the progress tactic. -/
theorem test_progress_sibling (p q : Prop) (hq : q) :
    (True ∧ (p ∨ ¬ p)) ∧ q := by
  constructor
  · svm_waterfall_progress
    exact Classical.em p
  · exact hq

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
  · svm_waterfall
  · svm_waterfall

set_option linter.unusedVariables false in
theorem test_waterfall_illtyped_fwd_guard (P : SvmState → SvmState → Prop) (a b : SvmState)
    (h : ∀ s : SvmState, P s s → False) (hab : P a b) (x : Nat) (hx : x < 10) : x < 20 := by
  svm_waterfall

/-- Regression for issue #88 item 2: equality hypotheses whose binders are shadowed (`n`
    twice) or share a user name (`h` twice) are substituted by `FVarId`. The uninterpreted
    `f` keeps `omega`/`assumption` from closing the goal without the substitution. -/
theorem test_waterfall_subst_shadowed_binders (f : Nat → Prop) (hf : f 7) :
    ∀ n : Nat, n = 3 → ∀ n : Nat, n = 7 → f n := by
  svm_waterfall

set_option linter.unusedVariables false in
theorem test_waterfall_subst_same_hyp_name (f : Nat → Nat → Prop) (hf : f 2 4) :
    ∀ (a b : Nat) (h : a = 2) (h : b = 4), f a b := by
  svm_waterfall

example : True := by
  fail_if_success
    have : StepWp (SolanaM.require false 1) (fun _ => True) (fun _ _ => True) (fun _ _ => False) := by
      wp_run
    trivial
  trivial

end LeanSVM.Verify.StepWp

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM
  (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.StepWp.")
