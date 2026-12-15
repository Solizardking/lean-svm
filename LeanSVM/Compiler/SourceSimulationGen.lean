/-
  LeanSVM.Compiler.SourceSimulationGen (Milestone M14c, `#169`):
  Syntax-directed `MetaM`/`TacticM` proof generator `svm_source_sim` and `SourceSimRule`
  typeclass registry automatically discharging `SourceCorrespondenceOn`, `SourceCorrespondence`,
  `SourceSim`, and `StepSim` goals via M14a/M14b compositional simulation rules.
  Strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
-/
import Lean
import LeanSVM.Compiler.SourceSimulationControl
import LeanSVM.Verify.Hygiene

namespace LeanSVM.Compiler.SourceSimulationGen

open Lean Meta Elab Tactic
open LeanSVM LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.EntrypointSemantics
open LeanSVM.Compiler.ExecutionContract LeanSVM.Compiler.SourceSimulation
open LeanSVM.Compiler.SourceSimulationPrim LeanSVM.Compiler.SourceSimulationControl

/-! ## 1. Kernel Stepping, Dispatch & Registry Combinators -/

theorem evalRhs_atom {m ro env mc} {a : MonoAtom} {x : MonoVal} (hA : evalAtom env a = some x) :
    evalRhs m ro env mc (.atom a) = .val x mc := by simp only [evalRhs, hA]
theorem eval_nat_sub {m ro env mc} {a b : Nat} {aA bA : MonoAtom} (hNo : findDecl m `Nat.sub = none)
    (hA : evalAtom env aA = some (.nat a)) (hB : evalAtom env bA = some (.nat b)) :
    evalRhs m ro env mc (.app `Nat.sub [aA, bA]) = .val (.nat (a - b)) mc := by
  simp only [evalRhs, evalAtoms_two env aA bA (.nat a) (.nat b) hA hB, hNo, evalPrim]
  rfl
theorem evalAtoms_cons {env a as x xs} (hA : evalAtom env a = some x)
    (hAs : evalAtoms env as = some xs) : evalAtoms env (a :: as) = some (x :: xs) := by
  simp only [evalAtoms, hA, hAs]
  rfl
theorem sim_cases_nat_zero {m ro α R P comp scrut kZ kS env}
    (hV : env.vars scrut = some (.nat 0)) (hB : SourceSim m ro (α := α) R P comp kZ env) :
    SourceSim m ro R P comp (.cases scrut [(0, [], kZ)] (some kS)) env :=
  sim_cases_raw (by simp [casesTarget, hV, selectAlt, bindAll]) hB
theorem sim_cases_nat_succ {m ro α R P comp scrut kZ kS env} {n : Nat}
    (hV : env.vars scrut = some (.nat (n + 1))) (hB : SourceSim m ro (α := α) R P comp kS env) :
    SourceSim m ro R P comp (.cases scrut [(0, [], kZ)] (some kS)) env :=
  sim_cases_raw (by simp [casesTarget, hV, selectAlt]) hB
theorem dispatch_branches_nil {m ro α R P op env} :
    ∀ e ∈ ([] : List (UInt8 × SolanaM α × MonoCode)),
      op = e.1 → SourceSim m ro R P e.2.1 e.2.2 env := fun _ h => nomatch h
theorem dispatch_branches_cons {m ro α R P op env tag comp code}
    {tl : List (UInt8 × SolanaM α × MonoCode)}
    (hHd : op = tag → SourceSim m ro R P comp code env)
    (hTl : ∀ e ∈ tl, op = e.1 → SourceSim m ro R P e.2.1 e.2.2 env) :
    ∀ e ∈ ((tag, comp, code) :: tl), op = e.1 → SourceSim m ro R P e.2.1 e.2.2 env := by
  intro e hM hO
  cases hM with | head => exact hHd hO | tail _ hI => exact hTl e hI hO

/-- Typeclass registry for reusable helper and tail-loop `SourceSim` theorems,
    automatically discovered by `svm_source_sim` in-module and across downstream modules. -/
class SourceSimRule (m : MonoProgram) (ro : MonoRodata) {α : Type}
    (R : outParam (α → MonoVal → Prop)) (P : outParam (SvmState → Prop))
    (comp : SolanaM α) (code : MonoCode) (env : outParam MonoEnv) : Prop where
  sim : SourceSim m ro R P comp code env

/-! ## 2. `MetaM`/`TacticM` Proof Generator (`svm_source_sim`) -/

private abbrev SimCfg := Array Name × Option Name
private def closeRefl (g : MVarId) : MetaM Bool := do
  try g.refl
      pure true catch _ => pure false
private def closeDecide (g : MVarId) : MetaM Bool := do
  try g.assign (← mkDecideProof (← g.getType))
      pure true catch _ => pure false
private def applyConst (g : MVarId) (c : Name) : MetaM (Option (List MVarId)) :=
  try return some (← g.apply (← mkConstWithFreshMVarLevels c) { newGoals := .nonDependentOnly })
  catch _ => return none
private partial def solveEnvLookup (g : MVarId) (depth : Nat := 8) : MetaM Bool := do
  if depth == 0 then return false
  if ← closeRefl g then return true
  g.withContext do
    for d in (← getLCtx) do
      if !d.isImplementationDetail && !d.isAuxDecl then
        try if (← g.apply d.toExpr).isEmpty then return true catch _ => pure ()
    let some (_, lhsRaw, rhs) := (← instantiateMVars (← g.getType)).eq? | return false
    if lhsRaw.isAppOf ``evalAtoms && lhsRaw.getAppNumArgs == 2 &&
       (← whnf lhsRaw.getAppArgs[1]!).isAppOf ``List.cons then
      if let some [gA, gAs] ← applyConst g ``evalAtoms_cons then
        if (← solveEnvLookup gA (depth - 1)) && (← solveEnvLookup gAs (depth - 1)) then return true
    let lhs ← whnf lhsRaw
    for d in (← getLCtx) do
      if d.isImplementationDetail || d.isAuxDecl || !(← instantiateMVars d.type).isForall then continue
      let ok ← try
        let (xs, _, body) ← forallMetaTelescopeReducing (← instantiateMVars d.type)
        let some (_, pLhs, pRhs) := body.eq? | pure false
        if !(← isDefEq pLhs lhs) then pure false
        else if !(← (xs.extract 1 xs.size).allM fun x => do
            if ← x.mvarId!.isAssigned then pure true else closeDecide x.mvarId!) then pure false
        else
          let newMv ← mkFreshExprMVar (← mkEq pRhs rhs)
          if ← solveEnvLookup newMv.mvarId! (depth - 1) then
            g.assign (← mkEqTrans (← mkAppOptM' d.toExpr (xs.map some)) newMv)
            pure true
          else pure false
      catch _ => pure false
      if ok then return true
    return false
private def keptCode := [``MonoCode.letBind, ``MonoCode.cases, ``MonoCode.ret, ``MonoCode.jp,
  ``MonoCode.jmp, ``loadCode, ``storeCode, ``checkedAddCode, ``checkedSubCode, ``checkedMulCode,
  ``stackAllocCode, ``syscallCode, ``helperCallCode, ``dispatchCode]
private def keptComp := [``Bind.bind, ``SolanaM.bind, ``Pure.pure, ``SolanaM.pure, ``SolanaM.fail,
  ``rawLoadU8, ``rawLoadU16, ``rawLoadU32, ``rawLoadU64, ``rawStoreU8, ``rawStoreU16,
  ``rawStoreU32, ``rawStoreU64, ``checkedAdd64, ``checkedSub64, ``checkedMul64, ``rawStackAlloc,
  ``ite, ``dispatchTable, ``tailLoop]
private def unfoldOnce (e : Expr) : MetaM (Option Expr) := do
  let .const n _ := e.getAppFn | return none
  if let some (.defnInfo _) := (← getEnv).find? n then unfoldDefinition? e else return none
private def normCode (code : Expr) : MetaM Expr := do
  let mut cur := code.consumeMData.headBeta
  for _ in [:16] do
    match cur with
    | .letE _ _ v b _ => cur := (b.instantiate1 v).consumeMData.headBeta
    | .proj _ _ _ => let some n ← reduceProj? cur | break
                     cur := n.consumeMData.headBeta
    | _ =>
      let .const n _ := cur.getAppFn | break
      if n ∈ keptCode then break
      let some next ← unfoldOnce cur | break
      cur := next.consumeMData.headBeta
  return cur
private def extractList (e : Expr) : MetaM (Option (List Expr)) := do
  let mut cur ← whnf e
  let mut out : Array Expr := #[]
  for _ in [:64] do
    if cur.isAppOf ``List.nil then return some out.toList
    if cur.isAppOf ``List.cons && cur.getAppNumArgs == 3 then
      out := out.push cur.getAppArgs[1]!
      cur ← whnf cur.getAppArgs[2]!
    else return none
  return none
private partial def destructEnv (g : MVarId) (fv : FVarId) : MetaM MVarId :=
  g.withContext do
    let ty ← instantiateMVars (← fv.getType)
    if ty.isAppOf ``Eq then try return (← substCore g fv (symm := false)).2 catch _ => return g
    if ty.isAppOf ``And || ty.isAppOf ``Exists then
      let #[s] ← g.cases fv | return g
      return ← s.fields.foldlM (fun c f => if f.isFVar then destructEnv c f.fvarId! else pure c) s.mvarId
    return g
private partial def closeSide (g : MVarId) : MetaM Bool := do
  if (← solveEnvLookup g) || (← closeDecide g) then return true
  g.withContext do
    let ty := (← instantiateMVars (← g.getType)).headBeta
    if ty.isAppOf ``SourceSimRule then
      if let some inst ← synthInstance? ty then g.assign inst
                                                return true
    if ty.isConstOf ``True then g.assign (.const ``True.intro [])
                                return true
    if ty.isForall then
      let s ← saveState
      let (fvs, g1) ← g.intros
      if !fvs.isEmpty then
        if ← closeSide g1 then return true
        if ← g1.withContext (fvs.anyM fun fv => do
            if (← instantiateMVars (← fv.getType)).isAppOf ``Eq then
              try pure (← g1.cases fv).isEmpty catch _ => pure false
            else pure false) then return true
      restoreState s
    if ty.isAppOf ``And then
      if let some [g1, g2] ← applyConst g ``And.intro then
        if (← closeSide g1) && (← closeSide g2) then return true
    return false
private def trySimApp (g : MVarId) (cand : Expr) : MetaM Bool :=
  g.withContext do
    let (xs, _, _) ← forallMetaTelescope (← inferType cand)
    let all := (← g.apply (mkAppN cand xs) { newGoals := .nonDependentOnly }) ++ (xs.map (·.mvarId!)).toList
    for sg in all do
      if !(← sg.isAssigned) && (← isProp (← instantiateMVars (← sg.getType))) then
        if !(← closeSide sg) then return false
    all.allM (·.isAssigned)
private def trySimCand (g : MVarId) (cand : Expr) : MetaM Bool := do
  let s ← saveState
  if (← try trySimApp g cand catch _ => pure false) then return true
  restoreState s
  let okW ← try
    let some [gI, gS] ← applyConst g ``SourceSim.weaken | pure false
    if !(← trySimApp gS cand) then pure false else closeSide gI
  catch _ => pure false
  if okW then return true
  restoreState s
  return false
private def trySimHyp (cfg : SimCfg) (g : MVarId) : MetaM Bool := do
  if ← g.withContext ((← getLCtx).anyM fun d => do
      if d.isImplementationDetail || d.isAuxDecl ||
         cfg.2.any (fun n => n == d.userName || d.userName.isSuffixOf n) then pure false
      else trySimCand g d.toExpr) then return true
  if ← trySimCand g (← mkConstWithFreshMVarLevels ``SourceSimRule.sim) then return true
  cfg.1.anyM fun c => do trySimCand g (← mkConstWithFreshMVarLevels c)
private def memOpInfo? (cName : Name) : Option (Name × Name) := List.lookup cName
  [(``rawLoadU8, ``sim_load, ``MemWidth.u8), (``rawLoadU16, ``sim_load, ``MemWidth.u16),
   (``rawLoadU32, ``sim_load, ``MemWidth.u32), (``rawLoadU64, ``sim_load, ``MemWidth.u64),
   (``rawStoreU8, ``sim_store, ``MemWidth.u8), (``rawStoreU16, ``sim_store, ``MemWidth.u16),
   (``rawStoreU32, ``sim_store, ``MemWidth.u32), (``rawStoreU64, ``sim_store, ``MemWidth.u64)]
private def evalLetLem? (rhs : Expr) : Option Name :=
  if rhs.isAppOf ``MonoRhs.atom then some ``evalRhs_atom
  else if rhs.isAppOf ``MonoRhs.app && rhs.getAppNumArgs == 2 then
    (match rhs.getAppArgs[0]!.consumeMData with
      | .app (.app (.const ``Lean.Name.mkStr2 _) (.lit (.strVal p))) (.lit (.strVal s)) => some (p, s)
      | .app (.app (.const ``Lean.Name.mkStr _) (.app (.app (.const ``Lean.Name.mkStr _)
          (.const ``Lean.Name.anonymous _)) (.lit (.strVal p)))) (.lit (.strVal s)) => some (p, s)
      | _ => none).bind fun k => List.lookup k
        [(("UInt64", "decLe"), ``eval_u64_decLe), (("UInt64", "beq"), ``eval_u64_beq),
         (("UInt64", "add"), ``eval_u64_add), (("UInt64", "sub"), ``eval_u64_sub),
         (("UInt64", "mul"), ``eval_u64_mul), (("UInt64", "div"), ``eval_u64_div),
         (("Nat", "sub"), ``eval_nat_sub)]
  else none
private def closeCheckedArith (g : MVarId) (m ro P : Expr) (opN : Name) (code : Expr) : MetaM Bool := do
  let s ← saveState
  let cA := code.getAppArgs
  let some opE := (if opN == ``checkedAdd64 && cA.size == 7 then some (mkConst ``CheckedArithOp.add)
    else if opN == ``checkedSub64 && cA.size == 8 then some (mkApp (mkConst ``CheckedArithOp.sub) cA[2]!)
    else if opN == ``checkedMul64 then some (mkConst ``CheckedArithOp.mul) else none) | return false
  let ok ← try
    let sub ← g.apply (← mkAppOptM ``sim_checkedArithmetic #[some m, some ro, some P, some opE])
      { newGoals := .nonDependentOnly }
    if (opN == ``checkedAdd64 || opN == ``checkedSub64) && cA.size >= 4 then
        for sg in sub do
          for mv in (← getMVars (← sg.getType)) do
            if !(← mv.isAssigned) && (← instantiateMVars (← mv.getType)).isConstOf ``MonoVar then
              let _ ← isDefEq (mkMVar mv) cA[3]!
    sub.allM fun sg => do if ← sg.isAssigned then pure true else closeSide sg
  catch _ => pure false
  if ok then return true
  restoreState s
  return false
mutual
private partial def solveSubs (cfg : SimCfg) (sub : List MVarId) (fuel : Nat) : MetaM Bool :=
  sub.allM fun sg => do
    if ← sg.isAssigned then pure true
    else if (← instantiateMVars (← sg.getType)).isAppOf ``SourceSim then solveSourceSim cfg sg fuel
    else closeSide sg
private partial def solveStepSim (cfg : SimCfg) (g : MVarId) (fuel : Nat) : MetaM Bool := do
  if fuel == 0 then return false
  g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let args := ty.getAppArgs
    if !ty.isAppOf ``StepSim || args.size < 10 then return false
    let (comp, code) := (args[6]!.consumeMData.headBeta, ← normCode args[7]!)
    let g ← if comp != args[6]! || code != args[7]! then
      g.replaceTargetDefEq (mkAppN ty.getAppFn ((args.set! 6 comp).set! 7 code)) else pure g
    if let .const cN _ := comp.getAppFn then
      if let some (lem, w) := memOpInfo? cN then
        let app ← mkAppOptM lem #[some args[0]!, some args[1]!, some args[3]!, some (mkConst w)]
        return ← (← g.apply app { newGoals := .nonDependentOnly }).allM closeSide
      if cN ∈ [``checkedAdd64, ``checkedSub64, ``checkedMul64] then
        if ← closeCheckedArith g args[0]! args[1]! args[3]! cN code then return true
      if cN == ``rawStackAlloc then
        return ← (← applyConst g ``sim_stackAlloc).elim (pure false) (·.allM closeSide)
    if code.isAppOf ``helperCallCode then
      let some sub ← applyConst g ``sim_helperCall | return false
      return ← sub.allM fun sg => do
        if ← sg.isAssigned then pure true
        else if (← instantiateMVars (← sg.getType)).isAppOf ``SourceSim then solveSourceSim cfg sg (fuel - 1)
        else if ← closeSide sg then pure true
        else try
          let (fvs, gQ) ← sg.intros
          let qTy ← instantiateMVars (← gQ.getType)
          if fvs.size == 5 && qTy.getAppFn.isMVar then
            let _ ← isDefEq qTy.getAppFn (← mkLambdaFVars #[.fvar fvs[1]!, .fvar fvs[2]!] (mkConst ``True))
            gQ.assign (mkConst ``True.intro)
            pure true
          else pure false
        catch _ => pure false
    if code.isAppOf ``syscallCode then
      return ← (← applyConst g ``sim_syscall).elim (pure false) (·.allM closeSide)
    return false

private partial def solveSourceSim (cfg : SimCfg) (g : MVarId) (fuel : Nat) : MetaM Bool := do
  if fuel == 0 then return false
  g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let args := ty.getAppArgs
    if !ty.isAppOf ``SourceSim || args.size < 8 then return false
    let comp := args[5]!.consumeMData.headBeta
    let code0 := args[6]!.consumeMData.headBeta
    let code1 ← match code0 with | .proj _ _ _ => pure ((← reduceProj? code0).getD code0) | _ => pure code0
    let g ← if comp != args[5]! || code1 != args[6]! then
      g.replaceTargetDefEq (mkAppN ty.getAppFn ((args.set! 5 comp).set! 6 code1)) else pure g
    if ← trySimHyp cfg g then return true
    let code ← normCode code1
    let g ← if code != code1 then g.replaceTargetDefEq (mkAppN ty.getAppFn ((args.set! 5 comp).set! 6 code))
      else pure g
    if code.isAppOf ``MonoCode.letBind && code.getAppNumArgs == 3 then
      let rhs := code.getAppArgs[1]!.consumeMData
      if rhs.isAppOf ``MonoRhs.app && code.getAppArgs[2]!.consumeMData.isAppOf ``MonoCode.ret then
        return ← (← applyConst g ``sim_helperCall_tail).elim (pure false) (solveSubs cfg · (fuel - 1))
      if let some lem := evalLetLem? rhs then
        let s ← saveState
        let ok ← try
          let some [gR, gB] ← applyConst g ``sim_letVal | pure false
          let some subR ← applyConst (← gR.intro1).2 lem | pure false
          if ← subR.allM closeSide then solveSourceSim cfg gB (fuel - 1) else pure false
        catch _ => pure false
        if ok then return true
        restoreState s
    if code.isAppOf ``MonoCode.jp then
      return ← (← applyConst g ``sim_jp).elim (pure false) fun
        | [gB] => solveSourceSim cfg gB (fuel - 1) | _ => pure false
    if code.isAppOf ``MonoCode.jmp then
      return ← (← applyConst g ``sim_jmp).elim (pure false) (solveSubs cfg · (fuel - 1))
    if code.isAppOf ``MonoCode.cases && !comp.isAppOf ``ite && !comp.isAppOf ``dispatchTable then
      for lem in [``sim_cases_nat_zero, ``sim_cases_nat_succ] do
        let s ← saveState
        if let some [gV, gB] ← applyConst g lem then
          if (← solveEnvLookup gV) && (← solveSourceSim cfg gB (fuel - 1)) then return true
        restoreState s
    if comp.isAppOf ``Bind.bind || comp.isAppOf ``SolanaM.bind then
      let some [gSt, gCt] ← applyConst g ``sim_bind | return false
      if !(← solveStepSim cfg gSt (fuel - 1)) then return false
      let (fvs, gC1) ← gCt.introN 3
      return ← solveSourceSim cfg (← destructEnv gC1 fvs[2]!) (fuel - 1)
    if comp.isAppOf ``Pure.pure || comp.isAppOf ``SolanaM.pure then
      return ← (← applyConst g ``sim_pure).elim (pure false) (·.allM closeSide)
    if comp.isAppOf ``SolanaM.fail then
      return ← (← applyConst g ``sim_fail).elim (pure false) (·.allM closeSide)
    if comp.isAppOf ``ite && code.isAppOf ``MonoCode.cases then
      let some [gC, gT, gF] ← applyConst g ``sim_cases | return false
      return (← solveEnvLookup gC) && (← solveSourceSim cfg (← gT.intro1).2 (fuel - 1)) &&
        (← solveSourceSim cfg (← gF.intro1).2 (fuel - 1))
    if comp.isAppOf ``dispatchTable && code.isAppOf ``dispatchCode then
      let (cA, kA) := (comp.getAppArgs, code.getAppArgs)
      let (some hs, some bs) := (← extractList cA[1]!, ← extractList kA[1]!) | return false
      if hs.length == bs.length then
        let eTy ← mkAppM ``Prod #[mkConst ``UInt8,
          ← mkAppM ``Prod #[mkApp (mkConst ``SolanaM) cA[0]!, mkConst ``MonoCode]]
        let mut tbl := mkApp (mkConst ``List.nil [Level.zero]) eTy
        for (hE, bE) in (hs.zip bs).reverse do
          let (hw, bw) := (← whnf hE, ← whnf bE)
          if hw.getAppNumArgs != 4 || bw.getAppNumArgs != 4 then return false
          tbl := mkApp3 (mkConst ``List.cons [Level.zero]) eTy (← mkAppM ``Prod.mk
            #[hw.getAppArgs[2]!, ← mkAppM ``Prod.mk #[hw.getAppArgs[3]!, bw.getAppArgs[3]!]]) tbl
        let app ← mkAppOptM ``sim_dispatch #[some args[0]!, some args[1]!, some args[2]!, some args[3]!,
          some args[4]!, some cA[3]!, some kA[0]!, some tbl, some cA[2]!, some kA[2]!, some args[7]!]
        let some [gOp, gBr, gFb] ← (try return some (← g.apply app { newGoals := .nonDependentOnly })
          catch _ => return none) | return false
        if !(← solveEnvLookup gOp) then return false
        let mut cur := gBr
        for _ in [:hs.length] do
          let some [gHd, gTl] ← applyConst cur ``dispatch_branches_cons | return false
          if !(← solveSourceSim cfg (← gHd.intro1).2 (fuel - 1)) then return false
          cur := gTl
        return (← applyConst cur ``dispatch_branches_nil).isSome && (← solveSourceSim cfg (← gFb.intro1).2 (fuel - 1))
    if let .const n _ := comp.getAppFn then
      if n ∉ keptComp then
        if let some comp' ← unfoldOnce comp then
          return ← solveSourceSim cfg (← g.replaceTargetDefEq (mkAppN ty.getAppFn (args.set! 5 comp'))) (fuel - 1)
    return false
end

private def solveTopGoal (cfg : SimCfg) (g : MVarId) : MetaM Bool :=
  g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let a := ty.getAppArgs
    if (ty.isAppOf ``SourceCorrespondenceOn && a.size == 4) ||
       (ty.isAppOf ``SourceCorrespondence && a.size == 3) then
      let isOn := a.size == 4
      let mE := a[if isOn then 2 else 1]!
      let w ← whnf (← mkAppM ``findDecl #[mE, ← mkAppM ``MonoProgram.entry #[mE]])
      if !w.isAppOf ``Option.some || w.getAppNumArgs != 2 then return false
      let d ← whnf w.getAppArgs[1]!
      let ps ← whnf d.getAppArgs[1]!
      if !ps.isAppOf ``List.cons || ps.getAppNumArgs != 3 then return false
      let app ← mkAppOptM (if isOn then ``SourceSim.to_sourceCorrespondenceOn else ``SourceSim.to_sourceCorrespondence)
        (a.map some ++ #[some (mkConst ``valRepUnit), some ps.getAppArgs[1]!, some d.getAppArgs[2]!])
      let some [gE, gS] ← (try return some (← g.apply app) catch _ => return none) | return false
      return (← closeRefl gE) && (← solveSourceSim cfg (← gS.introN (if isOn then 4 else 1)).2 64)
    if ty.isForall then
      if ← forallTelescope ty fun xs body => do
        if xs.size != 2 || !body.isAppOf ``SourceSim || body.getAppNumArgs < 8 then return false
        let ba := body.getAppArgs
        let some ds ← extractList (← mkAppM ``MonoProgram.decls #[ba[0]!]) | return false
        let some (fn, d) ← ds.findSomeM? fun d => do
          let dw ← whnf d
          if dw.isAppOf ``MonoDecl.mk && dw.getAppNumArgs == 3 && (← isDefEq dw.getAppArgs[2]! ba[6]!)
          then return some (dw.getAppArgs[0]!, d) else return none | return false
        let app ← mkAppOptM ``sim_tailLoop #[some ba[0]!, some ba[1]!, some (← inferType xs[1]!),
          some ba[2]!, some ba[3]!, some (← mkLambdaFVars xs ba[4]!), some (← mkLambdaFVars xs ba[5]!),
          some fn, some d, some (← mkLambdaFVars xs ba[7]!)]
        let some [gD, gZ, gS] ← (try return some (← g.apply app) catch _ => return none) | return false
        return (← closeRefl gD) && (← solveSourceSim cfg (← gZ.intros).2 64) &&
          (← solveSourceSim cfg (← gS.intros).2 64) then return true
    if ty.isAppOf ``SourceSim then return ← solveSourceSim cfg g 64
    if ty.isAppOf ``StepSim then return ← solveStepSim cfg g 64
    return false

syntax "svm_source_sim" (" [" ident,* "]")? : tactic
elab_rules : tactic
  | `(tactic| svm_source_sim $[ [ $ids,* ] ]?) => do
    let extras ← match ids with | none => pure #[] | some arr => arr.getElems.mapM resolveGlobalConstNoOverload
    let g ← getMainGoal
    if !(← solveTopGoal (extras, ← Term.getDeclName?) g) then
      throwError "`svm_source_sim` could not discharge goal:\n{g}"
    replaceMainGoal []

/-! ## 3. Concrete Non-Vacuous Regression Tests -/

/-- 1-line automated proof of the M14a multi-step load-add-store entrypoint. -/
theorem addConstEntry_auto :
    SourceCorrespondenceOn RuntimeInputContract addConstEntry addConstMono [] := by svm_source_sim
/-- 1-line automated proof of the M14b branching helper, registered as a `SourceSimRule`. -/
theorem clampAddHelper_auto (ptr : Ptr) (delta : UInt64) :
    SourceSim dispatchMono [] valRepUnit (fun _ => True) (clampAddHelper ptr delta)
      clampAddHelperBody ((MonoEnv.empty.bind 0 (.scalar ptr)).bind 1 (.scalar delta)) := by svm_source_sim
instance instClampAddHelperRule (ptr : Ptr) (delta : UInt64) :
    SourceSimRule dispatchMono [] valRepUnit (fun _ => True) (clampAddHelper ptr delta)
      clampAddHelperBody ((MonoEnv.empty.bind 0 (.scalar ptr)).bind 1 (.scalar delta)) :=
  ⟨clampAddHelper_auto ptr delta⟩
/-- 1-line automated proof of the M14b 2-opcode dispatch entrypoint calling `clampAddHelper`. -/
theorem dispatchEntry_auto :
    SourceCorrespondenceOn RuntimeInputContract dispatchEntry dispatchMono [] := by svm_source_sim
/-- Tail-recursive loop: increments `acc` by `1` (checked) `n` times, then stores to `ptr`. -/
def incLoop (ptr : Ptr) : Nat → UInt64 → SolanaM Unit
  | 0, acc => rawStoreU64 ptr acc >>= fun _ => pure ()
  | n + 1, acc => checkedAdd64 acc 1 >>= fun acc' => incLoop ptr n acc'
def incLoopEntry (ptr : Ptr) : SolanaM Unit := rawLoadU64 ptr >>= fun v => incLoop ptr 3 v
def incLoopBody : MonoCode :=
  let base := storeCode .u64 (.var 0) (.var 2) 10 11 12 20 21
    (.letBind 13 (.ctor 0 [.erased, .erased]) (.ret 13)) (errPropCode 20 22)
  let step := checkedAddCode (.var 2) (.lit (.uint64 1)) 3 4 5 6
    (.letBind 7 (.app `Nat.sub [.var 1, .lit (.nat 1)])
      (.letBind 8 (.app `incLoop [.var 0, .var 7, .var 3]) (.ret 8)))
  .cases 1 [(0, [], base)] (some step)
def incLoopEntryBody : MonoCode :=
  loadCode .u64 (.var 0) 1 2 3 20 21
    (.letBind 4 (.app `incLoop [.var 0, .lit (.nat 3), .var 2]) (.ret 4)) (errPropCode 20 22)
def incLoopMono : MonoProgram :=
  { entry := `entry
    decls := [{ name := `entry, params := [0], body := incLoopEntryBody },
              { name := `incLoop, params := [0, 1, 2], body := incLoopBody }] }
theorem incLoopMono_wf : MonoWF incLoopMono := checkMonoProgram_sound incLoopMono (by decide)
/-- Automated inductive tail-loop simulation via `sim_tailLoop` and `svm_source_sim`. -/
theorem incLoop_auto (ptr : Ptr) :
    ∀ n acc, SourceSim incLoopMono [] valRepUnit (fun _ => True) (incLoop ptr n acc) incLoopBody
      (((MonoEnv.empty.bind 0 (.scalar ptr)).bind 1 (.nat n)).bind 2 (.scalar acc)) := by svm_source_sim
instance instIncLoopRule (ptr : Ptr) (n : Nat) (acc : UInt64) :
    SourceSimRule incLoopMono [] valRepUnit (fun _ => True) (incLoop ptr n acc) incLoopBody
      (((MonoEnv.empty.bind 0 (.scalar ptr)).bind 1 (.nat n)).bind 2 (.scalar acc)) :=
  ⟨incLoop_auto ptr n acc⟩
/-- 1-line automated proof of the tail-looping entrypoint's `SourceCorrespondenceOn`. -/
theorem incLoopEntry_auto :
    SourceCorrespondenceOn RuntimeInputContract incLoopEntry incLoopMono [] := by svm_source_sim

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.SourceSimulationGen."

end LeanSVM.Compiler.SourceSimulationGen
