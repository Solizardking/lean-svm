/-
  LeanSVM.Verify.AutoCongRules
  Extensible `SimpleScopedEnvExtension` + `DiscrTree` registries for `svm_autocong`
  (`@[auto_cong_agree]` and `@[auto_cong_write]`).
-/
import Lean

set_option autoImplicit false

namespace LeanSVM.Verify.AutoCong

open Lean Meta

private def autoCongAgreeThmKeys (decl : Name) : MetaM (Array DiscrTree.Key × Name) := do
  let .thmInfo info ← getConstInfo decl
    | throwError "auto_cong_agree: `{decl}` must be a theorem"
  let (_, _, concl) ← forallMetaTelescope info.type
  let some (_, lhs, _) := concl.consumeMData.eq?
    | throwError "auto_cong_agree: `{decl}` conclusion must have shape `lhs = rhs`"
  let lhs ← withReducible (whnf lhs)
  let keys ← DiscrTree.mkPath lhs.consumeMData
  return (keys, decl)

/-- Replace `Expr.proj` on metavariables (e.g. untouched `{ s with mem := ... }` fields) with
    fresh metavariables so `DiscrTree` matching treats them as wildcards across updates. -/
private def eraseProjWildcards (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun sub => do
    let isMVarProj ← do
      if sub.isProj && sub.projExpr!.consumeMData.isMVar then
        pure true
      else if let .const fn _ := sub.getAppFn then
        if let some pInfo ← getProjectionFnInfo? fn then
          pure (sub.getAppNumArgs == pInfo.numParams + 1 && sub.appArg!.consumeMData.isMVar)
        else pure false
      else pure false
    if isMVarProj then
      return .done (← mkFreshExprMVar (← inferType sub))
    return .continue)

private def autoCongWriteThmKeys (decl : Name) : MetaM (Array DiscrTree.Key × Name) := do
  let .thmInfo info ← getConstInfo decl
    | throwError "auto_cong_write: `{decl}` must be a theorem"
  let (_, _, concl) ← forallMetaTelescope info.type
  let concl := concl.consumeMData
  unless concl.isAppOfArity `LeanSVM.Verify.AutoCong.AgreeOn 3 do
    throwError "auto_cong_write: `{decl}` conclusion must have shape `AgreeOn F s₁ s₂`"
  let s₂ ← withReducible (whnf (concl.getArg! 2))
  let s₂Pat ← eraseProjWildcards s₂.consumeMData
  let keys ← DiscrTree.mkPath s₂Pat
  return (keys, decl)

private abbrev AutoCongExt :=
  SimpleScopedEnvExtension (Array DiscrTree.Key × Name) (DiscrTree Name)

private def registerDiscrAttr (attrName : Name) (descr : String)
    (toKeys : Name → MetaM (Array DiscrTree.Key × Name))
    (extName : Name := by exact decl_name%) : IO AutoCongExt := do
  let ext ← registerSimpleScopedEnvExtension {
    name := extName
    initial := ({} : DiscrTree Name)
    addEntry := fun tree (keys, decl) => tree.insertKeyValue keys decl
  }
  registerBuiltinAttribute {
    name := attrName
    descr
    add := fun decl _ kind => MetaM.run' do ext.add (← toKeys decl) kind
  }
  return ext

private initialize autoCongAgreeExt : AutoCongExt ←
  registerDiscrAttr `auto_cong_agree
    "register an AgreeOn projection congruence rule indexed in a DiscrTree by LHS"
    autoCongAgreeThmKeys

private initialize autoCongWriteExt : AutoCongExt ←
  registerDiscrAttr `auto_cong_write
    "register an AgreeOn state-update lemma indexed in a DiscrTree by post-state"
    autoCongWriteThmKeys

/-- Lookup candidate `@[auto_cong_agree]` lemma names matching LHS expression `lhs`. -/
def getAutoCongAgreeMatches (env : Environment) (lhs : Expr) : MetaM (Array Name) :=
  (autoCongAgreeExt.getState env).getMatch lhs

/-- Lookup candidate `@[auto_cong_write]` lemma names matching state expression `s`. -/
def getAutoCongWriteMatches (env : Environment) (s : Expr) : MetaM (Array Name) :=
  (autoCongWriteExt.getState env).getMatch s

end LeanSVM.Verify.AutoCong
