import LeanSVM.Compiler.LowerTrace
import LeanSVM.Verify.Hygiene

/-!
Kernel-verified regressions for GovernanceModule, RewardModule, and OracleAdapter certification:
1. `RegFact.neZero` + `LowerValue.isKnownOne` and `.reg` to `.boolReg` promotion under `hasMask 1`.
2. `LowerControl.joinFields` and `LowerValue.reuseAtom` for `.joinedStep` join parameters.
3. `LowerControl.checkJmpConstFacts` for trailing `constImm` tag materialization before `jmp`.
4. `LowerABIEndToEnd.InlineLift.checkJoinedStepReturnFacts` for `joinedStruct` bool returns.
5. Negative `decide +kernel` tests rejecting each unsound relaxation.
-/

namespace LeanSVM.Compiler.LowerTraceGovRewAdpRegression

open LeanSVM LeanSVM.SBPF LeanSVM.Compiler
open LeanSVM.Compiler.LowerSource LeanSVM.Compiler.LowerCertificate
open LeanSVM.Compiler.LowerRegFacts LeanSVM.Compiler.LowerValue
open LeanSVM.Compiler.LowerControl LeanSVM.Compiler.LowerABIEndToEnd

/-! ## 1. `neZero`, `isKnownOne`, and `.reg` -> `.boolReg` bit promotion -/

theorem isKnownOne_positive :
    isKnownOne [.eqImm 3 1] [] 3 = true ∧
    isKnownOne [.neZero 3, .isBit 3] [] 3 = true ∧
    isKnownOne [.neZero 3] [(10, .boolReg 3)] 3 = true := by
  decide +kernel

theorem isKnownOne_negative :
    isKnownOne [.neZero 3] [] 3 = false ∧
    isKnownOne [.neZero 3] [(10, .reg 3)] 3 = false ∧
    isKnownOne [.eqImm 3 0, .isBit 3] [] 3 = false := by
  decide +kernel

theorem reg_to_boolReg_promotion_positive :
    reuseAtom [.isBit 7] [(1, .reg 7)] (.var 1) (.boolReg 7) = true ∧
    reuseAtom [.eqImm 7 0] [(1, .reg 7)] (.var 1) (.boolReg 7) = true ∧
    reuseAtom [.neZero 5, .eqImm 7 1] [(1, .boolReg 5)] (.var 1) (.boolReg 7) = true ∧
    reuseAtom [.neZero 5] [(1, .boolReg 5), (2, .ctorTag 1 [])] (.var 2) (.boolReg 5) = true := by
  decide +kernel

theorem reg_to_boolReg_promotion_negative :
    reuseAtom [] [(1, .reg 7)] (.var 1) (.boolReg 7) = false ∧
    reuseAtom [.masked 7 0xff] [(1, .reg 7)] (.var 1) (.boolReg 7) = false ∧
    reuseAtom [.neZero 5] [(1, .reg 5), (2, .ctorTag 1 [])] (.var 2) (.boolReg 5) = false := by
  decide +kernel

theorem edges_neZero_positive :
    ((LowerRegFacts.edges (.brCmpImm .eq 5 0 1 #[] 2 #[])).getD 1 ⟨0, #[], []⟩).extra =
      [.neZero 5] ∧
    ((LowerRegFacts.edges (.brCmpImm .ne 5 0 1 #[] 2 #[])).getD 0 ⟨0, #[], []⟩).extra =
      [.neZero 5] ∧
    ((LowerRegFacts.edges (.br 5 1 #[] 2 #[])).getD 0 ⟨0, #[], []⟩).extra =
      [.neZero 5] := by
  decide +kernel

theorem edges_neZero_negative :
    ((LowerRegFacts.edges (.brCmpImm .eq 5 1 1 #[] 2 #[])).getD 1 ⟨0, #[], []⟩).extra = [] ∧
    ((LowerRegFacts.edges (.brCmpImm .ne 5 1 1 #[] 2 #[])).getD 0 ⟨0, #[], []⟩).extra = [] := by
  decide +kernel

/-! ## 2. `joinedStep` join fields and `reuseAtom` -/

theorem joinFields_joinedStep_positive :
    joinFields [.reg 10, .joinedStep 11 12] [10, 11, 12] [20, 21, 22] =
      some [.reg 20, .joinedStep 21 22] ∧
    reuseAtom [.eqImm 21 0] [(1, .ctorTag 0 [.reg 22, .erased])]
      (.var 1) (.joinedStep 21 22) = true ∧
    reuseAtom [.neZero 21] [(1, .ctorTag 1 [.reg 22, .erased])]
      (.var 1) (.joinedStep 21 22) = true ∧
    reuseAtom [.eqImm 21 0, .eqImm 22 42] [(1, .ctorTag 0 [.constScalar 42, .erased])]
      (.var 1) (.joinedStep 21 22) = true := by
  decide +kernel

theorem joinFields_joinedStep_negative :
    joinFields [.joinedStep 11 12] [11] [21] = none ∧
    joinFields [.joinedStep 11 12] [12, 11] [21, 22] = none ∧
    reuseAtom [.eqImm 21 1] [(1, .ctorTag 0 [.reg 22, .erased])]
      (.var 1) (.joinedStep 21 22) = false ∧
    reuseAtom [.eqImm 21 0] [(1, .ctorTag 1 [.reg 22, .erased])]
      (.var 1) (.joinedStep 21 22) = false ∧
    reuseAtom [] [(1, .ctorTag 0 [.reg 22, .erased])]
      (.var 1) (.joinedStep 21 22) = false := by
  decide +kernel

/-! ## 3. `checkJmpConstFacts` for trailing `constImm` tag materialization -/

private def jmpConstCode : MonoCode := .jmp 9 [.var 1, .var 2]

private def jmpConstJoinNode : LowerNode :=
  ⟨1, .ret 10, ⟨none, 1, 0⟩, [(10, .reg 3), (11, .joinedStep 4 5)], [], some 0, .control, [],
    .direct none⟩

private def jmpConstSrcNode : LowerNode :=
  ⟨0, jmpConstCode, ⟨none, 0, 0⟩,
    [(1, .reg 0), (2, .ctorTag 0 [.reg 1, .erased])], [(9, 1)], some 0, .control, [1],
    .direct none⟩

private def jmpConstProg (prefixStmts : Array Stmt) : Program :=
  { entry :=
      { name := "e"
        labelPrefix := ""
        isEntry := true
        params := #[0]
        blocks := #[
          { id := 0, params := #[], stmts := prefixStmts, term := .jmp 1 #[0, 2, 1] },
          { id := 1, params := #[3, 4, 5], stmts := #[], term := .ret 3 }
        ]
        stackAllocBytes := 0
        nextVReg := 6 }
    helpers := #[]
    rodata := ByteArray.empty }

private def jmpConstCtx (prefixStmts : Array Stmt) : LowerCtx :=
  ⟨⟨`e, []⟩, [], jmpConstProg prefixStmts,
    ⟨#[jmpConstSrcNode, jmpConstJoinNode], 0, #[]⟩⟩

theorem checkJmpConstFacts_positive :
    checkJmpConstFacts [] (jmpConstCtx #[.constImm 2 0]) jmpConstSrcNode 9 [.var 1, .var 2] =
      true := by
  decide +kernel

theorem checkJmpConstFacts_negative :
    checkJmpConstFacts [] (jmpConstCtx #[.constImm 2 1]) jmpConstSrcNode 9 [.var 1, .var 2] =
      false ∧
    checkJmpConstFacts [] (jmpConstCtx #[.constImm 0 0, .constImm 2 0]) jmpConstSrcNode 9
      [.var 1, .var 2] = false ∧
    checkJmpConstFacts [] (jmpConstCtx #[.mov 2 0]) jmpConstSrcNode 9 [.var 1, .var 2] =
      false := by
  decide +kernel

/-! ## 4. `checkJoinedStepReturnFacts` for `joinedStruct` bool returns -/

private def retBoolResumeNode : LowerNode :=
  ⟨1, .ret 5, ⟨none, 2, 0⟩, [(5, .joinedStruct 6 (.boolReg 7) 7)], [], some 0, .ret, [],
    .direct none⟩

private def retBoolNode (vRep : VarRep) : LowerNode :=
  ⟨0, .ret 4, ⟨none, 1, 0⟩, [(4, vRep)], [], some 0, .inline, [1], .direct (some (1, 5))⟩

private def retBoolProg (imm : UInt64) : Program :=
  { entry :=
      { name := "e"
        labelPrefix := ""
        isEntry := true
        params := #[0]
        blocks := #[
          { id := 0, params := #[], stmts := #[], term := .jmp 1 #[] },
          { id := 1, params := #[], stmts := #[.constImm 3 imm], term := .jmp 2 #[3, 1] },
          { id := 2, params := #[6, 7], stmts := #[], term := .ret 6 }
        ]
        stackAllocBytes := 0
        nextVReg := 8 }
    helpers := #[]
    rodata := ByteArray.empty }

private def retBoolCtx (vRep : VarRep) (imm : UInt64) : LowerCtx :=
  ⟨⟨`e, []⟩, [], retBoolProg imm, ⟨#[retBoolNode vRep, retBoolResumeNode], 0, #[]⟩⟩

theorem checkJoinedStepReturnFacts_positive :
    InlineLift.checkJoinedStepReturnFacts []
      (retBoolCtx (.ctorTag 0 [.boolReg 1, .erased]) 0)
      (retBoolNode (.ctorTag 0 [.boolReg 1, .erased])) = true ∧
    InlineLift.checkJoinedStepReturnFacts [.isBit 1]
      (retBoolCtx (.ctorTag 0 [.reg 1, .erased]) 0)
      (retBoolNode (.ctorTag 0 [.reg 1, .erased])) = true ∧
    InlineLift.checkJoinedStepReturnFacts []
      (retBoolCtx (.ctorTag 1 [.reg 1, .erased]) 1)
      (retBoolNode (.ctorTag 1 [.reg 1, .erased])) = true := by
  decide +kernel

theorem checkJoinedStepReturnFacts_negative :
    InlineLift.checkJoinedStepReturnFacts []
      (retBoolCtx (.ctorTag 0 [.reg 1, .erased]) 0)
      (retBoolNode (.ctorTag 0 [.reg 1, .erased])) = false ∧
    InlineLift.checkJoinedStepReturnFacts []
      (retBoolCtx (.ctorTag 0 [.boolReg 1, .erased]) 1)
      (retBoolNode (.ctorTag 0 [.boolReg 1, .erased])) = false ∧
    InlineLift.checkJoinedStepReturnFacts []
      (retBoolCtx (.ctorTag 1 [.boolReg 1, .erased]) 1)
      (retBoolNode (.ctorTag 1 [.boolReg 1, .erased])) = false := by
  decide +kernel

#eval LeanSVM.Verify.Hygiene.auditNamespace
  "LeanSVM.Compiler.LowerTraceGovRewAdpRegression."

end LeanSVM.Compiler.LowerTraceGovRewAdpRegression

#print axioms LeanSVM.Compiler.LowerRegFacts.edge_sound
#print axioms LeanSVM.Compiler.LowerNarrowMask.narrowEdge_sound
#print axioms LeanSVM.Compiler.LowerValue.isKnownOne_sound
#print axioms LeanSVM.Compiler.LowerValue.reuse_matches
#print axioms LeanSVM.Compiler.LowerControl.checkJmpConstFacts_step
#print axioms LeanSVM.Compiler.LowerABIEndToEnd.InlineLift.checkJoinedStepReturnFacts_step
#print axioms LeanSVM.Compiler.LowerABIEndToEnd.checkNarrowNode_sound
