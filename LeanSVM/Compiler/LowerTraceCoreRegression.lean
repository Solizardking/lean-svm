import LeanSVM.Compiler.LowerTrace
import LeanSVM.Verify.Hygiene

/-!
Kernel-verified regressions for `Percolator.Core.entrypoint` certification:
1. `InlineLift.checkTailCall` lifting `.direct i` into `.loop i ds` on tail-position loop entry.
2. `LowerHelpers.Support` `.boolReg` support in `argumentReps`, `consumeRegs?`, `rebindFlat`,
   and `repMatchesMap` (including `repMatchesMap_transport`, `arguments_sound_ex`, `bind_source_ex`).
3. Negative `decide +kernel` tests rejecting each unsound relaxation.
-/

namespace LeanSVM.Compiler.LowerTraceCoreRegression

open LeanSVM LeanSVM.SBPF LeanSVM.Compiler
open LeanSVM.Compiler.LowerSource LeanSVM.Compiler.LowerCertificate
open LeanSVM.Compiler.LowerHelpers.Support LeanSVM.Compiler.LowerABIEndToEnd

/-! ## 1. `InlineLift.checkTailCall` lifting `.direct i` into `.loop i ds` -/

private def loopDecl : MonoDecl :=
  { name := `loop
    params := [20]
    body := .ret 20 }

private def tailEntrySrc : MonoProgram :=
  ⟨`entry, [loopDecl]⟩

private def tailEntryProg : Program :=
  { entry :=
      { name := "entry"
        labelPrefix := ""
        isEntry := true
        params := #[0]
        blocks := #[
          { id := 0, params := #[], stmts := #[], term := .jmp 1 #[0] },
          { id := 1, params := #[2], stmts := #[], term := .ret 2 }
        ]
        stackAllocBytes := 0
        nextVReg := 3 }
    helpers := #[]
    rodata := ByteArray.empty }

private def mkTailEntryNode (nKont : KontMode) (cont : MonoCode) : LowerNode :=
  ⟨0, .letBind 10 (.app `loop [.var 1]) cont, ⟨none, 0, 0⟩, [(1, .reg 0)], [], some 0,
    .inline, [1], nKont⟩

private def mkLoopHdrNode (sKont : KontMode) : LowerNode :=
  ⟨1, .ret 20, ⟨none, 1, 0⟩, [(20, .reg 2)], [], some 0, .inline, [], sKont⟩

private def mkTailCtx (nKont sKont : KontMode) (cont : MonoCode := .ret 10) : LowerCtx :=
  ⟨tailEntrySrc, [], tailEntryProg, ⟨#[mkTailEntryNode nKont cont, mkLoopHdrNode sKont], 0, #[]⟩⟩

theorem checkTailCall_direct_lift_positive :
    InlineLift.checkTailCall (mkTailCtx (.direct none) (.loop none [10, 11]))
      (mkTailEntryNode (.direct none) (.ret 10)) = true ∧
    InlineLift.checkTailCall (mkTailCtx (.loop none [10, 11]) (.loop none [10, 11]))
      (mkTailEntryNode (.loop none [10, 11]) (.ret 10)) = true := by
  decide +kernel

theorem checkTailCall_direct_lift_negative :
    InlineLift.checkTailCall (mkTailCtx (.direct none) (.loop none [11]))
      (mkTailEntryNode (.direct none) (.ret 10)) = false ∧
    InlineLift.checkTailCall (mkTailCtx (.direct none) (.loop (some (1, 10)) [10]))
      (mkTailEntryNode (.direct none) (.ret 10)) = false ∧
    InlineLift.checkTailCall (mkTailCtx (.loop none [10]) (.loop none [10, 11]))
      (mkTailEntryNode (.loop none [10]) (.ret 10)) = false ∧
    InlineLift.checkTailCall (mkTailCtx (.direct none) (.loop none [10]) (.ret 1))
      (mkTailEntryNode (.direct none) (.ret 1)) = false ∧
    InlineLift.checkTailCall (mkTailCtx (.direct none) (.direct none))
      (mkTailEntryNode (.direct none) (.ret 10)) = false := by
  decide +kernel

/-! ## 2. `.boolReg` helper arguments in `LowerHelpers.Support` -/

theorem boolReg_helper_args_positive :
    argumentReps [(1, .reg 10), (2, .boolReg 11), (3, .erased)]
      [.var 1, .var 2, .var 3] [10, 11] =
      some [.reg 10, .boolReg 11, .erased] ∧
    consumeRegs? (.ctorTag 0 [.reg 10, .boolReg 11, .erased]) [10, 11] = some [] ∧
    rebindFlatAll [.reg 10, .boolReg 11, .erased] [20, 21] =
      some [.reg 20, .boolReg 21, .erased] ∧
    rebindFlat (.ctorTag 0 [.reg 10, .boolReg 11]) [20, 21] =
      some (.ctorTag 0 [.reg 20, .boolReg 21], []) ∧
    repMatchesMap [(21, .reg 11)] (.boolReg 21) (.boolReg 11) = true ∧
    repMatchesMap [(20, .reg 10), (21, .reg 11)]
      (.ctorTag 0 [.reg 20, .boolReg 21]) (.ctorTag 0 [.reg 10, .boolReg 11]) = true := by
  decide +kernel

theorem boolReg_helper_args_negative :
    argumentReps [(1, .boolReg 11)] [.var 1] [12] = none ∧
    argumentReps [(1, .boolReg 11)] [.var 1] [] = none ∧
    consumeRegs? (.boolReg 11) [12] = none ∧
    rebindFlat (.boolReg 11) [] = none ∧
    repMatchesMap [(21, .reg 11)] (.boolReg 21) (.reg 11) = false ∧
    repMatchesMap [(21, .reg 11)] (.reg 21) (.boolReg 11) = false ∧
    repMatchesMap [(21, .reg 12)] (.boolReg 21) (.boolReg 11) = false := by
  decide +kernel

/-! ## 3. Hoisted `ABITables` vs unhoisted validator equivalence (positive + negative) -/

private def hoistedPosCtx : LowerCtx :=
  mkTailCtx (.direct none) (.loop none [10, 11])

private def hoistedNegCtx : LowerCtx :=
  mkTailCtx (.direct none) (.direct none)

theorem hoisted_tables_equiv_positive :
    let tbl := buildABITables hoistedPosCtx
    let n0 := mkTailEntryNode (.direct none) (.ret 10)
    tbl.classification? "missing" = LowerHelperABI.classification? hoistedPosCtx "missing" ∧
    tbl.modeOf none = LowerHelperABI.modeOf hoistedPosCtx none ∧
    tbl.modeOf (some "missing") = LowerHelperABI.modeOf hoistedPosCtx (some "missing") ∧
    tbl.scalarizedOkLabel none = scalarizedOkLabel hoistedPosCtx none ∧
    tbl.suspendedLabel none = suspendedLabel hoistedPosCtx none ∧
    checkDirectBodyWith tbl (.ret 10) = checkDirectBody hoistedPosCtx (.ret 10) ∧
    checkDirectBodyWith tbl (.ret 20) = checkDirectBody hoistedPosCtx (.ret 20) ∧
    checkABICoreWith tbl hoistedPosCtx n0 = checkABICore hoistedPosCtx n0 ∧
    checkCursorScratchNodeCertWithTbl tbl [] [] [] hoistedPosCtx n0 =
      checkCursorScratchNodeCertWithOuts [] [] [] hoistedPosCtx n0 ∧
    checkCursorScratchNodeCertWithTbl tbl [] [] [] hoistedPosCtx n0 = true := by
  dsimp only
  refine ⟨ABITables.classification?_build .., ABITables.modeOf_build ..,
    ABITables.modeOf_build .., ABITables.scalarizedOkLabel_build ..,
    ABITables.suspendedLabel_build .., checkDirectBodyWith_build ..,
    checkDirectBodyWith_build .., checkABICoreWith_build ..,
    checkCursorScratchNodeCertWithTbl_build .., ?_⟩
  rw [checkCursorScratchNodeCertWithTbl_build]
  decide +kernel

theorem hoisted_tables_equiv_negative :
    let tbl := buildABITables hoistedNegCtx
    let n0 := mkTailEntryNode (.direct none) (.ret 10)
    checkABICoreWith tbl hoistedNegCtx n0 = checkABICore hoistedNegCtx n0 ∧
    checkABICoreWith tbl hoistedNegCtx n0 = false ∧
    checkCursorScratchNodeCertWithTbl tbl [] [] [] hoistedNegCtx n0 =
      checkCursorScratchNodeCertWithOuts [] [] [] hoistedNegCtx n0 ∧
    checkCursorScratchNodeCertWithTbl tbl [] [] [] hoistedNegCtx n0 = false ∧
    checkDirectBodyWith (buildABITables hoistedPosCtx) (.ret 20) = false ∧
    checkDirectBodyWith tbl (.ret 20) = true := by
  dsimp only
  refine ⟨checkABICoreWith_build .., ?_, checkCursorScratchNodeCertWithTbl_build .., ?_, ?_, ?_⟩
  · rw [checkABICoreWith_build]
    decide +kernel
  · rw [checkCursorScratchNodeCertWithTbl_build]
    decide +kernel
  · rw [checkDirectBodyWith_build]
    decide +kernel
  · rw [checkDirectBodyWith_build]
    decide +kernel

/-! ## 4. Zero-field ctor before scalar `0` arg in 1-register helper call (replay fallback) -/

private def unitZeroHelperDecl : MonoDecl :=
  { name := `takeZero
    params := [30, 31]
    body := .ret 31 }

private def unitZeroSrc : MonoProgram :=
  ⟨`entry, [
    { name := `entry
      params := [0]
      body := .letBind 1 (.ctor 0 [])
        (.letBind 2 (.atom (.lit (.uint64 0)))
          (.letBind 3 (.app `takeZero [.var 1, .var 2])
            (.letBind 4 (.atom (.var 3)) (.ret 4)))) },
    unitZeroHelperDecl
  ]⟩

private def unitZeroProg : Program :=
  { entry :=
      { name := "entry"
        labelPrefix := ""
        isEntry := true
        params := #[0]
        blocks := #[
          { id := 0
            params := #[]
            stmts := #[.constImm 1 0, .call (some 2) "takeZero" #[1]]
            term := .ret 2 }
        ]
        stackAllocBytes := 0
        nextVReg := 3 }
    helpers := #[
      { name := "takeZero"
        labelPrefix := "takeZero"
        isEntry := false
        params := #[0]
        blocks := #[
          { id := 0, params := #[], stmts := #[], term := .ret 0 }
        ]
        stackAllocBytes := 0
        nextVReg := 1 }
    ]
    rodata := ByteArray.empty }

#eval show IO Unit from do
  match LowerTrace.emitRaw `entry unitZeroProg unitZeroSrc [] with
  | .ok ev =>
    if !validateLowerProgramABICursorScratch unitZeroSrc [] unitZeroProg ev.lowerCert then
      throw (IO.userError "unit_ctor_before_zero_arg_replay_validates failed validation")
  | .error e =>
    throw (IO.userError s!"unit_ctor_before_zero_arg_replay_validates replay failed: {e}")

#eval LeanSVM.Verify.Hygiene.auditNamespace
  "LeanSVM.Compiler.LowerTraceCoreRegression."

end LeanSVM.Compiler.LowerTraceCoreRegression

#print axioms LeanSVM.Compiler.LowerHelperABI.classificationWith_buildModeTable
#print axioms LeanSVM.Compiler.LowerABIEndToEnd.ABITables.suspendedLabel_build
#print axioms LeanSVM.Compiler.LowerABIEndToEnd.checkCursorScratchNodeCertWithTbl_build
#print axioms LeanSVM.Compiler.LowerABIEndToEnd.InlineLift.checkTailCall_sound
#print axioms LeanSVM.Compiler.LowerHelpers.Support.repMatchesMap_transport
#print axioms LeanSVM.Compiler.LowerHelpers.Support.arguments_sound_ex
#print axioms LeanSVM.Compiler.LowerHelpers.Support.bind_source_ex
#print axioms LeanSVM.Compiler.LowerABIEndToEnd.validateLowerProgramABI_sound
#print axioms LeanSVM.Compiler.LowerABIEndToEnd.validateLowerProgramABICursorScratch_sound_at
