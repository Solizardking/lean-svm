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

#eval LeanSVM.Verify.Hygiene.auditNamespace
  "LeanSVM.Compiler.LowerTraceCoreRegression."

end LeanSVM.Compiler.LowerTraceCoreRegression

#print axioms LeanSVM.Compiler.LowerABIEndToEnd.InlineLift.checkTailCall_sound
#print axioms LeanSVM.Compiler.LowerHelpers.Support.repMatchesMap_transport
#print axioms LeanSVM.Compiler.LowerHelpers.Support.arguments_sound_ex
#print axioms LeanSVM.Compiler.LowerHelpers.Support.bind_source_ex
#print axioms LeanSVM.Compiler.LowerABIEndToEnd.validateLowerProgramABI_sound
#print axioms LeanSVM.Compiler.LowerABIEndToEnd.validateLowerProgramABICursorScratch_sound_at
