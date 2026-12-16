import LeanSVM.Compiler.LowerTrace
import LeanSVM.Verify.Hygiene

/-!
Kernel-verified regressions for InsuranceModule and PercolatorVault strict certification:
1. `LowerNarrowMask` helper out-slot postconditions (`ptrSlot`, `helperOutSummaries`,
   `loadStack .b8`) propagating `UInt8` masks across fallible helper returns for `UInt8.decEq`,
   with negative tests for unmasked stores and modified output-pointer parameters.
2. `LowerHelperABI.resolveReturnSlice` 1-hop empty `jmp` return-block forwarding (positive +
   negative tests for parameterized targets and non-empty slices).
3. `LowerControl.joinedErrArm` error-arm scrutinee narrowing (`ctorTag 1 [reg, erased]`) for
   joined-step `cases` (positive + negative test rejecting forged scrutinee representation).
4. `LowerABIInline.checkInlineBody` accepting call-first inline bodies (positive + negative
   test rejecting forged callee).
5. `LowerRegFacts.computeRegFacts` retaining pairwise `stackAddr` offset differences (`128 - 72 = 56`)
   across block boundaries for multi-site `rawStackAlloc`.
-/

namespace LeanSVM.Compiler.LowerTraceInsVaultRegression

open LeanSVM LeanSVM.SBPF LeanSVM.Compiler
open LeanSVM.Compiler.LowerSource LeanSVM.Compiler.LowerCertificate
open LeanSVM.Compiler.LowerNarrowMask LeanSVM.Compiler.LowerABIEndToEnd
open LeanSVM.Compiler.LowerTrace

/-! ## Fixture 1: Helper out-slot `UInt8` postcondition + `loadStack .b8` + `UInt8.decEq` -/

private def peekHelperFunc (loadSz : MemSize) (clobberOut : Bool) : Func :=
  { name := "peekKind"
    labelPrefix := "fn_0_"
    isEntry := false
    params := #[0, 1]
    blocks := #[
      { id := 0
        params := #[]
        stmts :=
          if clobberOut then
            #[.load loadSz 2 0 0, .mov 1 1, .store .b8 1 0 2, .constImm 3 0]
          else
            #[.load loadSz 2 0 0, .store .b8 1 0 2, .constImm 3 0]
        term := .ret 3 }
    ]
    stackAllocBytes := 0
    nextVReg := 4 }

private def peekProg (loadSz : MemSize) (clobberOut : Bool) : Program :=
  { entry := {
      name := "peekEntry"
      params := #[0]
      blocks := #[
        { id := 0, params := #[],
          stmts := #[.stackAddr 1 (-16), .call (some 2) "fn_0_" #[0, 1]],
          term := .brCmpImm .eq 2 0 1 #[] 2 #[] },
        { id := 1, params := #[],
          stmts := #[.loadStack .b8 3 (-16), .constImm 4 1, .cmp .eq 5 3 4],
          term := .ret 5 },
        { id := 2, params := #[], stmts := #[.constImm 6 9], term := .ret 6 }
      ]
      stackAllocBytes := 16
      nextVReg := 7 }
    helpers := #[peekHelperFunc loadSz clobberOut]
    rodata := ByteArray.empty }

theorem outSlot_u8_summary_and_mask_ok :
    let p := peekProg .b1 false
    let nf := computeNarrowFacts p
    let outs := helperOutSummaries p nf
    let rfs := regFactsAtLocNarrow p nf ⟨none, 1, 2⟩
    outs = [("fn_0_", 1, 0xff)] ∧
    checkNarrowFacts p nf = true ∧
    LowerRegFacts.hasMask rfs 3 0xff = true ∧
    LowerRegFacts.hasMask rfs 4 0xff = true := by
  decide +kernel

theorem outSlot_unmasked_b8_rejected :
    let p := peekProg .b8 false
    let nf := computeNarrowFacts p
    let rfs := regFactsAtLocNarrow p nf ⟨none, 1, 2⟩
    helperOutSummaries p nf = [] ∧
    LowerRegFacts.hasMask rfs 3 0xff = false := by
  decide +kernel

theorem outSlot_clobbered_out_param_rejected :
    let p := peekProg .b1 true
    let nf := computeNarrowFacts p
    let rfs := regFactsAtLocNarrow p nf ⟨none, 1, 2⟩
    helperOutSummaries p nf = [] ∧
    LowerRegFacts.hasMask rfs 3 0xff = false := by
  decide +kernel

/-! ## Fixture 2: `LowerHelperABI.resolveReturnSlice` 1-hop empty `jmp` -/

private def hopRetFunc (targetParams : Array VReg) : Func :=
  { name := "hopRet"
    labelPrefix := "fn_hop_"
    isEntry := false
    params := #[0, 1]
    blocks := #[
      { id := 0, params := #[], stmts := #[.constImm 2 7], term := .jmp 1 #[] },
      { id := 1, params := #[], stmts := #[], term := .jmp 2 #[] },
      { id := 2, params := targetParams, stmts := #[.store .b8 1 0 2, .constImm 3 1], term := .ret 3 }
    ]
    stackAllocBytes := 0
    nextVReg := 4 }

theorem resolveReturnSlice_one_hop_ok :
    let f := hopRetFunc #[]
    let b1 := f.blocks[1]!
    LowerHelperABI.resolveReturnSlice f b1 0 =
      some ([.store .b8 1 0 2, .constImm 3 1], .ret 3) := by
  decide +kernel

theorem resolveReturnSlice_param_target_rejected :
    let f := hopRetFunc #[4]
    let b1 := f.blocks[1]!
    LowerHelperABI.resolveReturnSlice f b1 0 = none := by
  decide +kernel

theorem resolveReturnSlice_nonempty_block_unchanged :
    let f := hopRetFunc #[]
    let b0 := f.blocks[0]!
    LowerHelperABI.resolveReturnSlice f b0 0 =
      some ([.constImm 2 7], .jmp 1 #[]) := by
  decide +kernel

/-! ## Fixture 3: `LowerControl.joinedErrArm` scrutinee narrowing on `tag = 1` -/

private def errArmNode (scrutRep : VarRep) : LowerNode :=
  { id := 1
    srcCode := .ret 0
    irLoc := ⟨none, 1, 0⟩
    varMap := [(0, scrutRep), (1, .reg 5), (2, .erased)]
    rule := .ret
    succs := []
    kont := .direct none
    jpMap := []
    callDepth? := none }

private def errCasesNode : LowerNode :=
  { id := 0
    srcCode := .cases 0 [(1, [1, 2], .ret 0)] none
    irLoc := ⟨none, 0, 0⟩
    varMap := [(0, .joinedStep 3 4)]
    rule := .control
    succs := [1]
    kont := .direct none
    jpMap := []
    callDepth? := none }

private def errArmProg : Program :=
  { entry := {
      name := "errArm"
      params := #[0]
      blocks := #[
        { id := 0, params := #[], stmts := #[], term := .brCmpImm .eq 3 0 2 #[] 1 #[] },
        { id := 1, params := #[], stmts := #[], term := .ret 5 },
        { id := 2, params := #[], stmts := #[], term := .ret 4 }
      ]
      stackAllocBytes := 0
      nextVReg := 6 }
    helpers := #[]
    rodata := ByteArray.empty }

private def errArmCtx (scrutRep : VarRep) : LowerCtx :=
  ⟨⟨`errArm, []⟩, [], errArmProg, ⟨#[errCasesNode, errArmNode scrutRep], 0, #[]⟩⟩

theorem joinedErrArm_narrows_scrutinee_ok :
    LowerControl.joinedErrArm
      (errArmCtx (.ctorTag 1 [.reg 5, .erased]))
      errCasesNode 0 5 [1, 2] (.ret 0) 1 = true := by
  decide +kernel

theorem joinedErrArm_forged_tag0_rejected :
    LowerControl.joinedErrArm
      (errArmCtx (.ctorTag 0 [.reg 5, .erased]))
      errCasesNode 0 5 [1, 2] (.ret 0) 1 = false := by
  decide +kernel

theorem joinedErrArm_forged_payload_rejected :
    LowerControl.joinedErrArm
      (errArmCtx (.ctorTag 1 [.reg 4, .erased]))
      errCasesNode 0 5 [1, 2] (.ret 0) 1 = false := by
  decide +kernel

/-! ## Fixture 4: `LowerABIInline.checkInlineBody` with call-first inline body -/

private def leafDecl : MonoDecl :=
  ⟨`leafFn, [0], .ret 0⟩

private def callFirstDecl : MonoDecl :=
  ⟨`callFirst, [0], .letBind 1 (.app `leafFn [.var 0]) (.ret 1)⟩

private def callFirstSource : MonoProgram :=
  ⟨`callFirstEntry, [
    leafDecl,
    callFirstDecl,
    ⟨`callFirstEntry, [0], .letBind 1 (.app `callFirst [.var 0]) (.ret 1)⟩
  ]⟩

private def callFirstTarget (calleeLbl : String) : Program :=
  { entry := {
      name := "callFirstEntry"
      params := #[0]
      blocks := #[
        { id := 0
          params := #[]
          stmts := #[.call (some 1) calleeLbl #[0]]
          term := .ret 1 }
      ]
      stackAllocBytes := 0
      nextVReg := 2 }
    helpers := #[{
      name := "leafFn"
      labelPrefix := "fn_leaf_"
      isEntry := false
      params := #[0]
      blocks := #[{ id := 0, params := #[], stmts := #[], term := .ret 0 }]
      stackAllocBytes := 0
      nextVReg := 1 }]
    rodata := ByteArray.empty }

private def callFirstCert : LowerCert :=
  match emitRaw `callFirstEntry (callFirstTarget "fn_leaf_") callFirstSource [] with
  | .ok e => e.lowerCert
  | .error _ => ⟨#[], 0, #[]⟩

theorem callFirst_inline_validated :
    validateLowerProgramABI callFirstSource [] (callFirstTarget "fn_leaf_") callFirstCert = true := by
  decide +kernel

theorem callFirst_inline_forged_callee_rejected :
    validateLowerProgramABI callFirstSource [] (callFirstTarget "fn_bogus_") callFirstCert = false := by
  decide +kernel

/-! ## Fixture 5: `LowerRegFacts` pairwise `stackAddr` difference (`128 - 72 = 56`) -/

private def diffAllocProg : Program :=
  { entry := {
      name := "diffAlloc"
      params := #[0]
      blocks := #[
        { id := 0
          params := #[]
          stmts := #[
            .constImm 1 72,
            .stackAddr 2 (-72),
            .constImm 3 56,
            .constImm 4 99
          ]
          term := .jmp 1 #[] },
        { id := 1, params := #[], stmts := #[.stackAddr 5 (-128)], term := .ret 0 },
        { id := 2, params := #[], stmts := #[], term := .ret 0 },
        { id := 3, params := #[], stmts := #[], term := .ret 0 },
        { id := 4, params := #[], stmts := #[], term := .ret 0 },
        { id := 5, params := #[], stmts := #[], term := .ret 0 },
        { id := 6, params := #[], stmts := #[], term := .ret 0 },
        { id := 7, params := #[], stmts := #[], term := .ret 0 },
        { id := 8, params := #[], stmts := #[], term := .ret 0 }
      ]
      stackAllocBytes := 128
      nextVReg := 6 }
    helpers := #[]
    rodata := ByteArray.empty }

theorem diffAlloc_pairwise_size_retained :
    let rf := LowerRegFacts.computeRegFacts diffAllocProg
    let fs := LowerRegFacts.atLoc diffAllocProg rf ⟨none, 1, 0⟩
    fs.contains (.eqImm 3 56) = true ∧
    fs.contains (.eqImm 4 99) = false := by
  decide +kernel

end LeanSVM.Compiler.LowerTraceInsVaultRegression

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerTraceInsVaultRegression."

#print axioms LeanSVM.Compiler.LowerTraceInsVaultRegression.outSlot_u8_summary_and_mask_ok
#print axioms LeanSVM.Compiler.LowerTraceInsVaultRegression.outSlot_unmasked_b8_rejected
#print axioms LeanSVM.Compiler.LowerTraceInsVaultRegression.resolveReturnSlice_one_hop_ok
#print axioms LeanSVM.Compiler.LowerTraceInsVaultRegression.joinedErrArm_narrows_scrutinee_ok
#print axioms LeanSVM.Compiler.LowerTraceInsVaultRegression.callFirst_inline_validated
#print axioms LeanSVM.Compiler.LowerTraceInsVaultRegression.diffAlloc_pairwise_size_retained
#print axioms LeanSVM.Compiler.LowerNarrowMask.StackStep_preserves_narrowFacts
#print axioms LeanSVM.Compiler.LowerControl.joinedErrArm_sound
#print axioms LeanSVM.Compiler.LowerABIEndToEnd.ScopedInlineLift.checkInlineBody_sound
#print axioms LeanSVM.Compiler.LowerABIEndToEnd.validateLowerProgramABICursorScratch_sound_at
