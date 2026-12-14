import LeanSVM.Compiler.LowerTrace
import LeanSVM.Verify.Hygiene

/-!
Kernel-verified regressions for Option A (Ref #69, #70):
1. Sequential `rawStackAlloc` sites stacked from `r10` downward (`-104`, `-248`) with a
   packed ABI return slot below them (`-264`), accepted by `LowerStackAlloc.checkStackAllocNode`
   and `LowerABIEndToEnd.validateLowerProgramABICursorScratch`.
2. Negative tests rejecting forged displaced offsets and overlapping sibling allocations.
3. `LowerRegFacts.known` canonical mask propagation across join block parameters for `UInt32.decEq`.
-/

namespace LeanSVM.Compiler.LowerTraceMultiAllocRegression

open LeanSVM LeanSVM.SBPF LeanSVM.Compiler
open LeanSVM.Compiler.LowerSource LeanSVM.Compiler.LowerCertificate
open LeanSVM.Compiler.LowerStackAlloc LeanSVM.Compiler.LowerABIEndToEnd
open LeanSVM.Compiler.LowerTrace

/-! ## Fixture 1: Sequential `rawStackAlloc`s (`-104`, `-248`) with ABI pack below (`-264`) -/

private def okHelperSource : MonoDecl :=
  ⟨`okHelper, [0, 1], .letBind 2 (.ctor 0 [.erased, .erased]) (.ret 2)⟩

private def seqAllocBody : MonoCode :=
  .letBind 1 (.atom .erased)
    (.letBind 2 (.atom (.lit (.uint64 104)))
      (.letBind 3 (.app `LeanSVM.rawStackAlloc [.var 2, .var 1])
        (.cases 3
          [(0, [4, 5],
            .letBind 6 (.atom (.lit (.uint64 144)))
              (.letBind 7 (.app `LeanSVM.rawStackAlloc [.var 6, .var 5])
                (.cases 7
                  [(0, [8, 9],
                    .letBind 10 (.app `okHelper [.var 0, .var 9])
                      (.cases 10
                        [(0, [11, 12], .ret 8),
                         (1, [13, 14], .ret 13)]
                        none))]
                  none)))]
          none)))

private def seqAllocSource : MonoProgram :=
  ⟨`seqAllocEntry, [okHelperSource, ⟨`seqAllocEntry, [0], seqAllocBody⟩]⟩

private def okHelperFunc : Func :=
  { name := "okHelper"
    labelPrefix := "fn_0_"
    isEntry := false
    params := #[0, 1]
    blocks := #[
      { id := 0
        params := #[]
        stmts := #[.constImm 2 0, .store .b8 1 0 2, .constImm 3 0]
        term := .ret 3 }
    ]
    stackAllocBytes := 0
    nextVReg := 4 }

private def seqAllocTarget (off1 off2 packOff : Int16) (frameBytes : Nat) : Program :=
  { entry := {
      name := "seqAllocEntry"
      params := #[0]
      blocks := #[
        { id := 0
          params := #[]
          stmts := #[
            .constImm 1 104,
            .stackAddr 2 off1,
            .constImm 3 144,
            .stackAddr 4 off2,
            .stackAddr 5 packOff,
            .call (some 6) "fn_0_" #[0, 5]
          ]
          term := .brCmpImm .eq 6 0 1 #[] 2 #[] },
        { id := 1
          params := #[]
          stmts := #[]
          term := .ret 4 },
        { id := 2
          params := #[]
          stmts := #[.loadStack .b8 7 (Int16.ofInt (packOff.toInt + 8))]
          term := .ret 7 }
      ]
      stackAllocBytes := frameBytes
      nextVReg := 8 }
    helpers := #[okHelperFunc]
    rodata := ByteArray.empty }

private def seqAllocTargetOk : Program := seqAllocTarget (-104) (-248) (-264) 264

private def seqAllocEmit : Except String LowerEvidence :=
  emitRaw `seqAllocEntry seqAllocTargetOk seqAllocSource []

private def seqAllocCert : LowerCert :=
  match seqAllocEmit with
  | .ok e => e.lowerCert
  | .error _ => ⟨#[], 0, #[]⟩

private def seqAllocCtx : LowerCtx := ⟨seqAllocSource, [], seqAllocTargetOk, seqAllocCert⟩

private def allocNodesOf (cert : LowerCert) : List LowerNode :=
  cert.nodes.toList.filter fun n =>
    match n.srcCode with
    | .letBind _ (.app `LeanSVM.rawStackAlloc _) _ => true
    | _ => false

theorem seqAlloc_replay_ok : seqAllocEmit.isOk = true := by
  decide +kernel

theorem seqAlloc_both_sites_checked :
    (allocNodesOf seqAllocCert).length = 2 ∧
    (allocNodesOf seqAllocCert).all (checkStackAllocNode seqAllocCtx) = true := by
  decide +kernel

theorem seqAlloc_cursorScratch_validated :
    validateLowerProgramABICursorScratch seqAllocSource [] seqAllocTargetOk seqAllocCert = true := by
  decide +kernel

theorem seqAlloc_forged_displaced_rejected :
    let badProg := seqAllocTarget (-120) (-264) (-16) 264
    let badCtx : LowerCtx := ⟨seqAllocSource, [], badProg, seqAllocCert⟩
    (allocNodesOf seqAllocCert).all (checkStackAllocNode badCtx) = false ∧
    validateLowerProgramABICursorScratch seqAllocSource [] badProg seqAllocCert = false := by
  decide +kernel

theorem seqAlloc_overlapping_sibling_rejected :
    let badProg := seqAllocTarget (-104) (-200) (-264) 264
    let badCtx : LowerCtx := ⟨seqAllocSource, [], badProg, seqAllocCert⟩
    (allocNodesOf seqAllocCert).all (checkStackAllocNode badCtx) = false ∧
    validateLowerProgramABICursorScratch seqAllocSource [] badProg seqAllocCert = false := by
  decide +kernel

/-! ## Fixture 2: `UInt32` constant mask propagation across join block parameters -/

private def joinMaskProg : Program :=
  { entry := {
      name := "joinMaskEntry"
      params := #[0]
      blocks := #[
        { id := 0
          params := #[]
          stmts := #[.load .b4 1 0 0]
          term := .brCmpImm .eq 0 0 1 #[] 2 #[] },
        { id := 1
          params := #[]
          stmts := #[.constImm 2 0x52534e49]
          term := .jmp 3 #[2] },
        { id := 2
          params := #[]
          stmts := #[.constImm 3 0x524c5650]
          term := .jmp 3 #[3] },
        { id := 3
          params := #[4]
          stmts := #[.cmp .eq 5 1 4]
          term := .ret 5 }
      ]
      stackAllocBytes := 0
      nextVReg := 6 }
    helpers := #[]
    rodata := ByteArray.empty }

theorem joinMask_u32_propagated :
    let rf := LowerRegFacts.computeRegFacts joinMaskProg
    let fs := LowerRegFacts.atLoc joinMaskProg rf ⟨none, 3, 0⟩
    LowerRegFacts.hasMask fs 1 0xffffffff = true ∧
    LowerRegFacts.hasMask fs 4 0xffffffff = true := by
  decide +kernel

end LeanSVM.Compiler.LowerTraceMultiAllocRegression

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerTraceMultiAllocRegression."

#print axioms LeanSVM.Compiler.LowerTraceMultiAllocRegression.seqAlloc_cursorScratch_validated
#print axioms LeanSVM.Compiler.LowerTraceMultiAllocRegression.seqAlloc_forged_displaced_rejected
#print axioms LeanSVM.Compiler.LowerTraceMultiAllocRegression.seqAlloc_overlapping_sibling_rejected
#print axioms LeanSVM.Compiler.LowerTraceMultiAllocRegression.joinMask_u32_propagated
