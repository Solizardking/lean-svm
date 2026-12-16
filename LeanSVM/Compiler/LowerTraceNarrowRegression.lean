import LeanSVM.Compiler.LowerTrace
import LeanSVM.Verify.Hygiene

/-!
Kernel-verified positive and negative regression suite for `LowerNarrowMask` and fact-aware
join/jump certification (`sumCorrGroupMmSideLoop`, `applyAddTarget`,
`handleCloseReceiptCheckpoint`, `handleVetoPendingActivation`).
-/

namespace LeanSVM.Compiler.LowerTraceNarrowRegression

open LeanSVM LeanSVM.SBPF LeanSVM.Compiler
open LowerSource LowerSemantics LowerObservation LowerCertificate
open LowerRegFacts LowerNarrowMask LowerABIEndToEnd

/-! ## 1. Eight-byte arg-pack mask propagation (`UInt8.decEq` and `UInt8.decLe`) -/

private def mkPackProg (packLoad : MemSize) (clobberSlot : Bool) (calleeInitOff : Int16)
    (cmpOp : CmpOp) : Program :=
  let callerStmts : Array Stmt :=
    #[.load packLoad 1 0 0,
      .constImm 2 1,
      .stackAddr 3 (-16),
      .storeStack .b8 (-16) 1,
      .storeStack .b8 (-8) 2] ++
    (if clobberSlot then #[.load .b8 4 0 8, .storeStack .b8 (-16) 4] else #[]) ++
    #[.call (some 5) "fn_pack_" #[3]]
  let entryFunc : Func :=
    { name := "entry", isEntry := true, params := #[0], stackAllocBytes := 32
      blocks := #[⟨0, #[], callerStmts, .ret 5⟩] }
  let calleeFunc : Func :=
    { name := "callee", isEntry := false, labelPrefix := "fn_pack_", params := #[0]
      stackAllocBytes := 16
      blocks := #[
        ⟨0, #[],
          #[.storeStackImm .b8 calleeInitOff 0,
            .load .b8 1 0 0,
            .load .b8 2 0 8,
            .cmp cmpOp 3 1 2],
          .ret 3⟩] }
  { entry := entryFunc, helpers := #[calleeFunc], rodata := ByteArray.empty }

private def packMono (cmpFn : Lean.Name) : MonoProgram :=
  let body : MonoCode := .letBind 3 (.app cmpFn [.var 1, .var 2]) (.ret 3)
  ⟨`callee, [⟨`callee, [1, 2], body⟩]⟩

private def packCmpNode0 (cmpFn : Lean.Name) : LowerNode :=
  ⟨0, .letBind 3 (.app cmpFn [.var 1, .var 2]) (.ret 3), ⟨some "fn_pack_", 0, 3⟩,
    [(1, .reg 1), (2, .reg 2)], [], some 1, .scalar, [1], .direct none⟩

private def packCmpNode1 : LowerNode :=
  ⟨1, .ret 3, ⟨some "fn_pack_", 0, 4⟩,
    [(3, .reg 3), (1, .reg 1), (2, .reg 2)], [], some 1, .ret, [], .direct none⟩

private def mkPackCtx (cmpFn : Lean.Name) (p : Program) : LowerCtx :=
  ⟨packMono cmpFn, [], p, ⟨#[packCmpNode0 cmpFn, packCmpNode1], 0, #[]⟩⟩

private def packDecEqOkProg : Program := mkPackProg .b1 false (-8) .eq
private def packDecLeOkProg : Program := mkPackProg .b1 false (-8) .ule
private def packWideLoadProg : Program := mkPackProg .b8 false (-8) .eq
private def packClobberProg : Program := mkPackProg .b1 true (-8) .eq
private def packBadZeroInitProg : Program := mkPackProg .b1 false 0 .eq

theorem argpack_decEq_and_decLe_accepted :
    let nfEq := computeNarrowFacts packDecEqOkProg
    let nfLe := computeNarrowFacts packDecLeOkProg
    checkNarrowFacts packDecEqOkProg nfEq = true ∧
    checkNarrowFacts packDecLeOkProg nfLe = true ∧
    validateLowerNodeABICert [] nfEq (mkPackCtx `UInt8.decEq packDecEqOkProg)
      (packCmpNode0 `UInt8.decEq) = true ∧
    checkABICoreFactsCert [] nfEq (mkPackCtx `UInt8.decEq packDecEqOkProg)
      (packCmpNode0 `UInt8.decEq) = true ∧
    validateLowerNodeABICert [] nfLe (mkPackCtx `UInt8.decLe packDecLeOkProg)
      (packCmpNode0 `UInt8.decLe) = true ∧
    checkABICoreFactsCert [] nfLe (mkPackCtx `UInt8.decLe packDecLeOkProg)
      (packCmpNode0 `UInt8.decLe) = true := by
  decide +kernel

theorem argpack_unmasked_clobbered_and_bad_zero_init_rejected :
    let nfWide := computeNarrowFacts packWideLoadProg
    let nfClob := computeNarrowFacts packClobberProg
    let nfInit := computeNarrowFacts packBadZeroInitProg
    validateLowerNodeABICert [] nfWide (mkPackCtx `UInt8.decEq packWideLoadProg)
      (packCmpNode0 `UInt8.decEq) = false ∧
    validateLowerNodeABICert [] nfClob (mkPackCtx `UInt8.decEq packClobberProg)
      (packCmpNode0 `UInt8.decEq) = false ∧
    validateLowerNodeABICert [] nfInit (mkPackCtx `UInt8.decEq packBadZeroInitProg)
      (packCmpNode0 `UInt8.decEq) = false ∧
    checkNarrowFacts packWideLoadProg [(("callee", 0), [.packSlot 0 0 255])] = false ∧
    checkNarrowFacts packClobberProg [(("callee", 0), [.packSlot 0 0 255])] = false := by
  decide +kernel

/-! ## 2. Join-widened `UInt8` mask (`handleCloseReceiptCheckpoint` pattern) -/

private def mkJoinMaskProg (armConst : UInt64) : Program :=
  { entry :=
      { name := "e", isEntry := true, params := #[0]
        blocks := #[
          ⟨0, #[], #[.constImm 1 armConst, .load .b1 2 0 0], .brCmpImm .eq 0 0 1 #[] 2 #[]⟩,
          ⟨1, #[], #[], .jmp 3 #[1]⟩,
          ⟨2, #[], #[], .jmp 3 #[2]⟩,
          ⟨3, #[4], #[.constImm 5 1, .cmp .eq 6 4 5], .ret 6⟩] }
    helpers := #[], rodata := ByteArray.empty }

private def joinMaskMono (armConst : UInt64) : MonoProgram :=
  let jpBody : MonoCode :=
    .letBind 5 (.atom (.lit (.uint64 1)))
      (.letBind 6 (.app `UInt8.decEq [.var 4, .var 5]) (.ret 6))
  let body : MonoCode :=
    .letBind 1 (.atom (.lit (.uint64 armConst)))
      (.letBind 2 (.app `LeanSVM.rawLoadU8 [.var 0, .erased])
        (.jp 10 [4] jpBody
          (.cases 0 [(0, [], .jmp 10 [.var 1]), (1, [], .jmp 10 [.var 2])] none)))
  ⟨`e, [⟨`e, [0], body⟩]⟩

private def joinCmpNode0 : LowerNode :=
  ⟨0, .letBind 6 (.app `UInt8.decEq [.var 4, .var 5]) (.ret 6), ⟨none, 3, 1⟩,
    [(4, .reg 4), (5, .reg 5)], [], some 0, .scalar, [1], .direct none⟩

private def joinCmpNode1 : LowerNode :=
  ⟨1, .ret 6, ⟨none, 3, 2⟩,
    [(6, .reg 6), (4, .reg 4), (5, .reg 5)], [], some 0, .ret, [], .direct none⟩

private def mkJoinCmpCtx (armConst : UInt64) : LowerCtx :=
  ⟨joinMaskMono armConst, [], mkJoinMaskProg armConst, ⟨#[joinCmpNode0, joinCmpNode1], 0, #[]⟩⟩

theorem join_widened_u8_mask_accepted :
    let prog := mkJoinMaskProg 0
    let nf := computeNarrowFacts prog
    checkNarrowFacts prog nf = true ∧
    (entryNarrowFacts nf prog.entry 3).contains (.reg (.masked 4 255)) = true ∧
    validateLowerNodeABICert [] nf (mkJoinCmpCtx 0) joinCmpNode0 = true ∧
    checkABICoreFactsCert [] nf (mkJoinCmpCtx 0) joinCmpNode0 = true := by
  decide +kernel

theorem join_widened_u8_out_of_range_rejected :
    let prog := mkJoinMaskProg 256
    let nf := computeNarrowFacts prog
    (entryNarrowFacts nf prog.entry 3).contains (.reg (.masked 4 255)) = false ∧
    validateLowerNodeABICert [] nf (mkJoinCmpCtx 256) joinCmpNode0 = false ∧
    checkNarrowFacts prog [(("e", 3), [.reg (.masked 4 255)])] = false := by
  decide +kernel

/-! ## 3. Boolean branch refinement + constant-equivalent jump (`handleVetoPendingActivation` bb34) -/

private def mkVetoJmpProg (isBitSrc : Bool) (cmpImm : Int32) : Program :=
  let srcStmt : Stmt :=
    if isBitSrc then .cmp .eq 1 0 2 else .load .b8 1 0 0
  { entry :=
      { name := "e", isEntry := true, params := #[0]
        blocks := #[
          ⟨0, #[], #[.constImm 2 0, srcStmt], .brCmpImm .eq 1 cmpImm 1 #[] 2 #[]⟩,
          ⟨1, #[], #[.constImm 5 0], .ret 5⟩,
          ⟨2, #[], #[], .jmp 3 #[1]⟩,
          ⟨3, #[4], #[], .ret 4⟩] }
    helpers := #[], rodata := ByteArray.empty }

private def vetoJmpMono : MonoProgram :=
  ⟨`e, [⟨`e, [0], .jp 10 [3] (.ret 3) (.jmp 10 [.var 1])⟩]⟩

private def vetoJmpNode0 (srcRep : VarRep) : LowerNode :=
  ⟨0, .jmp 10 [.var 1], ⟨none, 2, 0⟩, [(1, srcRep)], [(10, 1)], some 0, .control, [1], .direct none⟩

private def mkVetoJmpCtx (p : Program) (srcRep paramRep : VarRep) : LowerCtx :=
  let nTarget : LowerNode :=
    ⟨1, .ret 3, ⟨none, 3, 0⟩, [(3, paramRep)], [], some 0, .ret, [], .direct none⟩
  ⟨vetoJmpMono, [], p, ⟨#[vetoJmpNode0 srcRep, nTarget], 0, #[]⟩⟩

private def vetoOkProg : Program := mkVetoJmpProg true 0
private def vetoNonBitProg : Program := mkVetoJmpProg false 0
private def vetoWrongImmProg : Program := mkVetoJmpProg true 1

theorem veto_bb34_const_and_ctor_jump_accepted :
    let nf := computeNarrowFacts vetoOkProg
    let ctxScalar := mkVetoJmpCtx vetoOkProg (.constScalar 1) (.reg 4)
    let ctxBool := mkVetoJmpCtx vetoOkProg (.ctorTag 1 []) (.boolReg 4)
    checkNarrowFacts vetoOkProg nf = true ∧
    (entryNarrowFacts nf vetoOkProg.entry 2).contains (.reg (.eqImm 1 1)) = true ∧
    validateLowerNodeABICert [] nf ctxScalar (vetoJmpNode0 (.constScalar 1)) = true ∧
    checkABICoreFactsCert [] nf ctxScalar (vetoJmpNode0 (.constScalar 1)) = true ∧
    validateLowerNodeABICert [] nf ctxBool (vetoJmpNode0 (.ctorTag 1 [])) = true ∧
    checkABICoreFactsCert [] nf ctxBool (vetoJmpNode0 (.ctorTag 1 [])) = true := by
  decide +kernel

theorem veto_bb34_unsound_refinement_and_mismatch_rejected :
    let nfOk := computeNarrowFacts vetoOkProg
    let nfNonBit := computeNarrowFacts vetoNonBitProg
    let nfWrongImm := computeNarrowFacts vetoWrongImmProg
    let ctxNonBit := mkVetoJmpCtx vetoNonBitProg (.constScalar 1) (.reg 4)
    let ctxWrongImm := mkVetoJmpCtx vetoWrongImmProg (.constScalar 1) (.reg 4)
    let ctxWrongVal := mkVetoJmpCtx vetoOkProg (.constScalar 2) (.reg 4)
    let ctxKindMismatch := mkVetoJmpCtx vetoOkProg (.constScalar 1) (.boolReg 4)
    checkNarrowFacts vetoNonBitProg [(("e", 2), [.reg (.eqImm 1 1)])] = false ∧
    checkNarrowFacts vetoWrongImmProg [(("e", 2), [.reg (.eqImm 1 1)])] = false ∧
    validateLowerNodeABICert [] nfNonBit ctxNonBit (vetoJmpNode0 (.constScalar 1)) = false ∧
    validateLowerNodeABICert [] nfWrongImm ctxWrongImm (vetoJmpNode0 (.constScalar 1)) = false ∧
    validateLowerNodeABICert [] nfOk ctxWrongVal (vetoJmpNode0 (.constScalar 2)) = false ∧
    validateLowerNodeABICert [] nfOk ctxKindMismatch (vetoJmpNode0 (.constScalar 1)) = false := by
  decide +kernel

/-! ## 4. Whole-program `validateLowerProgramABI` + `LowerTrace.emitRaw` check -/

private def mkE2eJoinProg (armConst : UInt64) : Program :=
  { entry :=
      { name := "e", isEntry := true, params := #[0]
        blocks := #[
          ⟨0, #[], #[.constImm 1 armConst, .binImm .and64 2 0 255], .brCmpImm .eq 0 0 1 #[] 2 #[]⟩,
          ⟨1, #[], #[], .jmp 3 #[1]⟩,
          ⟨2, #[], #[], .jmp 3 #[2]⟩,
          ⟨3, #[4], #[.constImm 5 1, .cmp .eq 6 4 5], .ret 6⟩] }
    helpers := #[], rodata := ByteArray.empty }

private def mkE2eJoinMono (armConst : UInt64) : MonoProgram :=
  let jpBody : MonoCode :=
    .letBind 5 (.atom (.lit (.uint64 1)))
      (.letBind 6 (.app `UInt8.decEq [.var 4, .var 5]) (.ret 6))
  let body : MonoCode :=
    .letBind 1 (.atom (.lit (.uint64 armConst)))
      (.letBind 2 (.app `UInt64.toUInt8 [.var 0])
        (.jp 10 [4] jpBody
          (.cases 0 [(0, [], .jmp 10 [.var 1])] (some (.jmp 10 [.var 2])))))
  ⟨`e, [⟨`e, [0], body⟩]⟩

private def mkE2eJoinCert (armConst : UInt64) : LowerCert :=
  let jpBody : MonoCode :=
    .letBind 5 (.atom (.lit (.uint64 1)))
      (.letBind 6 (.app `UInt8.decEq [.var 4, .var 5]) (.ret 6))
  let cCases : MonoCode :=
    .cases 0 [(0, [], .jmp 10 [.var 1])] (some (.jmp 10 [.var 2]))
  let cJp : MonoCode := .jp 10 [4] jpBody cCases
  let cCast : MonoCode := .letBind 2 (.app `UInt64.toUInt8 [.var 0]) cJp
  let cRoot : MonoCode := .letBind 1 (.atom (.lit (.uint64 armConst))) cCast
  let cDec : MonoCode := .letBind 6 (.app `UInt8.decEq [.var 4, .var 5]) (.ret 6)
  let vm0 : VarMap := [(0, .reg 0)]
  let vm1 : VarMap := [(1, .reg 1), (0, .reg 0)]
  let vm2 : VarMap := [(2, .reg 2), (1, .reg 1), (0, .reg 0)]
  let vm3 : VarMap := [(4, .reg 4)]
  let vm4 : VarMap := [(5, .reg 5), (4, .reg 4)]
  let vm5 : VarMap := [(6, .reg 6), (5, .reg 5), (4, .reg 4)]
  let n0 : LowerNode := ⟨0, cRoot, ⟨none, 0, 0⟩, vm0, [], some 0, .val, [1], .direct none⟩
  let n1 : LowerNode := ⟨1, cCast, ⟨none, 0, 1⟩, vm1, [], some 0, .scalar, [2], .direct none⟩
  let n2 : LowerNode := ⟨2, cJp, ⟨none, 0, 2⟩, vm2, [], some 0, .control, [3], .direct none⟩
  let n3 : LowerNode := ⟨3, cCases, ⟨none, 0, 2⟩, vm2, [(10, 6)], some 0, .control, [4, 5], .direct none⟩
  let n4 : LowerNode := ⟨4, .jmp 10 [.var 1], ⟨none, 1, 0⟩, vm2, [(10, 6)], some 0, .control, [6], .direct none⟩
  let n5 : LowerNode := ⟨5, .jmp 10 [.var 2], ⟨none, 2, 0⟩, vm2, [(10, 6)], some 0, .control, [6], .direct none⟩
  let n6 : LowerNode := ⟨6, jpBody, ⟨none, 3, 0⟩, vm3, [], some 0, .val, [7], .direct none⟩
  let n7 : LowerNode := ⟨7, cDec, ⟨none, 3, 1⟩, vm4, [], some 0, .scalar, [8], .direct none⟩
  let n8 : LowerNode := ⟨8, .ret 6, ⟨none, 3, 2⟩, vm5, [], some 0, .ret, [], .direct none⟩
  ⟨#[n0, n1, n2, n3, n4, n5, n6, n7, n8], 0, #[]⟩

theorem e2e_join_widened_validate_program_abi :
    validateLowerProgramABI (mkE2eJoinMono 0) [] (mkE2eJoinProg 0) (mkE2eJoinCert 0) = true ∧
    validateLowerProgramABI (mkE2eJoinMono 256) [] (mkE2eJoinProg 256) (mkE2eJoinCert 256) = false := by
  decide +kernel

#eval show IO Unit from do
  match LowerTrace.emitRaw `e (mkE2eJoinProg 0) (mkE2eJoinMono 0) [] with
  | .ok ev =>
    if !validateLowerProgramABI (mkE2eJoinMono 0) [] (mkE2eJoinProg 0) ev.lowerCert then
      throw (IO.userError "emitRaw join-widened cert failed validateLowerProgramABI")
  | .error e =>
    throw (IO.userError s!"emitRaw join-widened failed: {e}")

private def competingConstMono : MonoProgram :=
  ⟨`e, [⟨`e, [0],
    .letBind 1 (.atom (.lit (.uint64 0)))
      (.letBind 2 (.app `UInt64.decEq [.var 0, .var 1])
        (.cases 2 [(0, [], .ret 1), (1, [],
          .letBind 3 (.atom (.lit (.uint64 1)))
            (.letBind 4 (.app `UInt8.toUInt64 [.lit (.uint64 1)])
              (.letBind 5 (.app `UInt64.decEq [.var 4, .var 0]) (.ret 5))))] none))⟩]⟩

private def competingConstProg : Program :=
  { entry := { name := "e", params := #[0], blocks := #[
      ⟨0, #[], #[.constImm 1 0, .cmp .eq 2 0 1], .brCmpImm .eq 2 0 1 #[] 2 #[]⟩,
      ⟨1, #[], #[], .ret 1⟩,
      ⟨2, #[], #[.constImm 3 1, .cmp .eq 4 3 0], .ret 4⟩] }, rodata := ByteArray.empty }

theorem competing_const_legacy_reg_priority :
    (match LowerTrace.emitRaw `e competingConstProg competingConstMono [] with
      | .ok ev => validateLowerProgramABI competingConstMono [] competingConstProg ev.lowerCert
      | .error _ => false) = true := by
  decide +kernel

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerTraceNarrowRegression."

end LeanSVM.Compiler.LowerTraceNarrowRegression

#print axioms LeanSVM.Compiler.LowerTraceNarrowRegression.argpack_decEq_and_decLe_accepted
#print axioms LeanSVM.Compiler.LowerTraceNarrowRegression.argpack_unmasked_clobbered_and_bad_zero_init_rejected
#print axioms LeanSVM.Compiler.LowerTraceNarrowRegression.join_widened_u8_mask_accepted
#print axioms LeanSVM.Compiler.LowerTraceNarrowRegression.join_widened_u8_out_of_range_rejected
#print axioms LeanSVM.Compiler.LowerTraceNarrowRegression.veto_bb34_const_and_ctor_jump_accepted
#print axioms LeanSVM.Compiler.LowerTraceNarrowRegression.veto_bb34_unsound_refinement_and_mismatch_rejected
#print axioms LeanSVM.Compiler.LowerTraceNarrowRegression.e2e_join_widened_validate_program_abi
