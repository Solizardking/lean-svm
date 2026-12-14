import LeanSVM.Compiler.LowerTrace
import LeanSVM.Verify.Hygiene

/-!
Kernel-verified positive and negative regressions for the `LimitMatcher` strict lowering rules:
1. Mixed `.erased` / `.ctorTag 0 []` fallible `Unit` helper via `VarRep.unitAny` (`Sig.anyUnit`)
2. Fact-aware `Bool` fallible helper (`Sig.boolOK` + `RegFact.isBit`) via
   `checkFallibleReturnWithFacts` and `checkFallibleReturnLiftFacts`
3. `LowerStructJoinReturn.unitJoinedArm?` + `checkUnitJoinedReturn` accepting `VarRep.unitAny`
4. Non-direct `.ret v` resume-body suspension in `suspendedLabels` + `checkFallibleCallLift`
5. Scratch-aware cursor ABI validation (`validateLowerProgramABICursorScratch`) with `rawStackAlloc`
-/

namespace LeanSVM.Compiler.LowerTraceLimitInsRegression

open LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerCertificate LeanSVM.Compiler.LowerABIEndToEnd
open LeanSVM.Compiler.LowerHelperABI

/-! ## 1. Mixed `.erased` / `.ctorTag 0 []` fallible `Unit` helper via `VarRep.unitAny` -/

private def mixUnitBody : MonoCode :=
  .cases 10 [(0, [], .letBind 11 (.ctor 0 [.erased, .erased]) (.ret 11))]
    (some (.letBind 12 (.ctor 0 []) (.letBind 13 (.ctor 0 [.var 12, .erased]) (.ret 13))))

private def mixUnitEntry : MonoCode :=
  .letBind 1 (.app `mixUnit [.var 0])
    (.cases 1 [(0, [2, 3], .letBind 4 (.atom (.lit (.uint64 0))) (.ret 4)), (1, [2, 3], .ret 2)]
      none)

private def mixUnitSrc : MonoProgram :=
  ⟨`entry, [⟨`entry, [0], mixUnitEntry⟩, ⟨`mixUnit, [10], mixUnitBody⟩]⟩

private def mixUnitHelper : Func :=
  { name := "mixUnit", labelPrefix := "mixUnit", isEntry := false, params := #[0, 1],
    blocks := #[⟨0, #[], #[], .brCmpImm .eq 0 0 1 #[] 2 #[]⟩,
      ⟨1, #[], #[.constImm 2 0, .store .b8 1 0 2, .constImm 3 0], .ret 3⟩,
      ⟨2, #[], #[.constImm 4 0, .store .b8 1 0 4, .constImm 5 0], .ret 5⟩] }

private def mixUnitIR : Program :=
  { entry := { name := "entry", params := #[0], stackAllocBytes := 16, blocks := #[
      ⟨0, #[], #[.stackAddr 1 (-16), .call (some 2) "mixUnit" #[0, 1]],
        .brCmpImm .eq 2 0 1 #[] 2 #[]⟩,
      ⟨1, #[], #[.constImm 4 0], .ret 4⟩, ⟨2, #[], #[.loadStack .b8 3 (-8)], .ret 3⟩] },
    helpers := #[mixUnitHelper], rodata := ByteArray.empty }

private def mixUnitCert (arm0Pay okPay : VarRep) : LowerCert :=
  let cont := match mixUnitEntry with | .letBind _ _ b => b | _ => .unreach
  ⟨#[⟨0, mixUnitEntry, ⟨none, 0, 0⟩, [(0, .reg 0)], [], some 0, .helperCall, [1, 6, 9],
       .direct none⟩,
     ⟨1, mixUnitBody, ⟨some "mixUnit", 0, 0⟩, [(10, .reg 0)], [], some 1, .control, [2, 4],
       .direct none⟩,
     ⟨2, .letBind 11 (.ctor 0 [.erased, .erased]) (.ret 11), ⟨some "mixUnit", 1, 0⟩,
       [(10, .reg 0)], [], some 1, .layout, [3], .direct none⟩,
     ⟨3, .ret 11, ⟨some "mixUnit", 1, 0⟩, [(11, .ctorTag 0 [arm0Pay, .erased])], [], some 1,
       .fallibleRet, List.range 12, .direct none⟩,
     ⟨4, .letBind 12 (.ctor 0 []) (.letBind 13 (.ctor 0 [.var 12, .erased]) (.ret 13)),
       ⟨some "mixUnit", 2, 0⟩, [(10, .reg 0)], [], some 1, .layout, [5], .direct none⟩,
     ⟨5, .letBind 13 (.ctor 0 [.var 12, .erased]) (.ret 13), ⟨some "mixUnit", 2, 0⟩,
       [(12, .ctorTag 0 [])], [], some 1, .layout, [11], .direct none⟩,
     ⟨6, cont, ⟨none, 1, 0⟩, [(1, .ctorTag 0 [okPay, .erased])], [], some 0, .control, [7],
       .direct none⟩,
     ⟨7, .letBind 4 (.atom (.lit (.uint64 0))) (.ret 4), ⟨none, 1, 0⟩,
       [(2, okPay), (3, .erased)], [], some 0, .val, [8], .direct none⟩,
     ⟨8, .ret 4, ⟨none, 1, 1⟩, [(4, .reg 4)], [], some 0, .ret, [], .direct none⟩,
     ⟨9, cont, ⟨none, 2, 1⟩, [(1, .ctorTag 1 [.reg 3, .erased])], [], some 0, .control, [10],
       .direct none⟩,
     ⟨10, .ret 2, ⟨none, 2, 1⟩, [(2, .reg 3), (3, .erased)], [], some 0, .ret, [], .direct none⟩,
     ⟨11, .ret 13, ⟨some "mixUnit", 2, 0⟩, [(13, .ctorTag 0 [.ctorTag 0 [], .erased])], [], some 1,
       .fallibleRet, List.range 12, .direct none⟩], 0, #[⟨`mixUnit, "mixUnit", 1⟩]⟩

theorem mixed_unit_fallible_accepts :
    validateLowerProgramABI mixUnitSrc [] mixUnitIR (mixUnitCert .erased .unitAny) = true := by
  decide +kernel

theorem mixed_unit_return_isolated :
    let rf := LowerRegFacts.computeRegFacts mixUnitIR
    let ctxOk : LowerCtx := ⟨mixUnitSrc, [], mixUnitIR, mixUnitCert .erased .unitAny⟩
    let ctxBad : LowerCtx := ⟨mixUnitSrc, [], mixUnitIR, mixUnitCert (.reg 0) .unitAny⟩
    let nOk := ctxOk.cert.nodes[3]'(by decide)
    let nBad := ctxBad.cert.nodes[3]'(by decide)
    checkFallibleReturnWithFacts (LowerRegFacts.atLoc mixUnitIR rf nOk.irLoc) ctxOk nOk = true ∧
      checkFallibleReturnWithFacts (LowerRegFacts.atLoc mixUnitIR rf nBad.irLoc) ctxBad nBad = false := by
  decide +kernel

theorem mixed_unit_fallible_strict_erased_rejects :
    validateLowerProgramABI mixUnitSrc [] mixUnitIR (mixUnitCert .erased .erased) = false := by
  decide +kernel

theorem mixed_unit_emitRaw_validates :
    (match LowerTrace.emitRaw `entry mixUnitIR mixUnitSrc [] with
      | .ok ev => validateLowerProgramABI mixUnitSrc [] mixUnitIR ev.lowerCert
      | .error _ => false) = true := by
  decide +kernel

/-! ## 2. Fact-aware `Bool` fallible helper (`Sig.boolOK` + `RegFact.isBit`) -/

private def boolFallEntry : MonoCode :=
  .letBind 1 (.app `boolFall [.var 0])
    (.cases 1
      [(0, [2, 3], .cases 2 [(0, [], .letBind 4 (.atom (.lit (.uint64 0))) (.ret 4)),
        (1, [], .letBind 4 (.atom (.lit (.uint64 1))) (.ret 4))] none),
       (1, [2, 3], .ret 2)] none)

private def boolFallBody : MonoCode :=
  .letBind 11 (.atom (.lit (.uint64 0)))
    (.letBind 12 (.app `UInt64.decEq [.var 10, .var 11])
      (.letBind 13 (.ctor 0 [.var 12, .erased]) (.ret 13)))

private def boolFallSrc : MonoProgram :=
  ⟨`entry, [⟨`entry, [0], boolFallEntry⟩, ⟨`boolFall, [10], boolFallBody⟩]⟩

private def boolFallHelper (retSrc : VReg) : Func :=
  { name := "boolFall", labelPrefix := "boolFall", isEntry := false, params := #[0, 1],
    blocks := #[⟨0, #[], #[.constImm 2 0, .cmp .eq 3 0 2,
      .store .b8 1 0 retSrc, .constImm 4 0], .ret 4⟩] }

private def boolFallIR (retSrc : VReg) : Program :=
  { entry := { name := "entry", params := #[0], stackAllocBytes := 16, blocks := #[
      ⟨0, #[], #[.stackAddr 1 (-16), .call (some 2) "boolFall" #[0, 1]],
        .brCmpImm .eq 2 0 1 #[] 2 #[]⟩,
      ⟨1, #[], #[.loadStack .b8 4 (-16)], .brCmpImm .eq 4 0 3 #[] 4 #[]⟩,
      ⟨2, #[], #[.loadStack .b8 3 (-8)], .ret 3⟩,
      ⟨3, #[], #[.constImm 5 0], .ret 5⟩, ⟨4, #[], #[.constImm 6 1], .ret 6⟩] },
    helpers := #[boolFallHelper retSrc], rodata := ByteArray.empty }

private def boolFallCert (retSrc : VReg) : LowerCert :=
  let cont := match boolFallEntry with | .letBind _ _ b => b | _ => .unreach
  ⟨#[⟨0, boolFallEntry, ⟨none, 0, 0⟩, [(0, .reg 0)], [], some 0, .helperCall, [1, 5, 11],
       .direct none⟩,
     ⟨1, boolFallBody, ⟨some "boolFall", 0, 0⟩, [(10, .reg 0)], [], some 1, .val, [2],
       .direct none⟩,
     ⟨2, .letBind 12 (.app `UInt64.decEq [.var 10, .var 11])
         (.letBind 13 (.ctor 0 [.var 12, .erased]) (.ret 13)),
       ⟨some "boolFall", 0, 1⟩, [(11, .reg 2), (10, .reg 0)], [], some 1, .scalar, [3],
       .direct none⟩,
     ⟨3, .letBind 13 (.ctor 0 [.var 12, .erased]) (.ret 13), ⟨some "boolFall", 0, 2⟩,
       [(12, .reg retSrc), (10, .reg 0)], [], some 1, .layout, [4], .direct none⟩,
     ⟨4, .ret 13, ⟨some "boolFall", 0, 2⟩, [(13, .ctorTag 0 [.reg retSrc, .erased])], [], some 1,
       .fallibleRet, List.range 13, .direct none⟩,
     ⟨5, cont, ⟨none, 1, 1⟩, [(1, .ctorTag 0 [.boolReg 4, .erased])], [], some 0, .control, [6],
       .direct none⟩,
     ⟨6, .cases 2 [(0, [], .letBind 4 (.atom (.lit (.uint64 0))) (.ret 4)),
         (1, [], .letBind 4 (.atom (.lit (.uint64 1))) (.ret 4))] none,
       ⟨none, 1, 1⟩, [(2, .boolReg 4), (3, .erased)], [], some 0, .control, [7, 9],
       .direct none⟩,
     ⟨7, .letBind 4 (.atom (.lit (.uint64 0))) (.ret 4), ⟨none, 3, 0⟩, [], [], some 0, .val, [8],
       .direct none⟩,
     ⟨8, .ret 4, ⟨none, 3, 1⟩, [(4, .reg 5)], [], some 0, .ret, [], .direct none⟩,
     ⟨9, .letBind 4 (.atom (.lit (.uint64 1))) (.ret 4), ⟨none, 4, 0⟩, [], [], some 0, .val, [10],
       .direct none⟩,
     ⟨10, .ret 4, ⟨none, 4, 1⟩, [(4, .reg 6)], [], some 0, .ret, [], .direct none⟩,
     ⟨11, cont, ⟨none, 2, 1⟩, [(1, .ctorTag 1 [.reg 3, .erased])], [], some 0, .control, [12],
       .direct none⟩,
     ⟨12, .ret 2, ⟨none, 2, 1⟩, [(2, .reg 3), (3, .erased)], [], some 0, .ret, [], .direct none⟩],
    0, #[⟨`boolFall, "boolFall", 1⟩]⟩

theorem bool_fallible_isBit_accepts :
    validateLowerProgramABI boolFallSrc [] (boolFallIR 3) (boolFallCert 3) = true := by
  decide +kernel

theorem bool_fallible_return_isolated :
    let ctxOk : LowerCtx := ⟨boolFallSrc, [], boolFallIR 3, boolFallCert 3⟩
    let ctxBad : LowerCtx := ⟨boolFallSrc, [], boolFallIR 0, boolFallCert 0⟩
    let nOk := ctxOk.cert.nodes[4]'(by decide)
    let nBad := ctxBad.cert.nodes[4]'(by decide)
    checkFallibleReturnWithFacts
        (LowerRegFacts.atLoc (boolFallIR 3) (LowerRegFacts.computeRegFacts (boolFallIR 3)) nOk.irLoc)
        ctxOk nOk = true ∧
      checkFallibleReturnWithFacts
        (LowerRegFacts.atLoc (boolFallIR 0) (LowerRegFacts.computeRegFacts (boolFallIR 0)) nBad.irLoc)
        ctxBad nBad = false := by
  decide +kernel

private def boolCtorSrc : MonoProgram :=
  ⟨`entry, [⟨`entry, [0], boolFallEntry⟩, ⟨`boolFall, [10],
    .letBind 12 (.ctor 0 []) (.letBind 13 (.ctor 0 [.var 12, .erased]) (.ret 13))⟩]⟩

private def boolCtorIR : Program :=
  { boolFallIR 3 with helpers := #[{ boolFallHelper 3 with
      blocks := #[⟨0, #[], #[.constImm 3 0, .store .b8 1 0 3, .constImm 4 0], .ret 4⟩] }] }

theorem bool_fallible_emitRaw_infers_boolReg :
    (match LowerTrace.emitRaw `entry boolCtorIR boolCtorSrc [] with
      | .ok ev =>
        validateLowerProgramABI boolCtorSrc [] boolCtorIR ev.lowerCert &&
          ev.lowerCert.nodes.toList.any fun n =>
            n.irLoc.helperLabel?.isNone &&
              n.varMap.lookup? 1 == some (.ctorTag 0 [.boolReg 4, .erased])
      | .error _ => false) = true := by
  decide +kernel

/-! ## 3. `unitJoinedArm?` + `checkUnitJoinedReturn` with `VarRep.unitAny` -/

private def unitJoinProg : Program :=
  { entry := { name := "entry", params := #[0], blocks := #[
      ⟨0, #[], #[.constImm 2 0, .constImm 3 0], .jmp 1 #[3, 2]⟩,
      ⟨1, #[4, 5], #[], .ret 4⟩] }, rodata := ByteArray.empty }

private def unitJoinNode0 (pay : VarRep) : LowerNode :=
  ⟨0, .ret 1, ⟨none, 0, 0⟩, [(1, .ctorTag 0 [pay, .erased])], [], some 0, .inline, [1],
    .direct (some (1, 9))⟩

private def unitJoinCtx (pay : VarRep) : LowerCtx :=
  let n1 : LowerNode :=
    ⟨1, .ret 9, ⟨none, 1, 0⟩, [(9, .joinedStruct 4 .unitAny 5)], [], some 0, .ret, [],
      .direct none⟩
  ⟨⟨`entry, [⟨`entry, [0], .ret 1⟩]⟩, [], unitJoinProg, ⟨#[unitJoinNode0 pay, n1], 0, #[]⟩⟩

theorem unit_joined_unitAny_accepts :
    LowerStructJoinReturn.checkUnitJoinedReturn (unitJoinCtx .unitAny)
      (unitJoinNode0 .unitAny) = true := by
  decide +kernel

theorem unit_joined_scalar_rejects :
    LowerStructJoinReturn.checkUnitJoinedReturn (unitJoinCtx (.reg 0))
      (unitJoinNode0 (.reg 0)) = false := by
  decide +kernel

/-! ## 4. Non-direct `.ret v` resume-body suspension in `suspendedLabels` -/

private def suspRetEntry : MonoCode :=
  .letBind 1 (.app `mixUnit [.var 0]) (.ret 1)

private def suspRetIR : Program :=
  { mixUnitIR with entry := { mixUnitIR.entry with
      blocks := mixUnitIR.entry.blocks.push ⟨3, #[], #[.constImm 4 0], .ret 4⟩ } }

private def suspRetCtx (withConflict : Bool) : LowerCtx :=
  let baseNodes := (mixUnitCert .erased .unitAny).nodes
  let n0 : LowerNode :=
    ⟨0, suspRetEntry, ⟨none, 0, 0⟩, [(0, .reg 0)], [], some 0, .helperCall, [1, 6, 9],
      .direct none⟩
  let n6 : LowerNode :=
    ⟨6, .ret 1, ⟨none, 1, 0⟩, [(1, .ctorTag 0 [.unitAny, .erased])], [], some 0, .control, [7],
      .direct none⟩
  let n9 : LowerNode :=
    ⟨9, .ret 1, ⟨none, 2, 1⟩, [(1, .ctorTag 1 [.reg 3, .erased])], [], some 0, .control, [10],
      .direct none⟩
  let patched := ((baseNodes.set! 0 n0).set! 6 n6).set! 9 n9
  let conflict : LowerNode :=
    ⟨12, .ret 1, ⟨none, 1, 0⟩, [], [], some 0, .inline, [], .direct (some (1, 7))⟩
  let nodes := if withConflict then patched.push conflict else patched
  let src : MonoProgram := ⟨`entry, [⟨`entry, [0], suspRetEntry⟩, ⟨`mixUnit, [10], mixUnitBody⟩]⟩
  ⟨src, [], suspRetIR, ⟨nodes, 0, #[⟨`mixUnit, "mixUnit", 1⟩]⟩⟩

theorem suspended_nonDirect_ret_body_marks_label :
    let ctxClean := suspRetCtx false
    let ctxSusp := suspRetCtx true
    suspendedLabel ctxSusp (some "mixUnit") = true ∧
      suspendedLabel ctxClean (some "mixUnit") = false ∧
      (match ctxSusp.cert.nodes[0]? with
        | some n0 => checkFallibleCallLift ctxSusp n0
        | none => false) = true ∧
      (match ctxClean.cert.nodes[0]? with
        | some n0 => checkFallibleCallLift ctxClean n0
        | none => false) = false := by
  decide +kernel

/-! ## 5. Scratch-aware cursor ABI validation (`validateLowerProgramABICursorScratch`) -/

private def cursorScratchEntry : MonoCode :=
  .letBind 1 (.app `LeanSVM.rawStackAlloc [.lit (.uint64 8), .erased])
    (.letBind 2 (.app `mixUnit [.var 0])
      (.cases 2 [(0, [3, 4], .letBind 5 (.atom (.lit (.uint64 0))) (.ret 5)), (1, [3, 4], .ret 3)]
        none))

private def cursorScratchSrc : MonoProgram :=
  ⟨`entry, [⟨`entry, [0], cursorScratchEntry⟩, ⟨`mixUnit, [10], mixUnitBody⟩]⟩

private def cursorScratchIR (allocOff : Int16) : Program :=
  { entry := { name := "entry", params := #[0], stackAllocBytes := 24, blocks := #[
      ⟨0, #[], #[.stackAddr 6 allocOff, .stackAddr 1 (-24), .call (some 2) "mixUnit" #[0, 1]],
        .brCmpImm .eq 2 0 1 #[] 2 #[]⟩,
      ⟨1, #[], #[.constImm 4 0], .ret 4⟩, ⟨2, #[], #[.loadStack .b8 3 (-16)], .ret 3⟩] },
    helpers := #[mixUnitHelper], rodata := ByteArray.empty }

private def cursorScratchCert : LowerCert :=
  let afterAlloc := match cursorScratchEntry with | .letBind _ _ b => b | _ => .unreach
  let cont := match afterAlloc with | .letBind _ _ b => b | _ => .unreach
  ⟨#[⟨0, cursorScratchEntry, ⟨none, 0, 0⟩, [(0, .reg 0)], [], some 0, .mem, [1], .direct none⟩,
     ⟨1, afterAlloc, ⟨none, 0, 1⟩, [(1, .ctorTag 0 [.reg 6, .erased]), (0, .reg 0)], [], some 0,
       .helperCall, [2, 7, 10], .direct none⟩,
     ⟨2, mixUnitBody, ⟨some "mixUnit", 0, 0⟩, [(10, .reg 0)], [], some 1, .control, [3, 5],
       .direct none⟩,
     ⟨3, .letBind 11 (.ctor 0 [.erased, .erased]) (.ret 11), ⟨some "mixUnit", 1, 0⟩,
       [(10, .reg 0)], [], some 1, .layout, [4], .direct none⟩,
     ⟨4, .ret 11, ⟨some "mixUnit", 1, 0⟩, [(11, .ctorTag 0 [.erased, .erased])], [], some 1,
       .fallibleRet, List.range 13, .direct none⟩,
     ⟨5, .letBind 12 (.ctor 0 []) (.letBind 13 (.ctor 0 [.var 12, .erased]) (.ret 13)),
       ⟨some "mixUnit", 2, 0⟩, [(10, .reg 0)], [], some 1, .layout, [6], .direct none⟩,
     ⟨6, .letBind 13 (.ctor 0 [.var 12, .erased]) (.ret 13), ⟨some "mixUnit", 2, 0⟩,
       [(12, .ctorTag 0 [])], [], some 1, .layout, [12], .direct none⟩,
     ⟨7, cont, ⟨none, 1, 0⟩, [(2, .ctorTag 0 [.unitAny, .erased])], [], some 0, .control, [8],
       .direct none⟩,
     ⟨8, .letBind 5 (.atom (.lit (.uint64 0))) (.ret 5), ⟨none, 1, 0⟩,
       [(3, .unitAny), (4, .erased)], [], some 0, .val, [9], .direct none⟩,
     ⟨9, .ret 5, ⟨none, 1, 1⟩, [(5, .reg 4)], [], some 0, .ret, [], .direct none⟩,
     ⟨10, cont, ⟨none, 2, 1⟩, [(2, .ctorTag 1 [.reg 3, .erased])], [], some 0, .control, [11],
       .direct none⟩,
     ⟨11, .ret 3, ⟨none, 2, 1⟩, [(3, .reg 3), (4, .erased)], [], some 0, .ret, [], .direct none⟩,
     ⟨12, .ret 13, ⟨some "mixUnit", 2, 0⟩, [(13, .ctorTag 0 [.ctorTag 0 [], .erased])], [], some 1,
       .fallibleRet, List.range 13, .direct none⟩], 0, #[⟨`mixUnit, "mixUnit", 2⟩]⟩

theorem cursor_scratch_abi_accepts :
    validateLowerProgramABICursorScratch cursorScratchSrc []
      (cursorScratchIR (-8)) cursorScratchCert = true := by
  decide +kernel

theorem cursor_scratch_abi_exactHost_rejects :
    validateLowerProgramABI cursorScratchSrc []
      (cursorScratchIR (-8)) cursorScratchCert = false := by
  decide +kernel

theorem cursor_scratch_abi_bad_offset_rejects :
    validateLowerProgramABICursorScratch cursorScratchSrc []
      (cursorScratchIR 8) cursorScratchCert = false := by
  decide +kernel

end LeanSVM.Compiler.LowerTraceLimitInsRegression

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerTraceLimitInsRegression."

#print axioms LeanSVM.Compiler.LowerTraceLimitInsRegression.mixed_unit_fallible_accepts
#print axioms LeanSVM.Compiler.LowerTraceLimitInsRegression.bool_fallible_isBit_accepts
#print axioms LeanSVM.Compiler.LowerTraceLimitInsRegression.unit_joined_unitAny_accepts
#print axioms LeanSVM.Compiler.LowerTraceLimitInsRegression.suspended_nonDirect_ret_body_marks_label
#print axioms LeanSVM.Compiler.LowerTraceLimitInsRegression.cursor_scratch_abi_accepts
