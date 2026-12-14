import LeanSVM.Compiler.LowerABIEndToEnd
import LeanSVM.Verify.Hygiene

/-!
Kernel-verified positive and negative regression suite for the new lowering-certificate rules
enabling strict certification of `Percolator.Matcher.entrypoint`.
-/

namespace LeanSVM.Compiler.LowerTraceMatcherRegression

open LeanSVM LeanSVM.SBPF LeanSVM.Compiler
open LowerSource LowerSemantics LowerObservation LowerCertificate
open LowerHelperABI LowerHelperABI.Examples LowerABIEndToEnd

/-! ## 1. Flattened struct arguments and `rebindFlat` -/

theorem flat_struct_args_accepted :
    LowerHelpers.Support.argumentReps
      [(1, .ctorTag 0 [.reg 10, .reg 11, .erased])] [.var 1] [10, 11] =
        some [.ctorTag 0 [.reg 10, .reg 11, .erased]] ∧
    LowerHelpers.Support.rebindFlat (.ctorTag 0 [.reg 10, .reg 11, .erased]) [20, 21] =
      some (.ctorTag 0 [.reg 20, .reg 21, .erased], []) := by
  decide +kernel

theorem flat_struct_args_rejected :
    LowerHelpers.Support.argumentReps
      [(1, .ctorTag 0 [.reg 10, .reg 11, .erased])] [.var 1] [10, 99] = none ∧
    LowerHelpers.Support.rebindFlat (.ctorTag 0 [.reg 10, .reg 11, .erased]) [20] = none := by
  decide +kernel

/-! ## 2. Fact-aware non-zero error return (`checkReturnFacts`) -/

private def errRetProg : Program :=
  { entry := { name := "e", params := #[0], blocks := #[⟨0, #[], #[], .ret 1⟩] }
    helpers := #[], rodata := ByteArray.empty }

private def errRetNode : LowerNode :=
  ⟨0, .ret 2, ⟨none, 0, 0⟩, [(2, .ctorTag 1 [.reg 1, .erased])], [], some 0, .ret, [], .direct none⟩

private def errRetCtx : LowerCtx :=
  ⟨⟨`e, [⟨`e, [0], .ret 2⟩]⟩, [], errRetProg, ⟨#[errRetNode], 0, #[]⟩⟩

theorem return_facts_nonzero_accepted :
    LowerReturn.checkReturnFacts [.eqImm 1 7] errRetCtx errRetNode = true := by
  decide +kernel

theorem return_facts_zero_rejected :
    LowerReturn.checkReturnFacts [.eqImm 1 0] errRetCtx errRetNode = false ∧
    LowerReturn.checkReturnFacts [] errRetCtx errRetNode = false := by
  decide +kernel

/-! ## 3. Unit-joined return (`VarRep.unitAny`) and flat-join return -/

private def unitJoinProg (tagConst : UInt64) : Program :=
  { entry :=
      { name := "e", params := #[0]
        blocks := #[
          ⟨0, #[], #[.constImm 2 0, .constImm 3 tagConst], .jmp 1 #[3, 2]⟩,
          ⟨1, #[4, 5], #[], .brCmpImm .eq 4 0 2 #[] 3 #[]⟩,
          ⟨2, #[], #[.constImm 6 0], .ret 6⟩,
          ⟨3, #[], #[], .ret 5⟩] }
    helpers := #[], rodata := ByteArray.empty }

private def unitJoinN0 (pay : VarRep) : LowerNode :=
  ⟨0, .ret 1, ⟨none, 0, 0⟩, [(1, .ctorTag 0 [pay, .erased])], [],
    some 0, .inline, [1], .direct (some (1, 9))⟩

private def unitJoinCtx (pay : VarRep) (tagConst : UInt64) : LowerCtx :=
  let src : MonoProgram := ⟨`e, [⟨`e, [0], .ret 1⟩]⟩
  let n1 : LowerNode :=
    ⟨1, .ret 9, ⟨none, 1, 0⟩, [(9, .joinedStruct 4 .unitAny 5)], [],
      some 0, .ret, [], .direct none⟩
  ⟨src, [], unitJoinProg tagConst, ⟨#[unitJoinN0 pay, n1], 0, #[]⟩⟩

theorem unit_joined_any_accepted :
    LowerStructJoinReturn.checkUnitJoinedReturn (unitJoinCtx .erased 0) (unitJoinN0 .erased) = true ∧
    LowerStructJoinReturn.checkUnitJoinedReturn (unitJoinCtx (.ctorTag 0 []) 0)
      (unitJoinN0 (.ctorTag 0 [])) = true := by
  decide +kernel

theorem unit_joined_bad_tag_rejected :
    LowerStructJoinReturn.checkUnitJoinedReturn (unitJoinCtx .erased 1) (unitJoinN0 .erased) = false := by
  decide +kernel

private def flatJoinProg (argCount : Nat) : Program :=
  let args := if argCount == 2 then #[1, 2] else #[1]
  { entry :=
      { name := "e", params := #[0]
        blocks := #[
          ⟨0, #[], #[], .jmp 1 args⟩,
          ⟨1, #[3, 4], #[], .ret 3⟩] }
    helpers := #[], rodata := ByteArray.empty }

private def flatJoinN0 : LowerNode :=
  ⟨0, .ret 7, ⟨none, 0, 0⟩, [(7, .ctorTag 0 [.reg 1, .reg 2])], [],
    some 0, .inline, [1], .direct (some (1, 8))⟩

private def flatJoinCtx (argCount : Nat) : LowerCtx :=
  let src : MonoProgram := ⟨`e, [⟨`e, [0], .ret 7⟩]⟩
  let n1 : LowerNode :=
    ⟨1, .ret 8, ⟨none, 1, 0⟩, [(8, .ctorTag 0 [.reg 3, .reg 4])], [],
      some 0, .ret, [], .direct none⟩
  ⟨src, [], flatJoinProg argCount, ⟨#[flatJoinN0, n1], 0, #[]⟩⟩

theorem flat_join_return_accepted_and_rejected :
    LowerStructJoinReturn.checkFlatJoinReturn (flatJoinCtx 2) flatJoinN0 = true ∧
    LowerStructJoinReturn.checkFlatJoinReturn (flatJoinCtx 1) flatJoinN0 = false := by
  decide +kernel

/-! ## 4. Scoped join-point capture preservation (`jpMapSavedTo`) -/

private def jpSaveProg (clobber : Bool) : Program :=
  let stmts := if clobber then #[Stmt.constImm 2 99] else #[Stmt.constImm 3 99]
  { entry :=
      { name := "e", params := #[0]
        blocks := #[
          ⟨0, #[], stmts, .jmp 1 #[]⟩,
          ⟨1, #[], #[], .ret 0⟩,
          ⟨2, #[], #[], .ret 2⟩] }
    helpers := #[], rodata := ByteArray.empty }

private def jpSaveN0 : LowerNode :=
  ⟨0, .ret 0, ⟨none, 0, 0⟩, [(1, .reg 2)], [(5, 2)], some 0, .val, [1], .direct none⟩

private def jpSaveN1 : LowerNode :=
  ⟨1, .ret 0, ⟨none, 1, 0⟩, [(1, .reg 2)], [(5, 2)], some 0, .ret, [], .direct none⟩

private def jpSaveCtx (clobber : Bool) : LowerCtx :=
  let src : MonoProgram := ⟨`e, [⟨`e, [0], .ret 0⟩]⟩
  let n2 : LowerNode := ⟨2, .ret 1, ⟨none, 2, 0⟩, [(1, .reg 2)], [], some 0, .ret, [], .direct none⟩
  ⟨src, [], jpSaveProg clobber, ⟨#[jpSaveN0, jpSaveN1, n2], 0, #[]⟩⟩

theorem jp_map_saved_accepted_and_rejected :
    jpMapSavedTo (jpSaveCtx false) jpSaveN0 jpSaveN1 [(5, 2)] = true ∧
    jpMapSavedTo (jpSaveCtx true) jpSaveN0 jpSaveN1 [(5, 2)] = false := by
  decide +kernel

/-! ## 5. Entry-only zero-init prefix exemption (`dropEntryZeroPrefix`) -/

private def zeroPrefixFunc (loopToBb0 : Bool) : Func :=
  let term0 := if loopToBb0 then Term.jmp 0 #[] else Term.ret 1
  { name := "f", params := #[0], stackAllocBytes := 16
    blocks := #[⟨0, #[], #[.storeStackImm .b8 (-8) 0, .stackAddr 1 (-8)], term0⟩] }

private def zeroPrefixProg (loopToBb0 : Bool) : Program :=
  { entry := zeroPrefixFunc loopToBb0, helpers := #[], rodata := ByteArray.empty }

private def zeroPrefixSite : LowerStackAlloc.Site := ⟨8, -8, 1, [], []⟩

theorem entry_zero_prefix_exempt_and_loop_preserved :
    LowerStackAlloc.irReservationsProg (zeroPrefixProg false) (zeroPrefixFunc false) zeroPrefixSite = [] ∧
    LowerStackAlloc.irReservationsProg (zeroPrefixProg true) (zeroPrefixFunc true) zeroPrefixSite = [-8] := by
  decide +kernel

/-! ## 6. Unit-ctor fallible helper (`Sig.unitCtor = true`) -/

private def unitCtorBody : MonoCode :=
  .letBind 11 (.ctor 0 []) (.letBind 12 (.ctor 0 [.var 11, .erased]) (.ret 12))

private def unitCtorSrc : MonoProgram :=
  ⟨`entry, [⟨`entry, [0], fallEntry⟩, ⟨`fall, [10], unitCtorBody⟩]⟩

private def unitCtorCtx (okPayload : VarRep) : LowerCtx :=
  let c0 : LowerNode := { callN with succs := [1, 4, 5] }
  let c1 : LowerNode := ⟨1, unitCtorBody, ⟨some "fall", 0, 0⟩, [(10, .reg 0)], [],
    some 1, .layout, [2], .direct none⟩
  let c2 : LowerNode := ⟨2, .letBind 12 (.ctor 0 [.var 11, .erased]) (.ret 12),
    ⟨some "fall", 0, 0⟩, [(11, .ctorTag 0 [])], [], some 1, .layout, [3], .direct none⟩
  let c3 : LowerNode := ⟨3, .ret 12, ⟨some "fall", 0, 0⟩,
    [(12, .ctorTag 0 [.ctorTag 0 [], .erased])], [], some 1, .fallibleRet, List.range 6, .direct none⟩
  let c4 : LowerNode := ⟨4, .ret 1, ⟨none, 1, 0⟩,
    [(1, .ctorTag 0 [okPayload, .erased])], [], some 0, .ret, [], .direct none⟩
  let c5 : LowerNode := { errN with id := 5 }
  { unitCtx with source := unitCtorSrc, cert := ⟨#[c0, c1, c2, c3, c4, c5], 0, #[⟨`fall, "fall", 1⟩]⟩ }

theorem unit_ctor_fallible_accepted_and_mismatch_rejected :
    validateLowerProgramABI unitCtorSrc [] unitCtx.target (unitCtorCtx (.ctorTag 0 [])).cert = true ∧
    validateLowerProgramABI unitCtorSrc [] unitCtx.target (unitCtorCtx .erased).cert = false := by
  decide +kernel

/-! ## 7. Suspended fallible call and return lift (`checkFallibleCallLift`, `checkFallibleReturnLift`) -/

private def suspFallSrc : MonoProgram :=
  ⟨`entry, [
    ⟨`entry, [0], .letBind 1 (.app `wrap [.var 0]) (.ret 1)⟩,
    ⟨`wrap, [2], .letBind 3 (.app `fall [.var 2]) (.ret 3)⟩,
    ⟨`fall, [10], fallBody 0⟩]⟩

private def suspFallIR : Program :=
  { entry :=
      { name := "entry", params := #[0], stackAllocBytes := 16
        blocks := #[
          ⟨0, #[], #[.stackAddr 1 (-16), .call (some 2) "fall" #[0, 1]], .brCmpImm .eq 2 0 1 #[] 2 #[]⟩,
          ⟨1, #[], #[.loadStack .b8 4 (-16)], .jmp 3 #[4]⟩,
          ⟨2, #[], #[.loadStack .b8 3 (-8)], .jmp 4 #[3]⟩,
          ⟨3, #[5], #[.constImm 6 0], .ret 6⟩,
          ⟨4, #[7], #[], .ret 7⟩] }
    helpers := #[fallHelper 0], rodata := ByteArray.empty }

private def suspFallN1 : LowerNode :=
  ⟨1, .letBind 3 (.app `fall [.var 2]) (.ret 3), ⟨none, 0, 0⟩,
    [(2, .reg 0)], [], some 0, .helperCall, [2, 4, 5], .direct (some (6, 1))⟩

private def suspFallN3 : LowerNode :=
  ⟨3, .ret 11, ⟨some "fall", 0, 0⟩,
    [(11, .ctorTag 0 [.reg 0, .erased])], [], some 1, .fallibleRet, List.range 7, .direct none⟩

private def suspFallCtx (badOkKont : Bool) : LowerCtx :=
  let kSite : KontMode := .direct (some (6, 1))
  let okKont : KontMode := if badOkKont then .direct none else kSite
  let n0 : LowerNode := ⟨0, .letBind 1 (.app `wrap [.var 0]) (.ret 1), ⟨none, 0, 0⟩,
    [(0, .reg 0)], [], some 0, .inline, [1], .direct none⟩
  let n2 : LowerNode := ⟨2, fallBody 0, ⟨some "fall", 0, 0⟩,
    [(10, .reg 0)], [], some 1, .layout, [3], .direct none⟩
  let n4 : LowerNode := ⟨4, .ret 3, ⟨none, 1, 1⟩,
    [(3, .ctorTag 0 [.reg 4, .erased])], [], some 0, .inline, [6], okKont⟩
  let n5 : LowerNode := ⟨5, .ret 3, ⟨none, 2, 1⟩,
    [(3, .ctorTag 1 [.reg 3, .erased])], [], some 0, .inline, [6], kSite⟩
  let n6 : LowerNode := ⟨6, .ret 1, ⟨none, 3, 0⟩,
    [(1, .ctorTag 0 [.reg 5, .erased])], [], some 0, .ret, [], .direct none⟩
  ⟨suspFallSrc, [], suspFallIR, ⟨#[n0, suspFallN1, n2, suspFallN3, n4, n5, n6], 0, #[⟨`fall, "fall", 2⟩]⟩⟩

theorem suspended_fallible_call_and_ret_accepted :
    suspendedLabel (suspFallCtx false) (some "fall") = true ∧
    checkFallibleCallLift (suspFallCtx false) suspFallN1 = true ∧
    checkFallibleReturnLift (suspFallCtx false) suspFallN3 = true := by
  decide +kernel

theorem suspended_fallible_mismatched_kont_rejected :
    checkFallibleCallLift (suspFallCtx true) suspFallN1 = false := by
  decide +kernel

/-! ## 8. ABI + `rawStackAlloc` cursor-scratch validator (`validateLowerProgramABICursorScratch`) -/

private def allocABISrc : MonoProgram :=
  ⟨`entry, [⟨`entry, [0],
    .letBind 1 (.atom (.lit (.uint64 8)))
      (.letBind 2 (.app `LeanSVM.rawStackAlloc [.var 1, .erased]) (.ret 2))⟩]⟩

private def allocABIIR (off : Int16) : Program :=
  { entry :=
      { name := "entry", params := #[0], stackAllocBytes := 8
        blocks := #[⟨0, #[], #[.constImm 1 8, .stackAddr 2 off, .constImm 3 0], .ret 3⟩] }
    helpers := #[], rodata := ByteArray.empty }

private def allocABICert : LowerCert :=
  ⟨#[⟨0, .letBind 1 (.atom (.lit (.uint64 8)))
        (.letBind 2 (.app `LeanSVM.rawStackAlloc [.var 1, .erased]) (.ret 2)),
      ⟨none, 0, 0⟩, [(0, .reg 0)], [], some 0, .val, [1], .direct none⟩,
    ⟨1, .letBind 2 (.app `LeanSVM.rawStackAlloc [.var 1, .erased]) (.ret 2),
      ⟨none, 0, 1⟩, [(1, .reg 1)], [], some 0, .mem, [2], .direct none⟩,
    ⟨2, .ret 2, ⟨none, 0, 2⟩,
      [(2, .ctorTag 0 [.reg 2, .erased])], [], some 0, .ret, [], .direct none⟩], 0, #[]⟩

theorem alloc_cursor_abi_accepted_and_bad_offset_rejected :
    validateLowerProgramABICursorScratch allocABISrc [] (allocABIIR (-8)) allocABICert = true ∧
    validateLowerProgramABI allocABISrc [] (allocABIIR (-8)) allocABICert .exactHost = false ∧
    validateLowerProgramABICursorScratch allocABISrc [] (allocABIIR (-16)) allocABICert = false := by
  decide +kernel

end LeanSVM.Compiler.LowerTraceMatcherRegression

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerTraceMatcherRegression."

#print axioms LeanSVM.Compiler.LowerTraceMatcherRegression.flat_struct_args_accepted
#print axioms LeanSVM.Compiler.LowerTraceMatcherRegression.return_facts_nonzero_accepted
#print axioms LeanSVM.Compiler.LowerTraceMatcherRegression.unit_joined_any_accepted
#print axioms LeanSVM.Compiler.LowerTraceMatcherRegression.jp_map_saved_accepted_and_rejected
#print axioms LeanSVM.Compiler.LowerTraceMatcherRegression.entry_zero_prefix_exempt_and_loop_preserved
#print axioms LeanSVM.Compiler.LowerTraceMatcherRegression.unit_ctor_fallible_accepted_and_mismatch_rejected
#print axioms LeanSVM.Compiler.LowerTraceMatcherRegression.suspended_fallible_call_and_ret_accepted
#print axioms LeanSVM.Compiler.LowerTraceMatcherRegression.alloc_cursor_abi_accepted_and_bad_offset_rejected
#print axioms LeanSVM.Compiler.LowerABIEndToEnd.validateLowerProgramABICursorScratch_sound_at
#print axioms LeanSVM.Compiler.LowerABIEndToEnd.checkFallibleCallLift_sound
#print axioms LeanSVM.Compiler.LowerABIEndToEnd.checkFallibleReturnLift_sound
#print axioms LeanSVM.Compiler.LowerABIEndToEnd.checkSuspendedArgPackScalar_sound
