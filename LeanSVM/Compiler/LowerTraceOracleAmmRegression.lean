import LeanSVM.Compiler.LowerTrace
import LeanSVM.Verify.Hygiene

/-!
Kernel-verified regression suite for the sound rules enabling strict certification of
`Percolator.OracleAmmMatcher.entrypoint` (Ref #69, #70):
1. `LowerCursorHeader.checkLoopScalarJoinReturn` (loop-exit scalar return join)
2. `LowerRegFacts` implication-aware mask join, ABI arg-pack `packMask`, and P2 #1 `candidateAllocSizes`
3. `LowerInline.mkSavedToCache` / `SavedToCache.check` equivalence with `savedTo`
4. `LowerABIFrames.scalarizedOkUnitAnyLabel` + `LowerABIInline.checkScalarizedOkReturn` (mixed unit/erased)
5. `LowerHelperABI.Sig.unitAny` + `LowerHelperABI.checkUnitReturn` (mixed unit/erased fallible helper)
6. `LowerABIFrames.suspendedLabels` (non-direct continuation body syntax collision)
7. `LowerCursorDisplaced.checkSha256ABI` (3-arg `sol_sha256` under cursor-scratch)
-/

namespace LeanSVM.Compiler.LowerTraceOracleAmmRegression

open LeanSVM LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerCertificate LeanSVM.Compiler.LowerRegFacts
open LeanSVM.Compiler.LowerABIEndToEnd LeanSVM.Compiler.LowerHelperABI

/-! ## 1. Loop-exit scalar return join (`LowerCursorHeader.checkLoopScalarJoinReturn`) -/

private def loopJoinProg (badTerm : Bool) : Program :=
  { entry :=
      { name := "e", params := #[0], isEntry := true
        blocks := #[
          ⟨0, #[], #[], if badTerm then .ret 0 else .jmp 1 #[0]⟩,
          ⟨1, #[2], #[], .ret 2⟩] }
    helpers := #[], rodata := ByteArray.empty }

private def loopJoinNode (kont : KontMode) : LowerNode :=
  ⟨0, .ret 1, ⟨none, 0, 0⟩, [(1, .reg 0)], [], some 0, .inline, [0, 1], kont⟩

private def loopJoinCtx (badTerm : Bool) (kont : KontMode) : LowerCtx :=
  let src : MonoProgram := ⟨`e, [⟨`e, [0], .ret 1⟩]⟩
  let n1 : LowerNode := ⟨1, .ret 9, ⟨none, 1, 0⟩, [(9, .reg 2)], [], some 0, .ret, [], .direct none⟩
  ⟨src, [], loopJoinProg badTerm, ⟨#[loopJoinNode kont, n1], 0, #[]⟩⟩

theorem loopScalarJoin_accepted :
    LowerCursorHeader.checkLoopScalarJoinReturn
      (loopJoinCtx false (.loop (some (1, 9)) [1]))
      (loopJoinNode (.loop (some (1, 9)) [1])) = true := by
  decide +kernel

theorem loopScalarJoin_rejected :
    LowerCursorHeader.checkLoopScalarJoinReturn
      (loopJoinCtx true (.loop (some (1, 9)) [1]))
      (loopJoinNode (.loop (some (1, 9)) [1])) = false ∧
    LowerCursorHeader.checkLoopScalarJoinReturn
      (loopJoinCtx false (.direct (some (1, 9))))
      (loopJoinNode (.direct (some (1, 9)))) = false := by
  decide +kernel

/-! ## 2. `LowerRegFacts` implication mask join, ABI `packMask`, and P2 #1 `candidateAllocSizes` -/

private def maskJoinProg (unmasked : Bool) : Program :=
  { entry :=
      { name := "e", params := #[0], isEntry := true
        blocks := #[
          ⟨0, #[], #[], .brCmpImm .eq 0 0 1 #[] 2 #[]⟩,
          ⟨1, #[], #[.constImm 1 (if unmasked then 300 else 0)], .jmp 3 #[1]⟩,
          ⟨2, #[], #[.load .b1 2 0 0], .jmp 3 #[2]⟩,
          ⟨3, #[3], #[], .ret 3⟩] }
    helpers := #[], rodata := ByteArray.empty }

theorem regFacts_maskJoin_implication :
    let rfOk := computeRegFacts (maskJoinProg false)
    let rfBad := computeRegFacts (maskJoinProg true)
    (atLoc (maskJoinProg false) rfOk ⟨none, 3, 0⟩).contains (.masked 3 0xff) = true ∧
      checkRegFacts (maskJoinProg false) rfOk = true ∧
      (atLoc (maskJoinProg true) rfBad ⟨none, 3, 0⟩).contains (.masked 3 0xff) = false := by
  decide +kernel

private def packMaskProg (clobber : Bool) : Program :=
  let callee : Func :=
    { name := "h", labelPrefix := "h", isEntry := false, params := #[0, 1]
      blocks := #[⟨0, #[], #[.load .b8 2 1 0], .ret 2⟩] }
  let callerStmts : Array Stmt :=
    if clobber then
      #[.load .b1 1 0 0, .stackAddr 2 (-16), .storeStack .b8 (-16) 1,
        .storeStack .b8 (-16) 0, .call (some 3) "h" #[0, 2]]
    else
      #[.load .b1 1 0 0, .stackAddr 2 (-16), .storeStack .b8 (-16) 1,
        .call (some 3) "h" #[0, 2]]
  { entry :=
      { name := "e", params := #[0], isEntry := true, stackAllocBytes := 16
        blocks := #[⟨0, #[], callerStmts, .ret 3⟩] }
    helpers := #[callee], rodata := ByteArray.empty }

theorem regFacts_packMask_checked :
    let rfOk := computeRegFacts (packMaskProg false)
    let rfBad := computeRegFacts (packMaskProg true)
    (atLoc (packMaskProg false) rfOk ⟨some "h", 0, 1⟩).contains (.masked 2 0xff) = true ∧
      checkRegFacts (packMaskProg false) rfOk = true ∧
      (atLoc (packMaskProg true) rfBad ⟨some "h", 0, 1⟩).contains (.masked 2 0xff) = false := by
  decide +kernel

/-- Astra P2 #1 regression: an unrelated call that does NOT pass `dst` as an argument must
    not suppress `candidateAllocSizes` from retaining `constImm 40` at the `stackAddr`. -/
private def unrelatedCallAllocProg : Program :=
  let noop : Func :=
    { name := "noop", labelPrefix := "noop", isEntry := false, params := #[0]
      blocks := #[⟨0, #[], #[], .ret 0⟩] }
  let pad (bid : Nat) : Block := ⟨bid, #[], #[], .ret 0⟩
  { entry :=
      { name := "e", params := #[0], isEntry := true, stackAllocBytes := 40
        blocks := #[
          ⟨0, #[], #[.constImm 1 40], .jmp 1 #[]⟩,
          ⟨1, #[], #[.stackAddr 2 (-40), .call (some 3) "noop" #[0]], .ret 3⟩,
          pad 2, pad 3, pad 4, pad 5, pad 6, pad 7, pad 8] }
    helpers := #[noop], rodata := ByteArray.empty }

theorem regFacts_unrelatedCall_keeps_allocSize :
    let rf := computeRegFacts unrelatedCallAllocProg
    (atLoc unrelatedCallAllocProg rf ⟨none, 1, 0⟩).contains (.eqImm 1 40) = true ∧
      checkRegFacts unrelatedCallAllocProg rf = true := by
  decide +kernel

/-! ## 3. `LowerInline.mkSavedToCache` / `SavedToCache.check` -/

private def savedCacheProg : Program :=
  { entry :=
      { name := "e", params := #[0, 1], isEntry := true
        blocks := #[⟨0, #[], #[.constImm 2 7, .binOp .add64 3 1 2], .ret 3⟩] }
    helpers := #[], rodata := ByteArray.empty }

private def savedCacheN0 : LowerNode :=
  ⟨0, .ret 0, ⟨none, 0, 0⟩, [], [], some 0, .ret, [], .direct none⟩

private def savedCacheN1 : LowerNode :=
  ⟨1, .ret 0, ⟨none, 0, 2⟩, [], [], some 0, .ret, [], .direct none⟩

private def savedCacheCtx : LowerCtx :=
  let src : MonoProgram := ⟨`e, [⟨`e, [0], .ret 0⟩]⟩
  ⟨src, [], savedCacheProg, ⟨#[savedCacheN0, savedCacheN1], 0, #[]⟩⟩

theorem savedToCache_matches_savedTo :
    let cache := LowerInline.mkSavedToCache savedCacheCtx savedCacheN0 savedCacheN1
    cache.check savedCacheCtx savedCacheN0 savedCacheN1 (.reg 0) = true ∧
      cache.check savedCacheCtx savedCacheN0 savedCacheN1 (.reg 2) = false ∧
      cache.check savedCacheCtx savedCacheN0 savedCacheN1 (.reg 3) = false := by
  decide +kernel

/-! ## 4. Mixed unit/erased scalarized-ok helper (`scalarizedOkUnitAnyLabel`) -/

private def mixScalarOkProg : Program :=
  let h : Func :=
    { name := "h", labelPrefix := "h", isEntry := false, params := #[0]
      blocks := #[
        ⟨0, #[], #[], .brCmpImm .eq 0 0 1 #[] 2 #[]⟩,
        ⟨1, #[], #[.constImm 1 0], .ret 1⟩,
        ⟨2, #[], #[.constImm 2 0], .ret 2⟩] }
  { entry :=
      { name := "e", params := #[0], isEntry := true
        blocks := #[⟨0, #[], #[.call none "h" #[0]], .ret 0⟩] }
    helpers := #[h], rodata := ByteArray.empty }

private def mixScalarOkN1 (badPay : Bool) : LowerNode :=
  ⟨1, .ret 10, ⟨some "h", 1, 0⟩,
    [(10, .ctorTag 0 [if badPay then .reg 0 else .erased, .erased])], [],
    some 1, .fallibleRet, [0, 1, 2, 3], .direct none⟩

private def mixScalarOkN3 : LowerNode :=
  ⟨3, .ret 10, ⟨some "h", 2, 0⟩, [(10, .ctorTag 0 [.ctorTag 0 [], .erased])], [],
    some 1, .fallibleRet, [0, 1, 2, 3], .direct none⟩

private def mixScalarOkCtx (badPay : Bool) : LowerCtx :=
  let src : MonoProgram := ⟨`e, [⟨`e, [0], .ret 0⟩, ⟨`h, [10], .ret 10⟩]⟩
  let n0 : LowerNode :=
    ⟨0, .letBind 1 (.app `h [.var 0]) (.ret 0), ⟨none, 0, 0⟩, [(0, .reg 0)], [],
      some 0, .helperCall, [1, 2], .direct none⟩
  let n2 : LowerNode :=
    ⟨2, .ret 0, ⟨none, 0, 1⟩, [(1, .ctorTag 0 [.unitAny, .erased]), (0, .reg 0)], [],
      some 0, .ret, [], .direct none⟩
  ⟨src, [], mixScalarOkProg, ⟨#[n0, mixScalarOkN1 badPay, n2, mixScalarOkN3], 0, #[⟨`h, "h", 1⟩]⟩⟩

theorem scalarizedOkUnitAny_accepted_and_rejected :
    let ctxOk := mixScalarOkCtx false
    let ctxBad := mixScalarOkCtx true
    scalarizedOkUnitAnyLabel ctxOk (some "h") = true ∧
      checkScalarizedOkReturn ctxOk (mixScalarOkN1 false) = true ∧
      checkScalarizedOkReturn ctxOk mixScalarOkN3 = true ∧
      checkScalarizedOkReturn ctxBad (mixScalarOkN1 true) = false := by
  decide +kernel

/-! ## 5. Mixed unit/erased fallible helper (`Sig.unitAny` + `checkUnitReturn`) -/

private def mixFallProg : Program :=
  let h : Func :=
    { name := "h", labelPrefix := "h", isEntry := false, params := #[0, 1]
      blocks := #[
        ⟨0, #[], #[.constImm 2 0, .store .b8 1 0 2, .constImm 3 0], .ret 3⟩,
        ⟨1, #[], #[.constImm 4 0, .store .b8 1 0 4, .constImm 5 0], .ret 5⟩] }
  { entry :=
      { name := "e", params := #[0], isEntry := true, stackAllocBytes := 16
        blocks := #[
          ⟨0, #[], #[.stackAddr 1 (-16), .call (some 2) "h" #[0, 1]],
            .brCmpImm .eq 2 0 1 #[] 2 #[]⟩,
          ⟨1, #[], #[], .ret 0⟩,
          ⟨2, #[], #[.loadStack .b8 3 (-8)], .ret 3⟩] }
    helpers := #[h], rodata := ByteArray.empty }

private def mixFallN1 (badPay : Bool) : LowerNode :=
  ⟨1, .ret 10, ⟨some "h", 0, 0⟩,
    [(10, .ctorTag 0 [if badPay then .reg 0 else .erased, .erased])], [],
    some 1, .fallibleRet, [0, 1, 2, 3, 4], .direct none⟩

private def mixFallN4 : LowerNode :=
  ⟨4, .ret 10, ⟨some "h", 1, 0⟩, [(10, .ctorTag 0 [.ctorTag 0 [], .erased])], [],
    some 1, .fallibleRet, [0, 1, 2, 3, 4], .direct none⟩

private def mixFallCtx (badPay : Bool) : LowerCtx :=
  let src : MonoProgram := ⟨`e, [⟨`e, [0], .ret 0⟩, ⟨`h, [10], .ret 10⟩]⟩
  let n0 : LowerNode :=
    ⟨0, .letBind 1 (.app `h [.var 0]) (.ret 0), ⟨none, 0, 0⟩, [(0, .reg 0)], [],
      some 0, .helperCall, [1, 2, 3], .direct none⟩
  let n2 : LowerNode :=
    ⟨2, .ret 0, ⟨none, 1, 0⟩, [(1, .ctorTag 0 [.unitAny, .erased]), (0, .reg 0)], [],
      some 0, .ret, [], .direct none⟩
  let n3 : LowerNode :=
    ⟨3, .ret 0, ⟨none, 2, 1⟩, [(1, .ctorTag 1 [.reg 3, .erased]), (0, .reg 0)], [],
      some 0, .ret, [], .direct none⟩
  ⟨src, [], mixFallProg, ⟨#[n0, mixFallN1 badPay, n2, n3, mixFallN4], 0, #[⟨`h, "h", 1⟩]⟩⟩

theorem fallibleUnitAny_accepted_and_rejected :
    let ctxOk := mixFallCtx false
    let ctxBad := mixFallCtx true
    classification? ctxOk "h" = some (some ⟨1, 0, true, false, false, true⟩) ∧
      checkUnitReturn ctxOk (mixFallN1 false) = true ∧
      checkUnitReturn ctxOk mixFallN4 = true ∧
      checkUnitReturn ctxBad (mixFallN1 true) = false := by
  decide +kernel

/-! ## 6. `suspendedLabels` non-direct continuation body collision -/

theorem suspendedLabels_nonDirectBody_detected :
    let body : MonoCode := .letBind 2 (.atom (.var 1)) (.ret 2)
    let src : MonoProgram := ⟨`e, [⟨`e, [0], body⟩, ⟨`h, [10], .ret 10⟩]⟩
    let n0 : LowerNode :=
      ⟨0, .letBind 1 (.app `h [.var 0]) body, ⟨none, 0, 0⟩, [(0, .reg 0)], [],
        some 0, .helperCall, [1, 2, 3], .direct none⟩
    let n1 : LowerNode := ⟨1, .ret 10, ⟨some "h", 0, 0⟩, [], [], some 1, .fallibleRet, [], .direct none⟩
    let n2 : LowerNode := ⟨2, body, ⟨none, 1, 0⟩, [], [], some 0, .ret, [], .direct none⟩
    let n3 : LowerNode := ⟨3, body, ⟨none, 2, 1⟩, [], [], some 0, .ret, [], .direct none⟩
    let nCollide : LowerNode :=
      ⟨4, body, ⟨none, 1, 0⟩, [], [], some 0, .inline, [], .direct (some (2, 1))⟩
    let ctxHit : LowerCtx := ⟨src, [], mixFallProg, ⟨#[n0, n1, n2, n3, nCollide], 0, #[]⟩⟩
    let ctxClean : LowerCtx := ⟨src, [], mixFallProg, ⟨#[n0, n1, n2, n3], 0, #[]⟩⟩
    suspendedLabel ctxHit (some "h") = true ∧ suspendedLabel ctxClean (some "h") = false := by
  decide +kernel

/-! ## 7. `LowerCursorDisplaced.checkSha256ABI` (3-arg `sol_sha256` under cursor-scratch) -/

private def shaProg (sym : String) (args : Array VReg) : Program :=
  { entry :=
      { name := "e", params := #[0, 1, 2], isEntry := true
        blocks := #[⟨0, #[], #[.syscall (some 3) sym args], .ret 3⟩] }
    helpers := #[], rodata := ByteArray.empty }

private def shaN0 (sym : String) (srcArgs : List MonoAtom) : LowerNode :=
  ⟨0, .letBind 4 (.externCall sym srcArgs) (.ret 4), ⟨none, 0, 0⟩,
    [(0, .reg 0), (1, .reg 1), (2, .reg 2)], [], some 0, .syscall, [1], .direct none⟩

private def shaCtx (sym : String) (srcArgs : List MonoAtom) (irArgs : Array VReg) : LowerCtx :=
  let src : MonoProgram :=
    ⟨`e, [⟨`e, [0], .letBind 4 (.externCall sym srcArgs) (.ret 4)⟩]⟩
  let n1 : LowerNode :=
    ⟨1, .ret 4, ⟨none, 0, 1⟩, [(4, .reg 3), (0, .reg 0), (1, .reg 1), (2, .reg 2)], [],
      some 0, .ret, [], .direct none⟩
  ⟨src, [], shaProg sym irArgs, ⟨#[shaN0 sym srcArgs, n1], 0, #[]⟩⟩

theorem checkSha256ABI_accepted_and_rejected :
    let ok := shaCtx "sol_sha256" [.var 0, .var 1, .var 2] #[0, 1, 2]
    let badArity := shaCtx "sol_sha256" [.var 0, .var 1] #[0, 1]
    let badSym := shaCtx "sol_memcpy_" [.var 0, .var 1, .var 2] #[0, 1, 2]
    LowerCursorDisplaced.checkSha256ABI ok (shaN0 "sol_sha256" [.var 0, .var 1, .var 2]) = true ∧
      LowerCursorDisplaced.checkSha256ABI badArity (shaN0 "sol_sha256" [.var 0, .var 1]) = false ∧
      LowerCursorDisplaced.checkSha256ABI badSym (shaN0 "sol_memcpy_" [.var 0, .var 1, .var 2]) = false := by
  decide +kernel

end LeanSVM.Compiler.LowerTraceOracleAmmRegression

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerTraceOracleAmmRegression."

#print axioms LeanSVM.Compiler.LowerTraceOracleAmmRegression.loopScalarJoin_accepted
#print axioms LeanSVM.Compiler.LowerTraceOracleAmmRegression.regFacts_maskJoin_implication
#print axioms LeanSVM.Compiler.LowerTraceOracleAmmRegression.regFacts_packMask_checked
#print axioms LeanSVM.Compiler.LowerTraceOracleAmmRegression.regFacts_unrelatedCall_keeps_allocSize
#print axioms LeanSVM.Compiler.LowerTraceOracleAmmRegression.savedToCache_matches_savedTo
#print axioms LeanSVM.Compiler.LowerTraceOracleAmmRegression.scalarizedOkUnitAny_accepted_and_rejected
#print axioms LeanSVM.Compiler.LowerTraceOracleAmmRegression.fallibleUnitAny_accepted_and_rejected
#print axioms LeanSVM.Compiler.LowerTraceOracleAmmRegression.suspendedLabels_nonDirectBody_detected
#print axioms LeanSVM.Compiler.LowerTraceOracleAmmRegression.checkSha256ABI_accepted_and_rejected
#print axioms LeanSVM.Compiler.LowerCursorHeader.loopScalarJoinReturn_sim
#print axioms LeanSVM.Compiler.LowerCursorDisplaced.checkSha256ABI_sim
#print axioms LeanSVM.Compiler.LowerInline.savedToCache_sound
#print axioms LeanSVM.Compiler.LowerHelperABI.checkUnitReturn_sound_with
