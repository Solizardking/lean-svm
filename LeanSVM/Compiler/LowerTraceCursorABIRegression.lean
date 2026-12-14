import LeanSVM.Compiler.LowerTrace
import LeanSVM.Verify.Hygiene

/-!
Kernel-verified regression suite for ABI + cursor stack-allocation composition
(`validateLowerProgramABI ... .allocationCursor`) and displaced clock-buffer scratch
composition (`validateLowerProgramABICursorScratch`, Ref #69, #70):
- Positive 1: scalarized-ok ABI helper call + exact-offset `rawStackAlloc 40` at `-40`
  + `sol_get_clock_sysvar` + slot load replays via `LowerTrace.emitRaw` and passes
  `validateLowerProgramABI ... .allocationCursor = true` (while rejected by legacy
  `Cursor.validateProgram` and `.exactHost`).
- Positive 2: fallible ABI helper call reserving `[-16, 0)` + displaced `rawStackAlloc 40`
  at `-56` (below `-16..-8`, with `RegFacts`-certified variable size) + `sol_get_clock_sysvar`
  + slot load replays via `LowerTrace.emitRaw` and passes
  `validateLowerProgramABICursorScratch = true`.
- Negative 1: wrong offset `-48` overlapping the `-16..-8` out-slot is rejected (`= false`).
- Negative 2: wrong allocation size `32` is rejected (`= false`).
- Negative 3: escaping clock pointer (both live in post-clock `varMap` and returned in source)
  is rejected (`= false`).
- Negative 4: forged register fact (mutating size register immediate `40 -> 32` against the
  replayed certificate) is rejected (`= false`).
-/

namespace LeanSVM.Compiler.LowerTraceCursorABIRegression

open LeanSVM LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerCertificate LeanSVM.Compiler.LowerStackAlloc
open LeanSVM.Compiler.LowerABIEndToEnd

/-! ## Fixture 1: Scalarized-ok ABI helper + exact-offset clock `rawStackAlloc` -/

def okHelperBody : MonoCode :=
  .letBind 11 (.ctor 0 [.var 10, .erased]) (.ret 11)

def abiClockEntry : MonoCode :=
  .letBind 1 (.app `okHelper [.var 0])
    (.letBind 2 (.proj 0 1)
      (.letBind 3 (.app `LeanSVM.rawStackAlloc [.lit (.uint64 40), .erased])
        (.letBind 4 (.proj 0 3)
          (.letBind 5 (.externCall "sol_get_clock_sysvar" [.var 4])
            (.letBind 6 (.app `LeanSVM.rawLoadU64 [.var 4, .erased])
              (.letBind 7 (.proj 0 6)
                (.letBind 8 (.app `UInt64.add [.var 2, .var 7])
                  (.ret 8))))))))

def abiClockSource : MonoProgram :=
  ⟨`entry, [
    ⟨`entry, [0], abiClockEntry⟩,
    ⟨`okHelper, [10], okHelperBody⟩]⟩

def okHelperFunc : Func :=
  { name := "okHelper"
    labelPrefix := "okHelper"
    isEntry := false
    params := #[0]
    stackAllocBytes := 0
    blocks := #[⟨0, #[], #[], .ret 0⟩] }

def abiClockTarget : Program :=
  { entry :=
      { name := "entry"
        params := #[0]
        isEntry := true
        stackAllocBytes := 40
        blocks := #[{
          id := 0
          stmts := #[
            .call (some 2) "okHelper" #[0],
            .stackAddr 4 (-40),
            .syscall (some 5) "sol_get_clock_sysvar" #[4],
            .load .b8 6 4 0,
            .binOp .add64 7 2 6]
          term := .ret 7 }] }
    helpers := #[okHelperFunc]
    rodata := ByteArray.empty }

def abiClockEmit : Except String LowerEvidence :=
  LowerTrace.emitRaw abiClockSource.entry abiClockTarget abiClockSource [] false

theorem abiClock_replay : abiClockEmit.isOk = true := by
  decide +kernel

theorem abiClock_cursor_accepted :
    (match abiClockEmit with
      | .ok ev => validateLowerProgramABI abiClockSource [] abiClockTarget ev.lowerCert .allocationCursor
      | .error _ => false) = true := by
  decide +kernel

theorem abiClock_legacy_cursor_rejected :
    (match abiClockEmit with
      | .ok ev => Cursor.validateProgram abiClockSource [] abiClockTarget ev.lowerCert
      | .error _ => true) = false := by
  decide +kernel

theorem abiClock_exactHost_rejected :
    (match abiClockEmit with
      | .ok ev => validateLowerProgramABI abiClockSource [] abiClockTarget ev.lowerCert .exactHost
      | .error _ => true) = false := by
  decide +kernel

/-! ## Fixture 2: Fallible ABI helper (`[-16, 0)` out-slot) + displaced clock `rawStackAlloc` at `-56` -/

def fallHelperBody : MonoCode :=
  .letBind 11 (.ctor 0 [.var 10, .erased]) (.ret 11)

def displacedOkArm (sizeLit : UInt64) (escapePtr : Bool := false) : MonoCode :=
  .letBind 20 (.atom (.lit (.uint64 sizeLit)))
    (.letBind 3 (.app `LeanSVM.rawStackAlloc [.var 20, .erased])
      (.letBind 4 (.proj 0 3)
        (.letBind 5 (.externCall "sol_get_clock_sysvar" [.var 4])
          (.letBind 6 (.app `LeanSVM.rawLoadU64 [.var 4, .erased])
            (.letBind 7 (.proj 0 6)
              (if escapePtr then
                .letBind 8 (.app `UInt64.add [.var 4, .var 7]) (.ret 8)
              else
                .letBind 8 (.app `UInt64.add [.var 2, .var 7]) (.ret 8)))))))

def displacedEntry (sizeLit : UInt64) (escapePtr : Bool := false) : MonoCode :=
  .letBind 1 (.app `fall [.var 0])
    (.cases 1 [
      (0, [2, 12], displacedOkArm sizeLit escapePtr),
      (1, [13, 14], .letBind 15 (.ctor 1 [.var 13, .erased]) (.ret 15))
    ] none)

def displacedSource (sizeLit : UInt64 := 40) (escapePtr : Bool := false) : MonoProgram :=
  ⟨`entry, [
    ⟨`entry, [0], displacedEntry sizeLit escapePtr⟩,
    ⟨`fall, [10], fallHelperBody⟩]⟩

def fallHelperFunc : Func :=
  { name := "fall"
    labelPrefix := "fall"
    isEntry := false
    params := #[0, 1]
    stackAllocBytes := 0
    blocks := #[⟨0, #[], #[.store .b8 1 0 0, .constImm 2 0], .ret 2⟩] }

def displacedTarget (clockOff : Int16 := -56) (sizeImm : UInt64 := 40) : Program :=
  { entry :=
      { name := "entry"
        params := #[0]
        isEntry := true
        stackAllocBytes := 56
        blocks := #[
          ⟨0, #[], #[.stackAddr 1 (-16), .call (some 2) "fall" #[0, 1]],
            .brCmpImm .eq 2 0 1 #[] 2 #[]⟩,
          ⟨1, #[], #[
            .loadStack .b8 3 (-16),
            .constImm 8 sizeImm,
            .stackAddr 4 clockOff,
            .syscall (some 5) "sol_get_clock_sysvar" #[4],
            .load .b8 6 4 0,
            .binOp .add64 7 3 6], .ret 7⟩,
          ⟨2, #[], #[.loadStack .b8 9 (-8)], .brCmpImm .eq 9 0 3 #[] 4 #[]⟩,
          ⟨3, #[], #[.constImm 10 Err.customBase], .ret 10⟩,
          ⟨4, #[], #[], .ret 9⟩] }
    helpers := #[fallHelperFunc]
    rodata := ByteArray.empty }

def displacedEmit : Except String LowerEvidence :=
  LowerTrace.emitRaw (displacedSource 40).entry (displacedTarget (-56) 40) (displacedSource 40) [] false

theorem displacedClock_replay : displacedEmit.isOk = true := by
  decide +kernel

theorem displacedClock_accepted :
    (match displacedEmit with
      | .ok ev => validateLowerProgramABICursorScratch
          (displacedSource 40) [] (displacedTarget (-56) 40) ev.lowerCert
      | .error _ => false) = true := by
  decide +kernel

/-! ## Negative mutations -/

/-- Negative 1: wrong offset `-48` overlaps the `-16..-8` ABI out-slot (`[-48, -8)`). -/
theorem overlapOutSlot_rejected :
    (match displacedEmit with
      | .ok ev => validateLowerProgramABICursorScratch
          (displacedSource 40) [] (displacedTarget (-48) 40) ev.lowerCert
      | .error _ => true) = false := by
  decide +kernel

/-- Negative 2: wrong size `32` instead of `40` is rejected. -/
theorem wrongSize_rejected :
    (match displacedEmit with
      | .ok ev => validateLowerProgramABICursorScratch
          (displacedSource 32) [] (displacedTarget (-56) 32) ev.lowerCert
      | .error _ => true) = false := by
  decide +kernel

/-- Negative 3a: escaping clock pointer kept live in the post-clock certificate `varMap`
    is rejected by `LowerClockNoEscape.varMapAvoids`. -/
def keepPtrLive (cert : LowerCert) : LowerCert :=
  { cert with
    nodes := cert.nodes.map fun n =>
      if n.irLoc == ⟨none, 1, 5⟩ then
        { n with varMap := (4, .reg 4) :: n.varMap }
      else n }

theorem escapingClockPtr_cert_rejected :
    (match displacedEmit with
      | .ok ev => validateLowerProgramABICursorScratch
          (displacedSource 40) [] (displacedTarget (-56) 40) (keepPtrLive ev.lowerCert)
      | .error _ => true) = false := by
  decide +kernel

/-- Negative 3b: source returning the displaced clock pointer fails replay. -/
theorem escapingClockPtr_source_rejected :
    (LowerTrace.emitRaw (displacedSource 40 true).entry (displacedTarget (-56) 40)
      (displacedSource 40 true) [] false).isOk = false := by
  decide +kernel

/-- Negative 4: forged register fact (IR loads `32` into the size register while certificate
    expects `40` via `computeRegFacts`) is rejected. -/
theorem forgedFact_rejected :
    (match displacedEmit with
      | .ok ev => validateLowerProgramABICursorScratch
          (displacedSource 40) [] (displacedTarget (-56) 32) ev.lowerCert
      | .error _ => true) = false := by
  decide +kernel

/-- Negative 5: mutating the exact-offset fixture's stackAddr to `-48` is rejected by
    `validateLowerProgramABI ... .allocationCursor`. -/
def abiClockBadOffTarget : Program :=
  { abiClockTarget with
    entry := { abiClockTarget.entry with
      stackAllocBytes := 48
      blocks := #[{
        id := 0
        stmts := #[
          .call (some 2) "okHelper" #[0],
          .stackAddr 4 (-48),
          .syscall (some 5) "sol_get_clock_sysvar" #[4],
          .load .b8 6 4 0,
          .binOp .add64 7 2 6]
        term := .ret 7 }] } }

theorem abiClock_badOffset_rejected :
    (match abiClockEmit with
      | .ok ev => validateLowerProgramABI abiClockSource [] abiClockBadOffTarget ev.lowerCert .allocationCursor
      | .error _ => true) = false := by
  decide +kernel

end LeanSVM.Compiler.LowerTraceCursorABIRegression

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerTraceCursorABIRegression."

#print axioms LeanSVM.Compiler.LowerTraceCursorABIRegression.abiClock_cursor_accepted
#print axioms LeanSVM.Compiler.LowerTraceCursorABIRegression.displacedClock_accepted
#print axioms LeanSVM.Compiler.LowerTraceCursorABIRegression.overlapOutSlot_rejected
#print axioms LeanSVM.Compiler.LowerTraceCursorABIRegression.wrongSize_rejected
#print axioms LeanSVM.Compiler.LowerTraceCursorABIRegression.escapingClockPtr_cert_rejected
#print axioms LeanSVM.Compiler.LowerTraceCursorABIRegression.forgedFact_rejected
#print axioms LeanSVM.Compiler.LowerABIEndToEnd.validateLowerProgramABI_stackAlloc_sound_at
#print axioms LeanSVM.Compiler.LowerABIEndToEnd.validateLowerProgramABICursorScratch_sound_at
#print axioms LeanSVM.Compiler.LowerABIEndToEnd.validateLowerProgramABI_sound
