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

/-! ## Fixture 3: 56-byte exact-frontier allocation (P1 #2 regression) -/

def abiClock56Entry : MonoCode :=
  .letBind 1 (.app `okHelper [.var 0])
    (.letBind 2 (.proj 0 1)
      (.letBind 3 (.app `LeanSVM.rawStackAlloc [.lit (.uint64 56), .erased])
        (.letBind 4 (.proj 0 3)
          (.letBind 5 (.externCall "sol_get_clock_sysvar" [.var 4])
            (.letBind 6 (.app `LeanSVM.rawLoadU64 [.var 4, .erased])
              (.letBind 7 (.proj 0 6)
                (.letBind 8 (.app `UInt64.add [.var 2, .var 7])
                  (.ret 8))))))))

def abiClock56Source : MonoProgram :=
  ⟨`entry, [
    ⟨`entry, [0], abiClock56Entry⟩,
    ⟨`okHelper, [10], okHelperBody⟩]⟩

def abiClock56Target : Program :=
  { entry :=
      { name := "entry"
        params := #[0]
        isEntry := true
        stackAllocBytes := 56
        blocks := #[{
          id := 0
          stmts := #[
            .call (some 2) "okHelper" #[0],
            .stackAddr 4 (-56),
            .syscall (some 5) "sol_get_clock_sysvar" #[4],
            .load .b8 6 4 0,
            .binOp .add64 7 2 6]
          term := .ret 7 }] }
    helpers := #[okHelperFunc]
    rodata := ByteArray.empty }

def abiClock56Emit : Except String LowerEvidence :=
  LowerTrace.emitRaw abiClock56Source.entry abiClock56Target abiClock56Source [] false

theorem abiClock56_replay : abiClock56Emit.isOk = true := by
  decide +kernel

theorem abiClock56_cursor_accepted :
    (match abiClock56Emit with
      | .ok ev => validateLowerProgramABI abiClock56Source [] abiClock56Target ev.lowerCert .allocationCursor
      | .error _ => false) = true := by
  decide +kernel

/-! ## Isolated `checkDisplacedClock` node-6 regressions (P2) -/

def displacedCert : LowerCert :=
  match displacedEmit with
  | .ok ev => ev.lowerCert
  | .error _ => ⟨#[], 0, #[]⟩

theorem displacedCert_size : 6 < displacedCert.nodes.size := by
  decide +kernel

def displacedNode6 : LowerNode :=
  displacedCert.nodes[6]'displacedCert_size

theorem displacedClock_node6_accepted :
    LowerCursorDisplaced.checkDisplacedClock
      ⟨displacedSource 40, [], displacedTarget (-56) 40, displacedCert⟩ displacedNode6 = true := by
  decide +kernel

theorem overlapOutSlot_node6_rejected :
    LowerCursorDisplaced.checkDisplacedClock
      ⟨displacedSource 40, [], displacedTarget (-48) 40, displacedCert⟩ displacedNode6 = false := by
  decide +kernel

theorem wrongSize_node6_rejected :
    LowerCursorDisplaced.checkDisplacedClock
      ⟨displacedSource 32, [], displacedTarget (-56) 32, displacedCert⟩ displacedNode6 = false := by
  decide +kernel

theorem forgedFact_node6_rejected :
    LowerCursorDisplaced.checkDisplacedClock
      ⟨displacedSource 40, [], displacedTarget (-56) 32, displacedCert⟩ displacedNode6 = false := by
  decide +kernel

theorem escapingClockPtr_node6_rejected :
    LowerCursorDisplaced.checkDisplacedClock
      ⟨displacedSource 40, [], displacedTarget (-56) 40, keepPtrLive displacedCert⟩ displacedNode6 = false := by
  decide +kernel

/-! ## Non-vacuity witness for `validateLowerProgramABICursorScratch_sound_at` (P1 #1) -/

open LowerSemantics LowerObservation LowerHelperABI LowerDisplacedLayout LowerClockRegionSim
open LowerProofs LowerClockRelocate LeanSVM.Compiler.Proofs LeanSVM.Compiler.CompileProofs
open LeanSVM.Verify

/-- Exact 56-byte caller frame `[0x200000fc8, 0x200001000)` covering both ABI slots `[-16, 0)`
    and both source (`[-40, 0)`) and displaced IR (`[-56, -16)`) 40-byte clock buffers. -/
def displacedPriv (_ : Input) (addr : Ptr) : Prop :=
  0x200000fc8 ≤ addr.toNat ∧ addr.toNat < 0x200001000

def displacedCtx : LowerCtx :=
  ⟨displacedSource 40, [], displacedTarget (-56) 40, displacedCert⟩

private theorem displacedCert_valid :
    validateLowerProgramABICursorScratch (displacedSource 40) []
      (displacedTarget (-56) 40) displacedCert = true := by
  decide +kernel

private theorem displaced_boundary_no_load_nodes :
    ∀ n ∈ displacedCtx.cert.nodes.toList,
      match n.srcCode with
      | .letBind _ (.app fn _) _ => List.lookup fn loadOps = none
      | _ => True := by
  have h : displacedCtx.cert.nodes.toList.all (fun n =>
      match n.srcCode with
      | .letBind _ (.app fn _) _ => (List.lookup fn loadOps).isNone
      | _ => true) = true := by
    decide +kernel
  intro n hn
  have h1 := List.all_eq_true.mp h n hn
  cases hc : n.srcCode with
  | letBind d rhs b =>
    cases rhs with
    | app fn args =>
      simpa [hc] using h1
    | _ => trivial
  | _ => trivial

private theorem displaced_boundary_no_extern_nodes (n : LowerNode)
    (hn : n ∈ displacedCert.nodes.toList) :
    match n.srcCode with
    | .letBind _ (.externCall _ _) _ => False
    | _ => True := by
  have h1 : ∀ m ∈ displacedCert.nodes.toList,
      (match m.srcCode with | .letBind _ (.externCall _ _) _ => false | _ => true) = true := by
    decide +kernel
  have h2 := h1 n hn
  cases hc : n.srcCode with
  | letBind d rhs b =>
    cases rhs with
    | externCall sym args => simp [hc] at h2
    | _ => trivial
  | _ => trivial

private theorem displaced_boundaryLoads (x : Input) (ms : MonoState) :
    LowerCursorDisplaced.BoundaryLoadsOutsidePrivate displacedCtx
      { x with privateRegion := displacedPriv x } ms := by
  rintro ⟨n, hn, env0, k0, mc0, hms⟩
  refine ⟨?_, ?_, ?_⟩
  · intro dst fn args body env k mc w addr hms2 hlook
    have h1 := hms.symm.trans hms2
    have heq : n.srcCode = .letBind dst (.app fn args) body := by
      injection h1
    have hnone := displaced_boundary_no_load_nodes n hn
    rw [heq] at hnone
    rw [hnone] at hlook
    cases hlook
  · intro dst args body env k mc p len out hms2 _
    have h1 := hms.symm.trans hms2
    have heq : n.srcCode = .letBind dst (.externCall "sol_sha256" args) body := by
      injection h1
    have hno := displaced_boundary_no_extern_nodes n hn
    rw [heq] at hno
    exact False.elim hno
  · intro dst sym args body env k mc xs callArgs rv mem host mem2 hms2
    have h1 := hms.symm.trans hms2
    have heq : n.srcCode = .letBind dst (.externCall sym args) body := by
      injection h1
    have hno := displaced_boundary_no_extern_nodes n hn
    rw [heq] at hno
    exact False.elim hno

private theorem displaced_abiScratch_always (x : Input) (hxsp : x.initStackSp = 0x200001000)
    (ms : MonoState) :
    ABIScratch displacedCtx { x with privateRegion := displacedPriv x } ms := by
  have hnodes : displacedCtx.cert.nodes.toList.all (fun n =>
      match callSyntax? displacedCtx n, siteMode? displacedCtx n with
      | some call, some mode =>
        (n.callDepth? == some 0) &&
          (reservedOffsets call mode).all (fun off => off == (-16 : Int16) || off == (-8 : Int16))
      | _, _ => true) = true := by
    decide +kernel
  intro code env k mc _ n hn _ depth hdepth _ call mode hc hm _ off hoff
  have h1 := List.all_eq_true.mp hnodes n hn
  simp only [hc, hm, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true] at h1
  have hk : depth = 0 := hdepth 0 h1.1
  have hoff' := h1.2 off hoff
  intro i hi
  rw [hk, hxsp]
  rcases hoff' with rfl | rfl
  · change 0x200000fc8 ≤ (0x200000ff0 + UInt64.ofNat i).toNat ∧
      (0x200000ff0 + UInt64.ofNat i).toNat < 0x200001000
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat, UInt64.toNat_ofNat']
    omega
  · change 0x200000fc8 ≤ (0x200000ff8 + UInt64.ofNat i).toNat ∧
      (0x200000ff8 + UInt64.ofNat i).toNat < 0x200001000
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat, UInt64.toNat_ofNat']
    omega

private theorem displaced_step_chain (x : Input) (hxsp : x.initStackSp = 0x200001000) :
    let m := displacedSource 40
    let mc0 : MonoMach := ⟨x.initMem, x.hostState, 0x200001000⟩
    let env0 : MonoEnv := MonoEnv.empty.bind 0 (.scalar x.ptr)
    let env1 : MonoEnv := MonoEnv.empty.bind 10 (.scalar x.ptr)
    let env1b : MonoEnv := env1.bind 11 (okVal (.scalar x.ptr))
    let kCall : MonoKont := [.call 1 (.cases 1 [
        (0, [2, 12], displacedOkArm 40 false),
        (1, [13, 14], .letBind 15 (.ctor 1 [.var 13, .erased]) (.ret 15))] none) env0]
    let env3 : MonoEnv := env0.bind 1 (okVal (.scalar x.ptr))
    let env4 : MonoEnv := (env3.bind 2 (.scalar x.ptr)).bind 12 .erased
    let env5 : MonoEnv := env4.bind 20 (.scalar 40)
    let a : Ptr := 0x200000fd8
    let mc1 : MonoMach := { mc0 with sp := a, host := { mc0.host with stackSp := a } }
    let env6 : MonoEnv := env5.bind 3 (okVal (.scalar a))
    let env7 : MonoEnv := env6.bind 4 (.scalar a)
    let t1 := clockWrite a (SvmState.ofMemMeta mc1.mem mc1.host)
    let mc2 : MonoMach := ⟨t1.mem, t1.toMeta, a⟩
    let env8 : MonoEnv := env7.bind 5 (.scalar 0)
    let env9 : MonoEnv := env8.bind 6 (okVal (.scalar x.hostState.slot))
    let env10 : MonoEnv := env9.bind 7 (.scalar x.hostState.slot)
    let env11 : MonoEnv := env10.bind 8 (.scalar (x.ptr + x.hostState.slot))
    let s0 : MonoState := .running (displacedEntry 40 false) env0 [] mc0
    let s1 : MonoState := .running fallHelperBody env1 kCall mc0
    let s2 : MonoState := .running (.ret 11) env1b kCall mc0
    let s3 : MonoState := .running (.cases 1 [
        (0, [2, 12], displacedOkArm 40 false),
        (1, [13, 14], .letBind 15 (.ctor 1 [.var 13, .erased]) (.ret 15))] none) env3 [] mc0
    let s4 : MonoState := .running (displacedOkArm 40 false) env4 [] mc0
    let s5 : MonoState := .running (.letBind 3 (.app `LeanSVM.rawStackAlloc [.var 20, .erased])
        (.letBind 4 (.proj 0 3) (.letBind 5 (.externCall "sol_get_clock_sysvar" [.var 4])
          (.letBind 6 (.app `LeanSVM.rawLoadU64 [.var 4, .erased])
            (.letBind 7 (.proj 0 6) (.letBind 8 (.app `UInt64.add [.var 2, .var 7]) (.ret 8))))))) env5 [] mc0
    let s6 : MonoState := .running (.letBind 4 (.proj 0 3)
        (.letBind 5 (.externCall "sol_get_clock_sysvar" [.var 4])
          (.letBind 6 (.app `LeanSVM.rawLoadU64 [.var 4, .erased])
            (.letBind 7 (.proj 0 6) (.letBind 8 (.app `UInt64.add [.var 2, .var 7]) (.ret 8)))))) env6 [] mc1
    let s7 : MonoState := .running (.letBind 5 (.externCall "sol_get_clock_sysvar" [.var 4])
        (.letBind 6 (.app `LeanSVM.rawLoadU64 [.var 4, .erased])
          (.letBind 7 (.proj 0 6) (.letBind 8 (.app `UInt64.add [.var 2, .var 7]) (.ret 8))))) env7 [] mc1
    let s8 : MonoState := .running (.letBind 6 (.app `LeanSVM.rawLoadU64 [.var 4, .erased])
        (.letBind 7 (.proj 0 6) (.letBind 8 (.app `UInt64.add [.var 2, .var 7]) (.ret 8)))) env8 [] mc2
    let s9 : MonoState := .running (.letBind 7 (.proj 0 6)
        (.letBind 8 (.app `UInt64.add [.var 2, .var 7]) (.ret 8))) env9 [] mc2
    let s10 : MonoState := .running (.letBind 8 (.app `UInt64.add [.var 2, .var 7]) (.ret 8)) env10 [] mc2
    let s11 : MonoState := .running (.ret 8) env11 [] mc2
    let s12 : MonoState := .halted ⟨x.ptr + x.hostState.slot, mc2.mem, mc2.host⟩
    MonoState.init m x = s0 ∧
    MonoStep m [] s0 s1 ∧ MonoStep m [] s1 s2 ∧ MonoStep m [] s2 s3 ∧
    MonoStep m [] s3 s4 ∧ MonoStep m [] s4 s5 ∧ MonoStep m [] s5 s6 ∧
    MonoStep m [] s6 s7 ∧ MonoStep m [] s7 s8 ∧ MonoStep m [] s8 s9 ∧
    MonoStep m [] s9 s10 ∧ MonoStep m [] s10 s11 ∧ MonoStep m [] s11 s12 := by
  dsimp only
  have hclockCall :
      CompileProofs.solanaSyscallSem.call "sol_get_clock_sysvar"
        ((0x200000fd8 : UInt64), 0, 0, 0, 0) x.initMem
        { x.hostState with stackSp := 0x200000fd8 } =
      some (0, (clockWrite 0x200000fd8
        (SvmState.ofMemMeta x.initMem { x.hostState with stackSp := 0x200000fd8 })).mem,
        (clockWrite 0x200000fd8
          (SvmState.ofMemMeta x.initMem { x.hostState with stackSp := 0x200000fd8 })).toMeta) := by
    rw [LowerStackAlloc.Cursor.clock_call]
    have hg : ((0x200000fd8 : UInt64) == 0) = false := by decide
    have hb : (decide ((0x200000fd8 : UInt64).toNat ≥ ACC_MEM_LO.toNat) ||
        (0x200000fd8 : UInt64).toNat % 8 != 0) = false := by decide
    simp only [hg, hb, Bool.false_eq_true, ↓reduceIte]
    rfl
  have hslotLoad :
      loadBytes (clockWrite 0x200000fd8
        (SvmState.ofMemMeta x.initMem { x.hostState with stackSp := 0x200000fd8 })).mem
        0x200000fd8 .b8 = x.hostState.slot := by
    have hld := (LowerStackAlloc.clock_reads 0x200000fd8
      (SvmState.ofMemMeta x.initMem { x.hostState with stackSp := 0x200000fd8 })
      (by decide) (by decide) (by decide)).1
    have h1 : (clockWrite 0x200000fd8
        (SvmState.ofMemMeta x.initMem { x.hostState with stackSp := 0x200000fd8 })).readU64
        0x200000fd8 = x.hostState.slot := by
      change SvmStep.ok _ _ = _ at hld
      injection hld
    rw [← svmState_readU64_eq_loadBytes, h1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [MonoState.init, displacedSource, findDecl, hxsp, bindAll]
  · exact .letCall (by simp [evalRhs, evalAtoms, evalAtom, displacedSource, findDecl,
      MonoEnv.bind, bindAll])
  · exact .letVal (by simp [evalRhs, evalAtoms, evalAtom, MonoEnv.bind, okVal])
  · exact .retFrame (by simp [MonoEnv.bind])
  · exact .casesTake (by simp [casesTarget, selectAlt, MonoEnv.bind, okVal, bindAll])
  · exact .letVal (by simp [evalRhs, evalAtom, litVal])
  · exact .letVal (by
      simp only [evalRhs, evalAtoms, evalAtom, MonoEnv.bind, displacedSource, findDecl, ↓reduceIte]
      change RhsOut.val (okVal (.scalar (0x200001000 - 40)))
        ⟨x.initMem, { x.hostState with stackSp := 0x200001000 - 40 }, 0x200001000 - 40⟩ = _
      rfl)
  · exact .letVal (by simp [evalRhs, MonoEnv.bind, okVal])
  · exact .letVal (by
      simp only [evalRhs, evalAtoms, evalAtom, MonoEnv.bind, ↓reduceIte, sysArgs]
      change (match CompileProofs.solanaSyscallSem.call "sol_get_clock_sysvar"
          ((0x200000fd8 : UInt64), 0, 0, 0, 0) x.initMem
          { x.hostState with stackSp := 0x200000fd8 } with
        | some (r, mem, host) => RhsOut.val (.scalar r) ⟨mem, host, 0x200000fd8⟩
        | none => RhsOut.trap) = _
      rw [hclockCall])
  · exact .letVal (by
      simp only [evalRhs, evalAtoms, evalAtom, MonoEnv.bind, displacedSource, findDecl, ↓reduceIte]
      change RhsOut.val (okVal (.scalar (loadBytes _ 0x200000fd8 .b8))) _ = _
      rw [hslotLoad])
  · exact .letVal (by simp [evalRhs, MonoEnv.bind, okVal])
  · exact .letVal (by
      simp only [evalRhs, evalAtoms, evalAtom, MonoEnv.bind, displacedSource, findDecl, ↓reduceIte]
      change RhsOut.val (.scalar ((x.ptr + x.hostState.slot) &&& 18446744073709551615)) _ = _
      rw [LowerScalar.and_ones])
  · exact .retTop (by simp [MonoEnv.bind, entryCode])

private theorem stepStar_det_cons {m ro s a b} (hs : MonoStep m ro s a)
    (hstar : MonoStepStar m ro s b) : b = s ∨ MonoStepStar m ro a b := by
  cases hstar with
  | refl => exact Or.inl rfl
  | step hs' hrest =>
    cases monoStep_deterministic hs hs'
    exact Or.inr hrest

private theorem displaced_reachable_sp (x : Input) (hxsp : x.initStackSp = 0x200001000)
    (s : MonoState)
    (hr : MonoStepStar (displacedSource 40) [] (MonoState.init (displacedSource 40) x) s) :
    ∀ code env k mc, s = .running code env k mc →
      code = displacedNode6.srcCode → mc.sp = 0x200001000 := by
  obtain ⟨hinit, h01, h12, h23, h34, h45, h56, h67, h78, h89, h9a, hab, hbc⟩ :=
    displaced_step_chain x hxsp
  rw [hinit] at hr
  have hcode6 : displacedNode6.srcCode =
      .letBind 3 (.app `LeanSVM.rawStackAlloc [.var 20, .erased])
        (.letBind 4 (.proj 0 3) (.letBind 5 (.externCall "sol_get_clock_sysvar" [.var 4])
          (.letBind 6 (.app `LeanSVM.rawLoadU64 [.var 4, .erased])
            (.letBind 7 (.proj 0 6)
              (.letBind 8 (.app `UInt64.add [.var 2, .var 7]) (.ret 8)))))) := by
    decide +kernel
  intro code env k mc hs hc
  rw [hcode6] at hc
  rcases stepStar_det_cons h01 hr with rfl | hr
  · cases hs
    simp [displacedEntry] at hc
  rcases stepStar_det_cons h12 hr with rfl | hr
  · cases hs
    simp [fallHelperBody] at hc
  rcases stepStar_det_cons h23 hr with rfl | hr
  · cases hs
    cases hc
  rcases stepStar_det_cons h34 hr with rfl | hr
  · cases hs
    cases hc
  rcases stepStar_det_cons h45 hr with rfl | hr
  · cases hs
    simp [displacedOkArm] at hc
  rcases stepStar_det_cons h56 hr with rfl | hr
  · cases hs
    rfl
  rcases stepStar_det_cons h67 hr with rfl | hr
  · cases hs
    cases hc
  rcases stepStar_det_cons h78 hr with rfl | hr
  · cases hs
    cases hc
  rcases stepStar_det_cons h89 hr with rfl | hr
  · cases hs
    cases hc
  rcases stepStar_det_cons h9a hr with rfl | hr
  · cases hs
    cases hc
  rcases stepStar_det_cons hab hr with rfl | hr
  · cases hs
    cases hc
  rcases stepStar_det_cons hbc hr with rfl | hr
  · cases hs
    cases hc
  cases hr with
  | refl => cases hs
  | step h _ => cases h

private theorem displaced_only_node6_alloc :
    ∀ n ∈ displacedCtx.cert.nodes.toList,
      (LowerStackAlloc.nodeSite? displacedCtx n).isSome = true ∨
      (LowerCursorDisplaced.displacedClockOff? displacedCtx n).isSome = true →
      n = displacedNode6 := by
  have huniq : displacedCtx.cert.nodes.toList.all (fun n =>
      if (LowerStackAlloc.nodeSite? displacedCtx n).isSome ||
          (LowerCursorDisplaced.displacedClockOff? displacedCtx n).isSome then
        decide (n.id = 6)
      else true) = true := by
    decide +kernel
  have hmem6 : ∀ n ∈ displacedCtx.cert.nodes.toList, n.id = 6 → n = displacedNode6 := by
    have hall : displacedCtx.cert.nodes.toList.all (fun n =>
        if n.id == 6 then decide (n.id = displacedNode6.id ∧ n.srcCode = displacedNode6.srcCode ∧
          n.irLoc = displacedNode6.irLoc ∧ n.varMap = displacedNode6.varMap ∧
          n.jpMap = displacedNode6.jpMap ∧ n.rule = displacedNode6.rule ∧
          n.succs = displacedNode6.succs ∧ n.kont = displacedNode6.kont ∧
          n.callDepth? = displacedNode6.callDepth?)
        else true) = true := by
      decide +kernel
    intro n hn hid
    have h1 := List.all_eq_true.mp hall n hn
    simp only [hid, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at h1
    cases n
    cases hdis : displacedNode6 with
    | mk a b c d e f g h' i' =>
      simp only [hdis] at h1
      obtain ⟨h1a, h1b, h1c, h1d, h1e, h1f, h1g, h1h, h1i⟩ := h1
      subst h1b h1c h1d h1e h1f h1g h1h h1i
      have ha : 6 = a := h1a
      subst ha
      subst hid
      rfl
  intro n hn hor
  have h1 := List.all_eq_true.mp huniq n hn
  have hcond : ((LowerStackAlloc.nodeSite? displacedCtx n).isSome ||
      (LowerCursorDisplaced.displacedClockOff? displacedCtx n).isSome) = true :=
    Bool.or_eq_true_iff.mpr hor
  have hid : n.id = 6 := by simpa [hcond] using h1
  exact hmem6 n hn hid

/-- Non-vacuity witness: all 5 premises of `validateLowerProgramABICursorScratch_sound_at`
    hold simultaneously on `displacedEmit` for every runtime input with `initStackSp = 0x200001000`,
    deriving a halted IR execution whose return code, host metadata, and all account/input bytes
    (`≥ ACC_MEM_LO`) match source execution exactly. -/
theorem displacedClock_endToEnd_nonvacuous (x : Input) (hxsp : x.initStackSp = 0x200001000) :
    ∃ z, LowerObservation.IRHalts (displacedTarget (-56) 40) x z ∧
      z.retCode = x.ptr + x.hostState.slot ∧
      observeHost z.finalHost = observeHost x.hostState ∧
      (∀ addr, ACC_MEM_LO.toNat ≤ addr.toNat → z.finalMem addr = x.initMem addr) := by
  have hfrontier : Cursor.ReachableFrontierAt displacedCtx x := by
    intro s hr code env k mc hs n hn hc site hsite d hd hchk
    have hn6 : n = displacedNode6 := displaced_only_node6_alloc n hn (Or.inl (by simp [hsite]))
    subst n
    have hfalse : LowerStackAlloc.checkStackAllocNode displacedCtx displacedNode6 = false := by
      decide +kernel
    rw [hfalse] at hchk
    cases hchk
  have hclock : ReachableDisplacedClockAt displacedPriv displacedCtx x := by
    intro s hr code env k mc hs n hn hc off d hsite hd
    have hn6 : n = displacedNode6 := displaced_only_node6_alloc n hn (Or.inr (by simp [hsite]))
    subst n
    have hd0 : d = 0 := by
      have h6d : displacedNode6.callDepth? = some 0 := by decide +kernel
      exact Option.some.inj (hd.symm.trans h6d)
    have hoff : off = (-56 : Int16) := by
      have h6o : LowerCursorDisplaced.displacedClockOff? displacedCtx displacedNode6 =
          some (-56 : Int16) := by decide +kernel
      rw [hsite] at h6o
      exact Option.some.inj h6o
    subst d
    subst off
    have hsp : mc.sp = 0x200001000 :=
      displaced_reachable_sp x hxsp s hr code env k mc hs hc.symm
    rw [hsp, hxsp]
    refine ⟨by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, ?_, ?_⟩
    · intro p hp
      change 0x200000fd8 ≤ p.toNat ∧ p.toNat < 0x200000fd8 + 40 at hp
      change 0x200000fc8 ≤ p.toNat ∧ p.toNat < 0x200001000
      omega
    · intro p hp
      change 0x200000fc8 ≤ p.toNat ∧ p.toNat < 0x200000fc8 + 40 at hp
      change 0x200000fc8 ≤ p.toNat ∧ p.toNat < 0x200001000
      omega
  have href := validateLowerProgramABICursorScratch_sound_at
    (displacedSource 40) [] (displacedTarget (-56) 40) displacedCert displacedPriv x
    displacedCert_valid
    (fun s _ => displaced_abiScratch_always x hxsp s)
    (fun s _ => displaced_boundaryLoads x s)
    hfrontier hclock
  obtain ⟨hinit, h01, h12, h23, h34, h45, h56, h67, h78, h89, h9a, hab, hbc⟩ :=
    displaced_step_chain x hxsp
  have hhalts : MonoHalts (displacedSource 40) [] x
      ⟨x.ptr + x.hostState.slot,
        (clockWrite 0x200000fd8
          (SvmState.ofMemMeta x.initMem { x.hostState with stackSp := 0x200000fd8 })).mem,
        (clockWrite 0x200000fd8
          (SvmState.ofMemMeta x.initMem { x.hostState with stackSp := 0x200000fd8 })).toMeta⟩ := by
    unfold MonoHalts
    rw [hinit]
    exact .step h01 (.step h12 (.step h23 (.step h34 (.step h45 (.step h56
      (.step h67 (.step h78 (.step h89 (.step h9a (.step hab (.step hbc (.refl _))))))))))))
  obtain ⟨z, hz, hrc, hhost, hmem⟩ := href _ hhalts
  refine ⟨z, hz, hrc.symm, ?_, ?_⟩
  · have hcw := LowerStackAlloc.Cursor.clock_meta 0x200000fd8
      (SvmState.ofMemMeta x.initMem { x.hostState with stackSp := 0x200000fd8 })
    have hobs : observeHost
        (clockWrite 0x200000fd8
          (SvmState.ofMemMeta x.initMem { x.hostState with stackSp := 0x200000fd8 })).toMeta =
        observeHost x.hostState := by
      rw [hcw]
      rfl
    exact hhost.symm.trans hobs
  · intro addr hacc
    have hnot : ¬ displacedPriv x addr := by
      intro hp
      unfold displacedPriv at hp
      have hlo : 0x200001000 < ACC_MEM_LO.toNat := by decide
      omega
    have heq := (hmem addr hnot).symm
    have houtside : ¬ inSpan 0x200000fd8 40 addr := by
      intro hp
      change 0x200000fd8 ≤ addr.toNat ∧ addr.toNat < 0x200000fd8 + 40 at hp
      have hlo : ACC_MEM_LO.toNat = 0x400000000 := by decide
      omega
    have hcwMem := (LowerStackAlloc.clock_frame 0x200000fd8
      (SvmState.ofMemMeta x.initMem { x.hostState with stackSp := 0x200000fd8 })
      (by decide)).1 addr houtside
    exact heq.trans hcwMem

/-! ## Fixture 4: Branched `getClockSlot` displaced clock buffer (inline-zero CSE + hoisted-zero) -/

def branchedClockSource (sz : UInt64 := 40) (hoistZero : Bool := false) : MonoProgram :=
  let okBody : MonoCode :=
    .letBind 16 (.app `LeanSVM.rawLoadU64 [.var 5, .var 11])
      (.cases 16
        [(0, [17, 18],
          if hoistZero then
            .letBind 19 (.app `UInt64.add [.var 2, .var 17]) (.ret 19)
          else
            -- Reuse inline zeroVar `12` via CSE after the clock region!
            .letBind 19 (.app `UInt64.add [.var 17, .var 12])
              (.letBind 20 (.app `UInt64.add [.var 2, .var 19]) (.ret 20)))]
        none)
  let errArm : MonoCode :=
    .letBind 21 (.atom (.lit (.uint64 9))) (.ret 21)
  let cmpCode : MonoCode :=
    if hoistZero then
      .letBind 13 (.app `UInt64.decEq [.var 10, .var 30])
        (.cases 13 [(0, [], errArm), (1, [], okBody)] none)
    else
      .letBind 12 (.atom (.lit (.uint64 0)))
        (.letBind 13 (.app `UInt64.decEq [.var 10, .var 12])
          (.cases 13 [(0, [], errArm), (1, [], okBody)] none))
  let bodyCore : MonoCode :=
    .letBind 3 (.atom (.lit (.uint64 sz)))
      (.letBind 4 (.app `LeanSVM.rawStackAlloc [.var 3, .erased])
        (.cases 4
          [(0, [5, 6],
            .letBind 7 (.externCall "sol_get_clock_sysvar" [.var 5])
              (.letBind 8 (.ctor 0 [.var 7, .erased])
                (.cases 8 [(0, [10, 11], cmpCode)] none)))]
          none))
  let okArm : MonoCode :=
    if hoistZero then
      .letBind 30 (.atom (.lit (.uint64 0))) bodyCore
    else bodyCore
  let entryCode : MonoCode :=
    .letBind 1 (.app `fall [.var 0])
      (.cases 1
        [(0, [2, 22], okArm),
         (1, [23, 24], .letBind 25 (.ctor 1 [.var 23, .erased]) (.ret 25))]
        none)
  { entry := `branchedEntry
    decls := [⟨`branchedEntry, [0], entryCode⟩, ⟨`fall, [10], fallHelperBody⟩] }

def branchedClockTarget (off : Int16 := -56) (sz : UInt64 := 40)
    (hoistZero : Bool := false) (hoistVal : UInt64 := 0) : Program :=
  let bb1Stmts : Array Stmt :=
    if hoistZero then
      #[.loadStack .b8 2 (-16),
        .constImm 30 hoistVal,
        .constImm 3 sz,
        .stackAddr 5 off,
        .syscall (some 7) "sol_get_clock_sysvar" #[5],
        .cmp .eq 13 7 30]
    else
      #[.loadStack .b8 2 (-16),
        .constImm 3 sz,
        .stackAddr 5 off,
        .syscall (some 7) "sol_get_clock_sysvar" #[5],
        .constImm 12 0,
        .cmp .eq 13 7 12]
  let bb5Stmts : Array Stmt :=
    if hoistZero then
      #[.load .b8 17 5 0,
        .binOp .add64 19 2 17]
    else
      #[.load .b8 17 5 0,
        .binOp .add64 19 17 12,
        .binOp .add64 20 2 19]
  let bb5Ret : VReg := if hoistZero then 19 else 20
  { entry := {
      name := "branchedEntry"
      params := #[0]
      isEntry := true
      stackAllocBytes := 56
      blocks := #[
        ⟨0, #[],
          #[.stackAddr 1 (-16), .call (some 14) "fall" #[0, 1]],
          .brCmpImm .eq 14 0 1 #[] 2 #[]⟩,
        ⟨1, #[], bb1Stmts, .brCmpImm .eq 13 0 4 #[] 5 #[]⟩,
        ⟨2, #[], #[.loadStack .b8 23 (-8)], .brCmpImm .eq 23 0 3 #[] 6 #[]⟩,
        ⟨3, #[], #[.constImm 25 Err.customBase], .ret 25⟩,
        ⟨4, #[], #[.constImm 21 9], .ret 21⟩,
        ⟨5, #[], bb5Stmts, .ret bb5Ret⟩,
        ⟨6, #[], #[], .ret 23⟩] }
    helpers := #[fallHelperFunc]
    rodata := ByteArray.empty }

def branchedInlineEmit : Except String LowerEvidence :=
  LowerTrace.emitRaw (branchedClockSource 40 false).entry (branchedClockTarget (-56) 40 false)
    (branchedClockSource 40 false) [] false

def branchedHoistEmit : Except String LowerEvidence :=
  LowerTrace.emitRaw (branchedClockSource 40 true).entry (branchedClockTarget (-56) 40 true)
    (branchedClockSource 40 true) [] false

theorem branchedInline_replay : branchedInlineEmit.isOk = true := by
  decide +kernel

theorem branchedInline_accepted :
    (match branchedInlineEmit with
      | .ok ev => validateLowerProgramABICursorScratch
          (branchedClockSource 40 false) [] (branchedClockTarget (-56) 40 false) ev.lowerCert
      | .error _ => false) = true := by
  decide +kernel

theorem branchedHoist_replay : branchedHoistEmit.isOk = true := by
  decide +kernel

theorem branchedHoist_accepted :
    (match branchedHoistEmit with
      | .ok ev => validateLowerProgramABICursorScratch
          (branchedClockSource 40 true) [] (branchedClockTarget (-56) 40 true) ev.lowerCert
      | .error _ => false) = true := by
  decide +kernel

private def branchedNodeFor (ev : Except String LowerEvidence) (tgt : Program)
    (src : MonoProgram) : Bool :=
  match ev with
  | .ok e =>
    let ctx : LowerCtx := ⟨src, [], tgt, e.lowerCert⟩
    e.lowerCert.nodes.toList.any fun n =>
      (LowerCursorDisplaced.branchedClockSite? ctx n).isSome &&
        LowerCursorDisplacedBranched.checkBranchedClock ctx n
  | .error _ => false

theorem branchedInline_node_accepted :
    branchedNodeFor branchedInlineEmit (branchedClockTarget (-56) 40 false)
      (branchedClockSource 40 false) = true := by
  decide +kernel

theorem branchedHoist_node_accepted :
    branchedNodeFor branchedHoistEmit (branchedClockTarget (-56) 40 true)
      (branchedClockSource 40 true) = true := by
  decide +kernel

theorem branchedOverlap_node_rejected :
    branchedNodeFor branchedInlineEmit (branchedClockTarget (-48) 40 false)
      (branchedClockSource 40 false) = false := by
  decide +kernel

theorem branchedWrongSize_node_rejected :
    branchedNodeFor branchedInlineEmit (branchedClockTarget (-56) 32 false)
      (branchedClockSource 40 false) = false := by
  decide +kernel

theorem branchedForgedHoistZero_node_rejected :
    branchedNodeFor branchedHoistEmit (branchedClockTarget (-56) 40 true 1)
      (branchedClockSource 40 true) = false := by
  decide +kernel

theorem branchedEscapingPtr_node_rejected :
    (match branchedInlineEmit with
      | .ok e =>
        let cert' : LowerCert := { e.lowerCert with
          nodes := e.lowerCert.nodes.map fun n =>
            if n.irLoc == ⟨none, 5, 1⟩ then { n with varMap := (5, .reg 5) :: n.varMap }
            else n }
        let ctx : LowerCtx := ⟨branchedClockSource 40 false, [],
          branchedClockTarget (-56) 40 false, cert'⟩
        cert'.nodes.toList.any fun n =>
          (LowerCursorDisplaced.branchedClockSite? ctx n).isSome &&
            LowerCursorDisplacedBranched.checkBranchedClock ctx n
      | .error _ => true) = false := by
  decide +kernel

/-! ## Fixture 5: Recursive loop preheader with scalar first binding (`LowerCursorHeader`) -/

def recScalarLoopBody : MonoCode :=
  .letBind 20 (.app `UInt8.decLt [.var 10, .var 11])
    (.cases 20
      [(0, [], .ret 10),
       (1, [],
         .letBind 21 (.atom (.lit (.uint8 1)))
           (.letBind 22 (.app `UInt8.add [.var 10, .var 21])
             (.letBind 23 (.app `recScalarLoop [.var 22, .var 11]) (.ret 23))))]
      none)

def recScalarSource : MonoProgram :=
  { entry := `recScalarEntry
    decls := [
      ⟨`recScalarLoop, [10, 11], recScalarLoopBody⟩,
      ⟨`recScalarEntry, [0],
        .letBind 1 (.atom (.lit (.uint8 4)))
          (.letBind 3 (.app `UInt64.toUInt8 [.var 0])
            (.letBind 2 (.app `recScalarLoop [.var 3, .var 1]) (.ret 2)))⟩] }

def recScalarLoopFunc : Func :=
  { name := "recScalarLoop"
    labelPrefix := "recScalarLoop"
    isEntry := false
    params := #[0, 1]
    stackAllocBytes := 0
    blocks := #[
      ⟨0, #[], #[], .jmp 1 #[0, 1]⟩,
      ⟨1, #[2, 3], #[.cmp .ult 4 2 3], .brCmpImm .eq 4 0 2 #[] 3 #[]⟩,
      ⟨2, #[], #[], .ret 2⟩,
      ⟨3, #[], #[.constImm 5 1, .binOp .add64 6 2 5, .constImm 7 255, .binOp .and64 8 6 7],
        .jmp 1 #[8, 3]⟩] }

def recScalarTarget : Program :=
  { entry := {
      name := "recScalarEntry"
      params := #[0]
      isEntry := true
      stackAllocBytes := 0
      blocks := #[
        ⟨0, #[], #[.constImm 1 4, .constImm 3 255, .binOp .and64 4 0 3,
          .call (some 2) "recScalarLoop" #[4, 1]], .ret 2⟩] }
    helpers := #[recScalarLoopFunc]
    rodata := ByteArray.empty }

def recScalarEmit : Except String LowerEvidence :=
  LowerTrace.emitRaw recScalarSource.entry recScalarTarget recScalarSource [] false

theorem recScalar_replay : recScalarEmit.isOk = true := by
  decide +kernel

theorem recScalar_accepted :
    (match recScalarEmit with
      | .ok ev => validateLowerProgramABICursorScratch recScalarSource [] recScalarTarget ev.lowerCert
      | .error _ => false) = true := by
  decide +kernel

theorem recScalar_header_checked :
    (match recScalarEmit with
      | .ok ev =>
        let ctx : LowerCtx := ⟨recScalarSource, [], recScalarTarget, ev.lowerCert⟩
        ev.lowerCert.nodes.toList.any (LowerCursorHeader.checkRecursiveScalarHeader ctx)
      | .error _ => false) = true := by
  decide +kernel

/-- P2 #3 regression: `recScalarEmit` is rejected by legacy `LowerInline.checkRecursiveHeader`
    (and `.allocationCursor`), and accepted specifically via `checkRecursiveScalarHeaderCert`. -/
theorem recScalar_legacyHeader_rejected :
    (match recScalarEmit with
      | .ok ev =>
        let ctx : LowerCtx := ⟨recScalarSource, [], recScalarTarget, ev.lowerCert⟩
        !(ev.lowerCert.nodes.toList.any (LowerInline.checkRecursiveHeader ctx)) &&
          !(validateLowerProgramABI recScalarSource [] recScalarTarget ev.lowerCert .allocationCursor)
      | .error _ => false) = true := by
  decide +kernel

theorem recScalar_badHeaderParam_rejected :
    (match recScalarEmit with
      | .ok ev =>
        let badLoop : Func :=
          { recScalarLoopFunc with
            blocks := #[
              ⟨0, #[], #[], .jmp 1 #[1, 0]⟩,
              ⟨1, #[2, 3], #[.cmp .ult 4 2 3], .brCmpImm .eq 4 0 2 #[] 3 #[]⟩,
              ⟨2, #[], #[], .ret 2⟩,
              ⟨3, #[], #[.constImm 5 1, .binOp .add64 6 2 5, .constImm 7 255, .binOp .and64 8 6 7],
                .jmp 1 #[8, 3]⟩] }
        let badTgt : Program := { recScalarTarget with helpers := #[badLoop] }
        let ctx : LowerCtx := ⟨recScalarSource, [], badTgt, ev.lowerCert⟩
        ev.lowerCert.nodes.toList.any (LowerCursorHeader.checkRecursiveScalarHeader ctx)
      | .error _ => true) = false := by
  decide +kernel

/-! ## P1 regression: exact-frontier `abiClockEmit` and `abiClock56Emit` non-vacuity
    under `validateLowerProgramABICursorScratch_sound_at` with `EmptyPrivate` -/

def abiClockCert : LowerCert :=
  match abiClockEmit with
  | .ok ev => ev.lowerCert
  | .error _ => ⟨#[], 0, #[]⟩

def abiClock56Cert : LowerCert :=
  match abiClock56Emit with
  | .ok ev => ev.lowerCert
  | .error _ => ⟨#[], 0, #[]⟩

theorem abiClock_no_displacedClockOff :
    let ctx : LowerCtx := ⟨abiClockSource, [], abiClockTarget, abiClockCert⟩
    ctx.cert.nodes.toList.all (fun n => (LowerCursorDisplaced.displacedClockOff? ctx n).isNone) = true ∧
      validateLowerProgramABICursorScratch abiClockSource [] abiClockTarget abiClockCert = true ∧
      checkNoScratch ctx = true ∧
      ctx.cert.nodes.toList.all (fun n =>
        match LowerStackAlloc.nodeSite? ctx n with
        | some site =>
          (n.callDepth? == some 0) &&
            (signExt16 site.off + UInt64.ofNat (align8 site.bytes) == 0) &&
            match n.srcCode with
            | .letBind 3 (.app fn [.lit (.uint64 40), .erased]) _ => fn == `LeanSVM.rawStackAlloc
            | _ => false
        | none => true) = true := by
  decide +kernel

theorem abiClock56_no_displacedClockOff :
    let ctx : LowerCtx := ⟨abiClock56Source, [], abiClock56Target, abiClock56Cert⟩
    ctx.cert.nodes.toList.all (fun n => (LowerCursorDisplaced.displacedClockOff? ctx n).isNone) = true ∧
      validateLowerProgramABICursorScratch abiClock56Source [] abiClock56Target abiClock56Cert = true ∧
      checkNoScratch ctx = true ∧
      ctx.cert.nodes.toList.all (fun n =>
        match LowerStackAlloc.nodeSite? ctx n with
        | some site =>
          (n.callDepth? == some 0) &&
            (signExt16 site.off + UInt64.ofNat (align8 site.bytes) == 0) &&
            match n.srcCode with
            | .letBind 3 (.app fn [.lit (.uint64 56), .erased]) _ => fn == `LeanSVM.rawStackAlloc
            | _ => false
        | none => true) = true := by
  decide +kernel

private def emptyPriv : Input → Ptr → Prop := fun _ _ => False

private theorem emptyPrivate_boundaryLoads (ctx : LowerCtx) (x : Input) (ms : MonoState) :
    LowerCursorDisplaced.BoundaryLoadsOutsidePrivate ctx
      { x with privateRegion := emptyPriv x } ms := by
  intro _
  refine ⟨LowerMemory.loadsOutsidePrivate_no_private _ (fun _ h => h) ms, ?_, ?_⟩
  · intro _ _ _ _ _ mc p len _ _ _
    have hbv : ∀ k q, LowerSyscallFraming.BytesVisible (fun _ => False) q k := by
      intro k
      induction k with
      | zero =>
        intro _
        trivial
      | succ k ih =>
        intro q
        exact ⟨fun hf => hf, ih (q + 1)⟩
    have hall : ∀ n q, LowerSyscallFraming.SlicesVisible (fun _ => False)
        (SvmState.ofMemMeta mc.mem mc.host) q n := by
      intro n
      induction n with
      | zero =>
        intro _
        trivial
      | succ n ih =>
        intro q
        exact ⟨fun _ _ hf => hf, fun _ _ hf => hf, hbv _ _, ih _⟩
    exact hall len.toNat p
  · intro _ _ _ _ _ _ mc _ callArgs rv mem host mem2 _ _ _ hm hcall
    have hmeq : mem2 = mc.mem := funext fun a => (hm a id).symm
    subst hmeq
    exact ⟨mem, hcall, fun _ _ => rfl⟩

private theorem exactFrontier_step_chain (sz a : UInt64)
    (hgz : (a == 0) = false)
    (hgb : (decide (a.toNat ≥ ACC_MEM_LO.toNat) || a.toNat % 8 != 0) = false)
    (hne : a ≠ 0) (hlo : a.toNat < ACC_MEM_LO.toNat) (hmod : a.toNat % 8 = 0)
    (hal : (0x200001000 : UInt64) - (sz + 7 &&& 18446744073709551608) = a)
    (x : Input) (hxsp : x.initStackSp = 0x200001000) :
    let entryCode : MonoCode :=
      .letBind 1 (.app `okHelper [.var 0])
        (.letBind 2 (.proj 0 1)
          (.letBind 3 (.app `LeanSVM.rawStackAlloc [.lit (.uint64 sz), .erased])
            (.letBind 4 (.proj 0 3)
              (.letBind 5 (.externCall "sol_get_clock_sysvar" [.var 4])
                (.letBind 6 (.app `LeanSVM.rawLoadU64 [.var 4, .erased])
                  (.letBind 7 (.proj 0 6)
                    (.letBind 8 (.app `UInt64.add [.var 2, .var 7])
                      (.ret 8))))))))
    let m : MonoProgram := ⟨`entry, [⟨`entry, [0], entryCode⟩, ⟨`okHelper, [10], okHelperBody⟩]⟩
    let mc0 : MonoMach := ⟨x.initMem, x.hostState, 0x200001000⟩
    let env0 : MonoEnv := MonoEnv.empty.bind 0 (.scalar x.ptr)
    let env1 : MonoEnv := MonoEnv.empty.bind 10 (.scalar x.ptr)
    let env1b : MonoEnv := env1.bind 11 (okVal (.scalar x.ptr))
    let kCall : MonoKont := [.call 1 (.letBind 2 (.proj 0 1)
      (.letBind 3 (.app `LeanSVM.rawStackAlloc [.lit (.uint64 sz), .erased])
        (.letBind 4 (.proj 0 3)
          (.letBind 5 (.externCall "sol_get_clock_sysvar" [.var 4])
            (.letBind 6 (.app `LeanSVM.rawLoadU64 [.var 4, .erased])
              (.letBind 7 (.proj 0 6)
                (.letBind 8 (.app `UInt64.add [.var 2, .var 7]) (.ret 8)))))))) env0]
    let env3 : MonoEnv := env0.bind 1 (okVal (.scalar x.ptr))
    let env4 : MonoEnv := env3.bind 2 (.scalar x.ptr)
    let mc1 : MonoMach := { mc0 with sp := a, host := { mc0.host with stackSp := a } }
    let env5 : MonoEnv := env4.bind 3 (okVal (.scalar a))
    let env6 : MonoEnv := env5.bind 4 (.scalar a)
    let t1 := clockWrite a (SvmState.ofMemMeta mc1.mem mc1.host)
    let mc2 : MonoMach := ⟨t1.mem, t1.toMeta, a⟩
    let env7 : MonoEnv := env6.bind 5 (.scalar 0)
    let env8 : MonoEnv := env7.bind 6 (okVal (.scalar x.hostState.slot))
    let env9 : MonoEnv := env8.bind 7 (.scalar x.hostState.slot)
    let env10 : MonoEnv := env9.bind 8 (.scalar (x.ptr + x.hostState.slot))
    let s0 : MonoState := .running entryCode env0 [] mc0
    let s1 : MonoState := .running okHelperBody env1 kCall mc0
    let s2 : MonoState := .running (.ret 11) env1b kCall mc0
    let s3 : MonoState := .running (.letBind 2 (.proj 0 1)
      (.letBind 3 (.app `LeanSVM.rawStackAlloc [.lit (.uint64 sz), .erased])
        (.letBind 4 (.proj 0 3)
          (.letBind 5 (.externCall "sol_get_clock_sysvar" [.var 4])
            (.letBind 6 (.app `LeanSVM.rawLoadU64 [.var 4, .erased])
              (.letBind 7 (.proj 0 6)
                (.letBind 8 (.app `UInt64.add [.var 2, .var 7]) (.ret 8)))))))) env3 [] mc0
    let s4 : MonoState := .running (.letBind 3 (.app `LeanSVM.rawStackAlloc [.lit (.uint64 sz), .erased])
      (.letBind 4 (.proj 0 3)
        (.letBind 5 (.externCall "sol_get_clock_sysvar" [.var 4])
          (.letBind 6 (.app `LeanSVM.rawLoadU64 [.var 4, .erased])
            (.letBind 7 (.proj 0 6)
              (.letBind 8 (.app `UInt64.add [.var 2, .var 7]) (.ret 8))))))) env4 [] mc0
    let s5 : MonoState := .running (.letBind 4 (.proj 0 3)
      (.letBind 5 (.externCall "sol_get_clock_sysvar" [.var 4])
        (.letBind 6 (.app `LeanSVM.rawLoadU64 [.var 4, .erased])
          (.letBind 7 (.proj 0 6)
            (.letBind 8 (.app `UInt64.add [.var 2, .var 7]) (.ret 8)))))) env5 [] mc1
    let s6 : MonoState := .running (.letBind 5 (.externCall "sol_get_clock_sysvar" [.var 4])
      (.letBind 6 (.app `LeanSVM.rawLoadU64 [.var 4, .erased])
        (.letBind 7 (.proj 0 6)
          (.letBind 8 (.app `UInt64.add [.var 2, .var 7]) (.ret 8))))) env6 [] mc1
    let s7 : MonoState := .running (.letBind 6 (.app `LeanSVM.rawLoadU64 [.var 4, .erased])
      (.letBind 7 (.proj 0 6)
        (.letBind 8 (.app `UInt64.add [.var 2, .var 7]) (.ret 8)))) env7 [] mc2
    let s8 : MonoState := .running (.letBind 7 (.proj 0 6)
      (.letBind 8 (.app `UInt64.add [.var 2, .var 7]) (.ret 8))) env8 [] mc2
    let s9 : MonoState := .running (.letBind 8 (.app `UInt64.add [.var 2, .var 7]) (.ret 8)) env9 [] mc2
    let s10 : MonoState := .running (.ret 8) env10 [] mc2
    let s11 : MonoState := .halted ⟨x.ptr + x.hostState.slot, mc2.mem, mc2.host⟩
    MonoState.init m x = s0 ∧
    MonoStep m [] s0 s1 ∧ MonoStep m [] s1 s2 ∧ MonoStep m [] s2 s3 ∧
    MonoStep m [] s3 s4 ∧ MonoStep m [] s4 s5 ∧ MonoStep m [] s5 s6 ∧
    MonoStep m [] s6 s7 ∧ MonoStep m [] s7 s8 ∧ MonoStep m [] s8 s9 ∧
    MonoStep m [] s9 s10 ∧ MonoStep m [] s10 s11 := by
  dsimp only
  have hclockCall :
      CompileProofs.solanaSyscallSem.call "sol_get_clock_sysvar"
        (a, 0, 0, 0, 0) x.initMem
        { x.hostState with stackSp := a } =
      some (0, (clockWrite a
        (SvmState.ofMemMeta x.initMem { x.hostState with stackSp := a })).mem,
        (clockWrite a
          (SvmState.ofMemMeta x.initMem { x.hostState with stackSp := a })).toMeta) := by
    rw [LowerStackAlloc.Cursor.clock_call]
    simp only [hgz, hgb, Bool.false_eq_true, ↓reduceIte]
    rfl
  have hslotLoad :
      loadBytes (clockWrite a
        (SvmState.ofMemMeta x.initMem { x.hostState with stackSp := a })).mem
        a .b8 = x.hostState.slot := by
    have hld := (LowerStackAlloc.clock_reads a
      (SvmState.ofMemMeta x.initMem { x.hostState with stackSp := a })
      hne hlo hmod).1
    have h1 : (clockWrite a
        (SvmState.ofMemMeta x.initMem { x.hostState with stackSp := a })).readU64
        a = x.hostState.slot := by
      change SvmStep.ok _ _ = _ at hld
      injection hld
    rw [← svmState_readU64_eq_loadBytes, h1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [MonoState.init, findDecl, bindAll, hxsp]
  · exact .letCall (by simp [evalRhs, evalAtoms, evalAtom, MonoEnv.bind, findDecl, bindAll])
  · exact .letVal (by simp [evalRhs, evalAtoms, evalAtom, MonoEnv.bind, okVal])
  · exact .retFrame (by simp [MonoEnv.bind])
  · exact .letVal (by simp [evalRhs, MonoEnv.bind, okVal])
  · exact .letVal (by
      simp only [evalRhs, evalAtoms, evalAtom, litVal, findDecl]
      change RhsOut.val (okVal (.scalar (0x200001000 - (sz + 7 &&& 18446744073709551608))))
        ⟨x.initMem,
          { x.hostState with stackSp := 0x200001000 - (sz + 7 &&& 18446744073709551608) },
          0x200001000 - (sz + 7 &&& 18446744073709551608)⟩ = _
      rw [hal])
  · exact .letVal (by simp [evalRhs, MonoEnv.bind, okVal])
  · exact .letVal (by
      simp only [evalRhs, evalAtoms, evalAtom, MonoEnv.bind, ↓reduceIte, sysArgs]
      change (match CompileProofs.solanaSyscallSem.call "sol_get_clock_sysvar"
          (a, 0, 0, 0, 0) x.initMem { x.hostState with stackSp := a } with
        | some (r, mem, host) => RhsOut.val (.scalar r) ⟨mem, host, a⟩
        | none => RhsOut.trap) = _
      rw [hclockCall])
  · exact .letVal (by
      simp only [evalRhs, evalAtoms, evalAtom, MonoEnv.bind, findDecl, ↓reduceIte]
      change RhsOut.val (okVal (.scalar (loadBytes _ a .b8))) _ = _
      rw [hslotLoad])
  · exact .letVal (by simp [evalRhs, MonoEnv.bind, okVal])
  · exact .letVal (by
      simp only [evalRhs, evalAtoms, evalAtom, MonoEnv.bind, findDecl, ↓reduceIte]
      change RhsOut.val (.scalar ((x.ptr + x.hostState.slot) &&& 18446744073709551615)) _ = _
      rw [LowerScalar.and_ones])
  · exact .retTop (by simp [MonoEnv.bind, entryCode])

private theorem exactFrontier_reachable_sp (sz a : UInt64)
    (hgz : (a == 0) = false)
    (hgb : (decide (a.toNat ≥ ACC_MEM_LO.toNat) || a.toNat % 8 != 0) = false)
    (hne : a ≠ 0) (hlo : a.toNat < ACC_MEM_LO.toNat) (hmod : a.toNat % 8 = 0)
    (hal : (0x200001000 : UInt64) - (sz + 7 &&& 18446744073709551608) = a)
    (hsz : sz = 40 ∨ sz = 56) (x : Input) (hxsp : x.initStackSp = 0x200001000) :
    let m : MonoProgram := if sz == 40 then abiClockSource else abiClock56Source
    ∀ s, MonoStepStar m [] (MonoState.init m x) s →
      ∀ code env k mc, s = .running code env k mc →
        (∃ body, code = .letBind 3 (.app `LeanSVM.rawStackAlloc [.lit (.uint64 sz), .erased]) body) →
        mc.sp = x.initStackSp := by
  have hm : (if sz == 40 then abiClockSource else abiClock56Source) =
      ⟨`entry, [⟨`entry, [0],
        .letBind 1 (.app `okHelper [.var 0])
          (.letBind 2 (.proj 0 1)
            (.letBind 3 (.app `LeanSVM.rawStackAlloc [.lit (.uint64 sz), .erased])
              (.letBind 4 (.proj 0 3)
                (.letBind 5 (.externCall "sol_get_clock_sysvar" [.var 4])
                  (.letBind 6 (.app `LeanSVM.rawLoadU64 [.var 4, .erased])
                    (.letBind 7 (.proj 0 6)
                      (.letBind 8 (.app `UInt64.add [.var 2, .var 7]) (.ret 8))))))))⟩,
        ⟨`okHelper, [10], okHelperBody⟩]⟩ := by
    rcases hsz with rfl | rfl
    · rfl
    · rfl
  dsimp only
  rw [hm]
  obtain ⟨hinit, h01, h12, h23, h34, h45, h56, h67, h78, h89, h9a, hab⟩ :=
    exactFrontier_step_chain sz a hgz hgb hne hlo hmod hal x hxsp
  intro s hr code env k mc hs ⟨body, hcode⟩
  rw [hinit] at hr
  rcases stepStar_det_cons h01 hr with rfl | hr
  · cases hs
    cases hcode
  rcases stepStar_det_cons h12 hr with rfl | hr
  · cases hs
    simp [okHelperBody] at hcode
  rcases stepStar_det_cons h23 hr with rfl | hr
  · cases hs
    cases hcode
  rcases stepStar_det_cons h34 hr with rfl | hr
  · cases hs
    cases hcode
  rcases stepStar_det_cons h45 hr with rfl | hr
  · cases hs
    exact hxsp.symm
  rcases stepStar_det_cons h56 hr with rfl | hr
  · cases hs
    cases hcode
  rcases stepStar_det_cons h67 hr with rfl | hr
  · cases hs
    cases hcode
  rcases stepStar_det_cons h78 hr with rfl | hr
  · cases hs
    cases hcode
  rcases stepStar_det_cons h89 hr with rfl | hr
  · cases hs
    cases hcode
  rcases stepStar_det_cons h9a hr with rfl | hr
  · cases hs
    cases hcode
  rcases stepStar_det_cons hab hr with rfl | hr
  · cases hs
    cases hcode
  cases hr with
  | refl => cases hs
  | step h _ => cases h

/-- Non-vacuity witness for exact-frontier 40B `abiClockEmit` under
    `validateLowerProgramABICursorScratch_sound_at` with `emptyPriv` (Astra P1 regression). -/
theorem abiClock_cursorScratch_nonvacuous (x : Input) (hxsp : x.initStackSp = 0x200001000) :
    ∃ z, LowerObservation.IRHalts abiClockTarget x z ∧
      z.retCode = x.ptr + x.hostState.slot ∧
      observeHost z.finalHost = observeHost x.hostState ∧
      (∀ addr, ACC_MEM_LO.toNat ≤ addr.toNat → z.finalMem addr = x.initMem addr) := by
  let ctx : LowerCtx := ⟨abiClockSource, [], abiClockTarget, abiClockCert⟩
  have hcheck := abiClock_no_displacedClockOff
  have hfrontier : Cursor.ReachableFrontierAt ctx x := by
    intro s hr code env k mc hs n hn hc site hsite d hd _
    have h1 := List.all_eq_true.mp hcheck.2.2.2 n hn
    dsimp only [ctx] at hsite
    rw [hsite] at h1
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    have hd0 : d = 0 := Option.some.inj (hd.symm.trans h1.1.1)
    subst d
    have hcode : ∃ body, code = .letBind 3 (.app `LeanSVM.rawStackAlloc [.lit (.uint64 40), .erased]) body := by
      have h2 := h1.2
      rw [hc] at h2
      split at h2
      · next _ fn body =>
        have hfn : fn = `LeanSVM.rawStackAlloc := beq_iff_eq.mp h2
        exact ⟨body, by rw [hfn]⟩
      · cases h2
    have hsp := exactFrontier_reachable_sp 40 0x200000fd8
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (Or.inl rfl) x hxsp s hr code env k mc hs hcode
    rw [hsp, hxsp, UInt64.add_assoc, h1.1.2]
    rfl
  have hclock : ReachableDisplacedClockAt emptyPriv ctx x := by
    intro s _ code env k mc _ n hn _ off d hsite _
    have hnone := List.all_eq_true.mp hcheck.1 n hn
    rw [hsite] at hnone
    cases hnone
  have href := validateLowerProgramABICursorScratch_sound_at
    abiClockSource [] abiClockTarget abiClockCert emptyPriv x
    hcheck.2.1
    (fun s _ => checkNoScratch_sound hcheck.2.2.1 _ s)
    (fun s _ => emptyPrivate_boundaryLoads ctx x s)
    hfrontier hclock
  obtain ⟨hinit, h01, h12, h23, h34, h45, h56, h67, h78, h89, h9a, hab⟩ :=
    exactFrontier_step_chain 40 0x200000fd8
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) x hxsp
  have hhalts : MonoHalts abiClockSource [] x
      ⟨x.ptr + x.hostState.slot,
        (clockWrite 0x200000fd8
          (SvmState.ofMemMeta x.initMem { x.hostState with stackSp := 0x200000fd8 })).mem,
        (clockWrite 0x200000fd8
          (SvmState.ofMemMeta x.initMem { x.hostState with stackSp := 0x200000fd8 })).toMeta⟩ := by
    unfold MonoHalts
    dsimp only [abiClockSource, abiClockEntry]
    rw [hinit]
    exact .step h01 (.step h12 (.step h23 (.step h34 (.step h45 (.step h56
      (.step h67 (.step h78 (.step h89 (.step h9a (.step hab (.refl _)))))))))))
  obtain ⟨z, hz, hrc, hhost, hmem⟩ := href _ hhalts
  refine ⟨z, hz, hrc.symm, ?_, ?_⟩
  · have hcw := LowerStackAlloc.Cursor.clock_meta 0x200000fd8
      (SvmState.ofMemMeta x.initMem { x.hostState with stackSp := 0x200000fd8 })
    have hobs : observeHost
        (clockWrite 0x200000fd8
          (SvmState.ofMemMeta x.initMem { x.hostState with stackSp := 0x200000fd8 })).toMeta =
        observeHost x.hostState := by
      rw [hcw]
      rfl
    exact hhost.symm.trans hobs
  · intro addr hacc
    have heq := (hmem addr (fun h => h)).symm
    have houtside : ¬ inSpan 0x200000fd8 40 addr := by
      intro hp
      change 0x200000fd8 ≤ addr.toNat ∧ addr.toNat < 0x200000fd8 + 40 at hp
      have hlo : ACC_MEM_LO.toNat = 0x400000000 := by decide
      omega
    have hcwMem := (LowerStackAlloc.clock_frame 0x200000fd8
      (SvmState.ofMemMeta x.initMem { x.hostState with stackSp := 0x200000fd8 })
      (by decide)).1 addr houtside
    exact heq.trans hcwMem

/-- Non-vacuity witness for exact-frontier 56B `abiClock56Emit` under
    `validateLowerProgramABICursorScratch_sound_at` with `emptyPriv` (Astra P1 regression). -/
theorem abiClock56_cursorScratch_nonvacuous (x : Input) (hxsp : x.initStackSp = 0x200001000) :
    ∃ z, LowerObservation.IRHalts abiClock56Target x z ∧
      z.retCode = x.ptr + x.hostState.slot ∧
      observeHost z.finalHost = observeHost x.hostState ∧
      (∀ addr, ACC_MEM_LO.toNat ≤ addr.toNat → z.finalMem addr = x.initMem addr) := by
  let ctx : LowerCtx := ⟨abiClock56Source, [], abiClock56Target, abiClock56Cert⟩
  have hcheck := abiClock56_no_displacedClockOff
  have hfrontier : Cursor.ReachableFrontierAt ctx x := by
    intro s hr code env k mc hs n hn hc site hsite d hd _
    have h1 := List.all_eq_true.mp hcheck.2.2.2 n hn
    dsimp only [ctx] at hsite
    rw [hsite] at h1
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    have hd0 : d = 0 := Option.some.inj (hd.symm.trans h1.1.1)
    subst d
    have hcode : ∃ body, code = .letBind 3 (.app `LeanSVM.rawStackAlloc [.lit (.uint64 56), .erased]) body := by
      have h2 := h1.2
      rw [hc] at h2
      split at h2
      · next _ fn body =>
        have hfn : fn = `LeanSVM.rawStackAlloc := beq_iff_eq.mp h2
        exact ⟨body, by rw [hfn]⟩
      · cases h2
    have hsp := exactFrontier_reachable_sp 56 0x200000fc8
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (Or.inr rfl) x hxsp s hr code env k mc hs hcode
    rw [hsp, hxsp, UInt64.add_assoc, h1.1.2]
    rfl
  have hclock : ReachableDisplacedClockAt emptyPriv ctx x := by
    intro s _ code env k mc _ n hn _ off d hsite _
    have hnone := List.all_eq_true.mp hcheck.1 n hn
    rw [hsite] at hnone
    cases hnone
  have href := validateLowerProgramABICursorScratch_sound_at
    abiClock56Source [] abiClock56Target abiClock56Cert emptyPriv x
    hcheck.2.1
    (fun s _ => checkNoScratch_sound hcheck.2.2.1 _ s)
    (fun s _ => emptyPrivate_boundaryLoads ctx x s)
    hfrontier hclock
  obtain ⟨hinit, h01, h12, h23, h34, h45, h56, h67, h78, h89, h9a, hab⟩ :=
    exactFrontier_step_chain 56 0x200000fc8
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) x hxsp
  have hhalts : MonoHalts abiClock56Source [] x
      ⟨x.ptr + x.hostState.slot,
        (clockWrite 0x200000fc8
          (SvmState.ofMemMeta x.initMem { x.hostState with stackSp := 0x200000fc8 })).mem,
        (clockWrite 0x200000fc8
          (SvmState.ofMemMeta x.initMem { x.hostState with stackSp := 0x200000fc8 })).toMeta⟩ := by
    unfold MonoHalts
    dsimp only [abiClock56Source, abiClock56Entry]
    rw [hinit]
    exact .step h01 (.step h12 (.step h23 (.step h34 (.step h45 (.step h56
      (.step h67 (.step h78 (.step h89 (.step h9a (.step hab (.refl _)))))))))))
  obtain ⟨z, hz, hrc, hhost, hmem⟩ := href _ hhalts
  refine ⟨z, hz, hrc.symm, ?_, ?_⟩
  · have hcw := LowerStackAlloc.Cursor.clock_meta 0x200000fc8
      (SvmState.ofMemMeta x.initMem { x.hostState with stackSp := 0x200000fc8 })
    have hobs : observeHost
        (clockWrite 0x200000fc8
          (SvmState.ofMemMeta x.initMem { x.hostState with stackSp := 0x200000fc8 })).toMeta =
        observeHost x.hostState := by
      rw [hcw]
      rfl
    exact hhost.symm.trans hobs
  · intro addr hacc
    have heq := (hmem addr (fun h => h)).symm
    have houtside : ¬ inSpan 0x200000fc8 40 addr := by
      intro hp
      change 0x200000fc8 ≤ addr.toNat ∧ addr.toNat < 0x200000fc8 + 40 at hp
      have hlo : ACC_MEM_LO.toNat = 0x400000000 := by decide
      omega
    have hcwMem := (LowerStackAlloc.clock_frame 0x200000fc8
      (SvmState.ofMemMeta x.initMem { x.hostState with stackSp := 0x200000fc8 })
      (by decide)).1 addr houtside
    exact heq.trans hcwMem

end LeanSVM.Compiler.LowerTraceCursorABIRegression

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerTraceCursorABIRegression."

#print axioms LeanSVM.Compiler.LowerTraceCursorABIRegression.abiClock_cursor_accepted
#print axioms LeanSVM.Compiler.LowerTraceCursorABIRegression.abiClock56_cursor_accepted
#print axioms LeanSVM.Compiler.LowerTraceCursorABIRegression.abiClock_cursorScratch_nonvacuous
#print axioms LeanSVM.Compiler.LowerTraceCursorABIRegression.abiClock56_cursorScratch_nonvacuous
#print axioms LeanSVM.Compiler.LowerTraceCursorABIRegression.recScalar_legacyHeader_rejected
#print axioms LeanSVM.Compiler.LowerTraceCursorABIRegression.displacedClock_accepted
#print axioms LeanSVM.Compiler.LowerTraceCursorABIRegression.displacedClock_node6_accepted
#print axioms LeanSVM.Compiler.LowerTraceCursorABIRegression.overlapOutSlot_node6_rejected
#print axioms LeanSVM.Compiler.LowerTraceCursorABIRegression.wrongSize_node6_rejected
#print axioms LeanSVM.Compiler.LowerTraceCursorABIRegression.forgedFact_node6_rejected
#print axioms LeanSVM.Compiler.LowerTraceCursorABIRegression.escapingClockPtr_node6_rejected
#print axioms LeanSVM.Compiler.LowerTraceCursorABIRegression.displacedClock_endToEnd_nonvacuous
#print axioms LeanSVM.Compiler.LowerTraceCursorABIRegression.branchedInline_accepted
#print axioms LeanSVM.Compiler.LowerTraceCursorABIRegression.branchedHoist_accepted
#print axioms LeanSVM.Compiler.LowerTraceCursorABIRegression.branchedOverlap_node_rejected
#print axioms LeanSVM.Compiler.LowerTraceCursorABIRegression.branchedForgedHoistZero_node_rejected
#print axioms LeanSVM.Compiler.LowerTraceCursorABIRegression.branchedEscapingPtr_node_rejected
#print axioms LeanSVM.Compiler.LowerTraceCursorABIRegression.recScalar_accepted
#print axioms LeanSVM.Compiler.LowerTraceCursorABIRegression.recScalar_header_checked
#print axioms LeanSVM.Compiler.LowerTraceCursorABIRegression.recScalar_badHeaderParam_rejected
#print axioms LeanSVM.Compiler.LowerABIEndToEnd.validateLowerProgramABI_stackAlloc_sound_at
#print axioms LeanSVM.Compiler.LowerABIEndToEnd.validateLowerProgramABICursorScratch_sound_at
#print axioms LeanSVM.Compiler.LowerABIEndToEnd.validateLowerProgramABI_sound
