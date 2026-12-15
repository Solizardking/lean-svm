/-
  LeanSVM.Verify.CalleeLinkDepth
  Depth-Indexed Program Registry `Π` & Rely-Guarantee Reentrant Multi-Program CPI (`lean-svm#76` Part 1):

  1. **Program Registry (`ProgramRegistry`) & Step-Indexed Handler (`depthCpiHandler`)**:
     - `MAX_INSTRUCTION_STACK_DEPTH = 5` (`Fin 5` depth bound matching Agave's stack-depth limit).
     - `depthCpiHandler Π d fallback`: at `d = 0`, delegates to `fallback` (`defaultCpiHandler` or
       caller-supplied fallback). At `d + 1`, looks up `Π (memReadPubkey mem inv.progKeyPtr)`:
       when registered, resolves metas, marshals callee `SvmState` WITH forwarded caller sysvars
       (`slot`, `epochStartTimestamp`, `epoch`, `leaderScheduleEpoch`, `unixTimestamp`, `rent`,
       `txDataAllocated`) and nested `cpiHandler := depthCpiHandler Π d fallback`, runs `callee ACC_MEM_LO`,
       validates `cpiDirectDiffValid`, and commits via `commitCpiCalleeWritable`.
  2. **Rely-Guarantee Depth-Induction Theorem (`depthCpiHandler_preserves_inv`)**:
     - If `fallback` preserves `Inv` and every registered program in `Π` preserves `Inv` whenever its
       own nested CPI handler preserves `Inv`, then `depthCpiHandler Π d fallback` preserves `Inv`
       for EVERY depth `d : Nat` (including `d : Fin 5` and arbitrary reentrant callbacks).
     - Includes `programPreservesCpiInv_of_state_inv` lifting state-level rely-guarantee triples.
  3. **Kernel-Checked Witnesses (`decide +kernel`)**:
     - Sysvar-forwarding witness (`slot = 42, unixTimestamp = 1700000000` observed via `sysGetClock`).
     - Depth-2 reentrant CPI witness (`progA -> progB -> progA` at `d = 2`, both observing `slot = 42`
       and `unixTimestamp = 1700000000` and committing updated state cleanly).

  Pure Lean 4 kernel (`[propext, Classical.choice, Quot.sound]`), zero gaps, kernel-checked witnesses.
-/
import LeanSVM.Verify.CalleeLink
import LeanSVM.Verify.Harness
import LeanSVM.Verify.Hygiene

namespace LeanSVM.Verify.CalleeLinkDepth

open LeanSVM
open LeanSVM.Verify.Harness

/-! ===========================================================================
    SECTION 1: PROGRAM REGISTRY & STEP-INDEXED `depthCpiHandler`
    =========================================================================== -/

/-- Agave `MAX_INSTRUCTION_STACK_DEPTH = 5` (top-level + up to 4 nested CPI levels). -/
abbrev MAX_INSTRUCTION_STACK_DEPTH : Nat := 5

/-- Partial map from program IDs to concrete `SvmProgram` (`Ptr → SolanaM Unit`) entrypoints. -/
abbrev ProgramRegistry := Pubkey → Option (Ptr → SolanaM Unit)

/-- Step-indexed multi-program CPI handler with depth budget `d` and sysvar forwarding.
    At `d = 0`, delegates to `fallback`. At `d + 1`, dispatches registered callees in `Π` with
    caller sysvars forwarded via `marshalCpiCalleeStateWith` and nested handler
    `depthCpiHandler Π d fallback`. -/
def depthCpiHandler (reg : ProgramRegistry) : Nat → VerifyCpiHandler → VerifyCpiHandler
  | 0, fallback => fallback
  | d + 1, fallback => fun mem inv =>
    let calleeId := memReadPubkey mem inv.progKeyPtr
    match reg calleeId with
    | none => fallback mem inv
    | some callee =>
      if !cpiMetasResolveOk mem inv then (1, mem)
      else
        match marshalCpiCalleeStateWith calleeId mem inv (depthCpiHandler reg d fallback) with
        | none => (1, mem)
        | some cs =>
          match callee ACC_MEM_LO cs with
          | .ok () cs' =>
            if cpiDirectDiffValid (cs'.cpiBaselineMem.getD cs.mem) cs'.mem
                (pubkeyToBytes calleeId) cs.cpiBaselineSlots then
              (0, commitCpiCalleeWritable mem inv cs')
            else (1, mem)
          | .err _ _ => (1, mem)

/-- `Fin MAX_INSTRUCTION_STACK_DEPTH` (`Fin 5`) specialization of `depthCpiHandler`. -/
def depthCpiHandlerFin (reg : ProgramRegistry) (d : Fin MAX_INSTRUCTION_STACK_DEPTH)
    (fallback : VerifyCpiHandler := defaultCpiHandler) : VerifyCpiHandler :=
  depthCpiHandler reg d.val fallback

/-- Install `depthCpiHandler reg d fallback` and register `linked` programs for `.committed` writeback. -/
def withDepthCpi (s : SvmState) (reg : ProgramRegistry) (d : Nat)
    (linked : List Pubkey := []) (fallback : VerifyCpiHandler := defaultCpiHandler) : SvmState :=
  { s with
    cpiHandler := depthCpiHandler reg d fallback
    linkedCalleeProgs := linked.map pubkeyToBytes ++ s.linkedCalleeProgs }

theorem depthCpiHandler_zero (reg : ProgramRegistry) (fallback : VerifyCpiHandler) :
    depthCpiHandler reg 0 fallback = fallback := rfl

theorem depthCpiHandler_fallback (reg : ProgramRegistry) (d : Nat) (fallback : VerifyCpiHandler)
    (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (hNone : reg (memReadPubkey mem inv.progKeyPtr) = none) :
    depthCpiHandler reg (d + 1) fallback mem inv = fallback mem inv := by
  unfold depthCpiHandler
  simp [hNone]

theorem depthCpiHandler_callee_ok (reg : ProgramRegistry) (d : Nat) (fallback : VerifyCpiHandler)
    (mem proposedMem : UInt64 → UInt8) (inv : CpiInvocation) (callee : Ptr → SolanaM Unit)
    (hReg : reg (memReadPubkey mem inv.progKeyPtr) = some callee)
    (hOk : depthCpiHandler reg (d + 1) fallback mem inv = (0, proposedMem)) :
    ∃ cs cs',
      marshalCpiCalleeStateWith (memReadPubkey mem inv.progKeyPtr) mem inv
        (depthCpiHandler reg d fallback) = some cs ∧
      callee ACC_MEM_LO cs = .ok () cs' ∧
      proposedMem = commitCpiCalleeWritable mem inv cs' ∧
      cs.slot = inv.slot ∧
      cs.epochStartTimestamp = inv.epochStartTimestamp ∧
      cs.epoch = inv.epoch ∧
      cs.leaderScheduleEpoch = inv.leaderScheduleEpoch ∧
      cs.unixTimestamp = inv.unixTimestamp ∧
      cs.rent = inv.rent := by
  unfold depthCpiHandler at hOk
  dsimp only at hOk
  rw [hReg] at hOk
  dsimp only at hOk
  cases hRes : cpiMetasResolveOk mem inv with
  | false => simp [hRes] at hOk
  | true =>
    simp only [hRes, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOk
    cases hM : marshalCpiCalleeStateWith (memReadPubkey mem inv.progKeyPtr) mem inv
        (depthCpiHandler reg d fallback) with
    | none =>
      rw [hM] at hOk
      cases hOk
    | some cs =>
      rw [hM] at hOk
      dsimp only at hOk
      cases hRun : callee ACC_MEM_LO cs with
      | err _ _ =>
        rw [hRun] at hOk
        cases hOk
      | ok u cs' =>
        cases u
        rw [hRun] at hOk
        dsimp only at hOk
        split at hOk
        · obtain ⟨hSlot, hETs, hEp, hLdr, hUTs, hRent⟩ := marshalCpiCalleeStateWith_sysvars hM
          exact ⟨cs, cs', rfl, hRun, (Prod.mk.inj hOk).2.symm, hSlot, hETs, hEp, hLdr, hUTs, hRent⟩
        · cases hOk

theorem depthCpiHandler_preserves_readonly (reg : ProgramRegistry) (d : Nat)
    (fallback : VerifyCpiHandler) (mem proposedMem : UInt64 → UInt8) (inv : CpiInvocation)
    (callee : Ptr → SolanaM Unit)
    (hReg : reg (memReadPubkey mem inv.progKeyPtr) = some callee)
    (hOk : depthCpiHandler reg (d + 1) fallback mem inv = (0, proposedMem))
    (x : UInt64)
    (hOwnerOut : ∀ info ∈ inv.infos, cpiMetaAllowsWrite mem inv info = true →
      ¬ inSpanNat info.ownerPtr 32 x)
    (hInfoLenOut : ∀ info ∈ inv.infos, cpiMetaAllowsWrite mem inv info = true →
      ¬ inSpanNat (info.infoPtr + 16) 8 x)
    (hLamLenOut : ∀ info ∈ inv.infos, cpiMetaAllowsWrite mem inv info = true →
      ¬ inSpanNat (info.lamportsPtr + 8) 8 x)
    (hDataOut : ∀ info ∈ inv.infos, cpiMetaAllowsWrite mem inv info = true →
      ¬ inSpanNat info.dataPtr info.dataLen.toNat x)
    (hLamOut : ∀ info ∈ inv.infos, cpiMetaAllowsWrite mem inv info = true →
      ¬ inSpan info.lamportsPtr 8 x) :
    proposedMem x = mem x := by
  obtain ⟨_, cs', _, _, rfl, _⟩ :=
    depthCpiHandler_callee_ok reg d fallback mem proposedMem inv callee hReg hOk
  exact commitCpiCalleeWritable_preserves_outside mem inv cs' x
    hOwnerOut hInfoLenOut hLamLenOut hDataOut hLamOut

/-! ===========================================================================
    SECTION 2: RELY-GUARANTEE DEPTH-INDUCTION THEOREM
    =========================================================================== -/

/-- A `VerifyCpiHandler` preserves public memory invariant `Inv` whenever committed CPIs (`rc = 0`)
    map `Inv mem` to `Inv proposedMem`. -/
def HandlerPreservesInv (Inv : (UInt64 → UInt8) → Prop) (h : VerifyCpiHandler) : Prop :=
  ∀ mem inv proposedMem, Inv mem → h mem inv = (0, proposedMem) → Inv proposedMem

/-- Rely-Guarantee condition for a registered program `p` at `calleeId`: assuming its nested
    `innerCpi` preserves `Inv`, any valid marshaled execution committed via
    `commitCpiCalleeWritable` preserves `Inv`. -/
def ProgramPreservesCpiInv (Inv : (UInt64 → UInt8) → Prop)
    (calleeId : Pubkey) (p : Ptr → SolanaM Unit) : Prop :=
  ∀ innerCpi, HandlerPreservesInv Inv innerCpi →
    ∀ mem inv cs cs',
      Inv mem →
      memReadPubkey mem inv.progKeyPtr = calleeId →
      cpiMetasResolveOk mem inv = true →
      marshalCpiCalleeStateWith calleeId mem inv innerCpi = some cs →
      p ACC_MEM_LO cs = .ok () cs' →
      cpiDirectDiffValid (cs'.cpiBaselineMem.getD cs.mem) cs'.mem
        (pubkeyToBytes calleeId) cs.cpiBaselineSlots = true →
      Inv (commitCpiCalleeWritable mem inv cs')

/-- Bridge from a state-level Rely-Guarantee `SvmProgram` specification (plus marshal/writeback
    invariance of `Inv`) to `ProgramPreservesCpiInv`. -/
theorem programPreservesCpiInv_of_state_inv
    (Inv : (UInt64 → UInt8) → Prop) (calleeId : Pubkey) (p : Ptr → SolanaM Unit)
    (hMarshalInv : ∀ mem inv innerCpi cs,
      Inv mem → marshalCpiCalleeStateWith calleeId mem inv innerCpi = some cs → Inv cs.mem)
    (hProgramSpec : ∀ s s',
      HandlerPreservesInv Inv s.cpiHandler →
      Inv s.mem →
      p ACC_MEM_LO s = .ok () s' →
      Inv s'.mem)
    (hCommitInv : ∀ mem inv cs',
      Inv mem → Inv cs'.mem → Inv (commitCpiCalleeWritable mem inv cs')) :
    ProgramPreservesCpiInv Inv calleeId p := by
  intro innerCpi hInner mem inv cs cs' hInv _ _ hMar hRun _
  have hCsMem : Inv cs.mem := hMarshalInv mem inv innerCpi cs hInv hMar
  have hHandler : HandlerPreservesInv Inv cs.cpiHandler := by
    rw [(marshalCpiCalleeStateWith_elim hMar).2.2.2.2.2]
    exact hInner
  exact hCommitInv mem inv cs' hInv (hProgramSpec cs cs' hHandler hCsMem hRun)

/-- **RELY-GUARANTEE DEPTH-INDUCTION THEOREM (`depthCpiHandler_preserves_inv`)**:
    If `fallback` preserves `Inv` and every program `p` registered in `Π` satisfies
    `ProgramPreservesCpiInv Inv calleeId p`, then for EVERY step depth `d : Nat` (covering
    arbitrary reentrant callbacks), `depthCpiHandler Π d fallback` preserves `Inv`. -/
theorem depthCpiHandler_preserves_inv
    (reg : ProgramRegistry) (Inv : (UInt64 → UInt8) → Prop) (fallback : VerifyCpiHandler)
    (hFallback : HandlerPreservesInv Inv fallback)
    (hReg : ∀ calleeId p, reg calleeId = some p → ProgramPreservesCpiInv Inv calleeId p) :
    ∀ d : Nat, HandlerPreservesInv Inv (depthCpiHandler reg d fallback)
  | 0 => hFallback
  | d + 1 => by
    have ih : HandlerPreservesInv Inv (depthCpiHandler reg d fallback) :=
      depthCpiHandler_preserves_inv reg Inv fallback hFallback hReg d
    intro mem inv proposedMem hInv hCall
    cases hLookup : reg (memReadPubkey mem inv.progKeyPtr) with
    | none =>
      rw [depthCpiHandler_fallback reg d fallback mem inv hLookup] at hCall
      exact hFallback mem inv proposedMem hInv hCall
    | some callee =>
      unfold depthCpiHandler at hCall
      dsimp only at hCall
      rw [hLookup] at hCall
      dsimp only at hCall
      cases hRes : cpiMetasResolveOk mem inv with
      | false => simp [hRes] at hCall
      | true =>
        simp only [hRes, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hCall
        cases hM : marshalCpiCalleeStateWith (memReadPubkey mem inv.progKeyPtr) mem inv
            (depthCpiHandler reg d fallback) with
        | none =>
          rw [hM] at hCall
          cases hCall
        | some cs =>
          rw [hM] at hCall
          dsimp only at hCall
          cases hRun : callee ACC_MEM_LO cs with
          | err _ _ =>
            rw [hRun] at hCall
            cases hCall
          | ok u cs' =>
            cases u
            rw [hRun] at hCall
            dsimp only at hCall
            split at hCall
            · rename_i hDiff
              have hProp : proposedMem = commitCpiCalleeWritable mem inv cs' :=
                (Prod.mk.inj hCall).2.symm
              rw [hProp]
              exact hReg (memReadPubkey mem inv.progKeyPtr) callee hLookup
                (depthCpiHandler reg d fallback) ih mem inv cs cs'
                hInv rfl hRes hM hRun hDiff
            · cases hCall

/-- `Fin MAX_INSTRUCTION_STACK_DEPTH` (`Fin 5`) corollary of `depthCpiHandler_preserves_inv`. -/
theorem depthCpiHandler_preserves_inv_fin5
    (reg : ProgramRegistry) (Inv : (UInt64 → UInt8) → Prop) (fallback : VerifyCpiHandler)
    (hFallback : HandlerPreservesInv Inv fallback)
    (hReg : ∀ calleeId p, reg calleeId = some p → ProgramPreservesCpiInv Inv calleeId p)
    (d : Fin MAX_INSTRUCTION_STACK_DEPTH) :
    HandlerPreservesInv Inv (depthCpiHandlerFin reg d fallback) :=
  depthCpiHandler_preserves_inv reg Inv fallback hFallback hReg d.val

/-! ===========================================================================
    SECTION 3: KERNEL-CHECKED CONCRETE WITNESSES (`decide +kernel`)
    =========================================================================== -/

private def wCallerId : Pubkey := testPubkey 0x10
private def wProgAId  : Pubkey := testPubkey 0xA1
private def wProgBId  : Pubkey := testPubkey 0xB2
private def wAccAKey  : Pubkey := testPubkey 0xA2
private def wAccBKey  : Pubkey := testPubkey 0xB3

/-- Callee program that reads `Clock` via `sysGetClock` and writes `(slot, unixTimestamp)` into
    its writable owned account `acc` at data offsets `0` and `8`. -/
private def wClockCalleeProg (input : Ptr) : SolanaM Unit := do
  let (acc, _ix, _progId) ← Input.parseStrict1 input
  let clkPtr ← stackAlloc 40
  let rc ← sysGetClock clkPtr
  SolanaM.require (rc == 0) Err.customBase
  let obsSlot ← loadU64 clkPtr 0
  let obsTs ← loadU64 clkPtr 32
  AccountView.writeDataU64 acc 0 obsSlot
  AccountView.writeDataU64 acc 8 obsTs

/-- Caller program for Witness 1: invokes `calleeProg` passing writable `acc`. -/
private def w1CallerProg (input : Ptr) : SolanaM Unit := do
  let (calleeProg, acc, _ix, _progId) ← Input.parseStrict2 input
  let buf ← stackAlloc 128
  CPI.writeMeta buf acc 1 0
  CPI.writeAccountInfo (buf + 16) acc
  CPI.writeInstruction (buf + 72) (AccountView.keyPtr calleeProg) buf 1 (buf + 112) 0
  let rc ← sysInvokeSignedC (buf + 72) (buf + 16) 1 0 0
  SolanaM.require (rc == 0) Err.customBase

private def w1Registry : ProgramRegistry := fun pk =>
  if pk == wProgAId then some wClockCalleeProg else none

private def w1Tx : HarnessTx :=
  { programId := wCallerId
    slot := 42
    unixTimestamp := 1700000000
    accounts :=
      [ { key := wProgAId, executable := true },
        { key := wAccAKey, owner := wProgAId, lamports := 1000,
          data := bytesOfList (u64LeBytes 0 ++ u64LeBytes 0), isWritable := true } ]
    cpiHandler := depthCpiHandler w1Registry 1 defaultCpiHandler }

private def w1Check : Bool :=
  match w1Tx.run w1CallerProg with
  | .ok () s' =>
    let pAcc := accPtrAt w1Tx 1
    readAccDataU64 s' pAcc 0 == 42 && readAccDataU64 s' pAcc 8 == 1700000000
  | .err _ _ => false

/-- **Witness 1 (Sysvar Forwarding)**: caller at `slot = 42, unixTimestamp = 1700000000` invokes
    linked callee via `depthCpiHandler`, observing `slot = 42` and `unixTimestamp = 1700000000`. -/
theorem witness1_sysvar_forwarding : w1Check = true := by
  decide +kernel

/-- Program A (reentrant): on 4 accounts `[progB, accA, accB, progA]`, invokes `progB`.
    On 1 account `[accA]` (reentrant callback from `progB`), calls `sysGetClock` and writes
    `(slot, unixTimestamp)` into `accA`. -/
private def w2ProgA (input : Ptr) : SolanaM Unit := do
  let n ← Input.numAccounts input
  if n == 1 then
    wClockCalleeProg input
  else
    let (progB, accA, accB, progA, _ix, _progId) ← Input.parseStrict4 input
    let buf ← stackAlloc 256
    CPI.writeMeta buf accA 1 0
    CPI.writeMeta (buf + 16) accB 1 0
    CPI.writeMeta (buf + 32) progA 0 0
    CPI.writeAccountInfo (buf + 48) accA
    CPI.writeAccountInfo (buf + 104) accB
    CPI.writeAccountInfo (buf + 160) progA
    CPI.writeInstruction (buf + 216) (AccountView.keyPtr progB) buf 3 buf 0
    let rc ← sysInvokeSignedC (buf + 216) (buf + 48) 3 0 0
    SolanaM.require (rc == 0) Err.customBase

/-- Program B (depth 1): calls `sysGetClock`, writes `(slot, unixTimestamp)` into its owned
    account `accB`, then reentrantly invokes `progA` passing writable `accA`. -/
private def w2ProgB (input : Ptr) : SolanaM Unit := do
  let (accA, accB, progA, _ix, _progId) ← Input.parseStrict3 input
  let clkPtr ← stackAlloc 40
  let rcClk ← sysGetClock clkPtr
  SolanaM.require (rcClk == 0) Err.customBase
  let obsSlot ← loadU64 clkPtr 0
  let obsTs ← loadU64 clkPtr 32
  AccountView.writeDataU64 accB 0 obsSlot
  AccountView.writeDataU64 accB 8 obsTs
  let buf ← stackAlloc 128
  CPI.writeMeta buf accA 1 0
  CPI.writeAccountInfo (buf + 16) accA
  CPI.writeInstruction (buf + 72) (AccountView.keyPtr progA) buf 1 (buf + 112) 0
  let rcCpi ← sysInvokeSignedC (buf + 72) (buf + 16) 1 0 0
  SolanaM.require (rcCpi == 0) Err.customBase

private def w2Registry : ProgramRegistry := fun pk =>
  if pk == wProgAId then some w2ProgA
  else if pk == wProgBId then some w2ProgB
  else none

private def w2Tx : HarnessTx :=
  { programId := wProgAId
    slot := 42
    unixTimestamp := 1700000000
    accounts :=
      [ { key := wProgBId, executable := true },
        { key := wAccAKey, owner := wProgAId, lamports := 1000,
          data := bytesOfList (u64LeBytes 0 ++ u64LeBytes 0), isWritable := true },
        { key := wAccBKey, owner := wProgBId, lamports := 1000,
          data := bytesOfList (u64LeBytes 0 ++ u64LeBytes 0), isWritable := true },
        { key := wProgAId, executable := true } ] }

private def w2Check : Bool :=
  let (s0, input) := w2Tx.build
  let sInit := withDepthCpi s0 w2Registry 2 [wProgBId]
  match w2ProgA input sInit with
  | .ok () s' =>
    let pA := accPtrAt w2Tx 1
    let pB := accPtrAt w2Tx 2
    readAccDataU64 s' pA 0 == 42 && readAccDataU64 s' pA 8 == 1700000000 &&
    readAccDataU64 s' pB 0 == 42 && readAccDataU64 s' pB 8 == 1700000000
  | .err _ _ => false

/-- **Witness 2 (Depth-2 Reentrant CPI `A -> B -> A`)**: Program A invokes Program B which
    reentrantly invokes Program A at depth 2 with `depthCpiHandler w2Registry 2`, both observing
    `slot = 42, unixTimestamp = 1700000000` and committing updated state cleanly. -/
theorem witness2_reentrant_depth2 : w2Check = true := by
  decide +kernel

/-- Non-breaking variant of `marshalCpiCalleeStateWith` that propagates the caller's
    `linkedCalleeProgs` (plus optional `extraLinked` program IDs) into the callee `SvmState`. -/
def marshalCpiCalleeStateWithLinked (calleeProgId : Pubkey) (caller : SvmState)
    (inv : CpiInvocation) (innerCpi : VerifyCpiHandler)
    (extraLinked : List (List UInt8) := []) : Option SvmState :=
  (marshalCpiCalleeStateWith calleeProgId caller.mem inv innerCpi).map fun cs =>
    { cs with linkedCalleeProgs := extraLinked ++ caller.linkedCalleeProgs }

theorem marshalCpiCalleeStateWithLinked_linked (calleeProgId : Pubkey) (caller : SvmState)
    (inv : CpiInvocation) (innerCpi : VerifyCpiHandler)
    (extraLinked : List (List UInt8)) (cs : SvmState)
    (h : marshalCpiCalleeStateWithLinked calleeProgId caller inv innerCpi extraLinked = some cs) :
    cs.linkedCalleeProgs = extraLinked ++ caller.linkedCalleeProgs := by
  unfold marshalCpiCalleeStateWithLinked at h
  cases hM : marshalCpiCalleeStateWith calleeProgId caller.mem inv innerCpi with
  | none => simp [hM] at h
  | some cs0 =>
    simp only [hM, Option.map_some, Option.some.injEq] at h
    subst h
    rfl

theorem marshalCpiCalleeStateWithLinked_sysvars (calleeProgId : Pubkey) (caller : SvmState)
    (inv : CpiInvocation) (innerCpi : VerifyCpiHandler)
    (extraLinked : List (List UInt8)) (cs : SvmState)
    (h : marshalCpiCalleeStateWithLinked calleeProgId caller inv innerCpi extraLinked = some cs) :
    ∃ cs0, marshalCpiCalleeStateWith calleeProgId caller.mem inv innerCpi = some cs0 ∧
      cs.mem = cs0.mem ∧ cs.cpiHandler = cs0.cpiHandler ∧
      cs.slot = inv.slot ∧ cs.unixTimestamp = inv.unixTimestamp ∧ cs.rent = inv.rent := by
  unfold marshalCpiCalleeStateWithLinked at h
  cases hM : marshalCpiCalleeStateWith calleeProgId caller.mem inv innerCpi with
  | none => simp [hM] at h
  | some cs0 =>
    simp only [hM, Option.map_some, Option.some.injEq] at h
    subst h
    obtain ⟨hSlot, _, _, _, hUTs, hRent⟩ := marshalCpiCalleeStateWith_sysvars hM
    exact ⟨cs0, rfl, rfl, rfl, hSlot, hUTs, hRent⟩

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM
  (Hygiene.auditNamespace "LeanSVM.Verify.CalleeLinkDepth.")

end LeanSVM.Verify.CalleeLinkDepth
