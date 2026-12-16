/-
  LeanSVM.Compiler.ExecutionContractRegression
  Milestone M9 (`#169` / `lean-svm#73`) kernel-checked regression witnesses:
  1. Concrete Agave-serialized transaction input satisfying `RuntimeInputContract`.
  2. `.ok` witness (`constOkEntry` / `constOkMono`) committing via `commitTx`.
  3. `.programError` witness (`err7Entry` / `err7Mono`, nonzero exit code `7`) rolling back
     `Chain` atomically.
  4. `.runtimeAbort` witness (`failingCpiEntry` / `failingCpiMono`, failing `sol_invoke_signed_c`
     trapping in `Mono` and rolling back `Chain` atomically under `TransactionRefinement`).
  5. Namespace hygiene audits on both `ExecutionContract` and `ExecutionContractRegression`.
-/
import LeanSVM.Compiler.ExecutionContract

namespace LeanSVM.Compiler.ExecutionContractRegression

open LeanSVM
open LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics
open LeanSVM.Compiler.EntrypointSemantics
open LeanSVM.Compiler.ExecutionContract
open LeanSVM.Verify

/-! ## 1. Concrete Serialized Transaction & `RuntimeInputContract` Witness -/

def sampleProgId : Pubkey := ⟨1, 0, 0, 0⟩

def sampleAcctKey : Pubkey := ⟨2, 0, 0, 0⟩

def sampleChain : Chain :=
  { accts := fun _ => none
    keysConsistent := by
      intro _ _ h
      cases h }

def sampleMetas : List TxAccMeta := []

def sampleSigners : List Pubkey := []

def sampleIx : ByteArray := ByteArray.empty

def sampleState : SvmState :=
  serializeTx sampleChain sampleMetas sampleSigners sampleIx sampleProgId

def samplePrivateRegion : UInt64 → Prop :=
  fun addr => addr.toNat < STACK_MEM_HI.toNat

def sampleInput : Input :=
  Input.ofSvmState ACC_MEM_LO sampleState sampleState.stackSp 0 samplePrivateRegion

/-- Concrete serialized transaction satisfies `RuntimeInputContract`. -/
theorem sampleContract : RuntimeInputContract sampleInput sampleState := by
  refine RuntimeInputContract.of_serializeTx
    sampleChain sampleMetas sampleSigners sampleIx sampleProgId 0 samplePrivateRegion
    (by decide) ?_ ?_ ?_
  · intro m hm
    cases hm
  · decide
  · intro addr hPriv
    have hStack : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    exact Nat.lt_trans hPriv hStack

/-! ## 2. Success (`.ok`) Witness -/

theorem ok_sourceCorrespondenceOn :
    SourceCorrespondenceOn RuntimeInputContract constOkEntry constOkMono [] :=
  sourceCorrespondence_restrict constOkEntry_correspondence

theorem ok_transactionRefinement :
    TransactionRefinement sampleProgId constOkEntry constOkMono [] :=
  transactionRefinement_of_sourceCorrespondenceOn ok_sourceCorrespondenceOn

theorem ok_concrete_witness :
    MonoOutcome constOkMono [] sampleInput (.ok sampleState) ∧
    applyOutcome sampleChain sampleMetas sampleSigners (.ok sampleState) =
      commitTx sampleChain sampleMetas sampleSigners sampleState ∧
    executeChainTxn sampleChain sampleProgId constOkEntry sampleMetas sampleSigners sampleIx =
      commitTx sampleChain sampleMetas sampleSigners sampleState := by
  refine ⟨⟨⟨0, sampleInput.initMem, sampleInput.hostState⟩, constOkMono_halts sampleInput, ?_⟩,
    rfl, rfl⟩
  exact OutputRep.of_exact rfl sampleContract.inputRep.2.2 sampleContract.inputRep.1

/-! ## 3. Ordinary Nonzero Program Error (`.programError`) Witness -/

/-- Entrypoint failing with ordinary nonzero error code `7`. -/
def err7Entry : Entrypoint := fun _ => SolanaM.fail 7

/-- Matching Mono program returning `SvmStep.err 7`. -/
def err7Mono : MonoProgram :=
  mkProg (.letBind 1 (.atom (.lit (.uint64 7)))
    (.letBind 2 (.ctor 1 [.var 1, .erased]) (.ret 2)))

theorem err7Mono_wf : MonoWF err7Mono :=
  checkMonoProgram_sound err7Mono (by decide)

theorem err7Entry_run (ptr : Ptr) (s : SvmState) :
    SolanaM.runEntry (err7Entry ptr) s = (7, s) := rfl

theorem err7Mono_halts (x : Input) :
    MonoHalts err7Mono [] x ⟨7, x.initMem, x.hostState⟩ := by
  refine .step (.letVal rfl) ?_
  refine .step (.letVal rfl) ?_
  exact .step (.retTop rfl) (.refl _)

theorem err7_correspondence : SourceCorrespondence err7Entry err7Mono [] := by
  intro x s hInput code s' hRun
  rw [err7Entry_run] at hRun
  have hPair := Prod.mk.inj hRun
  rcases hPair with ⟨hCode, hState⟩
  subst code
  subst s'
  exact ⟨_, err7Mono_halts x, OutputRep.of_exact rfl hInput.2.2 hInput.1⟩

theorem err7_sourceCorrespondenceOn :
    SourceCorrespondenceOn RuntimeInputContract err7Entry err7Mono [] :=
  sourceCorrespondence_restrict err7_correspondence

theorem err7_transactionRefinement :
    TransactionRefinement sampleProgId err7Entry err7Mono [] :=
  transactionRefinement_of_sourceCorrespondenceOn err7_sourceCorrespondenceOn

theorem err7_concrete_witness :
    MonoOutcome err7Mono [] sampleInput (.programError 7 sampleState) ∧
    applyOutcome sampleChain sampleMetas sampleSigners (.programError 7 sampleState) =
      sampleChain ∧
    executeChainTxn sampleChain sampleProgId err7Entry sampleMetas sampleSigners sampleIx =
      sampleChain := by
  refine ⟨⟨by decide, ⟨7, sampleInput.initMem, sampleInput.hostState⟩,
    err7Mono_halts sampleInput, ?_⟩, ?_, rfl⟩
  · exact OutputRep.of_exact rfl sampleContract.inputRep.2.2 sampleContract.inputRep.1
  · exact rejected_transaction_atomic sampleChain sampleMetas sampleSigners
      (.programError 7 sampleState) trivial

/-! ## 4. Failing CPI Runtime Abort (`.runtimeAbort`) Witness -/

/-- Entrypoint invoking `sol_invoke_signed_c` with null `ixPtr = 0` (always fails with `.err 1`). -/
def failingCpiEntry : Entrypoint := fun _ => do
  let _ ← sysInvokeSignedC 0 0 0 0 0
  pure ()

/-- Matching Mono program invoking `externCall "sol_invoke_signed_c"` with all-zero arguments. -/
def failingCpiMono : MonoProgram :=
  mkProg (.letBind 1 (.atom (.lit (.uint64 0)))
    (.letBind 2 (.externCall "sol_invoke_signed_c"
      [.var 1, .var 1, .var 1, .var 1, .var 1])
      (.ret 2)))

theorem failingCpiMono_wf : MonoWF failingCpiMono :=
  checkMonoProgram_sound failingCpiMono (by decide)

theorem failingCpiEntry_err (ptr : Ptr) (s : SvmState) :
    failingCpiEntry ptr s = .err 1 s := rfl

theorem failingCpiMono_traps (x : Input) : MonoTraps failingCpiMono [] x := by
  unfold MonoTraps
  refine .step (.letVal rfl) ?_
  have hFail :
      sysInvokeSignedC 0 0 0 0 0 (SvmState.ofMemMeta x.initMem x.hostState) =
        .err 1 (SvmState.ofMemMeta x.initMem x.hostState) := rfl
  have hArgs :
      evalAtoms ((MonoEnv.empty.bind 0 (.scalar x.ptr)).bind 1 (.scalar 0))
        [.var 1, .var 1, .var 1, .var 1, .var 1] =
        some [.scalar 0, .scalar 0, .scalar 0, .scalar 0, .scalar 0] := rfl
  have hSem := syscall_error_semantics failingCpiMono []
    ((MonoEnv.empty.bind 0 (.scalar x.ptr)).bind 1 (.scalar 0)) []
    ⟨x.initMem, x.hostState, x.initStackSp⟩ 2
    [.var 1, .var 1, .var 1, .var 1, .var 1] (.ret 2)
    0 0 0 0 0 1 (SvmState.ofMemMeta x.initMem x.hostState) (fun _ => pure ())
    hArgs hFail sampleChain sampleMetas sampleSigners
  exact .step hSem.2.1 (.refl _)

/-- Failing CPI satisfies `TransactionRefinement`: `SolanaM` rejects with `.programError 1`,
    `Mono` aborts with `.runtimeAbort`, and both atomically leave `Chain` unchanged. -/
theorem failingCpi_transactionRefinement :
    TransactionRefinement sampleProgId failingCpiEntry failingCpiMono [] := by
  intro c metas signers ix x sPre _
  refine ⟨.runtimeAbort, failingCpiMono_traps x, ?_, ?_⟩
  · simp [failingCpiEntry_err, outcomeOfSvmStep, ExecutionOutcome.txEquiv]
  · simp [applyOutcome, executeChainTxn, failingCpiEntry_err]

theorem failingCpi_concrete_witness :
    MonoOutcome failingCpiMono [] sampleInput .runtimeAbort ∧
    applyOutcome sampleChain sampleMetas sampleSigners .runtimeAbort = sampleChain ∧
    executeChainTxn sampleChain sampleProgId failingCpiEntry sampleMetas sampleSigners sampleIx =
      sampleChain := by
  refine ⟨failingCpiMono_traps sampleInput, ?_, rfl⟩
  exact rejected_transaction_atomic sampleChain sampleMetas sampleSigners .runtimeAbort trivial

/-! ## 5. Mutating Writable-Account Witness (`SourceCorrespondenceOn` Observes Mutation) -/

/-- Writable account initialized with 1-byte data `[0x11]`. -/
def mutAcct : ChainAcct :=
  { key := sampleAcctKey
    owner := sampleProgId
    lamports := 1000
    data := ByteArray.mk #[0x11] }

/-- Chain containing the single writable account `mutAcct`. -/
def mutChain : Chain :=
  { accts := fun k => if k == sampleAcctKey then some mutAcct else none
    keysConsistent := by
      intro k a h
      by_cases hk : k = sampleAcctKey
      · subst hk
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
        subst h
        rfl
      · have hNe : (k == sampleAcctKey) = false := beq_false_of_ne hk
        simp [hNe] at h }

def mutMetas : List TxAccMeta :=
  [{ key := sampleAcctKey, isWritable := true }]

/-- Serialized transaction for `mutChain` initialized at sBPF v3's `sbpfInitStackSp`. -/
def mutState : SvmState :=
  serializeTxWithCpiSp mutChain mutMetas [] sampleIx sampleProgId defaultCpiHandler sbpfInitStackSp

def mutInput : Input :=
  Input.ofSvmState ACC_MEM_LO mutState mutState.stackSp 0 samplePrivateRegion

/-- Offset of account 0's first data byte relative to the serialized input buffer `ptr`. -/
def acct0Data0Off : UInt64 := 8 + ABI.accDataOffset

/-- Concrete serialized writable-account transaction satisfies `RuntimeInputContract`. -/
theorem mutContract : RuntimeInputContract mutInput mutState := by
  refine RuntimeInputContract.of_serializeTxWithCpiSp
    mutChain mutMetas [] sampleIx sampleProgId defaultCpiHandler sbpfInitStackSp 0
    samplePrivateRegion sbpfInitStackSp_geometry (by decide) ?_ ?_ ?_
  · intro m hm
    cases hm with
    | head => decide
    | tail _ hTail => cases hTail
  · decide
  · intro addr hPriv
    have hStack : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    exact Nat.lt_trans hPriv hStack

/-- Entrypoint mutating byte 0 of account 0's data buffer to `val`. -/
def writeByteEntry (val : UInt8) : Entrypoint :=
  fun ptr => rawStoreU8 (ptr + acct0Data0Off) val

/-- Matching Mono program mutating byte 0 of account 0's data buffer via `LeanSVM.rawStoreU8`. -/
def writeByteMono (val : UInt8) : MonoProgram :=
  mkProg
    (.letBind 1 (.atom (.lit (.uint64 acct0Data0Off)))
      (.letBind 2 (.app `UInt64.add [.var 0, .var 1])
        (.letBind 3 (.atom (.lit (.uint64 val.toUInt64)))
          (.letBind 4 (.app `LeanSVM.rawStoreU8 [.var 2, .var 3, .erased])
            (.ret 4)))))

theorem writeByteMono_wf : MonoWF (writeByteMono 0x42) :=
  checkMonoProgram_sound (writeByteMono 0x42) (by decide)

theorem writeByteEntry_run (val : UInt8) (ptr : Ptr) (s : SvmState) :
    SolanaM.runEntry (writeByteEntry val ptr) s =
      (0, s.writeU8 (ptr + acct0Data0Off) val) := rfl

private theorem storeBytes_b1_eq_writeU8_mem (mem : UInt64 → UInt8) (addr : UInt64) (val : UInt8) :
    LeanSVM.Compiler.Proofs.storeBytes mem addr .b1 val.toUInt64 =
      fun a => if a = addr then val else mem a := by
  funext a
  unfold LeanSVM.Compiler.Proofs.storeBytes LeanSVM.Compiler.Proofs.writeByte
  have hVal : val.toUInt64.toUInt8 = val := by
    apply UInt8.toNat_inj.mp
    have hLt : val.toNat < 256 := val.toNat_lt
    simp only [UInt64.toNat_toUInt8, UInt8.toNat_toUInt64]
    exact Nat.mod_eq_of_lt hLt
  by_cases ha : a = addr
  · subst ha
    simp [hVal]
  · have hBeq : (a == addr) = false := beq_false_of_ne ha
    simp [ha, hBeq]

theorem writeByteMono_halts (val : UInt8) (x : Input) :
    MonoHalts (writeByteMono val) [] x
      ⟨0, fun a => if a = x.ptr + acct0Data0Off then val else x.initMem a, x.hostState⟩ := by
  have hMask : (x.ptr + acct0Data0Off) &&& 18446744073709551615 = x.ptr + acct0Data0Off := by
    apply UInt64.eq_of_toBitVec_eq
    exact BitVec.and_allOnes
  refine .step (.letVal rfl) ?_
  refine .step (.letVal rfl) ?_
  refine .step (.letVal rfl) ?_
  refine .step (.letVal (x := okVal .erased)
    (mc' := { mem := LeanSVM.Compiler.Proofs.storeBytes x.initMem (x.ptr + acct0Data0Off) .b1
                val.toUInt64,
              host := x.hostState, sp := x.initStackSp }) ?_) ?_
  · change RhsOut.val (okVal .erased)
      { mem := LeanSVM.Compiler.Proofs.storeBytes x.initMem
          ((x.ptr + acct0Data0Off) &&& 18446744073709551615) .b1 val.toUInt64,
        host := x.hostState, sp := x.initStackSp } = _
    rw [hMask]
  · rw [storeBytes_b1_eq_writeU8_mem]
    exact .step (.retTop rfl) (.refl _)

theorem writeByte_sourceCorrespondenceOn (val : UInt8) :
    SourceCorrespondenceOn RuntimeInputContract (writeByteEntry val) (writeByteMono val) [] := by
  intro x s hInput _ code s' hRun
  rw [writeByteEntry_run] at hRun
  have hPair := Prod.mk.inj hRun
  rcases hPair with ⟨hCode, hState⟩
  subst code
  subst s'
  refine ⟨_, writeByteMono_halts val x, OutputRep.of_exact rfl hInput.2.2 ?_⟩
  funext a
  have hMem : x.initMem a = s.mem a := congrFun hInput.1 a
  unfold SvmState.writeU8
  by_cases ha : a = x.ptr + acct0Data0Off
  · subst ha
    simp
  · have hBeq : (a == x.ptr + acct0Data0Off) = false := beq_false_of_ne ha
    simp [ha, hBeq, hMem]

theorem writeByte_transactionRefinement (val : UInt8) :
    TransactionRefinement sampleProgId (writeByteEntry val) (writeByteMono val) [] :=
  transactionRefinement_of_sourceCorrespondenceOn (writeByte_sourceCorrespondenceOn val)

/-- Concrete writable-account mutation witness: `mutInput` starts with `0x11` at account 0's
    data byte 0, `SourceCorrespondenceOn` produces a halting Mono output `y` whose directly
    observable account memory holds `0x42`, and `commitTx` writes `0x42` back to `Chain`. -/
theorem writeByte_observes_mutation :
    let dataAddr := ACC_MEM_LO + acct0Data0Off
    mutInput.initMem dataAddr = 0x11 ∧
    (∃ y, MonoHalts (writeByteMono 0x42) [] mutInput y ∧
      OutputRep mutInput y 0 (mutState.writeU8 dataAddr 0x42) ∧
      y.finalMem dataAddr = 0x42) ∧
    byteArrayRead
      ((commitTx mutChain mutMetas [] (mutState.writeU8 dataAddr 0x42)).acctOrEmpty sampleAcctKey).data
      0 = 0x42 := by
  intro dataAddr
  have hInit : mutInput.initMem dataAddr = 0x11 := by decide
  have hRun : SolanaM.runEntry (writeByteEntry 0x42 mutInput.ptr) mutState =
      (0, mutState.writeU8 dataAddr 0x42) := rfl
  obtain ⟨y, hHalts, hOut⟩ := writeByte_sourceCorrespondenceOn 0x42 mutInput mutState
    mutContract.inputRep mutContract 0 (mutState.writeU8 dataAddr 0x42) hRun
  have hObs := (mutContract.output_observes_accounts_and_returnData hOut).1 dataAddr (by decide)
  have hMutVal : (mutState.writeU8 dataAddr 0x42).mem dataAddr = 0x42 := by decide
  have hCommit :
      byteArrayRead
        ((commitTx mutChain mutMetas [] (mutState.writeU8 dataAddr 0x42)).acctOrEmpty
          sampleAcctKey).data 0 = 0x42 := by
    decide
  exact ⟨hInit, ⟨y, hHalts, hOut, hObs.trans hMutVal⟩, hCommit⟩

/-! ## 6. Fuel-Exhaustion vs Genuine-Trap Witnesses -/

private def okIRProg : LeanSVM.Compiler.Program :=
  { entry := { name := "ok_entry", params := #[0],
               blocks := #[{ id := 0, stmts := #[.constImm 1 0], term := .ret 1 }] }
    helpers := #[], rodata := ByteArray.empty }

private def trapIRProg : LeanSVM.Compiler.Program :=
  { entry := { name := "trap_entry", params := #[0],
               blocks := #[{ id := 0, stmts := #[], term := .unreach }] }
    helpers := #[], rodata := ByteArray.empty }

/-- Fuel exhaustion (`fuel = 0`) classifies to `.outOfFuel` / `none`, never `.runtimeAbort`. -/
theorem fuel_exhaustion_not_trap (irst : LeanSVM.Compiler.LowerProofs.IRState)
    (env : LeanSVM.Compiler.CompileProofs.SvmMeta) :
    evalIRProgWithFuel okIRProg LeanSVM.Compiler.CompileProofs.solanaSyscallSem
      okIRProg.entry 0 0 irst env = .outOfFuel ∧
    outcomeOfIR (evalIRProgWithFuel okIRProg LeanSVM.Compiler.CompileProofs.solanaSyscallSem
      okIRProg.entry 0 0 irst env) = none ∧
    outcomeOfIR (evalIRProgWithFuel okIRProg LeanSVM.Compiler.CompileProofs.solanaSyscallSem
      okIRProg.entry 0 0 irst env) ≠ some .runtimeAbort := by
  have hFuel : evalIRProgWithFuel okIRProg LeanSVM.Compiler.CompileProofs.solanaSyscallSem
      okIRProg.entry 0 0 irst env = .outOfFuel := by
    simp [evalIRProgWithFuel]
  rw [hFuel]
  exact ⟨rfl, rfl, outcomeOfIR_outOfFuel_ne_abort⟩

/-- Genuine IR `.unreach` trap with sufficient fuel (`fuel = 1`) classifies to `.trap` /
    `some .runtimeAbort`. -/
theorem genuine_trap_is_runtimeAbort (irst : LeanSVM.Compiler.LowerProofs.IRState)
    (env : LeanSVM.Compiler.CompileProofs.SvmMeta) :
    evalIRProgWithFuel trapIRProg LeanSVM.Compiler.CompileProofs.solanaSyscallSem
      trapIRProg.entry 1 0 irst env = .trap ∧
    outcomeOfIR (evalIRProgWithFuel trapIRProg LeanSVM.Compiler.CompileProofs.solanaSyscallSem
      trapIRProg.entry 1 0 irst env) = some .runtimeAbort := by
  have hTrap : evalIRProgWithFuel trapIRProg LeanSVM.Compiler.CompileProofs.solanaSyscallSem
      trapIRProg.entry 1 0 irst env = .trap := by
    simp [evalIRProgWithFuel, evalIRProgWithFuel.evalIRStmtsWithFuel,
      trapIRProg, LeanSVM.Compiler.findBlock?, LeanSVM.Compiler.LowerProofs.evalIRTerm]
  rw [hTrap]
  exact ⟨rfl, rfl⟩

/-! ## 7. Hygiene Audits on Both M9 Modules -/

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.ExecutionContract."
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.ExecutionContractRegression."

end LeanSVM.Compiler.ExecutionContractRegression
