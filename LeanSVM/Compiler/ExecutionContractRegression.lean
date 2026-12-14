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

/-! ## 5. Hygiene Audits on Both M9 Modules -/

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.ExecutionContract."
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.ExecutionContractRegression."

end LeanSVM.Compiler.ExecutionContractRegression
