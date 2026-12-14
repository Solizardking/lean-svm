/-
  LeanSVM.Compiler.ExecutionContract (Milestone M9, `#169` / `lean-svm#73`):
  `RuntimeInputContract`, three-way `ExecutionOutcome` (`.ok` / `.programError` / `.runtimeAbort`),
  domain-restricted `SourceCorrespondenceOn`, `TransactionRefinement`, `syscall_error_semantics`,
  and `rejected_transaction_atomic`. Strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
-/
import LeanSVM.Compiler.EntrypointSemantics
import LeanSVM.Verify.World
import LeanSVM.Verify.Hygiene

namespace LeanSVM.Compiler.ExecutionContract

open LeanSVM LeanSVM.Verify
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.EntrypointSemantics
open LeanSVM.Compiler.ProgramRefinement

/-! ## 1. Supported Host Operations & `RuntimeInputContract` -/

/-- Exact list of host syscalls supported by `CompileProofs.solanaSyscallSem`. -/
def supportedHostSyscalls : List String :=
  [ "sol_log_", "sol_log_64_", "sol_log_compute_units_"
  , "sol_memcpy_", "sol_memset_", "sol_memcmp_"
  , "sol_sha256", "sol_keccak256", "sol_blake3", "sol_secp256k1_recover"
  , "sol_get_clock_sysvar", "sol_get_rent_sysvar"
  , "sol_set_return_data", "sol_get_return_data"
  , "sol_create_program_address", "sol_try_find_program_address", "sol_invoke_signed_c" ]

/-- Unsupported host syscall names always abort (`none`) in `solanaSyscallSem`. -/
theorem solanaSyscallSem_unsupported_none (sym : String)
    (hNotSup : sym ∉ supportedHostSyscalls)
    (args : UInt64 × UInt64 × UInt64 × UInt64 × UInt64)
    (mem : UInt64 → UInt8) (md : SvmMeta) :
    solanaSyscallSem.call sym args mem md = none := by
  unfold solanaSyscallSem
  dsimp only
  split
  all_goals first | rfl | exact absurd (by simp [supportedHostSyscalls]) hNotSup

/-- Actual Agave/SVM input domain: serialized & aligned inputs, stack geometry, supported host
    syscalls, observable account memory (`≥ ACC_MEM_LO`), and clean initial return data. -/
structure RuntimeInputContract (x : Input) (s : SvmState) : Prop where
  inputRep : InputRep x s
  ptrEq : x.ptr = ACC_MEM_LO
  serializedValid : ∃ specs ixLen, ValidSerializedInput s x.ptr specs ixLen
  stackGeometry :
    0 < s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧ s.stackSp.toNat % 8 = 0
  observableAccounts : ∀ addr : UInt64, x.privateRegion addr → addr.toNat < ACC_MEM_LO.toNat
  cleanReturnData : s.returnData = [] ∧ s.returnDataProgramId = [] ∧ s.cpiTrace = []
  supportedHostOps :
    ∀ sym : String, sym ∉ supportedHostSyscalls →
      ∀ args mem md, solanaSyscallSem.call sym args mem md = none

/-- Every input satisfying `RuntimeInputContract` has an 8-byte aligned input pointer. -/
theorem RuntimeInputContract.ptr_aligned {x : Input} {s : SvmState}
    (h : RuntimeInputContract x s) : x.ptr.toNat % 8 = 0 := by
  rw [h.ptrEq]
  decide

/-- Every account/input address `≥ ACC_MEM_LO` is outside `x.privateRegion` (directly observable). -/
theorem RuntimeInputContract.account_mem_observable {x : Input} {s : SvmState}
    (h : RuntimeInputContract x s) {addr : UInt64} (hAcc : ACC_MEM_LO.toNat ≤ addr.toNat) :
    ¬ x.privateRegion addr := by
  intro hPriv
  have hLt := h.observableAccounts addr hPriv
  omega

/-- Any `OutputRep` under `RuntimeInputContract` preserves all account memory bytes and return
    data exactly. -/
theorem RuntimeInputContract.output_observes_accounts_and_returnData
    {x : Input} {s s' : SvmState} {y : Output} {code : UInt64}
    (h : RuntimeInputContract x s) (hOut : OutputRep x y code s') :
    (∀ addr : UInt64, ACC_MEM_LO.toNat ≤ addr.toNat → y.finalMem addr = s'.mem addr) ∧
    y.finalHost.returnData = s'.returnData ∧
    y.finalHost.returnDataProgramId = s'.returnDataProgramId := by
  refine ⟨fun addr hAcc => hOut.mem_eq addr (h.account_mem_observable hAcc), ?_, ?_⟩
  · exact congrArg SvmMeta.returnData hOut.2.1
  · exact congrArg SvmMeta.returnDataProgramId hOut.2.1

/-- Any Agave-serialized transaction from `serializeTx` satisfies `RuntimeInputContract` whenever
    the compiler's private scratch region stays strictly below `ACC_MEM_LO`. -/
theorem RuntimeInputContract.of_serializeTx
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (rodataBase : UInt64) (privateRegion : UInt64 → Prop)
    (hMaxAccs : metas.length ≤ 255)
    (hDataSmall : ∀ m ∈ metas,
      (c.acctOrEmpty m.key).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64)
    (hNoWrap :
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) + 8 + ix.size + 32 <
        2 ^ 64)
    (hPriv : ∀ addr : UInt64, privateRegion addr → addr.toNat < ACC_MEM_LO.toNat) :
    let s := serializeTx c metas signers ix progId
    RuntimeInputContract (Input.ofSvmState ACC_MEM_LO s s.stackSp rodataBase privateRegion) s := by
  intro s
  refine
    { inputRep := InputRep.ofSvmState ACC_MEM_LO s rodataBase privateRegion
      ptrEq := rfl
      serializedValid :=
        ⟨txAccSpecs c metas signers, UInt64.ofNat ix.size,
          serializeTx_valid_input c metas signers ix progId hMaxAccs hDataSmall hNoWrap⟩
      stackGeometry := ?_
      observableAccounts := hPriv
      cleanReturnData := ⟨rfl, rfl, rfl⟩
      supportedHostOps := solanaSyscallSem_unsupported_none }
  have hSp : s.stackSp = STACK_MEM_HI := rfl
  rw [hSp]
  decide

/-! ## 2. Three-Way `ExecutionOutcome` & `SourceCorrespondenceOn` -/

/-- Three-way execution outcome explicitly distinguishing normal success (`.ok`), ordinary
    nonzero program exit codes (`.programError`), and runtime traps / aborts (`.runtimeAbort`). -/
inductive ExecutionOutcome where
  | ok (post : SvmState)
  | programError (code : UInt64) (post : SvmState)
  | runtimeAbort

/-- Whether an `ExecutionOutcome` rejects the transaction (either program error or runtime abort). -/
def ExecutionOutcome.isRejected : ExecutionOutcome → Prop
  | .ok _ => False
  | .programError _ _ => True
  | .runtimeAbort => True

/-- Classify a `SolanaM Unit` step into `ExecutionOutcome`, normalizing error code `0` to
    `Err.customBase` exactly as `SolanaM.runEntry` does. -/
def outcomeOfSvmStep : SvmStep Unit → ExecutionOutcome
  | .ok () post => .ok post
  | .err code post =>
    .programError (if code == 0 then Err.customBase else code) post

/-- Normalized error codes produced by `outcomeOfSvmStep` are always nonzero. -/
theorem outcomeOfSvmStep_err_nonzero (code : UInt64) :
    (if code == 0 then Err.customBase else code) ≠ 0 := by
  by_cases h0 : code = 0
  · subst h0
    decide
  · have hBeq : (code == 0) = false := beq_false_of_ne h0
    rw [hBeq]
    exact h0

/-- Classify an `IRProgOutcome SvmMeta` into `ExecutionOutcome` (`.stuck` maps to
    `.runtimeAbort`). -/
def outcomeOfIR : IRProgOutcome SvmMeta → ExecutionOutcome
  | .halted rv mem host =>
    let post := SvmState.ofMemMeta mem host
    if rv == 0 then .ok post else .programError rv post
  | .stuck => .runtimeAbort

/-- Whole-program trapping (runtime abort) of the Mono source operational semantics. -/
def MonoTraps (m : MonoProgram) (ro : MonoRodata) (x : Input) : Prop :=
  MonoStepStar m ro (MonoState.init m x) .trapped

/-- Observable `ExecutionOutcome` produced by a `MonoProgram` on input `x`. -/
def MonoOutcome (m : MonoProgram) (ro : MonoRodata) (x : Input) : ExecutionOutcome → Prop
  | .ok post => ∃ y, MonoHalts m ro x y ∧ OutputRep x y 0 post
  | .programError code post => code ≠ 0 ∧ ∃ y, MonoHalts m ro x y ∧ OutputRep x y code post
  | .runtimeAbort => MonoTraps m ro x

/-- Domain-restricted source correspondence preserving `EntrypointSemantics.SourceCorrespondence`
    untouched. -/
def SourceCorrespondenceOn (P : Input → SvmState → Prop)
    (dispatch : Entrypoint) (prog : MonoProgram) (rodata : MonoRodata) : Prop :=
  ∀ (x : Input) (s : SvmState), InputRep x s → P x s →
    ∀ (code : UInt64) (s' : SvmState),
      SolanaM.runEntry (dispatch x.ptr) s = (code, s') →
      ∃ y, MonoHalts prog rodata x y ∧ OutputRep x y code s'

/-- Global `SourceCorrespondence` implies `SourceCorrespondenceOn P` for any domain contract `P`. -/
theorem sourceCorrespondence_restrict {P : Input → SvmState → Prop}
    {dispatch : Entrypoint} {prog : MonoProgram} {rodata : MonoRodata}
    (h : SourceCorrespondence dispatch prog rodata) :
    SourceCorrespondenceOn P dispatch prog rodata :=
  fun x s hRep _ code s' hRun => h x s hRep code s' hRun

/-- With the vacuous contract `fun _ _ => True`, `SourceCorrespondenceOn` is equivalent to
    `SourceCorrespondence`. -/
theorem sourceCorrespondenceOn_true_iff
    {dispatch : Entrypoint} {prog : MonoProgram} {rodata : MonoRodata} :
    SourceCorrespondenceOn (fun _ _ => True) dispatch prog rodata ↔
      SourceCorrespondence dispatch prog rodata := by
  constructor
  · intro h x s hRep code s' hRun
    exact h x s hRep trivial code s' hRun
  · exact sourceCorrespondence_restrict

/-- Strengthening the input domain preserves `SourceCorrespondenceOn`. -/
theorem SourceCorrespondenceOn.mono {P1 P2 : Input → SvmState → Prop}
    {dispatch : Entrypoint} {prog : MonoProgram} {rodata : MonoRodata}
    (hImpl : ∀ x s, P2 x s → P1 x s)
    (hCorr : SourceCorrespondenceOn P1 dispatch prog rodata) :
    SourceCorrespondenceOn P2 dispatch prog rodata :=
  fun x s hRep hP2 code s' hRun => hCorr x s hRep (hImpl x s hP2) code s' hRun

/-- Compose domain-restricted source correspondence with source-to-IR refinement. -/
theorem SourceCorrespondenceOn.refine_ir {P : Input → SvmState → Prop}
    {dispatch : Entrypoint} {prog : MonoProgram} {rodata : MonoRodata} {p : Program}
    (hSource : SourceCorrespondenceOn P dispatch prog rodata)
    (hLower : LowerRefines prog rodata p)
    (x : Input) (s : SvmState) (code : UInt64) (s' : SvmState)
    (hInput : InputRep x s) (hDom : P x s)
    (hRun : SolanaM.runEntry (dispatch x.ptr) s = (code, s')) :
    ∃ z, IRHalts p x z ∧ OutputRep x z code s' := by
  obtain ⟨y, hMono, hRep⟩ := hSource x s hInput hDom code s' hRun
  obtain ⟨z, hIR, hObs⟩ := hLower x y hMono
  exact ⟨z, hIR, hRep.transport hObs⟩

/-! ## 3. Atomic Commit/Rollback, `TransactionRefinement`, & Syscall Error Semantics -/

/-- Apply an `ExecutionOutcome` to persistent `Chain` state using Agave's atomic rule:
    `.ok post` commits writable accounts via `commitTx`, while both `.programError` and
    `.runtimeAbort` roll back to `c` unchanged. -/
def applyOutcome (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) :
    ExecutionOutcome → Chain
  | .ok post => commitTx c metas signers post
  | .programError _ _ => c
  | .runtimeAbort => c

/-- Both ordinary nonzero program errors and runtime aborts leave `Chain` unchanged. -/
theorem rejected_transaction_atomic (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (o : ExecutionOutcome) (hRej : o.isRejected) :
    applyOutcome c metas signers o = c := by
  cases o with
  | ok _ => cases hRej
  | programError _ _ => rfl
  | runtimeAbort => rfl

/-- Applying `outcomeOfSvmStep` agrees identically with `World.executeChainTxn`. -/
theorem applyOutcome_eq_executeChainTxn (c : Chain) (progId : Pubkey) (dispatch : Entrypoint)
    (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) :
    applyOutcome c metas signers
      (outcomeOfSvmStep (dispatch ACC_MEM_LO (serializeTx c metas signers ix progId))) =
      executeChainTxn c progId dispatch metas signers ix := by
  unfold applyOutcome outcomeOfSvmStep executeChainTxn
  dsimp only
  cases dispatch ACC_MEM_LO (serializeTx c metas signers ix progId) with
  | ok u sPost =>
    cases u
    rfl
  | err code sPost => rfl

/-- Transaction-boundary equivalence between two `ExecutionOutcome`s: either both succeed with
    the same post-state, or both reject (rolling back atomically). -/
def ExecutionOutcome.txEquiv : ExecutionOutcome → ExecutionOutcome → Prop
  | .ok s1, .ok s2 => s1 = s2
  | .programError _ _, .programError _ _ => True
  | .programError _ _, .runtimeAbort => True
  | .runtimeAbort, .programError _ _ => True
  | .runtimeAbort, .runtimeAbort => True
  | _, _ => False

/-- Transaction-equivalent outcomes always produce identical committed `Chain` states. -/
theorem ExecutionOutcome.txEquiv_applyOutcome
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    {o1 o2 : ExecutionOutcome} (h : ExecutionOutcome.txEquiv o1 o2) :
    applyOutcome c metas signers o1 = applyOutcome c metas signers o2 := by
  cases o1
  all_goals cases o2
  all_goals cases h
  all_goals rfl

/-- Transaction-level refinement linking `ExecutionOutcome` to Agave atomic commit/rollback
    (`commitTx` on `.ok`, unchanged `Chain` on `.programError` and `.runtimeAbort`). -/
def TransactionRefinement (progId : Pubkey) (dispatch : Entrypoint)
    (prog : MonoProgram) (rodata : MonoRodata) : Prop :=
  ∀ (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (x : Input),
    let sPre := serializeTx c metas signers ix progId
    RuntimeInputContract x sPre →
    ∃ tgtOut : ExecutionOutcome,
      MonoOutcome prog rodata x tgtOut ∧
      ExecutionOutcome.txEquiv tgtOut (outcomeOfSvmStep (dispatch ACC_MEM_LO sPre)) ∧
      applyOutcome c metas signers tgtOut = executeChainTxn c progId dispatch metas signers ix

/-- Any entrypoint satisfying `SourceCorrespondenceOn RuntimeInputContract` automatically
    satisfies `TransactionRefinement`. -/
theorem transactionRefinement_of_sourceCorrespondenceOn
    {progId : Pubkey} {dispatch : Entrypoint} {prog : MonoProgram} {rodata : MonoRodata}
    (hCorr : SourceCorrespondenceOn RuntimeInputContract dispatch prog rodata) :
    TransactionRefinement progId dispatch prog rodata := by
  intro c metas signers ix x sPre hContract
  have hPtr : x.ptr = ACC_MEM_LO := hContract.ptrEq
  cases hStep : dispatch ACC_MEM_LO sPre with
  | ok u sPost =>
    cases u
    have hRun : SolanaM.runEntry (dispatch x.ptr) sPre = (0, sPost) := by
      rw [hPtr]
      simp [SolanaM.runEntry, hStep]
    obtain ⟨y, hHalts, hOut⟩ := hCorr x sPre hContract.inputRep hContract 0 sPost hRun
    refine ⟨.ok sPost, ⟨y, hHalts, hOut⟩, rfl, ?_⟩
    simp [applyOutcome, executeChainTxn, sPre, hStep]
  | err code sPost =>
    let norm := if code == 0 then Err.customBase else code
    have hRun : SolanaM.runEntry (dispatch x.ptr) sPre = (norm, sPost) := by
      rw [hPtr]
      simp [SolanaM.runEntry, hStep, norm]
    obtain ⟨y, hHalts, hOut⟩ := hCorr x sPre hContract.inputRep hContract norm sPost hRun
    refine ⟨.programError norm sPost,
      ⟨outcomeOfSvmStep_err_nonzero code, y, hHalts, hOut⟩, trivial, ?_⟩
    simp [applyOutcome, executeChainTxn, sPre, hStep]

/-- Any host syscall whose `solanaSyscallSem.call` returns `none` transitions `MonoStep`
    directly to `.trapped` (`.runtimeAbort`). -/
theorem externCall_none_traps (m : MonoProgram) (ro : MonoRodata)
    (e : MonoEnv) (k : MonoKont) (mc : MonoMach)
    (v : MonoVar) (sym : String) (args : List MonoAtom) (body : MonoCode)
    (xs : List MonoVal) (t : UInt64 × UInt64 × UInt64 × UInt64 × UInt64)
    (hEval : evalAtoms e args = some xs) (hSys : sysArgs xs = some t)
    (hNone : solanaSyscallSem.call sym t mc.mem mc.host = none) :
    MonoStep m ro (.running (.letBind v (.externCall sym args) body) e k mc) .trapped := by
  apply MonoStep.letTrap
  simp [evalRhs, hEval, hSys, hNone]

/-- Exact semantics on failing CPIs (`sol_invoke_signed_c` returning `.err`): `solanaSyscallSem`
    aborts (`none`), `MonoStep` traps (`.runtimeAbort`), `SolanaM` short-circuits to
    `.programError`, and both outcomes atomically roll back `Chain` to `c` unchanged. -/
theorem syscall_error_semantics
    (m : MonoProgram) (ro : MonoRodata) (e : MonoEnv) (k : MonoKont) (mc : MonoMach)
    (v : MonoVar) (args : List MonoAtom) (body : MonoCode)
    (a1 a2 a3 a4 a5 rc : UInt64) (sErr : SvmState) (cont : UInt64 → SolanaM Unit)
    (hArgs : evalAtoms e args =
      some [.scalar a1, .scalar a2, .scalar a3, .scalar a4, .scalar a5])
    (hFail : sysInvokeSignedC a1 a2 a3 a4 a5 (SvmState.ofMemMeta mc.mem mc.host) = .err rc sErr)
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) :
    solanaSyscallSem.call "sol_invoke_signed_c" (a1, a2, a3, a4, a5) mc.mem mc.host = none ∧
    MonoStep m ro
      (.running (.letBind v (.externCall "sol_invoke_signed_c" args) body) e k mc) .trapped ∧
    applyOutcome c metas signers
      (outcomeOfSvmStep ((sysInvokeSignedC a1 a2 a3 a4 a5 >>= cont)
        (SvmState.ofMemMeta mc.mem mc.host))) = c ∧
    applyOutcome c metas signers .runtimeAbort = c := by
  have hNone :
      solanaSyscallSem.call "sol_invoke_signed_c" (a1, a2, a3, a4, a5) mc.mem mc.host = none := by
    simp [solanaSyscallSem, hFail]
  have hTrap := externCall_none_traps m ro e k mc v "sol_invoke_signed_c" args body
    [.scalar a1, .scalar a2, .scalar a3, .scalar a4, .scalar a5]
    (a1, a2, a3, a4, a5) hArgs rfl hNone
  have hBind :
      (sysInvokeSignedC a1 a2 a3 a4 a5 >>= cont) (SvmState.ofMemMeta mc.mem mc.host) =
        .err rc sErr := by
    change SolanaM.bind (sysInvokeSignedC a1 a2 a3 a4 a5) cont _ = .err rc sErr
    simp [SolanaM.bind, hFail]
  refine ⟨hNone, hTrap, ?_, rfl⟩
  rw [hBind]
  rfl

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.ExecutionContract."

end LeanSVM.Compiler.ExecutionContract
