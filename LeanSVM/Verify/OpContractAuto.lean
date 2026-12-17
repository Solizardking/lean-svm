/-
  LeanSVM.Verify.OpContractAuto
  Program-agnostic per-opcode contracts and the theorems derived from them once, for any `SvmProgram`:
    1. `OpContract`: the backward contract of one opcode (`Spec` of every committed run, write footprint `Foot`).
       `OpContractFwd` adds forward existence (`complete`), `OpContractFwd.forward` is its committed step.
    2. `TxStep`: one bounded transaction under any CPI handler, committed or reverted. Over `Star (TxStep ..)`:
       `OpContract.dispatch_inv` (invariants), `OpContract.dispatch_frame` (untouched keys) and
       `OpContract.refines_stutter` (stuttering refinement of an abstract step, a reverted run is a stutter).
       `OpContract.step_elim` is the one-step rule behind all three.
    3. `LinkedCpiSpec`: a callee `OpContract` as the `CpiChainStepAuto.CalleeContract` of its linked handler.
       The one obligation `sim` relates a run on the marshaled CPI input to a top-level run of the callee.
       `contract` (`calleeLinkedProgramCpiHandler`), `depthContract` (`depthCpiHandler`) and `law` feed
       `compose_caller_callee_step`, `linkedCpi_compose` is that step at the law of the callee's contract with
       the caller's own `Spec` and frame, and `LinkedCpiSpecFwd.handler_complete` is forward existence of the
       linked call.
    4. `opContractFwd_exitTrace` / `_exitStep` / `_exitStepLamports`: an enabled opcode as a `ConstructiveExitAuto`
       step. The memory-level steps take the memory frame as a premise, as a contract speaks about chains only.
    5. Self-test on a program that accepts every transaction.
-/
import LeanSVM.Verify.CpiChainStepAuto
import LeanSVM.Verify.ConstructiveTokenOpsAuto
import LeanSVM.Verify.CalleeLinkDepth
import LeanSVM.Verify.ProgramTrace
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace LeanSVM.Verify.OpContractAuto

open LeanSVM LeanSVM.Verify CpiInvokeAuto CpiChainStepAuto CalleeLinkDepth ConstructiveChainAuto ConstructiveExitAuto
open ConstructiveTokenOpsAuto TxCommitFrame TxCommitAuto AccountFrameAuto

/-! ### 1. Opcode contracts -/

/-- The backward contract of opcode `op`: every committed run satisfies `Spec` and changes only `Foot` keys. -/
structure OpContract (progId : Pubkey) (dispatch : SvmProgram) (op : UInt8) where
  Enabled : Chain → List TxAccMeta → List Pubkey → ByteArray → VerifyCpiHandler → Prop
  Spec : Chain → List TxAccMeta → List Pubkey → ByteArray → VerifyCpiHandler → Chain → Prop
  Foot : List TxAccMeta → Pubkey → Prop
  sound : ∀ {c metas signers ix hCpi sPost}, AgaveTxBounds c metas signers ix → byteArrayRead ix 0 = op →
    dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost →
    Spec c metas signers ix hCpi (commitTx c metas signers sPost)
  frame : ∀ {c metas signers ix hCpi sPost}, AgaveTxBounds c metas signers ix → byteArrayRead ix 0 = op →
    dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost →
    ∀ k, ¬ Foot metas k → (commitTx c metas signers sPost).acctOrEmpty k = c.acctOrEmpty k

/-- Forward existence on top of the backward contract: an enabled transaction runs to completion. Its `Spec` and
    frame follow from `sound` and `frame` (`OpContractFwd.forward`), so an instance proves the run only. -/
structure OpContractFwd (progId : Pubkey) (dispatch : SvmProgram) (op : UInt8)
    extends OpContract progId dispatch op where
  complete : ∀ {c metas signers ix hCpi}, AgaveTxBounds c metas signers ix → byteArrayRead ix 0 = op →
    Enabled c metas signers ix hCpi →
    ∃ sPost, dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost

variable {progId : Pubkey} {dispatch : SvmProgram} {op : UInt8} {c c' : Chain} {metas : List TxAccMeta}
  {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}

/-- **Forward step**: an enabled transaction commits to a chain with the opcode's `Spec` and frame. -/
theorem OpContractFwd.forward (F : OpContractFwd progId dispatch op) (bounds : AgaveTxBounds c metas signers ix)
    (hOp : byteArrayRead ix 0 = op) (enabled : F.Enabled c metas signers ix hCpi) :
    ∃ sPost, dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost ∧
      executeChainTxnWithCpi c progId dispatch metas signers ix hCpi = commitTx c metas signers sPost ∧
      F.Spec c metas signers ix hCpi (commitTx c metas signers sPost) ∧
      ∀ k, ¬ F.Foot metas k → (commitTx c metas signers sPost).acctOrEmpty k = c.acctOrEmpty k :=
  have ⟨sPost, run⟩ := F.complete bounds hOp enabled
  ⟨sPost, run, ChainLiveness.executeChainTxnWithCpi_of_ok c progId dispatch metas signers ix hCpi run,
    F.sound bounds hOp run, F.frame bounds hOp run⟩

/-! ### 2. Whole-trace lifting -/

/-- One bounded, admissible (`Adm`) transaction of `dispatch` under any CPI handler: committed on success and
    reverted on failure. Traces are `Star (TxStep progId dispatch Adm)`. -/
inductive TxStep (progId : Pubkey) (dispatch : SvmProgram)
    (Adm : Chain → List TxAccMeta → List Pubkey → ByteArray → VerifyCpiHandler → Prop) : Chain → Chain → Prop where
  | tx (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (hCpi : VerifyCpiHandler)
      (bounds : AgaveTxBounds c metas signers ix) (adm : Adm c metas signers ix hCpi) :
      TxStep progId dispatch Adm c (executeChainTxnWithCpi c progId dispatch metas signers ix hCpi)

/-- An abstract step or no move at all. -/
def Stutter {α : Type} (AStep : α → α → Prop) (a a' : α) : Prop := a' = a ∨ AStep a a'

variable {Adm : Chain → List TxAccMeta → List Pubkey → ByteArray → VerifyCpiHandler → Prop}

/-- **One-step rule**: a property of the pre-chain (the reverted case) that every committed opcode `Spec` with
    its frame re-establishes holds after the step. The opcode is the first instruction byte. -/
theorem OpContract.step_elim (K : ∀ op, OpContract progId dispatch op) {Q : Chain → Prop}
    (step : TxStep progId dispatch Adm c c') (revert : Q c)
    (commit : ∀ metas signers ix hCpi y, Adm c metas signers ix hCpi →
      (K (byteArrayRead ix 0)).Spec c metas signers ix hCpi y →
      (∀ k, ¬ (K (byteArrayRead ix 0)).Foot metas k → y.acctOrEmpty k = c.acctOrEmpty k) → Q y) : Q c' := by
  cases step with
  | tx metas signers ix hCpi bounds adm =>
    exact executeChainTxnWithCpi_preserves revert fun sPost run =>
      commit _ _ _ _ _ adm ((K _).sound bounds rfl run) ((K _).frame bounds rfl run)

/-- **Dispatch-level invariant**: an invariant kept by every opcode's `Spec` holds along every trace. -/
theorem OpContract.dispatch_inv (K : ∀ op, OpContract progId dispatch op) {Inv : Chain → Prop}
    (pres : ∀ x metas signers ix hCpi y, Adm x metas signers ix hCpi → Inv x →
      (K (byteArrayRead ix 0)).Spec x metas signers ix hCpi y →
      (∀ k, ¬ (K (byteArrayRead ix 0)).Foot metas k → y.acctOrEmpty k = x.acctOrEmpty k) → Inv y)
    (trace : Star (TxStep progId dispatch Adm) c c') (start : Inv c) : Inv c' := by
  induction trace with
  | refl => exact start
  | snoc _ step ih => exact OpContract.step_elim K step ih fun _ _ _ _ _ adm => pres _ _ _ _ _ _ adm ih

/-- **Dispatch-level frame**: a key outside the footprint of every admissible transaction keeps its view. -/
theorem OpContract.dispatch_frame (K : ∀ op, OpContract progId dispatch op) {k : Pubkey}
    (clean : ∀ x metas signers ix hCpi, Adm x metas signers ix hCpi → ¬ (K (byteArrayRead ix 0)).Foot metas k)
    (trace : Star (TxStep progId dispatch Adm) c c') : c'.acctOrEmpty k = c.acctOrEmpty k := by
  induction trace with
  | refl => rfl
  | snoc _ step ih =>
    exact OpContract.step_elim K step ih fun _ _ _ _ _ adm _ frame => (frame k (clean _ _ _ _ _ adm)).trans ih

/-- **Stuttering refinement**: if every opcode's `Spec` is an abstract step or a stutter under the abstraction
    `R`, every trace refines a `Star (Stutter AStep)` path. A reverted transaction is a stutter. -/
theorem OpContract.refines_stutter (K : ∀ op, OpContract progId dispatch op) {α : Type} {R : Chain → α → Prop}
    {AStep : α → α → Prop}
    (sim : ∀ x metas signers ix hCpi y a, Adm x metas signers ix hCpi → R x a →
      (K (byteArrayRead ix 0)).Spec x metas signers ix hCpi y →
      (∀ k, ¬ (K (byteArrayRead ix 0)).Foot metas k → y.acctOrEmpty k = x.acctOrEmpty k) →
      ∃ a', R y a' ∧ Stutter AStep a a')
    (trace : Star (TxStep progId dispatch Adm) c c') {a : α} (start : R c a) :
    ∃ a', R c' a' ∧ Star (Stutter AStep) a a' := by
  induction trace with
  | refl => exact ⟨a, start, .refl a⟩
  | snoc _ step ih =>
    obtain ⟨b, rel, path⟩ := ih
    obtain ⟨b', rel', move⟩ := OpContract.step_elim K step (Q := fun y => ∃ b', R y b' ∧ Stutter AStep b b')
      ⟨b, rel, .inl rfl⟩ fun _ _ _ _ _ adm => sim _ _ _ _ _ _ _ adm rel
    exact ⟨b', rel', path.snoc move⟩

/-! ### 3. Linked CPI composition -/

variable {C : CalleeContract} {caller : Pubkey} {callee : SvmProgram} {α β : Type} {mem : Memory}
  {inv : CpiInvocation}

/-- The CPI target named by the invocation is the linked program. -/
theorem memReadPubkey_of_isProgInv {p : Pubkey} (h : isProgInv p mem inv) : memReadPubkey mem inv.progKeyPtr = p := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  cases p
  simp_all [memReadPubkey]

/-- A callee `OpContract` read at a CPI boundary. A linked callee runs on the marshaled input of the invocation,
    which is not a `serializeTxWithCpi` state, so `sim` is the per-pair obligation: a successful marshaled run is
    a top-level run of opcode `op` whose `Spec` and frame give the wire effect `C.Effect` on the caller's memory. -/
structure LinkedCpiSpec (C : CalleeContract) (caller : Pubkey) (callee : SvmProgram) (op : UInt8)
    (K : OpContract C.programId callee op) : Prop where
  sim : ∀ {mem inv innerCpi linked innerRet s t}, C.Admitted caller mem inv →
    marshalCpiCalleeStateWith C.programId mem inv innerCpi linked innerRet = some s →
    callee ACC_MEM_LO s = .ok () t →
    ∃ c metas signers ix hCpi sPost, AgaveTxBounds c metas signers ix ∧ byteArrayRead ix 0 = op ∧
      callee ACC_MEM_LO (serializeTxWithCpi c metas signers ix C.programId hCpi) = .ok () sPost ∧
      (K.Spec c metas signers ix hCpi (commitTx c metas signers sPost) →
        (∀ k, ¬ K.Foot metas k → (commitTx c metas signers sPost).acctOrEmpty k = c.acctOrEmpty k) →
        C.Effect mem (commitCpiCalleeWritable mem inv t) inv)

namespace LinkedCpiSpec

variable {K : OpContract C.programId callee op} (L : LinkedCpiSpec C caller callee op K)
include L

/-- The callee's `sound` and `frame`, pushed through `sim`: the writeback of a marshaled run has the effect. -/
theorem effect {innerCpi : VerifyCpiHandler} {linked : List (List UInt8)}
    {innerRet : Memory → CpiInvocation → Option (List UInt8 × List UInt8)} {s t : SvmState}
    (admitted : C.Admitted caller mem inv)
    (marshal : marshalCpiCalleeStateWith C.programId mem inv innerCpi linked innerRet = some s)
    (run : callee ACC_MEM_LO s = .ok () t) : C.Effect mem (commitCpiCalleeWritable mem inv t) inv := by
  obtain ⟨c, metas, signers, ix, hCpi, sPost, bounds, hOp, top, lift⟩ := L.sim admitted marshal run
  exact lift (K.sound bounds hOp top) (K.frame bounds hOp top)

/-- The callee-linked handler satisfies the callee's wire contract, with no assumed CPI contract. -/
theorem contract (fallback : VerifyCpiHandler) :
    CpiContract (calleeLinkedProgramCpiHandler C.programId callee fallback) (C.Admitted caller) C.Effect :=
  contract_of_entry fun _ _ s t admitted marshal _ run =>
    L.effect admitted marshal ((calleeEntryOfProgram_ok0_iff callee s t).mp run)

/-- The same contract for the depth-indexed registry handler, at any stack and nested handler. -/
theorem depthContract {reg : ProgramRegistry} (registered : reg C.programId = some callee) (d : Nat)
    (fallback : VerifyCpiHandler) (stack : List Pubkey) (linked : List (List UInt8)) :
    CpiContract (depthCpiHandler reg (d + 1) fallback stack linked) (C.Admitted caller) C.Effect := by
  intro mem inv next success admitted
  have key := memReadPubkey_of_isProgInv admitted.1
  obtain ⟨_, s, t, marshal, run, rfl, _⟩ := depthCpiHandler_callee_ok reg d fallback stack linked mem next inv callee
    (key ▸ registered) success
  rw [key] at marshal
  exact L.effect admitted marshal run

/-- The chain law `compose_caller_callee_step` consumes, for the callee-linked handler. For the depth handler
    use `{ meaning with contract := L.depthContract .. }`. -/
def law (meaning : ChainInterpretation C α β) (fallback : VerifyCpiHandler) :
    CalleeChainLaw C caller (calleeLinkedProgramCpiHandler C.programId callee fallback) α β :=
  { meaning with contract := L.contract fallback }

end LinkedCpiSpec

/-- **Caller × callee**: `compose_caller_callee_step` at the law built from the callee's `LinkedCpiSpec`. The
    caller peels its signed call under the callee-linked handler, and the result is one committed step
    (`ComposedTxStep`: execution, memory frame, committed accounts of both programs, the callee's chain relation,
    the joint invariant) together with the caller's own `Spec` and frame. -/
theorem linkedCpi_compose {K : OpContract C.programId callee op} (L : LinkedCpiSpec C caller callee op K)
    (meaning : ChainInterpretation C α β) (fallback : VerifyCpiHandler) {γ : Type} {pre : Ptr → SolanaM γ}
    {request : γ → SignedInvoke} {post : γ → SolanaM Unit} {opA : UInt8}
    (A : OpContract caller (callerEntry pre request post) opA) {ms : List TxAccMeta} {sg : List Pubkey} {n : Nat}
    {b : TxSlotBundle c ms sg ix caller n} {a : γ} {s t finish : SvmState} {d₁ d₂ d₃ : List Nat} {k₁ k₃ : Nat}
    {JointInv : Chain → Prop} (bounds : AgaveTxBounds c ms sg ix) (hOp : byteArrayRead ix 0 = opA)
    (preRun : pre ACC_MEM_LO (b.sPreCpi (calleeLinkedProgramCpiHandler C.programId callee fallback)) = .ok a s)
    (invoke : (request a).run s = .ok () t) (postRun : post a t = .ok () finish)
    (preFrame : StepFrame (b.inDirtySlots d₁) k₁
      (b.sPreCpi (calleeLinkedProgramCpiHandler C.programId callee fallback)) s)
    (postFrame : StepFrame (b.inDirtySlots d₃) k₃ t finish)
    (installed : s.cpiHandler = calleeLinkedProgramCpiHandler C.programId callee fallback)
    (layout : (request a).Layout s) (site : (request a).Bindings C b s)
    (slots : ∀ u, (request a).Wire s u → SlotBinding b C d₂ u.mem (((request a).call s).inv u))
    (covers : CoversNew b (d₁ ++ d₂ ++ d₃))
    (input : ∀ u, (request a).Wire s u → meaning.before c = meaning.input u.mem (((request a).call s).inv u))
    (output : ∀ u, (request a).Wire s u → SignedCpiCallSpec ((request a).call s) u t →
      C.Post u.mem (proposal ((request a).call s) u) (((request a).call s).inv u) →
      CommittedAccounts b (d₁ ++ d₂ ++ d₃) finish (commitTx c ms sg finish) →
      meaning.after (commitTx c ms sg finish) =
        meaning.output u.mem (proposal ((request a).call s) u) (((request a).call s).inv u))
    (stable : ∀ y, meaning.transition (meaning.before c) (meaning.after y) →
      CommittedAccounts b (d₁ ++ d₂ ++ d₃) finish y → JointInv c → JointInv y) :
    ComposedTxStep b (calleeLinkedProgramCpiHandler C.programId callee fallback) (callerEntry pre request post)
        (d₁ ++ d₂ ++ d₃) (k₁ + (request a).reserve.toNat + k₃) finish (commitTx c ms sg finish)
        (L.law meaning fallback).Rel JointInv ∧
      A.Spec c ms sg ix (calleeLinkedProgramCpiHandler C.programId callee fallback) (commitTx c ms sg finish) ∧
      ∀ k, ¬ A.Foot ms k → (commitTx c ms sg finish).acctOrEmpty k = c.acctOrEmpty k := by
  have step := compose_caller_callee_step (L.law meaning fallback) preRun invoke postRun preFrame postFrame installed
    layout site slots covers input output stable
  exact ⟨step, A.sound bounds hOp step.run, A.frame bounds hOp step.run⟩

/-- Forward existence at a CPI boundary: every admitted invocation resolves, marshals and denotes an enabled
    top-level transaction of the callee whose run is matched by a marshaled run passing the direct-write check. -/
structure LinkedCpiSpecFwd (C : CalleeContract) (caller : Pubkey) (callee : SvmProgram) (op : UInt8)
    (F : OpContractFwd C.programId callee op) : Prop extends LinkedCpiSpec C caller callee op F.toOpContract where
  live : ∀ {mem inv}, C.Admitted caller mem inv →
    ∃ s c metas signers ix, cpiMetasResolveOk mem inv = true ∧
      marshalCpiCalleeState C.programId mem inv = some s ∧ AgaveTxBounds c metas signers ix ∧
      byteArrayRead ix 0 = op ∧ F.Enabled c metas signers ix defaultCpiHandler ∧
      ∀ sPost, callee ACC_MEM_LO (serializeTxWithCpi c metas signers ix C.programId defaultCpiHandler) = .ok () sPost →
        ∃ t, callee ACC_MEM_LO s = .ok () t ∧ cpiDirectDiffValid (t.cpiBaselineMem.getD s.mem) t.mem
          (pubkeyToBytes C.programId) s.cpiBaselineSlots = true

/-- **Linked forward existence**: an admitted invocation of the linked handler commits (`rc = 0`) with the wire
    effect and the chain-level transition of the callee. -/
theorem LinkedCpiSpecFwd.handler_complete {F : OpContractFwd C.programId callee op}
    (L : LinkedCpiSpecFwd C caller callee op F) (meaning : ChainInterpretation C α β) (fallback : VerifyCpiHandler)
    (admitted : C.Admitted caller mem inv) :
    ∃ next, calleeLinkedProgramCpiHandler C.programId callee fallback mem inv = (0, next) ∧ C.Effect mem next inv ∧
      meaning.transition (meaning.input mem inv) (meaning.output mem next inv) := by
  obtain ⟨s, c, metas, signers, ix, resolve, marshal, bounds, hOp, enabled, back⟩ := L.live admitted
  obtain ⟨sPost, top⟩ := F.complete bounds hOp enabled
  obtain ⟨t, run, diff⟩ := back sPost top
  exact ⟨_, CalleeFaithfulWitness.exercise ⟨mem, inv, s, t, admitted, resolve, marshal,
    (calleeEntryOfProgram_ok0_iff callee s t).mpr run, diff⟩ (L.law meaning fallback)⟩

/-! ### 4. Exit steps from forward contracts -/

variable {P : AgavePolicy} {pid : Pubkey} {prog : SvmProgram} {ms : List TxAccMeta} {sg : List Pubkey}
  {dirty : List (Fin ms.length)}

/-- The successful top-level run of an enabled opcode, with its `Spec` at the committed chain. -/
theorem opContractFwd_run (F : OpContractFwd pid prog op) (S : LocalTxSetup c ms sg ix pid)
    (hOp : byteArrayRead ix 0 = op) (enabled : F.Enabled c ms sg ix defaultCpiHandler) :
    ∃ t, prog ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () t ∧
      F.Spec c ms sg ix defaultCpiHandler (commitTx c ms sg t) ∧
      ∀ k, ¬ F.Foot ms k → (commitTx c ms sg t).acctOrEmpty k = c.acctOrEmpty k := by
  obtain ⟨t, run, _, spec, frame⟩ := F.forward S.bounds hOp enabled
  exact ⟨t, serializeTxWithCpi_default c ms sg ix pid ▸ run, spec, frame⟩

/-- **Chain-level exit step**: an enabled opcode is an `ExitTrace` step over any key list `ds` covering its
    footprint, given that its `Spec` keeps the shape of those keys. No memory-level premise. -/
theorem opContractFwd_exitTrace (F : OpContractFwd pid prog op) (S : LocalTxSetup c ms sg ix pid)
    (signed : P.Signed sg) (hOp : byteArrayRead ix 0 = op) (enabled : F.Enabled c ms sg ix defaultCpiHandler)
    {ds : List Pubkey} (foot : ∀ k, F.Foot ms k → k ∈ ds)
    (shape : ∀ y, F.Spec c ms sg ix defaultCpiHandler y → ∀ k ∈ ds, AcctShape (c.acctOrEmpty k) (y.acctOrEmpty k)) :
    ∃ t, F.Spec c ms sg ix defaultCpiHandler (commitTx c ms sg t) ∧
      ExitTrace P pid prog ds (ms.map TxAccMeta.key) c (commitTx c ms sg t) := by
  obtain ⟨t, run, spec, frame⟩ := opContractFwd_run F S hOp enabled
  have view : ∀ k ∉ ds, (commitTx c ms sg t).acctOrEmpty k = c.acctOrEmpty k := fun k out => frame k (out ∘ foot k)
  refine ⟨t, spec, .commit (S := S) signed run (fun k => ?_) view⟩
  by_cases hk : k ∈ ds
  · exact shape _ spec k hk
  · exact view k hk ▸ AcctShape.refl _

/-- **Data exit step**: with the memory frame of the run inside the dirty slots' data, an enabled opcode is an
    `ExitStep`, so `ExitStep.readU64` reads its committed words back. -/
theorem opContractFwd_exitStep (F : OpContractFwd pid prog op) (S : LocalTxSetup c ms sg ix pid)
    (signed : P.Signed sg) (hOp : byteArrayRead ix 0 = op) (enabled : F.Enabled c ms sg ix defaultCpiHandler)
    (frame : ∀ t, prog ACC_MEM_LO S.slots.sPre = .ok () t → MemStackOr S.slots.sPre t (dirtyData S.slots dirty))
    (writable : ∀ i ∈ dirty, metaIsWritable ms (S.slots.key i) = true) :
    ∃ t, ExitStep P pid prog S dirty t ∧ F.Spec c ms sg ix defaultCpiHandler (commitTx c ms sg t) := by
  obtain ⟨t, run, spec, _⟩ := opContractFwd_run F S hOp enabled
  exact ⟨t, ⟨constructive_local_step S signed run (frame t run) writable, run⟩, spec⟩

/-- **Lamport exit step**: the same with a frame that also covers the dirty slots' lamport words. -/
theorem opContractFwd_exitStepLamports (F : OpContractFwd pid prog op) (S : LocalTxSetup c ms sg ix pid)
    (signed : P.Signed sg) (hOp : byteArrayRead ix 0 = op) (enabled : F.Enabled c ms sg ix defaultCpiHandler)
    (frame : ∀ t, prog ACC_MEM_LO S.slots.sPre = .ok () t → MemStackOr S.slots.sPre t (dirtySlots S dirty))
    (writable : ∀ i ∈ dirty, metaIsWritable ms (S.slots.key i) = true) :
    ∃ t, ExitStepLamports P pid prog S dirty t ∧ F.Spec c ms sg ix defaultCpiHandler (commitTx c ms sg t) := by
  obtain ⟨t, run, spec, _⟩ := opContractFwd_run F S hOp enabled
  exact ⟨t, ⟨signed, frame t run, writable, run⟩, spec⟩

/-! ### 5. Self-test: a program that accepts every transaction -/

private def accept : SvmProgram := fun _ => pure ()

/-- Every opcode of `accept` is always enabled, keeps the slot and writes at most the transaction's accounts. -/
private def acceptContract (pid : Pubkey) (op : UInt8) : OpContractFwd pid accept op where
  Enabled := fun _ _ _ _ _ => True
  Spec := fun c _ _ _ _ y => y.slot = c.slot
  Foot := fun metas k => k ∈ metas.map TxAccMeta.key
  sound := fun _ _ _ => rfl
  frame := fun _ _ _ k out => by
    unfold Chain.acctOrEmpty
    rw [lookup_of_not_meta out]
  complete := fun _ _ _ => ⟨_, rfl⟩

private theorem emptyBounds (c : Chain) : AgaveTxBounds c [] [] ByteArray.empty :=
  ⟨by decide, fun _ h => (nomatch h), show ACC_MEM_LO.toNat + 8 + 0 + 8 + 0 + 32 < 2 ^ 64 by decide +kernel⟩

/-- **Self-test (forward)**: the empty transaction is enabled and commits, as a one-step trace. -/
private theorem accept_forward (pid k : Pubkey) (c : Chain) :
    ∃ t, executeChainTxnWithCpi c pid accept [] [] ByteArray.empty defaultCpiHandler = commitTx c [] [] t ∧
      Star (TxStep pid accept fun _ metas _ _ _ => k ∉ metas.map TxAccMeta.key) c (commitTx c [] [] t) := by
  obtain ⟨t, _, exec, _⟩ := (acceptContract pid 0).forward (hCpi := defaultCpiHandler) (emptyBounds c) rfl trivial
  exact ⟨t, exec, exec ▸ (Star.refl c).snoc (.tx c [] [] _ _ (emptyBounds c) (List.not_mem_nil (a := k)))⟩

/-- **Self-test (trace lifts)**: along every trace of transactions that do not pass `k`, the slot is invariant,
    `k` keeps its view, and the trace refines the stutter-only path of the abstraction "the view of `k`". -/
private theorem accept_lifts (pid k : Pubkey) {c c' : Chain}
    (trace : Star (TxStep pid accept fun _ metas _ _ _ => k ∉ metas.map TxAccMeta.key) c c') :
    c'.slot = c.slot ∧ c'.acctOrEmpty k = c.acctOrEmpty k ∧
      ∃ a, c'.acctOrEmpty k = a ∧ Star (Stutter fun _ _ : ChainAcct => False) (c.acctOrEmpty k) a := by
  refine ⟨OpContract.dispatch_inv (fun op => (acceptContract pid op).toOpContract) (Inv := fun y => y.slot = c.slot)
    (fun _ _ _ _ _ _ _ inv spec _ => spec.trans inv) trace rfl,
    OpContract.dispatch_frame (fun op => (acceptContract pid op).toOpContract) (fun _ _ _ _ _ adm => adm) trace, ?_⟩
  exact OpContract.refines_stutter (fun op => (acceptContract pid op).toOpContract)
    (R := fun y a => y.acctOrEmpty k = a) (fun _ _ _ _ _ _ a adm rel _ keep => ⟨a, (keep k adm).trans rel, .inl rfl⟩)
    trace rfl

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM
  (Hygiene.auditNamespace "LeanSVM.Verify.OpContractAuto.")

end LeanSVM.Verify.OpContractAuto
