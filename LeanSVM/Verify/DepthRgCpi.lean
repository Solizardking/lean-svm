/-
  LeanSVM.Verify.DepthRgCpi
  Depth-indexed Rely-Guarantee CPI verification over `SepHeap`, retiring axiom C7 via
  `CalleeLinkDepth.depthCpiFullHandler` refinement, call-stack discipline (`Fin 5`),
  Agave writable-meta framing (`KeysWritableCovered` + `AgaveHeapWriteRule`), and `cpi_sep_frame`.
-/
import LeanSVM.Verify.CalleeLinkDepth
import LeanSVM.Verify.SepHeap
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace LeanSVM.Verify.DepthRgCpi

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SepHeap LeanSVM.Verify.CalleeLinkDepth

/-! ### 1. Separation Logic Lock & Boundary Invariant Predicates -/

def orPred (P Q : HeapPred) : HeapPred := fun h => P h ∨ Q h
def andPred (P Q : HeapPred) : HeapPred := fun h => P h ∧ Q h
scoped infixr:30 " ∨ₕ " => orPred
scoped infixr:32 " ∧ₕ " => andPred

def LockHeld (lockKey : Pubkey) (isLocked : ChainAcct → Bool) : HeapPred :=
  ptsToPred lockKey (fun a => isLocked a = true)
def Unlocked (lockKey : Pubkey) (isLocked : ChainAcct → Bool) : HeapPred :=
  ptsToPred lockKey (fun a => isLocked a = false)
def BoundaryInv (InvPub LockPred : HeapPred) : HeapPred := InvPub ∨ₕ LockPred
theorem boundaryInv_of_pub {InvPub LockPred : HeapPred} : InvPub ⊢ₕ BoundaryInv InvPub LockPred :=
  fun _ h => Or.inl h
theorem boundaryInv_of_lock {InvPub LockPred : HeapPred} : LockPred ⊢ₕ BoundaryInv InvPub LockPred :=
  fun _ h => Or.inr h
theorem lockHeld_lookup {lockKey : Pubkey} {isLocked : ChainAcct → Bool} {R : HeapPred}
    {h : PartialHeap} (hSat : (LockHeld lockKey isLocked ∗ R) h) :
    ∃ a, h lockKey = some a ∧ isLocked a = true := by
  rcases hSat with ⟨h1, h2, _, rfl, ⟨a, rfl, hLk⟩, _⟩
  exact ⟨a, by simp [HeapUnion, HeapSingleton], hLk⟩
theorem sep_lockHeld_ne_left {k lockKey : Pubkey} {a : ChainAcct}
    {isLocked : ChainAcct → Bool} {R : HeapPred} {h : PartialHeap}
    (hSat : ((k ↦ a) ∗ (LockHeld lockKey isLocked ∗ R)) h) : k ≠ lockKey := by
  rcases hSat with ⟨h1, h23, hd, _, rfl, ⟨h2, h3, hd23, rfl, ⟨aLk, rfl, _⟩, _⟩⟩
  have h12 := (HeapDisjoint_union_right.mp hd).1
  exact sep_ptsTo_ne ⟨HeapSingleton k a, HeapSingleton lockKey aLk, h12, rfl, rfl, rfl⟩

/-! ### 2. Agave Writable-Meta Writeback Rule & Call-Stack Discipline -/

def AgaveHeapWriteRule (metas : List TxAccMeta) (h h' : PartialHeap) : Prop :=
  ∀ k : Pubkey, metaIsWritable metas k = false → h' k = h k
def PreservesOutside (hP h h' : PartialHeap) : Prop := ∀ k : Pubkey, hP k = none → h' k = h k
def KeysWritableCovered (metas : List TxAccMeta) (hP : PartialHeap) : Prop :=
  ∀ m ∈ metas, m.isWritable = true → (hP m.key).isSome

theorem agaveHeapWriteRule_preservesOutside {metas : List TxAccMeta} {hP hR h' : PartialHeap}
    (hCov : KeysWritableCovered metas hP) (hWrite : AgaveHeapWriteRule metas (HeapUnion hP hR) h') :
    PreservesOutside hP (HeapUnion hP hR) h' :=
  fun _ hkNone => hWrite _ (metaIsWritable_false_of_none metas hP hCov hkNone)

theorem commitTx_preservesOutside_of_keysWritableCovered (c : Chain) (metas : List TxAccMeta)
    (signers : List Pubkey) (sPost : SvmState) {hP hR : PartialHeap}
    (hEq : c.accts = HeapUnion hP hR) (hCov : KeysWritableCovered metas hP) :
    AgaveHeapWriteRule metas (HeapUnion hP hR) (commitTx c metas signers sPost).accts ∧
    PreservesOutside hP (HeapUnion hP hR) (commitTx c metas signers sPost).accts := by
  have hWrite : AgaveHeapWriteRule metas (HeapUnion hP hR) (commitTx c metas signers sPost).accts := by
    intro k hkRO
    exact (hEq ▸ commitTx_readOnly_eq c metas signers sPost hkRO)
  exact ⟨hWrite, agaveHeapWriteRule_preservesOutside hCov hWrite⟩

/-- Agave instruction-stack indirect-reentrancy check over program keys. -/
def stackIndirectReentrancy (callerId : Pubkey) (stack : List Pubkey) (calleeId : Pubkey) : Bool :=
  let effStack := if stack.isEmpty then [callerId] else stack
  let currentProg := effStack.headD callerId
  effStack.contains calleeId && calleeId != currentProg

theorem stackIndirectReentrancy_eq_isIndirectReentrancy
    (inv : CpiInvocation) (stack : List Pubkey) (calleeId : Pubkey) :
    stackIndirectReentrancy (bytesToPubkey inv.callerProgramId) stack calleeId =
      isIndirectReentrancy inv stack calleeId := rfl

theorem stackIndirectReentrancy_indirect_true {a b : Pubkey} (hne : a ≠ b) :
    stackIndirectReentrancy a [b, a] a = true := by
  simp [stackIndirectReentrancy, hne]

theorem stackIndirectReentrancy_direct_self_false (a : Pubkey) :
    stackIndirectReentrancy a [a] a = false := by
  simp [stackIndirectReentrancy]

/-- Depth-indexed CPI transition relation over `PartialHeap`. -/
abbrev DepthCpiRel : Type := List Pubkey → Pubkey → List TxAccMeta → PartialHeap → PartialHeap → Prop

/-- Registered callee body parameterized by its inner depth-`d` CPI relation. -/
abbrev HeapProgBody : Type := DepthCpiRel → DepthCpiRel

/-- Registry mapping known program IDs to their Rely-Guarantee bodies. -/
abbrev HeapProgRegistry : Type := Pubkey → Option HeapProgBody

/-- Depth-indexed multi-program CPI execution relation over `PartialHeap`.
    At `d = 0`, no CPI call succeeds (`False`). At `d + 1`, enforces Agave's indirect
    reentrancy check and `AgaveHeapWriteRule metas h h'`, dispatching registered bodies to
    nested depth `d` and unregistered callees to `fallback`. -/
def DepthHeapStep (reg : HeapProgRegistry)
    (fallback : List TxAccMeta → PartialHeap → PartialHeap → Prop) (callerId : Pubkey) :
    Nat → DepthCpiRel
  | 0 => fun _ _ _ _ _ => False
  | d + 1 => fun stack calleeId metas h h' =>
      stackIndirectReentrancy callerId stack calleeId = false ∧
      AgaveHeapWriteRule metas h h' ∧
      match reg calleeId with
      | some body =>
        let effStack := if stack.isEmpty then [callerId] else stack
        body (DepthHeapStep reg fallback callerId d) (calleeId :: effStack) calleeId metas h h'
      | none => fallback metas h h'

theorem DepthHeapStep_zero_false (reg : HeapProgRegistry)
    (fallback : List TxAccMeta → PartialHeap → PartialHeap → Prop)
    (callerId : Pubkey) (stack : List Pubkey) (calleeId : Pubkey)
    (metas : List TxAccMeta) (h h' : PartialHeap) :
    ¬ DepthHeapStep reg fallback callerId 0 stack calleeId metas h h' := fun hf => hf
theorem DepthHeapStep_indirect_reentrancy_false (reg : HeapProgRegistry)
    (fallback : List TxAccMeta → PartialHeap → PartialHeap → Prop)
    (callerId : Pubkey) (d : Nat) (stack : List Pubkey) (calleeId : Pubkey)
    (metas : List TxAccMeta) (h h' : PartialHeap)
    (hReent : stackIndirectReentrancy callerId stack calleeId = true) :
    ¬ DepthHeapStep reg fallback callerId (d + 1) stack calleeId metas h h' := by
  rintro ⟨hFalse, _⟩
  rw [hReent] at hFalse
  cases hFalse

/-! ### 3. Depth-Indexed Rely-Guarantee Specification & Induction Theorem -/

/-- Binary relation over `PartialHeap` used for Rely and Guarantee conditions. -/
abbrev RelyGuarRel : Type := PartialHeap → PartialHeap → Prop

def DepthRgSpec (_d : Nat) (InvPub : HeapPred) (Rely Guar : RelyGuarRel) (step : DepthCpiRel) : Prop :=
  ∀ (stack : List Pubkey) (calleeId : Pubkey) (metas : List TxAccMeta) (hCallee hR h' : PartialHeap),
    HeapDisjoint hCallee hR → KeysWritableCovered metas hCallee → InvPub hCallee →
    step stack calleeId metas (HeapUnion hCallee hR) h' →
    PreservesOutside hCallee (HeapUnion hCallee hR) h' ∧
    Guar hCallee (restrictToDom h' hCallee) ∧
    Rely (HeapUnion hCallee hR) h' ∧ InvPub (restrictToDom h' hCallee)

def FallbackRgOk (InvPub : HeapPred) (Rely Guar : RelyGuarRel)
    (fallback : List TxAccMeta → PartialHeap → PartialHeap → Prop) : Prop :=
  ∀ (metas : List TxAccMeta) (hCallee hR h' : PartialHeap),
    HeapDisjoint hCallee hR → KeysWritableCovered metas hCallee → InvPub hCallee →
    AgaveHeapWriteRule metas (HeapUnion hCallee hR) h' → fallback metas (HeapUnion hCallee hR) h' →
    Guar hCallee (restrictToDom h' hCallee) ∧
    Rely (HeapUnion hCallee hR) h' ∧ InvPub (restrictToDom h' hCallee)

def ProgRgOk (InvPub : HeapPred) (Rely Guar : RelyGuarRel) (body : HeapProgBody) : Prop :=
  ∀ (d : Nat) (inner : DepthCpiRel), DepthRgSpec d InvPub Rely Guar inner →
    ∀ (stack : List Pubkey) (calleeId : Pubkey) (metas : List TxAccMeta) (hCallee hR h' : PartialHeap),
      HeapDisjoint hCallee hR → KeysWritableCovered metas hCallee → InvPub hCallee →
      AgaveHeapWriteRule metas (HeapUnion hCallee hR) h' →
      body inner stack calleeId metas (HeapUnion hCallee hR) h' →
      Guar hCallee (restrictToDom h' hCallee) ∧
      Rely (HeapUnion hCallee hR) h' ∧ InvPub (restrictToDom h' hCallee)

theorem depthRgSpec_zero (reg : HeapProgRegistry)
    (fallback : List TxAccMeta → PartialHeap → PartialHeap → Prop) (callerId : Pubkey)
    (InvPub : HeapPred) (Rely Guar : RelyGuarRel) :
    DepthRgSpec 0 InvPub Rely Guar (DepthHeapStep reg fallback callerId 0) :=
  fun _ _ _ _ _ _ _ _ _ hFalse => False.elim hFalse

theorem depth_rg_cpi_step_spec (reg : HeapProgRegistry)
    (fallback : List TxAccMeta → PartialHeap → PartialHeap → Prop) (callerId : Pubkey)
    (InvPub : HeapPred) (Rely Guar : RelyGuarRel)
    (hFallback : FallbackRgOk InvPub Rely Guar fallback)
    (hReg : ∀ cid body, reg cid = some body → ProgRgOk InvPub Rely Guar body) :
    ∀ d : Nat, DepthRgSpec d InvPub Rely Guar (DepthHeapStep reg fallback callerId d)
  | 0 => depthRgSpec_zero reg fallback callerId InvPub Rely Guar
  | d + 1 => by
    have ih := depth_rg_cpi_step_spec reg fallback callerId InvPub Rely Guar hFallback hReg d
    intro stack calleeId metas hCallee hR h' hd hCov hInv hStep
    rcases hStep with ⟨_, hWrite, hMatch⟩
    have hPres := agaveHeapWriteRule_preservesOutside hCov hWrite
    cases hLook : reg calleeId with
    | none =>
      rw [hLook] at hMatch
      have hRes := hFallback metas hCallee hR h' hd hCov hInv hWrite hMatch
      exact ⟨hPres, hRes.1, hRes.2.1, hRes.2.2⟩
    | some body =>
      rw [hLook] at hMatch
      have hRes := hReg calleeId body hLook d (DepthHeapStep reg fallback callerId d) ih
        (calleeId :: (if stack.isEmpty then [callerId] else stack)) calleeId metas
        hCallee hR h' hd hCov hInv hWrite hMatch
      exact ⟨hPres, hRes.1, hRes.2.1, hRes.2.2⟩

theorem cpiSubHeapSpec_of_depthRgSpec {d : Nat} {InvPub : HeapPred} {Rely Guar : RelyGuarRel}
    {step : DepthCpiRel} (hSpec : DepthRgSpec d InvPub Rely Guar step)
    (stack : List Pubkey) (calleeId : Pubkey) (metas : List TxAccMeta)
    (hCovAll : ∀ hP : PartialHeap, InvPub hP → KeysWritableCovered metas hP) :
    CpiSubHeapSpec (step stack calleeId metas) InvPub InvPub := by
  intro hP hR h' hd hInv hStep
  have hRes := hSpec stack calleeId metas hP hR h' hd (hCovAll hP hInv) hInv hStep
  exact ⟨hRes.1, hRes.2.2.2⟩

theorem depth_rg_cpi_sound (reg : HeapProgRegistry)
    (fallback : List TxAccMeta → PartialHeap → PartialHeap → Prop) (callerId : Pubkey)
    (InvPub R : HeapPred) (Rely Guar : RelyGuarRel)
    (hFallback : FallbackRgOk InvPub Rely Guar fallback)
    (hReg : ∀ cid body, reg cid = some body → ProgRgOk InvPub Rely Guar body)
    (d : Nat) (stack : List Pubkey) (calleeId : Pubkey) (metas : List TxAccMeta)
    (hCov : ∀ hP, InvPub hP → KeysWritableCovered metas hP)
    {h h' : PartialHeap} (hPre : (InvPub ∗ R) h)
    (hStep : DepthHeapStep reg fallback callerId d stack calleeId metas h h') :
    (InvPub ∗ R) h' ∧ Rely h h' := by
  have hSpec := depth_rg_cpi_step_spec reg fallback callerId InvPub Rely Guar hFallback hReg d
  have hFrame := cpi_sep_frame
    (cpiSubHeapSpec_of_depthRgSpec hSpec stack calleeId metas hCov) hPre hStep
  rcases hPre with ⟨hCallee, hR, hd, rfl, hInv, _⟩
  exact ⟨hFrame, (hSpec stack calleeId metas hCallee hR h' hd (hCov hCallee hInv) hInv hStep).2.2.1⟩

/-- Fin-bounded (`Fin MAX_INSTRUCTION_STACK_DEPTH`, Solana max CPI depth 4) corollary. -/
theorem depth_rg_cpi_sound_fin5 (reg : HeapProgRegistry)
    (fallback : List TxAccMeta → PartialHeap → PartialHeap → Prop) (callerId : Pubkey)
    (InvPub R : HeapPred) (Rely Guar : RelyGuarRel)
    (hFallback : FallbackRgOk InvPub Rely Guar fallback)
    (hReg : ∀ cid body, reg cid = some body → ProgRgOk InvPub Rely Guar body)
    (d : Fin MAX_INSTRUCTION_STACK_DEPTH) (stack : List Pubkey) (calleeId : Pubkey)
    (metas : List TxAccMeta) (hCov : ∀ hP, InvPub hP → KeysWritableCovered metas hP)
    {h h' : PartialHeap} (hPre : (InvPub ∗ R) h)
    (hStep : DepthHeapStep reg fallback callerId d.val stack calleeId metas h h') :
    (InvPub ∗ R) h' ∧ Rely h h' :=
  depth_rg_cpi_sound reg fallback callerId InvPub R Rely Guar hFallback hReg d.val
    stack calleeId metas hCov hPre hStep

/-- **THEOREM (`depth_rg_locked_callback_sound`)**: Depth-indexed locked-callback preservation.
    Derives `KeysWritableCovered` preservation on the caller lock and untouched `R_rest` via
    `InvPub`-coverage without needing manual `k₁ ≠ k₂` boilerplate. -/
theorem depth_rg_locked_callback_sound (reg : HeapProgRegistry)
    (fallback : List TxAccMeta → PartialHeap → PartialHeap → Prop) (callerId : Pubkey)
    (InvPub R_rest : HeapPred) (lockKey : Pubkey) (isLocked : ChainAcct → Bool)
    (Rely Guar : RelyGuarRel)
    (hFallback : FallbackRgOk InvPub Rely Guar fallback)
    (hReg : ∀ cid body, reg cid = some body → ProgRgOk InvPub Rely Guar body)
    (d : Nat) (stack : List Pubkey) (calleeId : Pubkey) (metas : List TxAccMeta)
    {h h' : PartialHeap}
    (hCov : ∀ hC, InvPub hC → KeysWritableCovered metas hC)
    (hPre : ((InvPub ∗ LockHeld lockKey isLocked) ∗ R_rest) h)
    (hStep : DepthHeapStep reg fallback callerId d stack calleeId metas h h') :
    ((InvPub ∗ LockHeld lockKey isLocked) ∗ R_rest) h' ∧
    Rely h h' ∧
    (∃ a, h' lockKey = some a ∧ isLocked a = true ∧ h' lockKey = h lockKey) := by
  have hAssocPre : (InvPub ∗ (LockHeld lockKey isLocked ∗ R_rest)) h :=
    sep_assoc InvPub (LockHeld lockKey isLocked) R_rest h hPre
  have hSpec := depth_rg_cpi_step_spec reg fallback callerId InvPub Rely Guar hFallback hReg d
  have hFrame := cpi_sep_frame
    (cpiSubHeapSpec_of_depthRgSpec hSpec stack calleeId metas hCov) hAssocPre hStep
  rcases hAssocPre with ⟨hC, hLR, hd, rfl, hInv, hLRs⟩
  have hRes := hSpec stack calleeId metas hC hLR h' hd (hCov hC hInv) hInv hStep
  obtain ⟨aPre, hPreEq, hPreLk⟩ := lockHeld_lookup hLRs
  have hCNone : hC lockKey = none := by
    rcases hd lockKey with hN | hRN
    · exact hN
    · rw [hPreEq] at hRN
      cases hRN
  have hKeyEq : h' lockKey = (HeapUnion hC hLR) lockKey := hRes.1 lockKey hCNone
  have hPreUnion : (HeapUnion hC hLR) lockKey = some aPre := by
    simp [HeapUnion, hCNone, hPreEq]
  have hPost : ((InvPub ∗ LockHeld lockKey isLocked) ∗ R_rest) h' :=
    (sep_assoc_iff InvPub (LockHeld lockKey isLocked) R_rest h').mpr hFrame
  exact ⟨hPost, hRes.2.2.1, ⟨aPre, hKeyEq.trans hPreUnion, hPreLk, hKeyEq⟩⟩

/-- Yield/CPI boundary preservation over `BoundaryInv InvPub LockHeld := InvPub ∨ₕ LockHeld`. -/
theorem depth_rg_boundary_inv_sound (reg : HeapProgRegistry)
    (fallback : List TxAccMeta → PartialHeap → PartialHeap → Prop) (callerId : Pubkey)
    (InvPub LockPred R : HeapPred) (Rely Guar : RelyGuarRel)
    (hFallback : FallbackRgOk (BoundaryInv InvPub LockPred) Rely Guar fallback)
    (hReg : ∀ cid body, reg cid = some body → ProgRgOk (BoundaryInv InvPub LockPred) Rely Guar body)
    (d : Nat) (stack : List Pubkey) (calleeId : Pubkey) (metas : List TxAccMeta)
    (hCov : ∀ hP, BoundaryInv InvPub LockPred hP → KeysWritableCovered metas hP)
    {h h' : PartialHeap} (hPre : (BoundaryInv InvPub LockPred ∗ R) h)
    (hStep : DepthHeapStep reg fallback callerId d stack calleeId metas h h') :
    (BoundaryInv InvPub LockPred ∗ R) h' ∧ Rely h h' :=
  depth_rg_cpi_sound reg fallback callerId (BoundaryInv InvPub LockPred) R Rely Guar
    hFallback hReg d stack calleeId metas hCov hPre hStep

/-! ### 4. Refinement Bridge from `CalleeLinkDepth.depthCpiFullHandler` to `DepthHeapStep` -/

/-- Decoded transaction account metas from `CpiInvocation` in caller memory `mem`. -/
def invTxMetas (mem : UInt64 → UInt8) (inv : CpiInvocation) : List TxAccMeta :=
  (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat).map fun m =>
    { key := memReadPubkey mem m.pubkeyPtr
      isWritable := m.isWritable }

/-- Memory abstraction `abs` respects `commitCpiCalleeWritable` write-lock locality under
    non-aliasing invariant `wfInv` when writes confined to writable `cpiInfoPool inv`
    spans preserve `abs` on non-writable keys. -/
def MemToHeapLocal (wfInv : (UInt64 → UInt8) → CpiInvocation → Prop)
    (abs : (UInt64 → UInt8) → PartialHeap) : Prop :=
  ∀ mem proposedMem inv, wfInv mem inv →
    (∀ x : UInt64,
      (∀ info ∈ cpiInfoPool inv, cpiMetaAllowsWrite mem inv info = true → ¬ inSpanNat info.ownerPtr 32 x) →
      (∀ info ∈ cpiInfoPool inv, cpiMetaAllowsWrite mem inv info = true → ¬ inSpanNat (info.infoPtr + 16) 8 x) →
      (∀ info ∈ cpiInfoPool inv, cpiMetaAllowsWrite mem inv info = true → ¬ inSpanNat (info.lamportsPtr + 8) 8 x) →
      (∀ info ∈ cpiInfoPool inv, cpiMetaAllowsWrite mem inv info = true →
        ¬ inSpanNat info.dataPtr info.dataLen.toNat x) →
      (∀ info ∈ cpiInfoPool inv, cpiMetaAllowsWrite mem inv info = true → ¬ inSpan info.lamportsPtr 8 x) →
      proposedMem x = mem x) →
    AgaveHeapWriteRule (invTxMetas mem inv) (abs mem) (abs proposedMem)

/-- Concrete refinement hypothesis linking `execReg : ProgramRegistry` and `fallback` to
    `heapReg : HeapProgRegistry` and `heapFallback` under `abs` and `wfState`. -/
structure DepthCpiRefines (execReg : ProgramRegistry) (heapReg : HeapProgRegistry)
    (fallback : VerifyCpiFullHandler)
    (heapFallback : List TxAccMeta → PartialHeap → PartialHeap → Prop)
    (abs : (UInt64 → UInt8) → PartialHeap)
    (wfState : Nat → List Pubkey → List (List UInt8) → (UInt64 → UInt8) → CpiInvocation → Prop)
    (callerId : Pubkey) : Prop where
  absLocal : MemToHeapLocal
    (fun m i => ∃ d stack lp, wfState (d + 1) stack lp m i) abs
  fallbackRefines : ∀ (d : Nat) (stack : List Pubkey) (lp : List (List UInt8))
    (mem proposedMem : UInt64 → UInt8) (inv : CpiInvocation),
    wfState (d + 1) stack lp mem inv →
    (stack.isEmpty = false ∨ bytesToPubkey inv.callerProgramId = callerId) →
    isIndirectReentrancy inv stack (memReadPubkey mem inv.progKeyPtr) = false →
    execReg (memReadPubkey mem inv.progKeyPtr) = none →
    (fallback mem inv).1 = (0, proposedMem) →
    heapReg (memReadPubkey mem inv.progKeyPtr) = none ∧
    AgaveHeapWriteRule (invTxMetas mem inv) (abs mem) (abs proposedMem) ∧
    heapFallback (invTxMetas mem inv) (abs mem) (abs proposedMem)
  regRefines : ∀ calleeId callee,
    execReg calleeId = some callee →
    ∃ body, heapReg calleeId = some body ∧
      ∀ (d : Nat) (stack : List Pubkey) (linkedProgs : List (List UInt8))
        (mem : UInt64 → UInt8) (inv : CpiInvocation) (cs cs' : SvmState),
        wfState (d + 1) stack linkedProgs mem inv →
        (stack.isEmpty = false ∨ bytesToPubkey inv.callerProgramId = callerId) →
        memReadPubkey mem inv.progKeyPtr = calleeId →
        isIndirectReentrancy inv stack calleeId = false →
        let effStack := if stack.isEmpty then [callerId] else stack
        let innerFull := depthCpiFullHandler execReg d fallback (calleeId :: effStack) linkedProgs
        (∀ m i p, wfState d (calleeId :: effStack) linkedProgs m i →
          (innerFull m i).1 = (0, p) →
          DepthHeapStep heapReg heapFallback callerId d
            (calleeId :: effStack) (memReadPubkey m i.progKeyPtr) (invTxMetas m i) (abs m) (abs p)) →
        marshalCpiCalleeStateWith calleeId mem inv
          (fun m i => (innerFull m i).1) linkedProgs (fun m i => (innerFull m i).2) = some cs →
        callee ACC_MEM_LO cs = .ok () cs' →
        body (DepthHeapStep heapReg heapFallback callerId d) (calleeId :: effStack) calleeId
          (invTxMetas mem inv) (abs mem) (abs (commitCpiCalleeWritable mem inv cs'))

/-- Refinement theorem connecting `depthCpiFullHandler` to `DepthHeapStep`. -/
theorem depthCpiFullHandler_refines_depthHeapStep
    {execReg : ProgramRegistry} {heapReg : HeapProgRegistry}
    {fallback : VerifyCpiFullHandler}
    {heapFallback : List TxAccMeta → PartialHeap → PartialHeap → Prop}
    {abs : (UInt64 → UInt8) → PartialHeap}
    {wfState : Nat → List Pubkey → List (List UInt8) → (UInt64 → UInt8) → CpiInvocation → Prop}
    {callerId : Pubkey}
    (hRef : DepthCpiRefines execReg heapReg fallback heapFallback abs wfState callerId) :
    ∀ (d : Nat) (stack : List Pubkey) (linkedProgs : List (List UInt8))
      (mem proposedMem : UInt64 → UInt8) (inv : CpiInvocation),
      wfState d stack linkedProgs mem inv →
      (stack.isEmpty = false ∨ bytesToPubkey inv.callerProgramId = callerId) →
      (depthCpiFullHandler execReg d fallback stack linkedProgs mem inv).1 = (0, proposedMem) →
      DepthHeapStep heapReg heapFallback callerId d
        stack (memReadPubkey mem inv.progKeyPtr) (invTxMetas mem inv)
        (abs mem) (abs proposedMem)
  | 0, _, _, mem, proposedMem, inv, _, _, hOk => by
    unfold depthCpiFullHandler at hOk
    cases hOk
  | d + 1, stack, linkedProgs, mem, proposedMem, inv, hWf, hCaller, hOk => by
    have ih := depthCpiFullHandler_refines_depthHeapStep hRef d
    have hReentFalse : isIndirectReentrancy inv stack (memReadPubkey mem inv.progKeyPtr) = false := by
      cases hR : isIndirectReentrancy inv stack (memReadPubkey mem inv.progKeyPtr) with
      | false => rfl
      | true =>
        unfold depthCpiFullHandler at hOk
        simp [hR] at hOk
    have hEffEq : (if stack.isEmpty then [bytesToPubkey inv.callerProgramId] else stack) =
        (if stack.isEmpty then [callerId] else stack) := by
      rcases hCaller with hStk | hCid
      · simp [hStk]
      · simp [hCid]
    have hStackFalse : stackIndirectReentrancy callerId stack (memReadPubkey mem inv.progKeyPtr) = false := by
      rcases hCaller with hStk | hCid
      · cases stack with
        | nil => simp at hStk
        | cons x xs => simpa [stackIndirectReentrancy, isIndirectReentrancy] using hReentFalse
      · rw [← hCid, stackIndirectReentrancy_eq_isIndirectReentrancy]
        exact hReentFalse
    cases hExec : execReg (memReadPubkey mem inv.progKeyPtr) with
    | none =>
      have hFbRun : (fallback mem inv).1 = (0, proposedMem) := by
        unfold depthCpiFullHandler at hOk
        simpa [hReentFalse, hExec] using hOk
      obtain ⟨hHeapNone, hWrite, hFb⟩ := hRef.fallbackRefines d stack linkedProgs mem proposedMem inv
        hWf hCaller hReentFalse hExec hFbRun
      refine ⟨hStackFalse, hWrite, ?_⟩
      rw [hHeapNone]
      exact hFb
    | some callee =>
      have hOk' : (depthCpiFullHandler execReg (d + 1) fallback stack linkedProgs mem inv).1 =
          (0, proposedMem) := hOk
      obtain ⟨_, cs, cs', hM, hRun, rfl, _⟩ :=
        depthCpiFullHandler_callee_ok execReg d fallback stack linkedProgs mem proposedMem inv callee hExec hOk'
      obtain ⟨body, hHeapSome, hBodyRef⟩ := hRef.regRefines (memReadPubkey mem inv.progKeyPtr) callee hExec
      have hWrite : AgaveHeapWriteRule (invTxMetas mem inv)
          (abs mem) (abs (commitCpiCalleeWritable mem inv cs')) :=
        hRef.absLocal mem (commitCpiCalleeWritable mem inv cs') inv ⟨d, stack, linkedProgs, hWf⟩
          fun x h1 h2 h3 h4 h5 => commitCpiCalleeWritable_preserves_outside mem inv cs' x h1 h2 h3 h4 h5
      refine ⟨hStackFalse, hWrite, ?_⟩
      rw [hHeapSome]
      rw [hEffEq] at hM
      exact hBodyRef d stack linkedProgs mem inv cs cs' hWf hCaller rfl hReentFalse
        (fun m i p hWfI hInner => ih _ linkedProgs m p i hWfI (Or.inl rfl) hInner)
        hM hRun

/-- End-to-end RG corollary over `depthCpiFullHandler` with `KeysWritableCovered` scoped to `invTxMetas mem inv`. -/
theorem depthCpiFullHandler_rg_sep_sound
    {execReg : ProgramRegistry} {heapReg : HeapProgRegistry}
    {fallback : VerifyCpiFullHandler}
    {heapFallback : List TxAccMeta → PartialHeap → PartialHeap → Prop}
    {abs : (UInt64 → UInt8) → PartialHeap}
    {wfState : Nat → List Pubkey → List (List UInt8) → (UInt64 → UInt8) → CpiInvocation → Prop}
    {callerId : Pubkey}
    (hRef : DepthCpiRefines execReg heapReg fallback heapFallback abs wfState callerId)
    (InvPub R : HeapPred) (Rely Guar : RelyGuarRel)
    (hFallbackOk : FallbackRgOk InvPub Rely Guar heapFallback)
    (hRegOk : ∀ cid body, heapReg cid = some body → ProgRgOk InvPub Rely Guar body)
    (d : Nat) (stack : List Pubkey) (linkedProgs : List (List UInt8))
    (mem proposedMem : UInt64 → UInt8) (inv : CpiInvocation)
    (hWf : wfState d stack linkedProgs mem inv)
    (hCov : ∀ hP, InvPub hP → KeysWritableCovered (invTxMetas mem inv) hP)
    (hCaller : stack.isEmpty = false ∨ bytesToPubkey inv.callerProgramId = callerId)
    (hPre : (InvPub ∗ R) (abs mem))
    (hOk : (depthCpiFullHandler execReg d fallback stack linkedProgs mem inv).1 = (0, proposedMem)) :
    (InvPub ∗ R) (abs proposedMem) ∧ Rely (abs mem) (abs proposedMem) :=
  depth_rg_cpi_sound heapReg heapFallback callerId InvPub R Rely Guar hFallbackOk hRegOk
    d stack (memReadPubkey mem inv.progKeyPtr) (invTxMetas mem inv) hCov hPre
    (depthCpiFullHandler_refines_depthHeapStep hRef d stack linkedProgs mem proposedMem inv hWf hCaller hOk)

/-- Low-level memory RG bridge to `CalleeLinkDepth.depthCpiHandler_preserves_inv_fin5`. -/
theorem depthCpi_memory_rg_sound (reg : ProgramRegistry) (InvMem : (UInt64 → UInt8) → Prop)
    (fallback : VerifyCpiHandler) (hFallback : HandlerPreservesInv InvMem fallback)
    (hReg : ∀ calleeId p, reg calleeId = some p → ProgramPreservesCpiInv InvMem calleeId p)
    (d : Fin MAX_INSTRUCTION_STACK_DEPTH) (stack : List Pubkey) (linkedProgs : List (List UInt8)) :
    HandlerPreservesInv InvMem (depthCpiHandlerFin reg d fallback stack linkedProgs) :=
  depthCpiHandler_preserves_inv_fin5 reg InvMem fallback hFallback hReg d stack linkedProgs

end LeanSVM.Verify.DepthRgCpi

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM
  (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DepthRgCpi.")
