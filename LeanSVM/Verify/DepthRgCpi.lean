/-
  LeanSVM.Verify.DepthRgCpi
  Depth-indexed Rely-Guarantee CPI verification over `SepHeap` (`InvPub ∗ LockHeld ∗ R`),
  retiring axiom C7 constructively via `CalleeLinkDepth` call-stack discipline (`Fin 5`,
  indirect `A -> B -> A` reentrancy blocked, direct `A -> A` allowed) and ownership-transferring
  `cpi_sep_frame`.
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

/-- Caller reentrancy lock predicate over `PartialHeap`: key `lockKey` holds a locked account. -/
def LockHeld (lockKey : Pubkey) (isLocked : ChainAcct → Bool) : HeapPred :=
  ptsToPred lockKey (fun a => isLocked a = true)

/-- Caller unlocked state predicate over `PartialHeap`. -/
def Unlocked (lockKey : Pubkey) (isLocked : ChainAcct → Bool) : HeapPred :=
  ptsToPred lockKey (fun a => isLocked a = false)

/-- At a CPI/yield boundary, either public invariant `InvPub` holds or reentrancy lock is held. -/
def BoundaryInv (InvPub LockPred : HeapPred) : HeapPred :=
  InvPub ∨ₕ LockPred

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

/-! ### 2. Agave Call-Stack Reentrancy & Depth-Indexed Heap Semantics -/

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
    At `d = 0`, no CPI call succeeds (`False`). At `d + 1`, indirect reentrancy is blocked,
    registered callees execute with nested `DepthHeapStep ... d`, and unregistered external callees
    execute `fallback`. -/
def DepthHeapStep (reg : HeapProgRegistry)
    (fallback : List TxAccMeta → PartialHeap → PartialHeap → Prop) (callerId : Pubkey) :
    Nat → DepthCpiRel
  | 0 => fun _ _ _ _ _ => False
  | d + 1 => fun stack calleeId metas h h' =>
      stackIndirectReentrancy callerId stack calleeId = false ∧
      match reg calleeId with
      | some body =>
        let effStack := if stack.isEmpty then [callerId] else stack
        body (DepthHeapStep reg fallback callerId d) (calleeId :: effStack) calleeId metas h h'
      | none => fallback metas h h'

theorem DepthHeapStep_zero_false (reg : HeapProgRegistry)
    (fallback : List TxAccMeta → PartialHeap → PartialHeap → Prop)
    (callerId : Pubkey) (stack : List Pubkey) (calleeId : Pubkey)
    (metas : List TxAccMeta) (h h' : PartialHeap) :
    ¬ DepthHeapStep reg fallback callerId 0 stack calleeId metas h h' :=
  fun hf => hf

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

/-- Reflexivity of `Rely`. -/
def RelyRefl (Rely : RelyGuarRel) : Prop := ∀ h, Rely h h

/-- Transitivity of `Rely`. -/
def RelyTrans (Rely : RelyGuarRel) : Prop := ∀ h₁ h₂ h₃, Rely h₁ h₂ → Rely h₂ h₃ → Rely h₁ h₃

/-- `PreservesOutside hP h h'`: keys outside `dom(hP)` are identical in `h'` and `h`. -/
def PreservesOutside (hP h h' : PartialHeap) : Prop :=
  ∀ k : Pubkey, hP k = none → h' k = h k

/-- Every writable account meta in `metas` has its ownership inside `dom(hP)`. -/
def KeysWritableCovered (metas : List TxAccMeta) (hP : PartialHeap) : Prop :=
  ∀ m ∈ metas, m.isWritable = true → (hP m.key).isSome

/-- **Depth-Indexed Rely-Guarantee CPI Specification (`DepthRgSpec`)**:
    For any transferred callee-writable sub-heap `hCallee` satisfying `InvPub` and any disjoint
    caller frame `hR` (e.g. holding caller `LockHeld` and untouched accounts), any actual depth-`d`
    step `step stack calleeId metas (HeapUnion hCallee hR) h'` leaves keys outside `dom(hCallee)`
    untouched, satisfies `Guar` on the callee sub-heap, satisfies `Rely` globally, and restores
    `InvPub` on `restrictToDom h' hCallee`. -/
def DepthRgSpec (_d : Nat) (InvPub : HeapPred) (Rely Guar : RelyGuarRel) (step : DepthCpiRel) : Prop :=
  ∀ (stack : List Pubkey) (calleeId : Pubkey) (metas : List TxAccMeta)
    (hCallee hR h' : PartialHeap),
    HeapDisjoint hCallee hR →
    InvPub hCallee →
    step stack calleeId metas (HeapUnion hCallee hR) h' →
    PreservesOutside hCallee (HeapUnion hCallee hR) h' ∧
    Guar hCallee (restrictToDom h' hCallee) ∧
    Rely (HeapUnion hCallee hR) h' ∧
    InvPub (restrictToDom h' hCallee)

/-- Rely-Guarantee contract for an unregistered external callee `fallback`. -/
def FallbackRgOk (InvPub : HeapPred) (Rely Guar : RelyGuarRel)
    (fallback : List TxAccMeta → PartialHeap → PartialHeap → Prop) : Prop :=
  ∀ (metas : List TxAccMeta) (hCallee hR h' : PartialHeap),
    HeapDisjoint hCallee hR →
    InvPub hCallee →
    fallback metas (HeapUnion hCallee hR) h' →
    PreservesOutside hCallee (HeapUnion hCallee hR) h' ∧
    Guar hCallee (restrictToDom h' hCallee) ∧
    Rely (HeapUnion hCallee hR) h' ∧
    InvPub (restrictToDom h' hCallee)

/-- Assume-guarantee obligation for a registered program body `body`: assuming inner CPIs at
    depth `d` satisfy `DepthRgSpec d InvPub Rely Guar`, executing `body` satisfies
    `DepthRgSpec (d + 1) InvPub Rely Guar`. -/
def ProgRgOk (InvPub : HeapPred) (Rely Guar : RelyGuarRel) (body : HeapProgBody) : Prop :=
  ∀ (d : Nat) (inner : DepthCpiRel),
    DepthRgSpec d InvPub Rely Guar inner →
    DepthRgSpec (d + 1) InvPub Rely Guar (body inner)

/-- Depth-`0` CPI aborts vacuously satisfy `DepthRgSpec 0`. -/
theorem depthRgSpec_zero (reg : HeapProgRegistry)
    (fallback : List TxAccMeta → PartialHeap → PartialHeap → Prop) (callerId : Pubkey)
    (InvPub : HeapPred) (Rely Guar : RelyGuarRel) :
    DepthRgSpec 0 InvPub Rely Guar (DepthHeapStep reg fallback callerId 0) :=
  fun _ _ _ _ _ _ _ _ hFalse => False.elim hFalse

/-- **Rely-Guarantee Depth-Induction Lemma (`depth_rg_cpi_step_spec`)**:
    Proved by induction on `d : Nat`: if unregistered external callees satisfy `FallbackRgOk` and
    every registered body satisfies `ProgRgOk`, then `DepthHeapStep reg fallback callerId d`
    satisfies `DepthRgSpec d InvPub Rely Guar` for EVERY depth `d : Nat`. -/
theorem depth_rg_cpi_step_spec (reg : HeapProgRegistry)
    (fallback : List TxAccMeta → PartialHeap → PartialHeap → Prop) (callerId : Pubkey)
    (InvPub : HeapPred) (Rely Guar : RelyGuarRel)
    (hFallback : FallbackRgOk InvPub Rely Guar fallback)
    (hReg : ∀ cid body, reg cid = some body → ProgRgOk InvPub Rely Guar body) :
    ∀ d : Nat, DepthRgSpec d InvPub Rely Guar (DepthHeapStep reg fallback callerId d)
  | 0 => depthRgSpec_zero reg fallback callerId InvPub Rely Guar
  | d + 1 => by
    have ih := depth_rg_cpi_step_spec reg fallback callerId InvPub Rely Guar hFallback hReg d
    intro stack calleeId metas hCallee hR h' hd hInv hStep
    rcases hStep with ⟨_, hMatch⟩
    cases hLook : reg calleeId with
    | none =>
      rw [hLook] at hMatch
      exact hFallback metas hCallee hR h' hd hInv hMatch
    | some body =>
      rw [hLook] at hMatch
      exact hReg calleeId body hLook d (DepthHeapStep reg fallback callerId d) ih
        (calleeId :: (if stack.isEmpty then [callerId] else stack)) calleeId metas
        hCallee hR h' hd hInv hMatch

/-- Bridge from `DepthRgSpec` to `CpiSubHeapSpec` of `SepHeap`. -/
theorem cpiSubHeapSpec_of_depthRgSpec {d : Nat} {InvPub : HeapPred} {Rely Guar : RelyGuarRel}
    {step : DepthCpiRel} (hSpec : DepthRgSpec d InvPub Rely Guar step)
    (stack : List Pubkey) (calleeId : Pubkey) (metas : List TxAccMeta) :
    CpiSubHeapSpec (step stack calleeId metas) InvPub InvPub := by
  intro hP hR h' hd hInv hStep
  have hRes := hSpec stack calleeId metas hP hR h' hd hInv hStep
  exact ⟨hRes.1, hRes.2.2.2⟩

/-- **THEOREM (`depth_rg_cpi_sound`)**: Universal Depth-Indexed Rely-Guarantee Soundness Theorem
    over `SepHeap` (retiring axiom C7).
    For ANY depth `d : Nat`, ANY untrusted callback chain `DepthHeapStep`, and ANY arbitrary
    disjoint caller frame `R : HeapPred`:
    `(InvPub ∗ R) h` implies `(InvPub ∗ R) h' ∧ Rely h h'` on every resulting post-heap `h'`. -/
theorem depth_rg_cpi_sound (reg : HeapProgRegistry)
    (fallback : List TxAccMeta → PartialHeap → PartialHeap → Prop) (callerId : Pubkey)
    (InvPub R : HeapPred) (Rely Guar : RelyGuarRel)
    (hFallback : FallbackRgOk InvPub Rely Guar fallback)
    (hReg : ∀ cid body, reg cid = some body → ProgRgOk InvPub Rely Guar body)
    (d : Nat) (stack : List Pubkey) (calleeId : Pubkey) (metas : List TxAccMeta)
    {h h' : PartialHeap} (hPre : (InvPub ∗ R) h)
    (hStep : DepthHeapStep reg fallback callerId d stack calleeId metas h h') :
    (InvPub ∗ R) h' ∧ Rely h h' := by
  have hSpec := depth_rg_cpi_step_spec reg fallback callerId InvPub Rely Guar hFallback hReg d
  have hFrame := cpi_sep_frame (cpiSubHeapSpec_of_depthRgSpec hSpec stack calleeId metas) hPre hStep
  rcases hPre with ⟨hCallee, hR, hd, rfl, hInv, _⟩
  exact ⟨hFrame, (hSpec stack calleeId metas hCallee hR h' hd hInv hStep).2.2.1⟩

/-- Fin-bounded (`Fin MAX_INSTRUCTION_STACK_DEPTH`, Solana max CPI depth 4) corollary. -/
theorem depth_rg_cpi_sound_fin5 (reg : HeapProgRegistry)
    (fallback : List TxAccMeta → PartialHeap → PartialHeap → Prop) (callerId : Pubkey)
    (InvPub R : HeapPred) (Rely Guar : RelyGuarRel)
    (hFallback : FallbackRgOk InvPub Rely Guar fallback)
    (hReg : ∀ cid body, reg cid = some body → ProgRgOk InvPub Rely Guar body)
    (d : Fin MAX_INSTRUCTION_STACK_DEPTH) (stack : List Pubkey) (calleeId : Pubkey)
    (metas : List TxAccMeta) {h h' : PartialHeap} (hPre : (InvPub ∗ R) h)
    (hStep : DepthHeapStep reg fallback callerId d.val stack calleeId metas h h') :
    (InvPub ∗ R) h' ∧ Rely h h' :=
  depth_rg_cpi_sound reg fallback callerId InvPub R Rely Guar hFallback hReg d.val
    stack calleeId metas hPre hStep

/-- **THEOREM (`depth_rg_locked_callback_sound`)**: Depth-indexed locked-callback preservation.
    When the caller acquires its reentrancy lock (`LockHeld lockKey isLocked`) and transfers only
    callee-writable resources `InvPub` across an untrusted depth-`d` callback while keeping
    `LockHeld lockKey isLocked ∗ R_rest` in its disjoint frame, both `((InvPub ∗ LockHeld) ∗ R_rest)`
    and the lock state `h' lockKey = h lockKey` are automatically preserved with zero manual
    `k₁ ≠ k₂` boilerplate. -/
theorem depth_rg_locked_callback_sound (reg : HeapProgRegistry)
    (fallback : List TxAccMeta → PartialHeap → PartialHeap → Prop) (callerId : Pubkey)
    (InvPub R_rest : HeapPred) (lockKey : Pubkey) (isLocked : ChainAcct → Bool)
    (Rely Guar : RelyGuarRel)
    (hFallback : FallbackRgOk InvPub Rely Guar fallback)
    (hReg : ∀ cid body, reg cid = some body → ProgRgOk InvPub Rely Guar body)
    (d : Nat) (stack : List Pubkey) (calleeId : Pubkey) (metas : List TxAccMeta)
    {h h' : PartialHeap}
    (hPre : ((InvPub ∗ LockHeld lockKey isLocked) ∗ R_rest) h)
    (hStep : DepthHeapStep reg fallback callerId d stack calleeId metas h h') :
    ((InvPub ∗ LockHeld lockKey isLocked) ∗ R_rest) h' ∧
    Rely h h' ∧
    (∃ a, h' lockKey = some a ∧ isLocked a = true ∧ h' lockKey = h lockKey) := by
  have hAssocPre : (InvPub ∗ (LockHeld lockKey isLocked ∗ R_rest)) h :=
    sep_assoc InvPub (LockHeld lockKey isLocked) R_rest h hPre
  obtain ⟨hPostAssoc, hRely⟩ := depth_rg_cpi_sound reg fallback callerId InvPub
    (LockHeld lockKey isLocked ∗ R_rest) Rely Guar hFallback hReg d stack calleeId metas hAssocPre hStep
  have hSpec := depth_rg_cpi_step_spec reg fallback callerId InvPub Rely Guar hFallback hReg d
  rcases hAssocPre with ⟨hC, hLR, hd, rfl, hInv, hLRs⟩
  have hPres := (hSpec stack calleeId metas hC hLR h' hd hInv hStep).1
  obtain ⟨aPre, hPreEq, hPreLk⟩ := lockHeld_lookup hLRs
  have hCNone : hC lockKey = none := by
    rcases hd lockKey with hN | hRN
    · exact hN
    · rw [hPreEq] at hRN
      cases hRN
  have hKeyEq : h' lockKey = (HeapUnion hC hLR) lockKey := hPres lockKey hCNone
  have hPreUnion : (HeapUnion hC hLR) lockKey = some aPre := by
    simp [HeapUnion, hCNone, hPreEq]
  have hPost : ((InvPub ∗ LockHeld lockKey isLocked) ∗ R_rest) h' := by
    have h1 := (sep_assoc_iff InvPub (LockHeld lockKey isLocked) R_rest h').mpr hPostAssoc
    exact h1
  exact ⟨hPost, hRely, ⟨aPre, hKeyEq.trans hPreUnion, hPreLk, hKeyEq⟩⟩

/-- Yield/CPI boundary preservation over `BoundaryInv InvPub LockHeld := InvPub ∨ₕ LockHeld`:
    if callees preserve `BoundaryInv InvPub LockHeld`, arbitrary depth-`d` execution preserves
    `(BoundaryInv InvPub LockHeld) ∗ R`. -/
theorem depth_rg_boundary_inv_sound (reg : HeapProgRegistry)
    (fallback : List TxAccMeta → PartialHeap → PartialHeap → Prop) (callerId : Pubkey)
    (InvPub LockPred R : HeapPred) (Rely Guar : RelyGuarRel)
    (hFallback : FallbackRgOk (BoundaryInv InvPub LockPred) Rely Guar fallback)
    (hReg : ∀ cid body, reg cid = some body → ProgRgOk (BoundaryInv InvPub LockPred) Rely Guar body)
    (d : Nat) (stack : List Pubkey) (calleeId : Pubkey) (metas : List TxAccMeta)
    {h h' : PartialHeap} (hPre : (BoundaryInv InvPub LockPred ∗ R) h)
    (hStep : DepthHeapStep reg fallback callerId d stack calleeId metas h h') :
    (BoundaryInv InvPub LockPred ∗ R) h' ∧ Rely h h' :=
  depth_rg_cpi_sound reg fallback callerId (BoundaryInv InvPub LockPred) R Rely Guar
    hFallback hReg d stack calleeId metas hPre hStep

/-- Low-level memory Rely-Guarantee bridge to `CalleeLinkDepth.depthCpiHandler_preserves_inv_fin5`
    showing raw `SvmState.mem` invariants also hold up to `Fin MAX_INSTRUCTION_STACK_DEPTH` (`Fin 5`)
    without axiom C7. -/
theorem depthCpi_memory_rg_sound (reg : ProgramRegistry) (InvMem : (UInt64 → UInt8) → Prop)
    (fallback : VerifyCpiHandler) (hFallback : HandlerPreservesInv InvMem fallback)
    (hReg : ∀ calleeId p, reg calleeId = some p → ProgramPreservesCpiInv InvMem calleeId p)
    (d : Fin MAX_INSTRUCTION_STACK_DEPTH) (stack : List Pubkey) (linkedProgs : List (List UInt8)) :
    HandlerPreservesInv InvMem (depthCpiHandlerFin reg d fallback stack linkedProgs) :=
  depthCpiHandler_preserves_inv_fin5 reg InvMem fallback hFallback hReg d stack linkedProgs

/-! ### 4. Concrete Depth-2 Locked Callback Witness (`decide +kernel`) -/

private def kProgA : Pubkey := ⟨0xA1, 0, 0, 0⟩
private def kProgB : Pubkey := ⟨0xB2, 0, 0, 0⟩
private def kProgC : Pubkey := ⟨0xC3, 0, 0, 0⟩
private def kPubKey : Pubkey := ⟨1, 0, 0, 0⟩
private def kLockKey : Pubkey := ⟨2, 0, 0, 0⟩
private def kVaultKey : Pubkey := ⟨3, 0, 0, 0⟩

private def isByte0Locked (a : ChainAcct) : Bool :=
  a.data.size > 0 && a.data.get! 0 == 1

theorem witness_depth2_locked_callback_decide :
    let pubAcct : ChainAcct := { key := kPubKey, owner := kProgA, lamports := 500, data := ByteArray.empty }
    let pubPost : ChainAcct := { pubAcct with lamports := 250 }
    let lockAcct : ChainAcct := { key := kLockKey, owner := kProgA, lamports := 1, data := ByteArray.mk #[1] }
    let vaultAcct : ChainAcct := { key := kVaultKey, owner := kProgA, lamports := 900, data := ByteArray.empty }
    let hCallee := HeapSingleton kPubKey pubAcct
    let hLock := HeapSingleton kLockKey lockAcct
    let hVault := HeapSingleton kVaultKey vaultAcct
    let hFrame := HeapUnion hLock hVault
    let hPre := HeapUnion hCallee hFrame
    let hNext : PartialHeap := fun k => if k == kPubKey then some pubPost else hPre k
    let hPost := HeapUnion (restrictToDom hNext hCallee) hFrame
    let metas : List TxAccMeta := [{ key := kPubKey, isWritable := true }, { key := kLockKey, isWritable := false }]
    (stackIndirectReentrancy kProgA [kProgB, kProgA] kProgA &&
     !stackIndirectReentrancy kProgA [kProgB, kProgA] kProgC &&
     !stackIndirectReentrancy kProgA [kProgA] kProgA &&
     !metaIsWritable metas kLockKey && !metaIsWritable metas kVaultKey &&
     ([kPubKey, kLockKey, kVaultKey].all fun k =>
       ((hLock k).isNone || (hVault k).isNone) && ((hCallee k).isNone || (hFrame k).isNone)) &&
     ((hPost kPubKey).map ChainAcct.lamports == some 250) &&
     ((hPost kLockKey).map isByte0Locked == some true) &&
     ((hPost kVaultKey).map ChainAcct.lamports == some 900)) = true := by
  decide +kernel

/-- Concrete `SepHeap` + `DepthRgCpi` witness at depth 2 (`Fin 5`) with ZERO manual `k₁ ≠ k₂`
    hypotheses: arbitrary depth-2 callbacks preserve `LockHeld kLockKey` and `kVaultKey ↦ vaultAcct`. -/
theorem witness_depth2_locked_callback
    (reg : HeapProgRegistry)
    (fallback : List TxAccMeta → PartialHeap → PartialHeap → Prop)
    (InvPub : HeapPred) (Rely Guar : RelyGuarRel)
    (hFallback : FallbackRgOk InvPub Rely Guar fallback)
    (hReg : ∀ cid body, reg cid = some body → ProgRgOk InvPub Rely Guar body)
    (lockAcct vaultAcct : ChainAcct) (hLk : isByte0Locked lockAcct = true)
    (hCalleeSat : InvPub (HeapSingleton kPubKey
      { key := kPubKey, owner := kProgA, lamports := 500, data := ByteArray.empty }))
    {h' : PartialHeap}
    (hStep : DepthHeapStep reg fallback kProgA (⟨2, by decide⟩ : Fin MAX_INSTRUCTION_STACK_DEPTH).val
      [kProgA] kProgB [{ key := kPubKey, isWritable := true }]
      (HeapUnion (HeapUnion (HeapSingleton kPubKey
        { key := kPubKey, owner := kProgA, lamports := 500, data := ByteArray.empty })
        (HeapSingleton kLockKey lockAcct)) (HeapSingleton kVaultKey vaultAcct)) h') :
    kPubKey ≠ kLockKey ∧ kLockKey ≠ kVaultKey ∧
    ((InvPub ∗ LockHeld kLockKey isByte0Locked) ∗ (kVaultKey ↦ vaultAcct)) h' ∧
    h' kVaultKey = some vaultAcct := by
  have hNe1 : kPubKey ≠ kLockKey := by decide
  have hNe2 : kLockKey ≠ kVaultKey := by decide
  have hd1 : HeapDisjoint (HeapSingleton kPubKey
      { key := kPubKey, owner := kProgA, lamports := 500, data := ByteArray.empty })
      (HeapSingleton kLockKey lockAcct) := fun k => by
    by_cases h1 : k = kPubKey
    · subst h1
      exact Or.inr (by simp [HeapSingleton, hNe1])
    · exact Or.inl (by simp [HeapSingleton, h1])
  have hd2 : HeapDisjoint (HeapUnion (HeapSingleton kPubKey
      { key := kPubKey, owner := kProgA, lamports := 500, data := ByteArray.empty })
      (HeapSingleton kLockKey lockAcct)) (HeapSingleton kVaultKey vaultAcct) := fun k => by
    by_cases h3 : k = kVaultKey
    · subst h3
      have h13 : kVaultKey ≠ kPubKey := by decide
      exact Or.inl (by simp [HeapUnion, HeapSingleton, h13, hNe2.symm])
    · exact Or.inr (by simp [HeapSingleton, h3])
  have hPre : ((InvPub ∗ LockHeld kLockKey isByte0Locked) ∗ (kVaultKey ↦ vaultAcct))
      (HeapUnion (HeapUnion (HeapSingleton kPubKey
        { key := kPubKey, owner := kProgA, lamports := 500, data := ByteArray.empty })
        (HeapSingleton kLockKey lockAcct)) (HeapSingleton kVaultKey vaultAcct)) :=
    ⟨HeapUnion (HeapSingleton kPubKey
        { key := kPubKey, owner := kProgA, lamports := 500, data := ByteArray.empty })
        (HeapSingleton kLockKey lockAcct),
     HeapSingleton kVaultKey vaultAcct, hd2, rfl,
     ⟨HeapSingleton kPubKey { key := kPubKey, owner := kProgA, lamports := 500, data := ByteArray.empty },
      HeapSingleton kLockKey lockAcct, hd1, rfl, hCalleeSat,
      ⟨lockAcct, rfl, hLk⟩⟩, rfl⟩
  obtain ⟨hPost, _, _⟩ := depth_rg_locked_callback_sound reg fallback kProgA InvPub
    (kVaultKey ↦ vaultAcct) kLockKey isByte0Locked Rely Guar hFallback hReg
    2 [kProgA] kProgB [{ key := kPubKey, isWritable := true }] hPre hStep
  have hVault : h' kVaultKey = some vaultAcct :=
    sep_ptsTo_lookup (sep_comm _ (kVaultKey ↦ vaultAcct) h' hPost)
  exact ⟨hNe1, hNe2, hPost, hVault⟩

end LeanSVM.Verify.DepthRgCpi

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM
  (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DepthRgCpi.")
