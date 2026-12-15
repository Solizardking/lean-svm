/-
  LeanSVM.Verify.DepthRgCpiWitness
  Zero-hypothesis end-to-end depth-2 locked callback witness (`Fin 5`) for `DepthRgCpi`
  and `CalleeLinkDepth.depthCpiFullHandler`:
  - Concrete `kProgA`, `kProgB`, `kProgC`, `wInvPub`, `wRely`, `wGuar`, `wFallback`, `wReg`
  - All RG obligations (`wFallback_ok`, `wReg_ok`, `wCov_ok`, `wPre_ok`) proved from 0 hypotheses
  - Concrete depth-2 `B -> C` `DepthHeapStep` constructed AND `A -> B -> A` reentrancy disproved
  - Concrete `CalleeLinkDepth.ProgramRegistry` (`execReg`) executed via `depthCpiFullHandler`
    with `decide +kernel`, verifying `A -> B -> C` (`500 -> 550 -> 650`), `A -> B -> A` rejection,
    and preservation of `LockHeld kLockKey` and `kVaultKey ↦ vaultAcct` via `DepthCpiRefines`!
-/
import LeanSVM.Verify.DepthRgCpi
import LeanSVM.Verify.Harness

set_option autoImplicit false

namespace LeanSVM.Verify.DepthRgCpiWitness

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SepHeap
open LeanSVM.Verify.CalleeLinkDepth LeanSVM.Verify.DepthRgCpi
open LeanSVM.Verify.Harness

/-! ### 1. Concrete Keys, Invariant, Rely/Guarantee, and Discharged `HeapProgRegistry` -/

def kProgA : Pubkey := ⟨0xA1, 0, 0, 0⟩
def kProgB : Pubkey := ⟨0xB2, 0, 0, 0⟩
def kProgC : Pubkey := ⟨0xC3, 0, 0, 0⟩
def kPubKey : Pubkey := ⟨1, 0, 0, 0⟩
def kLockKey : Pubkey := ⟨2, 0, 0, 0⟩
def kVaultKey : Pubkey := ⟨3, 0, 0, 0⟩

def isByte0Locked (a : ChainAcct) : Bool :=
  a.data.size > 0 && a.data.get! 0 == 1

def wInvPub : HeapPred := fun h =>
  ∃ a, h = HeapSingleton kPubKey a ∧ a.key = kPubKey ∧ a.owner = kProgA ∧ 500 ≤ a.lamports.toNat

def wRely : RelyGuarRel := fun _ h' =>
  ∃ a, h' kPubKey = some a ∧ a.key = kPubKey ∧ a.owner = kProgA ∧ 500 ≤ a.lamports.toNat

def wGuar : RelyGuarRel := fun _ h' =>
  wInvPub h'

def wMetas : List TxAccMeta := [{ key := kPubKey, isWritable := true }]

theorem wCov_ok (hC : PartialHeap) (hInv : wInvPub hC) : KeysWritableCovered wMetas hC := by
  rcases hInv with ⟨a, rfl, _⟩
  intro m hm _
  simp only [wMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
  subst hm
  simp [HeapSingleton]

def wFallback : List TxAccMeta → PartialHeap → PartialHeap → Prop :=
  fun _ h h' => h' kPubKey = h kPubKey

def wBodyC : HeapProgBody := fun _ _ _ _ h h' =>
  ∃ a a', h kPubKey = some a ∧ h' kPubKey = some a' ∧
    a'.key = a.key ∧ a'.owner = a.owner ∧ a.lamports.toNat ≤ a'.lamports.toNat ∧
    ∀ k, k ≠ kPubKey → h' k = h k

def wBodyB : HeapProgBody := fun inner stack _calleeId metas h h' =>
  ∃ hMid a aMid,
    h kPubKey = some a ∧
    hMid kPubKey = some aMid ∧
    aMid.key = a.key ∧ aMid.owner = a.owner ∧ a.lamports.toNat ≤ aMid.lamports.toNat ∧
    (∀ k, k ≠ kPubKey → hMid k = h k) ∧
    AgaveHeapWriteRule metas hMid h' ∧
    inner stack kProgC metas hMid h'

def wReg : HeapProgRegistry := fun cid =>
  if cid == kProgB then some wBodyB
  else if cid == kProgC then some wBodyC
  else none

private theorem restrict_singleton_of_some {a a' : ChainAcct} {h' : PartialHeap}
    (hSome : h' kPubKey = some a') :
    restrictToDom h' (HeapSingleton kPubKey a) = HeapSingleton kPubKey a' := by
  funext k
  unfold restrictToDom HeapSingleton
  by_cases hk : k = kPubKey
  · subst hk
    simp [hSome]
  · simp [hk]

theorem wFallback_ok : FallbackRgOk wInvPub wRely wGuar wFallback := by
  intro metas hCallee hR h' _ _ hInv _ hFb
  rcases hInv with ⟨a, rfl, hK, hO, hLam⟩
  have hPre : (HeapUnion (HeapSingleton kPubKey a) hR) kPubKey = some a := by
    simp [HeapUnion, HeapSingleton]
  have hPost : h' kPubKey = some a := hFb.trans hPre
  refine ⟨?_, ⟨a, hPost, hK, hO, hLam⟩, ?_⟩
  · rw [restrict_singleton_of_some hPost]
    exact ⟨a, rfl, hK, hO, hLam⟩
  · rw [restrict_singleton_of_some hPost]
    exact ⟨a, rfl, hK, hO, hLam⟩

private theorem wBodyC_ok : ProgRgOk wInvPub wRely wGuar wBodyC := by
  intro _ _ _ _ _ _ hCallee hR h' _ _ hInv _ hBody
  rcases hInv with ⟨a, rfl, hK, hO, hLam⟩
  rcases hBody with ⟨a0, a', h0, hPostPub, hK', hO', hLe, _⟩
  have hPre : (HeapUnion (HeapSingleton kPubKey a) hR) kPubKey = some a := by
    simp [HeapUnion, HeapSingleton]
  rw [hPre] at h0
  rcases Option.some.inj h0 with rfl
  have hInv' : wInvPub (restrictToDom h' (HeapSingleton kPubKey a)) := by
    rw [restrict_singleton_of_some hPostPub]
    exact ⟨a', rfl, hK'.trans hK, hO'.trans hO, Nat.le_trans hLam hLe⟩
  exact ⟨hInv', ⟨a', hPostPub, hK'.trans hK, hO'.trans hO, Nat.le_trans hLam hLe⟩, hInv'⟩

private theorem wBodyB_ok : ProgRgOk wInvPub wRely wGuar wBodyB := by
  intro d inner hInner stack calleeId metas hCallee hR h' hd hCov hInv _ hBody
  rcases hInv with ⟨a, rfl, hK, hO, hLam⟩
  rcases hBody with ⟨hMid, a0, aMid, h0, hMidPub, hKM, hOM, hLeM, hOther, _, hStepInner⟩
  have hPre : (HeapUnion (HeapSingleton kPubKey a) hR) kPubKey = some a := by
    simp [HeapUnion, HeapSingleton]
  rw [hPre] at h0
  rcases Option.some.inj h0 with rfl
  have hdMid : HeapDisjoint (HeapSingleton kPubKey aMid) hR := by
    intro k
    by_cases hk : k = kPubKey
    · subst hk
      rcases hd kPubKey with hL | hRN
      · simp [HeapSingleton] at hL
      · exact Or.inr hRN
    · exact Or.inl (by simp [HeapSingleton, hk])
  have hMidEq : hMid = HeapUnion (HeapSingleton kPubKey aMid) hR := by
    funext k
    by_cases hk : k = kPubKey
    · subst hk
      simp [HeapUnion, HeapSingleton, hMidPub]
    · rw [hOther k hk]
      simp [HeapUnion, HeapSingleton, hk]
  have hCovMid : KeysWritableCovered metas (HeapSingleton kPubKey aMid) := by
    intro m hm hw
    have hSome := hCov m hm hw
    by_cases hmk : m.key = kPubKey
    · simp [HeapSingleton, hmk]
    · simp [HeapSingleton, hmk] at hSome
  have hInvMid : wInvPub (HeapSingleton kPubKey aMid) :=
    ⟨aMid, rfl, hKM.trans hK, hOM.trans hO, Nat.le_trans hLam hLeM⟩
  rw [hMidEq] at hStepInner
  obtain ⟨_, hGuar', _, hInvPost⟩ :=
    hInner stack kProgC metas (HeapSingleton kPubKey aMid) hR h' hdMid hCovMid hInvMid hStepInner
  have hSubDom : restrictToDom h' (HeapSingleton kPubKey a) =
      restrictToDom h' (HeapSingleton kPubKey aMid) := by
    funext k
    unfold restrictToDom HeapSingleton
    by_cases hk : k = kPubKey
    · subst hk
      simp
    · simp [hk]
  rw [← hSubDom] at hGuar' hInvPost
  rcases hInvPost with ⟨aFin, hFinDom, hKF, hOF, hLamF⟩
  have hPubFin : h' kPubKey = some aFin := by
    have h1 := congrFun hFinDom kPubKey
    simp only [restrictToDom, HeapSingleton, beq_self_eq_true, ↓reduceIte] at h1
    exact h1
  exact ⟨hGuar', ⟨aFin, hPubFin, hKF, hOF, hLamF⟩, ⟨aFin, hFinDom, hKF, hOF, hLamF⟩⟩

theorem wReg_ok : ∀ cid body, wReg cid = some body → ProgRgOk wInvPub wRely wGuar body := by
  intro cid body hLook
  unfold wReg at hLook
  by_cases hB : (cid == kProgB) = true
  · simp only [hB, ↓reduceIte, Option.some.injEq] at hLook
    subst hLook
    exact wBodyB_ok
  · have hBF : (cid == kProgB) = false := Bool.eq_false_iff.mpr hB
    by_cases hC : (cid == kProgC) = true
    · simp only [hBF, hC, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hLook
      subst hLook
      exact wBodyC_ok
    · have hCF : (cid == kProgC) = false := Bool.eq_false_iff.mpr hC
      simp only [hBF, hCF, Bool.false_eq_true, ↓reduceIte] at hLook
      cases hLook

/-! ### 2. Concrete Agave `depthCpiFullHandler` Execution + `decide +kernel` Witnesses -/

private def execProgC (input : Ptr) : SolanaM Unit := do
  let (pubAcc, _ix, _progId) ← Input.parseStrict1 input
  let cur ← AccountView.lamports pubAcc
  AccountView.setLamports pubAcc (cur + 100)

private def execProgB (input : Ptr) : SolanaM Unit := do
  let (pubAcc, progC, _ix, _progId) ← Input.parseStrict2 input
  let cur ← AccountView.lamports pubAcc
  AccountView.setLamports pubAcc (cur + 50)
  let buf ← stackAlloc 128
  CPI.writeMeta buf pubAcc 1 0
  CPI.writeAccountInfo (buf + 16) pubAcc
  CPI.writeInstruction (buf + 72) (AccountView.keyPtr progC) buf 1 (buf + 112) 0
  let rc ← sysInvokeSignedC (buf + 72) (buf + 16) 1 0 0
  SolanaM.require (rc == 0) Err.customBase

private def execReg : ProgramRegistry := fun cid =>
  if cid == kProgB then some execProgB
  else if cid == kProgC then some execProgC
  else none

def wPubAcct : ChainAcct := { key := kPubKey, owner := kProgA, lamports := 500, data := ByteArray.empty }
def wLockAcct : ChainAcct := { key := kLockKey, owner := kProgA, lamports := 1, data := ByteArray.mk #[1] }
def wVaultAcct : ChainAcct := { key := kVaultKey, owner := kProgA, lamports := 900, data := ByteArray.empty }

private def wTx : HarnessTx :=
  { programId := kProgA
    slot := 10
    accounts :=
      [ { key := kPubKey, owner := kProgA, lamports := 500, data := ByteArray.empty, isWritable := true },
        { key := kProgC, executable := true },
        { key := kLockKey, owner := kProgA, lamports := 1, data := ByteArray.mk #[1], isWritable := false },
        { key := kVaultKey, owner := kProgA, lamports := 900, data := ByteArray.empty, isWritable := false } ] }

private def execDepth2Check : Bool :=
  let (s0, input) := wTx.build
  let prog : Ptr → SolanaM Unit := fun inp => do
    let buf0 ← stackAlloc 256
    let acc0 := Input.firstAccount inp
    let progC ← AccountView.nextCursor acc0
    CPI.writeMeta buf0 acc0 1 0
    CPI.writeMeta (buf0 + 16) progC 0 0
    CPI.writeAccountInfo (buf0 + 32) acc0
    CPI.writeAccountInfo (buf0 + 88) progC
    let progBPtr := buf0 + 160
    storeU64 progBPtr 0 kProgB.w0
    storeU64 progBPtr 8 kProgB.w1
    storeU64 progBPtr 16 kProgB.w2
    storeU64 progBPtr 24 kProgB.w3
    CPI.writeInstruction (buf0 + 192) progBPtr buf0 2 (buf0 + 240) 0
    let rc ← sysInvokeSignedC (buf0 + 192) (buf0 + 32) 2 0 0
    SolanaM.require (rc == 0) Err.customBase
  match prog input (withDepthCpi s0 execReg 2 []) with
  | .ok () sPost =>
    let pPub := accPtrAt wTx 0
    let pLock := accPtrAt wTx 2
    let pVault := accPtrAt wTx 3
    memReadU64 sPost.mem (pPub + ABI.accLamportsOffset) == 650 &&
    memReadU64 sPost.mem (pLock + ABI.accLamportsOffset) == 1 &&
    sPost.mem (AccountView.dataPtr pLock) == 1 &&
    memReadU64 sPost.mem (pVault + ABI.accLamportsOffset) == 900
  | .err _ _ => false

private def execReentRejectedCheck : Bool :=
  let (s0, _) := wTx.build
  let progAPtr : Ptr := 0x200000100
  let m1 := memWritePubkey s0.mem progAPtr kProgA
  let inv : CpiInvocation :=
    { decodeCpiInvocation m1 0 0 0 0 0 (pubkeyToBytes kProgA) s0.txDataAllocated
        s0.callerSlotPrivileges s0.slot s0.epochStartTimestamp s0.epoch
        s0.leaderScheduleEpoch s0.unixTimestamp s0.rent s0.callerSlotOrigDataLens with
      progKeyPtr := progAPtr }
  match depthCpiFullHandler execReg 1 (fun m _ => ((1, m), none)) [kProgB, kProgA] [] m1 inv with
  | ((1, _), none) => true
  | _ => false

theorem witness_depth2_exec_decide :
    execDepth2Check = true ∧ execReentRejectedCheck = true := by
  decide +kernel

/-! ### 3. Zero-Hypothesis End-to-End `DepthHeapStep` + `SepHeap` Callback Witness -/

def wPubPostB : ChainAcct := { wPubAcct with lamports := 550 }
def wPubPostC : ChainAcct := { wPubAcct with lamports := 650 }

def wPreHeap : PartialHeap :=
  HeapUnion (HeapUnion (HeapSingleton kPubKey wPubAcct) (HeapSingleton kLockKey wLockAcct))
    (HeapSingleton kVaultKey wVaultAcct)

def wMidHeap : PartialHeap :=
  fun k => if k == kPubKey then some wPubPostB else wPreHeap k

def wPostHeap : PartialHeap :=
  fun k => if k == kPubKey then some wPubPostC else wPreHeap k

private theorem wDisj12 : HeapDisjoint (HeapSingleton kPubKey wPubAcct) (HeapSingleton kLockKey wLockAcct) := by
  intro k
  by_cases h1 : k = kPubKey
  · subst h1
    exact Or.inr (by simp [HeapSingleton, (by decide : kPubKey ≠ kLockKey)])
  · exact Or.inl (by simp [HeapSingleton, h1])

private theorem wDisj123 :
    HeapDisjoint (HeapUnion (HeapSingleton kPubKey wPubAcct) (HeapSingleton kLockKey wLockAcct))
      (HeapSingleton kVaultKey wVaultAcct) := by
  intro k
  by_cases h3 : k = kVaultKey
  · subst h3
    exact Or.inl (by
      simp [HeapUnion, HeapSingleton, (by decide : kVaultKey ≠ kPubKey),
        (by decide : kVaultKey ≠ kLockKey)])
  · exact Or.inr (by simp [HeapSingleton, h3])

private theorem wPre_sat :
    ((wInvPub ∗ LockHeld kLockKey isByte0Locked) ∗ (kVaultKey ↦ wVaultAcct)) wPreHeap :=
  ⟨HeapUnion (HeapSingleton kPubKey wPubAcct) (HeapSingleton kLockKey wLockAcct),
   HeapSingleton kVaultKey wVaultAcct, wDisj123, rfl,
   ⟨HeapSingleton kPubKey wPubAcct, HeapSingleton kLockKey wLockAcct, wDisj12, rfl,
    ⟨wPubAcct, rfl, rfl, rfl, by decide⟩,
    ⟨wLockAcct, rfl, by decide⟩⟩, rfl⟩

private theorem wStep_depth2_concrete :
    DepthHeapStep wReg wFallback kProgA
      (⟨2, by decide⟩ : Fin MAX_INSTRUCTION_STACK_DEPTH).val
      [kProgA] kProgB wMetas wPreHeap wPostHeap := by
  have hReentB : stackIndirectReentrancy kProgA [kProgA] kProgB = false := by decide
  have hReentC : stackIndirectReentrancy kProgA [kProgB, kProgA] kProgC = false := by decide
  have hWritePre : AgaveHeapWriteRule wMetas wPreHeap wPostHeap := by
    intro k hkRO
    have hkNe : k ≠ kPubKey := by
      intro hkEq
      subst hkEq
      simp [wMetas, metaIsWritable] at hkRO
    simp [wPostHeap, hkNe]
  have hWriteMid : AgaveHeapWriteRule wMetas wMidHeap wPostHeap := by
    intro k hkRO
    have hkNe : k ≠ kPubKey := by
      intro hkEq
      subst hkEq
      simp [wMetas, metaIsWritable] at hkRO
    simp [wPostHeap, wMidHeap, hkNe]
  have hRegB : wReg kProgB = some wBodyB := by simp [wReg]
  have hRegC : wReg kProgC = some wBodyC := by
    have hCB : (kProgC == kProgB) = false := by decide
    simp [wReg, hCB]
  refine ⟨hReentB, hWritePre, ?_⟩
  rw [hRegB]
  dsimp only
  refine ⟨wMidHeap, wPubAcct, wPubPostB, by simp [wPreHeap, HeapUnion, HeapSingleton],
    by simp [wMidHeap], rfl, rfl, by decide, fun k hk => by simp [wMidHeap, hk], hWriteMid, ?_⟩
  refine ⟨hReentC, hWriteMid, ?_⟩
  rw [hRegC]
  exact ⟨wPubPostB, wPubPostC, by simp [wMidHeap], by simp [wPostHeap],
    rfl, rfl, by decide, fun k hk => by simp [wPostHeap, wMidHeap, hk]⟩

/-- **ZERO-HYPOTHESIS DEPTH-2 WITNESS (`witness_depth2_locked_callback`)**:
    With zero assumed `hStep`, `hFallback`, `hReg`, or `hCalleeSat`:
    1. Concrete depth-2 execution `A -> B -> C` (`500 -> 550 -> 650`) preserves
       `((wInvPub ∗ LockHeld kLockKey isByte0Locked) ∗ (kVaultKey ↦ wVaultAcct))`,
       `wRely`, and exact untouched `wVaultAcct` / `wLockAcct` values.
    2. Indirect `A -> B -> A` reentrancy at depth 1 is provably impossible (`¬ DepthHeapStep`).
    3. Both concrete `depthCpiFullHandler` kernel checks (`execDepth2Check`, `execReentRejectedCheck`) hold. -/
theorem witness_depth2_locked_callback :
    kPubKey ≠ kLockKey ∧ kLockKey ≠ kVaultKey ∧
    ((wInvPub ∗ LockHeld kLockKey isByte0Locked) ∗ (kVaultKey ↦ wVaultAcct)) wPostHeap ∧
    wRely wPreHeap wPostHeap ∧
    wPostHeap kVaultKey = some wVaultAcct ∧
    wPostHeap kLockKey = some wLockAcct ∧
    (¬ DepthHeapStep wReg wFallback kProgA 1 [kProgB, kProgA] kProgA wMetas wMidHeap wPostHeap) ∧
    execDepth2Check = true ∧
    execReentRejectedCheck = true := by
  obtain ⟨hPost, hRely, aLk, hLkPost, _, _⟩ := depth_rg_locked_callback_sound wReg wFallback kProgA
    wInvPub (kVaultKey ↦ wVaultAcct) kLockKey isByte0Locked wRely wGuar wFallback_ok wReg_ok
    2 [kProgA] kProgB wMetas wCov_ok wPre_sat wStep_depth2_concrete
  have hVault : wPostHeap kVaultKey = some wVaultAcct :=
    sep_ptsTo_lookup (sep_comm _ (kVaultKey ↦ wVaultAcct) wPostHeap hPost)
  have hLkEq : wPostHeap kLockKey = some wLockAcct := by
    simp [wPostHeap, (by decide : kLockKey ≠ kPubKey), wPreHeap, HeapUnion, HeapSingleton]
  have hNoReent : ¬ DepthHeapStep wReg wFallback kProgA 1 [kProgB, kProgA] kProgA wMetas wMidHeap wPostHeap :=
    DepthHeapStep_indirect_reentrancy_false wReg wFallback kProgA 0 [kProgB, kProgA] kProgA
      wMetas wMidHeap wPostHeap (by decide)
  exact ⟨by decide, by decide, hPost, hRely, hVault, hLkEq, hNoReent,
    witness_depth2_exec_decide.1, witness_depth2_exec_decide.2⟩

end LeanSVM.Verify.DepthRgCpiWitness

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM
  (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DepthRgCpiWitness.")
