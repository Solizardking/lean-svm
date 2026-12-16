/-
  LeanSVM.Verify.DepthRgCpiLayout
  Concrete keys, Rely-Guarantee predicates, `HeapProgRegistry` (`wReg`), concrete Agave
  `ProgramRegistry` (`execReg`), memory abstraction `wAbs`, and symbolic `MemToHeapLocal`
  proof for the depth-2 locked callback witness.
-/
import LeanSVM.Verify.DepthRgCpi
import LeanSVM.Verify.Harness

set_option autoImplicit false

namespace LeanSVM.Verify.DepthRgCpiLayout

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SepHeap
open LeanSVM.Verify.CalleeLinkDepth LeanSVM.Verify.DepthRgCpi
open LeanSVM.Verify.Harness

/-! ### 1. Keys, Invariant, Rely/Guarantee & Abstract `HeapProgRegistry` -/

def kProgA    : Pubkey := ⟨0xA1, 0, 0, 0⟩
def kProgB    : Pubkey := ⟨0xB2, 0, 0, 0⟩
def kProgC    : Pubkey := ⟨0xC3, 0, 0, 0⟩
def kPubKey   : Pubkey := ⟨1, 0, 0, 0⟩
def kLockKey  : Pubkey := ⟨2, 0, 0, 0⟩
def kVaultKey : Pubkey := ⟨3, 0, 0, 0⟩

def isByte0Locked (a : ChainAcct) : Bool :=
  a.data.size > 0 && a.data.get! 0 == 1

def wInvPub : HeapPred := fun h =>
  ∃ a, h = HeapSingleton kPubKey a ∧ a.key = kPubKey ∧ a.owner = kProgA ∧ 500 ≤ a.lamports.toNat
def wRely : RelyGuarRel := fun _ h' =>
  ∃ a, h' kPubKey = some a ∧ a.key = kPubKey ∧ a.owner = kProgA ∧ 500 ≤ a.lamports.toNat
def wGuar : RelyGuarRel := fun _ h' => wInvPub h'
def wMetas : List TxAccMeta := [{ key := kPubKey, isWritable := true }]

def wFallback : List TxAccMeta → PartialHeap → PartialHeap → Prop :=
  fun _ h h' => h' kPubKey = h kPubKey

def wBodyC : HeapProgBody := fun _ _ _ _ h h' =>
  ∃ a a', h kPubKey = some a ∧ h' kPubKey = some a' ∧
    a'.key = a.key ∧ a'.owner = a.owner ∧ a.lamports.toNat ≤ a'.lamports.toNat ∧
    ∀ k, k ≠ kPubKey → h' k = h k

def wBodyB : HeapProgBody := fun inner stack _calleeId metas h h' =>
  ∃ hMid a aMid,
    h kPubKey = some a ∧ hMid kPubKey = some aMid ∧
    aMid.key = a.key ∧ aMid.owner = a.owner ∧ a.lamports.toNat ≤ aMid.lamports.toNat ∧
    (∀ k, k ≠ kPubKey → hMid k = h k) ∧
    AgaveHeapWriteRule metas hMid h' ∧ inner stack kProgC metas hMid h'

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

/-! ### 2. Concrete Agave `ProgramRegistry` (`execReg`), Transaction & States -/

def execProgC (input : Ptr) : SolanaM Unit := do
  let (pubAcc, _ix, _progId) ← Input.parseStrict1 input
  let cur ← AccountView.lamports pubAcc
  AccountView.setLamports pubAcc (cur + 100)

def execProgBPre (input : Ptr) : SolanaM (Ptr × Ptr) := do
  let (pubAcc, progC, _ix, _progId) ← Input.parseStrict2 input
  let cur ← AccountView.lamports pubAcc
  AccountView.setLamports pubAcc (cur + 50)
  let buf ← stackAlloc 128
  CPI.writeMeta buf pubAcc 1 0
  CPI.writeAccountInfo (buf + 16) pubAcc
  CPI.writeInstruction (buf + 72) (AccountView.keyPtr progC) buf 1 (buf + 112) 0
  return (buf + 72, buf + 16)

def execProgB (input : Ptr) : SolanaM Unit := do
  let (ixPtr, infosPtr) ← execProgBPre input
  let rc ← sysInvokeSignedC ixPtr infosPtr 1 0 0
  SolanaM.require (rc == 0) Err.customBase

def execReg : ProgramRegistry := fun cid =>
  if cid == kProgB then some execProgB
  else if cid == kProgC then some execProgC
  else none

def wPubAcct   : ChainAcct := { key := kPubKey, owner := kProgA, lamports := 500, data := ByteArray.empty }
def wLockAcct  : ChainAcct := { key := kLockKey, owner := kProgA, lamports := 1, data := ByteArray.mk #[1] }
def wVaultAcct : ChainAcct := { key := kVaultKey, owner := kProgA, lamports := 900, data := ByteArray.empty }
def wPubPostB  : ChainAcct := { wPubAcct with lamports := 550 }
def wPubPostC  : ChainAcct := { wPubAcct with lamports := 650 }

def wTx : HarnessTx :=
  { programId := kProgA
    slot := 10
    accounts :=
      [ { key := kPubKey, owner := kProgA, lamports := 500, data := ByteArray.empty, isWritable := true },
        { key := kProgC, executable := true },
        { key := kLockKey, owner := kProgA, lamports := 1, data := ByteArray.mk #[1], isWritable := false },
        { key := kVaultKey, owner := kProgA, lamports := 900, data := ByteArray.empty, isWritable := false } ] }

def pPub   : Ptr := accPtrAt wTx 0
def pLock  : Ptr := accPtrAt wTx 2
def pVault : Ptr := accPtrAt wTx 3

def wSetupCaller (inp : Ptr) : SolanaM (Ptr × Ptr) := do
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
  return (buf0 + 192, buf0 + 32)

def wFallbackFn : VerifyCpiFullHandler := fun m i => (defaultCpiHandler m i, none)

@[irreducible] def wOuterPre : SvmState × Ptr × Ptr :=
  match wSetupCaller wTx.build.2 (withDepthCpi wTx.build.1 execReg 2 []) with
  | .ok ps s => (s, ps)
  | .err _ s => (s, (0, 0))
@[irreducible] def wOuterMem : UInt64 → UInt8 := wOuterPre.1.mem
@[irreducible] def wOuterInv : CpiInvocation :=
  let s := wOuterPre.1
  decodeCpiInvocation s.mem wOuterPre.2.1 wOuterPre.2.2 2 0 0 s.callerProgramId
    s.txDataAllocated s.callerSlotPrivileges s.slot s.epochStartTimestamp s.epoch
    s.leaderScheduleEpoch s.unixTimestamp s.rent s.callerSlotOrigDataLens
@[irreducible] def wOuterPostMem : UInt64 → UInt8 :=
  (depthCpiFullHandler execReg 2 wFallbackFn [kProgA] [] wOuterMem wOuterInv).1.2
@[irreducible] def wInnerPre : SvmState × Ptr × Ptr :=
  let innerH := depthCpiFullHandler execReg 1 wFallbackFn [kProgB, kProgA] []
  match marshalCpiCalleeStateWith kProgB wOuterMem wOuterInv
      (fun m i => (innerH m i).1) [] (fun m i => (innerH m i).2) with
  | none => (SvmState.empty, (0, 0))
  | some csB =>
    match execProgBPre ACC_MEM_LO csB with
    | .ok ps s => (s, ps)
    | .err _ s => (s, (0, 0))
@[irreducible] def wInnerMem : UInt64 → UInt8 := wInnerPre.1.mem
@[irreducible] def wInnerInv : CpiInvocation :=
  let s := wInnerPre.1
  decodeCpiInvocation s.mem wInnerPre.2.1 wInnerPre.2.2 1 0 0 s.callerProgramId
    s.txDataAllocated s.callerSlotPrivileges s.slot s.epochStartTimestamp s.epoch
    s.leaderScheduleEpoch s.unixTimestamp s.rent s.callerSlotOrigDataLens
@[irreducible] def wInnerPostMem : UInt64 → UInt8 :=
  (depthCpiFullHandler execReg 1 wFallbackFn [kProgB, kProgA] [] wInnerMem wInnerInv).1.2

theorem wOuterPostMem_eq :
    wOuterPostMem = (depthCpiFullHandler execReg 2 wFallbackFn [kProgA] [] wOuterMem wOuterInv).1.2 := by
  unfold wOuterPostMem
  rfl
theorem wInnerPostMem_eq :
    wInnerPostMem = (depthCpiFullHandler execReg 1 wFallbackFn [kProgB, kProgA] [] wInnerMem wInnerInv).1.2 := by
  unfold wInnerPostMem
  rfl

/-! ### 3. `wAbs` Memory Abstraction & Symbolic `MemToHeapLocal` -/

def wAbs (mem : UInt64 → UInt8) : PartialHeap := fun k =>
  if k == kPubKey && memReadPubkey mem (AccountView.keyPtr pPub) == kPubKey then
    some { key := kPubKey, owner := memReadPubkey mem (pPub + ABI.accOwnerOffset),
           lamports := memReadU64 mem (pPub + ABI.accLamportsOffset), data := ByteArray.empty }
  else if k == kLockKey && memReadPubkey mem (AccountView.keyPtr pLock) == kLockKey then
    some { key := kLockKey, owner := memReadPubkey mem (pLock + ABI.accOwnerOffset),
           lamports := memReadU64 mem (pLock + ABI.accLamportsOffset),
           data := ByteArray.mk #[mem (AccountView.dataPtr pLock)] }
  else if k == kVaultKey && memReadPubkey mem (AccountView.keyPtr pVault) == kVaultKey then
    some { key := kVaultKey, owner := memReadPubkey mem (pVault + ABI.accOwnerOffset),
           lamports := memReadU64 mem (pVault + ABI.accLamportsOffset), data := ByteArray.empty }
  else none

def acctReadAddrs (p : Ptr) (hasData0 : Bool) : List Ptr :=
  (List.range 32).map (fun i => AccountView.keyPtr p + UInt64.ofNat i) ++
  (List.range 32).map (fun i => p + ABI.accOwnerOffset + UInt64.ofNat i) ++
  (List.range 8).map (fun i => p + ABI.accLamportsOffset + UInt64.ofNat i) ++
  if hasData0 then [AccountView.dataPtr p] else []

def inSpanNatB (base : UInt64) (len : Nat) (x : UInt64) : Bool :=
  decide (base.toNat ≤ x.toNat) && decide (x.toNat < base.toNat + len)

def infoTouchesAddrB (info : CpiAccountInfo) (x : UInt64) : Bool :=
  inSpanNatB info.ownerPtr 32 x || inSpanNatB (info.infoPtr + 16) 8 x ||
  inSpanNatB (info.lamportsPtr + 8) 8 x || inSpanNatB info.dataPtr info.dataLen.toNat x ||
  inSpanNatB info.lamportsPtr 8 x

def keyNoWritableTouchB (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (k : Pubkey) (p : Ptr) (hasData0 : Bool) : Bool :=
  metaIsWritable (invTxMetas mem inv) k ||
  (cpiInfoPool inv).all fun info =>
    !cpiMetaAllowsWrite mem inv info ||
    (acctReadAddrs p hasData0).all fun x => !infoTouchesAddrB info x

def wLayoutWfB (mem : UInt64 → UInt8) (inv : CpiInvocation) : Bool :=
  keyNoWritableTouchB mem inv kPubKey pPub false &&
  keyNoWritableTouchB mem inv kLockKey pLock true &&
  keyNoWritableTouchB mem inv kVaultKey pVault false

def wWfState (d : Nat) (stack : List Pubkey) (lp : List (List UInt8))
    (mem : UInt64 → UInt8) (inv : CpiInvocation) : Prop :=
  wLayoutWfB mem inv = true ∧
  ((d = 2 ∧ stack = [kProgA] ∧ lp = [] ∧ mem = wOuterMem ∧ inv = wOuterInv) ∨
   (d = 1 ∧ stack = [kProgB, kProgA] ∧ lp = [] ∧ mem = wInnerMem ∧ inv = wInnerInv))

private theorem memReadU32_congr {m₁ m₂ : UInt64 → UInt8} (p : Ptr)
    (h : ∀ i, i < 4 → m₁ (p + UInt64.ofNat i) = m₂ (p + UInt64.ofNat i)) :
    memReadU32 m₁ p = memReadU32 m₂ p := by
  unfold memReadU32
  rw [show m₁ p = m₂ p from by simpa using h 0 (by decide),
    show m₁ (p + 1) = m₂ (p + 1) from h 1 (by decide),
    show m₁ (p + 2) = m₂ (p + 2) from h 2 (by decide),
    show m₁ (p + 3) = m₂ (p + 3) from h 3 (by decide)]

private theorem memReadU64_congr {m₁ m₂ : UInt64 → UInt8} (p : Ptr)
    (h : ∀ i, i < 8 → m₁ (p + UInt64.ofNat i) = m₂ (p + UInt64.ofNat i)) :
    memReadU64 m₁ p = memReadU64 m₂ p := by
  unfold memReadU64
  rw [memReadU32_congr p fun i hi => h i (by omega),
    memReadU32_congr (p + 4) fun i hi => by simpa [UInt64.add_assoc] using h (4 + i) (by omega)]

private theorem memReadPubkey_congr {m₁ m₂ : UInt64 → UInt8} (p : Ptr)
    (h : ∀ i, i < 32 → m₁ (p + UInt64.ofNat i) = m₂ (p + UInt64.ofNat i)) :
    memReadPubkey m₁ p = memReadPubkey m₂ p := by
  unfold memReadPubkey
  rw [memReadU64_congr p fun i hi => h i (by omega),
    memReadU64_congr (p + 8) fun i hi => by simpa [UInt64.add_assoc] using h (8 + i) (by omega),
    memReadU64_congr (p + 16) fun i hi => by simpa [UInt64.add_assoc] using h (16 + i) (by omega),
    memReadU64_congr (p + 24) fun i hi => by simpa [UInt64.add_assoc] using h (24 + i) (by omega)]

private theorem not_inSpanNat_of_B {b : UInt64} {l : Nat} {x : UInt64}
    (h : inSpanNatB b l x = false) : ¬ inSpanNat b l x := by
  simp only [inSpanNatB, Bool.and_eq_false_iff, decide_eq_false_iff_not] at h
  intro hIn
  rcases h with h1 | h2
  · exact h1 hIn.1
  · exact h2 hIn.2

private theorem acct_no_touch_info {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {p : Ptr} {hasData0 : Bool} {info : CpiAccountInfo}
    (hAll : (!cpiMetaAllowsWrite mem inv info ||
      (acctReadAddrs p hasData0).all fun x => !infoTouchesAddrB info x) = true)
    (hw : cpiMetaAllowsWrite mem inv info = true)
    {x : UInt64} (hx : x ∈ acctReadAddrs p hasData0) :
    ¬ inSpanNat info.ownerPtr 32 x ∧ ¬ inSpanNat (info.infoPtr + 16) 8 x ∧
    ¬ inSpanNat (info.lamportsPtr + 8) 8 x ∧ ¬ inSpanNat info.dataPtr info.dataLen.toNat x ∧
    ¬ inSpan info.lamportsPtr 8 x := by
  simp only [Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true] at hAll
  rcases hAll with hF | hA
  · rw [hw] at hF
    cases hF
  · have hFalse := hA x hx
    simp only [infoTouchesAddrB, Bool.or_eq_false_iff] at hFalse
    exact ⟨not_inSpanNat_of_B hFalse.1.1.1.1, not_inSpanNat_of_B hFalse.1.1.1.2,
      not_inSpanNat_of_B hFalse.1.1.2, not_inSpanNat_of_B hFalse.1.2,
      not_inSpanNat_of_B hFalse.2⟩

private theorem acct_read_preserved {mem proposedMem : UInt64 → UInt8} {inv : CpiInvocation}
    {k : Pubkey} {p : Ptr} {hasData0 : Bool}
    (hNoTouch : keyNoWritableTouchB mem inv k p hasData0 = true)
    (hRO : metaIsWritable (invTxMetas mem inv) k = false)
    (hPres : ∀ x : UInt64,
      (∀ info ∈ cpiInfoPool inv, cpiMetaAllowsWrite mem inv info = true → ¬ inSpanNat info.ownerPtr 32 x) →
      (∀ info ∈ cpiInfoPool inv, cpiMetaAllowsWrite mem inv info = true → ¬ inSpanNat (info.infoPtr + 16) 8 x) →
      (∀ info ∈ cpiInfoPool inv, cpiMetaAllowsWrite mem inv info = true → ¬ inSpanNat (info.lamportsPtr + 8) 8 x) →
      (∀ info ∈ cpiInfoPool inv, cpiMetaAllowsWrite mem inv info = true →
        ¬ inSpanNat info.dataPtr info.dataLen.toNat x) →
      (∀ info ∈ cpiInfoPool inv, cpiMetaAllowsWrite mem inv info = true → ¬ inSpan info.lamportsPtr 8 x) →
      proposedMem x = mem x) :
    ∀ x ∈ acctReadAddrs p hasData0, proposedMem x = mem x := by
  unfold keyNoWritableTouchB at hNoTouch
  rw [hRO] at hNoTouch
  simp only [Bool.false_or, List.all_eq_true] at hNoTouch
  intro x hx
  exact hPres x
    (fun i hi hw => (acct_no_touch_info (hNoTouch i hi) hw hx).1)
    (fun i hi hw => (acct_no_touch_info (hNoTouch i hi) hw hx).2.1)
    (fun i hi hw => (acct_no_touch_info (hNoTouch i hi) hw hx).2.2.1)
    (fun i hi hw => (acct_no_touch_info (hNoTouch i hi) hw hx).2.2.2.1)
    (fun i hi hw => (acct_no_touch_info (hNoTouch i hi) hw hx).2.2.2.2)

private theorem key_in_acctReadAddrs (p : Ptr) (d : Bool) {i : Nat} (hi : i < 32) :
    AccountView.keyPtr p + UInt64.ofNat i ∈ acctReadAddrs p d := by
  simp only [acctReadAddrs, List.mem_append, List.mem_map, List.mem_range]
  exact Or.inl (Or.inl (Or.inl ⟨i, hi, rfl⟩))
private theorem owner_in_acctReadAddrs (p : Ptr) (d : Bool) {i : Nat} (hi : i < 32) :
    p + ABI.accOwnerOffset + UInt64.ofNat i ∈ acctReadAddrs p d := by
  simp only [acctReadAddrs, List.mem_append, List.mem_map, List.mem_range]
  exact Or.inl (Or.inl (Or.inr ⟨i, hi, rfl⟩))
private theorem lamports_in_acctReadAddrs (p : Ptr) (d : Bool) {i : Nat} (hi : i < 8) :
    p + ABI.accLamportsOffset + UInt64.ofNat i ∈ acctReadAddrs p d := by
  simp only [acctReadAddrs, List.mem_append, List.mem_map, List.mem_range]
  exact Or.inl (Or.inr ⟨i, hi, rfl⟩)
private theorem data0_in_acctReadAddrs (p : Ptr) :
    AccountView.dataPtr p ∈ acctReadAddrs p true := by simp [acctReadAddrs]

theorem wAbs_local :
    MemToHeapLocal (fun m i => ∃ d stack lp, wWfState (d + 1) stack lp m i) wAbs := by
  intro mem proposedMem inv ⟨_, _, _, hLayout, _⟩ hPres k hkRO
  unfold wLayoutWfB at hLayout
  simp only [Bool.and_eq_true] at hLayout
  unfold wAbs
  by_cases hPub : k = kPubKey
  · subst hPub
    have hAll := acct_read_preserved hLayout.1.1 hkRO hPres
    have hK := memReadPubkey_congr (AccountView.keyPtr pPub) fun i hi =>
      hAll _ (key_in_acctReadAddrs pPub false hi)
    have hO := memReadPubkey_congr (pPub + ABI.accOwnerOffset) fun i hi =>
      hAll _ (owner_in_acctReadAddrs pPub false hi)
    have hL := memReadU64_congr (pPub + ABI.accLamportsOffset) fun i hi =>
      hAll _ (lamports_in_acctReadAddrs pPub false hi)
    simp only [show (kPubKey == kLockKey) = false from by decide,
      show (kPubKey == kVaultKey) = false from by decide, hK, hO, hL,
      beq_self_eq_true, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
  · by_cases hLock : k = kLockKey
    · subst hLock
      have hAll := acct_read_preserved hLayout.1.2 hkRO hPres
      have hK := memReadPubkey_congr (AccountView.keyPtr pLock) fun i hi =>
        hAll _ (key_in_acctReadAddrs pLock true hi)
      have hO := memReadPubkey_congr (pLock + ABI.accOwnerOffset) fun i hi =>
        hAll _ (owner_in_acctReadAddrs pLock true hi)
      have hL := memReadU64_congr (pLock + ABI.accLamportsOffset) fun i hi =>
        hAll _ (lamports_in_acctReadAddrs pLock true hi)
      have hD : proposedMem (AccountView.dataPtr pLock) = mem (AccountView.dataPtr pLock) :=
        hAll _ (data0_in_acctReadAddrs pLock)
      simp only [show (kLockKey == kPubKey) = false from by decide,
        show (kLockKey == kVaultKey) = false from by decide, hK, hO, hL, hD,
        beq_self_eq_true, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
    · by_cases hVault : k = kVaultKey
      · subst hVault
        have hAll := acct_read_preserved hLayout.2 hkRO hPres
        have hK := memReadPubkey_congr (AccountView.keyPtr pVault) fun i hi =>
          hAll _ (key_in_acctReadAddrs pVault false hi)
        have hO := memReadPubkey_congr (pVault + ABI.accOwnerOffset) fun i hi =>
          hAll _ (owner_in_acctReadAddrs pVault false hi)
        have hL := memReadU64_congr (pVault + ABI.accLamportsOffset) fun i hi =>
          hAll _ (lamports_in_acctReadAddrs pVault false hi)
        simp only [show (kVaultKey == kPubKey) = false from by decide,
          show (kVaultKey == kLockKey) = false from by decide, hK, hO, hL,
          beq_self_eq_true, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      · simp [hPub, hLock, hVault]

end LeanSVM.Verify.DepthRgCpiLayout

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM
  (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DepthRgCpiLayout.")
