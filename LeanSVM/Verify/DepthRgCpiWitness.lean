/-
  LeanSVM.Verify.DepthRgCpiWitness
  Zero-hypothesis end-to-end depth-2 locked callback witness (`Fin 5`) connecting
  `CalleeLinkDepth.depthCpiFullHandler` (`execReg`) to `DepthHeapStep` (`wReg`) via a
  concrete `DepthCpiRefines` instance (`wRefines`) and `depthCpiFullHandler_rg_sep_sound`,
  preserving `((wInvPub ∗ LockHeld kLockKey isByte0Locked) ∗ (kVaultKey ↦ wVaultAcct))`
  on the **actual post-CPI memory `wOuterPostMem`** with a **non-empty** disjoint frame!
-/
import LeanSVM.Verify.DepthRgCpiLayout

set_option autoImplicit false

namespace LeanSVM.Verify.DepthRgCpiWitness

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SepHeap
open LeanSVM.Verify.CalleeLinkDepth LeanSVM.Verify.DepthRgCpi
open LeanSVM.Verify.DepthRgCpiLayout

private def acctEqOpt (o : Option ChainAcct) (k : Pubkey) (m : UInt64 → UInt8) : Bool :=
  match o, wAbs m k with
  | none, none => true
  | some a, some b =>
    a.key == b.key && a.owner == b.owner && a.lamports == b.lamports &&
    a.data.data == b.data.data && a.executable == b.executable
  | _, _ => false

private def wAbs3B (m : UInt64 → UInt8) (oPub oLock oVault : Option ChainAcct) : Bool :=
  acctEqOpt oPub kPubKey m && acctEqOpt oLock kLockKey m && acctEqOpt oVault kVaultKey m

private theorem acctEqOpt_sound {o : Option ChainAcct} {k : Pubkey} {m : UInt64 → UInt8}
    (h : acctEqOpt o k m = true) : wAbs m k = o := by
  cases o with
  | none =>
    cases hW : wAbs m k with
    | none => rfl
    | some b => simp [acctEqOpt, hW] at h
  | some a =>
    cases hW : wAbs m k with
    | none => simp [acctEqOpt, hW] at h
    | some b =>
      simp only [acctEqOpt, hW, Bool.and_eq_true, beq_iff_eq] at h
      rcases a with ⟨ak, ao, al, ad, ae⟩
      rcases b with ⟨bk, bo, bl, bd, be⟩
      rcases h with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hData⟩, rfl⟩
      have hB : bd = ad := by
        cases bd
        cases ad
        subst hData
        rfl
      subst hB
      rfl

private theorem wAbs_eq_of_3B {m : UInt64 → UInt8} {oPub oLock oVault : Option ChainAcct}
    (h : wAbs3B m oPub oLock oVault = true) :
    wAbs m kPubKey = oPub ∧ wAbs m kLockKey = oLock ∧ wAbs m kVaultKey = oVault ∧
    (∀ k, k ≠ kPubKey → k ≠ kLockKey → k ≠ kVaultKey → wAbs m k = none) := by
  simp only [wAbs3B, Bool.and_eq_true] at h
  refine ⟨acctEqOpt_sound h.1.1, acctEqOpt_sound h.1.2, acctEqOpt_sound h.2, fun k h1 h2 h3 => ?_⟩
  simp [wAbs, h1, h2, h3]

private def calleeCommitOkB (calleeId : Pubkey) (callee : Ptr → SolanaM Unit)
    (d : Nat) (stack : List Pubkey) (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (check : (UInt64 → UInt8) → Bool) : Bool :=
  let inner := depthCpiFullHandler execReg d wFallbackFn stack []
  match marshalCpiCalleeStateWith calleeId mem inv
      (fun m i => (inner m i).1) [] (fun m i => (inner m i).2) with
  | none => false
  | some cs =>
    match callee ACC_MEM_LO cs with
    | .err _ _ => false
    | .ok () cs' => check (commitCpiCalleeWritable mem inv cs')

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

private def outerMetasOkB : Bool :=
  match invTxMetas wOuterMem wOuterInv with
  | [m0, m1] => m0.key == kPubKey && m0.isWritable && m1.key == kProgC && !m1.isWritable
  | _ => false

private theorem eval_wf_out_decide : wLayoutWfB wOuterMem wOuterInv = true := by decide +kernel
private theorem eval_wf_in_decide : wLayoutWfB wInnerMem wInnerInv = true := by decide +kernel
private theorem eval_key_out_decide : memReadPubkey wOuterMem wOuterInv.progKeyPtr = kProgB := by decide +kernel
private theorem eval_key_in_decide : memReadPubkey wInnerMem wInnerInv.progKeyPtr = kProgC := by decide +kernel
private theorem eval_cid_out_decide : bytesToPubkey wOuterInv.callerProgramId = kProgA := by decide +kernel
private theorem eval_cid_in_decide : bytesToPubkey wInnerInv.callerProgramId = kProgB := by decide +kernel
private theorem eval_metas_out_decide :
    invTxMetas wOuterMem wOuterInv =
      [{ key := kPubKey, isWritable := true }, { key := kProgC, isWritable := false }] := by
  have hB : outerMetasOkB = true := by decide +kernel
  unfold outerMetasOkB at hB
  cases hM : invTxMetas wOuterMem wOuterInv with
  | nil => simp [hM] at hB
  | cons m0 rest =>
    cases rest with
    | nil => simp [hM] at hB
    | cons m1 rest2 =>
      cases rest2 with
      | nil =>
        rcases m0 with ⟨k0, w0⟩
        rcases m1 with ⟨k1, w1⟩
        simp only [hM, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hB
        rcases hB with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
        rfl
      | cons _ _ => simp [hM] at hB

private theorem eval_abs_pre_decide :
    wAbs3B wOuterMem (some wPubAcct) (some wLockAcct) (some wVaultAcct) = true := by decide +kernel
private theorem eval_abs_mid_decide :
    wAbs3B wInnerMem (some wPubPostB) none none = true := by decide +kernel
private theorem eval_abs_post_decide :
    wAbs3B wOuterPostMem (some wPubPostC) (some wLockAcct) (some wVaultAcct) = true := by decide +kernel
private theorem eval_out_rc_decide :
    (depthCpiFullHandler execReg 2 wFallbackFn [kProgA] [] wOuterMem wOuterInv).1.1 = 0 := by decide +kernel
private theorem eval_in_rc_decide :
    (depthCpiFullHandler execReg 1 wFallbackFn [kProgB, kProgA] [] wInnerMem wInnerInv).1.1 = 0 := by decide +kernel
private theorem eval_commit_b_decide :
    calleeCommitOkB kProgB execProgB 1 [kProgB, kProgA] wOuterMem wOuterInv
      (fun m => wAbs3B m (some wPubPostC) (some wLockAcct) (some wVaultAcct)) = true := by decide +kernel
private theorem eval_commit_c_decide :
    calleeCommitOkB kProgC execProgC 0 [kProgC, kProgB, kProgA] wInnerMem wInnerInv
      (fun m => wAbs3B m (some wPubPostC) none none) = true := by decide +kernel
private theorem eval_no_reent_exec_decide : execReentRejectedCheck = true := by decide +kernel

private theorem wCov_outer (hC : PartialHeap) (hInv : wInvPub hC) :
    KeysWritableCovered (invTxMetas wOuterMem wOuterInv) hC := by
  rw [eval_metas_out_decide]
  rcases hInv with ⟨a, rfl, _⟩
  intro m hm hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · simp [HeapSingleton]
  · simp at hw

private theorem wRefines :
    DepthCpiRefines execReg wReg wFallbackFn wFallback wAbs wWfState kProgA := by
  refine ⟨wAbs_local, ?_, ?_⟩
  · intro d stack lp mem proposedMem inv hWf _ _ hExecNone _
    rcases hWf with ⟨_, ⟨_, _, _, hMemEq, hInvEq⟩ | ⟨_, _, _, hMemEq, hInvEq⟩⟩
    · rw [hMemEq, hInvEq, eval_key_out_decide] at hExecNone
      simp [execReg] at hExecNone
    · rw [hMemEq, hInvEq, eval_key_in_decide] at hExecNone
      have hCB : (kProgC == kProgB) = false := by decide
      simp [execReg, hCB] at hExecNone
  · intro calleeId callee hExec
    unfold execReg at hExec
    by_cases hB : (calleeId == kProgB) = true
    · simp only [hB, ↓reduceIte, Option.some.injEq] at hExec
      subst hExec
      have hId : calleeId = kProgB := beq_iff_eq.mp hB
      subst hId
      refine ⟨wBodyB, by simp [wReg], ?_⟩
      intro d stack lp mem inv cs cs' hWf _ hKey _ effStack innerFull hInner hM hRun
      rcases hWf with ⟨_, ⟨hD2, hStk, hLp, hMemEq, hInvEq⟩ | ⟨_, _, _, hMemEq, hInvEq⟩⟩
      · cases Nat.succ.inj hD2
        subst hStk
        subst hLp
        have hInOk : (innerFull wInnerMem wInnerInv).1 = (0, wInnerPostMem) := by
          rw [wInnerPostMem_eq]
          exact Prod.ext eval_in_rc_decide rfl
        have hInWf : wWfState 1 [kProgB, kProgA] [] wInnerMem wInnerInv :=
          ⟨eval_wf_in_decide, Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
        have hStepIn := hInner wInnerMem wInnerInv wInnerPostMem hInWf hInOk
        rcases hStepIn with ⟨_, _, hBodyIn⟩
        have hRegC : wReg kProgC = some wBodyC := by
          have hCB : (kProgC == kProgB) = false := by decide
          simp [wReg, hCB]
        rw [eval_key_in_decide, hRegC] at hBodyIn
        rcases hBodyIn with ⟨_, _, hInK, _, _, _, _, _⟩
        have hCB' := eval_commit_b_decide
        unfold calleeCommitOkB at hCB'
        dsimp only at hCB'
        rw [hMemEq, hInvEq] at hM
        dsimp only [effStack, innerFull] at hM
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hM
        rw [hM] at hCB'
        dsimp only at hCB'
        rw [hRun] at hCB'
        dsimp only at hCB'
        obtain ⟨hPrePub, hPreLk, hPreV, hPreO⟩ := wAbs_eq_of_3B eval_abs_pre_decide
        obtain ⟨hMidPub, _, _, _⟩ := wAbs_eq_of_3B eval_abs_mid_decide
        obtain ⟨hPostPub, hPostLk, hPostV, hPostO⟩ := wAbs_eq_of_3B hCB'
        rw [hMidPub] at hInK
        rcases Option.some.inj hInK with rfl
        let mPost := commitCpiCalleeWritable mem inv cs'
        let hMid : PartialHeap := fun k => if k == kPubKey then some wPubPostB else wAbs mem k
        have hMidOther : ∀ k, k ≠ kPubKey → hMid k = wAbs mem k := fun k hk => by simp [hMid, hk]
        have hPostOther : ∀ k, k ≠ kPubKey → wAbs mPost k = hMid k := by
          intro k hk
          rw [hMidOther k hk]
          have hPreEq : wAbs mem = wAbs wOuterMem := congrArg wAbs hMemEq
          have hmPostEq : mPost = commitCpiCalleeWritable wOuterMem wOuterInv cs' := by
            dsimp only [mPost]
            rw [hMemEq, hInvEq]
          rw [hPreEq, hmPostEq]
          by_cases hL : k = kLockKey
          · subst hL
            rw [hPostLk, hPreLk]
          · by_cases hV : k = kVaultKey
            · subst hV
              rw [hPostV, hPreV]
            · rw [hPostO k hk hL hV, hPreO k hk hL hV]
        have hWriteMid : AgaveHeapWriteRule (invTxMetas mem inv) hMid (wAbs mPost) := by
          intro k hkRO
          have hkNe : k ≠ kPubKey := by
            intro hkEq
            subst hkEq
            rw [hMemEq, hInvEq, eval_metas_out_decide] at hkRO
            simp [metaIsWritable] at hkRO
          exact hPostOther k hkNe
        have hPrePubM : wAbs mem kPubKey = some wPubAcct := by
          rw [hMemEq]
          exact hPrePub
        have hPostPubM : wAbs mPost kPubKey = some wPubPostC := by
          dsimp only [mPost]
          rw [hMemEq, hInvEq]
          exact hPostPub
        refine ⟨hMid, wPubAcct, wPubPostB, hPrePubM, by simp [hMid], rfl, rfl, by decide, hMidOther,
          hWriteMid, by decide, hWriteMid, ?_⟩
        rw [hRegC]
        exact ⟨wPubPostB, wPubPostC, by simp [hMid], hPostPubM, rfl, rfl, by decide, hPostOther⟩
      · rw [hMemEq, hInvEq, eval_key_in_decide] at hKey
        exact False.elim ((by decide : kProgC ≠ kProgB) hKey)
    · have hBF : (calleeId == kProgB) = false := Bool.eq_false_iff.mpr hB
      by_cases hC : (calleeId == kProgC) = true
      · simp only [hBF, hC, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hExec
        subst hExec
        have hId : calleeId = kProgC := beq_iff_eq.mp hC
        subst hId
        refine ⟨wBodyC, by simp [wReg, hBF], ?_⟩
        intro d stack lp mem inv cs cs' hWf _ hKey _ effStack innerFull _ hM hRun
        rcases hWf with ⟨_, ⟨_, _, _, hMemEq, hInvEq⟩ | ⟨hD1, hStk, hLp, hMemEq, hInvEq⟩⟩
        · rw [hMemEq, hInvEq, eval_key_out_decide] at hKey
          exact False.elim ((by decide : kProgB ≠ kProgC) hKey)
        · cases Nat.succ.inj hD1
          subst hStk
          subst hLp
          have hCC := eval_commit_c_decide
          unfold calleeCommitOkB at hCC
          dsimp only at hCC
          rw [hMemEq, hInvEq] at hM
          dsimp only [effStack, innerFull] at hM
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hM
          rw [hM] at hCC
          dsimp only at hCC
          rw [hRun] at hCC
          dsimp only at hCC
          obtain ⟨hMidPub, hMidLk, hMidV, hMidO⟩ := wAbs_eq_of_3B eval_abs_mid_decide
          obtain ⟨hPostPub, hPostLk, hPostV, hPostO⟩ := wAbs_eq_of_3B hCC
          have hMidPubM : wAbs mem kPubKey = some wPubPostB := by
            rw [hMemEq]
            exact hMidPub
          have hPostPubM : wAbs (commitCpiCalleeWritable mem inv cs') kPubKey = some wPubPostC := by
            rw [hMemEq, hInvEq]
            exact hPostPub
          refine ⟨wPubPostB, wPubPostC, hMidPubM, hPostPubM, rfl, rfl, by decide, fun k hk => ?_⟩
          rw [hMemEq, hInvEq]
          by_cases hL : k = kLockKey
          · subst hL
            rw [hPostLk, hMidLk]
          · by_cases hV : k = kVaultKey
            · subst hV
              rw [hPostV, hMidV]
            · rw [hPostO k hk hL hV, hMidO k hk hL hV]
      · have hCF : (calleeId == kProgC) = false := Bool.eq_false_iff.mpr hC
        simp only [hBF, hCF, Bool.false_eq_true, ↓reduceIte] at hExec
        cases hExec

/-- **END-TO-END DEPTH-2 LOCKED CALLBACK WITNESS (`witness_depth2_locked_callback`)**:
    Connects `execReg` / `CalleeLinkDepth.depthCpiFullHandler` directly to `DepthHeapStep` via
    `wRefines : DepthCpiRefines` and `depthCpiFullHandler_rg_sep_sound`, proving from 0
    hypotheses that the **actual post-CPI memory `wOuterPostMem`** preserves `(wInvPub ∗
    LockHeld kLockKey isByte0Locked) ∗ (kVaultKey ↦ wVaultAcct)` with a **non-empty** frame! -/
theorem witness_depth2_locked_callback :
    kPubKey ≠ kLockKey ∧ kLockKey ≠ kVaultKey ∧
    ((wInvPub ∗ LockHeld kLockKey isByte0Locked) ∗ (kVaultKey ↦ wVaultAcct)) (wAbs wOuterPostMem) ∧
    wRely (wAbs wOuterMem) (wAbs wOuterPostMem) ∧
    wAbs wOuterPostMem kPubKey = some wPubPostC ∧
    wAbs wOuterPostMem kLockKey = some wLockAcct ∧
    wAbs wOuterPostMem kVaultKey = some wVaultAcct ∧
    (¬ DepthHeapStep wReg wFallback kProgA 1 [kProgB, kProgA] kProgA wMetas (wAbs wInnerMem) (wAbs wOuterPostMem)) ∧
    execReentRejectedCheck = true := by
  obtain ⟨hPrePub, hPreLk, hPreV, hPreO⟩ := wAbs_eq_of_3B eval_abs_pre_decide
  have hPreEq : wAbs wOuterMem =
      HeapUnion (HeapUnion (HeapSingleton kPubKey wPubAcct) (HeapSingleton kLockKey wLockAcct))
        (HeapSingleton kVaultKey wVaultAcct) := by
    funext k
    by_cases h1 : k = kPubKey
    · subst h1
      simp [hPrePub, HeapUnion, HeapSingleton]
    · by_cases h2 : k = kLockKey
      · subst h2
        simp [hPreLk, HeapUnion, HeapSingleton, h1]
      · by_cases h3 : k = kVaultKey
        · subst h3
          simp [hPreV, HeapUnion, HeapSingleton, h1, h2]
        · simp [hPreO k h1 h2 h3, HeapUnion, HeapSingleton, h1, h2, h3]
  have hDisj12 : HeapDisjoint (HeapSingleton kPubKey wPubAcct) (HeapSingleton kLockKey wLockAcct) := by
    intro k
    by_cases h1 : k = kPubKey
    · subst h1
      exact Or.inr (by simp [HeapSingleton, (by decide : kPubKey ≠ kLockKey)])
    · exact Or.inl (by simp [HeapSingleton, h1])
  have hDisj123 : HeapDisjoint
      (HeapUnion (HeapSingleton kPubKey wPubAcct) (HeapSingleton kLockKey wLockAcct))
      (HeapSingleton kVaultKey wVaultAcct) := by
    intro k
    by_cases h3 : k = kVaultKey
    · subst h3
      exact Or.inl (by simp [HeapUnion, HeapSingleton,
        (by decide : kVaultKey ≠ kPubKey), (by decide : kVaultKey ≠ kLockKey)])
    · exact Or.inr (by simp [HeapSingleton, h3])
  have hPreSat : ((wInvPub ∗ LockHeld kLockKey isByte0Locked) ∗ (kVaultKey ↦ wVaultAcct)) (wAbs wOuterMem) := by
    rw [hPreEq]
    exact ⟨_, _, hDisj123, rfl, ⟨_, _, hDisj12, rfl, ⟨wPubAcct, rfl, rfl, rfl, by decide⟩,
      ⟨wLockAcct, rfl, by decide⟩⟩, rfl⟩
  have hWfOuter : wWfState 2 [kProgA] [] wOuterMem wOuterInv :=
    ⟨eval_wf_out_decide, Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  have hOkOuter : (depthCpiFullHandler execReg 2 wFallbackFn [kProgA] [] wOuterMem wOuterInv).1 =
      (0, wOuterPostMem) := by
    rw [wOuterPostMem_eq]
    exact Prod.ext eval_out_rc_decide rfl
  obtain ⟨hPost, hRely⟩ := depthCpiFullHandler_rg_sep_sound wRefines
    wInvPub (LockHeld kLockKey isByte0Locked ∗ (kVaultKey ↦ wVaultAcct)) wRely wGuar
    wFallback_ok wReg_ok 2 [kProgA] [] wOuterMem wOuterPostMem wOuterInv
    hWfOuter wCov_outer (Or.inr eval_cid_out_decide)
    (sep_assoc wInvPub (LockHeld kLockKey isByte0Locked) (kVaultKey ↦ wVaultAcct) (wAbs wOuterMem) hPreSat)
    hOkOuter
  have hPostAssoc : ((wInvPub ∗ LockHeld kLockKey isByte0Locked) ∗ (kVaultKey ↦ wVaultAcct))
      (wAbs wOuterPostMem) :=
    (sep_assoc_iff wInvPub (LockHeld kLockKey isByte0Locked) (kVaultKey ↦ wVaultAcct)
      (wAbs wOuterPostMem)).mpr hPost
  obtain ⟨hPPub, hPLk, hPV, _⟩ := wAbs_eq_of_3B eval_abs_post_decide
  have hNoReent := DepthHeapStep_indirect_reentrancy_false wReg wFallback kProgA 0 [kProgB, kProgA] kProgA
    wMetas (wAbs wInnerMem) (wAbs wOuterPostMem) (by decide)
  exact ⟨by decide, by decide, hPostAssoc, hRely, hPPub, hPLk, hPV, hNoReent, eval_no_reent_exec_decide⟩

end LeanSVM.Verify.DepthRgCpiWitness

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM
  (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DepthRgCpiWitness.")
