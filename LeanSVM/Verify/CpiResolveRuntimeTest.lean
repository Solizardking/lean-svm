import LeanSVM.Verify.Cpi
import LeanSVM.Verify.Hygiene

namespace LeanSVM.Verify.CpiResolveRuntimeTest

open LeanSVM
open LeanSVM.Verify

private theorem isSplTokenV1_not_system (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (hSpl : isSplTokenV1Inv mem inv) :
    (memReadU64 mem inv.progKeyPtr ||| memReadU64 mem (inv.progKeyPtr + 8) |||
     memReadU64 mem (inv.progKeyPtr + 16) ||| memReadU64 mem (inv.progKeyPtr + 24) == 0) = false := by
  rcases hSpl with ⟨h0, h1, h2, h3⟩
  rw [h0, h1, h2, h3]
  decide

private theorem isSplTokenV1_raw (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (hSpl : isSplTokenV1Inv mem inv) :
    (memReadU64 mem inv.progKeyPtr == CPI.TOKEN_PROG_W0 &&
     memReadU64 mem (inv.progKeyPtr + 8) == CPI.TOKEN_PROG_W1 &&
     memReadU64 mem (inv.progKeyPtr + 16) == CPI.TOKEN_PROG_W2 &&
     memReadU64 mem (inv.progKeyPtr + 24) == CPI.TOKEN_PROG_W3) = true := by
  rcases hSpl with ⟨h0, h1, h2, h3⟩
  rw [h0, h1, h2, h3]
  decide

private theorem u64_not_lt_of_ge {a b c : UInt64} (hGe : a ≥ b) (hCb : c.toNat ≤ b.toNat) :
    ¬ (a < c) := by
  have h1 : b.toNat ≤ a.toNat := hGe
  change ¬ (a.toNat < c.toNat)
  omega

/-- Issue #75 regression 1a: SPL Token `TransferChecked` (`op = 12`) fails when `metas[1]`
references a pubkey absent from `inv.infos`, even when `inv.infos` has 4 infos. -/
theorem transferChecked_mismatched_meta1_missing_fails
    (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (src mint dst auth : CpiAccountInfo)
    (m0 m1 m2 m3 : CpiAccountMeta)
    (hMetasLen : inv.metasLen = 4)
    (hMetasPtr : inv.metasPtr ≠ 0)
    (hInfos : inv.infos = [src, mint, dst, auth])
    (hMetas : decodeCpiMetas mem inv.metasPtr 4 = [m0, m1, m2, m3])
    (hM1Missing : ∀ info ∈ inv.infos, memEq32 mem info.keyPtr m1.pubkeyPtr = false)
    (hM1NoExec : ∀ cs ∈ inv.callerSlots,
      (cs.isExecutable && memEq32 mem cs.info.keyPtr m1.pubkeyPtr) = false) :
    defaultCpiHandler mem inv = (1, mem) := by
  have hPtrBeq : (inv.metasPtr == 0) = false := beq_false_of_ne hMetasPtr
  have hGuard : ((inv.metasLen != 0 && inv.metasPtr == 0) || inv.metasLen > 255) = false := by
    rw [hMetasLen, hPtrBeq]
    decide
  have hFindM1 : inv.infos.find? (fun info => memEq32 mem info.keyPtr m1.pubkeyPtr) = none := by
    rw [hInfos] at hM1Missing ⊢
    simp [hM1Missing src (by simp), hM1Missing mint (by simp),
      hM1Missing dst (by simp), hM1Missing auth (by simp)]
  have hFindSlotM1 :
      inv.callerSlots.find? (fun cs => cs.isExecutable && memEq32 mem cs.info.keyPtr m1.pubkeyPtr) = none := by
    rw [List.find?_eq_none]
    intro cs hMem
    simp [hM1NoExec cs hMem]
  have hRes : resolveDefaultCpiInfos mem inv = none := by
    unfold resolveDefaultCpiInfos
    rw [hGuard]
    simp only [Bool.false_eq_true, ↓reduceIte, hMetasLen,
      show (4 : UInt64).toNat = 4 from rfl, hMetas, resolveCpiMetaInfos]
    split
    · rfl
    · simp [hFindM1, hFindSlotM1]
  unfold defaultCpiHandler
  rw [hRes]

/-- Issue #75 regression 1b: SPL Token `TransferChecked` (`op = 12`) fails when `metas[1]`
resolves to `src` (a 165-byte token account) instead of `mint`, even when `inv.infos` has
`mint` at positional index 1. -/
theorem transferChecked_meta1_wrong_account_fails
    (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (src mint dst auth : CpiAccountInfo)
    (m0 m1 m2 m3 : CpiAccountMeta)
    (hSpl : isSplTokenV1Inv mem inv)
    (hDataLen : inv.dataLen ≥ 10)
    (hOp : mem inv.dataPtr = 12)
    (hMetasLen : inv.metasLen = 4)
    (hMetasPtr : inv.metasPtr ≠ 0)
    (hInfos : inv.infos = [src, mint, dst, auth])
    (hMetas : decodeCpiMetas mem inv.metasPtr 4 = [m0, m1, m2, m3])
    (hM0 : memEq32 mem src.keyPtr m0.pubkeyPtr = true)
    (hM1 : memEq32 mem src.keyPtr m1.pubkeyPtr = true)
    (hSrcLen : src.dataLen = 165) :
    defaultCpiHandler mem inv = (1, mem) := by
  have hNotSys := isSplTokenV1_not_system mem inv hSpl
  have hSplRaw := isSplTokenV1_raw mem inv hSpl
  have hPtrBeq : (inv.metasPtr == 0) = false := beq_false_of_ne hMetasPtr
  have hGuard : ((inv.metasLen != 0 && inv.metasPtr == 0) || inv.metasLen > 255) = false := by
    rw [hMetasLen, hPtrBeq]
    decide
  have hFindM0 : inv.infos.find? (fun info => memEq32 mem info.keyPtr m0.pubkeyPtr) = some src := by
    rw [hInfos]
    simp [hM0]
  have hFindM1 : inv.infos.find? (fun info => memEq32 mem info.keyPtr m1.pubkeyPtr) = some src := by
    rw [hInfos]
    simp [hM1]
  unfold defaultCpiHandler
  cases hRes : resolveDefaultCpiInfos mem inv with
  | none => rfl
  | some resolved =>
    have hHead : ∃ d a, resolved = [src, src, d, a] := by
      unfold resolveDefaultCpiInfos at hRes
      rw [hGuard] at hRes
      simp only [Bool.false_eq_true, ↓reduceIte, hMetasLen,
        show (4 : UInt64).toNat = 4 from rfl, hMetas, resolveCpiMetaInfos,
        hFindM0, hFindM1] at hRes
      split at hRes
      · cases hRes
      · rename_i rest1 heq1
        split at heq1
        · cases heq1
        · rename_i rest2 heq2
          split at heq2
          · cases heq2
          · rename_i d heq3
            split at heq2
            · cases heq2
            · rename_i rest3 heq4
              split at heq4
              · cases heq4
              · rename_i a _
                simp only [Option.some.injEq] at heq1 heq2 heq4 hRes
                exact ⟨d, a, by rw [← hRes, ← heq1, ← heq2, ← heq4]⟩
    rcases hHead with ⟨d, a, rfl⟩
    have hNotLt1 : ¬ (inv.dataLen < 1) := u64_not_lt_of_ge hDataLen (by decide)
    have hNotLt10 : ¬ (inv.dataLen < 10) := u64_not_lt_of_ge hDataLen (by decide)
    simp only [hNotSys, Bool.false_eq_true, ↓reduceIte, hSplRaw, hNotLt1, hOp,
      show ((12 : UInt8) == 3) = false by decide,
      show ((12 : UInt8) == 12) = true by decide, hNotLt10, hSrcLen,
      show ((165 : UInt64) == 82) = false by decide,
      Bool.not_false, Bool.or_true, Bool.true_or]

/-- Issue #75 regression 2: SPL Token `InitializeAccount3` (`op = 18`) fails when
`inv.metasLen = 1`, even when `inv.infos` contains `[acc, mint]`. -/
theorem initializeAccount3_metasLen1_fails
    (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (acc mint : CpiAccountInfo)
    (hSpl : isSplTokenV1Inv mem inv)
    (hDataLen : inv.dataLen ≥ 33)
    (hOp : mem inv.dataPtr = 18)
    (hMetasLen : inv.metasLen = 1)
    (hInfos : inv.infos = [acc, mint]) :
    defaultCpiHandler mem inv = (1, mem) := by
  have hNotSys := isSplTokenV1_not_system mem inv hSpl
  have hSplRaw := isSplTokenV1_raw mem inv hSpl
  have hNotLt1 : ¬ (inv.dataLen < 1) := u64_not_lt_of_ge hDataLen (by decide)
  have hNotLt33 : ¬ (inv.dataLen < 33) := u64_not_lt_of_ge hDataLen (by decide)
  unfold defaultCpiHandler
  cases hRes : resolveDefaultCpiInfos mem inv with
  | none => rfl
  | some resolved =>
    have hLen : resolved.length = 1 := by
      unfold resolveDefaultCpiInfos at hRes
      split at hRes
      · cases hRes
      · have hL := resolveCpiMetaInfos_length mem inv.infos inv.callerSlots
          (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat) resolved hRes
        rw [hMetasLen] at hL
        simpa [decodeCpiMetas] using hL
    have _ := hInfos
    cases resolved with
    | nil => simp at hLen
    | cons r0 rs =>
      cases rs with
      | nil =>
        simp only [hNotSys, Bool.false_eq_true, ↓reduceIte, hSplRaw, hNotLt1, hOp,
          show ((18 : UInt8) == 3) = false by decide,
          show ((18 : UInt8) == 12) = false by decide,
          show ((18 : UInt8) == 7) = false by decide,
          show ((18 : UInt8) == 8) = false by decide,
          show ((18 : UInt8) == 6) = false by decide,
          show ((18 : UInt8) == 18) = true by decide, hNotLt33]
      | cons _ _ => simp at hLen

/-- Issue #75 regression 3: SPL Token `Transfer` (`op = 3`) succeeds when `inv.infos` is
reordered (`[auth, src, dst]`) relative to `inv.metas` (`[src, dst, auth]`). -/
theorem splTransfer_reordered_infos_succeeds
    (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (src dst auth : CpiAccountInfo)
    (mSrc mDst mAuth : CpiAccountMeta)
    (hSpl : isSplTokenV1Inv mem inv)
    (hDataLen : inv.dataLen ≥ 9)
    (hOp : mem inv.dataPtr = 3)
    (hMetasLen : inv.metasLen = 3)
    (hMetasPtr : inv.metasPtr ≠ 0)
    (hInfos : inv.infos = [auth, src, dst])
    (hMetas : decodeCpiMetas mem inv.metasPtr 3 = [mSrc, mDst, mAuth])
    (hMSrc : mSrc.pubkeyPtr = src.keyPtr)
    (hMDst : mDst.pubkeyPtr = dst.keyPtr)
    (hMAuth : mAuth.pubkeyPtr = auth.keyPtr)
    (hAuthSrc : memEq32 mem auth.keyPtr src.keyPtr = false)
    (hAuthDst : memEq32 mem auth.keyPtr dst.keyPtr = false)
    (hSrcDst : memEq32 mem src.keyPtr dst.keyPtr = false)
    (hW0 : cpiCalleeIsWritable mem inv 0 src = true)
    (hW1 : cpiCalleeIsWritable mem inv 1 dst = true)
    (hS2 : cpiCalleeIsSigner mem inv 2 auth = true)
    (hSrcOwn : memEq32 mem src.ownerPtr inv.progKeyPtr = true)
    (hDstOwn : memEq32 mem dst.ownerPtr inv.progKeyPtr = true)
    (hSrcLen : src.dataLen = 165)
    (hDstLen : dst.dataLen = 165)
    (hSrcInit : mem (src.dataPtr + 108) = 1)
    (hDstInit : mem (dst.dataPtr + 108) = 1)
    (hSameMint : memEq32 mem src.dataPtr dst.dataPtr = true)
    (hSrcNonNat : memReadU32 mem (src.dataPtr + 109) = 0)
    (hDstNonNat : memReadU32 mem (dst.dataPtr + 109) = 0)
    (hOwnerMatch : memEq32 mem (src.dataPtr + 32) auth.keyPtr = true)
    (hNoDel : memReadU32 mem (src.dataPtr + 72) = 0)
    (hDisj : spansDisjoint (src.dataPtr + 64) 8 (dst.dataPtr + 64) 8)
    (hSrcNoWrap : (src.dataPtr + 64).toNat + 8 ≤ 2 ^ 64)
    (hDstNoWrap : (dst.dataPtr + 64).toNat + 8 ≤ 2 ^ 64)
    (hBal : (memReadU64 mem (inv.dataPtr + 1)).toNat ≤ (memReadU64 mem (src.dataPtr + 64)).toNat)
    (hNoOv : (memReadU64 mem (dst.dataPtr + 64)).toNat +
      (memReadU64 mem (inv.dataPtr + 1)).toNat < UInt64.size) :
    defaultCpiHandler mem inv =
      (0, memWriteU64
        (memWriteU64 mem (src.dataPtr + 64)
          (memReadU64 mem (src.dataPtr + 64) - memReadU64 mem (inv.dataPtr + 1)))
        (dst.dataPtr + 64)
        (memReadU64 mem (dst.dataPtr + 64) + memReadU64 mem (inv.dataPtr + 1))) := by
  have hNotSys := isSplTokenV1_not_system mem inv hSpl
  have hSplRaw := isSplTokenV1_raw mem inv hSpl
  have hPtrBeq : (inv.metasPtr == 0) = false := beq_false_of_ne hMetasPtr
  have hGuard : ((inv.metasLen != 0 && inv.metasPtr == 0) || inv.metasLen > 255) = false := by
    rw [hMetasLen, hPtrBeq]
    decide
  have hRes : resolveDefaultCpiInfos mem inv = some [src, dst, auth] := by
    unfold resolveDefaultCpiInfos
    rw [hGuard]
    simp only [Bool.false_eq_true, ↓reduceIte, hMetasLen,
      show (3 : UInt64).toNat = 3 from rfl, hMetas, hInfos, resolveCpiMetaInfos,
      hMSrc, hMDst, hMAuth, List.find?_cons, hAuthSrc, hAuthDst, hSrcDst, memEq32_self]
  have hNotLt1 : ¬ (inv.dataLen < 1) := u64_not_lt_of_ge hDataLen (by decide)
  have hNotLt9 : ¬ (inv.dataLen < 9) := u64_not_lt_of_ge hDataLen (by decide)
  have hNotSrcLt : ¬ (memReadU64 mem (src.dataPtr + 64) < memReadU64 mem (inv.dataPtr + 1)) := by
    change ¬ ((memReadU64 mem (src.dataPtr + 64)).toNat < (memReadU64 mem (inv.dataPtr + 1)).toNat)
    omega
  let amt := memReadU64 mem (inv.dataPtr + 1)
  let m1 := memWriteU64 mem (src.dataPtr + 64) (memReadU64 mem (src.dataPtr + 64) - amt)
  have hDstPres : memReadU64 m1 (dst.dataPtr + 64) = memReadU64 mem (dst.dataPtr + 64) :=
    memReadU64_writeU64_disjoint mem (src.dataPtr + 64) (dst.dataPtr + 64)
      (memReadU64 mem (src.dataPtr + 64) - amt) hSrcNoWrap hDstNoWrap hDisj
  have hNotOv : ¬ (memReadU64 mem (dst.dataPtr + 64) + amt < memReadU64 mem (dst.dataPtr + 64)) := by
    change ¬ ((memReadU64 mem (dst.dataPtr + 64) + amt).toNat <
      (memReadU64 mem (dst.dataPtr + 64)).toNat)
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt hNoOv]
    omega
  unfold defaultCpiHandler
  rw [hRes]
  simp only [hNotSys, Bool.false_eq_true, ↓reduceIte, hSplRaw, hNotLt1, hOp,
    show ((3 : UInt8) == 3) = true by decide, hNotLt9,
    hW0, hW1, hS2, hSrcOwn, hDstOwn, hSrcLen, hDstLen,
    show ((165 : UInt64) == 165) = true by decide,
    hSrcInit, hDstInit, show ((1 : UInt8) == 1) = true by decide,
    hSameMint, hSrcNonNat, hDstNonNat,
    show ((0 : UInt32) != 0) = false by decide,
    show (false != false) = false by decide,
    hOwnerMatch, hNoDel, show ((0 : UInt32) == 1) = false by decide,
    hNotSrcLt, hSrcDst, Bool.and_self, Bool.false_and, Bool.not_true]
  change (if memReadU64 m1 (dst.dataPtr + 64) + amt < memReadU64 m1 (dst.dataPtr + 64) then
    (1, mem) else (0, memWriteU64 m1 (dst.dataPtr + 64) (memReadU64 m1 (dst.dataPtr + 64) + amt))) = _
  rw [hDstPres]
  simp only [hNotOv, ↓reduceIte]
  rfl

/-- Issue #75 regression 4: SPL Token `Transfer` (`op = 3`) succeeds on a deduplicated
aliased self-transfer (`metas = [acc, acc, auth]`, `infos = [acc, auth]`). -/
theorem splTransfer_deduplicated_self_transfer_succeeds
    (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (acc auth : CpiAccountInfo)
    (mAcc0 mAcc1 mAuth : CpiAccountMeta)
    (hSpl : isSplTokenV1Inv mem inv)
    (hDataLen : inv.dataLen ≥ 9)
    (hOp : mem inv.dataPtr = 3)
    (hMetasLen : inv.metasLen = 3)
    (hMetasPtr : inv.metasPtr ≠ 0)
    (hInfos : inv.infos = [acc, auth])
    (hMetas : decodeCpiMetas mem inv.metasPtr 3 = [mAcc0, mAcc1, mAuth])
    (hMAcc0 : mAcc0.pubkeyPtr = acc.keyPtr)
    (hMAcc1 : mAcc1.pubkeyPtr = acc.keyPtr)
    (hMAuth : mAuth.pubkeyPtr = auth.keyPtr)
    (hAccAuth : memEq32 mem acc.keyPtr auth.keyPtr = false)
    (hW0 : cpiCalleeIsWritable mem inv 0 acc = true)
    (hW1 : cpiCalleeIsWritable mem inv 1 acc = true)
    (hS2 : cpiCalleeIsSigner mem inv 2 auth = true)
    (hAccOwn : memEq32 mem acc.ownerPtr inv.progKeyPtr = true)
    (hAccLen : acc.dataLen = 165)
    (hAccInit : mem (acc.dataPtr + 108) = 1)
    (hOwnerMatch : memEq32 mem (acc.dataPtr + 32) auth.keyPtr = true)
    (hNoDel : memReadU32 mem (acc.dataPtr + 72) = 0)
    (hBal : (memReadU64 mem (inv.dataPtr + 1)).toNat ≤ (memReadU64 mem (acc.dataPtr + 64)).toNat) :
    defaultCpiHandler mem inv = (0, mem) := by
  have hNotSys := isSplTokenV1_not_system mem inv hSpl
  have hSplRaw := isSplTokenV1_raw mem inv hSpl
  have hPtrBeq : (inv.metasPtr == 0) = false := beq_false_of_ne hMetasPtr
  have hGuard : ((inv.metasLen != 0 && inv.metasPtr == 0) || inv.metasLen > 255) = false := by
    rw [hMetasLen, hPtrBeq]
    decide
  have hRes : resolveDefaultCpiInfos mem inv = some [acc, acc, auth] := by
    unfold resolveDefaultCpiInfos
    rw [hGuard]
    simp only [Bool.false_eq_true, ↓reduceIte, hMetasLen,
      show (3 : UInt64).toNat = 3 from rfl, hMetas, hInfos, resolveCpiMetaInfos,
      hMAcc0, hMAcc1, hMAuth, List.find?_cons, hAccAuth, memEq32_self]
  have hNotLt1 : ¬ (inv.dataLen < 1) := u64_not_lt_of_ge hDataLen (by decide)
  have hNotLt9 : ¬ (inv.dataLen < 9) := u64_not_lt_of_ge hDataLen (by decide)
  have hNotSrcLt : ¬ (memReadU64 mem (acc.dataPtr + 64) < memReadU64 mem (inv.dataPtr + 1)) := by
    change ¬ ((memReadU64 mem (acc.dataPtr + 64)).toNat < (memReadU64 mem (inv.dataPtr + 1)).toNat)
    omega
  unfold defaultCpiHandler
  rw [hRes]
  simp only [hNotSys, Bool.false_eq_true, ↓reduceIte, hSplRaw, hNotLt1, hOp,
    show ((3 : UInt8) == 3) = true by decide, hNotLt9,
    hW0, hW1, hS2, hAccOwn, hAccLen,
    show ((165 : UInt64) == 165) = true by decide,
    hAccInit, show ((1 : UInt8) == 1) = true by decide,
    memEq32_self, bne_self_eq_false,
    hOwnerMatch, hNoDel, show ((0 : UInt32) == 1) = false by decide,
    hNotSrcLt, Bool.and_self, Bool.false_and, Bool.not_true]

/-- Issue #75 regression 5: `resolveDefaultCpiInfos` rejects `inv.metasLen > 255`
matching `cpiPrivilegesValid` and Agave's 255-account limit. -/
theorem resolveDefaultCpiInfos_metasLen_gt_255_none
    (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (hTooMany : inv.metasLen > 255) :
    resolveDefaultCpiInfos mem inv = none ∧ defaultCpiHandler mem inv = (1, mem) := by
  have hGt : decide (inv.metasLen > 255) = true := decide_eq_true hTooMany
  have hRes : resolveDefaultCpiInfos mem inv = none := by
    unfold resolveDefaultCpiInfos
    simp [hGt]
  refine ⟨hRes, ?_⟩
  unfold defaultCpiHandler
  rw [hRes]

/-! ## Issue #111 regression fixtures: InitializeAccount3 and the native mint

A two-account SPL Token v1 `InitializeAccount3` invocation (account 0 = the new
token account, account 1 = the mint) evaluated by `decide +kernel` against the real
`defaultCpiHandler`, in the style of `Token2022Cpi`'s fixtures. -/

/-- Fixture account info: account `n` at `ACC_MEM_LO + 4096*n` (n = 0 the new token
    account, data length 165; n = 1 the mint, data length 82). -/
def init3Info (n : Nat) : CpiAccountInfo :=
  let base := ACC_MEM_LO + UInt64.ofNat (4096 * n)
  { infoPtr := 1024 + UInt64.ofNat (56 * n)
    keyPtr := base + 8
    lamportsPtr := base + 72
    dataPtr := base + 88
    ownerPtr := base + 40
    dataLen := if n = 1 then 82 else 165
    isSigner := false
    isWritable := n == 0 }

/-- The `InitializeAccount3` invocation (op 18, instruction-data byte 1 = 44). -/
def init3Inv : CpiInvocation :=
  { progKeyPtr := 256
    metasPtr := 512
    metasLen := 2
    dataPtr := 768
    dataLen := 33
    infos := [init3Info 0, init3Info 1]
    seedsPtr := 0
    seedsLen := 0 }

/-- Little-endian byte `k` of a 64-bit word. -/
def init3WordByte (v : UInt64) (k : Nat) : UInt8 := (v >>> UInt64.ofNat (8 * k)).toUInt8

/-- Byte `k` of the SPL Token v1 program id. -/
def init3ProgByte (k : Nat) : UInt8 :=
  init3WordByte (if k < 8 then splTokenProgId.w0 else if k < 16 then splTokenProgId.w1
    else if k < 24 then splTokenProgId.w2 else splTokenProgId.w3) (k % 8)

/-- Byte `k` of the mint key: the native mint (wSOL) when `native`, else a generic key. -/
def init3MintKeyByte (native : Bool) (k : Nat) : UInt8 :=
  if native then
    init3WordByte (if k < 8 then nativeMintW0 else if k < 16 then nativeMintW1
      else if k < 24 then nativeMintW2 else nativeMintW3) (k % 8)
  else if k = 0 then 22 else 0

/-- Byte map for the fixture: program key at 256, two metas at 512, instruction data
    at 768 (op 18, owner key at +1), and the two account slots from `ACC_MEM_LO`. -/
def init3Mem (native : Bool) (lamports : UInt64) : UInt64 → UInt8 := fun p =>
  let x := p.toNat
  if 256 ≤ x && x < 288 then init3ProgByte (x - 256)
  else if 512 ≤ x && x < 544 then
    let n := (x - 512) / 16
    let k := (x - 512) % 16
    if k < 8 then init3WordByte (init3Info n).keyPtr k
    else if k = 8 then (if n = 0 then 1 else 0)
    else 0
  else if 768 ≤ x && x < 801 then
    let k := x - 768
    if k = 0 then 18 else if k = 1 then 44 else 0
  else if ACC_MEM_LO.toNat ≤ x then
    let n := (x - ACC_MEM_LO.toNat) / 4096
    let k := (x - ACC_MEM_LO.toNat) % 4096
    if k = 2 then (if n = 0 then 1 else 0)
    else if 8 ≤ k && k < 40 then
      if n = 1 then init3MintKeyByte native (k - 8) else (if k = 8 then 11 else 0)
    else if 40 ≤ k && k < 72 then init3ProgByte (k - 40)
    else if 72 ≤ k && k < 80 then init3WordByte (if n = 0 then lamports else 0) (k - 72)
    else if 80 ≤ k && k < 88 then init3WordByte (if n = 1 then 82 else 165) (k - 80)
    else if 88 ≤ k then
      if n = 1 then (if k - 88 = 44 then 6 else if k - 88 = 45 then 1 else 0) else 0
    else 0
  else 0

/-- Issue #111 regression 1: a native-mint (wSOL) account initialized with
    `reserve + 1,000,000` lamports becomes native: amount = 1,000,000,
    `is_native` tag/value = `Some reserve`, state = initialized. -/
theorem init3_native_mint_succeeds :
    let r := defaultCpiHandler (init3Mem true (splTokenAccountNativeReserve + 1000000)) init3Inv
    r.1 = 0 ∧
    memReadU64 r.2 ((init3Info 0).dataPtr + 64) = 1000000 ∧
    memReadU32 r.2 ((init3Info 0).dataPtr + 109) = 1 ∧
    memReadU64 r.2 ((init3Info 0).dataPtr + 113) = splTokenAccountNativeReserve ∧
    r.2 ((init3Info 0).dataPtr + 108) = 1 := by decide +kernel

/-- Issue #111 exact fixture, using the issue's own Agave numbers: a native-mint
    vault funded with exactly `2_039_280` lamports comes out with
    `amount = 1_284_805` and `is_native = Some(754_475)` — the post-SIMD-0437
    step-3 rent-exempt reserve for a 165-byte account. -/
theorem init3_native_mint_issue111_exact :
    let r := defaultCpiHandler (init3Mem true 2039280) init3Inv
    r.1 = 0 ∧
    memReadU64 r.2 ((init3Info 0).dataPtr + 64) = 1284805 ∧
    memReadU32 r.2 ((init3Info 0).dataPtr + 109) = 1 ∧
    memReadU64 r.2 ((init3Info 0).dataPtr + 113) = 754475 ∧
    r.2 ((init3Info 0).dataPtr + 108) = 1 := by decide +kernel

/-- Issue #111 regression 2: a native-mint account with fewer lamports than the
    rent-exempt reserve is rejected (rc 1) and its state byte stays uninitialized. -/
theorem init3_native_mint_below_reserve_fails :
    let r := defaultCpiHandler (init3Mem true (splTokenAccountNativeReserve - 1)) init3Inv
    r.1 = 1 ∧ r.2 ((init3Info 0).dataPtr + 108) = 0 := by decide +kernel

/-- Issue #111 regression 3: a non-native mint keeps the pre-#111 behavior:
    amount = 0 and the `is_native` tag stays 0. -/
theorem init3_nonNative_mint_unchanged :
    let r := defaultCpiHandler (init3Mem false (splTokenAccountNativeReserve + 1000000)) init3Inv
    r.1 = 0 ∧
    memReadU64 r.2 ((init3Info 0).dataPtr + 64) = 0 ∧
    memReadU32 r.2 ((init3Info 0).dataPtr + 109) = 0 ∧
    r.2 ((init3Info 0).dataPtr + 108) = 1 := by decide +kernel

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM
  (Hygiene.auditNamespace "LeanSVM.Verify.CpiResolveRuntimeTest.")

end LeanSVM.Verify.CpiResolveRuntimeTest
