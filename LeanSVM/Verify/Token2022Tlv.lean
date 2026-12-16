/-
  LeanSVM.Verify.Token2022Tlv
  Token-2022 Mint TLV extension parsing, admission guards, balance conservation, and derivation
  of `Token2022NoOwnerEscalation` from mint TLV admission checks (retiring the assumed
  `Token2022NoOwnerEscalation` trace hypothesis).
-/
import LeanSVM.Verify.Token2022Cpi
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace LeanSVM.Verify.Token2022Tlv

open LeanSVM LeanSVM.Token2022 LeanSVM.Token2022.ExtensionType
open LeanSVM.Verify LeanSVM.Verify.Token2022Specs

/-! ### 1. Pure-Byte Token-2022 Mint TLV Parser & Admission Guard -/

/-- Decoded Token-2022 TLV extension header `(extensionType, payloadLen)`. -/
structure MintTlvEntry where
  extType : UInt16
  extLen  : Nat
  deriving DecidableEq, Repr

/-- Executable pure-`ByteArray` Token-2022 TLV parser matching `LeanSVM.Token2022.scanExtensions`. -/
def parseMintTlvGo (data : ByteArray) (off : Nat) : Nat → Option (List MintTlvEntry)
  | 0 => if off = data.size then some [] else none
  | fuel + 1 =>
    if off == data.size then some []
    else if off + 1 == data.size then
      if byteArrayRead data off == 0 then some [] else none
    else if off + 4 ≤ data.size then
      let ty := byteArrayReadU16 data off
      if ty == Uninitialized then some []
      else if ty ≤ PermissionedBurn then
        let len := (byteArrayReadU16 data (off + 2)).toNat
        if off + 4 + len ≤ data.size then
          match parseMintTlvGo data (off + 4 + len) fuel with
          | some rest => some ({ extType := ty, extLen := len } :: rest)
          | none => none
        else none
      else none
    else none

/-- Parse the TLV extension stream of an 82-byte base mint or an extended (`≥ 166B`, `≠ 355B`)
    Token-2022 mint (`data[165] = ACCT_TYPE_MINT`). -/
def parseMintTlv (data : ByteArray) : Option (List MintTlvEntry) :=
  if data.size == BASE_MINT_SIZE.toNat then
    some []
  else if TLV_START_OFF.toNat ≤ data.size && data.size != 355 &&
      byteArrayRead data ACCOUNT_TYPE_OFF.toNat == ACCT_TYPE_MINT then
    parseMintTlvGo data TLV_START_OFF.toNat (data.size - TLV_START_OFF.toNat + 1)
  else
    none

/-- Pure admission predicate on a single Token-2022 mint extension tag. -/
def admitsMintExtension (allowKyc : Bool) (ty : UInt16) : Bool :=
  if allowKyc then !isRejectedKycMintExtension ty else !isRejectedMintExtension ty

/-- Full executable Token-2022 collateral mint admission guard over raw account data `ByteArray`:
    - Checks initialized base mint (`data[45] == 1`) and `freeze_authority = None` (`[46..50) = 0`)
      unless `allowKyc = true` (explicit KYC opt-in),
    - Parses the full TLV extension stream and rejects `TransferHook`, `TransferFeeConfig`,
      `NonTransferable`, `ConfidentialTransferMint`, `ConfidentialTransferFeeConfig`,
      `InterestBearingConfig`, `Pausable`, `PermissionedBurn`, `MintCloseAuthority`,
      `ConfidentialMintBurn`, `ScaledUiAmount`, and (unless `allowKyc`) `PermanentDelegate` /
      `DefaultAccountState`. -/
def admitsToken2022MintBytes (allowKyc : Bool) (data : ByteArray) : Bool :=
  byteArrayRead data 45 == 1 &&
  (allowKyc || byteArrayReadU32 data 46 == 0) &&
  match parseMintTlv data with
  | some exts => exts.all (fun e => admitsMintExtension allowKyc e.extType)
  | none => false

/-- Prop-level admitted Token-2022 (or legacy SPL) mint account predicate. -/
def AdmittedToken2022Mint (allowKyc : Bool) (mint : ChainAcct) : Prop :=
  (mint.owner = splTokenProgId ∨ mint.owner = splToken2022ProgId) ∧
  admitsToken2022MintBytes allowKyc mint.data = true

theorem parseMintTlv_base82 (data : ByteArray) (hSz : data.size = 82) :
    parseMintTlv data = some [] := by
  unfold parseMintTlv
  have hB : (data.size == BASE_MINT_SIZE.toNat) = true := by
    rw [hSz]
    rfl
  simp [hB]

theorem admittedMintBytes_rejects_disallowed {allowKyc : Bool} {data : ByteArray}
    (hAdm : admitsToken2022MintBytes allowKyc data = true) :
    byteArrayRead data 45 = 1 ∧
    (allowKyc = false → byteArrayReadU32 data 46 = 0) ∧
    ∃ exts, parseMintTlv data = some exts ∧
      ∀ e ∈ exts,
        (allowKyc = false → isRejectedMintExtension e.extType = false) ∧
        (allowKyc = true → isRejectedKycMintExtension e.extType = false) := by
  unfold admitsToken2022MintBytes at hAdm
  simp only [Bool.and_eq_true, beq_iff_eq] at hAdm
  rcases hAdm with ⟨⟨hInit, hFrz⟩, hMatch⟩
  cases hP : parseMintTlv data with
  | none =>
    rw [hP] at hMatch
    cases hMatch
  | some exts =>
    rw [hP] at hMatch
    refine ⟨hInit, fun hf => ?_, exts, rfl, fun e he => ?_⟩
    · simp only [hf, Bool.false_or, beq_iff_eq] at hFrz
      exact hFrz
    · have hE := List.all_eq_true.mp hMatch e he
      unfold admitsMintExtension at hE
      refine ⟨fun hf => ?_, fun ht => ?_⟩
      · simp only [hf, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at hE
        exact hE
      · simp only [ht, ↓reduceIte, Bool.not_eq_true'] at hE
        exact hE

/-! ### 2. Deriving Absence of Escalation Extensions from `Token2022Specs` TLV Guards -/

/-- For any mint passing `requireCollateralMint` with `allowKyc = false`, NO forbidden extension
    (`TransferHook`, `PermanentDelegate`, `TransferFeeConfig`, `NonTransferable`,
    `ConfidentialTransferMint`, `DefaultAccountState`, etc.) is reachable via `findExtensionOffset`. -/
theorem requireCollateralMint_strict_no_extension
    {mint tokProg : AccountView} {decimals : UInt8}
    {ownerErr lenErr uninitErr paramErr : UInt64} {s : SvmState}
    (hGuard : requireCollateralMint mint tokProg decimals false
      ownerErr lenErr uninitErr paramErr s = .ok () s)
    {target : UInt16} (hRej : isRejectedMintExtension target = true)
    {res : UInt64} {s' : SvmState}
    (hFind : findExtensionOffset (AccountView.dataPtr mint)
      (s.readU64 (mint + ABI.accDataLenOffset)) target s = .ok res s') :
    res = 0 ∧ s' = s := by
  obtain ⟨_, _, _, _, _, hBody⟩ := requireCollateralMint_sound hGuard
  have hOk := findExtensionOffset_ok_iff.mp hFind
  refine ⟨?_, hOk.1⟩
  by_cases hNz : res = 0
  · exact hNz
  · have hAt := findExtensionOffset_found hFind hNz
    rcases hBody with hBase | ⟨_, h166, _, _, _, hAll, _⟩
    · rcases hOk.2 with ⟨_, hZero⟩ | ⟨hLen, _⟩
      · exact hZero
      · rw [hBase] at hLen
        exact False.elim ((by decide : ¬ TLV_START_OFF ≤ BASE_MINT_SIZE) hLen)
    · have hFalse : isRejectedMintExtension target = false := by
        simpa using hAll target (res) hAt
      exact False.elim (Bool.noConfusion (hRej.symm.trans hFalse))

/-- Under `requireCollateralMint` (even with `allowKyc = true`), accounting/hook-breaking
    extensions (`TransferHook`, `TransferFeeConfig`, `NonTransferable`, `ConfidentialTransferMint`,
    `ConfidentialTransferFeeConfig`, `InterestBearingConfig`, `Pausable`, `PermissionedBurn`,
    `MintCloseAuthority`, `ConfidentialMintBurn`, `ScaledUiAmount`) are ALWAYS absent. -/
theorem requireCollateralMint_kyc_no_accounting_extension
    {mint tokProg : AccountView} {decimals : UInt8} {allowKyc : Bool}
    {ownerErr lenErr uninitErr paramErr : UInt64} {s : SvmState}
    (hGuard : requireCollateralMint mint tokProg decimals allowKyc
      ownerErr lenErr uninitErr paramErr s = .ok () s)
    {target : UInt16} (hRej : isRejectedKycMintExtension target = true)
    {res : UInt64} {s' : SvmState}
    (hFind : findExtensionOffset (AccountView.dataPtr mint)
      (s.readU64 (mint + ABI.accDataLenOffset)) target s = .ok res s') :
    res = 0 ∧ s' = s := by
  obtain ⟨_, _, _, _, _, hBody⟩ := requireCollateralMint_sound hGuard
  have hOk := findExtensionOffset_ok_iff.mp hFind
  refine ⟨?_, hOk.1⟩
  by_cases hNz : res = 0
  · exact hNz
  · have hAt := findExtensionOffset_found hFind hNz
    rcases hBody with hBase | ⟨_, h166, _, _, _, hAll, _⟩
    · rcases hOk.2 with ⟨_, hZero⟩ | ⟨hLen, _⟩
      · exact hZero
      · rw [hBase] at hLen
        exact False.elim ((by decide : ¬ TLV_START_OFF ≤ BASE_MINT_SIZE) hLen)
    · have hPol := hAll target res hAt
      cases allowKyc
      · simp only [Bool.false_eq_true, ↓reduceIte] at hPol
        exact False.elim (Bool.noConfusion ((isRejectedMintExtension_of_kyc hRej).symm.trans hPol))
      · simp only [↓reduceIte] at hPol
        exact False.elim (Bool.noConfusion (hRej.symm.trans hPol))

/-- **THEOREM (`permanentDelegate_false_of_strict_mint_guard`)**:
    Any mint passing the strict TLV admission check (`requireCollateralMint ... allowKyc := false`)
    guarantees `Token2022Cpi.permanentDelegate mem mint auth = false`. -/
theorem permanentDelegate_false_of_strict_mint_guard
    {mem : UInt64 → UInt8} {mintSlot tokProg : AccountView}
    {mint auth : CpiAccountInfo} {decimals : UInt8}
    {ownerErr lenErr uninitErr paramErr : UInt64}
    (hPtr : AccountView.dataPtr mintSlot = mint.dataPtr)
    (hLen : memReadU64 mem (mintSlot + ABI.accDataLenOffset) = mint.dataLen)
    (hGuard : requireCollateralMint mintSlot tokProg decimals false
      ownerErr lenErr uninitErr paramErr { mem := mem } = .ok () { mem := mem }) :
    Token2022Cpi.permanentDelegate mem mint auth = false := by
  unfold Token2022Cpi.permanentDelegate
  cases hFind : findExtensionOffset mint.dataPtr mint.dataLen PermanentDelegate { mem := mem } with
  | err _ _ => rfl
  | ok off s' =>
    have hFind' : findExtensionOffset (AccountView.dataPtr mintSlot)
        (({ mem := mem } : SvmState).readU64 (mintSlot + ABI.accDataLenOffset))
        PermanentDelegate { mem := mem } = SvmStep.ok off s' := by
      change findExtensionOffset (AccountView.dataPtr mintSlot)
        (memReadU64 mem (mintSlot + ABI.accDataLenOffset)) PermanentDelegate { mem := mem } = .ok off s'
      rw [hPtr, hLen]
      exact hFind
    have hZero := (requireCollateralMint_strict_no_extension hGuard (by decide) hFind').1
    simp [hZero]

/-! ### 3. Derived `Token2022NoOwnerEscalation` & SPL Balance Conservation -/

/-- Standard SPL-equivalent no-owner-escalation and 1:1 balance-conservation property for a
    Token-2022 `TransferChecked` CPI invocation:
    1. No `PermanentDelegate` authority escalation (`permanentDelegate = false`).
    2. No `TransferHook` CPI callback extension (`findExtensionOffset ... TransferHook = .ok 0`).
    3. No `TransferFeeConfig`, `NonTransferable`, or `ConfidentialTransferMint` extension.
    4. Exact 1:1 token balance conservation (`src' + dst' = src + dst`) with owner/delegate-only
       authorization and immutable `splMint`/`splOwner`/account metadata. -/
def Token2022NoOwnerEscalation (mem mem' : UInt64 → UInt8) (inv : CpiInvocation) : Prop :=
  ∃ src mint dst auth,
    inv.infos = [src, mint, dst, auth] ∧
    Token2022Cpi.permanentDelegate mem mint auth = false ∧
    (∀ res s', findExtensionOffset mint.dataPtr mint.dataLen TransferHook { mem := mem } =
      .ok res s' → res = 0) ∧
    (∀ res s', findExtensionOffset mint.dataPtr mint.dataLen TransferFeeConfig { mem := mem } =
      .ok res s' → res = 0) ∧
    (∀ res s', findExtensionOffset mint.dataPtr mint.dataLen NonTransferable { mem := mem } =
      .ok res s' → res = 0) ∧
    (∀ res s', findExtensionOffset mint.dataPtr mint.dataLen ConfidentialTransferMint { mem := mem } =
      .ok res s' → res = 0) ∧
    (Token2022Cpi.delegated mem src mint auth = true ∨
      memEq32 mem (src.dataPtr + 32) auth.keyPtr = true) ∧
    (memReadU64 mem' (src.dataPtr + 64)).toNat + (memReadU64 mem' (dst.dataPtr + 64)).toNat =
      (memReadU64 mem (src.dataPtr + 64)).toNat + (memReadU64 mem (dst.dataPtr + 64)).toNat ∧
    Token2022Cpi.MetadataPreserved mem mem' inv ∧
    (∀ x, (inSpan src.dataPtr 64 x ∨ inSpan dst.dataPtr 64 x) → mem' x = mem x)

/-- **DERIVED THEOREM (`token2022NoOwnerEscalation_derived`)**:
    Whenever the mint passes the strict TLV admission guard (`requireCollateralMint ... false`),
    any Token-2022 `TransferChecked` (`opcode = 12`) executed by `CpiPolicyAgaveToken2022`
    satisfies `Token2022NoOwnerEscalation` — retiring the assumed trace axiom! -/
theorem token2022NoOwnerEscalation_derived
    {progId : Pubkey} {hCpi : VerifyCpiHandler}
    (hp : CpiPolicyAgaveToken2022 progId hCpi)
    {mem mem' : UInt64 → UInt8} {inv : CpiInvocation}
    (h22 : isToken2022Inv mem inv) (hop : mem inv.dataPtr = 12)
    (hok : hCpi mem inv = (0, mem'))
    {mintSlot tokProg : AccountView} {decimals : UInt8}
    {ownerErr lenErr uninitErr paramErr : UInt64}
    (hStrict : ∀ src mint dst auth,
      inv.infos = [src, mint, dst, auth] →
      AccountView.dataPtr mintSlot = mint.dataPtr ∧
      memReadU64 mem (mintSlot + ABI.accDataLenOffset) = mint.dataLen ∧
      requireCollateralMint mintSlot tokProg decimals false
        ownerErr lenErr uninitErr paramErr { mem := mem } = .ok () { mem := mem }) :
    Token2022NoOwnerEscalation mem mem' inv := by
  have h22Ok := cpiPolicyAgaveToken2022_agree hp mem mem' inv h22 hok
  obtain ⟨src, mint, dst, auth, hInfos, hChecks, _, hLe, _, hSrcPost, hDstPost, _, hMeta, hPre⟩ :=
    token2022_transferChecked_effect h22 hop h22Ok
  obtain ⟨hPtr, hLen, hGuard⟩ := hStrict src mint dst auth hInfos
  have hNoPerm := permanentDelegate_false_of_strict_mint_guard (auth := auth) hPtr hLen hGuard
  have hNoExt : ∀ target : UInt16, isRejectedMintExtension target = true →
      ∀ res s', findExtensionOffset mint.dataPtr mint.dataLen target { mem := mem } = .ok res s' →
        res = 0 := by
    intro target hRej res s' hFind
    have hFind' : findExtensionOffset (AccountView.dataPtr mintSlot)
        (({ mem := mem } : SvmState).readU64 (mintSlot + ABI.accDataLenOffset))
        target { mem := mem } = SvmStep.ok res s' := by
      change findExtensionOffset (AccountView.dataPtr mintSlot)
        (memReadU64 mem (mintSlot + ABI.accDataLenOffset)) target { mem := mem } = .ok res s'
      rw [hPtr, hLen]
      exact hFind
    exact (requireCollateralMint_strict_no_extension hGuard hRej hFind').1
  have hAuthRule : Token2022Cpi.delegated mem src mint auth = true ∨
      memEq32 mem (src.dataPtr + 32) auth.keyPtr = true := by
    have hc := hChecks
    unfold Token2022Cpi.transferChecks at hc
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
    rcases hc.1.1.2 with hPerm | hElse
    · exact absurd hPerm (by simp [hNoPerm])
    · by_cases hDel : Token2022Cpi.delegated mem src mint auth = true
      · exact Or.inl hDel
      · simp only [hDel, Bool.false_eq_true, ↓reduceIte] at hElse
        exact Or.inr hElse
  have hCons :
      (memReadU64 mem' (src.dataPtr + 64)).toNat + (memReadU64 mem' (dst.dataPtr + 64)).toNat =
      (memReadU64 mem (src.dataPtr + 64)).toNat + (memReadU64 mem (dst.dataPtr + 64)).toNat := by
    rw [hSrcPost, hDstPost]
    omega
  refine ⟨src, mint, dst, auth, hInfos, hNoPerm,
    hNoExt TransferHook (by decide), hNoExt TransferFeeConfig (by decide),
    hNoExt NonTransferable (by decide), hNoExt ConfidentialTransferMint (by decide),
    hAuthRule, hCons, hMeta, hPre⟩

/-- KYC-compatible (`allowKyc = true`) Token-2022 balance conservation: even when `DefaultAccountState`,
    `PermanentDelegate`, or `FreezeAuthority` are opted in, any admitted mint enforces 1:1 SPL
    balance conservation and rejects `TransferHook` / `TransferFeeConfig` / `NonTransferable` /
    `ConfidentialTransferMint`. -/
theorem kycMint_balance_conserving_and_no_hook
    {progId : Pubkey} {hCpi : VerifyCpiHandler}
    (hp : CpiPolicyAgaveToken2022 progId hCpi)
    {mem mem' : UInt64 → UInt8} {inv : CpiInvocation}
    (h22 : isToken2022Inv mem inv) (hop : mem inv.dataPtr = 12)
    (hok : hCpi mem inv = (0, mem'))
    {mintSlot tokProg : AccountView} {decimals : UInt8}
    {ownerErr lenErr uninitErr paramErr : UInt64}
    (hKyc : ∀ src mint dst auth,
      inv.infos = [src, mint, dst, auth] →
      AccountView.dataPtr mintSlot = mint.dataPtr ∧
      memReadU64 mem (mintSlot + ABI.accDataLenOffset) = mint.dataLen ∧
      requireCollateralMint mintSlot tokProg decimals true
        ownerErr lenErr uninitErr paramErr { mem := mem } = .ok () { mem := mem }) :
    ∃ src mint dst auth,
      inv.infos = [src, mint, dst, auth] ∧
      (∀ res s', findExtensionOffset mint.dataPtr mint.dataLen TransferHook { mem := mem } =
        .ok res s' → res = 0) ∧
      (∀ res s', findExtensionOffset mint.dataPtr mint.dataLen TransferFeeConfig { mem := mem } =
        .ok res s' → res = 0) ∧
      (memReadU64 mem' (src.dataPtr + 64)).toNat + (memReadU64 mem' (dst.dataPtr + 64)).toNat =
        (memReadU64 mem (src.dataPtr + 64)).toNat + (memReadU64 mem (dst.dataPtr + 64)).toNat ∧
      Token2022Cpi.MetadataPreserved mem mem' inv := by
  have h22Ok := cpiPolicyAgaveToken2022_agree hp mem mem' inv h22 hok
  obtain ⟨src, mint, dst, auth, hInfos, _, _, hLe, _, hSrcPost, hDstPost, _, hMeta, _⟩ :=
    token2022_transferChecked_effect h22 hop h22Ok
  obtain ⟨hPtr, hLen, hGuard⟩ := hKyc src mint dst auth hInfos
  have hNoExt : ∀ target : UInt16, isRejectedKycMintExtension target = true →
      ∀ res s', findExtensionOffset mint.dataPtr mint.dataLen target { mem := mem } = .ok res s' →
        res = 0 := by
    intro target hRej res s' hFind
    have hFind' : findExtensionOffset (AccountView.dataPtr mintSlot)
        (({ mem := mem } : SvmState).readU64 (mintSlot + ABI.accDataLenOffset))
        target { mem := mem } = SvmStep.ok res s' := by
      change findExtensionOffset (AccountView.dataPtr mintSlot)
        (memReadU64 mem (mintSlot + ABI.accDataLenOffset)) target { mem := mem } = .ok res s'
      rw [hPtr, hLen]
      exact hFind
    exact (requireCollateralMint_kyc_no_accounting_extension hGuard hRej hFind').1
  refine ⟨src, mint, dst, auth, hInfos,
    hNoExt TransferHook (by decide), hNoExt TransferFeeConfig (by decide), ?_, hMeta⟩
  rw [hSrcPost, hDstPost]
  omega

/-! ### 4. Concrete `decide +kernel` TLV Admission Witnesses -/

private def mkTestBaseMint (decimals : UInt8) (freezeOpt : UInt8) : ByteArray :=
  ByteArray.mk (Array.ofFn (n := 82) fun i =>
    if i.val == 44 then decimals
    else if i.val == 45 then 1
    else if i.val == 46 then freezeOpt
    else 0)

private def mkTestExtMint (decimals : UInt8) (freezeOpt : UInt8) (extTy : UInt16) : ByteArray :=
  ByteArray.mk (Array.ofFn (n := 172) fun i =>
    if i.val == 44 then decimals
    else if i.val == 45 then 1
    else if i.val == 46 then freezeOpt
    else if i.val == 165 then ACCT_TYPE_MINT
    else if i.val == 166 then extTy.toUInt8
    else if i.val == 167 then (extTy >>> 8).toUInt8
    else if i.val == 168 then 2
    else 0)

/-- Concrete `decide +kernel` witness verifying:
    - Base 82-byte mint and `MetadataPointer` extended mint pass strict admission (`allowKyc = false`),
    - `TransferHook`, `PermanentDelegate`, `TransferFeeConfig`, `NonTransferable`,
      `ConfidentialTransferMint`, and nonzero `FreezeAuthority` are rejected under strict mode,
    - `PermanentDelegate` + nonzero `FreezeAuthority` are admitted only under `allowKyc = true`,
      while `TransferHook` / `TransferFeeConfig` remain rejected even under KYC mode. -/
theorem witness_token2022_tlv_admission_decide :
    (admitsToken2022MintBytes false (mkTestBaseMint 6 0) &&
     admitsToken2022MintBytes false (mkTestExtMint 6 0 MetadataPointer) &&
     !admitsToken2022MintBytes false (mkTestExtMint 6 0 TransferHook) &&
     !admitsToken2022MintBytes false (mkTestExtMint 6 0 PermanentDelegate) &&
     !admitsToken2022MintBytes false (mkTestExtMint 6 0 TransferFeeConfig) &&
     !admitsToken2022MintBytes false (mkTestExtMint 6 0 NonTransferable) &&
     !admitsToken2022MintBytes false (mkTestExtMint 6 0 ConfidentialTransferMint) &&
     !admitsToken2022MintBytes false (mkTestExtMint 6 1 MetadataPointer) &&
     admitsToken2022MintBytes true (mkTestExtMint 6 1 PermanentDelegate) &&
     !admitsToken2022MintBytes true (mkTestExtMint 6 1 TransferHook) &&
     !admitsToken2022MintBytes true (mkTestExtMint 6 1 TransferFeeConfig)) = true := by
  decide +kernel

end LeanSVM.Verify.Token2022Tlv

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM
  (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.Token2022Tlv.")
