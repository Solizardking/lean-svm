/-
  LeanSVM.Verify.TokenTransferAuto
  Unified SPL Token v1 + Token-2022 CPI Transfer / TransferChecked / MintTo / Burn verification kit:
    1. Unified token-account & mint layout predicates (`SplTokBalance`, `Tok22AccountLayout`,
       `Tok22MintLayout`) and exact no-wrap conservation algebra.
    2. Unified unsigned & PDA-signed Transfer / TransferChecked CPI `commitTx` discharge
       (`UnifiedTokenCpiPrep`, `commitTx_src`, `commitTx_dst`, `commitTx_post`, self-transfer).
    3. Unified MintTo / Burn CPI `commitTx` discharge (`UnifiedMintBurnPrep`, `commitTx_mintTo`,
       `commitTx_burn`, `commitTx_cap_preserved`).
    4. Positive and negative kernel sanity lemmas.
-/
import LeanSVM.Verify.Token2022Cpi
import LeanSVM.Verify.SplTransferAuto
import LeanSVM.Verify.CommitLift
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace LeanSVM.Verify.TokenTransferAuto

open LeanSVM LeanSVM.Verify

/-! ### 1. Unified Token-Account & Mint Readback / Conservation Predicates -/

/-- Supported token program family: classic SPL Token v1 or SPL Token-2022. -/
inductive TokenProgramKind where | splV1 | token2022 deriving DecidableEq, Repr

/-- Canonical on-chain program ID for a `TokenProgramKind`. -/
def TokenProgramKind.progId : TokenProgramKind → Pubkey
  | .splV1 => splTokenProgId
  | .token2022 => splToken2022ProgId

theorem tokenProgram_v1_ne_2022 : splTokenProgId ≠ splToken2022ProgId := by decide

theorem TokenProgramKind.progId_valid (k : TokenProgramKind) :
    k.progId = splTokenProgId ∨ k.progId = splToken2022ProgId := by
  cases k with | splV1 => exact Or.inl rfl | token2022 => exact Or.inr rfl

theorem TokenProgramKind.progId_injective {k1 k2 : TokenProgramKind}
    (h : k1.progId = k2.progId) : k1 = k2 := by
  cases k1 with
  | splV1 => cases k2 with | splV1 => rfl | token2022 => exact absurd h tokenProgram_v1_ne_2022
  | token2022 => cases k2 with | splV1 => exact absurd h.symm tokenProgram_v1_ne_2022 | token2022 => rfl

/-- Unified token balance accessor on `ChainAcct` (offset 64, shared by SPL v1 & Token-2022). -/
def SplTokBalance (a : ChainAcct) : UInt64 := a.splAmount
theorem SplTokBalance.eq_readU64 (a : ChainAcct) : SplTokBalance a = byteArrayReadU64 a.data 64 := rfl

/-- Mint header accessors on `ChainAcct` (shared first 82B of SPL v1 and Token-2022 mints). -/
def splMintAuthOpt (a : ChainAcct) : UInt32 := byteArrayReadU32 a.data 0
def splMintAuth (a : ChainAcct) : Pubkey := byteArrayReadPubkey a.data 4
def splMintSupply (a : ChainAcct) : UInt64 := byteArrayReadU64 a.data 36
def splMintDecimals (a : ChainAcct) : UInt8 := byteArrayRead a.data 44
def splMintInitialized (a : ChainAcct) : UInt8 := byteArrayRead a.data 45

/-- Unified SPL Token v1 (165B) & Token-2022 (>=165B) layout: mint@0, owner@32, amount@64, state@108. -/
structure Tok22AccountLayout (a : ChainAcct) (tokProg mint owner : Pubkey) : Prop where
  progValid : tokProg = splTokenProgId ∨ tokProg = splToken2022ProgId
  ownerEq   : a.owner = tokProg
  sizeGe    : 165 ≤ a.data.size
  v1Exact   : tokProg = splTokenProgId → a.data.size = 165
  mintEq    : a.splMint = mint
  tokOwnEq  : a.splOwner = owner
  stateOk   : a.splState = 1 ∨ a.splState = 2

/-- Unified SPL Token v1 (exact 82B) and Token-2022 (>= 82B) initialized mint layout predicate. -/
structure Tok22MintLayout (a : ChainAcct) (tokProg : Pubkey) (decimals : UInt8) : Prop where
  progValid : tokProg = splTokenProgId ∨ tokProg = splToken2022ProgId
  ownerEq   : a.owner = tokProg
  sizeGe    : 82 ≤ a.data.size
  v1Exact   : tokProg = splTokenProgId → a.data.size = 82
  decEq     : splMintDecimals a = decimals
  initEq    : splMintInitialized a = 1

theorem Tok22AccountLayout.of_isInitSplTokenV1 {a : ChainAcct} (h : a.isInitSplTokenV1) :
    Tok22AccountLayout a splTokenProgId a.splMint a.splOwner :=
  ⟨Or.inl rfl, h.1, Nat.le_of_eq h.2.1.symm, fun _ => h.2.1, rfl, rfl, Or.inl h.2.2⟩
theorem Tok22AccountLayout.of_isInitToken2022Base165 {a : ChainAcct} (h : a.isInitToken2022Base165) :
    Tok22AccountLayout a splToken2022ProgId a.splMint a.splOwner :=
  ⟨Or.inr rfl, h.1, Nat.le_of_eq h.2.1.symm,
    fun hEq => absurd hEq.symm tokenProgram_v1_ne_2022, rfl, rfl, h.2.2⟩
theorem Tok22AccountLayout.of_isInitCollateralToken {a : ChainAcct} (h : a.isInitCollateralToken) :
    Tok22AccountLayout a a.owner a.splMint a.splOwner := by
  rcases h with hV1 | h22
  · rw [hV1.1]
    exact Tok22AccountLayout.of_isInitSplTokenV1 hV1
  · rw [h22.1]
    exact Tok22AccountLayout.of_isInitToken2022Base165 h22
theorem Tok22AccountLayout.to_isInitSplTokenV1 {a : ChainAcct} {mint owner : Pubkey}
    (h : Tok22AccountLayout a splTokenProgId mint owner) (hActive : a.splState = 1) :
    a.isInitSplTokenV1 := ⟨h.ownerEq, h.v1Exact rfl, hActive⟩
theorem Tok22AccountLayout.to_isTransferableCollateralToken {a : ChainAcct}
    {tokProg mint owner : Pubkey} (h : Tok22AccountLayout a tokProg mint owner)
    (hSz : a.data.size = 165) (hActive : a.splState = 1) : a.isTransferableCollateralToken := by
  refine ⟨?_, hActive⟩
  rcases h.progValid with rfl | rfl
  · exact Or.inl ⟨h.ownerEq, hSz, hActive⟩
  · exact Or.inr ⟨h.ownerEq, hSz, h.stateOk⟩

/-- Exact no-wrap subtraction and addition algebra for a balanced transfer `(src - amt, dst + amt)`. -/
theorem no_wrap_add_sub {src dst amt : UInt64}
    (hLe : amt.toNat ≤ src.toNat) (hNoOv : dst.toNat + amt.toNat < 2 ^ 64) :
    (src - amt).toNat = src.toNat - amt.toNat ∧ (dst + amt).toNat = dst.toNat + amt.toNat ∧
    (src - amt).toNat + (dst + amt).toNat = src.toNat + dst.toNat :=
  ⟨u64_sub_toNat_noWrap hLe, u64_add_toNat_noWrap hNoOv,
    by rw [u64_sub_toNat_noWrap hLe, u64_add_toNat_noWrap hNoOv]
       omega⟩
/-- Exact sum conservation in `Nat` across a debited source and credited destination. -/
theorem transfer_conserves_sum {src dst src' dst' amt : UInt64}
    (hLe : amt.toNat ≤ src.toNat) (hNoOv : dst.toNat + amt.toNat < 2 ^ 64)
    (hSrc : src' = src - amt) (hDst : dst' = dst + amt) :
    src'.toNat + dst'.toNat = src.toNat + dst.toNat := by
  subst hSrc
  subst hDst
  exact (no_wrap_add_sub hLe hNoOv).2.2
/-- Exact self-transfer invariance: debiting and crediting by `amt <= bal` recovers `bal`. -/
theorem transfer_self_preserves {bal amt : UInt64} (hLe : amt.toNat ≤ bal.toNat) :
    (bal - amt) + amt = bal ∧ ((bal - amt) + amt).toNat = bal.toNat := by
  have hSub := u64_sub_toNat_noWrap hLe
  have hLt := bal.toNat_lt
  have hAdd := u64_add_toNat_noWrap (a := bal - amt) (b := amt) (by omega)
  have hNat : ((bal - amt) + amt).toNat = bal.toNat := by omega
  exact ⟨UInt64.toNat_inj.mp hNat, hNat⟩
/-- Exact `MintTo` delta algebra preserving `bal <= sup` and the supply-minus-balance gap. -/
theorem mintTo_adds_supply_and_bal {sup bal sup' bal' amt : UInt64}
    (hSupOv : sup.toNat + amt.toNat < 2 ^ 64) (hBalOv : bal.toNat + amt.toNat < 2 ^ 64)
    (hSup : sup' = sup + amt) (hBal : bal' = bal + amt) :
    sup'.toNat = sup.toNat + amt.toNat ∧ bal'.toNat = bal.toNat + amt.toNat ∧
    (bal.toNat ≤ sup.toNat → bal'.toNat ≤ sup'.toNat ∧ sup'.toNat - bal'.toNat = sup.toNat - bal.toNat) := by
  subst hSup
  subst hBal
  have hS := u64_add_toNat_noWrap hSupOv
  have hB := u64_add_toNat_noWrap hBalOv
  exact ⟨hS, hB, fun hLe => ⟨by omega, by omega⟩⟩
/-- Exact `Burn` delta algebra preserving `bal <= sup` and the supply-minus-balance gap. -/
theorem burn_subs_supply_and_bal {sup bal sup' bal' amt : UInt64}
    (hSupLe : amt.toNat ≤ sup.toNat) (hBalLe : amt.toNat ≤ bal.toNat)
    (hSup : sup' = sup - amt) (hBal : bal' = bal - amt) :
    sup'.toNat = sup.toNat - amt.toNat ∧ bal'.toNat = bal.toNat - amt.toNat ∧
    (bal.toNat ≤ sup.toNat → bal'.toNat ≤ sup'.toNat ∧ sup'.toNat - bal'.toNat = sup.toNat - bal.toNat) := by
  subst hSup
  subst hBal
  have hS := u64_sub_toNat_noWrap hSupLe
  have hB := u64_sub_toNat_noWrap hBalLe
  exact ⟨hS, hB, fun hLe => ⟨by omega, by omega⟩⟩

/-! ### 2. Unified Unsigned & PDA-Signed Transfer / TransferChecked CPI Discharge -/

/-- Supported token transfer CPI opcodes (`Transfer` = 3, `TransferChecked` = 12). -/
inductive TokenTransferOp where | transfer3 | transferChecked12 deriving DecidableEq, Repr
def TokenTransferOp.opcode : TokenTransferOp → UInt8 | .transfer3 => 3 | .transferChecked12 => 12

/-- Authorization mode for a token CPI: transaction user signer or program-derived PDA signer. -/
inductive TokenAuthMode where
  | userSigner (authKey : Pubkey)
  | pdaSigned (authKey : Pubkey) (seeds : List UInt8)
def TokenAuthMode.key : TokenAuthMode → Pubkey | .userSigner k => k | .pdaSigned k _ => k
def TokenAuthValid (signers : List Pubkey) (progId : Pubkey) : TokenAuthMode → Prop
  | .userSigner k => k ∈ signers
  | .pdaSigned k seeds =>
      k ∈ signers ∨ (pdaDerive seeds (pubkeyToBytes progId) = pubkeyToBytes k ∧ ConcreteIsOffCurvePda k)

abbrev SlotPtr (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (j : Nat) : Ptr :=
  accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
abbrev SlotNonDup (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (j : Nat) (hj : j < metas.length) : Prop :=
  ((txAccSpecs c metas signers)[j]'(txAccSpecs_length c metas signers ▸ hj)).isDup = false

/-- Compact bundle for a non-duplicate writable transaction slot backed by a chain account. -/
structure CpiWritableSlot (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) where
  idx : Nat
  hLt : idx < metas.length
  hNd : SlotNonDup c metas signers idx hLt
  hWrt : metaIsWritable metas (metas[idx]'hLt).key = true
  acct : ChainAcct
  hGet : c.accts (metas[idx]'hLt).key = some acct

abbrev CpiWritableSlot.key {c metas signers} (S : CpiWritableSlot c metas signers) : Pubkey :=
  (metas[S.idx]'S.hLt).key
abbrev CpiWritableSlot.ptr {c metas signers} (S : CpiWritableSlot c metas signers) : Ptr :=
  SlotPtr c metas signers S.idx

/-- Shared memory-agreement predicate for non-participant accounts outside two CPI keys. -/
def NonParticipantAgree (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (sPost : SvmState)
    (k1 k2 : Pubkey) (IsExtraDirty : Pubkey → Prop) : Prop :=
  ∀ (k : Pubkey) (a : ChainAcct), k ≠ k1 → k ≠ k2 → ¬ IsExtraDirty k → c.accts k = some a →
    ∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = k → SlotNonDup c metas signers j hj →
      ∀ x : UInt64, inSpanNat (SlotPtr c metas signers j + 40) (48 + a.data.size) x →
        sPost.mem x = (serializeTx c metas signers ix progId).mem x

/-- Shared header preservation (`owner[+40..+72)` and `dataLen[+80..+88)`) for slot `j`. -/
structure SlotHeaderPreserved (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (sPost : SvmState) (j : Nat) : Prop where
  ownUnch : ∀ x : UInt64, inSpanNat (SlotPtr c metas signers j + 40) 32 x →
    sPost.mem x = (serializeTx c metas signers ix progId).mem x
  lenUnch : ∀ x : UInt64, inSpanNat (SlotPtr c metas signers j + 80) 8 x →
    sPost.mem x = (serializeTx c metas signers ix progId).mem x

/-- Non-balance token-account header and immutable-field preservation for slot `j`. -/
structure TokenSlotMetaPreserved (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (sPost : SvmState) (j : Nat) : Prop
    extends SlotHeaderPreserved c metas signers ix progId sPost j where
  prefixUnch : ∀ i : Nat, i < 64 →
    sPost.mem (AccountView.dataPtr (SlotPtr c metas signers j) + UInt64.ofNat i) =
    (serializeTx c metas signers ix progId).mem
      (AccountView.dataPtr (SlotPtr c metas signers j) + UInt64.ofNat i)
  stateUnch :
    sPost.mem (AccountView.dataPtr (SlotPtr c metas signers j) + 108) =
    (serializeTx c metas signers ix progId).mem (AccountView.dataPtr (SlotPtr c metas signers j) + 108)

/-- One-call constructor for `TokenSlotMetaPreserved` from a combined memory-agreement hypothesis. -/
theorem TokenSlotMetaPreserved.of_mem_agree {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {sPost : SvmState} {j : Nat}
    (hAgree : ∀ x : UInt64,
      (inSpanNat (SlotPtr c metas signers j + 40) 32 x ∨
       inSpanNat (SlotPtr c metas signers j + 80) 8 x ∨
       inSpanNat (AccountView.dataPtr (SlotPtr c metas signers j)) 64 x ∨
       x = AccountView.dataPtr (SlotPtr c metas signers j) + 108) →
      sPost.mem x = (serializeTx c metas signers ix progId).mem x)
    (hDataNW : (AccountView.dataPtr (SlotPtr c metas signers j)).toNat + 64 < 2 ^ 64) :
    TokenSlotMetaPreserved c metas signers ix progId sPost j := by
  refine ⟨⟨fun x hx => hAgree x (Or.inl hx), fun x hx => hAgree x (Or.inr (Or.inl hx))⟩,
    fun i hi => ?_, hAgree _ (Or.inr (Or.inr (Or.inr rfl)))⟩
  have hAdd := u64_add_ofNat_toNat_noWrap (a := AccountView.dataPtr (SlotPtr c metas signers j)) (k := i) (by omega)
  exact hAgree _ (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))

private theorem readPubkey_eq_of_prefix64 {s1 s2 : SvmState} {base : Ptr} {off : Nat}
    (hNW : base.toNat + 64 < 2 ^ 64) (hOff : off + 32 ≤ 64)
    (hPre : ∀ i : Nat, i < 64 → s1.mem (base + UInt64.ofNat i) = s2.mem (base + UInt64.ofNat i)) :
    readPubkey s1 (base + UInt64.ofNat off) = readPubkey s2 (base + UInt64.ofNat off) := by
  have hBO := u64_add_ofNat_toNat_noWrap (a := base) (k := off) (by omega)
  apply readPubkey_eq_of_memEqRange (by omega)
  intro x hx
  have h32 : (32 : UInt64).toNat = 32 := rfl
  unfold inSpan at hx
  have hk : x.toNat - base.toNat < 64 := by omega
  have hxEq : x = base + UInt64.ofNat (x.toNat - base.toNat) := by
    apply UInt64.toNat_inj.mp
    rw [u64_add_ofNat_toNat_noWrap (by omega)]
    omega
  rw [hxEq]
  exact hPre _ hk

private theorem commitTx_token_slot_readback
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {sPost : SvmState} {tokProg expectedMint : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) (S : CpiWritableSlot c metas signers)
    (hLayout : Tok22AccountLayout S.acct tokProg expectedMint S.acct.splOwner)
    (hMeta : TokenSlotMetaPreserved c metas signers ix progId sPost S.idx) {newAmt : UInt64}
    (hAmtPost : sPost.readU64 (AccountView.dataPtr S.ptr + 64) = newAmt) :
    ∃ a', (commitTx c metas signers sPost).accts S.key = some a' ∧
      a'.owner = S.acct.owner ∧ a'.data.size = S.acct.data.size ∧
      a'.splMint = S.acct.splMint ∧ a'.splOwner = S.acct.splOwner ∧
      a'.splState = S.acct.splState ∧ SplTokBalance a' = newAmt ∧
      Tok22AccountLayout a' tokProg expectedMint S.acct.splOwner := by
  have hSz165 : 165 ≤ S.acct.data.size := hLayout.sizeGe
  obtain ⟨a', hC, hOwn, hSz, _, hB1, _, _, hU64, hPk⟩ :=
    commitTx_writable_slot_read c metas signers ix progId sPost S.key S.acct
      hB S.hGet S.idx S.hLt rfl S.hNd S.hWrt hMeta.ownUnch hMeta.lenUnch
  have hOr : c.acctOrEmpty (metas[S.idx]'S.hLt).key = S.acct := by
    unfold Chain.acctOrEmpty
    rw [S.hGet]
  have hOrSz : (c.acctOrEmpty (metas[S.idx]'S.hLt).key).data.size = S.acct.data.size :=
    congrArg (fun x => x.data.size) hOr
  have hPHi : (SlotPtr c metas signers S.idx).toNat + 88 + S.acct.data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := by
    rw [← hOr]
    exact (serializeTx_slot_info c metas signers ix progId hB S.hLt S.hNd).2.1
  have hPD : (AccountView.dataPtr (SlotPtr c metas signers S.idx)).toNat =
      (SlotPtr c metas signers S.idx).toNat + 88 :=
    dataPtr_toNat_of_lt (a := SlotPtr c metas signers S.idx) (by omega)
  have hMintEq : a'.splMint = S.acct.splMint := by
    have hPre := serializeTx_slot_readPubkey c metas signers ix progId hB S.hLt S.hNd 0 (by omega)
    rw [hOr] at hPre
    change byteArrayReadPubkey a'.data 0 = byteArrayReadPubkey S.acct.data 0
    rw [hPk 0 (by omega), readPubkey_eq_of_prefix64 (by omega) (by decide) hMeta.prefixUnch, hPre]
  have hTokOwnEq : a'.splOwner = S.acct.splOwner := by
    have hPre := serializeTx_slot_readPubkey c metas signers ix progId hB S.hLt S.hNd 32 (by omega)
    rw [hOr] at hPre
    change byteArrayReadPubkey a'.data 32 = byteArrayReadPubkey S.acct.data 32
    rw [hPk 32 (by omega), readPubkey_eq_of_prefix64 (by omega) (by decide) hMeta.prefixUnch, hPre]
  have hStateEq : a'.splState = S.acct.splState := by
    have hPre := serializeTx_slot_readU8 c metas signers ix progId hB S.hLt S.hNd 108 (by omega)
    rw [hOr] at hPre
    change byteArrayRead a'.data 108 = byteArrayRead S.acct.data 108
    rw [hB1 108 (by omega), show (UInt64.ofNat 108) = (108 : UInt64) from rfl, hMeta.stateUnch]
    exact hPre
  have hBalEq : SplTokBalance a' = newAmt := by
    change byteArrayReadU64 a'.data 64 = newAmt
    rw [hU64 64 (by omega), show (UInt64.ofNat 64) = (64 : UInt64) from rfl, hAmtPost]
  exact ⟨a', hC, hOwn, hSz, hMintEq, hTokOwnEq, hStateEq, hBalEq,
    ⟨hLayout.progValid, hOwn.trans hLayout.ownerEq, hSz.symm ▸ hLayout.sizeGe,
     fun hV1 => hSz.trans (hLayout.v1Exact hV1), hMintEq.trans hLayout.mintEq, hTokOwnEq,
     hStateEq.symm ▸ hLayout.stateOk⟩⟩

/-- Parametric preparation bundle for discharging ANY SPL Token v1 or Token-2022 `Transfer` (op 3)
    or `TransferChecked` (op 12) CPI (user-signed or PDA-signed) directly across `commitTx`. -/
structure UnifiedTokenCpiPrep (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (sPost : SvmState)
    (IsExtraDirty : Pubkey → Prop := fun _ => False) where
  kind : TokenProgramKind
  op : TokenTransferOp
  auth : TokenAuthMode
  hBounds : AgaveTxBounds c metas signers ix
  src : CpiWritableSlot c metas signers
  dst : CpiWritableSlot c metas signers
  hDistinct : src.key ≠ dst.key
  expectedMint : Pubkey
  amount : UInt64
  hSrcLayout : Tok22AccountLayout src.acct kind.progId expectedMint src.acct.splOwner
  hDstLayout : Tok22AccountLayout dst.acct kind.progId expectedMint dst.acct.splOwner
  hSrcActive : src.acct.splState = 1
  hDstActive : dst.acct.splState = 1
  hAuthValid : TokenAuthValid signers progId auth
  hDebitLe : amount.toNat ≤ src.acct.splAmount.toNat
  hCreditNoOv : dst.acct.splAmount.toNat + amount.toNat < 2 ^ 64
  hSrcMeta : TokenSlotMetaPreserved c metas signers ix progId sPost src.idx
  hDstMeta : TokenSlotMetaPreserved c metas signers ix progId sPost dst.idx
  hSrcBalPost : sPost.readU64 (AccountView.dataPtr src.ptr + 64) = src.acct.splAmount - amount
  hDstBalPost : sPost.readU64 (AccountView.dataPtr dst.ptr + 64) = dst.acct.splAmount + amount
  hOtherAgree : NonParticipantAgree c metas signers ix progId sPost src.key dst.key IsExtraDirty

/-- Post-`commitTx` readback predicate for a single token account slot. -/
def TokenSlotCommitPost (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (sPost : SvmState) (S : CpiWritableSlot c metas signers) (tokProg mint : Pubkey)
    (newBal : UInt64) (newBalNat : Nat) : Prop :=
  ∃ a', (commitTx c metas signers sPost).accts S.key = some a' ∧
    a'.owner = S.acct.owner ∧ a'.data.size = S.acct.data.size ∧
    a'.splMint = mint ∧ a'.splOwner = S.acct.splOwner ∧ a'.splState = 1 ∧
    SplTokBalance a' = newBal ∧ (SplTokBalance a').toNat = newBalNat ∧
    Tok22AccountLayout a' tokProg mint S.acct.splOwner

namespace UnifiedTokenCpiPrep
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
  {progId : Pubkey} {sPost : SvmState} {IsExtraDirty : Pubkey → Prop}
/-- Exact `commitTx` source readback: debit, mint/owner/state preservation, and unified layout. -/
theorem commitTx_src (P : UnifiedTokenCpiPrep c metas signers ix progId sPost IsExtraDirty) :
    TokenSlotCommitPost c metas signers sPost P.src P.kind.progId P.expectedMint
      (P.src.acct.splAmount - P.amount) (P.src.acct.splAmount.toNat - P.amount.toNat) := by
  obtain ⟨src', hC, hOwn, hSz, hM, hO, hSt, hBal, hLay⟩ :=
    commitTx_token_slot_readback P.hBounds P.src P.hSrcLayout P.hSrcMeta P.hSrcBalPost
  refine ⟨src', hC, hOwn, hSz, hM.trans P.hSrcLayout.mintEq, hO, hSt.trans P.hSrcActive, hBal, ?_, hLay⟩
  rw [hBal]
  exact u64_sub_toNat_noWrap P.hDebitLe
/-- Exact `commitTx` destination readback: credit, mint/owner/state preservation, and layout. -/
theorem commitTx_dst (P : UnifiedTokenCpiPrep c metas signers ix progId sPost IsExtraDirty) :
    TokenSlotCommitPost c metas signers sPost P.dst P.kind.progId P.expectedMint
      (P.dst.acct.splAmount + P.amount) (P.dst.acct.splAmount.toNat + P.amount.toNat) := by
  obtain ⟨dst', hC, hOwn, hSz, hM, hO, hSt, hBal, hLay⟩ :=
    commitTx_token_slot_readback P.hBounds P.dst P.hDstLayout P.hDstMeta P.hDstBalPost
  refine ⟨dst', hC, hOwn, hSz, hM.trans P.hDstLayout.mintEq, hO, hSt.trans P.hDstActive, hBal, ?_, hLay⟩
  rw [hBal]
  exact u64_add_toNat_noWrap P.hCreditNoOv
/-- Untouched non-participant accounts remain byte-for-byte identical across `commitTx`. -/
theorem commitTx_untouched (P : UnifiedTokenCpiPrep c metas signers ix progId sPost IsExtraDirty)
    {k : Pubkey} {a : ChainAcct}
    (hkS : k ≠ P.src.key) (hkD : k ≠ P.dst.key) (hkClean : ¬ IsExtraDirty k)
    (hGet : c.accts k = some a) : (commitTx c metas signers sPost).accts k = some a :=
  commitTx_acct_unchanged_of_mem_agree c metas signers ix progId sPost k a P.hBounds hGet
    (P.hOtherAgree k a hkS hkD hkClean hGet)
/-- **One-Shot Unified Transfer `commitTx` Discharge**: derives exact source debit, destination
    credit, `Nat` sum conservation, mint/owner/freeze-state preservation, unified layout, untouched
    non-participant framing, and authority validity. -/
theorem commitTx_post (P : UnifiedTokenCpiPrep c metas signers ix progId sPost IsExtraDirty) :
    TokenAuthValid signers progId P.auth ∧
    (∃ src' dst',
      (commitTx c metas signers sPost).accts P.src.key = some src' ∧
      (commitTx c metas signers sPost).accts P.dst.key = some dst' ∧
      SplTokBalance src' = P.src.acct.splAmount - P.amount ∧
      SplTokBalance dst' = P.dst.acct.splAmount + P.amount ∧
      (SplTokBalance src').toNat + (SplTokBalance dst').toNat =
        P.src.acct.splAmount.toNat + P.dst.acct.splAmount.toNat ∧
      src'.splMint = P.expectedMint ∧ dst'.splMint = P.expectedMint ∧
      src'.splOwner = P.src.acct.splOwner ∧ dst'.splOwner = P.dst.acct.splOwner ∧
      src'.splState = 1 ∧ dst'.splState = 1 ∧
      Tok22AccountLayout src' P.kind.progId P.expectedMint P.src.acct.splOwner ∧
      Tok22AccountLayout dst' P.kind.progId P.expectedMint P.dst.acct.splOwner) ∧
    (∀ k a, k ≠ P.src.key → k ≠ P.dst.key → ¬ IsExtraDirty k → c.accts k = some a →
      (commitTx c metas signers sPost).accts k = some a) := by
  obtain ⟨src', hCS, _, _, hMS, hOS, hStS, hBS, _, hLayS⟩ := P.commitTx_src
  obtain ⟨dst', hCD, _, _, hMD, hOD, hStD, hBD, _, hLayD⟩ := P.commitTx_dst
  exact ⟨P.hAuthValid,
    ⟨src', dst', hCS, hCD, hBS, hBD, transfer_conserves_sum P.hDebitLe P.hCreditNoOv hBS hBD,
      hMS, hMD, hOS, hOD, hStS, hStD, hLayS, hLayD⟩,
    fun k a h1 h2 h3 h4 => P.commitTx_untouched h1 h2 h3 h4⟩
end UnifiedTokenCpiPrep

/-- Self-transfer `commitTx` preservation: an untouched token account keeps its exact `ChainAcct`,
    balance, mint, owner, and freeze state. -/
theorem commitTx_self_transfer_ok
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {sPost : SvmState} {k : Pubkey} {acct : ChainAcct}
    (hB : AgaveTxBounds c metas signers ix) (hGet : c.accts k = some acct)
    (hAgree : ∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = k →
      SlotNonDup c metas signers j hj →
      ∀ x : UInt64, inSpanNat (SlotPtr c metas signers j + 40) (48 + acct.data.size) x →
        sPost.mem x = (serializeTx c metas signers ix progId).mem x) :
    ∃ acct', (commitTx c metas signers sPost).accts k = some acct' ∧
      acct' = acct ∧ SplTokBalance acct' = SplTokBalance acct ∧
      acct'.splMint = acct.splMint ∧ acct'.splOwner = acct.splOwner ∧ acct'.splState = acct.splState :=
  ⟨acct, commitTx_acct_unchanged_of_mem_agree c metas signers ix progId sPost k acct hB hGet hAgree,
    rfl, rfl, rfl, rfl, rfl⟩

/-! ### 3. Unified MintTo / Burn CPI Discharge (PDA-Signed & User-Signed Authority) -/

/-- Supported mint/burn CPI opcodes (`MintTo` = 7, `Burn` = 8). -/
inductive MintBurnOp where | mintTo | burn deriving DecidableEq, Repr
def MintBurnOp.opcode : MintBurnOp → UInt8 | .mintTo => 7 | .burn => 8

/-- Non-supply mint-account header and immutable-field preservation for slot `j`. -/
structure MintSlotMetaPreserved (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (sPost : SvmState) (j : Nat) : Prop
    extends SlotHeaderPreserved c metas signers ix progId sPost j where
  authUnch : ∀ i : Nat, i < 36 →
    sPost.mem (AccountView.dataPtr (SlotPtr c metas signers j) + UInt64.ofNat i) =
    (serializeTx c metas signers ix progId).mem
      (AccountView.dataPtr (SlotPtr c metas signers j) + UInt64.ofNat i)
  decUnch :
    sPost.mem (AccountView.dataPtr (SlotPtr c metas signers j) + 44) =
    (serializeTx c metas signers ix progId).mem (AccountView.dataPtr (SlotPtr c metas signers j) + 44)
  initUnch :
    sPost.mem (AccountView.dataPtr (SlotPtr c metas signers j) + 45) =
    (serializeTx c metas signers ix progId).mem (AccountView.dataPtr (SlotPtr c metas signers j) + 45)

private theorem commitTx_mint_slot_readback
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {sPost : SvmState} {tokProg : Pubkey} {decimals : UInt8}
    (hB : AgaveTxBounds c metas signers ix) (S : CpiWritableSlot c metas signers)
    (hLayout : Tok22MintLayout S.acct tokProg decimals)
    (hMeta : MintSlotMetaPreserved c metas signers ix progId sPost S.idx) {newSupply : UInt64}
    (hSupPost : sPost.readU64 (AccountView.dataPtr S.ptr + 36) = newSupply) :
    ∃ m', (commitTx c metas signers sPost).accts S.key = some m' ∧
      m'.owner = S.acct.owner ∧ m'.data.size = S.acct.data.size ∧
      splMintDecimals m' = decimals ∧ splMintInitialized m' = 1 ∧
      splMintSupply m' = newSupply ∧ Tok22MintLayout m' tokProg decimals := by
  have hSz82 : 82 ≤ S.acct.data.size := hLayout.sizeGe
  obtain ⟨m', hC, hOwn, hSz, _, hB1, _, _, hU64, _⟩ :=
    commitTx_writable_slot_read c metas signers ix progId sPost S.key S.acct
      hB S.hGet S.idx S.hLt rfl S.hNd S.hWrt hMeta.ownUnch hMeta.lenUnch
  have hOr : c.acctOrEmpty (metas[S.idx]'S.hLt).key = S.acct := by
    unfold Chain.acctOrEmpty
    rw [S.hGet]
  have hOrSz : (c.acctOrEmpty (metas[S.idx]'S.hLt).key).data.size = S.acct.data.size :=
    congrArg (fun x => x.data.size) hOr
  have hDecEq : splMintDecimals m' = decimals := by
    have hPre := serializeTx_slot_readU8 c metas signers ix progId hB S.hLt S.hNd 44 (by omega)
    rw [hOr] at hPre
    change byteArrayRead m'.data 44 = decimals
    rw [hB1 44 (by omega), show (UInt64.ofNat 44) = (44 : UInt64) from rfl, hMeta.decUnch]
    exact hPre.trans hLayout.decEq
  have hInitEq : splMintInitialized m' = 1 := by
    have hPre := serializeTx_slot_readU8 c metas signers ix progId hB S.hLt S.hNd 45 (by omega)
    rw [hOr] at hPre
    change byteArrayRead m'.data 45 = 1
    rw [hB1 45 (by omega), show (UInt64.ofNat 45) = (45 : UInt64) from rfl, hMeta.initUnch]
    exact hPre.trans hLayout.initEq
  have hSupEq : splMintSupply m' = newSupply := by
    change byteArrayReadU64 m'.data 36 = newSupply
    rw [hU64 36 (by omega), show (UInt64.ofNat 36) = (36 : UInt64) from rfl, hSupPost]
  exact ⟨m', hC, hOwn, hSz, hDecEq, hInitEq, hSupEq,
    ⟨hLayout.progValid, hOwn.trans hLayout.ownerEq, hSz.symm ▸ hLayout.sizeGe,
     fun hV1 => hSz.trans (hLayout.v1Exact hV1), hDecEq, hInitEq⟩⟩

/-- Parametric preparation bundle for discharging ANY SPL Token v1 or Token-2022 `MintTo` (op 7)
    or `Burn` (op 8) CPI (PDA-signed or user-signed authority) directly across `commitTx`. -/
structure UnifiedMintBurnPrep (op : MintBurnOp) (c : Chain) (metas : List TxAccMeta)
    (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey) (sPost : SvmState)
    (IsExtraDirty : Pubkey → Prop := fun _ => False) where
  kind : TokenProgramKind
  auth : TokenAuthMode
  hBounds : AgaveTxBounds c metas signers ix
  mint : CpiWritableSlot c metas signers
  tok : CpiWritableSlot c metas signers
  hDistinct : mint.key ≠ tok.key
  decimals : UInt8
  amount : UInt64
  hMintLayout : Tok22MintLayout mint.acct kind.progId decimals
  hTokLayout : Tok22AccountLayout tok.acct kind.progId mint.key tok.acct.splOwner
  hTokActive : tok.acct.splState = 1
  hAuthValid : TokenAuthValid signers progId auth
  hArithOk : match op with
    | .mintTo =>
        (splMintSupply mint.acct).toNat + amount.toNat < 2 ^ 64 ∧
        tok.acct.splAmount.toNat + amount.toNat < 2 ^ 64
    | .burn =>
        amount.toNat ≤ (splMintSupply mint.acct).toNat ∧ amount.toNat ≤ tok.acct.splAmount.toNat
  hMintMeta : MintSlotMetaPreserved c metas signers ix progId sPost mint.idx
  hTokMeta : TokenSlotMetaPreserved c metas signers ix progId sPost tok.idx
  hSupPost : sPost.readU64 (AccountView.dataPtr mint.ptr + 36) =
    match op with | .mintTo => splMintSupply mint.acct + amount | .burn => splMintSupply mint.acct - amount
  hBalPost : sPost.readU64 (AccountView.dataPtr tok.ptr + 64) =
    match op with | .mintTo => tok.acct.splAmount + amount | .burn => tok.acct.splAmount - amount
  hOtherAgree : NonParticipantAgree c metas signers ix progId sPost mint.key tok.key IsExtraDirty

/-- Post-`commitTx` readback predicate for a `MintTo` or `Burn` CPI with supply cap `cap`. -/
def MintBurnCommitPost {op : MintBurnOp} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {sPost : SvmState}
    {IsExtraDirty : Pubkey → Prop}
    (P : UnifiedMintBurnPrep op c metas signers ix progId sPost IsExtraDirty)
    (newSup newBal : UInt64) (newSupNat newBalNat cap : Nat) : Prop :=
  TokenAuthValid signers progId P.auth ∧
  (∃ m' t',
    (commitTx c metas signers sPost).accts P.mint.key = some m' ∧
    (commitTx c metas signers sPost).accts P.tok.key = some t' ∧
    splMintSupply m' = newSup ∧ SplTokBalance t' = newBal ∧
    (splMintSupply m').toNat = newSupNat ∧ (SplTokBalance t').toNat = newBalNat ∧
    (splMintSupply m').toNat ≤ cap ∧ Tok22MintLayout m' P.kind.progId P.decimals ∧
    Tok22AccountLayout t' P.kind.progId P.mint.key P.tok.acct.splOwner ∧ t'.splState = 1 ∧
    (P.tok.acct.splAmount.toNat ≤ (splMintSupply P.mint.acct).toNat →
      (SplTokBalance t').toNat ≤ (splMintSupply m').toNat ∧
      (splMintSupply m').toNat - (SplTokBalance t').toNat =
        (splMintSupply P.mint.acct).toNat - P.tok.acct.splAmount.toNat)) ∧
  (∀ k a, k ≠ P.mint.key → k ≠ P.tok.key → ¬ IsExtraDirty k → c.accts k = some a →
    (commitTx c metas signers sPost).accts k = some a)

namespace UnifiedMintBurnPrep
variable {op : MintBurnOp} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {progId : Pubkey} {sPost : SvmState} {IsExtraDirty : Pubkey → Prop}
/-- Untouched non-participant accounts remain byte-for-byte identical across `commitTx`. -/
theorem commitTx_untouched (P : UnifiedMintBurnPrep op c metas signers ix progId sPost IsExtraDirty)
    {k : Pubkey} {a : ChainAcct}
    (hkM : k ≠ P.mint.key) (hkT : k ≠ P.tok.key) (hkClean : ¬ IsExtraDirty k)
    (hGet : c.accts k = some a) : (commitTx c metas signers sPost).accts k = some a :=
  commitTx_acct_unchanged_of_mem_agree c metas signers ix progId sPost k a P.hBounds hGet
    (P.hOtherAgree k a hkM hkT hkClean hGet)
/-- **One-Shot `MintTo` `commitTx` Discharge**: exact supply delta, recipient balance delta,
    cap invariant (`totalMinted <= cap`), supply-vs-balance gap invariance, and framing. -/
theorem commitTx_mintTo
    (P : UnifiedMintBurnPrep .mintTo c metas signers ix progId sPost IsExtraDirty)
    (cap : Nat) (hCap : (splMintSupply P.mint.acct).toNat + P.amount.toNat ≤ cap) :
    MintBurnCommitPost P (splMintSupply P.mint.acct + P.amount) (P.tok.acct.splAmount + P.amount)
      ((splMintSupply P.mint.acct).toNat + P.amount.toNat)
      (P.tok.acct.splAmount.toNat + P.amount.toNat) cap := by
  obtain ⟨m', hCM, _, _, _, _, hSupEq, hMLay⟩ :=
    commitTx_mint_slot_readback P.hBounds P.mint P.hMintLayout P.hMintMeta P.hSupPost
  obtain ⟨t', hCT, _, _, _, _, hStEq, hBalEq, hTLay⟩ :=
    commitTx_token_slot_readback P.hBounds P.tok P.hTokLayout P.hTokMeta P.hBalPost
  obtain ⟨hSNat, hBNat, hGap⟩ := mintTo_adds_supply_and_bal P.hArithOk.1 P.hArithOk.2 hSupEq hBalEq
  exact ⟨P.hAuthValid,
    ⟨m', t', hCM, hCT, hSupEq, hBalEq, hSNat, hBNat, by omega, hMLay, hTLay,
      hStEq.trans P.hTokActive, hGap⟩,
    fun k a h1 h2 h3 h4 => P.commitTx_untouched h1 h2 h3 h4⟩
/-- **One-Shot `Burn` `commitTx` Discharge**: exact supply delta, holder balance delta,
    cap invariant (`totalMinted <= cap`), supply-vs-balance gap invariance, and framing. -/
theorem commitTx_burn
    (P : UnifiedMintBurnPrep .burn c metas signers ix progId sPost IsExtraDirty)
    (cap : Nat) (hCap : (splMintSupply P.mint.acct).toNat ≤ cap) :
    MintBurnCommitPost P (splMintSupply P.mint.acct - P.amount) (P.tok.acct.splAmount - P.amount)
      ((splMintSupply P.mint.acct).toNat - P.amount.toNat)
      (P.tok.acct.splAmount.toNat - P.amount.toNat) cap := by
  obtain ⟨m', hCM, _, _, _, _, hSupEq, hMLay⟩ :=
    commitTx_mint_slot_readback P.hBounds P.mint P.hMintLayout P.hMintMeta P.hSupPost
  obtain ⟨t', hCT, _, _, _, _, hStEq, hBalEq, hTLay⟩ :=
    commitTx_token_slot_readback P.hBounds P.tok P.hTokLayout P.hTokMeta P.hBalPost
  obtain ⟨hSNat, hBNat, hGap⟩ := burn_subs_supply_and_bal P.hArithOk.1 P.hArithOk.2 hSupEq hBalEq
  exact ⟨P.hAuthValid,
    ⟨m', t', hCM, hCT, hSupEq, hBalEq, hSNat, hBNat, by omega, hMLay, hTLay,
      hStEq.trans P.hTokActive, hGap⟩,
    fun k a h1 h2 h3 h4 => P.commitTx_untouched h1 h2 h3 h4⟩
/-- Unified supply-cap invariant across both `MintTo` and `Burn`. -/
theorem commitTx_cap_preserved
    (P : UnifiedMintBurnPrep op c metas signers ix progId sPost IsExtraDirty) (cap : Nat)
    (hCap : match op with
      | .mintTo => (splMintSupply P.mint.acct).toNat + P.amount.toNat ≤ cap
      | .burn => (splMintSupply P.mint.acct).toNat ≤ cap) :
    ∃ m', (commitTx c metas signers sPost).accts P.mint.key = some m' ∧
      (splMintSupply m').toNat ≤ cap := by
  cases op with
  | mintTo =>
    obtain ⟨_, ⟨m', _, hCM, _, _, _, _, _, hLe, _⟩, _⟩ := P.commitTx_mintTo cap hCap
    exact ⟨m', hCM, hLe⟩
  | burn =>
    obtain ⟨_, ⟨m', _, hCM, _, _, _, _, _, hLe, _⟩, _⟩ := P.commitTx_burn cap hCap
    exact ⟨m', hCM, hLe⟩
end UnifiedMintBurnPrep

/-! ### 4. Positive + Negative Kernel Sanity Lemmas -/

private def sampleTokenBytes (sz : Nat) (stateByte : UInt8) : ByteArray :=
  ByteArray.mk ((Array.replicate sz 0).set! 108 stateByte)
private def sampleTokenAcct (owner : Pubkey) (sz : Nat) (stateByte : UInt8) : ChainAcct :=
  { key := Pubkey.zero, owner := owner, lamports := 2039280, data := sampleTokenBytes sz stateByte }
private theorem sampleTokenBytes_size (sz : Nat) (st : UInt8) : (sampleTokenBytes sz st).size = sz := by
  simp [sampleTokenBytes, ByteArray.size, Array.set!]
private theorem sampleTokenBytes_read (sz : Nat) (st : UInt8) (hSz : 165 ≤ sz) (k : Nat) (hk : k < 165) :
    byteArrayRead (sampleTokenBytes sz st) k = if k = 108 then st else 0 := by
  have hkSz : k < sz := Nat.lt_of_lt_of_le hk hSz
  have hSize2 : (sampleTokenBytes sz st).size = sz := sampleTokenBytes_size sz st
  unfold byteArrayRead
  rw [dite_eq_left (by omega)]
  change ((Array.replicate sz (0 : UInt8)).setIfInBounds 108 st)[k]'(by simp [hkSz]) = _
  rw [Array.getElem_setIfInBounds]
  · by_cases h1 : k = 108
    · subst h1
      simp
    · simp only [h1, Ne.symm h1, ↓reduceIte]
      exact Array.getElem_replicate _
  · simp [hkSz]
private theorem sampleTokenBytes_fields (sz : Nat) (st : UInt8) (hSz : 165 ≤ sz) :
    byteArrayReadPubkey (sampleTokenBytes sz st) 0 = Pubkey.zero ∧
    byteArrayReadPubkey (sampleTokenBytes sz st) 32 = Pubkey.zero ∧
    byteArrayReadU64 (sampleTokenBytes sz st) 64 = 0 ∧
    byteArrayRead (sampleTokenBytes sz st) 108 = st := by
  have hB0 (i : Nat) (hi : i < 165) (h1 : i ≠ 108) : byteArrayRead (sampleTokenBytes sz st) i = 0 := by
    rw [sampleTokenBytes_read sz st hSz i hi]
    simp [h1]
  have hZ64 (off : Nat) (hOff : off + 8 ≤ 108) : byteArrayReadU64 (sampleTokenBytes sz st) off = 0 := by
    unfold byteArrayReadU64 byteArrayReadU32
    rw [hB0 off (by omega) (by omega), hB0 (off + 1) (by omega) (by omega),
      hB0 (off + 2) (by omega) (by omega), hB0 (off + 3) (by omega) (by omega),
      hB0 (off + 4) (by omega) (by omega), hB0 (off + 5) (by omega) (by omega),
      hB0 (off + 6) (by omega) (by omega), hB0 (off + 7) (by omega) (by omega)]
    rfl
  have hPk (off : Nat) (hOff : off + 32 ≤ 108) :
      byteArrayReadPubkey (sampleTokenBytes sz st) off = Pubkey.zero := by
    unfold byteArrayReadPubkey Pubkey.zero
    rw [hZ64 off (by omega), hZ64 (off + 8) (by omega), hZ64 (off + 16) (by omega), hZ64 (off + 24) (by omega)]
  refine ⟨hPk 0 (by decide), hPk 32 (by decide), hZ64 64 (by decide), ?_⟩
  rw [sampleTokenBytes_read sz st hSz 108 (by decide)]
  rfl

/-- Positive sanity: 165B SPL Token v1 account satisfies `Tok22AccountLayout`. -/
theorem sanity_splV1_tok22_layout_agree :
    let a := sampleTokenAcct splTokenProgId 165 1
    Tok22AccountLayout a splTokenProgId Pubkey.zero Pubkey.zero ∧ SplTokBalance a = 0 ∧ a.splState = 1 := by
  obtain ⟨hM, hO, hB, hSt⟩ := sampleTokenBytes_fields 165 1 (by decide)
  have hSz := sampleTokenBytes_size 165 1
  exact ⟨⟨Or.inl rfl, rfl, by simp [sampleTokenAcct, hSz], fun _ => hSz, hM, hO, Or.inl hSt⟩, hB, hSt⟩
/-- Positive sanity: extended 180B Token-2022 account shares the exact same `Tok22AccountLayout`. -/
theorem sanity_token2022_extended_layout_agree :
    let a := sampleTokenAcct splToken2022ProgId 180 1
    Tok22AccountLayout a splToken2022ProgId Pubkey.zero Pubkey.zero ∧ SplTokBalance a = 0 ∧ a.splState = 1 := by
  obtain ⟨hM, hO, hB, hSt⟩ := sampleTokenBytes_fields 180 1 (by decide)
  have hSz := sampleTokenBytes_size 180 1
  exact ⟨⟨Or.inr rfl, rfl, by simp [sampleTokenAcct, hSz],
    fun h => absurd h.symm tokenProgram_v1_ne_2022, hM, hO, Or.inl hSt⟩, hB, hSt⟩
/-- Positive sanity: concrete transfer conservation (`1000 -> 700`, `250 -> 550`, sum `1250`). -/
theorem sanity_transfer_conservation_concrete :
    ((1000 : UInt64) - 300).toNat + ((250 : UInt64) + 300).toNat = (1000 : UInt64).toNat + (250 : UInt64).toNat ∧
    (1000 : UInt64) - 300 = 700 ∧ (250 : UInt64) + 300 = 550 :=
  ⟨transfer_conserves_sum (by decide) (by decide) rfl rfl, by decide, by decide⟩
/-- Positive sanity: concrete `MintTo(400)` followed by `Burn(150)` with cap `1000`. -/
theorem sanity_mintTo_burn_roundtrip_concrete :
    ((500 : UInt64) + 400).toNat ≤ 1000 ∧ (((500 : UInt64) + 400) - 150).toNat = 750 ∧
    (((100 : UInt64) + 400) - 150).toNat = 350 ∧
    (((500 : UInt64) + 400) - 150).toNat - (((100 : UInt64) + 400) - 150).toNat =
      (500 : UInt64).toNat - (100 : UInt64).toNat := by
  have hM := mintTo_adds_supply_and_bal (sup := 500) (bal := 100) (amt := 400) (by decide) (by decide) rfl rfl
  have hB := burn_subs_supply_and_bal (sup := (500 : UInt64) + 400) (bal := (100 : UInt64) + 400)
    (amt := 150) (by decide) (by decide) rfl rfl
  exact ⟨by decide, by decide, by decide, by omega⟩
/-- Positive sanity: all four token CPI opcodes (`3, 12, 7, 8`) are pairwise distinct. -/
theorem sanity_opcodes_distinct :
    TokenTransferOp.transfer3.opcode ≠ TokenTransferOp.transferChecked12.opcode ∧
    TokenTransferOp.transfer3.opcode ≠ MintBurnOp.mintTo.opcode ∧
    TokenTransferOp.transfer3.opcode ≠ MintBurnOp.burn.opcode ∧
    TokenTransferOp.transferChecked12.opcode ≠ MintBurnOp.mintTo.opcode ∧
    TokenTransferOp.transferChecked12.opcode ≠ MintBurnOp.burn.opcode ∧
    MintBurnOp.mintTo.opcode ≠ MintBurnOp.burn.opcode := by decide
/-- Negative sanity: oversized 180B account owned by SPL Token v1 is rejected. -/
theorem sanity_reject_v1_oversized :
    ¬ Tok22AccountLayout (sampleTokenAcct splTokenProgId 180 1) splTokenProgId Pubkey.zero Pubkey.zero := by
  intro h
  have h165 := h.v1Exact rfl
  have h180 : (sampleTokenAcct splTokenProgId 180 1).data.size = 180 := sampleTokenBytes_size 180 1
  omega
/-- Negative sanity: System-Program-owned account is rejected by `Tok22AccountLayout`. -/
theorem sanity_reject_wrong_program :
    ¬ Tok22AccountLayout (sampleTokenAcct Pubkey.zero 165 1) Pubkey.zero Pubkey.zero Pubkey.zero := by
  intro h
  rcases h.progValid with h1 | h2
  · exact absurd h1 (by decide)
  · exact absurd h2 (by decide)
/-- Negative sanity: uninitialized token account (`state = 0`) is rejected. -/
theorem sanity_reject_uninitialized_state :
    ¬ Tok22AccountLayout (sampleTokenAcct splToken2022ProgId 165 0) splToken2022ProgId Pubkey.zero Pubkey.zero := by
  intro h
  have h0 : (sampleTokenAcct splToken2022ProgId 165 0).splState = 0 := (sampleTokenBytes_fields 165 0 (by decide)).2.2.2
  rcases h.stateOk with h1 | h2
  · exact absurd (h0.symm.trans h1) (by decide)
  · exact absurd (h0.symm.trans h2) (by decide)
/-- Negative sanity: `MintTo` overflowing `UInt64` supply fails the no-overflow guard. -/
theorem sanity_reject_mint_overflow :
    ¬ ((18446744073709551615 : UInt64).toNat + (1 : UInt64).toNat < 2 ^ 64) := by decide

end LeanSVM.Verify.TokenTransferAuto
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.TokenTransferAuto."
