/-
  LeanSVM.Verify.SlotFrameAuto
  Generic `TxSlotBundle` state/token slot combinators, stack+footprint execution frames
  (`ExecFrame`), constructive `getClockSlot_succeeds`, and `inAccMem`/`Avoids` sub-span algebra
  for `lean-svm` Solana programs:
    1. Generic `TxSlotBundle` slot helpers (arbitrary arity `n : Nat`): `StateSlot`,
       `StateSlot.readPre`, `StateSlot.keep`, `StateSlot.keep_many`, `readCpi`, `keyAt`,
       `linkKey`, `writes_join`, `writes_mono`, `slotPrefix`, `callerFlags`,
       `present_of_data_size_pos`, `token_slot_present`, and `StandardSplTransfer`.
    2. `ExecFrame t z W`: compact execution-frame invariant bundling `stackSp` monotonicity,
       metadata preservation (`slot`, `cpiHandler`, `callerProgramId`, `callerSlotPrivileges`,
       `cpiBaselineMem`, `linkedCalleeProgs`), and memory preservation outside stack + `W`,
       with `.refl`, `.mono`, `.trans`, `.toMemStackOr`, `.w64`/`.w32`/`.w16`/`.w8`, and
       `.rd64`/`.rd32`/`.rd16`/`.rd8`/`.rdPk`/`.readStruct` combinators.
    3. Constructive `getClockSlot_succeeds` and `seq_getClockSlot` for `LeanSVM.getClockSlot`
       under `StackRoom s 41` and 8-byte stack alignment.
    4. `inAccMem` & `CpiBufAuto.Avoids` sub-span algebra (`inSpan_sub_base`, `av_false`,
       `av_mono`, `av_or`, `av_same_sub`, `av_disj_sub`, `av_disj_sub_symm`, `av_sub_acc`,
       `inAccMem_byte0`, `inAccMem_sub`, `avoid_byte0`).

  Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only).
  Clean default-budget kernel proofs with zero warnings.
-/
import LeanSVM.Verify.AgaveAuto
import LeanSVM.Verify.ConstructiveChainAuto
import LeanSVM.Verify.SplTokenSpecs
import LeanSVM.Verify.TxForward
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace LeanSVM.Verify.SlotFrameAuto

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.WireAuto.CpiBufAuto

/-! ### 1. Generic `TxSlotBundle` State-Slot & Token-Slot Combinators -/

section SlotBundle

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {pid : Pubkey} {n : Nat} {hCpi : VerifyCpiHandler}

/-- A writable, present, non-wrapping state account slot in a `TxSlotBundle` of arbitrary
    arity `n`. -/
structure StateSlot (b : TxSlotBundle c metas signers ix pid n) (i : Fin n) (sz : UInt64) :
    Prop where
  present : c.accts (b.key i) = some (b.acct i)
  fits : sz.toNat ≤ (b.acct i).data.size
  span : SpanValid (b.dataPtr i.val) sz
  writable : metaIsWritable metas (b.key i) = true

/-- Pre-state typed struct readback from the chain account bytes into serialized memory. -/
theorem StateSlot.readPre {α : Type} (codec : TypedStructCodec α)
    {b : TxSlotBundle c metas signers ix pid n} {i : Fin n}
    (slot : StateSlot b i codec.size) (nd : b.nonDup i = true) :
    codec.readBytes (b.acct i).data = codec.read b.sPre (b.dataPtr i.val) :=
  codec.readBytes_eq slot.span fun j hj =>
    ((ConstructiveChainAuto.slotFacts b i.isLt nd).data j
      (Nat.lt_of_lt_of_le hj slot.fits)).symm

/-- A state slot `i` is preserved across any `MemStackOr` step whose dirty list excludes `i`. -/
theorem StateSlot.keep_many {α : Type} (codec : TypedStructCodec α)
    {b : TxSlotBundle c metas signers ix pid n} {i : Fin n} {dirty : List (Fin n)}
    (slot : StateSlot b i codec.size) (nd : b.nonDup i = true)
    {s t : SvmState} (hf : MemStackOr s t (TxCommitFrame.dirtyData b dirty))
    (hclean : i ∉ dirty) :
    codec.read t (b.dataPtr i.val) = codec.read s (b.dataPtr i.val) :=
  codec.read_local slot.span (AgaveAuto.cleanSlot_unchanged hf
    (FrameAuto.slot_data_span nd (Nat.le_trans slot.fits (Nat.le_add_right _ _))) nd hclean)

/-- Single-dirty-slot specialization of `StateSlot.keep_many`. -/
theorem StateSlot.keep {α : Type} (codec : TypedStructCodec α)
    {b : TxSlotBundle c metas signers ix pid n} {i j : Fin n}
    (slot : StateSlot b i codec.size) (nd : b.nonDup i = true)
    {s t : SvmState} (hf : MemStackOr s t (TxCommitFrame.dirtyData b [j]))
    (hne : i ≠ j) :
    codec.read t (b.dataPtr i.val) = codec.read s (b.dataPtr i.val) :=
  slot.keep_many codec nd hf (by simpa using hne)

/-- Any memory-only reader is invariant under swapping `cpiHandler` in `b.sPreCpi`. -/
theorem readCpi {α : Type} (read : SvmState → Ptr → α)
    (b : TxSlotBundle c metas signers ix pid n) (p : Ptr)
    (same : ∀ (s : SvmState) h p, read { s with cpiHandler := h } p = read s p := by
      intros
      rfl) :
    read (b.sPreCpi hCpi) p = read b.sPre p :=
  same b.sPre hCpi p

/-- Reading `AccountView.keyPtr` at non-duplicate slot `i` of `b.sPreCpi` yields `b.key i`. -/
theorem keyAt (b : TxSlotBundle c metas signers ix pid n) (i : Fin n) (nd : b.nonDup i = true) :
    readPubkey (b.sPreCpi hCpi) (AccountView.keyPtr (b.slotPtr i.val)) = b.key i :=
  (b.sPreCpi_readPubkey hCpi _).trans (b.lift_read_keyPtr nd)

/-- Linking a pubkey field read from slot `j` to the key of non-duplicate slot `i`. -/
theorem linkKey {α : Type} (read : SvmState → Ptr → α) (fld : α → Pubkey)
    {b : TxSlotBundle c metas signers ix pid n} {i j : Fin n} (nd : b.nonDup i = true)
    (eq : readPubkey (b.sPreCpi hCpi) (AccountView.keyPtr (b.slotPtr i.val)) =
      fld (read (b.sPreCpi hCpi) (b.dataPtr j.val)))
    (same : ∀ (s : SvmState) h p, read { s with cpiHandler := h } p = read s p := by
      intros
      rfl) :
    fld (read b.sPre (b.dataPtr j.val)) = b.key i :=
  (congrArg fld (readCpi read b (b.dataPtr j.val) same)).symm.trans (eq.symm.trans (keyAt b i nd))

/-- Weakening a `MemStackOr` dirty-slot list to any superset list. -/
theorem writes_mono {b : TxSlotBundle c metas signers ix pid n} {s t : SvmState}
    {xs ys : List (Fin n)} (hsub : ∀ i ∈ xs, i ∈ ys)
    (h : MemStackOr s t (TxCommitFrame.dirtyData b xs)) :
    MemStackOr s t (TxCommitFrame.dirtyData b ys) :=
  h.weaken fun _ ⟨i, hi, hn, hx⟩ =>
    ⟨i, List.map_subset (f := Fin.val) hsub hi, hn, hx⟩

/-- Composing two `MemStackOr` steps unions their dirty-slot lists via `++`. -/
theorem writes_join {b : TxSlotBundle c metas signers ix pid n} {s t u : SvmState}
    {xs ys : List (Fin n)} (h : MemStackOr s t (TxCommitFrame.dirtyData b xs))
    (g : MemStackOr t u (TxCommitFrame.dirtyData b ys)) :
    MemStackOr s u (TxCommitFrame.dirtyData b (xs ++ ys)) :=
  (writes_mono (fun _ => List.mem_append_left _) h).trans_same
    (writes_mono (fun _ => List.mem_append_right _) g)

/-- Any prefix of width `≤ 88 + maxPermittedDataIncrease` on a non-duplicate slot lies
    `WithinSlot b i`. -/
theorem slotPrefix {b : TxSlotBundle c metas signers ix pid n} {i : Fin n} {w : UInt64}
    (_nd : b.nonDup i = true)
    (fits : w.toNat ≤ 88 + ABI.maxPermittedDataIncrease.toNat) :
    FrameAuto.WithinSlot b i (b.slotPtr i.val) w :=
  FrameAuto.slot_base_span (by
    unfold FrameAuto.slotSize
    omega)

/-- Equivalence between `accCallerSigner`/`accCallerWritable` and transaction metadata flags
    at any non-duplicate slot `i`. -/
theorem callerFlags (b : TxSlotBundle c metas signers ix pid n) (i : Fin n)
    (nd : b.nonDup i = true) {s : SvmState}
    (priv : s.callerSlotPrivileges = b.sPre.callerSlotPrivileges) :
    (accCallerSigner s (b.slotPtr i.val) = true ↔ b.key i ∈ signers) ∧
    (accCallerWritable s (b.slotPtr i.val) = true ↔ metaIsWritable metas (b.key i) = true) :=
  ⟨accCallerSigner_iff_mem_signers c metas signers ix pid b.hB priv
      (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i nd),
    accCallerWritable_iff_metaIsWritable c metas signers ix pid b.hB priv
      (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i nd)⟩

/-- A positive data length rules out the empty-account fallback at key `k`. -/
theorem present_of_data_size_pos {c : Chain} {k : Pubkey}
    (pos : 0 < (c.acctOrEmpty k).data.size) :
    c.accts k = some (c.acctOrEmpty k) := by
  cases old : c.accts k with
  | none => simp [Chain.acctOrEmpty, old] at pos
  | some a => simp [Chain.acctOrEmpty, old]

/-- Any 165-byte SPL Token account slot is present in `c.accts`. -/
theorem token_slot_present {b : TxSlotBundle c metas signers ix pid n} {i : Fin n}
    (h : (b.acct i).data.size = 165) :
    c.accts (b.key i) = some (b.acct i) :=
  present_of_data_size_pos (show 0 < (b.acct i).data.size from h ▸ by decide)

/-- Generic SPL Token v1 transfer precondition bundle on a `TxSlotBundle` of arbitrary arity,
    including mint linkage, writable flags, non-duplication, and strict source/destination/mint
    distinctness (excluding self-transfers and duplicate-index aliasing). -/
structure StandardSplTransfer (b : TxSlotBundle c metas signers ix pid n)
    (src dst mint : Fin n) : Prop where
  source : (b.acct src).isInitSplTokenV1
  destination : (b.acct dst).isInitSplTokenV1
  srcMint : (b.acct src).splMint = b.key mint
  dstMint : (b.acct dst).splMint = b.key mint
  srcWritable : metaIsWritable metas (b.key src) = true
  dstWritable : metaIsWritable metas (b.key dst) = true
  srcNonDup : b.nonDup src = true
  dstNonDup : b.nonDup dst = true
  mintNonDup : b.nonDup mint = true
  srcNeDst : src ≠ dst
  srcNeMint : src ≠ mint
  dstNeMint : dst ≠ mint
  srcKeyNeDst : b.key src ≠ b.key dst
  srcKeyNeMint : b.key src ≠ b.key mint
  dstKeyNeMint : b.key dst ≠ b.key mint
  noDelegate : (b.acct src).splDelegateOpt = 0
  nonNative : (b.acct src).splIsNative = 0
  mintSize : 82 ≤ (b.acct mint).data.size

end SlotBundle

/-! ### 2. Generic Stack + Write-Footprint Execution Frame (`ExecFrame`) -/

/-- Compact execution-frame invariant from pre-state `t` to post-state `z`:
    `stackSp` does not grow, all non-memory/non-stack/non-log runtime metadata and sysvar fields
    are preserved (`slot`, clock/rent sysvars, return data, `txDataAllocated`, `cpiHandler`,
    `callerProgramId`, `callerSlotPrivileges`, `cpiBaselineMem`, `cpiBaselineSlots`,
    `linkedCalleeProgs`, `cpiReturnDataHandler`, `cpiTrace`, `secp256k1RecoverHandler`), and every
    memory byte at or above `STACK_MEM_HI` outside `W` is unchanged. -/
structure ExecFrame (t z : SvmState) (W : Ptr → Prop) : Prop where
  spLe : z.stackSp.toNat ≤ t.stackSp.toNat
  slotEq : z.slot = t.slot
  epochStartEq : z.epochStartTimestamp = t.epochStartTimestamp
  epochEq : z.epoch = t.epoch
  leaderEpochEq : z.leaderScheduleEpoch = t.leaderScheduleEpoch
  unixTsEq : z.unixTimestamp = t.unixTimestamp
  rentEq : z.rent = t.rent
  retDataEq : z.returnData = t.returnData
  retProgEq : z.returnDataProgramId = t.returnDataProgramId
  txAllocEq : z.txDataAllocated = t.txDataAllocated
  cpiEq : z.cpiHandler = t.cpiHandler
  progEq : z.callerProgramId = t.callerProgramId
  privEq : z.callerSlotPrivileges = t.callerSlotPrivileges
  baseEq : z.cpiBaselineMem = t.cpiBaselineMem
  baseSlotsEq : z.cpiBaselineSlots = t.cpiBaselineSlots
  linkEq : z.linkedCalleeProgs = t.linkedCalleeProgs
  cpiRetEq : z.cpiReturnDataHandler = t.cpiReturnDataHandler
  cpiTraceEq : z.cpiTrace = t.cpiTrace
  secpEq : z.secp256k1RecoverHandler = t.secp256k1RecoverHandler
  memEq : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → ¬ W x → z.mem x = t.mem x

/-- Reflexivity of `ExecFrame`. -/
theorem ExecFrame.refl (s : SvmState) (W : Ptr → Prop) : ExecFrame s s W :=
  ⟨Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, fun _ _ _ => rfl⟩

/-- Footprint monotonicity of `ExecFrame`. -/
theorem ExecFrame.mono {t z : SvmState} {W V : Ptr → Prop}
    (h : ExecFrame t z W) (sub : ∀ x, W x → V x) : ExecFrame t z V :=
  ⟨h.spLe, h.slotEq, h.epochStartEq, h.epochEq, h.leaderEpochEq, h.unixTsEq, h.rentEq,
    h.retDataEq, h.retProgEq, h.txAllocEq, h.cpiEq, h.progEq, h.privEq, h.baseEq, h.baseSlotsEq,
    h.linkEq, h.cpiRetEq, h.cpiTraceEq, h.secpEq,
    fun x hx hnv => h.memEq x hx (fun hw => hnv (sub x hw))⟩

/-- Transitivity of `ExecFrame` under a shared footprint `W`. -/
theorem ExecFrame.trans {t z u : SvmState} {W : Ptr → Prop}
    (a : ExecFrame t z W) (b : ExecFrame z u W) : ExecFrame t u W :=
  ⟨Nat.le_trans b.spLe a.spLe, b.slotEq.trans a.slotEq, b.epochStartEq.trans a.epochStartEq,
    b.epochEq.trans a.epochEq, b.leaderEpochEq.trans a.leaderEpochEq,
    b.unixTsEq.trans a.unixTsEq, b.rentEq.trans a.rentEq, b.retDataEq.trans a.retDataEq,
    b.retProgEq.trans a.retProgEq, b.txAllocEq.trans a.txAllocEq, b.cpiEq.trans a.cpiEq,
    b.progEq.trans a.progEq, b.privEq.trans a.privEq, b.baseEq.trans a.baseEq,
    b.baseSlotsEq.trans a.baseSlotsEq, b.linkEq.trans a.linkEq, b.cpiRetEq.trans a.cpiRetEq,
    b.cpiTraceEq.trans a.cpiTraceEq, b.secpEq.trans a.secpEq,
    fun x hx hnw => (b.memEq x hx hnw).trans (a.memEq x hx hnw)⟩

/-- Transitivity of `ExecFrame` unioning footprints `W₁` and `W₂`. -/
theorem ExecFrame.trans_or {t z u : SvmState} {W₁ W₂ : Ptr → Prop}
    (a : ExecFrame t z W₁) (b : ExecFrame z u W₂) :
    ExecFrame t u (fun x => W₁ x ∨ W₂ x) :=
  (a.mono (fun _ h => Or.inl h)).trans (b.mono (fun _ h => Or.inr h))

/-- Every `ExecFrame t z W` implies `MemStackOr t z W`. -/
theorem ExecFrame.toMemStackOr {t z : SvmState} {W : Ptr → Prop}
    (h : ExecFrame t z W) : MemStackOr t z W := by
  intro x hx
  have hGe : STACK_MEM_HI.toNat ≤ x.toNat :=
    Nat.le_of_not_gt (fun hlt => hx (Or.inl hlt))
  have hnw : ¬ W x := fun hw => hx (Or.inr hw)
  exact h.memEq x hGe hnw

/-- Extending an `ExecFrame` across `SvmState.writeU8` when the target address is in `W`. -/
theorem ExecFrame.w8 {t z : SvmState} {W : Ptr → Prop}
    (h : ExecFrame t z W) (a : Ptr) (v : UInt8) (ha : W a) :
    ExecFrame t (z.writeU8 a v) W :=
  ⟨h.spLe, h.slotEq, h.epochStartEq, h.epochEq, h.leaderEpochEq, h.unixTsEq, h.rentEq,
    h.retDataEq, h.retProgEq, h.txAllocEq, h.cpiEq, h.progEq, h.privEq, h.baseEq, h.baseSlotsEq,
    h.linkEq, h.cpiRetEq, h.cpiTraceEq, h.secpEq, fun x hx hnw => by
    have hne : x ≠ a := fun hEq => hnw (hEq ▸ ha)
    have hm : (z.writeU8 a v).mem x = z.mem x := by
      simp [SvmState.writeU8, hne]
    exact hm.trans (h.memEq x hx hnw)⟩

/-- Extending an `ExecFrame` across `SvmState.writeU16` when all 2 written bytes lie in `W`. -/
theorem ExecFrame.w16 {t z : SvmState} {W : Ptr → Prop}
    (h : ExecFrame t z W) (a : Ptr) (v : UInt16)
    (hNW : a.toNat + 2 ≤ 2 ^ 64)
    (ha : ∀ x, inSpan a 2 x → W x) :
    ExecFrame t (z.writeU16 a v) W :=
  ⟨h.spLe, h.slotEq, h.epochStartEq, h.epochEq, h.leaderEpochEq, h.unixTsEq, h.rentEq,
    h.retDataEq, h.retProgEq, h.txAllocEq, h.cpiEq, h.progEq, h.privEq, h.baseEq, h.baseSlotsEq,
    h.linkEq, h.cpiRetEq, h.cpiTraceEq, h.secpEq, fun x hx hnw => by
    have hout : ¬ inSpan a 2 x := fun hin => hnw (ha x hin)
    have hm : (z.writeU16 a v).mem x = z.mem x := by
      unfold SvmState.writeU16
      have h0 : x ≠ a := fun hEq => hout (hEq ▸ ⟨Nat.le_refl _, by
        have : (2 : UInt64).toNat = 2 := rfl
        omega⟩)
      have h1 : x ≠ a + 1 := fun hEq => hout (by
        unfold inSpan
        rw [hEq, u64_add_toNat_noWrap (by
          have : (1 : UInt64).toNat = 1 := rfl
          omega)]
        have : (1 : UInt64).toNat = 1 := rfl
        have : (2 : UInt64).toNat = 2 := rfl
        exact ⟨by omega, by omega⟩)
      simp [SvmState.writeU8, h0, h1]
    exact hm.trans (h.memEq x hx hnw)⟩

/-- Extending an `ExecFrame` across `SvmState.writeU32` when all 4 written bytes lie in `W`. -/
theorem ExecFrame.w32 {t z : SvmState} {W : Ptr → Prop}
    (h : ExecFrame t z W) (a : Ptr) (v : UInt32)
    (hNW : a.toNat + 4 ≤ 2 ^ 64)
    (ha : ∀ x, inSpan a 4 x → W x) :
    ExecFrame t (z.writeU32 a v) W := by
  have h2 : (2 : UInt64).toNat = 2 := rfl
  have h4 : (4 : UInt64).toNat = 4 := rfl
  have ha2 : (a + 2).toNat = a.toNat + 2 := u64_add_toNat_noWrap (by omega)
  have hLo : ExecFrame t (z.writeU16 a v.toUInt16) W :=
    h.w16 a v.toUInt16 (by omega) (fun x hx => ha x (by
      unfold inSpan at hx ⊢
      omega))
  exact hLo.w16 (a + 2) (v >>> 16).toUInt16 (by omega) (fun x hx => ha x (by
    unfold inSpan at hx ⊢
    omega))

/-- Extending an `ExecFrame` across `SvmState.writeU64` when all 8 written bytes lie in `W`. -/
theorem ExecFrame.w64 {t z : SvmState} {W : Ptr → Prop}
    (h : ExecFrame t z W) (a v : UInt64)
    (hNW : a.toNat + 8 ≤ 2 ^ 64)
    (ha : ∀ x, inSpan a 8 x → W x) :
    ExecFrame t (z.writeU64 a v) W := by
  have h4 : (4 : UInt64).toNat = 4 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have ha4 : (a + 4).toNat = a.toNat + 4 := u64_add_toNat_noWrap (by omega)
  have hLo : ExecFrame t (z.writeU32 a v.toUInt32) W :=
    h.w32 a v.toUInt32 (by omega) (fun x hx => ha x (by
      unfold inSpan at hx ⊢
      omega))
  exact hLo.w32 (a + 4) (v >>> 32).toUInt32 (by omega) (fun x hx => ha x (by
    unfold inSpan at hx ⊢
    omega))

/-- Preserving `readU8` across `ExecFrame` for any byte in account memory avoiding `W`. -/
theorem ExecFrame.rd8 {t z : SvmState} {W : Ptr → Prop}
    (h : ExecFrame t z W) (a : Ptr) (hGe : STACK_MEM_HI.toNat ≤ a.toNat) (hnw : ¬ W a) :
    z.readU8 a = t.readU8 a :=
  h.memEq a hGe hnw

/-- Preserving `readU16` across `ExecFrame` for any 2-byte span in account memory avoiding `W`. -/
theorem ExecFrame.rd16 {t z : SvmState} {W : Ptr → Prop}
    (h : ExecFrame t z W) (a : Ptr) (hGe : STACK_MEM_HI.toNat ≤ a.toNat)
    (hNW : a.toNat + 2 < 2 ^ 64) (hav : Avoids a 2 W) :
    z.readU16 a = t.readU16 a := by
  have h0 : z.mem a = t.mem a :=
    h.memEq a hGe (hav a ⟨Nat.le_refl _, by
      have : (2 : UInt64).toNat = 2 := rfl
      omega⟩)
  have h1 : z.mem (a + 1) = t.mem (a + 1) := by
    have hA1 : (a + 1).toNat = a.toNat + 1 := u64_add_toNat_noWrap (by
      have : (1 : UInt64).toNat = 1 := rfl
      omega)
    exact h.memEq (a + 1) (by omega) (hav (a + 1) ⟨by omega, by
      have : (2 : UInt64).toNat = 2 := rfl
      omega⟩)
  unfold SvmState.readU16
  rw [h0, h1]

/-- Preserving `readU32` across `ExecFrame` for any 4-byte span in account memory avoiding `W`. -/
theorem ExecFrame.rd32 {t z : SvmState} {W : Ptr → Prop}
    (h : ExecFrame t z W) (a : Ptr) (hGe : STACK_MEM_HI.toNat ≤ a.toNat)
    (hNW : a.toNat + 4 < 2 ^ 64) (hav : Avoids a 4 W) :
    z.readU32 a = t.readU32 a := by
  have hB : ∀ k : Nat, k < 4 → z.mem (a + UInt64.ofNat k) = t.mem (a + UInt64.ofNat k) :=
    fun k hk => by
      have hAk : (a + UInt64.ofNat k).toNat = a.toNat + k :=
        u64_add_ofNat_toNat_noWrap (by omega)
      exact h.memEq (a + UInt64.ofNat k) (by omega) (hav (a + UInt64.ofNat k) ⟨by omega, by
        have : (4 : UInt64).toNat = 4 := rfl
        omega⟩)
  have h0 : z.mem a = t.mem a := by simpa [u64_add_0] using hB 0 (by decide)
  have h1 : z.mem (a + 1) = t.mem (a + 1) := hB 1 (by decide)
  have h2 : z.mem (a + 2) = t.mem (a + 2) := hB 2 (by decide)
  have h3 : z.mem (a + 3) = t.mem (a + 3) := hB 3 (by decide)
  unfold SvmState.readU32
  rw [h0, h1, h2, h3]

/-- Preserving `readU64` across `ExecFrame` for any 8-byte span in account memory avoiding `W`. -/
theorem ExecFrame.rd64 {t z : SvmState} {W : Ptr → Prop}
    (h : ExecFrame t z W) (a : Ptr) (hGe : STACK_MEM_HI.toNat ≤ a.toNat)
    (hNW : a.toNat + 8 < 2 ^ 64) (hav : Avoids a 8 W) :
    z.readU64 a = t.readU64 a := by
  have hB : ∀ k : Nat, k < 8 → z.mem (a + UInt64.ofNat k) = t.mem (a + UInt64.ofNat k) :=
    fun k hk => by
      have hAk : (a + UInt64.ofNat k).toNat = a.toNat + k :=
        u64_add_ofNat_toNat_noWrap (by omega)
      exact h.memEq (a + UInt64.ofNat k) (by omega) (hav (a + UInt64.ofNat k) ⟨by omega, by
        have : (8 : UInt64).toNat = 8 := rfl
        omega⟩)
  have h0 : z.mem a = t.mem a := by simpa [u64_add_0] using hB 0 (by decide)
  have h1 : z.mem (a + 1) = t.mem (a + 1) := hB 1 (by decide)
  have h2 : z.mem (a + 2) = t.mem (a + 2) := hB 2 (by decide)
  have h3 : z.mem (a + 3) = t.mem (a + 3) := hB 3 (by decide)
  have h4 : z.mem (a + 4) = t.mem (a + 4) := hB 4 (by decide)
  have h5 : z.mem (a + 4 + 1) = t.mem (a + 4 + 1) := by
    rw [u64_add_assoc a 4 1]
    exact hB 5 (by decide)
  have h6 : z.mem (a + 4 + 2) = t.mem (a + 4 + 2) := by
    rw [u64_add_assoc a 4 2]
    exact hB 6 (by decide)
  have h7 : z.mem (a + 4 + 3) = t.mem (a + 4 + 3) := by
    rw [u64_add_assoc a 4 3]
    exact hB 7 (by decide)
  unfold SvmState.readU64 SvmState.readU32
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

/-- Preserving `readPubkey` across `ExecFrame` for any 32-byte span in account memory
    avoiding `W`. -/
theorem ExecFrame.rdPk {t z : SvmState} {W : Ptr → Prop}
    (h : ExecFrame t z W) (a : Ptr) (hGe : STACK_MEM_HI.toNat ≤ a.toNat)
    (hNW : a.toNat + 32 < 2 ^ 64) (hav : Avoids a 32 W) :
    readPubkey z a = readPubkey t a := by
  have hW : ∀ off : UInt64, off.toNat + 8 ≤ 32 → z.readU64 (a + off) = t.readU64 (a + off) :=
    fun off hoff => by
      have hOff : (a + off).toNat = a.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
      refine h.rd64 (a + off) (by omega) (by omega) (fun x hx => hav x ?_)
      unfold inSpan at hx ⊢
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have h32 : (32 : UInt64).toNat = 32 := rfl
      omega
  have h0 : z.readU64 a = t.readU64 a := by simpa [u64_add_0] using hW 0 (by decide)
  unfold readPubkey
  rw [h0, hW 8 (by decide), hW 16 (by decide), hW 24 (by decide)]

/-- Preserving any `TypedStructCodec` read across `ExecFrame` when the struct span lies in
    account memory and avoids `W`. -/
theorem ExecFrame.readStruct {α : Type} (codec : TypedStructCodec α)
    {t z : SvmState} {W : Ptr → Prop} (h : ExecFrame t z W) (p : Ptr)
    (hGe : STACK_MEM_HI.toNat ≤ p.toNat) (hSpan : SpanValid p codec.size)
    (hav : Avoids p codec.size W) :
    codec.read z p = codec.read t p := by
  refine codec.read_local hSpan (fun x hx => (h.memEq x ?_ (hav x hx)).symm)
  unfold inSpan at hx
  omega

/-! ### 3. Constructive `getClockSlot_succeeds` & `seq_getClockSlot` -/

/-- `LeanSVM.getClockSlot` succeeds at the current slot under `StackRoom s 41` and 8-byte stack
    alignment, returning an exact stack-confined `ExecFrame s t (fun _ => False)`. -/
theorem getClockSlot_succeeds (s : SvmState) (hSp : StackRoom s 41)
    (hAlign : s.stackSp.toNat % 8 = 0) :
    ∃ t, getClockSlot s = .ok s.slot t ∧ ExecFrame s t (fun _ => False) ∧
      t.stackSp.toNat = s.stackSp.toNat - 40 ∧ t.stackSp.toNat % 8 = 0 := by
  have h40' : ((40 + 7) &&& 0xFFFFFFFFFFFFFFF8 : UInt64) = 40 := by decide
  have h40n : (40 : UInt64).toNat = 40 := rfl
  have hSub : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 := by
    have h40Le : (40 : UInt64).toNat ≤ s.stackSp.toNat := by
      rw [h40n]
      exact Nat.le_trans (by decide) hSp.1
    rw [u64_sub_toNat_noWrap h40Le, h40n]
  have hNe : s.stackSp - 40 ≠ 0 := fun hz => by
    have hh := congrArg UInt64.toNat hz
    rw [hSub] at hh
    change s.stackSp.toNat - 40 = 0 at hh
    have h1 := hSp.1
    omega
  have hAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hSp1 := hSp.1
  have hSp2 := hSp.2
  have hLtAcc : (s.stackSp - 40).toNat < ACC_MEM_LO.toNat := by
    rw [hSub]
    omega
  have hAl : (s.stackSp - 40).toNat % 8 = 0 := by
    rw [hSub]
    omega
  obtain ⟨t, hClk, hRd, -, -, -, -⟩ :=
    (sysGetClock_spec (s.stackSp - 40) { s with stackSp := s.stackSp - 40 }).2 hNe hLtAcc hAl
  have hFull : getClockSlot s = .ok s.slot t := by
    unfold getClockSlot stackAlloc rawStackAlloc getClock
    dsimp only
    rw [h40', bind_ok_iff]
    refine ⟨s.stackSp - 40, { s with stackSp := s.stackSp - 40 }, rfl, ?_⟩
    rw [bind_ok_iff]
    refine ⟨0, t, hClk, ?_⟩
    rw [bind_ok_iff]
    refine ⟨(), t, rfl, ?_⟩
    unfold rawLoadU64
    rw [hRd]
  have hcond : (decide ((s.stackSp - 40).toNat ≥ ACC_MEM_LO.toNat) ||
      ((s.stackSp - 40).toNat % 8 != 0)) = false := by
    simp [decide_eq_false (Nat.not_le.mpr hLtAcc), hAl]
  have hUnf : t = ((((({ s with stackSp := s.stackSp - 40 }.writeU64 (s.stackSp - 40) s.slot).writeU64
      (s.stackSp - 40 + 8) s.epochStartTimestamp).writeU64 (s.stackSp - 40 + 16) s.epoch).writeU64
      (s.stackSp - 40 + 24) s.leaderScheduleEpoch).writeU64 (s.stackSp - 40 + 32) s.unixTimestamp) := by
    have hh := hClk
    unfold sysGetClock at hh
    rw [beq_false_of_ne hNe] at hh
    simp only [Bool.false_eq_true, ↓reduceIte] at hh
    rw [hcond] at hh
    simp only [Bool.false_eq_true, ↓reduceIte] at hh
    cases hh
    rfl
  have hSpLo : 40 < s.stackSp.toNat := Nat.lt_of_lt_of_le (by decide) hSp1
  obtain ⟨-, hSlot, hSpEq, hStackOut, -⟩ := do_getSlot_ok hSpLo hSp2 hFull
  refine ⟨t, hFull, ?_, ?_, ?_⟩
  · refine ⟨?_, hSlot, hUnf ▸ rfl, hUnf ▸ rfl, hUnf ▸ rfl, hUnf ▸ rfl, hUnf ▸ rfl, hUnf ▸ rfl,
      hUnf ▸ rfl, hUnf ▸ rfl, hUnf ▸ rfl, hUnf ▸ rfl, hUnf ▸ rfl, hUnf ▸ rfl, hUnf ▸ rfl,
      hUnf ▸ rfl, hUnf ▸ rfl, hUnf ▸ rfl, hUnf ▸ rfl, fun x hxGe _ => ?_⟩
    · rw [hSpEq, hSub]
      omega
    · exact hStackOut x (Nat.not_lt.mpr hxGe)
  · rw [hSpEq, hSub]
  · rw [hSpEq]
    exact hAl

/-- Continuation-passing sequencing combinator for `getClockSlot >>= f`. -/
theorem seq_getClockSlot {β : Type} {f : UInt64 → SolanaM β} {s : SvmState}
    {P : β → SvmState → Prop}
    (hSp : StackRoom s 41) (hAlign : s.stackSp.toNat % 8 = 0)
    (hCont : ∀ t, ExecFrame s t (fun _ => False) →
      t.stackSp.toNat = s.stackSp.toNat - 40 → t.stackSp.toNat % 8 = 0 →
      ∃ r u, f s.slot t = .ok r u ∧ P r u) :
    ∃ r u, (getClockSlot >>= f) s = .ok r u ∧ P r u := by
  obtain ⟨t, hGet, hFr, hSp', hAl'⟩ := getClockSlot_succeeds s hSp hAlign
  obtain ⟨r, u, hF, hP⟩ := hCont t hFr hSp' hAl'
  exact ⟨r, u, (bind_ok_iff ..).mpr ⟨s.slot, t, hGet, hF⟩, hP⟩

/-! ### 4. `inAccMem` & `CpiBufAuto.Avoids` Sub-Span Algebra -/

/-- Empty write footprint is avoided by every span. -/
theorem av_false {p len : Ptr} : Avoids p len (fun _ => False) :=
  fun _ _ h => h

/-- Monotonicity of `Avoids` under contravariant footprint inclusion. -/
theorem av_mono {p len : Ptr} {W V : Ptr → Prop}
    (h : Avoids p len V) (sub : ∀ x, W x → V x) : Avoids p len W :=
  fun x hx hw => h x hx (sub x hw)

/-- Disjunction introduction for `Avoids`. -/
theorem av_or {p len : Ptr} {W V : Ptr → Prop}
    (hW : Avoids p len W) (hV : Avoids p len V) : Avoids p len (fun x => W x ∨ V x) :=
  fun x hx hor => Or.elim hor (hW x hx) (hV x hx)

/-- Any sub-span `[p + off, p + off + len)` inside `[p + off0, p + off0 + len0)` embeds
    into the outer span when `p` lies in `inAccMem p sz.toNat`. -/
theorem inSpan_sub_base {p sz off0 len0 off len : UInt64}
    (m : inAccMem p sz.toNat) (h0 : off0.toNat + len0.toNat ≤ sz.toNat)
    (h1 : off0.toNat ≤ off.toNat) (h2 : off.toNat + len.toNat ≤ off0.toNat + len0.toNat)
    {x : Ptr} (hx : inSpan (p + off) len x) :
    inSpan (p + off0) len0 x := by
  have hp2 := m.2
  have ho : (p + off).toNat = p.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  have ho0 : (p + off0).toNat = p.toNat + off0.toNat := u64_add_toNat_noWrap (by omega)
  unfold inSpan at hx ⊢
  omega

/-- Two non-overlapping sub-spans of the same `inAccMem p sz.toNat` region avoid each other. -/
theorem av_same_sub {p sz o1 w1 o2 w2 : UInt64} (m : inAccMem p sz.toNat)
    (h1 : o1.toNat + w1.toNat ≤ sz.toNat) (h2 : o2.toNat + w2.toNat ≤ sz.toNat)
    (hdisj : o1.toNat + w1.toNat ≤ o2.toNat ∨ o2.toNat + w2.toNat ≤ o1.toNat) :
    Avoids (p + o1) w1 (inSpan (p + o2) w2) := by
  intro x hx1 hx2
  have hp2 := m.2
  have ho1 : (p + o1).toNat = p.toNat + o1.toNat := u64_add_toNat_noWrap (by omega)
  have ho2 : (p + o2).toNat = p.toNat + o2.toNat := u64_add_toNat_noWrap (by omega)
  unfold inSpan at hx1 hx2
  omega

/-- Sub-spans of two disjoint `inAccMem` regions avoid each other. -/
theorem av_disj_sub {p1 s1 p2 s2 o1 w1 o2 w2 : UInt64}
    (m1 : inAccMem p1 s1.toNat) (m2 : inAccMem p2 s2.toNat)
    (hdisj : p1.toNat + s1.toNat ≤ p2.toNat)
    (h1 : o1.toNat + w1.toNat ≤ s1.toNat) (h2 : o2.toNat + w2.toNat ≤ s2.toNat) :
    Avoids (p1 + o1) w1 (inSpan (p2 + o2) w2) := by
  intro x hx1 hx2
  have hp1 := m1.2
  have hp2 := m2.2
  have ho1 : (p1 + o1).toNat = p1.toNat + o1.toNat := u64_add_toNat_noWrap (by omega)
  have ho2 : (p2 + o2).toNat = p2.toNat + o2.toNat := u64_add_toNat_noWrap (by omega)
  unfold inSpan at hx1 hx2
  omega

/-- Symmetric version of `av_disj_sub`. -/
theorem av_disj_sub_symm {p1 s1 p2 s2 o1 w1 o2 w2 : UInt64}
    (m1 : inAccMem p1 s1.toNat) (m2 : inAccMem p2 s2.toNat)
    (hdisj : p1.toNat + s1.toNat ≤ p2.toNat)
    (h1 : o1.toNat + w1.toNat ≤ s1.toNat) (h2 : o2.toNat + w2.toNat ≤ s2.toNat) :
    Avoids (p2 + o2) w2 (inSpan (p1 + o1) w1) := by
  intro x hx2 hx1
  exact av_disj_sub m1 m2 hdisj h1 h2 x hx1 hx2

/-- If a whole region `[p, p + sz)` avoids `W`, then any sub-span `[p + off, p + off + len)`
    inside it also avoids `W`. -/
theorem av_sub_acc {p sz off len : UInt64} {W : Ptr → Prop}
    (m : inAccMem p sz.toNat) (h : off.toNat + len.toNat ≤ sz.toNat)
    (hav : Avoids p sz W) : Avoids (p + off) len W := by
  intro x hx hw
  have hp2 := m.2
  have ho : (p + off).toNat = p.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  refine hav x ?_ hw
  unfold inSpan at hx ⊢
  omega

/-- Any `inAccMem p w` with `1 ≤ w` implies `inAccMem p 1` (e.g., for the non-dup marker byte). -/
theorem inAccMem_byte0 {p : Ptr} {w : Nat} (hw : 1 ≤ w) (m : inAccMem p w) :
    inAccMem p 1 := by
  have hp2 := m.2
  exact ⟨m.1, by omega⟩

/-- Shrinking an `inAccMem` region to any sub-span `[p + off, p + off + len)`. -/
theorem inAccMem_sub {p : Ptr} {w : Nat} (m : inAccMem p w) {off : UInt64} {len : Nat}
    (h : off.toNat + len ≤ w) :
    inAccMem (p + off) len := by
  have hp1 := m.1
  have hp2 := m.2
  have ho : (p + off).toNat = p.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  exact ⟨by omega, by omega⟩

/-- If `[acc, acc + w)` (`1 ≤ w`) avoids `W`, then byte 0 (`[acc, acc + 1)`) avoids `W`. -/
theorem avoid_byte0 {acc w : Ptr} {W : Ptr → Prop}
    (hw : 1 ≤ w.toNat) (hav : Avoids acc w W) : Avoids acc 1 W := by
  intro x hx hw'
  refine hav x ?_ hw'
  unfold inSpan at hx ⊢
  have h1 : (1 : UInt64).toNat = 1 := rfl
  omega

end LeanSVM.Verify.SlotFrameAuto

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.SlotFrameAuto."
