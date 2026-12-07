/-
  LeanSVM.Verify.CalleeLink
  Concrete Agave CPI Callee-Linking & Generic Reusable CPI Call-Site SDK (Proof D):

  1. **Concrete Agave CPI Marshaler (`marshalCpiCalleeState`) & Writeback (`commitCpiCalleeWritable`)**:
     - Builds a real Agave `SvmState` at `ACC_MEM_LO` for `calleeProgId` directly from `(mem, inv)`
       with exact account `key`, `owner`, `lamports`, `data`, `isSigner` (`cpiMetaAllowsSign`),
       `isWritable` (`cpiMetaAllowsWrite`), instruction data `inv.dataPtr[0..inv.dataLen)`, and
       trailing 32-byte `calleeProgId`.
     - Proves `marshalCpiCalleeState_valid_input` (`ValidSerializedInput`), exact account data/ix/progId
       readback, and exact writable-only writeback (`commitCpiCalleeWritable`).
  2. **Callee-Linked `VerifyCpiHandler` (`calleeLinkedCpiHandler` & `calleeLinkedProgramCpiHandler`)**:
     - Dispatches CPIs targeting `calleeProgId` directly to the real `calleeEntry : SolanaM UInt64`
       (or `calleeProg : SvmProgram`) and delegates all other programs to `fallback`.
     - Proves:
       * `calleeLinkedCpiHandler_fallback`
       * `calleeLinkedCpiHandler_callee_ok` (+ `calleeLinkedCpiHandler_callee_succeeds`)
       * `calleeLinkedCpiHandler_preserves_readonly` & `calleeLinkedCpiHandler_satisfies_cpiPolicyAgave`
       * `calleeLinked_contract_from_spec` (+ `calleeLinkedProgram_contract_from_spec` &
         `sysInvokeSignedC_calleeLinked_contract`) — eliminating assumed CPI contracts!
  3. **Generic Reusable CPI Call-Site Specs (`cpi_setup_and_invoke_spec`, 1–4 Accounts)**:
     - Combines `CPI.writeMeta`, `CPI.writeAccountInfo`, `CPI.writeInstruction`, and
       `sysInvokeSignedC_ok0_elim` into single-call lemmas for arbitrary account lists AND
       concrete 1-, 2-, 3-, and 4-account `do`-blocks (`cpi_setup_and_invoke{1,2,3,4}_spec`
       and `cpi_setup_and_invoke{1,2,3,4}_require_spec`).

  Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only):
  ZERO `sorry`, ZERO `axiom`, ZERO `bv_decide`, ZERO `native_decide`, ZERO heartbeat bumps.
-/
import LeanSVM.Verify.InputCpiSpecs
import LeanSVM.Verify.ProgramTrace

namespace LeanSVM.Verify

open LeanSVM

/-! ===========================================================================
    SECTION 1: CONCRETE AGAVE CPI MARSHALER (`marshalCpiCalleeState`)
    =========================================================================== -/

/-- Decidable `Bool` predicate matching `isProgInv progId mem inv`. -/
def isProgInvBool (progId : Pubkey) (mem : UInt64 → UInt8) (inv : CpiInvocation) : Bool :=
  memReadU64 mem inv.progKeyPtr == progId.w0 &&
  memReadU64 mem (inv.progKeyPtr + 8) == progId.w1 &&
  memReadU64 mem (inv.progKeyPtr + 16) == progId.w2 &&
  memReadU64 mem (inv.progKeyPtr + 24) == progId.w3

theorem isProgInvBool_eq_true_iff (progId : Pubkey) (mem : UInt64 → UInt8) (inv : CpiInvocation) :
    isProgInvBool progId mem inv = true ↔ isProgInv progId mem inv := by
  unfold isProgInvBool isProgInv
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc]

theorem isProgInvBool_eq_false_iff (progId : Pubkey) (mem : UInt64 → UInt8) (inv : CpiInvocation) :
    isProgInvBool progId mem inv = false ↔ ¬ isProgInv progId mem inv := by
  rw [← isProgInvBool_eq_true_iff]
  cases isProgInvBool progId mem inv <;> simp

theorem isProgInv_eq_of_both {p1 p2 : Pubkey} {mem : UInt64 → UInt8} {inv : CpiInvocation}
    (h1 : isProgInv p1 mem inv) (h2 : isProgInv p2 mem inv) : p1 = p2 := by
  rcases p1 with ⟨a0, a1, a2, a3⟩
  rcases p2 with ⟨b0, b1, b2, b3⟩
  rcases h1 with ⟨h10, h11, h12, h13⟩
  rcases h2 with ⟨h20, h21, h22, h23⟩
  simp only [Pubkey.mk.injEq]
  exact ⟨h10.symm.trans h20, h11.symm.trans h21, h12.symm.trans h22, h13.symm.trans h23⟩

theorem isProgInv_not_spl_of_ne {progId : Pubkey} {mem : UInt64 → UInt8} {inv : CpiInvocation}
    (hne : progId ≠ splTokenProgId) (h : isProgInv progId mem inv) :
    ¬ isSplTokenV1Inv mem inv := fun hSpl =>
  hne (isProgInv_eq_of_both h hSpl)

theorem isProgInv_not_sys_of_ne {progId : Pubkey} {mem : UInt64 → UInt8} {inv : CpiInvocation}
    (hne : progId ≠ systemProgId) (h : isProgInv progId mem inv) :
    ¬ isSystemProgInv mem inv := fun hSys => by
  let s : SvmState := { SvmState.empty with mem := mem }
  have h1 : readPubkey s inv.progKeyPtr = progId := (isProgInv_iff_readPubkey progId s inv).mp h
  have h2 : readPubkey s inv.progKeyPtr = systemProgId := (isSystemProgInv_iff_readPubkey s inv).mp hSys
  exact hne (h1.symm.trans h2)

/-- Effective Agave callee signer privilege for `info` across `inv`'s `SolAccountMeta` table:
    an account is a signer in the callee iff BOTH the caller authorizes it (`info.isSigner` or
    valid PDA signer seeds `cpiSignedBySeeds`) AND some matching `SolAccountMeta` passes
    `isSigner = true`. -/
def cpiMetaAllowsSign (mem : UInt64 → UInt8) (inv : CpiInvocation) (info : CpiAccountInfo) : Bool :=
  if inv.metasLen == 0 || inv.metasPtr == 0 then false
  else
    let auth := info.isSigner ||
      cpiSignedBySeeds mem inv.callerProgramId info.keyPtr inv.seedsPtr inv.seedsLen
    auth && (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat).any
      (fun m => m.isSigner && memEq32 mem info.keyPtr m.pubkeyPtr)

theorem cpiCalleeIsSigner_implies_cpiMetaAllowsSign (mem : UInt64 → UInt8)
    (inv : CpiInvocation) (idx : Nat) (info : CpiAccountInfo)
    (h : cpiCalleeIsSigner mem inv idx info = true) :
    cpiMetaAllowsSign mem inv info = true := by
  unfold cpiCalleeIsSigner at h; unfold cpiMetaAllowsSign
  by_cases hBad : (inv.metasLen == 0 || inv.metasPtr == 0) = true
  · simp [hBad] at h
  · simp only [hBad, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases hGet : (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat)[idx]? with
    | none => simp [hGet] at h
    | some m =>
      rw [hGet] at h
      simp only [Bool.and_eq_true] at h ⊢
      exact ⟨h.2, List.any_eq_true.mpr ⟨m, List.mem_of_getElem? hGet,
        (Bool.and_eq_true _ _).mpr ⟨h.1.1, h.1.2⟩⟩⟩

/-- Build the non-duplicate sBPF v1 `SerializedAccSpec` for one marshaled CPI account `info`. -/
def cpiCalleeAccSpec (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (info : CpiAccountInfo) : SerializedAccSpec :=
  { isDup        := false
    dupIdx       := ABI.nonDupMarker
    isSigner     := if cpiMetaAllowsSign mem inv info then 1 else 0
    isWritable   := if cpiMetaAllowsWrite mem inv info then 1 else 0
    isExecutable := 0
    key          := memReadPubkey mem info.keyPtr
    owner        := memReadPubkey mem info.ownerPtr
    lamports     := memReadU64 mem info.lamportsPtr
    dataLen      := info.dataLen }

/-- Full list of marshaled callee `SerializedAccSpec`s for `inv.infos`. -/
def cpiCalleeAccSpecs (mem : UInt64 → UInt8) (inv : CpiInvocation) : List SerializedAccSpec :=
  inv.infos.map (cpiCalleeAccSpec mem inv)

theorem cpiCalleeAccSpecs_length (mem : UInt64 → UInt8) (inv : CpiInvocation) :
    (cpiCalleeAccSpecs mem inv).length = inv.infos.length :=
  List.length_map _

theorem cpiCalleeAccSpecs_getElem (mem : UInt64 → UInt8) (inv : CpiInvocation)
    {k : Nat} (hk : k < inv.infos.length) :
    (cpiCalleeAccSpecs mem inv)[k]'(by rw [cpiCalleeAccSpecs_length]; exact hk) =
      cpiCalleeAccSpec mem inv (inv.infos[k]'hk) := by
  simp [cpiCalleeAccSpecs]

theorem cpiCalleeAccSpecs_nonDup (mem : UInt64 → UInt8) (inv : CpiInvocation)
    {k : Nat} (hk : k < (cpiCalleeAccSpecs mem inv).length) :
    ((cpiCalleeAccSpecs mem inv)[k]'hk).isDup = false := by
  have hk' : k < inv.infos.length := by simpa [cpiCalleeAccSpecs_length] using hk
  rw [cpiCalleeAccSpecs_getElem mem inv hk']; rfl

/-- Byte value at relative offset `off` inside one marshaled callee account slot. -/
def cpiSlotByte (mem : UInt64 → UInt8) (spec : SerializedAccSpec) (info : CpiAccountInfo)
    (off : Nat) : UInt8 :=
  if off == 0 then ABI.nonDupMarker
  else if off == 1 then spec.isSigner
  else if off == 2 then spec.isWritable
  else if off == 3 then spec.isExecutable
  else if off < 8 then 0
  else if off < 40 then pubkeyByte spec.key (off - 8)
  else if off < 72 then pubkeyByte spec.owner (off - 40)
  else if off < 80 then u64Byte spec.lamports (off - 72)
  else if off < 88 then u64Byte spec.dataLen (off - 80)
  else if off < 88 + info.dataLen.toNat then mem (info.dataPtr + UInt64.ofNat (off - 88))
  else 0

/-- Piecewise byte reader across marshaled callee account slots at relative byte offset `rel`. -/
def readCpiAccsMem (mem : UInt64 → UInt8) (inv : CpiInvocation) (rel : Nat) :
    List CpiAccountInfo → UInt8
  | [] => 0
  | info :: rest =>
    let spec := cpiCalleeAccSpec mem inv info
    if rel < spec.stride.toNat then
      cpiSlotByte mem spec info rel
    else
      readCpiAccsMem mem inv (rel - spec.stride.toNat) rest

/-- Pure Agave sBPF v1 callee serialized input memory image `[ACC_MEM_LO, ...)`. -/
def marshalCpiCalleeMem (calleeProgId : Pubkey) (mem : UInt64 → UInt8)
    (inv : CpiInvocation) : UInt64 → UInt8 :=
  let specs := cpiCalleeAccSpecs mem inv
  let totalAccs := totalAccsBytes specs
  let ixLen := inv.dataLen.toNat
  fun addr =>
    if addr.toNat < ACC_MEM_LO.toNat then 0
    else
      let r := addr.toNat - ACC_MEM_LO.toNat
      if r < 8 then
        u64Byte (UInt64.ofNat specs.length) r
      else if r < 8 + totalAccs then
        readCpiAccsMem mem inv (r - 8) inv.infos
      else if r < 8 + totalAccs + 8 then
        u64Byte inv.dataLen (r - (8 + totalAccs))
      else if r < 8 + totalAccs + 8 + ixLen then
        mem (inv.dataPtr + UInt64.ofNat (r - (8 + totalAccs + 8)))
      else if r < 8 + totalAccs + 8 + ixLen + 32 then
        pubkeyByte calleeProgId (r - (8 + totalAccs + 8 + ixLen))
      else 0

/-- Exact Agave serialization bounds required for `marshalCpiCalleeState` to succeed. -/
def CpiCalleeMarshalBounds (mem : UInt64 → UInt8) (inv : CpiInvocation) : Prop :=
  inv.infos.length ≤ 255 ∧
  (∀ info ∈ inv.infos, info.dataLen.toNat + ABI.accStrideRoundAdd.toNat < 2 ^ 64) ∧
  ACC_MEM_LO.toNat + 8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 8 + inv.dataLen.toNat + 32 < 2 ^ 64

/-- Computable `Bool` check for `CpiCalleeMarshalBounds`. -/
def cpiCalleeMarshalBoundsBool (mem : UInt64 → UInt8) (inv : CpiInvocation) : Bool :=
  decide (inv.infos.length ≤ 255) &&
  inv.infos.all (fun info => decide (info.dataLen.toNat + ABI.accStrideRoundAdd.toNat < 2 ^ 64)) &&
  decide (ACC_MEM_LO.toNat + 8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 8 + inv.dataLen.toNat + 32 < 2 ^ 64)

theorem cpiCalleeMarshalBoundsBool_eq_true_iff (mem : UInt64 → UInt8) (inv : CpiInvocation) :
    cpiCalleeMarshalBoundsBool mem inv = true ↔ CpiCalleeMarshalBounds mem inv := by
  unfold cpiCalleeMarshalBoundsBool CpiCalleeMarshalBounds
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc]

/-- Concrete Agave CPI callee state marshaler with configurable nested `innerCpi` handler. -/
def marshalCpiCalleeStateWith (calleeProgId : Pubkey) (mem : UInt64 → UInt8)
    (inv : CpiInvocation) (innerCpi : VerifyCpiHandler) : Option SvmState :=
  if cpiCalleeMarshalBoundsBool mem inv then
    some {
      mem             := marshalCpiCalleeMem calleeProgId mem inv
      stackSp         := STACK_MEM_HI
      callerProgramId := pubkeyToBytes calleeProgId
      txDataAllocated := inv.txDataAllocated
      cpiHandler      := innerCpi
    }
  else
    none

/-- **Concrete Agave CPI Callee State Marshaler (`marshalCpiCalleeState`)**:
    Builds a fresh `SvmState` for `calleeProgId` from caller `(mem, inv)` with `defaultCpiHandler`
    for nested SPL Token / System Program CPIs (returns `none` if Agave serialization bounds fail). -/
def marshalCpiCalleeState (calleeProgId : Pubkey) (mem : UInt64 → UInt8)
    (inv : CpiInvocation) : Option SvmState :=
  marshalCpiCalleeStateWith calleeProgId mem inv defaultCpiHandler

/-! #### 1.1 Marshaler Soundness (`ValidSerializedInput` & Exact Readback) -/

private theorem cpi_u64_reconstruct (w : UInt64) :
    (((u64Byte w 0).toUInt32 ||| (u64Byte w 1).toUInt32 <<< 8 |||
      (u64Byte w 2).toUInt32 <<< 16 ||| (u64Byte w 3).toUInt32 <<< 24).toUInt64 |||
     ((u64Byte w 4).toUInt32 ||| (u64Byte w 5).toUInt32 <<< 8 |||
      (u64Byte w 6).toUInt32 <<< 16 ||| (u64Byte w 7).toUInt32 <<< 24).toUInt64 <<< 32) = w := by
  unfold u64Byte
  apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64,
    UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32,
    UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight,
    BitVec.getLsbD_or, BitVec.getLsbD_setWidth]
  have h8 : k < 8 ∨ (8 ≤ k ∧ k < 16) ∨ (16 ≤ k ∧ k < 24) ∨ (24 ≤ k ∧ k < 32) ∨
      (32 ≤ k ∧ k < 40) ∨ (40 ≤ k ∧ k < 48) ∨ (48 ≤ k ∧ k < 56) ∨ (56 ≤ k ∧ k < 64) := by omega
  rcases h8 with h | h | h | h | h | h | h | h
  · simp [h, hk, show k < 16 by omega, show k < 24 by omega, show k < 32 by omega]
  · simp [show ¬ (k < 8) by omega, show k < 16 by omega, show k < 24 by omega, show k < 32 by omega,
          show k - 8 < 8 by omega, show 8 + (k - 8) = k by omega, hk]
  · simp [show ¬ (k < 8) by omega, show ¬ (k < 16) by omega, show k < 24 by omega, show k < 32 by omega,
          show ¬ (k - 8 < 8) by omega, show k - 16 < 8 by omega, show 16 + (k - 16) = k by omega, hk]
  · simp [show ¬ (k < 8) by omega, show ¬ (k < 16) by omega, show ¬ (k < 24) by omega, show k < 32 by omega,
          show ¬ (k - 8 < 8) by omega, show ¬ (k - 16 < 8) by omega, show k - 24 < 8 by omega,
          show 24 + (k - 24) = k by omega, hk]
  · simp [show ¬ (k < 32) by omega, show k - 32 < 8 by omega, show k - 32 < 16 by omega,
          show k - 32 < 24 by omega, show k - 32 < 32 by omega, show 32 + (k - 32) = k by omega, hk]
  · simp [show ¬ (k < 32) by omega, show ¬ (k - 32 < 8) by omega, show k - 32 < 16 by omega,
          show k - 32 < 24 by omega, show k - 32 < 32 by omega, show k - 32 - 8 < 8 by omega,
          show 40 + (k - 32 - 8) = k by omega, hk]
  · simp [show ¬ (k < 32) by omega, show ¬ (k - 32 < 8) by omega, show ¬ (k - 32 < 16) by omega,
          show k - 32 < 24 by omega, show k - 32 < 32 by omega, show ¬ (k - 32 - 8 < 8) by omega,
          show k - 32 - 16 < 8 by omega, show 48 + (k - 32 - 16) = k by omega, hk]
  · simp [show ¬ (k < 32) by omega, show ¬ (k - 32 < 8) by omega, show ¬ (k - 32 < 16) by omega,
          show ¬ (k - 32 < 24) by omega, show k - 32 < 32 by omega, show ¬ (k - 32 - 8 < 8) by omega,
          show ¬ (k - 32 - 16 < 8) by omega, show k - 32 - 24 < 8 by omega,
          show 56 + (k - 32 - 24) = k by omega, hk]

private theorem cpi_readU64_of_u64Byte (s : SvmState) (p v : UInt64)
    (hb : ∀ i : Nat, i < 8 → s.mem (p + UInt64.ofNat i) = u64Byte v i) :
    s.readU64 p = v := by
  have h0 : s.mem p = u64Byte v 0 := by simpa [u64_add_0] using hb 0 (by decide)
  have h1 : s.mem (p + 1) = u64Byte v 1 := hb 1 (by decide)
  have h2 : s.mem (p + 2) = u64Byte v 2 := hb 2 (by decide)
  have h3 : s.mem (p + 3) = u64Byte v 3 := hb 3 (by decide)
  have h4 : s.mem (p + 4) = u64Byte v 4 := hb 4 (by decide)
  have h5 : s.mem (p + 4 + 1) = u64Byte v 5 := by rw [u64_add_assoc]; exact hb 5 (by decide)
  have h6 : s.mem (p + 4 + 2) = u64Byte v 6 := by rw [u64_add_assoc]; exact hb 6 (by decide)
  have h7 : s.mem (p + 4 + 3) = u64Byte v 7 := by rw [u64_add_assoc]; exact hb 7 (by decide)
  unfold SvmState.readU64 SvmState.readU32
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  exact cpi_u64_reconstruct v

private theorem cpi_readPubkey_of_pubkeyByte (s : SvmState) (p : Ptr) (pk : Pubkey)
    (hp : p.toNat + 32 ≤ 2 ^ 64)
    (hb : ∀ i : Nat, i < 32 → s.mem (p + UInt64.ofNat i) = pubkeyByte pk i) :
    readPubkey s p = pk := by
  have hOff : ∀ c i : Nat, c ≤ 24 → i < 8 →
      p + UInt64.ofNat c + UInt64.ofNat i = p + UInt64.ofNat (c + i) := by
    intro c i hc hi
    apply UInt64.toNat_inj.mp
    rw [u64_add_ofNat_toNat_noWrap (by rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega),
        u64_add_ofNat_toNat_noWrap (by omega), u64_add_ofNat_toNat_noWrap (by omega)]
    omega
  rcases pk with ⟨w0, w1, w2, w3⟩
  unfold readPubkey
  congr 1
  · exact cpi_readU64_of_u64Byte s p w0 fun i hi => by
      have := hb i (by omega); simpa [pubkeyByte, hi] using this
  · exact cpi_readU64_of_u64Byte s (p + 8) w1 fun i hi => by
      rw [show (8 : UInt64) = UInt64.ofNat 8 from rfl, hOff 8 i (by decide) hi, hb (8 + i) (by omega)]
      unfold pubkeyByte; simp [show ¬ (8 + i < 8) by omega, show 8 + i < 16 by omega]
  · exact cpi_readU64_of_u64Byte s (p + 16) w2 fun i hi => by
      rw [show (16 : UInt64) = UInt64.ofNat 16 from rfl, hOff 16 i (by decide) hi, hb (16 + i) (by omega)]
      unfold pubkeyByte; simp [show ¬ (16 + i < 8) by omega, show ¬ (16 + i < 16) by omega, show 16 + i < 24 by omega]
  · exact cpi_readU64_of_u64Byte s (p + 24) w3 fun i hi => by
      rw [show (24 : UInt64) = UInt64.ofNat 24 from rfl, hOff 24 i (by decide) hi, hb (24 + i) (by omega)]
      unfold pubkeyByte; simp [show ¬ (24 + i < 8) by omega, show ¬ (24 + i < 16) by omega, show ¬ (24 + i < 24) by omega]

private theorem readCpiAccsMem_at (mem : UInt64 → UInt8) (inv : CpiInvocation) :
    ∀ (infos : List CpiAccountInfo) (k : Nat) (hk : k < infos.length) (off : Nat),
      off < (cpiCalleeAccSpec mem inv (infos[k]'hk)).stride.toNat →
      readCpiAccsMem mem inv (accOffsetNat (infos.map (cpiCalleeAccSpec mem inv)) k + off) infos =
        cpiSlotByte mem (cpiCalleeAccSpec mem inv (infos[k]'hk)) (infos[k]'hk) off := by
  intro infos
  induction infos with
  | nil => intro k hk; simp at hk
  | cons info rest ih =>
    intro k hk off hoff
    cases k with
    | zero =>
      simp only [List.map_cons, accOffsetNat, Nat.zero_add, List.getElem_cons_zero, readCpiAccsMem] at hoff ⊢
      simp [hoff]
    | succ k' =>
      have hk' : k' < rest.length := by simpa using hk
      simp only [List.map_cons, accOffsetNat, List.getElem_cons_succ, readCpiAccsMem] at hoff ⊢
      have hNotLt : ¬ ((cpiCalleeAccSpec mem inv info).stride.toNat +
          accOffsetNat (rest.map (cpiCalleeAccSpec mem inv)) k' + off <
          (cpiCalleeAccSpec mem inv info).stride.toNat) := by omega
      simp only [hNotLt, ↓reduceIte]
      have hSub : (cpiCalleeAccSpec mem inv info).stride.toNat +
          accOffsetNat (rest.map (cpiCalleeAccSpec mem inv)) k' + off -
          (cpiCalleeAccSpec mem inv info).stride.toNat =
          accOffsetNat (rest.map (cpiCalleeAccSpec mem inv)) k' + off := by omega
      rw [hSub]
      exact ih k' hk' off hoff

/-- Unpack fields and Agave bounds from `marshalCpiCalleeStateWith ... = some cs`. -/
theorem marshalCpiCalleeStateWith_elim {calleeProgId : Pubkey} {mem : UInt64 → UInt8}
    {inv : CpiInvocation} {innerCpi : VerifyCpiHandler} {cs : SvmState}
    (h : marshalCpiCalleeStateWith calleeProgId mem inv innerCpi = some cs) :
    CpiCalleeMarshalBounds mem inv ∧
    cs.mem = marshalCpiCalleeMem calleeProgId mem inv ∧
    cs.stackSp = STACK_MEM_HI ∧
    cs.callerProgramId = pubkeyToBytes calleeProgId ∧
    cs.txDataAllocated = inv.txDataAllocated ∧
    cs.cpiHandler = innerCpi := by
  unfold marshalCpiCalleeStateWith at h
  cases hb : cpiCalleeMarshalBoundsBool mem inv with
  | false => simp [hb] at h
  | true =>
    simp only [hb, ↓reduceIte, Option.some.injEq] at h
    subst h
    exact ⟨(cpiCalleeMarshalBoundsBool_eq_true_iff mem inv).mp hb, rfl, rfl, rfl, rfl, rfl⟩

/-- Unpack fields and Agave bounds from `marshalCpiCalleeState ... = some cs`. -/
theorem marshalCpiCalleeState_fields {calleeProgId : Pubkey} {mem : UInt64 → UInt8}
    {inv : CpiInvocation} {cs : SvmState}
    (h : marshalCpiCalleeState calleeProgId mem inv = some cs) :
    CpiCalleeMarshalBounds mem inv ∧
    cs.mem = marshalCpiCalleeMem calleeProgId mem inv ∧
    cs.stackSp = STACK_MEM_HI ∧
    cs.callerProgramId = pubkeyToBytes calleeProgId ∧
    cs.txDataAllocated = inv.txDataAllocated ∧
    cs.cpiHandler = defaultCpiHandler :=
  marshalCpiCalleeStateWith_elim h

private theorem marshalCpiCalleeMem_slot_byte (calleeProgId : Pubkey) (mem : UInt64 → UInt8)
    (inv : CpiInvocation) (hB : CpiCalleeMarshalBounds mem inv)
    {k : Nat} (hk : k < inv.infos.length) {off : Nat}
    (hoff : off < (cpiCalleeAccSpec mem inv (inv.infos[k]'hk)).stride.toNat) :
    marshalCpiCalleeMem calleeProgId mem inv
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k + UInt64.ofNat off) =
      cpiSlotByte mem (cpiCalleeAccSpec mem inv (inv.infos[k]'hk)) (inv.infos[k]'hk) off := by
  have hk' : k < (cpiCalleeAccSpecs mem inv).length := by rw [cpiCalleeAccSpecs_length]; exact hk
  have hTot := accOffsetNat_add_stride_le_total hk'
  rw [cpiCalleeAccSpecs_getElem mem inv hk] at hTot
  have hNoWrap := hB.2.2
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hLo8 : (ACC_MEM_LO + 8).toNat = ACC_MEM_LO.toNat + 8 := by
    rw [u64_add_toNat_noWrap (by rw [h8]; omega), h8]
  have hPk : (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k).toNat =
      ACC_MEM_LO.toNat + 8 + accOffsetNat (cpiCalleeAccSpecs mem inv) k := by
    unfold accPtr
    rw [u64_add_ofNat_toNat_noWrap (by rw [hLo8]; omega), hLo8]
  have hAddr : (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k + UInt64.ofNat off).toNat =
      ACC_MEM_LO.toNat + 8 + (accOffsetNat (cpiCalleeAccSpecs mem inv) k + off) := by
    rw [u64_add_ofNat_toNat_noWrap (by rw [hPk]; omega), hPk]; omega
  unfold marshalCpiCalleeMem
  dsimp only
  rw [hAddr]
  have h1 : ¬ (ACC_MEM_LO.toNat + 8 + (accOffsetNat (cpiCalleeAccSpecs mem inv) k + off) < ACC_MEM_LO.toNat) := by omega
  have hSubLo : ACC_MEM_LO.toNat + 8 + (accOffsetNat (cpiCalleeAccSpecs mem inv) k + off) - ACC_MEM_LO.toNat =
      8 + (accOffsetNat (cpiCalleeAccSpecs mem inv) k + off) := by omega
  have h2 : ¬ (8 + (accOffsetNat (cpiCalleeAccSpecs mem inv) k + off) < 8) := by omega
  have h3 : 8 + (accOffsetNat (cpiCalleeAccSpecs mem inv) k + off) <
      8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) := by omega
  have hSub8 : 8 + (accOffsetNat (cpiCalleeAccSpecs mem inv) k + off) - 8 =
      accOffsetNat (cpiCalleeAccSpecs mem inv) k + off := by omega
  simp only [h1, hSubLo, h2, h3, hSub8, ↓reduceIte]
  exact readCpiAccsMem_at mem inv inv.infos k hk off hoff

/-- **THEOREM (`marshalCpiCalleeState_valid_input`)**:
    Whenever `marshalCpiCalleeState calleeProgId mem inv = some cs`, the marshaled callee state `cs`
    unconditionally satisfies `ValidSerializedInput cs ACC_MEM_LO (cpiCalleeAccSpecs mem inv) inv.dataLen`!
    Downstream callee proofs written over `ValidSerializedInput` apply directly with ZERO extra layout assumptions. -/
theorem marshalCpiCalleeState_valid_input {calleeProgId : Pubkey} {mem : UInt64 → UInt8}
    {inv : CpiInvocation} {innerCpi : VerifyCpiHandler} {cs : SvmState}
    (h : marshalCpiCalleeStateWith calleeProgId mem inv innerCpi = some cs) :
    ValidSerializedInput cs ACC_MEM_LO (cpiCalleeAccSpecs mem inv) inv.dataLen := by
  obtain ⟨hB, hMem, _, _, _, _⟩ := marshalCpiCalleeStateWith_elim h
  have hMaxAccs := hB.1
  have hDataSmall := hB.2.1
  have hNoWrap := hB.2.2
  have hLenEq : (cpiCalleeAccSpecs mem inv).length = inv.infos.length := cpiCalleeAccSpecs_length mem inv
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hLo8 : (ACC_MEM_LO + 8).toNat = ACC_MEM_LO.toNat + 8 := by
    rw [u64_add_toNat_noWrap (by rw [h8]; omega), h8]
  refine
    { aboveAccLo := Nat.le_refl _
      noWrap     := hNoWrap
      lenLt64    := by omega
      numAccsEq  := ?_
      slotsValid := ?_
      ixLenEq    := ?_ }
  · -- numAccsEq
    exact cpi_readU64_of_u64Byte cs ACC_MEM_LO (UInt64.ofNat (cpiCalleeAccSpecs mem inv).length) fun i hi => by
      rw [hMem]
      have hAddr : (ACC_MEM_LO + UInt64.ofNat i).toNat = ACC_MEM_LO.toNat + i :=
        u64_add_ofNat_toNat_noWrap (by omega)
      unfold marshalCpiCalleeMem; dsimp only; rw [hAddr]
      have h1 : ¬ (ACC_MEM_LO.toNat + i < ACC_MEM_LO.toNat) := by omega
      have h2 : ACC_MEM_LO.toNat + i - ACC_MEM_LO.toNat = i := by omega
      simp [h1, h2, hi]
  · -- slotsValid
    intro k hk
    have hki : k < inv.infos.length := by omega
    have hSpecEq : (cpiCalleeAccSpecs mem inv)[k]'hk = cpiCalleeAccSpec mem inv (inv.infos[k]'hki) :=
      cpiCalleeAccSpecs_getElem mem inv hki
    have hDsz : (inv.infos[k]'hki).dataLen.toNat + ABI.accStrideRoundAdd.toNat < 2 ^ 64 :=
      hDataSmall (inv.infos[k]'hki) (List.getElem_mem hki)
    have hStrBd := accStride_bounds (inv.infos[k]'hki).dataLen hDsz
    have hStrEq : (cpiCalleeAccSpec mem inv (inv.infos[k]'hki)).stride =
        ((inv.infos[k]'hki).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := rfl
    have hStrGe88 : 88 ≤ (cpiCalleeAccSpec mem inv (inv.infos[k]'hki)).stride.toNat := by
      rw [hStrEq]; omega
    have hTot := accOffsetNat_add_stride_le_total hk
    rw [hSpecEq] at hTot
    have hPk : (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k).toNat =
        ACC_MEM_LO.toNat + 8 + accOffsetNat (cpiCalleeAccSpecs mem inv) k := by
      unfold accPtr; rw [u64_add_ofNat_toNat_noWrap (by rw [hLo8]; omega), hLo8]
    have hOffAdd : ∀ c0 i : Nat, c0 + i < 88 →
        accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k + UInt64.ofNat c0 + UInt64.ofNat i =
        accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k + UInt64.ofNat (c0 + i) := by
      intro c0 i hci
      apply UInt64.toNat_inj.mp
      rw [u64_add_ofNat_toNat_noWrap (by rw [u64_add_ofNat_toNat_noWrap (by rw [hPk]; omega), hPk]; omega),
          u64_add_ofNat_toNat_noWrap (by rw [hPk]; omega),
          u64_add_ofNat_toNat_noWrap (by rw [hPk]; omega), hPk]
      omega
    have hSlotAt : ∀ off : Nat, off < 88 →
        cs.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k + UInt64.ofNat off) =
          cpiSlotByte mem (cpiCalleeAccSpec mem inv (inv.infos[k]'hki)) (inv.infos[k]'hki) off := by
      intro off hoff
      rw [hMem]
      exact marshalCpiCalleeMem_slot_byte calleeProgId mem inv hB hki (by omega)
    rw [hSpecEq]
    unfold ValidAccSlot
    simp only [cpiCalleeAccSpec, Bool.false_eq_true, ↓reduceIte]
    have hKeyOff : ABI.accKeyOffset.toNat = 8 := rfl
    have hOwnOff : ABI.accOwnerOffset.toNat = 40 := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hDsz⟩
    · simpa [SvmState.readU8, u64_add_0, cpiSlotByte] using hSlotAt 0 (by decide)
    · simpa [SvmState.readU8, ABI.accIsSignerOffset, cpiSlotByte, cpiCalleeAccSpec] using hSlotAt 1 (by decide)
    · simpa [SvmState.readU8, ABI.accIsWritableOffset, cpiSlotByte, cpiCalleeAccSpec] using hSlotAt 2 (by decide)
    · simpa [SvmState.readU8, ABI.accIsExecutableOffset, cpiSlotByte, cpiCalleeAccSpec] using hSlotAt 3 (by decide)
    · unfold AccountView.keyPtr
      exact cpi_readPubkey_of_pubkeyByte cs
        (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k + ABI.accKeyOffset)
        (memReadPubkey mem (inv.infos[k]'hki).keyPtr)
        (by rw [u64_add_toNat_noWrap (by rw [hPk, hKeyOff]; omega), hPk, hKeyOff]; omega)
        fun i hi => by
          rw [show ABI.accKeyOffset = UInt64.ofNat 8 from rfl, hOffAdd 8 i (by omega),
              hSlotAt (8 + i) (by omega)]
          unfold cpiSlotByte cpiCalleeAccSpec
          simp [show 8 + i < 40 by omega, show ¬ (8 + i < 8) by omega,
            show ¬ (8 + i = 1) by omega, show ¬ (8 + i = 2) by omega, show ¬ (8 + i = 3) by omega]
    · unfold AccountView.ownerPtr
      exact cpi_readPubkey_of_pubkeyByte cs
        (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k + ABI.accOwnerOffset)
        (memReadPubkey mem (inv.infos[k]'hki).ownerPtr)
        (by rw [u64_add_toNat_noWrap (by rw [hPk, hOwnOff]; omega), hPk, hOwnOff]; omega)
        fun i hi => by
          rw [show ABI.accOwnerOffset = UInt64.ofNat 40 from rfl, hOffAdd 40 i (by omega),
              hSlotAt (40 + i) (by omega)]
          unfold cpiSlotByte cpiCalleeAccSpec
          simp [show 40 + i < 72 by omega, show ¬ (40 + i < 40) by omega,
            show ¬ (40 + i < 8) by omega, show ¬ (40 + i = 1) by omega,
            show ¬ (40 + i = 2) by omega, show ¬ (40 + i = 3) by omega]
    · exact cpi_readU64_of_u64Byte cs
        (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k + ABI.accLamportsOffset)
        (memReadU64 mem (inv.infos[k]'hki).lamportsPtr)
        fun i hi => by
          rw [show ABI.accLamportsOffset = UInt64.ofNat 72 from rfl, hOffAdd 72 i (by omega),
              hSlotAt (72 + i) (by omega)]
          unfold cpiSlotByte cpiCalleeAccSpec
          simp [show 72 + i < 80 by omega, show ¬ (72 + i < 72) by omega,
            show ¬ (72 + i < 40) by omega, show ¬ (72 + i < 8) by omega,
            show ¬ (72 + i = 1) by omega, show ¬ (72 + i = 2) by omega, show ¬ (72 + i = 3) by omega]
    · exact cpi_readU64_of_u64Byte cs
        (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k + ABI.accDataLenOffset)
        (inv.infos[k]'hki).dataLen
        fun i hi => by
          rw [show ABI.accDataLenOffset = UInt64.ofNat 80 from rfl, hOffAdd 80 i (by omega),
              hSlotAt (80 + i) (by omega)]
          unfold cpiSlotByte cpiCalleeAccSpec
          simp [show 80 + i < 88 by omega, show ¬ (80 + i < 80) by omega,
            show ¬ (80 + i < 72) by omega, show ¬ (80 + i < 40) by omega, show ¬ (80 + i < 8) by omega,
            show ¬ (80 + i = 1) by omega, show ¬ (80 + i = 2) by omega, show ¬ (80 + i = 3) by omega]
  · -- ixLenEq
    have hAfter : (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv)).toNat =
        ACC_MEM_LO.toNat + 8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) := by
      unfold afterAccsPtr accPtr
      change (ACC_MEM_LO + 8 + UInt64.ofNat (totalAccsBytes (cpiCalleeAccSpecs mem inv))).toNat = _
      rw [u64_add_ofNat_toNat_noWrap (by rw [hLo8]; omega), hLo8]
    exact cpi_readU64_of_u64Byte cs (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv)) inv.dataLen
      fun i hi => by
        rw [hMem]
        have hAddr : (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + UInt64.ofNat i).toNat =
            ACC_MEM_LO.toNat + 8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + i := by
          rw [u64_add_ofNat_toNat_noWrap (by rw [hAfter]; omega), hAfter]
        unfold marshalCpiCalleeMem; dsimp only; rw [hAddr]
        have h1 : ¬ (ACC_MEM_LO.toNat + 8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + i < ACC_MEM_LO.toNat) := by omega
        have hSub : ACC_MEM_LO.toNat + 8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + i - ACC_MEM_LO.toNat =
            8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + i := by omega
        have h2 : ¬ (8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + i < 8) := by omega
        have h3 : ¬ (8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + i <
            8 + totalAccsBytes (cpiCalleeAccSpecs mem inv)) := by omega
        have h4 : 8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + i <
            8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 8 := by omega
        have h5 : 8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + i -
            (8 + totalAccsBytes (cpiCalleeAccSpecs mem inv)) = i := by omega
        simp [h1, hSub, h2, h3, h4, h5]

/-- Every data byte `off < info.dataLen` of account `k` is copied verbatim from caller `mem`
    into the marshaled callee state `cs`. -/
theorem marshalCpiCalleeState_data_byte {calleeProgId : Pubkey} {mem : UInt64 → UInt8}
    {inv : CpiInvocation} {innerCpi : VerifyCpiHandler} {cs : SvmState}
    (h : marshalCpiCalleeStateWith calleeProgId mem inv innerCpi = some cs)
    {k : Nat} (hk : k < inv.infos.length)
    {off : Nat} (hoff : off < (inv.infos[k]'hk).dataLen.toNat) :
    cs.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k) + UInt64.ofNat off) =
      mem ((inv.infos[k]'hk).dataPtr + UInt64.ofNat off) := by
  obtain ⟨hB, hMem, _, _, _, _⟩ := marshalCpiCalleeStateWith_elim h
  have hv := marshalCpiCalleeState_valid_input h
  have hk' : k < (cpiCalleeAccSpecs mem inv).length := by rw [cpiCalleeAccSpecs_length]; exact hk
  have hDsz := hB.2.1 (inv.infos[k]'hk) (List.getElem_mem hk)
  have hStrBd := accStride_bounds (inv.infos[k]'hk).dataLen hDsz
  have hStrEq : (cpiCalleeAccSpec mem inv (inv.infos[k]'hk)).stride =
      ((inv.infos[k]'hk).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := rfl
  have hTot := accOffsetNat_add_stride_le_total hk'
  rw [cpiCalleeAccSpecs_getElem mem inv hk, hStrEq] at hTot
  have hPk := hv.accPtr_toNat (Nat.le_of_lt hk')
  have hNoWrap := hB.2.2
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hAddrEq : AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k) + UInt64.ofNat off =
      accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k + UInt64.ofNat (88 + off) := by
    unfold AccountView.dataPtr
    apply UInt64.toNat_inj.mp
    have hD : (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k + ABI.accDataOffset).toNat =
        (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k).toNat + 88 := by
      rw [u64_add_toNat_noWrap (by rw [h88, hPk]; omega), h88]
    rw [u64_add_ofNat_toNat_noWrap (by rw [hD, hPk]; omega), hD,
        u64_add_ofNat_toNat_noWrap (by rw [hPk]; omega)]
    omega
  rw [hAddrEq, hMem, marshalCpiCalleeMem_slot_byte calleeProgId mem inv hB hk (by rw [hStrEq]; omega)]
  unfold cpiSlotByte
  simp only [show ¬ (88 + off = 0) by omega, show ¬ (88 + off = 1) by omega,
    show ¬ (88 + off = 2) by omega, show ¬ (88 + off = 3) by omega,
    show ¬ (88 + off < 8) by omega, show ¬ (88 + off < 40) by omega,
    show ¬ (88 + off < 72) by omega, show ¬ (88 + off < 80) by omega,
    show ¬ (88 + off < 88) by omega, show 88 + off < 88 + (inv.infos[k]'hk).dataLen.toNat by omega,
    beq_iff_eq, ↓reduceIte]
  rw [show 88 + off - 88 = off by omega]

/-- Every instruction data byte `off < inv.dataLen` is copied verbatim from caller `mem`
    into the marshaled callee state `cs`. -/
theorem marshalCpiCalleeState_ix_byte {calleeProgId : Pubkey} {mem : UInt64 → UInt8}
    {inv : CpiInvocation} {innerCpi : VerifyCpiHandler} {cs : SvmState}
    (h : marshalCpiCalleeStateWith calleeProgId mem inv innerCpi = some cs)
    {off : Nat} (hoff : off < inv.dataLen.toNat) :
    cs.mem (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 + UInt64.ofNat off) =
      mem (inv.dataPtr + UInt64.ofNat off) := by
  obtain ⟨hB, hMem, _, _, _, _⟩ := marshalCpiCalleeStateWith_elim h
  have hv := marshalCpiCalleeState_valid_input h
  have hAfter : (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv)).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) :=
    hv.accPtr_toNat (Nat.le_refl _)
  have hNoWrap := hB.2.2
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hA8 : (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 8 := by
    rw [u64_add_toNat_noWrap (by rw [hAfter, h8]; omega), hAfter, h8]
  have hAddr : (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 + UInt64.ofNat off).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 8 + off := by
    rw [u64_add_ofNat_toNat_noWrap (by rw [hA8]; omega), hA8]
  rw [hMem]
  unfold marshalCpiCalleeMem; dsimp only; rw [hAddr]
  have h1 : ¬ (ACC_MEM_LO.toNat + 8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 8 + off < ACC_MEM_LO.toNat) := by omega
  have hSub : ACC_MEM_LO.toNat + 8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 8 + off - ACC_MEM_LO.toNat =
      8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 8 + off := by omega
  have h2 : ¬ (8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 8 + off < 8) := by omega
  have h3 : ¬ (8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 8 + off <
      8 + totalAccsBytes (cpiCalleeAccSpecs mem inv)) := by omega
  have h4 : ¬ (8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 8 + off <
      8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 8) := by omega
  have h5 : 8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 8 + off <
      8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 8 + inv.dataLen.toNat := by omega
  have h6 : 8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 8 + off -
      (8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 8) = off := by omega
  simp [h1, hSub, h2, h3, h4, h5, h6]

/-- The trailing 32-byte program ID in the marshaled callee state `cs` equals `calleeProgId`. -/
theorem marshalCpiCalleeState_progId {calleeProgId : Pubkey} {mem : UInt64 → UInt8}
    {inv : CpiInvocation} {innerCpi : VerifyCpiHandler} {cs : SvmState}
    (h : marshalCpiCalleeStateWith calleeProgId mem inv innerCpi = some cs) :
    readPubkey cs (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 + inv.dataLen) =
      calleeProgId := by
  obtain ⟨hB, hMem, _, _, _, _⟩ := marshalCpiCalleeStateWith_elim h
  have hv := marshalCpiCalleeState_valid_input h
  have hAfter : (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv)).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) :=
    hv.accPtr_toNat (Nat.le_refl _)
  have hNoWrap := hB.2.2
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hA8 : (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 8 := by
    rw [u64_add_toNat_noWrap (by rw [hAfter, h8]; omega), hAfter, h8]
  have hP : (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 + inv.dataLen).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 8 + inv.dataLen.toNat := by
    rw [u64_add_toNat_noWrap (by rw [hA8]; omega), hA8]
  exact cpi_readPubkey_of_pubkeyByte cs _ calleeProgId (by rw [hP]; omega) fun i hi => by
    rw [hMem]
    have hAddr : (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8 + inv.dataLen + UInt64.ofNat i).toNat =
        ACC_MEM_LO.toNat + 8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 8 + inv.dataLen.toNat + i := by
      rw [u64_add_ofNat_toNat_noWrap (by rw [hP]; omega), hP]
    unfold marshalCpiCalleeMem; dsimp only; rw [hAddr]
    have h1 : ¬ (ACC_MEM_LO.toNat + 8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 8 + inv.dataLen.toNat + i < ACC_MEM_LO.toNat) := by omega
    have hSub : ACC_MEM_LO.toNat + 8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 8 + inv.dataLen.toNat + i - ACC_MEM_LO.toNat =
        8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 8 + inv.dataLen.toNat + i := by omega
    have h2 : ¬ (8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 8 + inv.dataLen.toNat + i < 8) := by omega
    have h3 : ¬ (8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 8 + inv.dataLen.toNat + i <
        8 + totalAccsBytes (cpiCalleeAccSpecs mem inv)) := by omega
    have h4 : ¬ (8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 8 + inv.dataLen.toNat + i <
        8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 8) := by omega
    have h5 : ¬ (8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 8 + inv.dataLen.toNat + i <
        8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 8 + inv.dataLen.toNat) := by omega
    have h6 : 8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 8 + inv.dataLen.toNat + i <
        8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 8 + inv.dataLen.toNat + 32 := by omega
    have h7 : 8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 8 + inv.dataLen.toNat + i -
        (8 + totalAccsBytes (cpiCalleeAccSpecs mem inv) + 8 + inv.dataLen.toNat) = i := by omega
    simp [h1, hSub, h2, h3, h4, h5, h6, h7]

/-- 8-byte `UInt64` data readback from `marshalCpiCalleeState`. -/
theorem marshalCpiCalleeState_data_u64 {calleeProgId : Pubkey} {mem : UInt64 → UInt8}
    {inv : CpiInvocation} {innerCpi : VerifyCpiHandler} {cs : SvmState}
    (h : marshalCpiCalleeStateWith calleeProgId mem inv innerCpi = some cs)
    {k : Nat} (hk : k < inv.infos.length) {off : Nat}
    (hoff : off + 8 ≤ (inv.infos[k]'hk).dataLen.toNat)
    (hSrcNW : (inv.infos[k]'hk).dataPtr.toNat + off + 8 ≤ 2 ^ 64) :
    cs.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k) + UInt64.ofNat off) =
      memReadU64 mem ((inv.infos[k]'hk).dataPtr + UInt64.ofNat off) := by
  have hv := marshalCpiCalleeState_valid_input h
  obtain ⟨hB, _, _, _, _, _⟩ := marshalCpiCalleeStateWith_elim h
  have hk' : k < (cpiCalleeAccSpecs mem inv).length := by rw [cpiCalleeAccSpecs_length]; exact hk
  have hDsz := hB.2.1 (inv.infos[k]'hk) (List.getElem_mem hk)
  have hStrBd := accStride_bounds (inv.infos[k]'hk).dataLen hDsz
  have hStrEq : (cpiCalleeAccSpec mem inv (inv.infos[k]'hk)).stride =
      ((inv.infos[k]'hk).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := rfl
  have hTot := accOffsetNat_add_stride_le_total hk'
  rw [cpiCalleeAccSpecs_getElem mem inv hk, hStrEq] at hTot
  have hPk := hv.accPtr_toNat (Nat.le_of_lt hk')
  have hNoWrap := hB.2.2
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hDstNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k)).toNat + off + 8 ≤ 2 ^ 64 := by
    unfold AccountView.dataPtr
    rw [u64_add_toNat_noWrap (by rw [hPk, h88]; omega), hPk, h88]
    omega
  have hByte : ∀ i : Nat, i < 8 →
      cs.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k) + UInt64.ofNat off + UInt64.ofNat i) =
        mem ((inv.infos[k]'hk).dataPtr + UInt64.ofNat off + UInt64.ofNat i) := by
    intro i hi
    have hD : AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k) + UInt64.ofNat off + UInt64.ofNat i =
        AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k) + UInt64.ofNat (off + i) := by
      apply UInt64.toNat_inj.mp
      rw [u64_add_ofNat_toNat_noWrap (by rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega),
          u64_add_ofNat_toNat_noWrap (by omega), u64_add_ofNat_toNat_noWrap (by omega)]
      omega
    have hS : (inv.infos[k]'hk).dataPtr + UInt64.ofNat off + UInt64.ofNat i =
        (inv.infos[k]'hk).dataPtr + UInt64.ofNat (off + i) := by
      apply UInt64.toNat_inj.mp
      rw [u64_add_ofNat_toNat_noWrap (by rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega),
          u64_add_ofNat_toNat_noWrap (by omega), u64_add_ofNat_toNat_noWrap (by omega)]
      omega
    rw [hD, hS]
    exact marshalCpiCalleeState_data_byte h hk (by omega)
  let dp := AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) k) + UInt64.ofNat off
  let sp := (inv.infos[k]'hk).dataPtr + UInt64.ofNat off
  have h0 : cs.mem dp = mem sp := by simpa [dp, sp, u64_add_0] using hByte 0 (by decide)
  have h1 : cs.mem (dp + 1) = mem (sp + 1) := hByte 1 (by decide)
  have h2 : cs.mem (dp + 2) = mem (sp + 2) := hByte 2 (by decide)
  have h3 : cs.mem (dp + 3) = mem (sp + 3) := hByte 3 (by decide)
  have h4 : cs.mem (dp + 4) = mem (sp + 4) := hByte 4 (by decide)
  have h5 : cs.mem (dp + 4 + 1) = mem (sp + 4 + 1) := by
    rw [u64_add_assoc dp 4 1, u64_add_assoc sp 4 1]; exact hByte 5 (by decide)
  have h6 : cs.mem (dp + 4 + 2) = mem (sp + 4 + 2) := by
    rw [u64_add_assoc dp 4 2, u64_add_assoc sp 4 2]; exact hByte 6 (by decide)
  have h7 : cs.mem (dp + 4 + 3) = mem (sp + 4 + 3) := by
    rw [u64_add_assoc dp 4 3, u64_add_assoc sp 4 3]; exact hByte 7 (by decide)
  change cs.readU64 dp = memReadU64 mem sp
  unfold SvmState.readU64 SvmState.readU32 memReadU64 memReadU32
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

/-! ===========================================================================
    SECTION 2: WRITABLE-ONLY WRITEBACK (`commitCpiCalleeWritable`) & ISOLATION
    =========================================================================== -/

/-- Patch `len` bytes at `[dst, dst + len)` (in exact `Nat` coordinates) of `baseMem`
    by copying from `srcMem` starting at `src`. Leaves all bytes outside `inSpanNat dst len` untouched. -/
def memPatchRange (baseMem srcMem : UInt64 → UInt8) (dst src : UInt64) (len : Nat) :
    UInt64 → UInt8 :=
  fun a =>
    if dst.toNat ≤ a.toNat ∧ a.toNat < dst.toNat + len then
      srcMem (src + UInt64.ofNat (a.toNat - dst.toNat))
    else
      baseMem a

theorem memPatchRange_outside (baseMem srcMem : UInt64 → UInt8) (dst src x : UInt64) (len : Nat)
    (hx : ¬ inSpanNat dst len x) :
    memPatchRange baseMem srcMem dst src len x = baseMem x := by
  unfold memPatchRange
  unfold inSpanNat at hx
  simp [hx]

theorem memPatchRange_inside_of_lt (baseMem srcMem : UInt64 → UInt8) (dst src : UInt64)
    (len off : Nat) (hNW : dst.toNat + len ≤ 2 ^ 64) (hoff : off < len) :
    memPatchRange baseMem srcMem dst src len (dst + UInt64.ofNat off) =
      srcMem (src + UInt64.ofNat off) := by
  unfold memPatchRange
  have hA : (dst + UInt64.ofNat off).toNat = dst.toNat + off :=
    u64_add_ofNat_toNat_noWrap (by omega)
  rw [hA]
  have hIn : dst.toNat ≤ dst.toNat + off ∧ dst.toNat + off < dst.toNat + len := by omega
  simp only [hIn, and_self, ↓reduceIte, show dst.toNat + off - dst.toNat = off by omega]

/-- Commit one CPI account `info` (at callee slot `slotPtr`) from callee post-state `cs'`
    into `curMem`, enforcing Agave's exact writability (`cpiMetaAllowsWrite`) and ownership
    (`memEq32 origMem info.ownerPtr inv.progKeyPtr`) rules:
    - Read-only accounts (`cpiMetaAllowsWrite = false`): ZERO mutations.
    - Writable callee-owned accounts: commits updated data `[0..dataLen)` and updated lamports.
    - Writable non-callee-owned accounts: commits lamports ONLY if non-decreasing; ZERO data mutations. -/
def commitOneCpiAccount (origMem : UInt64 → UInt8) (inv : CpiInvocation) (cs' : SvmState)
    (slotPtr : Ptr) (info : CpiAccountInfo) (curMem : UInt64 → UInt8) : UInt64 → UInt8 :=
  if !cpiMetaAllowsWrite origMem inv info then
    curMem
  else
    let isOwned := memEq32 origMem info.ownerPtr inv.progKeyPtr
    let newLam  := cs'.readU64 (slotPtr + ABI.accLamportsOffset)
    let m1 :=
      if isOwned then
        memPatchRange curMem cs'.mem info.dataPtr (AccountView.dataPtr slotPtr) info.dataLen.toNat
      else
        curMem
    let lamAllowed := isOwned || decide ((memReadU64 origMem info.lamportsPtr).toNat ≤ newLam.toNat)
    if lamAllowed && decide (info.lamportsPtr.toNat + 8 ≤ 2 ^ 64) then
      memWriteU64 m1 info.lamportsPtr newLam
    else
      m1

/-- Sequential writeback loop over `infos` starting at callee slot index `idx`. -/
def commitCpiCalleeWritableGo (origMem : UInt64 → UInt8) (inv : CpiInvocation)
    (specs : List SerializedAccSpec) (cs' : SvmState) :
    Nat → List CpiAccountInfo → (UInt64 → UInt8) → (UInt64 → UInt8)
  | _, [], curMem => curMem
  | idx, info :: rest, curMem =>
    let slotPtr := accPtr ACC_MEM_LO specs idx
    let nextMem := commitOneCpiAccount origMem inv cs' slotPtr info curMem
    commitCpiCalleeWritableGo origMem inv specs cs' (idx + 1) rest nextMem

/-- **Concrete Agave Writable Writeback (`commitCpiCalleeWritable`)**:
    Commits ONLY `cpiMetaAllowsWrite`-writable accounts from callee post-state `cs'` back into
    caller memory `origMem` while strictly enforcing Agave ownership & non-debit lamport rules. -/
def commitCpiCalleeWritable (origMem : UInt64 → UInt8) (inv : CpiInvocation)
    (cs' : SvmState) : UInt64 → UInt8 :=
  commitCpiCalleeWritableGo origMem inv (cpiCalleeAccSpecs origMem inv) cs' 0 inv.infos origMem

private theorem commitOneCpiAccount_outside (origMem : UInt64 → UInt8) (inv : CpiInvocation)
    (cs' : SvmState) (slotPtr : Ptr) (info : CpiAccountInfo) (curMem : UInt64 → UInt8) (x : UInt64)
    (hDataOut : cpiMetaAllowsWrite origMem inv info = true →
      memEq32 origMem info.ownerPtr inv.progKeyPtr = true →
      ¬ inSpanNat info.dataPtr info.dataLen.toNat x)
    (hLamOut : cpiMetaAllowsWrite origMem inv info = true →
      ¬ inSpan info.lamportsPtr 8 x) :
    commitOneCpiAccount origMem inv cs' slotPtr info curMem x = curMem x := by
  unfold commitOneCpiAccount
  cases hW : cpiMetaAllowsWrite origMem inv info with
  | false => simp
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hM1 : (if memEq32 origMem info.ownerPtr inv.progKeyPtr = true then
        memPatchRange curMem cs'.mem info.dataPtr (AccountView.dataPtr slotPtr) info.dataLen.toNat
      else curMem) x = curMem x := by
      cases hOwn : memEq32 origMem info.ownerPtr inv.progKeyPtr with
      | false => rfl
      | true =>
        simp only [↓reduceIte]
        exact memPatchRange_outside curMem cs'.mem info.dataPtr (AccountView.dataPtr slotPtr) x
          info.dataLen.toNat (hDataOut hW hOwn)
    split
    · rename_i hLamCond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hLamCond
      rw [memWriteU64_outside _ info.lamportsPtr x _ hLamCond.2 (hLamOut hW)]
      exact hM1
    · exact hM1

private theorem commitCpiCalleeWritableGo_outside (origMem : UInt64 → UInt8) (inv : CpiInvocation)
    (specs : List SerializedAccSpec) (cs' : SvmState) (x : UInt64) :
    ∀ (idx : Nat) (infos : List CpiAccountInfo) (curMem : UInt64 → UInt8),
      (∀ info ∈ infos, cpiMetaAllowsWrite origMem inv info = true →
        memEq32 origMem info.ownerPtr inv.progKeyPtr = true →
        ¬ inSpanNat info.dataPtr info.dataLen.toNat x) →
      (∀ info ∈ infos, cpiMetaAllowsWrite origMem inv info = true →
        ¬ inSpan info.lamportsPtr 8 x) →
      commitCpiCalleeWritableGo origMem inv specs cs' idx infos curMem x = curMem x := by
  intro idx infos
  induction infos generalizing idx with
  | nil => intro curMem _ _; rfl
  | cons info rest ih =>
    intro curMem hData hLam
    unfold commitCpiCalleeWritableGo
    rw [ih (idx + 1) _
          (fun i hi => hData i (List.mem_cons_of_mem info hi))
          (fun i hi => hLam i (List.mem_cons_of_mem info hi))]
    exact commitOneCpiAccount_outside origMem inv cs' _ info curMem x
      (hData info List.mem_cons_self) (hLam info List.mem_cons_self)

/-- **Universal Frame Theorem for `commitCpiCalleeWritable`**:
    Every byte `x` outside all writable callee-owned `info.dataPtr[0..dataLen)` spans and all
    writable `info.lamportsPtr[0..8)` spans is unconditionally UNCHANGED! -/
theorem commitCpiCalleeWritable_preserves_outside (origMem : UInt64 → UInt8) (inv : CpiInvocation)
    (cs' : SvmState) (x : UInt64)
    (hDataOut : ∀ info ∈ inv.infos, cpiMetaAllowsWrite origMem inv info = true →
      memEq32 origMem info.ownerPtr inv.progKeyPtr = true →
      ¬ inSpanNat info.dataPtr info.dataLen.toNat x)
    (hLamOut : ∀ info ∈ inv.infos, cpiMetaAllowsWrite origMem inv info = true →
      ¬ inSpan info.lamportsPtr 8 x) :
    commitCpiCalleeWritable origMem inv cs' x = origMem x :=
  commitCpiCalleeWritableGo_outside origMem inv (cpiCalleeAccSpecs origMem inv) cs' x 0 inv.infos
    origMem hDataOut hLamOut

private theorem memReadU64_eq_of_8bytes_ptrs {m1 m2 : UInt64 → UInt8} {p1 p2 : UInt64}
    (hb : ∀ k : Nat, k < 8 → m1 (p1 + UInt64.ofNat k) = m2 (p2 + UInt64.ofNat k)) :
    memReadU64 m1 p1 = memReadU64 m2 p2 := by
  have h0 : m1 p1 = m2 p2 := by simpa [u64_add_0] using hb 0 (by decide)
  have h1 : m1 (p1 + 1) = m2 (p2 + 1) := hb 1 (by decide)
  have h2 : m1 (p1 + 2) = m2 (p2 + 2) := hb 2 (by decide)
  have h3 : m1 (p1 + 3) = m2 (p2 + 3) := hb 3 (by decide)
  have h4 : m1 (p1 + 4) = m2 (p2 + 4) := hb 4 (by decide)
  have h5 : m1 (p1 + 4 + 1) = m2 (p2 + 4 + 1) := by
    rw [u64_add_assoc p1 4 1, u64_add_assoc p2 4 1]; exact hb 5 (by decide)
  have h6 : m1 (p1 + 4 + 2) = m2 (p2 + 4 + 2) := by
    rw [u64_add_assoc p1 4 2, u64_add_assoc p2 4 2]; exact hb 6 (by decide)
  have h7 : m1 (p1 + 4 + 3) = m2 (p2 + 4 + 3) := by
    rw [u64_add_assoc p1 4 3, u64_add_assoc p2 4 3]; exact hb 7 (by decide)
  unfold memReadU64 memReadU32
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

private theorem memReadU64_eq_of_8bytes {m1 m2 : UInt64 → UInt8} {p : UInt64}
    (hb : ∀ k : Nat, k < 8 → m1 (p + UInt64.ofNat k) = m2 (p + UInt64.ofNat k)) :
    memReadU64 m1 p = memReadU64 m2 p :=
  memReadU64_eq_of_8bytes_ptrs hb

private theorem commitCpiCalleeWritableGo_lamports_non_decreasing
    (origMem : UInt64 → UInt8) (inv : CpiInvocation) (specs : List SerializedAccSpec)
    (cs' : SvmState) (lamPtr : UInt64) :
    ∀ (idx : Nat) (infos : List CpiAccountInfo) (curMem : UInt64 → UInt8),
      (memReadU64 origMem lamPtr).toNat ≤ (memReadU64 curMem lamPtr).toNat →
      (∀ info' ∈ infos, cpiMetaAllowsWrite origMem inv info' = true →
        memEq32 origMem info'.ownerPtr inv.progKeyPtr = true →
        ∀ k : Nat, k < 8 → ¬ inSpanNat info'.dataPtr info'.dataLen.toNat (lamPtr + UInt64.ofNat k)) →
      (∀ info' ∈ infos, cpiMetaAllowsWrite origMem inv info' = true →
        info'.lamportsPtr ≠ lamPtr →
        ∀ k : Nat, k < 8 → ¬ inSpan info'.lamportsPtr 8 (lamPtr + UInt64.ofNat k)) →
      (∀ info' ∈ infos, cpiMetaAllowsWrite origMem inv info' = true →
        info'.lamportsPtr = lamPtr → memEq32 origMem info'.ownerPtr inv.progKeyPtr = false) →
      (memReadU64 origMem lamPtr).toNat ≤
        (memReadU64 (commitCpiCalleeWritableGo origMem inv specs cs' idx infos curMem) lamPtr).toNat := by
  intro idx infos
  induction infos generalizing idx with
  | nil => intro curMem hLe _ _ _; exact hLe
  | cons info' rest ih =>
    intro curMem hLe hDisjOwn hDisjOther hSameNotOwn
    unfold commitCpiCalleeWritableGo
    apply ih (idx + 1) _ _
      (fun i hi => hDisjOwn i (List.mem_cons_of_mem info' hi))
      (fun i hi => hDisjOther i (List.mem_cons_of_mem info' hi))
      (fun i hi => hSameNotOwn i (List.mem_cons_of_mem info' hi))
    unfold commitOneCpiAccount
    cases hW : cpiMetaAllowsWrite origMem inv info' with
    | false => simp [hLe]
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      let m1 := if memEq32 origMem info'.ownerPtr inv.progKeyPtr = true then
        memPatchRange curMem cs'.mem info'.dataPtr (AccountView.dataPtr (accPtr ACC_MEM_LO specs idx)) info'.dataLen.toNat
      else curMem
      have hM1Eq : memReadU64 m1 lamPtr = memReadU64 curMem lamPtr := by
        apply memReadU64_eq_of_8bytes; intro k hk
        dsimp only [m1]
        cases hOwn : memEq32 origMem info'.ownerPtr inv.progKeyPtr with
        | false => rfl
        | true =>
          simp only [↓reduceIte]
          exact memPatchRange_outside curMem cs'.mem info'.dataPtr _ _ info'.dataLen.toNat
            (hDisjOwn info' List.mem_cons_self hW hOwn k hk)
      split
      · rename_i hLamCond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hLamCond
        by_cases hSame : info'.lamportsPtr = lamPtr
        · have hNotOwn := hSameNotOwn info' List.mem_cons_self hW hSame
          rw [hNotOwn, Bool.false_or, decide_eq_true_eq, hSame] at hLamCond
          rw [hSame, memReadU64_writeU64_same]
          exact hLamCond.1
        · have hEq : memReadU64 (memWriteU64 m1 info'.lamportsPtr
              (cs'.readU64 (accPtr ACC_MEM_LO specs idx + ABI.accLamportsOffset))) lamPtr =
              memReadU64 m1 lamPtr := by
            apply memReadU64_eq_of_8bytes; intro k hk
            exact memWriteU64_outside m1 info'.lamportsPtr (lamPtr + UInt64.ofNat k) _
              hLamCond.2 (hDisjOther info' List.mem_cons_self hW hSame k hk)
          rw [hEq, hM1Eq]; exact hLe
      · change (memReadU64 origMem lamPtr).toNat ≤ (memReadU64 m1 lamPtr).toNat
        rw [hM1Eq]; exact hLe

/-- Exact byte readback through `commitCpiCalleeWritableGo` at index `i` (with later writable infos
    not overlapping the target address). -/
private theorem commitCpiCalleeWritableGo_data_byte (origMem : UInt64 → UInt8) (inv : CpiInvocation)
    (specs : List SerializedAccSpec) (cs' : SvmState) :
    ∀ (idx : Nat) (infos : List CpiAccountInfo) (curMem : UInt64 → UInt8)
      (i : Nat) (hi : i < infos.length) (off : Nat),
      cpiMetaAllowsWrite origMem inv (infos[i]'hi) = true →
      memEq32 origMem (infos[i]'hi).ownerPtr inv.progKeyPtr = true →
      (infos[i]'hi).dataPtr.toNat + (infos[i]'hi).dataLen.toNat ≤ 2 ^ 64 →
      off < (infos[i]'hi).dataLen.toNat →
      ¬ inSpan (infos[i]'hi).lamportsPtr 8 ((infos[i]'hi).dataPtr + UInt64.ofNat off) →
      (∀ (j : Nat) (hj : j < infos.length), i < j →
        cpiMetaAllowsWrite origMem inv (infos[j]'hj) = true →
        ¬ inSpan (infos[j]'hj).lamportsPtr 8 ((infos[i]'hi).dataPtr + UInt64.ofNat off) ∧
        (memEq32 origMem (infos[j]'hj).ownerPtr inv.progKeyPtr = true →
          ¬ inSpanNat (infos[j]'hj).dataPtr (infos[j]'hj).dataLen.toNat ((infos[i]'hi).dataPtr + UInt64.ofNat off))) →
      commitCpiCalleeWritableGo origMem inv specs cs' idx infos curMem ((infos[i]'hi).dataPtr + UInt64.ofNat off) =
        cs'.mem (AccountView.dataPtr (accPtr ACC_MEM_LO specs (idx + i)) + UInt64.ofNat off) := by
  intro idx infos
  induction infos generalizing idx with
  | nil => intro _ i hi; simp at hi
  | cons info0 rest ih =>
    intro curMem i hi off hW hOwn hNW hoff hSelfLam hLater
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, Nat.add_zero] at hW hOwn hNW hoff hSelfLam hLater ⊢
      unfold commitCpiCalleeWritableGo
      dsimp only
      have hRest : commitCpiCalleeWritableGo origMem inv specs cs' (idx + 1) rest
          (commitOneCpiAccount origMem inv cs' (accPtr ACC_MEM_LO specs idx) info0 curMem)
          (info0.dataPtr + UInt64.ofNat off) =
          commitOneCpiAccount origMem inv cs' (accPtr ACC_MEM_LO specs idx) info0 curMem
            (info0.dataPtr + UInt64.ofNat off) := by
        apply commitCpiCalleeWritableGo_outside
        · intro infoJ hMemJ hWJ hOwnJ
          obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem hMemJ
          exact (hLater (j' + 1) (Nat.succ_lt_succ hj') (Nat.zero_lt_succ _) hWJ).2 hOwnJ
        · intro infoJ hMemJ hWJ
          obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem hMemJ
          exact (hLater (j' + 1) (Nat.succ_lt_succ hj') (Nat.zero_lt_succ _) hWJ).1
      rw [hRest]
      unfold commitOneCpiAccount
      simp only [hW, hOwn, Bool.not_true, Bool.false_eq_true, Bool.true_or, Bool.true_and, ↓reduceIte]
      split
      · rename_i hLamNW
        rw [memWriteU64_outside _ info0.lamportsPtr _ _ (of_decide_eq_true hLamNW) hSelfLam]
        exact memPatchRange_inside_of_lt curMem cs'.mem info0.dataPtr _ info0.dataLen.toNat off hNW hoff
      · exact memPatchRange_inside_of_lt curMem cs'.mem info0.dataPtr _ info0.dataLen.toNat off hNW hoff
    | succ i' =>
      have hi' : i' < rest.length := by simpa using hi
      simp only [List.getElem_cons_succ] at hW hOwn hNW hoff hSelfLam hLater ⊢
      unfold commitCpiCalleeWritableGo
      dsimp only
      rw [show idx + (i' + 1) = idx + 1 + i' by omega]
      exact ih (idx + 1) _ i' hi' off hW hOwn hNW hoff hSelfLam fun j hj hlt hWJ =>
        hLater (j + 1) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hlt) hWJ

/-- **Exact Data-Byte Readback for `commitCpiCalleeWritable`**:
    For any writable callee-owned account `i < inv.infos.length` whose data byte at `off < dataLen`
    does not overlap its own lamports or any later writable account `j > i`, reading `proposedMem`
    at `info.dataPtr + off` returns the EXACT byte written by the callee in `cs'.mem`! -/
theorem commitCpiCalleeWritable_data_byte (origMem : UInt64 → UInt8) (inv : CpiInvocation)
    (cs' : SvmState) {i : Nat} (hi : i < inv.infos.length) (off : Nat)
    (hW : cpiMetaAllowsWrite origMem inv (inv.infos[i]'hi) = true)
    (hOwn : memEq32 origMem (inv.infos[i]'hi).ownerPtr inv.progKeyPtr = true)
    (hNW : (inv.infos[i]'hi).dataPtr.toNat + (inv.infos[i]'hi).dataLen.toNat ≤ 2 ^ 64)
    (hoff : off < (inv.infos[i]'hi).dataLen.toNat)
    (hSelfLam : ¬ inSpan (inv.infos[i]'hi).lamportsPtr 8 ((inv.infos[i]'hi).dataPtr + UInt64.ofNat off))
    (hLater : ∀ (j : Nat) (hj : j < inv.infos.length), i < j →
      cpiMetaAllowsWrite origMem inv (inv.infos[j]'hj) = true →
      ¬ inSpan (inv.infos[j]'hj).lamportsPtr 8 ((inv.infos[i]'hi).dataPtr + UInt64.ofNat off) ∧
      (memEq32 origMem (inv.infos[j]'hj).ownerPtr inv.progKeyPtr = true →
        ¬ inSpanNat (inv.infos[j]'hj).dataPtr (inv.infos[j]'hj).dataLen.toNat
            ((inv.infos[i]'hi).dataPtr + UInt64.ofNat off))) :
    commitCpiCalleeWritable origMem inv cs' ((inv.infos[i]'hi).dataPtr + UInt64.ofNat off) =
      cs'.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs origMem inv) i) + UInt64.ofNat off) := by
  have h := commitCpiCalleeWritableGo_data_byte origMem inv (cpiCalleeAccSpecs origMem inv) cs'
    0 inv.infos origMem i hi off hW hOwn hNW hoff hSelfLam hLater
  rw [Nat.zero_add] at h
  exact h

/-- **Exact `UInt64` Data Readback for `commitCpiCalleeWritable`**:
    8-byte `memReadU64` lift of `commitCpiCalleeWritable_data_byte`. -/
theorem commitCpiCalleeWritable_data_u64 (origMem : UInt64 → UInt8) (inv : CpiInvocation)
    (cs' : SvmState) {i : Nat} (hi : i < inv.infos.length) (off : Nat)
    (hW : cpiMetaAllowsWrite origMem inv (inv.infos[i]'hi) = true)
    (hOwn : memEq32 origMem (inv.infos[i]'hi).ownerPtr inv.progKeyPtr = true)
    (hNW : (inv.infos[i]'hi).dataPtr.toNat + (inv.infos[i]'hi).dataLen.toNat ≤ 2 ^ 64)
    (hSlotNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs origMem inv) i)).toNat + off + 8 ≤ 2 ^ 64)
    (hoff : off + 8 ≤ (inv.infos[i]'hi).dataLen.toNat)
    (hSelfLam : ∀ k : Nat, k < 8 →
      ¬ inSpan (inv.infos[i]'hi).lamportsPtr 8 ((inv.infos[i]'hi).dataPtr + UInt64.ofNat (off + k)))
    (hLater : ∀ (j : Nat) (hj : j < inv.infos.length), i < j →
      cpiMetaAllowsWrite origMem inv (inv.infos[j]'hj) = true →
      ∀ k : Nat, k < 8 →
        ¬ inSpan (inv.infos[j]'hj).lamportsPtr 8 ((inv.infos[i]'hi).dataPtr + UInt64.ofNat (off + k)) ∧
        (memEq32 origMem (inv.infos[j]'hj).ownerPtr inv.progKeyPtr = true →
          ¬ inSpanNat (inv.infos[j]'hj).dataPtr (inv.infos[j]'hj).dataLen.toNat
              ((inv.infos[i]'hi).dataPtr + UInt64.ofNat (off + k)))) :
    memReadU64 (commitCpiCalleeWritable origMem inv cs') ((inv.infos[i]'hi).dataPtr + UInt64.ofNat off) =
      cs'.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs origMem inv) i) + UInt64.ofNat off) := by
  rw [← memReadU64_eq_readU64]
  apply memReadU64_eq_of_8bytes_ptrs
  intro k hk
  have hD : (inv.infos[i]'hi).dataPtr + UInt64.ofNat off + UInt64.ofNat k =
      (inv.infos[i]'hi).dataPtr + UInt64.ofNat (off + k) := by
    apply UInt64.toNat_inj.mp
    rw [u64_add_ofNat_toNat_noWrap (by rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega),
        u64_add_ofNat_toNat_noWrap (by omega), u64_add_ofNat_toNat_noWrap (by omega)]
    omega
  have hS : AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs origMem inv) i) + UInt64.ofNat off + UInt64.ofNat k =
      AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs origMem inv) i) + UInt64.ofNat (off + k) := by
    apply UInt64.toNat_inj.mp
    rw [u64_add_ofNat_toNat_noWrap (by rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega),
        u64_add_ofNat_toNat_noWrap (by omega), u64_add_ofNat_toNat_noWrap (by omega)]
    omega
  rw [hD, hS]
  exact commitCpiCalleeWritable_data_byte origMem inv cs' hi (off + k) hW hOwn hNW (by omega)
    (hSelfLam k hk) (fun j hj hlt hWJ => hLater j hj hlt hWJ k hk)

private theorem commitCpiCalleeWritableGo_lamports_u64 (origMem : UInt64 → UInt8) (inv : CpiInvocation)
    (specs : List SerializedAccSpec) (cs' : SvmState) :
    ∀ (idx : Nat) (infos : List CpiAccountInfo) (curMem : UInt64 → UInt8)
      (i : Nat) (hi : i < infos.length),
      cpiMetaAllowsWrite origMem inv (infos[i]'hi) = true →
      memEq32 origMem (infos[i]'hi).ownerPtr inv.progKeyPtr = true →
      (infos[i]'hi).lamportsPtr.toNat + 8 ≤ 2 ^ 64 →
      (∀ (j : Nat) (hj : j < infos.length), i < j →
        cpiMetaAllowsWrite origMem inv (infos[j]'hj) = true →
        ∀ k : Nat, k < 8 →
          ¬ inSpan (infos[j]'hj).lamportsPtr 8 ((infos[i]'hi).lamportsPtr + UInt64.ofNat k) ∧
          (memEq32 origMem (infos[j]'hj).ownerPtr inv.progKeyPtr = true →
            ¬ inSpanNat (infos[j]'hj).dataPtr (infos[j]'hj).dataLen.toNat ((infos[i]'hi).lamportsPtr + UInt64.ofNat k))) →
      memReadU64 (commitCpiCalleeWritableGo origMem inv specs cs' idx infos curMem) (infos[i]'hi).lamportsPtr =
        cs'.readU64 (accPtr ACC_MEM_LO specs (idx + i) + ABI.accLamportsOffset) := by
  intro idx infos
  induction infos generalizing idx with
  | nil => intro _ i hi; simp at hi
  | cons info0 rest ih =>
    intro curMem i hi hW hOwn hNW hLater
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, Nat.add_zero] at hW hOwn hNW hLater ⊢
      unfold commitCpiCalleeWritableGo
      dsimp only
      have hRest : memReadU64 (commitCpiCalleeWritableGo origMem inv specs cs' (idx + 1) rest
          (commitOneCpiAccount origMem inv cs' (accPtr ACC_MEM_LO specs idx) info0 curMem)) info0.lamportsPtr =
          memReadU64 (commitOneCpiAccount origMem inv cs' (accPtr ACC_MEM_LO specs idx) info0 curMem)
            info0.lamportsPtr := by
        apply memReadU64_eq_of_8bytes; intro k hk
        apply commitCpiCalleeWritableGo_outside
        · intro infoJ hMemJ hWJ hOwnJ
          obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem hMemJ
          exact (hLater (j' + 1) (Nat.succ_lt_succ hj') (Nat.zero_lt_succ _) hWJ k hk).2 hOwnJ
        · intro infoJ hMemJ hWJ
          obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem hMemJ
          exact (hLater (j' + 1) (Nat.succ_lt_succ hj') (Nat.zero_lt_succ _) hWJ k hk).1
      rw [hRest]
      unfold commitOneCpiAccount
      simp only [hW, hOwn, hNW, Bool.not_true, Bool.false_eq_true, Bool.true_or, Bool.true_and,
        decide_true, ↓reduceIte]
      exact memReadU64_writeU64_same _ info0.lamportsPtr _
    | succ i' =>
      have hi' : i' < rest.length := by simpa using hi
      simp only [List.getElem_cons_succ] at hW hOwn hNW hLater ⊢
      unfold commitCpiCalleeWritableGo
      dsimp only
      rw [show idx + (i' + 1) = idx + 1 + i' by omega]
      exact ih (idx + 1) _ i' hi' hW hOwn hNW fun j hj hlt hWJ k hk =>
        hLater (j + 1) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hlt) hWJ k hk

/-- **Exact Lamports Readback for `commitCpiCalleeWritable`**:
    For any writable callee-owned account `i < inv.infos.length` not overlapped by later writable
    infos, `memReadU64 (commitCpiCalleeWritable origMem inv cs') info.lamportsPtr` equals
    `cs'.readU64 (accPtr ACC_MEM_LO specs i + ABI.accLamportsOffset)`. -/
theorem commitCpiCalleeWritable_lamports_u64 (origMem : UInt64 → UInt8) (inv : CpiInvocation)
    (cs' : SvmState) {i : Nat} (hi : i < inv.infos.length)
    (hW : cpiMetaAllowsWrite origMem inv (inv.infos[i]'hi) = true)
    (hOwn : memEq32 origMem (inv.infos[i]'hi).ownerPtr inv.progKeyPtr = true)
    (hNW : (inv.infos[i]'hi).lamportsPtr.toNat + 8 ≤ 2 ^ 64)
    (hLater : ∀ (j : Nat) (hj : j < inv.infos.length), i < j →
      cpiMetaAllowsWrite origMem inv (inv.infos[j]'hj) = true →
      ∀ k : Nat, k < 8 →
        ¬ inSpan (inv.infos[j]'hj).lamportsPtr 8 ((inv.infos[i]'hi).lamportsPtr + UInt64.ofNat k) ∧
        (memEq32 origMem (inv.infos[j]'hj).ownerPtr inv.progKeyPtr = true →
          ¬ inSpanNat (inv.infos[j]'hj).dataPtr (inv.infos[j]'hj).dataLen.toNat
              ((inv.infos[i]'hi).lamportsPtr + UInt64.ofNat k))) :
    memReadU64 (commitCpiCalleeWritable origMem inv cs') (inv.infos[i]'hi).lamportsPtr =
      cs'.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs origMem inv) i + ABI.accLamportsOffset) := by
  have h := commitCpiCalleeWritableGo_lamports_u64 origMem inv (cpiCalleeAccSpecs origMem inv) cs'
    0 inv.infos origMem i hi hW hOwn hNW hLater
  rw [Nat.zero_add] at h
  exact h

/-! ===========================================================================
    SECTION 3: CALLEE-LINKED `VerifyCpiHandler` & ZERO-ASSUMPTION BRIDGE
    =========================================================================== -/

theorem memEq32_iff_memReadPubkey (mem : UInt64 → UInt8) (p1 p2 : UInt64) :
    memEq32 mem p1 p2 = true ↔ memReadPubkey mem p1 = memReadPubkey mem p2 :=
  memEq32_iff_readPubkey { SvmState.empty with mem := mem } p1 p2

theorem decodeCpiMetas_length (mem : UInt64 → UInt8) (metasPtr : UInt64) :
    ∀ n : Nat, (decodeCpiMetas mem metasPtr n).length = n
  | 0 => rfl
  | k + 1 => by simp [decodeCpiMetas, decodeCpiMetas_length mem (metasPtr + 16) k]

/-- Check one CPI `SolAccountMeta` against the corresponding `SolAccountInfo` at the same index:
    1. Exact pubkey match (`memEq32 mem info.keyPtr m.pubkeyPtr`).
    2. No writable privilege escalation (`!m.isWritable || info.isWritable`).
    3. No signer privilege escalation (`!m.isSigner || info.isSigner || cpiSignedBySeeds ...`). -/
def cpiMetaMatchesInfo (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (m : CpiAccountMeta) (info : CpiAccountInfo) : Bool :=
  memEq32 mem info.keyPtr m.pubkeyPtr &&
  (!m.isWritable || info.isWritable) &&
  (!m.isSigner || info.isSigner ||
    cpiSignedBySeeds mem inv.callerProgramId info.keyPtr inv.seedsPtr inv.seedsLen)

/-- Elementwise check that decoded `AccountMeta`s match `AccountInfo`s in exact order, keys,
    and privilege compatibility. -/
def cpiMetaListMatchesInfos (mem : UInt64 → UInt8) (inv : CpiInvocation) :
    List CpiAccountMeta → List CpiAccountInfo → Bool
  | [], [] => true
  | m :: ms, info :: infos =>
    cpiMetaMatchesInfo mem inv m info && cpiMetaListMatchesInfos mem inv ms infos
  | _, _ => false

/-- Agave CPI `AccountMeta` vs `AccountInfo` order, key, and privilege-compatibility check:
    enforces signer-seed bounds, meta-array bounds (`≤ 255`, non-null when non-empty),
    exact list length equality, exact positional pubkey equality, and no writable/signer escalation. -/
def cpiMetasMatchInfos (mem : UInt64 → UInt8) (inv : CpiInvocation) : Bool :=
  if inv.seedsLen > MAX_CPI_SIGNERS || (inv.seedsLen != 0 && inv.seedsPtr == 0) then false
  else if inv.metasLen > 255 || (inv.metasLen != 0 && inv.metasPtr == 0) then false
  else
    let metas := decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat
    cpiMetaListMatchesInfos mem inv metas inv.infos

theorem cpiMetaListMatchesInfos_eq_true_iff (mem : UInt64 → UInt8) (inv : CpiInvocation) :
    ∀ (ms : List CpiAccountMeta) (infos : List CpiAccountInfo),
      cpiMetaListMatchesInfos mem inv ms infos = true ↔
        ms.length = infos.length ∧
        ∀ (i : Nat) (hm : i < ms.length) (hi : i < infos.length),
          cpiMetaMatchesInfo mem inv (ms[i]'hm) (infos[i]'hi) = true
  | [], [] => by simp [cpiMetaListMatchesInfos]
  | [], _ :: _ => by simp [cpiMetaListMatchesInfos]
  | _ :: _, [] => by simp [cpiMetaListMatchesInfos]
  | m :: ms, info :: infos => by
    have ih := cpiMetaListMatchesInfos_eq_true_iff mem inv ms infos
    unfold cpiMetaListMatchesInfos
    rw [Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hHead, hLen, hTail⟩
      refine ⟨by simp [hLen], fun i hm hi => ?_⟩
      cases i with
      | zero => exact hHead
      | succ i' => exact hTail i' (Nat.lt_of_succ_lt_succ hm) (Nat.lt_of_succ_lt_succ hi)
    · rintro ⟨hLen, hAll⟩
      have hLen' : ms.length = infos.length := by simpa using hLen
      refine ⟨hAll 0 (by simp) (by simp), hLen', fun i hm hi =>
        hAll (i + 1) (Nat.succ_lt_succ hm) (Nat.succ_lt_succ hi)⟩

theorem cpiMetasMatchInfos_eq_true_iff (mem : UInt64 → UInt8) (inv : CpiInvocation) :
    cpiMetasMatchInfos mem inv = true ↔
      inv.seedsLen ≤ MAX_CPI_SIGNERS ∧
      (inv.seedsLen ≠ 0 → inv.seedsPtr ≠ 0) ∧
      inv.metasLen ≤ 255 ∧
      (inv.metasLen ≠ 0 → inv.metasPtr ≠ 0) ∧
      inv.metasLen.toNat = inv.infos.length ∧
      ∀ (i : Nat) (hm : i < (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat).length)
        (hi : i < inv.infos.length),
        cpiMetaMatchesInfo mem inv
          ((decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat)[i]'hm)
          (inv.infos[i]'hi) = true := by
  unfold cpiMetasMatchInfos
  by_cases hSeed : (inv.seedsLen > MAX_CPI_SIGNERS || (inv.seedsLen != 0 && inv.seedsPtr == 0)) = true
  · simp only [hSeed, ↓reduceIte]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at hSeed
    constructor
    · intro h; cases h
    · rintro ⟨h1, h2, _⟩
      rcases hSeed with hGt | ⟨hNe, hZero⟩
      · exact absurd (UInt64.not_lt.mpr h1) (by simpa [GT.gt] using hGt)
      · exact absurd hZero (h2 hNe)
  · simp only [hSeed, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq,
      not_or, not_and] at hSeed
    by_cases hMeta : (inv.metasLen > 255 || (inv.metasLen != 0 && inv.metasPtr == 0)) = true
    · simp only [hMeta, ↓reduceIte]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at hMeta
      constructor
      · intro h; cases h
      · rintro ⟨_, _, h3, h4, _⟩
        rcases hMeta with hGt | ⟨hNe, hZero⟩
        · exact absurd (UInt64.not_lt.mpr h3) (by simpa [GT.gt] using hGt)
        · exact absurd hZero (h4 hNe)
    · simp only [hMeta, Bool.false_eq_true, ↓reduceIte]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq,
        not_or, not_and] at hMeta
      rw [cpiMetaListMatchesInfos_eq_true_iff]
      rw (occs := .pos [1]) [decodeCpiMetas_length]
      have hSeedOk : inv.seedsLen ≤ MAX_CPI_SIGNERS ∧ (inv.seedsLen ≠ 0 → inv.seedsPtr ≠ 0) :=
        ⟨UInt64.not_lt.mp (by simpa [GT.gt] using hSeed.1), hSeed.2⟩
      have hMetaOk : inv.metasLen ≤ 255 ∧ (inv.metasLen ≠ 0 → inv.metasPtr ≠ 0) :=
        ⟨UInt64.not_lt.mp (by simpa [GT.gt] using hMeta.1), hMeta.2⟩
      exact ⟨fun h => ⟨hSeedOk.1, hSeedOk.2, hMetaOk.1, hMetaOk.2, h⟩, fun h => h.2.2.2.2⟩

/-- When `cpiMetasMatchInfos mem inv = true`, the marshaled callee `SerializedAccSpec` list
    has the EXACT same pubkeys in the EXACT same order and count as `decodeCpiMetas`. -/
theorem cpiMetasMatchInfos_keys_eq (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (hMatch : cpiMetasMatchInfos mem inv = true) :
    (cpiCalleeAccSpecs mem inv).map (·.key) =
      (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat).map (fun m => memReadPubkey mem m.pubkeyPtr) := by
  obtain ⟨_, _, _, _, hLen, hAll⟩ := (cpiMetasMatchInfos_eq_true_iff mem inv).mp hMatch
  have hDecLen : (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat).length = inv.infos.length := by
    rw [decodeCpiMetas_length, hLen]
  apply List.ext_getElem
  · simp [cpiCalleeAccSpecs_length, hDecLen]
  · intro i h1 h2
    have hi : i < inv.infos.length := by simpa [cpiCalleeAccSpecs_length] using h1
    have hm : i < (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat).length := by
      rw [hDecLen]; exact hi
    have hPair := hAll i hm hi
    unfold cpiMetaMatchesInfo at hPair
    simp only [Bool.and_eq_true] at hPair
    have hKeyEq := (memEq32_iff_memReadPubkey mem _ _).mp hPair.1.1
    simp [cpiCalleeAccSpecs, cpiCalleeAccSpec, hKeyEq]

/-- **Concrete Callee-Linked `VerifyCpiHandler` (`calleeLinkedCpiHandler`)**:
    When a CPI invokes `calleeProgId`, FIRST verifies `cpiMetasMatchInfos mem inv` (exact
    count, exact positional pubkey order, and compatible writable/signer privileges against
    the CPI instruction's `AccountMeta` list), THEN marshals `(mem, inv)` via
    `marshalCpiCalleeState`, executes the real `calleeEntry : SolanaM UInt64`, and on `.ok 0 cs'`
    commits ONLY writable accounts via `commitCpiCalleeWritable`; otherwise fails closed with
    `(1, mem)`. For all other target programs, delegates to `fallback mem inv`. -/
def calleeLinkedCpiHandler (calleeProgId : Pubkey) (calleeEntry : SolanaM UInt64)
    (fallback : VerifyCpiHandler) : VerifyCpiHandler :=
  fun mem inv =>
    if isProgInvBool calleeProgId mem inv then
      if !cpiMetasMatchInfos mem inv then (1, mem)
      else
        match marshalCpiCalleeState calleeProgId mem inv with
        | none => (1, mem)
        | some cs =>
          match calleeEntry cs with
          | .ok rc cs' => if rc == 0 then (0, commitCpiCalleeWritable mem inv cs') else (1, mem)
          | .err _ _   => (1, mem)
    else
      fallback mem inv

/-- Adapt a standard `SvmProgram` (`Ptr → SolanaM Unit`) into a `SolanaM UInt64` callee entrypoint
    reading its serialized input buffer at `ACC_MEM_LO`. -/
def calleeEntryOfProgram (prog : SvmProgram) : SolanaM UInt64 :=
  fun s =>
    match prog ACC_MEM_LO s with
    | .ok () s' => .ok 0 s'
    | .err c s' => .err c s'

theorem calleeEntryOfProgram_ok0_iff (prog : SvmProgram) (cs cs' : SvmState) :
    calleeEntryOfProgram prog cs = .ok 0 cs' ↔ prog ACC_MEM_LO cs = .ok () cs' := by
  unfold calleeEntryOfProgram
  cases h : prog ACC_MEM_LO cs with
  | ok u st =>
    cases u
    simp
  | err c st => simp

/-- Convenience alias: callee-linked `VerifyCpiHandler` directly from a `SvmProgram`. -/
def calleeLinkedProgramCpiHandler (calleeProgId : Pubkey) (calleeProg : SvmProgram)
    (fallback : VerifyCpiHandler) : VerifyCpiHandler :=
  calleeLinkedCpiHandler calleeProgId (calleeEntryOfProgram calleeProg) fallback

/-- Callee return-data model of a CPI, as stored in `SvmState.cpiReturn`: `(program id, data)`. -/
abbrev VerifyCpiReturn := (UInt64 → UInt8) → CpiInvocation → List UInt8 × List UInt8

/-- Return-data counterpart of `calleeLinkedCpiHandler`. When the CPI targets `calleeProgId` and the real
    `calleeEntry` succeeds on the marshaled callee state (the very run `calleeLinkedCpiHandler` commits),
    the caller's return-data slot becomes the callee's own slot as its `sol_set_return_data` calls left it
    (the marshaled callee runs as `calleeProgId`, so that is the program id recorded); a callee that sets
    none leaves `(calleeProgId, [])`. Every other CPI delegates to `fallback` (typically
    `defaultCpiReturn`). Install both halves of the callee model together:
    `{ s with cpiHandler := calleeLinkedCpiHandler p e h, cpiReturn := calleeLinkedCpiReturn p e r }`. -/
def calleeLinkedCpiReturn (calleeProgId : Pubkey) (calleeEntry : SolanaM UInt64)
    (fallback : VerifyCpiReturn) : VerifyCpiReturn :=
  fun mem inv =>
    if isProgInvBool calleeProgId mem inv then
      if !cpiMetasMatchInfos mem inv then fallback mem inv
      else
        match marshalCpiCalleeState calleeProgId mem inv with
        | none => fallback mem inv
        | some cs =>
          match calleeEntry cs with
          | .ok rc cs' =>
            if rc == 0 then
              if cs'.returnData.isEmpty then (pubkeyToBytes calleeProgId, [])
              else (cs'.returnDataProgramId, cs'.returnData)
            else fallback mem inv
          | .err _ _ => fallback mem inv
    else
      fallback mem inv

/-- When `inv` does NOT target `calleeProgId`, `calleeLinkedCpiReturn` delegates to `fallback`. -/
theorem calleeLinkedCpiReturn_fallback
    (calleeProgId : Pubkey) (calleeEntry : SolanaM UInt64) (fallback : VerifyCpiReturn)
    (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (hNot : ¬ isProgInv calleeProgId mem inv) :
    calleeLinkedCpiReturn calleeProgId calleeEntry fallback mem inv = fallback mem inv := by
  unfold calleeLinkedCpiReturn
  rw [(isProgInvBool_eq_false_iff calleeProgId mem inv).mpr hNot]
  rfl

/-- When the callee runs to success on the marshaled callee state, `calleeLinkedCpiReturn` is the
    callee's own return-data slot: its data and the program id that set it (an empty slot is tagged
    with `calleeProgId`). -/
theorem calleeLinkedCpiReturn_callee_ok
    (calleeProgId : Pubkey) (calleeEntry : SolanaM UInt64) (fallback : VerifyCpiReturn)
    (mem : UInt64 → UInt8) (inv : CpiInvocation) (cs cs' : SvmState)
    (hProg : isProgInv calleeProgId mem inv)
    (hMatch : cpiMetasMatchInfos mem inv = true)
    (hM : marshalCpiCalleeState calleeProgId mem inv = some cs)
    (hRun : calleeEntry cs = .ok 0 cs') :
    calleeLinkedCpiReturn calleeProgId calleeEntry fallback mem inv =
      (if cs'.returnData.isEmpty then (pubkeyToBytes calleeProgId, [])
       else (cs'.returnDataProgramId, cs'.returnData)) := by
  unfold calleeLinkedCpiReturn
  rw [(isProgInvBool_eq_true_iff calleeProgId mem inv).mpr hProg]
  simp [hMatch, hM, hRun]

/-- **THEOREM (`sysInvokeSignedC_calleeLinked_return_data` — the callee's return data reaches the caller)**:
    With the callee-linked return model installed (`s.cpiReturn = calleeLinkedCpiReturn ..`), a successful
    `sysInvokeSignedC` into `calleeProgId` whose callee run succeeded as `calleeEntry cs = .ok 0 cs'`
    leaves the caller's return-data slot equal to the callee's own: the same data and, when the callee set
    any, the program id it recorded. The caller then reads it with `sol_get_return_data`
    (`sysInvokeSignedC_then_getReturnData`). -/
theorem sysInvokeSignedC_calleeLinked_return_data
    (ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64) (s s' : SvmState)
    (calleeProgId : Pubkey) (calleeEntry : SolanaM UInt64) (fallback : VerifyCpiReturn)
    (hR : s.cpiReturn = calleeLinkedCpiReturn calleeProgId calleeEntry fallback)
    (cs cs' : SvmState)
    (hProg : isProgInv calleeProgId s.mem (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated))
    (hMatch : cpiMetasMatchInfos s.mem (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated) = true)
    (hM : marshalCpiCalleeState calleeProgId s.mem (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr
      seedsLen s.callerProgramId s.txDataAllocated) = some cs)
    (hRun : calleeEntry cs = .ok 0 cs')
    (hstep : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok 0 s') :
    s'.returnData = cs'.returnData ∧
    (cs'.returnData ≠ [] → s'.returnDataProgramId = cs'.returnDataProgramId) := by
  obtain ⟨hD, hP, _⟩ :=
    (sysInvokeSignedC_return_data ixPtr infosPtr infosLen seedsPtr seedsLen s s' 0 hstep).1 rfl
  have hRet := calleeLinkedCpiReturn_callee_ok calleeProgId calleeEntry fallback s.mem
    (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen s.callerProgramId s.txDataAllocated)
    cs cs' hProg hMatch hM hRun
  rw [hR, hRet] at hD hP
  by_cases hE : cs'.returnData.isEmpty = true
  · have hNil : cs'.returnData = [] := List.isEmpty_iff.mp hE
    simp only [hE, ↓reduceIte] at hD
    exact ⟨by rw [hD, hNil], fun hne => absurd hNil hne⟩
  · have hF : cs'.returnData.isEmpty = false := by simpa using hE
    simp only [hF, Bool.false_eq_true, ↓reduceIte] at hD hP
    exact ⟨hD, fun _ => hP⟩

/-- **THEOREM 1 (`calleeLinkedCpiHandler_fallback`)**:
    When `inv` does NOT target `calleeProgId`, `calleeLinkedCpiHandler` delegates identically to `fallback`. -/
theorem calleeLinkedCpiHandler_fallback
    (calleeProgId : Pubkey) (calleeEntry : SolanaM UInt64) (fallback : VerifyCpiHandler)
    (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (hNot : ¬ isProgInv calleeProgId mem inv) :
    calleeLinkedCpiHandler calleeProgId calleeEntry fallback mem inv = fallback mem inv := by
  unfold calleeLinkedCpiHandler
  rw [(isProgInvBool_eq_false_iff calleeProgId mem inv).mpr hNot]
  rfl

/-- **THEOREM 2 (`calleeLinkedCpiHandler_callee_ok`)**:
    Whenever `calleeLinkedCpiHandler` succeeds with `(0, proposedMem)` on an invocation targeting
    `calleeProgId`, there exist marshaled pre-state `cs` (satisfying `ValidSerializedInput`) and
    callee post-state `cs'` such that `calleeEntry cs = .ok 0 cs'` and
    `proposedMem = commitCpiCalleeWritable mem inv cs'`! -/
theorem calleeLinkedCpiHandler_callee_ok
    (calleeProgId : Pubkey) (calleeEntry : SolanaM UInt64) (fallback : VerifyCpiHandler)
    (mem proposedMem : UInt64 → UInt8) (inv : CpiInvocation)
    (hProg : isProgInv calleeProgId mem inv)
    (hOk : calleeLinkedCpiHandler calleeProgId calleeEntry fallback mem inv = (0, proposedMem)) :
    ∃ cs cs',
      marshalCpiCalleeState calleeProgId mem inv = some cs ∧
      calleeEntry cs = .ok 0 cs' ∧
      proposedMem = commitCpiCalleeWritable mem inv cs' := by
  unfold calleeLinkedCpiHandler at hOk
  rw [(isProgInvBool_eq_true_iff calleeProgId mem inv).mpr hProg] at hOk
  simp only [↓reduceIte] at hOk
  cases hMatch : cpiMetasMatchInfos mem inv with
  | false => simp [hMatch] at hOk
  | true =>
    simp only [hMatch, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOk
    cases hM : marshalCpiCalleeState calleeProgId mem inv with
    | none => rw [hM] at hOk; cases hOk
    | some cs =>
      rw [hM] at hOk
      dsimp only at hOk
      cases hRun : calleeEntry cs with
      | err c st => rw [hRun] at hOk; cases hOk
      | ok rc cs' =>
        rw [hRun] at hOk
        by_cases hrc : (rc == 0) = true
        · simp only [hrc, ↓reduceIte, Prod.mk.injEq] at hOk
          have hrc0 : rc = 0 := beq_iff_eq.mp hrc
          subst hrc0
          exact ⟨cs, cs', rfl, hRun, hOk.2.symm⟩
        · simp only [hrc, Bool.false_eq_true, ↓reduceIte] at hOk; cases hOk

/-- Whenever `calleeLinkedCpiHandler` succeeds with `(0, proposedMem)` on `calleeProgId`,
    `cpiMetasMatchInfos mem inv = true` holds and the callee's marshaled account keys match
    `decodeCpiMetas` in exact order and count! -/
theorem calleeLinkedCpiHandler_callee_ok_metasMatch
    (calleeProgId : Pubkey) (calleeEntry : SolanaM UInt64) (fallback : VerifyCpiHandler)
    (mem proposedMem : UInt64 → UInt8) (inv : CpiInvocation)
    (hProg : isProgInv calleeProgId mem inv)
    (hOk : calleeLinkedCpiHandler calleeProgId calleeEntry fallback mem inv = (0, proposedMem)) :
    cpiMetasMatchInfos mem inv = true ∧
    (cpiCalleeAccSpecs mem inv).map (·.key) =
      (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat).map (fun m => memReadPubkey mem m.pubkeyPtr) := by
  unfold calleeLinkedCpiHandler at hOk
  rw [(isProgInvBool_eq_true_iff calleeProgId mem inv).mpr hProg] at hOk
  simp only [↓reduceIte] at hOk
  cases hMatch : cpiMetasMatchInfos mem inv with
  | false => simp [hMatch] at hOk
  | true => exact ⟨rfl, cpiMetasMatchInfos_keys_eq mem inv hMatch⟩

/-- `SvmProgram` specialization of `calleeLinkedCpiHandler_callee_ok`, also returning `ValidSerializedInput`. -/
theorem calleeLinkedProgramCpiHandler_callee_ok
    (calleeProgId : Pubkey) (calleeProg : SvmProgram) (fallback : VerifyCpiHandler)
    (mem proposedMem : UInt64 → UInt8) (inv : CpiInvocation)
    (hProg : isProgInv calleeProgId mem inv)
    (hOk : calleeLinkedProgramCpiHandler calleeProgId calleeProg fallback mem inv = (0, proposedMem)) :
    ∃ cs cs',
      marshalCpiCalleeState calleeProgId mem inv = some cs ∧
      ValidSerializedInput cs ACC_MEM_LO (cpiCalleeAccSpecs mem inv) inv.dataLen ∧
      calleeProg ACC_MEM_LO cs = .ok () cs' ∧
      proposedMem = commitCpiCalleeWritable mem inv cs' := by
  obtain ⟨cs, cs', hM, hRun, hMem⟩ :=
    calleeLinkedCpiHandler_callee_ok calleeProgId (calleeEntryOfProgram calleeProg) fallback
      mem proposedMem inv hProg hOk
  exact ⟨cs, cs', hM, marshalCpiCalleeState_valid_input hM,
    (calleeEntryOfProgram_ok0_iff calleeProg cs cs').mp hRun, hMem⟩

/-- `SvmProgram` specialization of `calleeLinkedCpiHandler_callee_ok_metasMatch`. -/
theorem calleeLinkedProgramCpiHandler_callee_ok_metasMatch
    (calleeProgId : Pubkey) (calleeProg : SvmProgram) (fallback : VerifyCpiHandler)
    (mem proposedMem : UInt64 → UInt8) (inv : CpiInvocation)
    (hProg : isProgInv calleeProgId mem inv)
    (hOk : calleeLinkedProgramCpiHandler calleeProgId calleeProg fallback mem inv = (0, proposedMem)) :
    cpiMetasMatchInfos mem inv = true ∧
    (cpiCalleeAccSpecs mem inv).map (·.key) =
      (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat).map (fun m => memReadPubkey mem m.pubkeyPtr) :=
  calleeLinkedCpiHandler_callee_ok_metasMatch calleeProgId (calleeEntryOfProgram calleeProg)
    fallback mem proposedMem inv hProg hOk

/-- Converse liveness theorem for `calleeLinkedCpiHandler` (proves non-vacuity when metas match infos!). -/
theorem calleeLinkedCpiHandler_callee_succeeds
    (calleeProgId : Pubkey) (calleeEntry : SolanaM UInt64) (fallback : VerifyCpiHandler)
    (mem : UInt64 → UInt8) (inv : CpiInvocation) (cs cs' : SvmState)
    (hProg : isProgInv calleeProgId mem inv)
    (hMatch : cpiMetasMatchInfos mem inv = true)
    (hM : marshalCpiCalleeState calleeProgId mem inv = some cs)
    (hRun : calleeEntry cs = .ok 0 cs') :
    calleeLinkedCpiHandler calleeProgId calleeEntry fallback mem inv =
      (0, commitCpiCalleeWritable mem inv cs') := by
  unfold calleeLinkedCpiHandler
  rw [(isProgInvBool_eq_true_iff calleeProgId mem inv).mpr hProg]
  simp [hMatch, hM, hRun]

/-- **Fail-Closed Rejection Theorem**: whenever `cpiMetasMatchInfos mem inv = false`,
    `calleeLinkedCpiHandler` rejects with `(1, mem)` without invoking `calleeEntry`. -/
theorem calleeLinkedCpiHandler_rejects_of_metas_mismatch
    (calleeProgId : Pubkey) (calleeEntry : SolanaM UInt64) (fallback : VerifyCpiHandler)
    (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (hProg : isProgInv calleeProgId mem inv)
    (hMismatch : cpiMetasMatchInfos mem inv = false) :
    calleeLinkedCpiHandler calleeProgId calleeEntry fallback mem inv = (1, mem) := by
  unfold calleeLinkedCpiHandler
  rw [(isProgInvBool_eq_true_iff calleeProgId mem inv).mpr hProg]
  simp [hMismatch]

/-- **Negative Theorem (Account-List Length Mismatch)**:
    If `inv.metasLen.toNat ≠ inv.infos.length` (equivalently `metas.length ≠ inv.infos.length`),
    `calleeLinkedCpiHandler` fails closed with `(1, mem)`. -/
theorem calleeLinkedCpiHandler_rejects_of_length_ne
    (calleeProgId : Pubkey) (calleeEntry : SolanaM UInt64) (fallback : VerifyCpiHandler)
    (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (hProg : isProgInv calleeProgId mem inv)
    (hLenNe : inv.metasLen.toNat ≠ inv.infos.length) :
    calleeLinkedCpiHandler calleeProgId calleeEntry fallback mem inv = (1, mem) := by
  apply calleeLinkedCpiHandler_rejects_of_metas_mismatch calleeProgId calleeEntry fallback mem inv hProg
  cases hMatch : cpiMetasMatchInfos mem inv with
  | false => rfl
  | true =>
    exfalso
    exact hLenNe ((cpiMetasMatchInfos_eq_true_iff mem inv).mp hMatch).2.2.2.2.1

/-- **Negative Theorem (Account Key Order / Key Mismatch at Index `i`)**:
    If at ANY index `i`, the pubkey of `metas[i]` differs from the pubkey of `infos[i]`,
    `calleeLinkedCpiHandler` fails closed with `(1, mem)`! -/
theorem calleeLinkedCpiHandler_rejects_of_key_mismatch_at
    (calleeProgId : Pubkey) (calleeEntry : SolanaM UInt64) (fallback : VerifyCpiHandler)
    (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (hProg : isProgInv calleeProgId mem inv)
    (i : Nat)
    (hm : i < (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat).length)
    (hi : i < inv.infos.length)
    (hKeyNe : memReadPubkey mem ((decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat)[i]'hm).pubkeyPtr ≠
              memReadPubkey mem (inv.infos[i]'hi).keyPtr) :
    calleeLinkedCpiHandler calleeProgId calleeEntry fallback mem inv = (1, mem) := by
  apply calleeLinkedCpiHandler_rejects_of_metas_mismatch calleeProgId calleeEntry fallback mem inv hProg
  cases hMatch : cpiMetasMatchInfos mem inv with
  | false => rfl
  | true =>
    exfalso
    have hPair := ((cpiMetasMatchInfos_eq_true_iff mem inv).mp hMatch).2.2.2.2.2 i hm hi
    unfold cpiMetaMatchesInfo at hPair
    simp only [Bool.and_eq_true] at hPair
    exact hKeyNe ((memEq32_iff_memReadPubkey mem _ _).mp hPair.1.1).symm

/-- **Negative Theorem (Writable Privilege Escalation at Index `i`)**:
    If `metas[i].isWritable = true` while `infos[i].isWritable = false`,
    `calleeLinkedCpiHandler` fails closed with `(1, mem)`. -/
theorem calleeLinkedCpiHandler_rejects_of_writable_escalation_at
    (calleeProgId : Pubkey) (calleeEntry : SolanaM UInt64) (fallback : VerifyCpiHandler)
    (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (hProg : isProgInv calleeProgId mem inv)
    (i : Nat)
    (hm : i < (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat).length)
    (hi : i < inv.infos.length)
    (hMetaW : ((decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat)[i]'hm).isWritable = true)
    (hInfoRo : (inv.infos[i]'hi).isWritable = false) :
    calleeLinkedCpiHandler calleeProgId calleeEntry fallback mem inv = (1, mem) := by
  apply calleeLinkedCpiHandler_rejects_of_metas_mismatch calleeProgId calleeEntry fallback mem inv hProg
  cases hMatch : cpiMetasMatchInfos mem inv with
  | false => rfl
  | true =>
    exfalso
    have hPair := ((cpiMetasMatchInfos_eq_true_iff mem inv).mp hMatch).2.2.2.2.2 i hm hi
    unfold cpiMetaMatchesInfo at hPair
    simp [hMetaW, hInfoRo] at hPair

/-- **Negative Theorem (Signer Privilege Escalation at Index `i`)**:
    If `metas[i].isSigner = true` while `infos[i].isSigner = false` and no valid PDA signer seeds
    authorize `(infos[i]).keyPtr`, `calleeLinkedCpiHandler` fails closed with `(1, mem)`. -/
theorem calleeLinkedCpiHandler_rejects_of_signer_escalation_at
    (calleeProgId : Pubkey) (calleeEntry : SolanaM UInt64) (fallback : VerifyCpiHandler)
    (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (hProg : isProgInv calleeProgId mem inv)
    (i : Nat)
    (hm : i < (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat).length)
    (hi : i < inv.infos.length)
    (hMetaS : ((decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat)[i]'hm).isSigner = true)
    (hInfoNoS : (inv.infos[i]'hi).isSigner = false)
    (hNoPda : cpiSignedBySeeds mem inv.callerProgramId (inv.infos[i]'hi).keyPtr
        inv.seedsPtr inv.seedsLen = false) :
    calleeLinkedCpiHandler calleeProgId calleeEntry fallback mem inv = (1, mem) := by
  apply calleeLinkedCpiHandler_rejects_of_metas_mismatch calleeProgId calleeEntry fallback mem inv hProg
  cases hMatch : cpiMetasMatchInfos mem inv with
  | false => rfl
  | true =>
    exfalso
    have hPair := ((cpiMetasMatchInfos_eq_true_iff mem inv).mp hMatch).2.2.2.2.2 i hm hi
    unfold cpiMetaMatchesInfo at hPair
    simp [hMetaS, hInfoNoS, hNoPda] at hPair

/-- `SvmProgram` specialization of `calleeLinkedCpiHandler_rejects_of_length_ne`. -/
theorem calleeLinkedProgramCpiHandler_rejects_of_length_ne
    (calleeProgId : Pubkey) (calleeProg : SvmProgram) (fallback : VerifyCpiHandler)
    (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (hProg : isProgInv calleeProgId mem inv)
    (hLenNe : inv.metasLen.toNat ≠ inv.infos.length) :
    calleeLinkedProgramCpiHandler calleeProgId calleeProg fallback mem inv = (1, mem) :=
  calleeLinkedCpiHandler_rejects_of_length_ne calleeProgId (calleeEntryOfProgram calleeProg)
    fallback mem inv hProg hLenNe

/-- `SvmProgram` specialization of `calleeLinkedCpiHandler_rejects_of_key_mismatch_at`. -/
theorem calleeLinkedProgramCpiHandler_rejects_of_key_mismatch_at
    (calleeProgId : Pubkey) (calleeProg : SvmProgram) (fallback : VerifyCpiHandler)
    (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (hProg : isProgInv calleeProgId mem inv)
    (i : Nat)
    (hm : i < (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat).length)
    (hi : i < inv.infos.length)
    (hKeyNe : memReadPubkey mem ((decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat)[i]'hm).pubkeyPtr ≠
              memReadPubkey mem (inv.infos[i]'hi).keyPtr) :
    calleeLinkedProgramCpiHandler calleeProgId calleeProg fallback mem inv = (1, mem) :=
  calleeLinkedCpiHandler_rejects_of_key_mismatch_at calleeProgId (calleeEntryOfProgram calleeProg)
    fallback mem inv hProg i hm hi hKeyNe

/-- **THEOREM 3a (`calleeLinkedCpiHandler_preserves_readonly`)**:
    When `calleeLinkedCpiHandler` succeeds on `calleeProgId`, EVERY address `x` outside all
    writable callee-owned `info.dataPtr[0..dataLen)` spans and all writable `info.lamportsPtr[0..8)`
    spans (in particular, all read-only accounts and all non-CPI accounts) is UNCHANGED! -/
theorem calleeLinkedCpiHandler_preserves_readonly
    (calleeProgId : Pubkey) (calleeEntry : SolanaM UInt64) (fallback : VerifyCpiHandler)
    (mem proposedMem : UInt64 → UInt8) (inv : CpiInvocation)
    (hProg : isProgInv calleeProgId mem inv)
    (hOk : calleeLinkedCpiHandler calleeProgId calleeEntry fallback mem inv = (0, proposedMem))
    (x : UInt64)
    (hDataOut : ∀ info ∈ inv.infos, cpiMetaAllowsWrite mem inv info = true →
      memEq32 mem info.ownerPtr inv.progKeyPtr = true →
      ¬ inSpanNat info.dataPtr info.dataLen.toNat x)
    (hLamOut : ∀ info ∈ inv.infos, cpiMetaAllowsWrite mem inv info = true →
      ¬ inSpan info.lamportsPtr 8 x) :
    proposedMem x = mem x := by
  obtain ⟨_, cs', _, _, rfl⟩ :=
    calleeLinkedCpiHandler_callee_ok calleeProgId calleeEntry fallback mem proposedMem inv hProg hOk
  exact commitCpiCalleeWritable_preserves_outside mem inv cs' x hDataOut hLamOut

/-- **THEOREM 3b (`calleeLinkedCpiHandler_satisfies_cpiPolicyAgave`)**:
    For ANY non-SPL, non-System `calleeProgId` and ANY `calleeEntry : SolanaM UInt64`, if
    `fallback` satisfies `CpiPolicyAgave callerProgId fallback` (e.g., `defaultCpiHandler`),
    then `calleeLinkedCpiHandler calleeProgId calleeEntry fallback` ALSO satisfies
    `CpiPolicyAgave callerProgId` unconditionally! -/
theorem calleeLinkedCpiHandler_satisfies_cpiPolicyAgave
    (callerProgId calleeProgId : Pubkey) (calleeEntry : SolanaM UInt64)
    (fallback : VerifyCpiHandler)
    (hNeSpl : calleeProgId ≠ splTokenProgId)
    (hNeSys : calleeProgId ≠ systemProgId)
    (hFallback : CpiPolicyAgave callerProgId fallback) :
    CpiPolicyAgave callerProgId (calleeLinkedCpiHandler calleeProgId calleeEntry fallback) := by
  constructor
  · -- Clause 1: agrees with `defaultCpiHandler` on SPL Token v1 and System Program
    intro mem inv hSplOrSys
    have hNotCallee : ¬ isProgInv calleeProgId mem inv := by
      rcases hSplOrSys with hSpl | hSys
      · intro hC; exact isProgInv_not_spl_of_ne hNeSpl hC hSpl
      · intro hC; exact isProgInv_not_sys_of_ne hNeSys hC hSys
    rw [calleeLinkedCpiHandler_fallback calleeProgId calleeEntry fallback mem inv hNotCallee]
    exact hFallback.1 mem inv hSplOrSys
  · -- Clause 2: Agave isolation on external callees (`¬ spl ∧ ¬ sys ∧ ¬ caller`)
    intro mem mem' inv hNotSpl hNotSys hNotCaller hOk
    by_cases hIsCallee : isProgInv calleeProgId mem inv
    · obtain ⟨_, cs', _, _, rfl⟩ :=
        calleeLinkedCpiHandler_callee_ok calleeProgId calleeEntry fallback mem mem' inv hIsCallee hOk
      refine ⟨?_, ?_, ?_⟩
      · -- 2a: Frame outside writable callee-owned data+realloc, writable lamports, dataLen, owner
        intro x hND hNL _ _
        exact commitCpiCalleeWritable_preserves_outside mem inv cs' x
          (fun info hIn hW hOwn hin =>
            hND info hIn hW hOwn ⟨hin.1, Nat.lt_of_lt_of_le hin.2 (Nat.add_le_add_left (Nat.le_add_right _ _) _)⟩)
          hNL
      · -- 2b: Non-decreasing lamports on writable non-callee-owned infos
        intro info hIn hW hNotOwn hDisjOwn hDisjOther hSameNotOwn
        exact commitCpiCalleeWritableGo_lamports_non_decreasing mem inv
          (cpiCalleeAccSpecs mem inv) cs' info.lamportsPtr 0 inv.infos mem (Nat.le_refl _)
          (fun info' hIn' hW' hOwn' k hk hin =>
            (hDisjOwn info' hIn' hW' hOwn' k hk).1
              ⟨hin.1, Nat.lt_of_lt_of_le hin.2 (Nat.add_le_add_left (Nat.le_add_right _ _) _)⟩)
          hDisjOther hSameNotOwn
      · -- 2c: Caller stack `< ACC_MEM_LO` untouched
        intro hAccLo x hxLt _
        exact commitCpiCalleeWritable_preserves_outside mem inv cs' x
          (fun info hIn _ _ hin => by
            have := (hAccLo info hIn).2.1; unfold inSpanNat at hin; omega)
          (fun info hIn _ hin => by
            have := (hAccLo info hIn).1; unfold inSpan at hin; omega)
    · rw [calleeLinkedCpiHandler_fallback calleeProgId calleeEntry fallback mem inv hIsCallee] at hOk
      exact hFallback.2 mem mem' inv hNotSpl hNotSys hNotCaller hOk

/-- `SvmProgram` specialization of `calleeLinkedCpiHandler_satisfies_cpiPolicyAgave`. -/
theorem calleeLinkedProgramCpiHandler_satisfies_cpiPolicyAgave
    (callerProgId calleeProgId : Pubkey) (calleeProg : SvmProgram)
    (fallback : VerifyCpiHandler)
    (hNeSpl : calleeProgId ≠ splTokenProgId)
    (hNeSys : calleeProgId ≠ systemProgId)
    (hFallback : CpiPolicyAgave callerProgId fallback) :
    CpiPolicyAgave callerProgId (calleeLinkedProgramCpiHandler calleeProgId calleeProg fallback) :=
  calleeLinkedCpiHandler_satisfies_cpiPolicyAgave callerProgId calleeProgId
    (calleeEntryOfProgram calleeProg) fallback hNeSpl hNeSys hFallback

/-- **THEOREM 4 (`calleeLinked_contract_from_spec` — ZERO Assumed CPI Contracts!)**:
    Generic bridge theorem: ANY caller-level CPI postcondition `Post mem proposedMem inv` that
    follows from `calleeEntry`'s own proved `SolanaM` specification `CalleePost cs cs'`
    automatically holds for `calleeLinkedCpiHandler` with ZERO assumed CPI contracts! -/
theorem calleeLinked_contract_from_spec
    (calleeProgId : Pubkey) (calleeEntry : SolanaM UInt64) (fallback : VerifyCpiHandler)
    (Pre : (UInt64 → UInt8) → CpiInvocation → Prop)
    (CalleePost : SvmState → SvmState → Prop)
    (Post : (UInt64 → UInt8) → (UInt64 → UInt8) → CpiInvocation → Prop)
    (hCalleeSpec : ∀ mem inv cs cs',
      isProgInv calleeProgId mem inv →
      Pre mem inv →
      marshalCpiCalleeState calleeProgId mem inv = some cs →
      ValidSerializedInput cs ACC_MEM_LO (cpiCalleeAccSpecs mem inv) inv.dataLen →
      calleeEntry cs = .ok 0 cs' →
      CalleePost cs cs')
    (hBridge : ∀ mem inv cs cs',
      isProgInv calleeProgId mem inv →
      Pre mem inv →
      marshalCpiCalleeState calleeProgId mem inv = some cs →
      ValidSerializedInput cs ACC_MEM_LO (cpiCalleeAccSpecs mem inv) inv.dataLen →
      CalleePost cs cs' →
      Post mem (commitCpiCalleeWritable mem inv cs') inv)
    {mem proposedMem : UInt64 → UInt8} {inv : CpiInvocation}
    (hProg : isProgInv calleeProgId mem inv)
    (hPre : Pre mem inv)
    (hOk : calleeLinkedCpiHandler calleeProgId calleeEntry fallback mem inv = (0, proposedMem)) :
    Post mem proposedMem inv := by
  obtain ⟨cs, cs', hM, hRun, rfl⟩ :=
    calleeLinkedCpiHandler_callee_ok calleeProgId calleeEntry fallback mem proposedMem inv hProg hOk
  have hv := marshalCpiCalleeState_valid_input hM
  exact hBridge mem inv cs cs' hProg hPre hM hv (hCalleeSpec mem inv cs cs' hProg hPre hM hv hRun)

/-- `SvmProgram` specialization of `calleeLinked_contract_from_spec`. -/
theorem calleeLinkedProgram_contract_from_spec
    (calleeProgId : Pubkey) (calleeProg : SvmProgram) (fallback : VerifyCpiHandler)
    (Pre : (UInt64 → UInt8) → CpiInvocation → Prop)
    (CalleePost : SvmState → SvmState → Prop)
    (Post : (UInt64 → UInt8) → (UInt64 → UInt8) → CpiInvocation → Prop)
    (hCalleeSpec : ∀ mem inv cs cs',
      isProgInv calleeProgId mem inv →
      Pre mem inv →
      marshalCpiCalleeState calleeProgId mem inv = some cs →
      ValidSerializedInput cs ACC_MEM_LO (cpiCalleeAccSpecs mem inv) inv.dataLen →
      calleeProg ACC_MEM_LO cs = .ok () cs' →
      CalleePost cs cs')
    (hBridge : ∀ mem inv cs cs',
      isProgInv calleeProgId mem inv →
      Pre mem inv →
      marshalCpiCalleeState calleeProgId mem inv = some cs →
      ValidSerializedInput cs ACC_MEM_LO (cpiCalleeAccSpecs mem inv) inv.dataLen →
      CalleePost cs cs' →
      Post mem (commitCpiCalleeWritable mem inv cs') inv)
    {mem proposedMem : UInt64 → UInt8} {inv : CpiInvocation}
    (hProg : isProgInv calleeProgId mem inv)
    (hPre : Pre mem inv)
    (hOk : calleeLinkedProgramCpiHandler calleeProgId calleeProg fallback mem inv = (0, proposedMem)) :
    Post mem proposedMem inv :=
  calleeLinked_contract_from_spec calleeProgId (calleeEntryOfProgram calleeProg) fallback
    Pre CalleePost Post
    (fun mem inv cs cs' hP hPr hM hv hRun =>
      hCalleeSpec mem inv cs cs' hP hPr hM hv ((calleeEntryOfProgram_ok0_iff calleeProg cs cs').mp hRun))
    hBridge hProg hPre hOk

/-- Direct `sysInvokeSignedC`-level callee-contract lift: combines `sysInvokeSignedC_ok0_elim`
    with `calleeLinked_contract_from_spec` in a single call. -/
theorem sysInvokeSignedC_calleeLinked_contract
    {calleeProgId : Pubkey} {calleeEntry : SolanaM UInt64} {fallback : VerifyCpiHandler}
    {Pre : (UInt64 → UInt8) → CpiInvocation → Prop}
    {CalleePost : SvmState → SvmState → Prop}
    {Post : (UInt64 → UInt8) → (UInt64 → UInt8) → CpiInvocation → Prop}
    (hCalleeSpec : ∀ mem inv cs cs',
      isProgInv calleeProgId mem inv →
      Pre mem inv →
      marshalCpiCalleeState calleeProgId mem inv = some cs →
      ValidSerializedInput cs ACC_MEM_LO (cpiCalleeAccSpecs mem inv) inv.dataLen →
      calleeEntry cs = .ok 0 cs' →
      CalleePost cs cs')
    (hBridge : ∀ mem inv cs cs',
      isProgInv calleeProgId mem inv →
      Pre mem inv →
      marshalCpiCalleeState calleeProgId mem inv = some cs →
      ValidSerializedInput cs ACC_MEM_LO (cpiCalleeAccSpecs mem inv) inv.dataLen →
      CalleePost cs cs' →
      Post mem (commitCpiCalleeWritable mem inv cs') inv)
    {ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64} {s s' : SvmState}
    (hCpi : s.cpiHandler = calleeLinkedCpiHandler calleeProgId calleeEntry fallback)
    (hSys : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok 0 s')
    (hProg : isProgInv calleeProgId s.mem
      (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen s.callerProgramId s.txDataAllocated))
    (hPre : Pre s.mem
      (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen s.callerProgramId s.txDataAllocated)) :
    let inv := decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen s.callerProgramId s.txDataAllocated
    ∃ proposedMem,
      Post s.mem proposedMem inv ∧
      s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler ∧
      s'.callerProgramId = s.callerProgramId ∧ s'.slot = s.slot ∧
      (∀ a : UInt64, s'.mem a =
        if cpiAddrWritable s.mem proposedMem inv a then proposedMem a else s.mem a) := by
  obtain ⟨_, _, _, proposedMem, hCall, hSp, hH, hPid, hSl, hMem⟩ :=
    sysInvokeSignedC_ok0_elim ixPtr infosPtr infosLen seedsPtr seedsLen s s' hSys
  rw [hCpi] at hCall
  exact ⟨proposedMem,
    calleeLinked_contract_from_spec calleeProgId calleeEntry fallback Pre CalleePost Post
      hCalleeSpec hBridge hProg hPre hCall,
    hSp, hH, hPid, hSl, hMem⟩

/-! ===========================================================================
    SECTION 4: GENERIC REUSABLE CPI CALL-SITE SPECS (1–4 ACCOUNTS)
    =========================================================================== -/

/-- Expected decoded `CpiAccountMeta` produced by `CPI.writeMeta _ acc w sg`. -/
def expectedCpiMeta (acc : AccountView) (w sg : UInt8) : CpiAccountMeta :=
  { pubkeyPtr  := AccountView.keyPtr acc
    isWritable := w != 0
    isSigner   := sg != 0 }

/-- Expected decoded `CpiAccountInfo` produced by `CPI.writeAccountInfo infoPtr acc` from state `s`. -/
def expectedCpiInfo (s : SvmState) (infoPtr : Ptr) (acc : AccountView) : CpiAccountInfo :=
  { infoPtr     := infoPtr
    keyPtr      := AccountView.keyPtr acc
    lamportsPtr := acc + ABI.accLamportsOffset
    dataLen     := s.readU64 (acc + ABI.accDataLenOffset)
    dataPtr     := AccountView.dataPtr acc
    ownerPtr    := AccountView.ownerPtr acc
    isSigner    := s.mem (acc + ABI.accIsSignerOffset) != 0
    isWritable  := s.mem (acc + ABI.accIsWritableOffset) != 0 }

/-- Write a list of `SolAccountMeta` entries at consecutive 16-byte offsets starting at `metasPtr`. -/
def writeMetasList (metasPtr : Ptr) : List (AccountView × UInt8 × UInt8) → SolanaM Unit
  | [] => pure ()
  | (acc, w, sg) :: rest => do
    CPI.writeMeta metasPtr acc w sg
    writeMetasList (metasPtr + 16) rest

/-- Write a list of `SolAccountInfo` entries at consecutive 56-byte offsets starting at `infosPtr`. -/
def writeInfosList (infosPtr : Ptr) : List AccountView → SolanaM Unit
  | [] => pure ()
  | acc :: rest => do
    CPI.writeAccountInfo infosPtr acc
    writeInfosList (infosPtr + 56) rest

/-- Expected `List CpiAccountMeta` decoded after `writeMetasList`. -/
def expectedCpiMetasList : List (AccountView × UInt8 × UInt8) → List CpiAccountMeta
  | [] => []
  | (acc, w, sg) :: rest => expectedCpiMeta acc w sg :: expectedCpiMetasList rest

/-- Expected `List CpiAccountInfo` decoded after `writeInfosList` from pre-state `s`. -/
def expectedCpiInfosList (s : SvmState) (infosPtr : Ptr) : List AccountView → List CpiAccountInfo
  | [] => []
  | acc :: rest => expectedCpiInfo s infosPtr acc :: expectedCpiInfosList s (infosPtr + 56) rest

theorem decodeCpiMetas_congr {m1 m2 : UInt64 → UInt8} :
    ∀ (p : Ptr) (n : Nat),
      p.toNat + 16 * n < 2 ^ 64 →
      (∀ x : UInt64, inSpanNat p (16 * n) x → m1 x = m2 x) →
      decodeCpiMetas m1 p n = decodeCpiMetas m2 p n := by
  intro p n
  induction n generalizing p with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro hNW hEq
    have h16 : (16 : UInt64).toNat = 16 := rfl
    have hP16 : (p + 16).toNat = p.toNat + 16 := by rw [u64_add_toNat_noWrap (by rw [h16]; omega), h16]
    have hU64 : memReadU64 m1 p = memReadU64 m2 p := by
      apply memReadU64_eq_of_8bytes; intro j hj
      exact hEq (p + UInt64.ofNat j) ⟨by rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega,
        by rw [u64_add_ofNat_toNat_noWrap (by omega)]; omega⟩
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h9 : (9 : UInt64).toNat = 9 := rfl
    have hB8 : m1 (p + 8) = m2 (p + 8) :=
      hEq (p + 8) ⟨by rw [u64_add_toNat_noWrap (by rw [h8]; omega), h8]; omega,
        by rw [u64_add_toNat_noWrap (by rw [h8]; omega), h8]; omega⟩
    have hB9 : m1 (p + 9) = m2 (p + 9) :=
      hEq (p + 9) ⟨by rw [u64_add_toNat_noWrap (by rw [h9]; omega), h9]; omega,
        by rw [u64_add_toNat_noWrap (by rw [h9]; omega), h9]; omega⟩
    unfold decodeCpiMetas
    rw [hU64, hB8, hB9, ih (p + 16) (by rw [hP16]; omega) fun x hx =>
      hEq x ⟨by unfold inSpanNat at hx; rw [hP16] at hx; omega,
        by unfold inSpanNat at hx; rw [hP16] at hx; omega⟩]

theorem decodeCpiInfos_congr {m1 m2 : UInt64 → UInt8} :
    ∀ (p : Ptr) (n : Nat),
      p.toNat + 56 * n < 2 ^ 64 →
      (∀ x : UInt64, inSpanNat p (56 * n) x → m1 x = m2 x) →
      decodeCpiInfos m1 p n = decodeCpiInfos m2 p n := by
  intro p n
  induction n generalizing p with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro hNW hEq
    have h56 : (56 : UInt64).toNat = 56 := rfl
    have hP56 : (p + 56).toNat = p.toNat + 56 := by rw [u64_add_toNat_noWrap (by rw [h56]; omega), h56]
    have hWord : ∀ c : UInt64, c.toNat + 8 ≤ 56 → memReadU64 m1 (p + c) = memReadU64 m2 (p + c) := by
      intro c hc
      have hPc : (p + c).toNat = p.toNat + c.toNat := u64_add_toNat_noWrap (by omega)
      apply memReadU64_eq_of_8bytes; intro j hj
      exact hEq (p + c + UInt64.ofNat j)
        ⟨by rw [u64_add_ofNat_toNat_noWrap (by rw [hPc]; omega), hPc]; omega,
         by rw [u64_add_ofNat_toNat_noWrap (by rw [hPc]; omega), hPc]; omega⟩
    have hByte : ∀ c : UInt64, c.toNat < 56 → m1 (p + c) = m2 (p + c) := by
      intro c hc
      exact hEq (p + c)
        ⟨by rw [u64_add_toNat_noWrap (by omega)]; omega,
         by rw [u64_add_toNat_noWrap (by omega)]; omega⟩
    unfold decodeCpiInfos
    have hW0 : memReadU64 m1 p = memReadU64 m2 p := by simpa [u64_add_0] using hWord 0 (by decide)
    rw [hW0, hWord 8 (by decide), hWord 16 (by decide), hWord 24 (by decide), hWord 32 (by decide),
        hByte 48 (by decide), hByte 49 (by decide),
        ih (p + 56) (by rw [hP56]; omega) fun x hx =>
          hEq x ⟨by unfold inSpanNat at hx; rw [hP56] at hx; omega,
            by unfold inSpanNat at hx; rw [hP56] at hx; omega⟩]

/-- Exact spec & frame for `writeMetasList`. -/
theorem writeMetasList_ok_spec :
    ∀ (entries : List (AccountView × UInt8 × UInt8)) (metasPtr : Ptr) (s s' : SvmState),
      metasPtr.toNat + 16 * entries.length < 2 ^ 64 →
      writeMetasList metasPtr entries s = .ok () s' →
      s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler ∧
      s'.callerProgramId = s.callerProgramId ∧ s'.txDataAllocated = s.txDataAllocated ∧
      s'.slot = s.slot ∧
      decodeCpiMetas s'.mem metasPtr entries.length = expectedCpiMetasList entries ∧
      (∀ x : UInt64, ¬ inSpanNat metasPtr (16 * entries.length) x → s'.mem x = s.mem x) := by
  intro entries
  induction entries with
  | nil =>
    intro metasPtr s s' _ h
    unfold writeMetasList at h
    rw [pure_ok_iff] at h
    rcases h with ⟨_, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  | cons entry rest ih =>
    rcases entry with ⟨acc, w, sg⟩
    intro metasPtr s s' hNW h
    unfold writeMetasList at h
    rcases (bind_ok_iff _ _ () s s').mp h with ⟨_, s1, h1, h2⟩
    have h16 : (16 : UInt64).toNat = 16 := rfl
    have hLen : (⟨acc, w, sg⟩ :: rest).length = rest.length + 1 := rfl
    have hP16 : (metasPtr + 16).toNat = metasPtr.toNat + 16 := by
      rw [u64_add_toNat_noWrap (by rw [h16]; simp only [hLen] at hNW; omega), h16]
    have hs1 := writeMeta_ok_spec metasPtr acc w sg s s1 (by simp only [hLen] at hNW; omega) h1
    have hSlot1 : s1.slot = s.slot := by
      unfold CPI.writeMeta storeU64 rawStoreU64 storeU8 rawStoreU8 at h1
      simp only [Bind.bind, SolanaM.bind] at h1; cases h1; rfl
    have hs2 := ih (metasPtr + 16) s1 s' (by rw [hP16]; simp only [hLen] at hNW; omega) h2
    refine ⟨hs2.1.trans hs1.1, hs2.2.1.trans hs1.2.1, hs2.2.2.1.trans hs1.2.2.1,
      hs2.2.2.2.1.trans hs1.2.2.2.1, hs2.2.2.2.2.1.trans hSlot1, ?_, ?_⟩
    · rw [hLen]
      unfold decodeCpiMetas expectedCpiMetasList
      have hHead8 : memReadU64 s'.mem metasPtr = AccountView.keyPtr acc := by
        rw [← hs1.2.2.2.2.1, ← memReadU64_eq_readU64]
        apply memReadU64_eq_of_8bytes; intro j hj
        exact hs2.2.2.2.2.2.2 _ fun hin => by
          unfold inSpanNat at hin
          rw [hP16, u64_add_ofNat_toNat_noWrap (by simp only [hLen] at hNW; omega)] at hin
          omega
      have hB8 : s'.mem (metasPtr + 8) = w := by
        rw [hs2.2.2.2.2.2.2 _ fun hin => by
          unfold inSpanNat at hin
          have h8 : (8 : UInt64).toNat = 8 := rfl
          rw [hP16, u64_add_toNat_noWrap (by rw [h8]; simp only [hLen] at hNW; omega), h8] at hin
          omega]
        exact hs1.2.2.2.2.2.1
      have hB9 : s'.mem (metasPtr + 9) = sg := by
        rw [hs2.2.2.2.2.2.2 _ fun hin => by
          unfold inSpanNat at hin
          have h9 : (9 : UInt64).toNat = 9 := rfl
          rw [hP16, u64_add_toNat_noWrap (by rw [h9]; simp only [hLen] at hNW; omega), h9] at hin
          omega]
        exact hs1.2.2.2.2.2.2.1
      rw [hHead8, hB8, hB9, hs2.2.2.2.2.2.1]; rfl
    · intro x hx
      rw [hs2.2.2.2.2.2.2 x (fun hin => hx ⟨by unfold inSpanNat at hin; rw [hP16] at hin; omega,
            by unfold inSpanNat at hin; rw [hP16] at hin; simp only [hLen]; omega⟩),
          hs1.2.2.2.2.2.2.2 x (fun hin => hx ⟨hin.1, by simp only [hLen]; have := hin.2; omega⟩)]

/-- Exact spec & frame for `writeInfosList` when all accounts lie at `≥ ACC_MEM_LO` and
    `infosPtr + 56 * n ≤ ACC_MEM_LO` (stack-vs-account separation). -/
theorem writeInfosList_ok_spec :
    ∀ (accs : List AccountView) (infosPtr : Ptr) (s s' : SvmState),
      infosPtr.toNat + 56 * accs.length ≤ ACC_MEM_LO.toNat →
      (∀ acc ∈ accs, ACC_MEM_LO.toNat ≤ acc.toNat ∧ acc.toNat + 88 ≤ 2 ^ 64) →
      writeInfosList infosPtr accs s = .ok () s' →
      s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler ∧
      s'.callerProgramId = s.callerProgramId ∧ s'.txDataAllocated = s.txDataAllocated ∧
      s'.slot = s.slot ∧
      decodeCpiInfos s'.mem infosPtr accs.length = expectedCpiInfosList s infosPtr accs ∧
      (∀ x : UInt64, ¬ inSpanNat infosPtr (56 * accs.length) x → s'.mem x = s.mem x) := by
  intro accs
  induction accs with
  | nil =>
    intro infosPtr s s' _ _ h
    unfold writeInfosList at h
    rw [pure_ok_iff] at h
    rcases h with ⟨_, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  | cons acc rest ih =>
    intro infosPtr s s' hLo hAccs h
    have hAccLoLt : ACC_MEM_LO.toNat < 2 ^ 64 := by decide
    have h56 : (56 : UInt64).toNat = 56 := rfl
    have hLen : (acc :: rest).length = rest.length + 1 := rfl
    have hP56 : (infosPtr + 56).toNat = infosPtr.toNat + 56 := by
      rw [u64_add_toNat_noWrap (by rw [h56]; simp only [hLen] at hLo; omega), h56]
    unfold writeInfosList at h
    rcases (bind_ok_iff _ _ () s s').mp h with ⟨_, s1, h1, h2⟩
    have hs1 := writeAccountInfo_ok_spec infosPtr acc s s1 (by simp only [hLen] at hLo; omega) h1
    have hSlot1 : s1.slot = s.slot := by
      unfold CPI.writeAccountInfo AccountView.dataLen rawLoadU64 rawLoadU8 storeU64 rawStoreU64
        storeU8 rawStoreU8 at h1
      simp only [Bind.bind, SolanaM.bind] at h1; cases h1; rfl
    have hs2 := ih (infosPtr + 56) s1 s' (by rw [hP56]; simp only [hLen] at hLo; omega)
      (fun a ha => hAccs a (List.mem_cons_of_mem acc ha)) h2
    have hRestExp : expectedCpiInfosList s1 (infosPtr + 56) rest =
        expectedCpiInfosList s (infosPtr + 56) rest := by
      have hGen : ∀ (rs : List AccountView) (p : Ptr),
          (∀ a ∈ rs, ACC_MEM_LO.toNat ≤ a.toNat ∧ a.toNat + 88 ≤ 2 ^ 64) →
          expectedCpiInfosList s1 p rs = expectedCpiInfosList s p rs := by
        intro rs
        induction rs with
        | nil => intro _ _; rfl
        | cons r0 rs' ihr =>
          intro p hrs
          have hr0 := hrs r0 List.mem_cons_self
          have hOut : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s1.mem x = s.mem x := fun x hx =>
            hs1.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; simp only [hLen] at hLo; omega)
          have hDlenEq : s1.readU64 (r0 + ABI.accDataLenOffset) = s.readU64 (r0 + ABI.accDataLenOffset) := by
            have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
            have hR80 : (r0 + ABI.accDataLenOffset).toNat = r0.toNat + 80 := by
              rw [u64_add_toNat_noWrap (by rw [h80]; omega), h80]
            exact readU64_eq_of_memEqRange (by rw [hR80]; omega) fun x hx =>
              hOut x (by unfold inSpan at hx; rw [hR80] at hx; omega)
          have hSigEq : s1.mem (r0 + ABI.accIsSignerOffset) = s.mem (r0 + ABI.accIsSignerOffset) := by
            have h1o : ABI.accIsSignerOffset.toNat = 1 := rfl
            exact hOut _ (by rw [u64_add_toNat_noWrap (by rw [h1o]; omega), h1o]; omega)
          have hWrtEq : s1.mem (r0 + ABI.accIsWritableOffset) = s.mem (r0 + ABI.accIsWritableOffset) := by
            have h2o : ABI.accIsWritableOffset.toNat = 2 := rfl
            exact hOut _ (by rw [u64_add_toNat_noWrap (by rw [h2o]; omega), h2o]; omega)
          unfold expectedCpiInfosList expectedCpiInfo
          rw [hDlenEq, hSigEq, hWrtEq, ihr (p + 56) (fun a ha => hrs a (List.mem_cons_of_mem r0 ha))]
      exact hGen rest (infosPtr + 56) (fun a ha => hAccs a (List.mem_cons_of_mem acc ha))
    refine ⟨hs2.1.trans hs1.1, hs2.2.1.trans hs1.2.1, hs2.2.2.1.trans hs1.2.2.1,
      hs2.2.2.2.1.trans hs1.2.2.2.1, hs2.2.2.2.2.1.trans hSlot1, ?_, ?_⟩
    · rw [hLen]
      unfold decodeCpiInfos expectedCpiInfosList
      have hWord : ∀ c : UInt64, c.toNat + 8 ≤ 56 →
          memReadU64 s'.mem (infosPtr + c) = s1.readU64 (infosPtr + c) := by
        intro c hc
        rw [← memReadU64_eq_readU64]
        have hPc : (infosPtr + c).toNat = infosPtr.toNat + c.toNat :=
          u64_add_toNat_noWrap (by simp only [hLen] at hLo; omega)
        apply memReadU64_eq_of_8bytes; intro j hj
        exact hs2.2.2.2.2.2.2 _ fun hin => by
          unfold inSpanNat at hin
          rw [hP56, u64_add_ofNat_toNat_noWrap (by rw [hPc]; simp only [hLen] at hLo; omega), hPc] at hin
          omega
      have hByte : ∀ c : UInt64, c.toNat < 56 → s'.mem (infosPtr + c) = s1.mem (infosPtr + c) := by
        intro c hc
        exact hs2.2.2.2.2.2.2 _ fun hin => by
          unfold inSpanNat at hin
          rw [hP56, u64_add_toNat_noWrap (by simp only [hLen] at hLo; omega)] at hin; omega
      have hW0 : memReadU64 s'.mem infosPtr = s1.readU64 infosPtr := by
        simpa [u64_add_0] using hWord 0 (by decide)
      rw [hW0, hWord 8 (by decide), hWord 16 (by decide), hWord 24 (by decide), hWord 32 (by decide),
          hByte 48 (by decide), hByte 49 (by decide),
          hs1.2.2.2.2.1, hs1.2.2.2.2.2.1, hs1.2.2.2.2.2.2.1, hs1.2.2.2.2.2.2.2.1,
          hs1.2.2.2.2.2.2.2.2.1, hs1.2.2.2.2.2.2.2.2.2.1, hs1.2.2.2.2.2.2.2.2.2.2.1,
          hs2.2.2.2.2.2.1, hRestExp]
      rfl
    · intro x hx
      rw [hs2.2.2.2.2.2.2 x (fun hin => hx ⟨by unfold inSpanNat at hin; rw [hP56] at hin; omega,
            by unfold inSpanNat at hin; rw [hP56] at hin; simp only [hLen]; omega⟩),
          hs1.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => hx ⟨hin.1, by simp only [hLen]; have := hin.2; omega⟩)]

/-- Eliminate `let rc ← m; SolanaM.require (rc == 0) err` cleanly to `m s = .ok 0 s'`. -/
theorem cpi_require_rc0_elim {m : SolanaM UInt64} {err : UInt64 → UInt64} {s s' : SvmState}
    (h : (do let rc ← m; SolanaM.require (rc == 0) (err rc)) s = .ok () s') :
    m s = .ok 0 s' := by
  rcases (bind_ok_iff m _ () s s').mp h with ⟨rc, s1, hm, hreq⟩
  unfold SolanaM.require SolanaM.fail at hreq
  by_cases h0 : (rc == 0) = true
  · simp only [h0, ↓reduceIte, SolanaM.pure] at hreq
    cases hreq
    rw [beq_iff_eq.mp h0] at hm
    exact hm
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hreq
    cases hreq

/-- **MASTER GENERIC CPI CALL-SITE SPEC (`cpi_setup_and_invoke_spec`)**:
    Combines `writeMetasList`, `writeInfosList`, `CPI.writeInstruction`, and `sysInvokeSignedC_ok0_elim`
    into ONE reusable theorem for ANY number `n ≤ 255` of accounts!
    Eliminates all scratch-frame marshaling & read-over-write boilerplate at every CPI call site. -/
theorem cpi_setup_and_invoke_spec
    (ixPtr metasPtr infosPtr progKeyPtr dataPtr dataLen seedsPtr seedsLen : UInt64)
    (entries : List (AccountView × UInt8 × UInt8))
    (s0 s' : SvmState)
    (hLenLe : entries.length ≤ 255)
    (hIxLo : ixPtr.toNat + 40 ≤ ACC_MEM_LO.toNat)
    (hMetasLo : metasPtr.toNat + 16 * entries.length ≤ ACC_MEM_LO.toNat)
    (hInfosLo : infosPtr.toNat + 56 * entries.length ≤ ACC_MEM_LO.toNat)
    (hDisjIxMetas : ixPtr.toNat + 40 ≤ metasPtr.toNat ∨ metasPtr.toNat + 16 * entries.length ≤ ixPtr.toNat)
    (hDisjIxInfos : ixPtr.toNat + 40 ≤ infosPtr.toNat ∨ infosPtr.toNat + 56 * entries.length ≤ ixPtr.toNat)
    (hDisjMetasInfos : metasPtr.toNat + 16 * entries.length ≤ infosPtr.toNat ∨
      infosPtr.toNat + 56 * entries.length ≤ metasPtr.toNat)
    (hAccs : ∀ e ∈ entries, ACC_MEM_LO.toNat ≤ e.1.toNat ∧ e.1.toNat + 88 ≤ 2 ^ 64)
    (hOk : (do
      writeMetasList metasPtr entries
      writeInfosList infosPtr (entries.map Prod.fst)
      CPI.writeInstruction ixPtr progKeyPtr metasPtr (UInt64.ofNat entries.length) dataPtr dataLen
      sysInvokeSignedC ixPtr infosPtr (UInt64.ofNat entries.length) seedsPtr seedsLen) s0 = .ok 0 s') :
    ∃ (sPre : SvmState) (proposedMem : UInt64 → UInt8),
      let inv := decodeCpiInvocation sPre.mem ixPtr infosPtr (UInt64.ofNat entries.length)
        seedsPtr seedsLen s0.callerProgramId s0.txDataAllocated
      sPre.stackSp = s0.stackSp ∧
      sPre.cpiHandler = s0.cpiHandler ∧
      sPre.callerProgramId = s0.callerProgramId ∧
      sPre.txDataAllocated = s0.txDataAllocated ∧
      sPre.slot = s0.slot ∧
      (∀ x : UInt64, ¬ inSpanNat ixPtr 40 x → ¬ inSpanNat metasPtr (16 * entries.length) x →
        ¬ inSpanNat infosPtr (56 * entries.length) x → sPre.mem x = s0.mem x) ∧
      inv.progKeyPtr = progKeyPtr ∧
      inv.metasPtr = metasPtr ∧
      inv.metasLen = UInt64.ofNat entries.length ∧
      inv.dataPtr = dataPtr ∧
      inv.dataLen = dataLen ∧
      inv.seedsPtr = seedsPtr ∧
      inv.seedsLen = seedsLen ∧
      decodeCpiMetas sPre.mem inv.metasPtr entries.length = expectedCpiMetasList entries ∧
      inv.infos = expectedCpiInfosList s0 infosPtr (entries.map Prod.fst) ∧
      cpiPrivilegesValid sPre.mem inv = true ∧
      s0.cpiHandler sPre.mem inv = (0, proposedMem) ∧
      s'.stackSp = s0.stackSp ∧
      s'.cpiHandler = s0.cpiHandler ∧
      s'.callerProgramId = s0.callerProgramId ∧
      s'.slot = s0.slot ∧
      (∀ a : UInt64, s'.mem a =
        if cpiAddrWritable sPre.mem proposedMem inv a then proposedMem a else sPre.mem a) := by
  have hAccLoLt : ACC_MEM_LO.toNat < 2 ^ 64 := by decide
  rcases (bind_ok_iff _ _ 0 s0 s').mp hOk with ⟨_, s1, hMetas, hRest1⟩
  rcases (bind_ok_iff _ _ 0 s1 s').mp hRest1 with ⟨_, s2, hInfos, hRest2⟩
  rcases (bind_ok_iff _ _ 0 s2 s').mp hRest2 with ⟨_, sPre, hIx, hSys⟩
  have hm1 := writeMetasList_ok_spec entries metasPtr s0 s1 (by omega) hMetas
  have hMapLen : (entries.map Prod.fst).length = entries.length := List.length_map _
  have hm2 := writeInfosList_ok_spec (entries.map Prod.fst) infosPtr s1 s2
    (by rw [hMapLen]; exact hInfosLo)
    (fun a ha => by obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha; exact hAccs e he) hInfos
  have hm3 := writeInstruction_ok_spec ixPtr progKeyPtr metasPtr (UInt64.ofNat entries.length)
    dataPtr dataLen s2 sPre (by omega) hIx
  have hSlot3 : sPre.slot = s2.slot := by
    unfold CPI.writeInstruction storeU64 rawStoreU64 at hIx
    simp only [Bind.bind, SolanaM.bind] at hIx; cases hIx; rfl
  have hSpPre : sPre.stackSp = s0.stackSp := hm3.1.trans (hm2.1.trans hm1.1)
  have hCpiPre : sPre.cpiHandler = s0.cpiHandler := hm3.2.1.trans (hm2.2.1.trans hm1.2.1)
  have hPidPre : sPre.callerProgramId = s0.callerProgramId := hm3.2.2.1.trans (hm2.2.2.1.trans hm1.2.2.1)
  have hTxPre : sPre.txDataAllocated = s0.txDataAllocated := hm3.2.2.2.1.trans (hm2.2.2.2.1.trans hm1.2.2.2.1)
  have hSlotPre : sPre.slot = s0.slot := hSlot3.trans (hm2.2.2.2.2.1.trans hm1.2.2.2.2.1)
  have hFramePre : ∀ x : UInt64, ¬ inSpanNat ixPtr 40 x → ¬ inSpanNat metasPtr (16 * entries.length) x →
      ¬ inSpanNat infosPtr (56 * entries.length) x → sPre.mem x = s0.mem x := fun x h1 h2 h3 => by
    rw [hm3.2.2.2.2.2.2.2.2.2 x h1, hm2.2.2.2.2.2.2 x (by rw [hMapLen]; exact h3), hm1.2.2.2.2.2.2 x h2]
  have hLenNat : (UInt64.ofNat entries.length).toNat = entries.length := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hExpInfosEq : expectedCpiInfosList s1 infosPtr (entries.map Prod.fst) =
      expectedCpiInfosList s0 infosPtr (entries.map Prod.fst) := by
    have hGen : ∀ (rs : List AccountView) (p : Ptr),
        (∀ a ∈ rs, ACC_MEM_LO.toNat ≤ a.toNat ∧ a.toNat + 88 ≤ 2 ^ 64) →
        expectedCpiInfosList s1 p rs = expectedCpiInfosList s0 p rs := by
      intro rs
      induction rs with
      | nil => intro _ _; rfl
      | cons r0 rs' ihr =>
        intro p hrs
        have hr0 := hrs r0 List.mem_cons_self
        have hOut : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s1.mem x = s0.mem x := fun x hx =>
          hm1.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega)
        have hDlenEq : s1.readU64 (r0 + ABI.accDataLenOffset) = s0.readU64 (r0 + ABI.accDataLenOffset) := by
          have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
          have hR80 : (r0 + ABI.accDataLenOffset).toNat = r0.toNat + 80 := by
            rw [u64_add_toNat_noWrap (by rw [h80]; omega), h80]
          exact readU64_eq_of_memEqRange (by rw [hR80]; omega) fun x hx =>
            hOut x (by unfold inSpan at hx; rw [hR80] at hx; omega)
        have hSigEq : s1.mem (r0 + ABI.accIsSignerOffset) = s0.mem (r0 + ABI.accIsSignerOffset) := by
          have h1o : ABI.accIsSignerOffset.toNat = 1 := rfl
          exact hOut _ (by rw [u64_add_toNat_noWrap (by rw [h1o]; omega), h1o]; omega)
        have hWrtEq : s1.mem (r0 + ABI.accIsWritableOffset) = s0.mem (r0 + ABI.accIsWritableOffset) := by
          have h2o : ABI.accIsWritableOffset.toNat = 2 := rfl
          exact hOut _ (by rw [u64_add_toNat_noWrap (by rw [h2o]; omega), h2o]; omega)
        unfold expectedCpiInfosList expectedCpiInfo
        rw [hDlenEq, hSigEq, hWrtEq, ihr (p + 56) (fun a ha => hrs a (List.mem_cons_of_mem r0 ha))]
    exact hGen _ infosPtr (fun a ha => by obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha; exact hAccs e he)
  have hDecMetas : decodeCpiMetas sPre.mem metasPtr entries.length = expectedCpiMetasList entries := by
    rw [decodeCpiMetas_congr (m1 := sPre.mem) (m2 := s1.mem) metasPtr entries.length (by omega)
          fun x hx => by
            have hNotIx : ¬ inSpanNat ixPtr 40 x := fun hin => by
              unfold inSpanNat at hx hin; rcases hDisjIxMetas with h | h <;> omega
            have hNotInf : ¬ inSpanNat infosPtr (56 * entries.length) x := fun hin => by
              unfold inSpanNat at hx hin; rcases hDisjMetasInfos with h | h <;> omega
            rw [hm3.2.2.2.2.2.2.2.2.2 x hNotIx, hm2.2.2.2.2.2.2 x (by rw [hMapLen]; exact hNotInf)],
        hm1.2.2.2.2.2.1]
  have hDecInfos : decodeCpiInfos sPre.mem infosPtr entries.length =
      expectedCpiInfosList s0 infosPtr (entries.map Prod.fst) := by
    rw [decodeCpiInfos_congr (m1 := sPre.mem) (m2 := s2.mem) infosPtr entries.length (by omega)
          fun x hx => hm3.2.2.2.2.2.2.2.2.2 x fun hin => by
            unfold inSpanNat at hx hin; rcases hDisjIxInfos with h | h <;> omega,
        ← hMapLen, hm2.2.2.2.2.2.1, hExpInfosEq]
  obtain ⟨_, _, hPriv, proposedMem, hCall, hSp', hCpi', hPid', hSlot', hMem'⟩ :=
    sysInvokeSignedC_ok0_elim ixPtr infosPtr (UInt64.ofNat entries.length) seedsPtr seedsLen sPre s' hSys
  rw [hPidPre, hTxPre] at hPriv hCall hMem'
  rw [hCpiPre] at hCall hCpi'
  rw [hSpPre] at hSp'
  rw [hPidPre] at hPid'
  rw [hSlotPre] at hSlot'
  refine ⟨sPre, proposedMem, hSpPre, hCpiPre, hPidPre, hTxPre, hSlotPre, hFramePre,
    hm3.2.2.2.2.1, hm3.2.2.2.2.2.1, hm3.2.2.2.2.2.2.1, hm3.2.2.2.2.2.2.2.1, hm3.2.2.2.2.2.2.2.2.1,
    rfl, rfl, ?_, ?_, hPriv, hCall, hSp', hCpi', hPid', hSlot', hMem'⟩
  · dsimp only [decodeCpiInvocation]
    rw [memReadU64_eq_readU64, hm3.2.2.2.2.2.1]
    exact hDecMetas
  · dsimp only [decodeCpiInvocation]
    rw [hLenNat]
    exact hDecInfos

/-! #### 4.1 Concrete 1-, 2-, 3-, and 4-Account CPI Call-Site Helpers -/

private theorem writeMetasList_1 (p : Ptr) (a0 : AccountView) (w0 sg0 : UInt8) :
    writeMetasList p [(a0, w0, sg0)] = CPI.writeMeta p a0 w0 sg0 := by
  funext s
  unfold writeMetasList
  change (CPI.writeMeta p a0 w0 sg0 >>= fun _ => SolanaM.pure ()) s = _
  cases h : CPI.writeMeta p a0 w0 sg0 s with
  | ok u st => cases u; simp [Bind.bind, SolanaM.bind, SolanaM.pure, h]
  | err c st => simp [Bind.bind, SolanaM.bind, h]

private theorem writeMetasList_2 (p : Ptr) (a0 a1 : AccountView) (w0 sg0 w1 sg1 : UInt8) :
    writeMetasList p [(a0, w0, sg0), (a1, w1, sg1)] =
      (do CPI.writeMeta p a0 w0 sg0; CPI.writeMeta (p + 16) a1 w1 sg1) := by
  unfold writeMetasList
  rw [show writeMetasList (p + 16) [(a1, w1, sg1)] = CPI.writeMeta (p + 16) a1 w1 sg1 from
    writeMetasList_1 (p + 16) a1 w1 sg1]

private theorem writeMetasList_3 (p : Ptr) (a0 a1 a2 : AccountView)
    (w0 sg0 w1 sg1 w2 sg2 : UInt8) :
    writeMetasList p [(a0, w0, sg0), (a1, w1, sg1), (a2, w2, sg2)] =
      (do CPI.writeMeta p a0 w0 sg0
          CPI.writeMeta (p + 16) a1 w1 sg1
          CPI.writeMeta (p + 32) a2 w2 sg2) := by
  have h32 : p + 16 + 16 = p + 32 := by rw [u64_add_assoc]; rfl
  unfold writeMetasList
  rw [show writeMetasList (p + 16) [(a1, w1, sg1), (a2, w2, sg2)] =
      (do CPI.writeMeta (p + 16) a1 w1 sg1; CPI.writeMeta (p + 16 + 16) a2 w2 sg2) from
    writeMetasList_2 (p + 16) a1 a2 w1 sg1 w2 sg2, h32]

private theorem writeMetasList_4 (p : Ptr) (a0 a1 a2 a3 : AccountView)
    (w0 sg0 w1 sg1 w2 sg2 w3 sg3 : UInt8) :
    writeMetasList p [(a0, w0, sg0), (a1, w1, sg1), (a2, w2, sg2), (a3, w3, sg3)] =
      (do CPI.writeMeta p a0 w0 sg0
          CPI.writeMeta (p + 16) a1 w1 sg1
          CPI.writeMeta (p + 32) a2 w2 sg2
          CPI.writeMeta (p + 48) a3 w3 sg3) := by
  have h32 : p + 16 + 16 = p + 32 := by rw [u64_add_assoc]; rfl
  have h48 : p + 16 + 32 = p + 48 := by rw [u64_add_assoc]; rfl
  unfold writeMetasList
  rw [show writeMetasList (p + 16) [(a1, w1, sg1), (a2, w2, sg2), (a3, w3, sg3)] =
      (do CPI.writeMeta (p + 16) a1 w1 sg1
          CPI.writeMeta (p + 16 + 16) a2 w2 sg2
          CPI.writeMeta (p + 16 + 32) a3 w3 sg3) from
    writeMetasList_3 (p + 16) a1 a2 a3 w1 sg1 w2 sg2 w3 sg3, h32, h48]

private theorem writeInfosList_1 (p : Ptr) (a0 : AccountView) :
    writeInfosList p [a0] = CPI.writeAccountInfo p a0 := by
  funext s
  unfold writeInfosList
  change (CPI.writeAccountInfo p a0 >>= fun _ => SolanaM.pure ()) s = _
  cases h : CPI.writeAccountInfo p a0 s with
  | ok u st => cases u; simp [Bind.bind, SolanaM.bind, SolanaM.pure, h]
  | err c st => simp [Bind.bind, SolanaM.bind, h]

private theorem writeInfosList_2 (p : Ptr) (a0 a1 : AccountView) :
    writeInfosList p [a0, a1] =
      (do CPI.writeAccountInfo p a0; CPI.writeAccountInfo (p + 56) a1) := by
  unfold writeInfosList
  rw [show writeInfosList (p + 56) [a1] = CPI.writeAccountInfo (p + 56) a1 from
    writeInfosList_1 (p + 56) a1]

private theorem writeInfosList_3 (p : Ptr) (a0 a1 a2 : AccountView) :
    writeInfosList p [a0, a1, a2] =
      (do CPI.writeAccountInfo p a0
          CPI.writeAccountInfo (p + 56) a1
          CPI.writeAccountInfo (p + 112) a2) := by
  have h112 : p + 56 + 56 = p + 112 := by rw [u64_add_assoc]; rfl
  unfold writeInfosList
  rw [show writeInfosList (p + 56) [a1, a2] =
      (do CPI.writeAccountInfo (p + 56) a1; CPI.writeAccountInfo (p + 56 + 56) a2) from
    writeInfosList_2 (p + 56) a1 a2, h112]

private theorem writeInfosList_4 (p : Ptr) (a0 a1 a2 a3 : AccountView) :
    writeInfosList p [a0, a1, a2, a3] =
      (do CPI.writeAccountInfo p a0
          CPI.writeAccountInfo (p + 56) a1
          CPI.writeAccountInfo (p + 112) a2
          CPI.writeAccountInfo (p + 168) a3) := by
  have h112 : p + 56 + 56 = p + 112 := by rw [u64_add_assoc]; rfl
  have h168 : p + 56 + 112 = p + 168 := by rw [u64_add_assoc]; rfl
  unfold writeInfosList
  rw [show writeInfosList (p + 56) [a1, a2, a3] =
      (do CPI.writeAccountInfo (p + 56) a1
          CPI.writeAccountInfo (p + 56 + 56) a2
          CPI.writeAccountInfo (p + 56 + 112) a3) from
    writeInfosList_3 (p + 56) a1 a2 a3, h112, h168]

/-- **1-Account CPI Call-Site Spec (`cpi_setup_and_invoke1_spec`)**. -/
theorem cpi_setup_and_invoke1_spec
    (ixPtr metasPtr infosPtr progKeyPtr dataPtr dataLen seedsPtr seedsLen : UInt64)
    (a0 : AccountView) (w0 sg0 : UInt8) (s0 s' : SvmState)
    (hIxLo : ixPtr.toNat + 40 ≤ ACC_MEM_LO.toNat)
    (hMetasLo : metasPtr.toNat + 16 ≤ ACC_MEM_LO.toNat)
    (hInfosLo : infosPtr.toNat + 56 ≤ ACC_MEM_LO.toNat)
    (hDisjIxMetas : ixPtr.toNat + 40 ≤ metasPtr.toNat ∨ metasPtr.toNat + 16 ≤ ixPtr.toNat)
    (hDisjIxInfos : ixPtr.toNat + 40 ≤ infosPtr.toNat ∨ infosPtr.toNat + 56 ≤ ixPtr.toNat)
    (hDisjMetasInfos : metasPtr.toNat + 16 ≤ infosPtr.toNat ∨ infosPtr.toNat + 56 ≤ metasPtr.toNat)
    (hA0 : ACC_MEM_LO.toNat ≤ a0.toNat ∧ a0.toNat + 88 ≤ 2 ^ 64)
    (hOk : (do
      CPI.writeMeta metasPtr a0 w0 sg0
      CPI.writeAccountInfo infosPtr a0
      CPI.writeInstruction ixPtr progKeyPtr metasPtr 1 dataPtr dataLen
      sysInvokeSignedC ixPtr infosPtr 1 seedsPtr seedsLen) s0 = .ok 0 s') :
    ∃ (sPre : SvmState) (proposedMem : UInt64 → UInt8),
      let inv := decodeCpiInvocation sPre.mem ixPtr infosPtr 1 seedsPtr seedsLen
        s0.callerProgramId s0.txDataAllocated
      sPre.stackSp = s0.stackSp ∧ sPre.cpiHandler = s0.cpiHandler ∧
      sPre.callerProgramId = s0.callerProgramId ∧ sPre.txDataAllocated = s0.txDataAllocated ∧
      sPre.slot = s0.slot ∧
      (∀ x : UInt64, ¬ inSpanNat ixPtr 40 x → ¬ inSpanNat metasPtr 16 x →
        ¬ inSpanNat infosPtr 56 x → sPre.mem x = s0.mem x) ∧
      inv.progKeyPtr = progKeyPtr ∧ inv.metasPtr = metasPtr ∧ inv.metasLen = 1 ∧
      inv.dataPtr = dataPtr ∧ inv.dataLen = dataLen ∧ inv.seedsPtr = seedsPtr ∧ inv.seedsLen = seedsLen ∧
      decodeCpiMetas sPre.mem inv.metasPtr 1 = [expectedCpiMeta a0 w0 sg0] ∧
      inv.infos = [expectedCpiInfo s0 infosPtr a0] ∧
      cpiPrivilegesValid sPre.mem inv = true ∧
      s0.cpiHandler sPre.mem inv = (0, proposedMem) ∧
      s'.stackSp = s0.stackSp ∧ s'.cpiHandler = s0.cpiHandler ∧
      s'.callerProgramId = s0.callerProgramId ∧ s'.slot = s0.slot ∧
      (∀ a : UInt64, s'.mem a =
        if cpiAddrWritable sPre.mem proposedMem inv a then proposedMem a else sPre.mem a) := by
  have hL := cpi_setup_and_invoke_spec ixPtr metasPtr infosPtr progKeyPtr dataPtr dataLen seedsPtr seedsLen
    [(a0, w0, sg0)] s0 s' (by simp) hIxLo hMetasLo hInfosLo hDisjIxMetas hDisjIxInfos hDisjMetasInfos
    (by intro e he; simp only [List.mem_singleton] at he; subst he; exact hA0)
    (by rw [writeMetasList_1, List.map_cons, List.map_nil, writeInfosList_1]; exact hOk)
  simpa [expectedCpiMetasList, expectedCpiInfosList] using hL

/-- **1-Account CPI Call-Site Spec with `SolanaM.require (rc == 0)`**. -/
theorem cpi_setup_and_invoke1_require_spec
    (ixPtr metasPtr infosPtr progKeyPtr dataPtr dataLen seedsPtr seedsLen : UInt64)
    (a0 : AccountView) (w0 sg0 : UInt8) (err : UInt64 → UInt64) (s0 s' : SvmState)
    (hIxLo : ixPtr.toNat + 40 ≤ ACC_MEM_LO.toNat)
    (hMetasLo : metasPtr.toNat + 16 ≤ ACC_MEM_LO.toNat)
    (hInfosLo : infosPtr.toNat + 56 ≤ ACC_MEM_LO.toNat)
    (hDisjIxMetas : ixPtr.toNat + 40 ≤ metasPtr.toNat ∨ metasPtr.toNat + 16 ≤ ixPtr.toNat)
    (hDisjIxInfos : ixPtr.toNat + 40 ≤ infosPtr.toNat ∨ infosPtr.toNat + 56 ≤ ixPtr.toNat)
    (hDisjMetasInfos : metasPtr.toNat + 16 ≤ infosPtr.toNat ∨ infosPtr.toNat + 56 ≤ metasPtr.toNat)
    (hA0 : ACC_MEM_LO.toNat ≤ a0.toNat ∧ a0.toNat + 88 ≤ 2 ^ 64)
    (hOk : (do
      CPI.writeMeta metasPtr a0 w0 sg0
      CPI.writeAccountInfo infosPtr a0
      CPI.writeInstruction ixPtr progKeyPtr metasPtr 1 dataPtr dataLen
      let rc ← sysInvokeSignedC ixPtr infosPtr 1 seedsPtr seedsLen
      SolanaM.require (rc == 0) (err rc)) s0 = .ok () s') :
    ∃ (sPre : SvmState) (proposedMem : UInt64 → UInt8),
      let inv := decodeCpiInvocation sPre.mem ixPtr infosPtr 1 seedsPtr seedsLen
        s0.callerProgramId s0.txDataAllocated
      sPre.stackSp = s0.stackSp ∧ sPre.cpiHandler = s0.cpiHandler ∧
      sPre.callerProgramId = s0.callerProgramId ∧ sPre.txDataAllocated = s0.txDataAllocated ∧
      sPre.slot = s0.slot ∧
      (∀ x : UInt64, ¬ inSpanNat ixPtr 40 x → ¬ inSpanNat metasPtr 16 x →
        ¬ inSpanNat infosPtr 56 x → sPre.mem x = s0.mem x) ∧
      inv.progKeyPtr = progKeyPtr ∧ inv.metasPtr = metasPtr ∧ inv.metasLen = 1 ∧
      inv.dataPtr = dataPtr ∧ inv.dataLen = dataLen ∧ inv.seedsPtr = seedsPtr ∧ inv.seedsLen = seedsLen ∧
      decodeCpiMetas sPre.mem inv.metasPtr 1 = [expectedCpiMeta a0 w0 sg0] ∧
      inv.infos = [expectedCpiInfo s0 infosPtr a0] ∧
      cpiPrivilegesValid sPre.mem inv = true ∧
      s0.cpiHandler sPre.mem inv = (0, proposedMem) ∧
      s'.stackSp = s0.stackSp ∧ s'.cpiHandler = s0.cpiHandler ∧
      s'.callerProgramId = s0.callerProgramId ∧ s'.slot = s0.slot ∧
      (∀ a : UInt64, s'.mem a =
        if cpiAddrWritable sPre.mem proposedMem inv a then proposedMem a else sPre.mem a) := by
  have h0 : (do
      CPI.writeMeta metasPtr a0 w0 sg0
      CPI.writeAccountInfo infosPtr a0
      CPI.writeInstruction ixPtr progKeyPtr metasPtr 1 dataPtr dataLen
      sysInvokeSignedC ixPtr infosPtr 1 seedsPtr seedsLen) s0 = .ok 0 s' := by
    apply cpi_require_rc0_elim (err := err)
    simpa only [bind_assoc] using hOk
  exact cpi_setup_and_invoke1_spec ixPtr metasPtr infosPtr progKeyPtr dataPtr dataLen seedsPtr seedsLen
    a0 w0 sg0 s0 s' hIxLo hMetasLo hInfosLo hDisjIxMetas hDisjIxInfos hDisjMetasInfos hA0 h0

/-- **2-Account CPI Call-Site Spec (`cpi_setup_and_invoke2_spec`)**. -/
theorem cpi_setup_and_invoke2_spec
    (ixPtr metasPtr infosPtr progKeyPtr dataPtr dataLen seedsPtr seedsLen : UInt64)
    (a0 a1 : AccountView) (w0 sg0 w1 sg1 : UInt8) (s0 s' : SvmState)
    (hIxLo : ixPtr.toNat + 40 ≤ ACC_MEM_LO.toNat)
    (hMetasLo : metasPtr.toNat + 32 ≤ ACC_MEM_LO.toNat)
    (hInfosLo : infosPtr.toNat + 112 ≤ ACC_MEM_LO.toNat)
    (hDisjIxMetas : ixPtr.toNat + 40 ≤ metasPtr.toNat ∨ metasPtr.toNat + 32 ≤ ixPtr.toNat)
    (hDisjIxInfos : ixPtr.toNat + 40 ≤ infosPtr.toNat ∨ infosPtr.toNat + 112 ≤ ixPtr.toNat)
    (hDisjMetasInfos : metasPtr.toNat + 32 ≤ infosPtr.toNat ∨ infosPtr.toNat + 112 ≤ metasPtr.toNat)
    (hA0 : ACC_MEM_LO.toNat ≤ a0.toNat ∧ a0.toNat + 88 ≤ 2 ^ 64)
    (hA1 : ACC_MEM_LO.toNat ≤ a1.toNat ∧ a1.toNat + 88 ≤ 2 ^ 64)
    (hOk : (do
      CPI.writeMeta metasPtr a0 w0 sg0
      CPI.writeMeta (metasPtr + 16) a1 w1 sg1
      CPI.writeAccountInfo infosPtr a0
      CPI.writeAccountInfo (infosPtr + 56) a1
      CPI.writeInstruction ixPtr progKeyPtr metasPtr 2 dataPtr dataLen
      sysInvokeSignedC ixPtr infosPtr 2 seedsPtr seedsLen) s0 = .ok 0 s') :
    ∃ (sPre : SvmState) (proposedMem : UInt64 → UInt8),
      let inv := decodeCpiInvocation sPre.mem ixPtr infosPtr 2 seedsPtr seedsLen
        s0.callerProgramId s0.txDataAllocated
      sPre.stackSp = s0.stackSp ∧ sPre.cpiHandler = s0.cpiHandler ∧
      sPre.callerProgramId = s0.callerProgramId ∧ sPre.txDataAllocated = s0.txDataAllocated ∧
      sPre.slot = s0.slot ∧
      (∀ x : UInt64, ¬ inSpanNat ixPtr 40 x → ¬ inSpanNat metasPtr 32 x →
        ¬ inSpanNat infosPtr 112 x → sPre.mem x = s0.mem x) ∧
      inv.progKeyPtr = progKeyPtr ∧ inv.metasPtr = metasPtr ∧ inv.metasLen = 2 ∧
      inv.dataPtr = dataPtr ∧ inv.dataLen = dataLen ∧ inv.seedsPtr = seedsPtr ∧ inv.seedsLen = seedsLen ∧
      decodeCpiMetas sPre.mem inv.metasPtr 2 = [expectedCpiMeta a0 w0 sg0, expectedCpiMeta a1 w1 sg1] ∧
      inv.infos = [expectedCpiInfo s0 infosPtr a0, expectedCpiInfo s0 (infosPtr + 56) a1] ∧
      cpiPrivilegesValid sPre.mem inv = true ∧
      s0.cpiHandler sPre.mem inv = (0, proposedMem) ∧
      s'.stackSp = s0.stackSp ∧ s'.cpiHandler = s0.cpiHandler ∧
      s'.callerProgramId = s0.callerProgramId ∧ s'.slot = s0.slot ∧
      (∀ a : UInt64, s'.mem a =
        if cpiAddrWritable sPre.mem proposedMem inv a then proposedMem a else sPre.mem a) := by
  have hL := cpi_setup_and_invoke_spec ixPtr metasPtr infosPtr progKeyPtr dataPtr dataLen seedsPtr seedsLen
    [(a0, w0, sg0), (a1, w1, sg1)] s0 s' (by simp) hIxLo hMetasLo hInfosLo hDisjIxMetas hDisjIxInfos hDisjMetasInfos
    (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl; exact hA0; exact hA1)
    (by rw [writeMetasList_2, List.map_cons, List.map_cons, List.map_nil, writeInfosList_2]
        have h2 : UInt64.ofNat [(a0, w0, sg0), (a1, w1, sg1)].length = 2 := rfl
        rw [h2]; simpa only [bind_assoc] using hOk)
  simpa [expectedCpiMetasList, expectedCpiInfosList] using hL

/-- **2-Account CPI Call-Site Spec with `SolanaM.require (rc == 0)`**. -/
theorem cpi_setup_and_invoke2_require_spec
    (ixPtr metasPtr infosPtr progKeyPtr dataPtr dataLen seedsPtr seedsLen : UInt64)
    (a0 a1 : AccountView) (w0 sg0 w1 sg1 : UInt8) (err : UInt64 → UInt64) (s0 s' : SvmState)
    (hIxLo : ixPtr.toNat + 40 ≤ ACC_MEM_LO.toNat)
    (hMetasLo : metasPtr.toNat + 32 ≤ ACC_MEM_LO.toNat)
    (hInfosLo : infosPtr.toNat + 112 ≤ ACC_MEM_LO.toNat)
    (hDisjIxMetas : ixPtr.toNat + 40 ≤ metasPtr.toNat ∨ metasPtr.toNat + 32 ≤ ixPtr.toNat)
    (hDisjIxInfos : ixPtr.toNat + 40 ≤ infosPtr.toNat ∨ infosPtr.toNat + 112 ≤ ixPtr.toNat)
    (hDisjMetasInfos : metasPtr.toNat + 32 ≤ infosPtr.toNat ∨ infosPtr.toNat + 112 ≤ metasPtr.toNat)
    (hA0 : ACC_MEM_LO.toNat ≤ a0.toNat ∧ a0.toNat + 88 ≤ 2 ^ 64)
    (hA1 : ACC_MEM_LO.toNat ≤ a1.toNat ∧ a1.toNat + 88 ≤ 2 ^ 64)
    (hOk : (do
      CPI.writeMeta metasPtr a0 w0 sg0
      CPI.writeMeta (metasPtr + 16) a1 w1 sg1
      CPI.writeAccountInfo infosPtr a0
      CPI.writeAccountInfo (infosPtr + 56) a1
      CPI.writeInstruction ixPtr progKeyPtr metasPtr 2 dataPtr dataLen
      let rc ← sysInvokeSignedC ixPtr infosPtr 2 seedsPtr seedsLen
      SolanaM.require (rc == 0) (err rc)) s0 = .ok () s') :
    ∃ (sPre : SvmState) (proposedMem : UInt64 → UInt8),
      let inv := decodeCpiInvocation sPre.mem ixPtr infosPtr 2 seedsPtr seedsLen
        s0.callerProgramId s0.txDataAllocated
      sPre.stackSp = s0.stackSp ∧ sPre.cpiHandler = s0.cpiHandler ∧
      sPre.callerProgramId = s0.callerProgramId ∧ sPre.txDataAllocated = s0.txDataAllocated ∧
      sPre.slot = s0.slot ∧
      (∀ x : UInt64, ¬ inSpanNat ixPtr 40 x → ¬ inSpanNat metasPtr 32 x →
        ¬ inSpanNat infosPtr 112 x → sPre.mem x = s0.mem x) ∧
      inv.progKeyPtr = progKeyPtr ∧ inv.metasPtr = metasPtr ∧ inv.metasLen = 2 ∧
      inv.dataPtr = dataPtr ∧ inv.dataLen = dataLen ∧ inv.seedsPtr = seedsPtr ∧ inv.seedsLen = seedsLen ∧
      decodeCpiMetas sPre.mem inv.metasPtr 2 = [expectedCpiMeta a0 w0 sg0, expectedCpiMeta a1 w1 sg1] ∧
      inv.infos = [expectedCpiInfo s0 infosPtr a0, expectedCpiInfo s0 (infosPtr + 56) a1] ∧
      cpiPrivilegesValid sPre.mem inv = true ∧
      s0.cpiHandler sPre.mem inv = (0, proposedMem) ∧
      s'.stackSp = s0.stackSp ∧ s'.cpiHandler = s0.cpiHandler ∧
      s'.callerProgramId = s0.callerProgramId ∧ s'.slot = s0.slot ∧
      (∀ a : UInt64, s'.mem a =
        if cpiAddrWritable sPre.mem proposedMem inv a then proposedMem a else sPre.mem a) := by
  have h0 : (do
      CPI.writeMeta metasPtr a0 w0 sg0
      CPI.writeMeta (metasPtr + 16) a1 w1 sg1
      CPI.writeAccountInfo infosPtr a0
      CPI.writeAccountInfo (infosPtr + 56) a1
      CPI.writeInstruction ixPtr progKeyPtr metasPtr 2 dataPtr dataLen
      sysInvokeSignedC ixPtr infosPtr 2 seedsPtr seedsLen) s0 = .ok 0 s' := by
    apply cpi_require_rc0_elim (err := err)
    simpa only [bind_assoc] using hOk
  exact cpi_setup_and_invoke2_spec ixPtr metasPtr infosPtr progKeyPtr dataPtr dataLen seedsPtr seedsLen
    a0 a1 w0 sg0 w1 sg1 s0 s' hIxLo hMetasLo hInfosLo hDisjIxMetas hDisjIxInfos hDisjMetasInfos hA0 hA1 h0

/-- **3-Account CPI Call-Site Spec (`cpi_setup_and_invoke3_spec`)**. -/
theorem cpi_setup_and_invoke3_spec
    (ixPtr metasPtr infosPtr progKeyPtr dataPtr dataLen seedsPtr seedsLen : UInt64)
    (a0 a1 a2 : AccountView) (w0 sg0 w1 sg1 w2 sg2 : UInt8) (s0 s' : SvmState)
    (hIxLo : ixPtr.toNat + 40 ≤ ACC_MEM_LO.toNat)
    (hMetasLo : metasPtr.toNat + 48 ≤ ACC_MEM_LO.toNat)
    (hInfosLo : infosPtr.toNat + 168 ≤ ACC_MEM_LO.toNat)
    (hDisjIxMetas : ixPtr.toNat + 40 ≤ metasPtr.toNat ∨ metasPtr.toNat + 48 ≤ ixPtr.toNat)
    (hDisjIxInfos : ixPtr.toNat + 40 ≤ infosPtr.toNat ∨ infosPtr.toNat + 168 ≤ ixPtr.toNat)
    (hDisjMetasInfos : metasPtr.toNat + 48 ≤ infosPtr.toNat ∨ infosPtr.toNat + 168 ≤ metasPtr.toNat)
    (hA0 : ACC_MEM_LO.toNat ≤ a0.toNat ∧ a0.toNat + 88 ≤ 2 ^ 64)
    (hA1 : ACC_MEM_LO.toNat ≤ a1.toNat ∧ a1.toNat + 88 ≤ 2 ^ 64)
    (hA2 : ACC_MEM_LO.toNat ≤ a2.toNat ∧ a2.toNat + 88 ≤ 2 ^ 64)
    (hOk : (do
      CPI.writeMeta metasPtr a0 w0 sg0
      CPI.writeMeta (metasPtr + 16) a1 w1 sg1
      CPI.writeMeta (metasPtr + 32) a2 w2 sg2
      CPI.writeAccountInfo infosPtr a0
      CPI.writeAccountInfo (infosPtr + 56) a1
      CPI.writeAccountInfo (infosPtr + 112) a2
      CPI.writeInstruction ixPtr progKeyPtr metasPtr 3 dataPtr dataLen
      sysInvokeSignedC ixPtr infosPtr 3 seedsPtr seedsLen) s0 = .ok 0 s') :
    ∃ (sPre : SvmState) (proposedMem : UInt64 → UInt8),
      let inv := decodeCpiInvocation sPre.mem ixPtr infosPtr 3 seedsPtr seedsLen
        s0.callerProgramId s0.txDataAllocated
      sPre.stackSp = s0.stackSp ∧ sPre.cpiHandler = s0.cpiHandler ∧
      sPre.callerProgramId = s0.callerProgramId ∧ sPre.txDataAllocated = s0.txDataAllocated ∧
      sPre.slot = s0.slot ∧
      (∀ x : UInt64, ¬ inSpanNat ixPtr 40 x → ¬ inSpanNat metasPtr 48 x →
        ¬ inSpanNat infosPtr 168 x → sPre.mem x = s0.mem x) ∧
      inv.progKeyPtr = progKeyPtr ∧ inv.metasPtr = metasPtr ∧ inv.metasLen = 3 ∧
      inv.dataPtr = dataPtr ∧ inv.dataLen = dataLen ∧ inv.seedsPtr = seedsPtr ∧ inv.seedsLen = seedsLen ∧
      decodeCpiMetas sPre.mem inv.metasPtr 3 =
        [expectedCpiMeta a0 w0 sg0, expectedCpiMeta a1 w1 sg1, expectedCpiMeta a2 w2 sg2] ∧
      inv.infos =
        [expectedCpiInfo s0 infosPtr a0, expectedCpiInfo s0 (infosPtr + 56) a1,
         expectedCpiInfo s0 (infosPtr + 112) a2] ∧
      cpiPrivilegesValid sPre.mem inv = true ∧
      s0.cpiHandler sPre.mem inv = (0, proposedMem) ∧
      s'.stackSp = s0.stackSp ∧ s'.cpiHandler = s0.cpiHandler ∧
      s'.callerProgramId = s0.callerProgramId ∧ s'.slot = s0.slot ∧
      (∀ a : UInt64, s'.mem a =
        if cpiAddrWritable sPre.mem proposedMem inv a then proposedMem a else sPre.mem a) := by
  have h112 : infosPtr + 56 + 56 = infosPtr + 112 := by rw [u64_add_assoc]; rfl
  have hL := cpi_setup_and_invoke_spec ixPtr metasPtr infosPtr progKeyPtr dataPtr dataLen seedsPtr seedsLen
    [(a0, w0, sg0), (a1, w1, sg1), (a2, w2, sg2)] s0 s' (by simp)
    hIxLo hMetasLo hInfosLo hDisjIxMetas hDisjIxInfos hDisjMetasInfos
    (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl; exact hA0; exact hA1; exact hA2)
    (by rw [writeMetasList_3, List.map_cons, List.map_cons, List.map_cons, List.map_nil, writeInfosList_3]
        have h3 : UInt64.ofNat [(a0, w0, sg0), (a1, w1, sg1), (a2, w2, sg2)].length = 3 := rfl
        rw [h3]; simpa only [bind_assoc] using hOk)
  simpa [expectedCpiMetasList, expectedCpiInfosList, h112] using hL

/-- **3-Account CPI Call-Site Spec with `SolanaM.require (rc == 0)`**. -/
theorem cpi_setup_and_invoke3_require_spec
    (ixPtr metasPtr infosPtr progKeyPtr dataPtr dataLen seedsPtr seedsLen : UInt64)
    (a0 a1 a2 : AccountView) (w0 sg0 w1 sg1 w2 sg2 : UInt8) (err : UInt64 → UInt64) (s0 s' : SvmState)
    (hIxLo : ixPtr.toNat + 40 ≤ ACC_MEM_LO.toNat)
    (hMetasLo : metasPtr.toNat + 48 ≤ ACC_MEM_LO.toNat)
    (hInfosLo : infosPtr.toNat + 168 ≤ ACC_MEM_LO.toNat)
    (hDisjIxMetas : ixPtr.toNat + 40 ≤ metasPtr.toNat ∨ metasPtr.toNat + 48 ≤ ixPtr.toNat)
    (hDisjIxInfos : ixPtr.toNat + 40 ≤ infosPtr.toNat ∨ infosPtr.toNat + 168 ≤ ixPtr.toNat)
    (hDisjMetasInfos : metasPtr.toNat + 48 ≤ infosPtr.toNat ∨ infosPtr.toNat + 168 ≤ metasPtr.toNat)
    (hA0 : ACC_MEM_LO.toNat ≤ a0.toNat ∧ a0.toNat + 88 ≤ 2 ^ 64)
    (hA1 : ACC_MEM_LO.toNat ≤ a1.toNat ∧ a1.toNat + 88 ≤ 2 ^ 64)
    (hA2 : ACC_MEM_LO.toNat ≤ a2.toNat ∧ a2.toNat + 88 ≤ 2 ^ 64)
    (hOk : (do
      CPI.writeMeta metasPtr a0 w0 sg0
      CPI.writeMeta (metasPtr + 16) a1 w1 sg1
      CPI.writeMeta (metasPtr + 32) a2 w2 sg2
      CPI.writeAccountInfo infosPtr a0
      CPI.writeAccountInfo (infosPtr + 56) a1
      CPI.writeAccountInfo (infosPtr + 112) a2
      CPI.writeInstruction ixPtr progKeyPtr metasPtr 3 dataPtr dataLen
      let rc ← sysInvokeSignedC ixPtr infosPtr 3 seedsPtr seedsLen
      SolanaM.require (rc == 0) (err rc)) s0 = .ok () s') :
    ∃ (sPre : SvmState) (proposedMem : UInt64 → UInt8),
      let inv := decodeCpiInvocation sPre.mem ixPtr infosPtr 3 seedsPtr seedsLen
        s0.callerProgramId s0.txDataAllocated
      sPre.stackSp = s0.stackSp ∧ sPre.cpiHandler = s0.cpiHandler ∧
      sPre.callerProgramId = s0.callerProgramId ∧ sPre.txDataAllocated = s0.txDataAllocated ∧
      sPre.slot = s0.slot ∧
      (∀ x : UInt64, ¬ inSpanNat ixPtr 40 x → ¬ inSpanNat metasPtr 48 x →
        ¬ inSpanNat infosPtr 168 x → sPre.mem x = s0.mem x) ∧
      inv.progKeyPtr = progKeyPtr ∧ inv.metasPtr = metasPtr ∧ inv.metasLen = 3 ∧
      inv.dataPtr = dataPtr ∧ inv.dataLen = dataLen ∧ inv.seedsPtr = seedsPtr ∧ inv.seedsLen = seedsLen ∧
      decodeCpiMetas sPre.mem inv.metasPtr 3 =
        [expectedCpiMeta a0 w0 sg0, expectedCpiMeta a1 w1 sg1, expectedCpiMeta a2 w2 sg2] ∧
      inv.infos =
        [expectedCpiInfo s0 infosPtr a0, expectedCpiInfo s0 (infosPtr + 56) a1,
         expectedCpiInfo s0 (infosPtr + 112) a2] ∧
      cpiPrivilegesValid sPre.mem inv = true ∧
      s0.cpiHandler sPre.mem inv = (0, proposedMem) ∧
      s'.stackSp = s0.stackSp ∧ s'.cpiHandler = s0.cpiHandler ∧
      s'.callerProgramId = s0.callerProgramId ∧ s'.slot = s0.slot ∧
      (∀ a : UInt64, s'.mem a =
        if cpiAddrWritable sPre.mem proposedMem inv a then proposedMem a else sPre.mem a) := by
  have h0 : (do
      CPI.writeMeta metasPtr a0 w0 sg0
      CPI.writeMeta (metasPtr + 16) a1 w1 sg1
      CPI.writeMeta (metasPtr + 32) a2 w2 sg2
      CPI.writeAccountInfo infosPtr a0
      CPI.writeAccountInfo (infosPtr + 56) a1
      CPI.writeAccountInfo (infosPtr + 112) a2
      CPI.writeInstruction ixPtr progKeyPtr metasPtr 3 dataPtr dataLen
      sysInvokeSignedC ixPtr infosPtr 3 seedsPtr seedsLen) s0 = .ok 0 s' := by
    apply cpi_require_rc0_elim (err := err)
    simpa only [bind_assoc] using hOk
  exact cpi_setup_and_invoke3_spec ixPtr metasPtr infosPtr progKeyPtr dataPtr dataLen seedsPtr seedsLen
    a0 a1 a2 w0 sg0 w1 sg1 w2 sg2 s0 s' hIxLo hMetasLo hInfosLo hDisjIxMetas hDisjIxInfos hDisjMetasInfos
    hA0 hA1 hA2 h0

/-- **4-Account CPI Call-Site Spec (`cpi_setup_and_invoke4_spec`)**. -/
theorem cpi_setup_and_invoke4_spec
    (ixPtr metasPtr infosPtr progKeyPtr dataPtr dataLen seedsPtr seedsLen : UInt64)
    (a0 a1 a2 a3 : AccountView) (w0 sg0 w1 sg1 w2 sg2 w3 sg3 : UInt8) (s0 s' : SvmState)
    (hIxLo : ixPtr.toNat + 40 ≤ ACC_MEM_LO.toNat)
    (hMetasLo : metasPtr.toNat + 64 ≤ ACC_MEM_LO.toNat)
    (hInfosLo : infosPtr.toNat + 224 ≤ ACC_MEM_LO.toNat)
    (hDisjIxMetas : ixPtr.toNat + 40 ≤ metasPtr.toNat ∨ metasPtr.toNat + 64 ≤ ixPtr.toNat)
    (hDisjIxInfos : ixPtr.toNat + 40 ≤ infosPtr.toNat ∨ infosPtr.toNat + 224 ≤ ixPtr.toNat)
    (hDisjMetasInfos : metasPtr.toNat + 64 ≤ infosPtr.toNat ∨ infosPtr.toNat + 224 ≤ metasPtr.toNat)
    (hA0 : ACC_MEM_LO.toNat ≤ a0.toNat ∧ a0.toNat + 88 ≤ 2 ^ 64)
    (hA1 : ACC_MEM_LO.toNat ≤ a1.toNat ∧ a1.toNat + 88 ≤ 2 ^ 64)
    (hA2 : ACC_MEM_LO.toNat ≤ a2.toNat ∧ a2.toNat + 88 ≤ 2 ^ 64)
    (hA3 : ACC_MEM_LO.toNat ≤ a3.toNat ∧ a3.toNat + 88 ≤ 2 ^ 64)
    (hOk : (do
      CPI.writeMeta metasPtr a0 w0 sg0
      CPI.writeMeta (metasPtr + 16) a1 w1 sg1
      CPI.writeMeta (metasPtr + 32) a2 w2 sg2
      CPI.writeMeta (metasPtr + 48) a3 w3 sg3
      CPI.writeAccountInfo infosPtr a0
      CPI.writeAccountInfo (infosPtr + 56) a1
      CPI.writeAccountInfo (infosPtr + 112) a2
      CPI.writeAccountInfo (infosPtr + 168) a3
      CPI.writeInstruction ixPtr progKeyPtr metasPtr 4 dataPtr dataLen
      sysInvokeSignedC ixPtr infosPtr 4 seedsPtr seedsLen) s0 = .ok 0 s') :
    ∃ (sPre : SvmState) (proposedMem : UInt64 → UInt8),
      let inv := decodeCpiInvocation sPre.mem ixPtr infosPtr 4 seedsPtr seedsLen
        s0.callerProgramId s0.txDataAllocated
      sPre.stackSp = s0.stackSp ∧ sPre.cpiHandler = s0.cpiHandler ∧
      sPre.callerProgramId = s0.callerProgramId ∧ sPre.txDataAllocated = s0.txDataAllocated ∧
      sPre.slot = s0.slot ∧
      (∀ x : UInt64, ¬ inSpanNat ixPtr 40 x → ¬ inSpanNat metasPtr 64 x →
        ¬ inSpanNat infosPtr 224 x → sPre.mem x = s0.mem x) ∧
      inv.progKeyPtr = progKeyPtr ∧ inv.metasPtr = metasPtr ∧ inv.metasLen = 4 ∧
      inv.dataPtr = dataPtr ∧ inv.dataLen = dataLen ∧ inv.seedsPtr = seedsPtr ∧ inv.seedsLen = seedsLen ∧
      decodeCpiMetas sPre.mem inv.metasPtr 4 =
        [expectedCpiMeta a0 w0 sg0, expectedCpiMeta a1 w1 sg1,
         expectedCpiMeta a2 w2 sg2, expectedCpiMeta a3 w3 sg3] ∧
      inv.infos =
        [expectedCpiInfo s0 infosPtr a0, expectedCpiInfo s0 (infosPtr + 56) a1,
         expectedCpiInfo s0 (infosPtr + 112) a2, expectedCpiInfo s0 (infosPtr + 168) a3] ∧
      cpiPrivilegesValid sPre.mem inv = true ∧
      s0.cpiHandler sPre.mem inv = (0, proposedMem) ∧
      s'.stackSp = s0.stackSp ∧ s'.cpiHandler = s0.cpiHandler ∧
      s'.callerProgramId = s0.callerProgramId ∧ s'.slot = s0.slot ∧
      (∀ a : UInt64, s'.mem a =
        if cpiAddrWritable sPre.mem proposedMem inv a then proposedMem a else sPre.mem a) := by
  have h112 : infosPtr + 56 + 56 = infosPtr + 112 := by rw [u64_add_assoc]; rfl
  have h168 : infosPtr + 112 + 56 = infosPtr + 168 := by rw [u64_add_assoc]; rfl
  have hL := cpi_setup_and_invoke_spec ixPtr metasPtr infosPtr progKeyPtr dataPtr dataLen seedsPtr seedsLen
    [(a0, w0, sg0), (a1, w1, sg1), (a2, w2, sg2), (a3, w3, sg3)] s0 s' (by simp)
    hIxLo hMetasLo hInfosLo hDisjIxMetas hDisjIxInfos hDisjMetasInfos
    (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl; exact hA0; exact hA1; exact hA2; exact hA3)
    (by rw [writeMetasList_4, List.map_cons, List.map_cons, List.map_cons, List.map_cons,
          List.map_nil, writeInfosList_4]
        have h4 : UInt64.ofNat [(a0, w0, sg0), (a1, w1, sg1), (a2, w2, sg2), (a3, w3, sg3)].length = 4 := rfl
        rw [h4]; simpa only [bind_assoc] using hOk)
  simpa [expectedCpiMetasList, expectedCpiInfosList, h112, h168] using hL

/-- **4-Account CPI Call-Site Spec with `SolanaM.require (rc == 0)`**. -/
theorem cpi_setup_and_invoke4_require_spec
    (ixPtr metasPtr infosPtr progKeyPtr dataPtr dataLen seedsPtr seedsLen : UInt64)
    (a0 a1 a2 a3 : AccountView) (w0 sg0 w1 sg1 w2 sg2 w3 sg3 : UInt8) (err : UInt64 → UInt64) (s0 s' : SvmState)
    (hIxLo : ixPtr.toNat + 40 ≤ ACC_MEM_LO.toNat)
    (hMetasLo : metasPtr.toNat + 64 ≤ ACC_MEM_LO.toNat)
    (hInfosLo : infosPtr.toNat + 224 ≤ ACC_MEM_LO.toNat)
    (hDisjIxMetas : ixPtr.toNat + 40 ≤ metasPtr.toNat ∨ metasPtr.toNat + 64 ≤ ixPtr.toNat)
    (hDisjIxInfos : ixPtr.toNat + 40 ≤ infosPtr.toNat ∨ infosPtr.toNat + 224 ≤ ixPtr.toNat)
    (hDisjMetasInfos : metasPtr.toNat + 64 ≤ infosPtr.toNat ∨ infosPtr.toNat + 224 ≤ metasPtr.toNat)
    (hA0 : ACC_MEM_LO.toNat ≤ a0.toNat ∧ a0.toNat + 88 ≤ 2 ^ 64)
    (hA1 : ACC_MEM_LO.toNat ≤ a1.toNat ∧ a1.toNat + 88 ≤ 2 ^ 64)
    (hA2 : ACC_MEM_LO.toNat ≤ a2.toNat ∧ a2.toNat + 88 ≤ 2 ^ 64)
    (hA3 : ACC_MEM_LO.toNat ≤ a3.toNat ∧ a3.toNat + 88 ≤ 2 ^ 64)
    (hOk : (do
      CPI.writeMeta metasPtr a0 w0 sg0
      CPI.writeMeta (metasPtr + 16) a1 w1 sg1
      CPI.writeMeta (metasPtr + 32) a2 w2 sg2
      CPI.writeMeta (metasPtr + 48) a3 w3 sg3
      CPI.writeAccountInfo infosPtr a0
      CPI.writeAccountInfo (infosPtr + 56) a1
      CPI.writeAccountInfo (infosPtr + 112) a2
      CPI.writeAccountInfo (infosPtr + 168) a3
      CPI.writeInstruction ixPtr progKeyPtr metasPtr 4 dataPtr dataLen
      let rc ← sysInvokeSignedC ixPtr infosPtr 4 seedsPtr seedsLen
      SolanaM.require (rc == 0) (err rc)) s0 = .ok () s') :
    ∃ (sPre : SvmState) (proposedMem : UInt64 → UInt8),
      let inv := decodeCpiInvocation sPre.mem ixPtr infosPtr 4 seedsPtr seedsLen
        s0.callerProgramId s0.txDataAllocated
      sPre.stackSp = s0.stackSp ∧ sPre.cpiHandler = s0.cpiHandler ∧
      sPre.callerProgramId = s0.callerProgramId ∧ sPre.txDataAllocated = s0.txDataAllocated ∧
      sPre.slot = s0.slot ∧
      (∀ x : UInt64, ¬ inSpanNat ixPtr 40 x → ¬ inSpanNat metasPtr 64 x →
        ¬ inSpanNat infosPtr 224 x → sPre.mem x = s0.mem x) ∧
      inv.progKeyPtr = progKeyPtr ∧ inv.metasPtr = metasPtr ∧ inv.metasLen = 4 ∧
      inv.dataPtr = dataPtr ∧ inv.dataLen = dataLen ∧ inv.seedsPtr = seedsPtr ∧ inv.seedsLen = seedsLen ∧
      decodeCpiMetas sPre.mem inv.metasPtr 4 =
        [expectedCpiMeta a0 w0 sg0, expectedCpiMeta a1 w1 sg1,
         expectedCpiMeta a2 w2 sg2, expectedCpiMeta a3 w3 sg3] ∧
      inv.infos =
        [expectedCpiInfo s0 infosPtr a0, expectedCpiInfo s0 (infosPtr + 56) a1,
         expectedCpiInfo s0 (infosPtr + 112) a2, expectedCpiInfo s0 (infosPtr + 168) a3] ∧
      cpiPrivilegesValid sPre.mem inv = true ∧
      s0.cpiHandler sPre.mem inv = (0, proposedMem) ∧
      s'.stackSp = s0.stackSp ∧ s'.cpiHandler = s0.cpiHandler ∧
      s'.callerProgramId = s0.callerProgramId ∧ s'.slot = s0.slot ∧
      (∀ a : UInt64, s'.mem a =
        if cpiAddrWritable sPre.mem proposedMem inv a then proposedMem a else sPre.mem a) := by
  have h0 : (do
      CPI.writeMeta metasPtr a0 w0 sg0
      CPI.writeMeta (metasPtr + 16) a1 w1 sg1
      CPI.writeMeta (metasPtr + 32) a2 w2 sg2
      CPI.writeMeta (metasPtr + 48) a3 w3 sg3
      CPI.writeAccountInfo infosPtr a0
      CPI.writeAccountInfo (infosPtr + 56) a1
      CPI.writeAccountInfo (infosPtr + 112) a2
      CPI.writeAccountInfo (infosPtr + 168) a3
      CPI.writeInstruction ixPtr progKeyPtr metasPtr 4 dataPtr dataLen
      sysInvokeSignedC ixPtr infosPtr 4 seedsPtr seedsLen) s0 = .ok 0 s' := by
    apply cpi_require_rc0_elim (err := err)
    simpa only [bind_assoc] using hOk
  exact cpi_setup_and_invoke4_spec ixPtr metasPtr infosPtr progKeyPtr dataPtr dataLen seedsPtr seedsLen
    a0 a1 a2 a3 w0 sg0 w1 sg1 w2 sg2 w3 sg3 s0 s' hIxLo hMetasLo hInfosLo hDisjIxMetas hDisjIxInfos
    hDisjMetasInfos hA0 hA1 hA2 hA3 h0

/-! #### 4.2 Privilege Readout Helpers for `expectedCpiMeta` / `expectedCpiInfo` -/

/-- If `decodeCpiMetas` matches `metas` and `metas[idx]? = some (expectedCpiMeta acc w sg)` with
    `w ≠ 0` and caller-writable `acc`, then `cpiCalleeIsWritable` and `cpiMetaAllowsWrite` hold! -/
theorem cpiCalleeIsWritable_of_expected {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {s0 : SvmState} {infoPtr : Ptr} {acc : AccountView} {w sg : UInt8} {idx : Nat}
    (hMetasLen : inv.metasLen ≠ 0) (hMetasPtr : inv.metasPtr ≠ 0)
    (hCallerW : s0.mem (acc + ABI.accIsWritableOffset) ≠ 0)
    (hMetaAt : (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat)[idx]? =
      some (expectedCpiMeta acc w sg))
    (hW : w ≠ 0) :
    cpiCalleeIsWritable mem inv idx (expectedCpiInfo s0 infoPtr acc) = true ∧
    cpiMetaAllowsWrite mem inv (expectedCpiInfo s0 infoPtr acc) = true := by
  have hInfoW : (expectedCpiInfo s0 infoPtr acc).isWritable = true := by
    simp [expectedCpiInfo, bne_iff_ne, hCallerW]
  have hCalleeW : cpiCalleeIsWritable mem inv idx (expectedCpiInfo s0 infoPtr acc) = true := by
    unfold cpiCalleeIsWritable
    have hBadF : (!(expectedCpiInfo s0 infoPtr acc).isWritable || inv.metasLen == 0 || inv.metasPtr == 0) = false := by
      simp [hInfoW, beq_false_of_ne hMetasLen, beq_false_of_ne hMetasPtr]
    rw [hBadF]
    simp only [Bool.false_eq_true, ↓reduceIte, hMetaAt, expectedCpiMeta, expectedCpiInfo]
    simp [bne_iff_ne, hW, memEq32_self]
  exact ⟨hCalleeW, cpiCalleeIsWritable_implies_cpiMetaAllowsWrite mem inv idx _ hCalleeW⟩

/-- If `decodeCpiMetas` matches `metas` and `metas[idx]? = some (expectedCpiMeta acc w sg)` with
    `sg ≠ 0` and caller-signed `acc` (or valid PDA seeds), then `cpiCalleeIsSigner` and
    `cpiMetaAllowsSign` hold! -/
theorem cpiCalleeIsSigner_of_expected {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {s0 : SvmState} {infoPtr : Ptr} {acc : AccountView} {w sg : UInt8} {idx : Nat}
    (hMetasLen : inv.metasLen ≠ 0) (hMetasPtr : inv.metasPtr ≠ 0)
    (hAuth : s0.mem (acc + ABI.accIsSignerOffset) ≠ 0 ∨
      cpiSignedBySeeds mem inv.callerProgramId (AccountView.keyPtr acc) inv.seedsPtr inv.seedsLen = true)
    (hMetaAt : (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat)[idx]? =
      some (expectedCpiMeta acc w sg))
    (hSg : sg ≠ 0) :
    cpiCalleeIsSigner mem inv idx (expectedCpiInfo s0 infoPtr acc) = true ∧
    cpiMetaAllowsSign mem inv (expectedCpiInfo s0 infoPtr acc) = true := by
  have hCalleeS : cpiCalleeIsSigner mem inv idx (expectedCpiInfo s0 infoPtr acc) = true := by
    unfold cpiCalleeIsSigner
    have hBadF : (inv.metasLen == 0 || inv.metasPtr == 0) = false := by
      simp [beq_false_of_ne hMetasLen, beq_false_of_ne hMetasPtr]
    simp only [hBadF, Bool.false_eq_true, ↓reduceIte, hMetaAt, expectedCpiMeta, expectedCpiInfo]
    rcases hAuth with hSig | hPda
    · simp [bne_iff_ne, hSg, hSig, memEq32_self]
    · simp [bne_iff_ne, hSg, hPda, memEq32_self]
  exact ⟨hCalleeS, cpiCalleeIsSigner_implies_cpiMetaAllowsSign mem inv idx _ hCalleeS⟩

end LeanSVM.Verify
