/- LeanSVM.Verify.AccountHeaderTactic: Tier-2 SVM account-header preservation & binding lemmas + tactics. -/
import LeanSVM.Verify.AccountFrameAuto
import LeanSVM.Verify.TypedAccounts
import LeanSVM.Verify.Hygiene
import LeanSVM.Verify.MetaTacticCore
set_option autoImplicit false
namespace LeanSVM.Verify.AccountHeaderTactic
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.AccountFrameAuto
/-! ### 1. Serialized SVM Account-Header Accessors & `HdrEq` -/
abbrev accDupMarker (s : SvmState) (p : AccountView) : UInt8 := s.readU8 p
abbrev accIsSigner (s : SvmState) (p : AccountView) : UInt8 := s.readU8 (p + ABI.accIsSignerOffset)
abbrev accIsWritable (s : SvmState) (p : AccountView) : UInt8 := s.readU8 (p + ABI.accIsWritableOffset)
abbrev accIsExecutable (s : SvmState) (p : AccountView) : UInt8 := s.readU8 (p + ABI.accIsExecutableOffset)
abbrev accLamports (s : SvmState) (p : AccountView) : UInt64 := s.readU64 (p + ABI.accLamportsOffset)
abbrev accDataLen (s : SvmState) (p : AccountView) : UInt64 := s.readU64 (p + ABI.accDataLenOffset)
abbrev accDataPtr (p : AccountView) : Ptr := AccountView.dataPtr p
theorem accDataPtr_eq (p : AccountView) : accDataPtr p = p + ABI.accDataOffset := rfl
theorem hdr_disj_own_data {p : AccountView} (len : UInt64) (hNW : p.toNat + 88 < 2 ^ 64) :
    spansDisjoint p 88 (accDataPtr p) len := Or.inl (dataPtr_toNat_of_lt (a := p) hNW ▸ Nat.le_refl _)
structure HdrEq (s s' : SvmState) (p : AccountView) : Prop where
  dupMarker_eq    : accDupMarker s p = accDupMarker s' p
  isSigner_eq     : accIsSigner s p = accIsSigner s' p
  isWritable_eq   : accIsWritable s p = accIsWritable s' p
  isExecutable_eq : accIsExecutable s p = accIsExecutable s' p
  key_eq          : accKey s p = accKey s' p
  owner_eq        : accOwner s p = accOwner s' p
  lamports_eq     : accLamports s p = accLamports s' p
  dataLen_eq      : accDataLen s p = accDataLen s' p
namespace HdrEq
variable {s s' s1 s2 : SvmState} {p q len : AccountView} {W : Ptr → Prop}
theorem refl (s : SvmState) (p : AccountView) : HdrEq s s p := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem symm (h : HdrEq s s' p) : HdrEq s' s p :=
  ⟨h.1.symm, h.2.symm, h.3.symm, h.4.symm, h.5.symm, h.6.symm, h.7.symm, h.8.symm⟩
theorem trans (h1 : HdrEq s s1 p) (h2 : HdrEq s1 s2 p) : HdrEq s s2 p :=
  ⟨h1.1.trans h2.1, h1.2.trans h2.2, h1.3.trans h2.3, h1.4.trans h2.4,
   h1.5.trans h2.5, h1.6.trans h2.6, h1.7.trans h2.7, h1.8.trans h2.8⟩
theorem of_mem_eq (h : s.mem = s'.mem) : HdrEq s s' p := by
  have h64 : ∀ a, s.readU64 a = s'.readU64 a := fun a => by simp only [SvmState.readU64, SvmState.readU32, h]
  exact ⟨congrFun h _, congrFun h _, congrFun h _, congrFun h _, by simp only [accKey, readPubkey, h64],
    by simp only [accOwner, readPubkey, h64], h64 _, h64 _⟩
theorem of_state_eq (h : s = s') : HdrEq s s' p := h ▸ refl s p
theorem of_memEqRange (hNW : p.toNat + 88 ≤ 2 ^ 64) (hM : memEqRange s.mem s'.mem p 88) : HdrEq s s' p := by
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have hR : ∀ o sz : UInt64, 0 < sz.toNat → o.toNat + sz.toNat ≤ 88 →
      (p + o).toNat + sz.toNat ≤ 2 ^ 64 ∧ memEqRange s.mem s'.mem (p + o) sz := fun o sz hPos hf =>
    have hA := u64_add_toNat_noWrap (a := p) (b := o) (by omega)
    ⟨by omega, fun x hx => hM x ⟨Nat.le_trans (Nat.le_add_right _ _) (hA ▸ hx.1),
      Nat.lt_of_lt_of_le (hA ▸ hx.2) (by omega)⟩⟩
  have hB := fun o ho => (hR o 1 (by decide) ho).2 (p + o) ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
  have hP := fun o ho => match hR o 32 (by decide) ho with | ⟨a, b⟩ => readPubkey_eq_of_memEqRange a b
  have hU := fun o ho => match hR o 8 (by decide) ho with | ⟨a, b⟩ => readU64_eq_of_memEqRange a b
  exact ⟨hM p ⟨Nat.le_refl _, by omega⟩, hB _ (by decide), hB _ (by decide), hB _ (by decide),
    hP _ (by decide), hP _ (by decide), hU _ (by decide), hU _ (by decide)⟩
theorem of_memEqOutside (hNW : p.toNat + 88 ≤ 2 ^ 64) (hM : memEqOutside s'.mem s.mem W)
    (hD : ∀ x, inSpan p 88 x → ¬ W x) : HdrEq s s' p := of_memEqRange hNW fun x hx => (hM x (hD x hx)).symm
theorem of_memBelowBoundOr {b : Nat} (hB : b ≤ p.toNat) (hNW : p.toNat + 88 ≤ 2 ^ 64)
    (hM : MemBelowBoundOr b s s' W) (hD : ∀ x, inSpan p 88 x → ¬ W x) : HdrEq s s' p :=
  of_memEqOutside hNW hM fun x hx hO => hO.elim (fun hL => Nat.not_lt_of_ge (Nat.le_trans hB hx.1) hL) (hD x hx)
theorem of_memBelowSpOr (hSp : s.stackSp.toNat ≤ p.toNat) (hNW : p.toNat + 88 ≤ 2 ^ 64)
    (hM : MemBelowSpOr s s' W) (hD : ∀ x, inSpan p 88 x → ¬ W x) : HdrEq s s' p := of_memBelowBoundOr hSp hNW hM hD
theorem of_stepFrame {k : Nat} (hSp : s.stackSp.toNat ≤ p.toNat) (hNW : p.toNat + 88 ≤ 2 ^ 64)
    (hF : StepFrame W k s s') (hD : ∀ x, inSpan p 88 x → ¬ W x) : HdrEq s s' p := of_memBelowSpOr hSp hNW hF.mem hD
theorem of_memStackOr (hv : SpanValid p 88) (hM : MemStackOr s s' W) (hD : ∀ x, inSpan p 88 x → ¬ W x) :
    HdrEq s s' p := of_memEqRange (Nat.le_of_lt hv.2) (hM.accMemUnchanged hv hD)
theorem of_memStackOr_disj (hv : SpanValid p 88) (hM : MemStackOr s s' (inSpan q len))
    (hD : spansDisjoint p 88 q len) : HdrEq s s' p :=
  of_memStackOr hv hM fun _ hx => not_inSpan_of_spansDisjoint (spansDisjoint_symm hD) hx
theorem of_memStackOr_data (hv : SpanValid p 88) (hM : MemStackOr s s' (inSpan (accDataPtr p) len)) :
    HdrEq s s' p := of_memStackOr_disj hv hM (hdr_disj_own_data len hv.2)
theorem of_writesWithin {α : Type} {m : SolanaM α} {r : α} (hv : SpanValid p 88)
    (hw : WritesWithin (stackOrRegion W) m) (hok : m s = .ok r s') (hD : ∀ x, inSpan p 88 x → ¬ W x) :
    HdrEq s s' p := of_memStackOr hv (MemStackOr.of_writesWithin hw hok) hD
theorem of_memEqOutside_data (hv : SpanValid p 88) (hM : memEqOutside s'.mem s.mem (inSpan (accDataPtr p) len)) :
    HdrEq s s' p := of_memEqOutside (Nat.le_of_lt hv.2) hM fun _ hx =>
  not_inSpan_of_spansDisjoint (hdr_disj_own_data len hv.2).symm hx
theorem of_writesWithin_data {α : Type} {m : SolanaM α} {r : α} (hv : SpanValid p 88)
    (hw : WritesWithin (stackOrRegion (inSpan (accDataPtr p) len)) m) (hok : m s = .ok r s') :
    HdrEq s s' p := of_memStackOr_data hv (MemStackOr.of_writesWithin hw hok)
end HdrEq
/-! ### 2. `TxSlotBundle` Header Geometry & `AllHeadersPreserved` -/
section BundleHeaders
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {k : Nat}
  (b : TxSlotBundle c metas signers ix progId k)
theorem bundle_hdr_spanValid {i : Fin k} (hnd : b.nonDup i = true) : SpanValid (b.slotPtr i.val) 88 :=
  have hI := b.slot_info hnd
  ⟨Nat.le_trans (by decide) hI.1,
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hI.2.1⟩
theorem bundle_hdr_disj_any_data {i j : Fin k} (hndi : b.nonDup i = true) (hndj : b.nonDup j = true) :
    spansDisjoint (b.slotPtr i.val) 88 (b.dataPtr j.val)
      (UInt64.ofNat (b.acct j).data.size + ABI.maxPermittedDataIncrease) :=
  if hEq : i = j then
    hEq ▸ hdr_disj_own_data _
      (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (b.slot_info hndi).2.1)
  else (b.disj_hdr hEq hndi hndj).2
private theorem bundle_dataLen_realloc_toNat (j : Fin k) :
    (UInt64.ofNat (b.acct j).data.size + ABI.maxPermittedDataIncrease).toNat =
      (b.acct j).data.size + ABI.maxPermittedDataIncrease.toNat := by
  have hSz := b.hB.2.1 (b.accMeta j) (List.getElem_mem (Nat.lt_of_lt_of_le j.isLt b.hLen))
  have hL : (b.acct j).data.size < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hSz
  rw [u64_add_toNat_noWrap (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hL]
                               exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) hSz),
      UInt64.toNat_ofNat', Nat.mod_eq_of_lt hL]
theorem bundle_hdr_not_inDirtyDataSlots {dirty : List Nat} {i : Fin k} (hnd : b.nonDup i = true) :
    ∀ x : Ptr, inSpan (b.slotPtr i.val) 88 x → ¬ b.inDirtyDataSlots dirty x := fun x hx ⟨j, _, hjNd, hjIn⟩ =>
  not_inSpan_of_spansDisjoint (spansDisjoint_symm (bundle_hdr_disj_any_data b hnd hjNd)) hx
    (by unfold inSpan
        rw [bundle_dataLen_realloc_toNat b j]
        exact hjIn)
def AllHeadersPreserved (s s' : SvmState) : Prop :=
  ∀ i : Fin k, b.nonDup i = true → HdrEq s s' (b.slotPtr i.val)
namespace AllHeadersPreserved
variable {b : TxSlotBundle c metas signers ix progId k} {s s' s1 s2 : SvmState} {dirty : List Nat}
theorem refl (b : TxSlotBundle c metas signers ix progId k) (s : SvmState) : AllHeadersPreserved b s s :=
  fun i _ => HdrEq.refl s (b.slotPtr i.val)
theorem symm (h : AllHeadersPreserved b s s') : AllHeadersPreserved b s' s := fun i hnd => (h i hnd).symm
theorem trans (h1 : AllHeadersPreserved b s s1) (h2 : AllHeadersPreserved b s1 s2) :
    AllHeadersPreserved b s s2 := fun i hnd => (h1 i hnd).trans (h2 i hnd)
theorem of_mem_eq (h : s.mem = s'.mem) : AllHeadersPreserved b s s' := fun _ _ => HdrEq.of_mem_eq h
theorem of_state_eq (h : s = s') : AllHeadersPreserved b s s' := h ▸ refl b s
theorem at_slot (h : AllHeadersPreserved b s s') {i : Fin k} (hnd : b.nonDup i = true) :
    HdrEq s s' (b.slotPtr i.val) := h i hnd
theorem of_memStackOr_data (hM : MemStackOr s s' (b.inDirtyDataSlots dirty)) : AllHeadersPreserved b s s' :=
  fun _ hnd => HdrEq.of_memStackOr (bundle_hdr_spanValid b hnd) hM (bundle_hdr_not_inDirtyDataSlots b hnd)
theorem of_memEqOutside_data (hM : memEqOutside s'.mem s.mem (b.inDirtyDataSlots dirty)) :
    AllHeadersPreserved b s s' := fun _ hnd =>
  HdrEq.of_memEqOutside (Nat.le_of_lt (bundle_hdr_spanValid b hnd).2) hM (bundle_hdr_not_inDirtyDataSlots b hnd)
theorem of_memBelowBoundOr_data {bd : Nat} (hB : bd ≤ ACC_MEM_LO.toNat)
    (hM : MemBelowBoundOr bd s s' (b.inDirtyDataSlots dirty)) : AllHeadersPreserved b s s' := fun _ hnd =>
  HdrEq.of_memBelowBoundOr (Nat.le_trans hB (b.slot_info hnd).1) (Nat.le_of_lt (bundle_hdr_spanValid b hnd).2) hM
    (bundle_hdr_not_inDirtyDataSlots b hnd)
theorem of_memBelowSpOr_data (hSp : s.stackSp.toNat ≤ ACC_MEM_LO.toNat)
    (hM : MemBelowSpOr s s' (b.inDirtyDataSlots dirty)) : AllHeadersPreserved b s s' := of_memBelowBoundOr_data hSp hM
theorem of_stepFrame_data {n : Nat} (hSp : s.stackSp.toNat ≤ ACC_MEM_LO.toNat)
    (hF : StepFrame (b.inDirtyDataSlots dirty) n s s') : AllHeadersPreserved b s s' := of_memBelowSpOr_data hSp hF.mem
theorem of_writesWithin_data {α : Type} {m : SolanaM α} {r : α}
    (hw : WritesWithin (stackOrRegion (b.inDirtyDataSlots dirty)) m) (hok : m s = .ok r s') :
    AllHeadersPreserved b s s' := of_memStackOr_data (MemStackOr.of_writesWithin hw hok)
theorem of_memStackOr_slotData {j : Fin k} (hndj : b.nonDup j = true) {len : UInt64}
    (hLen : len.toNat ≤ (b.acct j).data.size + ABI.maxPermittedDataIncrease.toNat)
    (hM : MemStackOr s s' (inSpan (b.dataPtr j.val) len)) : AllHeadersPreserved b s s' := fun i hndi =>
  HdrEq.of_memStackOr_disj (bundle_hdr_spanValid b hndi) hM <|
    (by simpa only [spansDisjoint, bundle_dataLen_realloc_toNat b j] using bundle_hdr_disj_any_data b hndi hndj :
      _ ∨ _).elim Or.inl fun h => Or.inr (by omega)
end AllHeadersPreserved
end BundleHeaders
/-! ### 3. Account-Binding Extractors (`TxSlotBundle`, `ValidSerializedInput`, `check*`/`require*`) -/
section AcctBindLemmas
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {k : Nat}
  {p progPtr err exactLen : UInt64} {s s' : SvmState} (b : TxSlotBundle c metas signers ix progId k)
theorem slot_hdr_facts {i : Fin k} (hnd : b.nonDup i = true) :
    accDupMarker b.sPre (b.slotPtr i.val) = ABI.nonDupMarker ∧ accKey b.sPre (b.slotPtr i.val) = b.key i ∧
    accOwner b.sPre (b.slotPtr i.val) = (b.acct i).owner ∧ accLamports b.sPre (b.slotPtr i.val) = (b.acct i).lamports ∧
    accDataLen b.sPre (b.slotPtr i.val) = UInt64.ofNat (b.acct i).data.size ∧
    (accIsSigner b.sPre (b.slotPtr i.val) ≠ 0 ↔ b.key i ∈ signers) ∧
    (accIsWritable b.sPre (b.slotPtr i.val) ≠ 0 ↔ metaIsWritable metas (b.key i) = true) ∧
    accIsExecutable b.sPre (b.slotPtr i.val) = (if (b.acct i).executable then 1 else 0) := by
  have hI := b.slot_info hnd
  have hLt : i.val < b.specs.length := (txAccSpecs_length ..).symm ▸ Nat.lt_of_lt_of_le i.isLt b.hLen
  have hBnd := by simpa only [ValidAccSlot, show (b.specs[i.val]'hLt).isDup = false from b.hNonDup i hnd,
    Bool.false_eq_true, ↓reduceIte] using b.validInput.slotsValid i.val hLt
  exact ⟨hI.2.2.1, hI.2.2.2.1, hI.2.2.2.2.1, hI.2.2.2.2.2.1, hI.2.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.1,
    hI.2.2.2.2.2.2.2.2.1, hBnd.2.2.2.1.trans
      (txAccSpecs_nonDup_fields c metas signers (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i hnd)).2.2.2.2.2.1⟩
theorem validInput_hdr_facts {input : Ptr} {accs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s input accs ixLen) {i : Nat} {hi : i < accs.length} (hnd : (accs[i]'hi).isDup = false) :
    accDupMarker s (accPtr input accs i) = ABI.nonDupMarker ∧
    accIsSigner s (accPtr input accs i) = (accs[i]'hi).isSigner ∧
    accIsWritable s (accPtr input accs i) = (accs[i]'hi).isWritable ∧
    accIsExecutable s (accPtr input accs i) = (accs[i]'hi).isExecutable ∧
    accKey s (accPtr input accs i) = (accs[i]'hi).key ∧ accOwner s (accPtr input accs i) = (accs[i]'hi).owner ∧
    accLamports s (accPtr input accs i) = (accs[i]'hi).lamports ∧
    accDataLen s (accPtr input accs i) = (accs[i]'hi).dataLen := by
  have hS := by simpa only [ValidAccSlot, hnd, Bool.false_eq_true, ↓reduceIte] using hv.slotsValid i hi
  exact ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2.1, hS.2.2.2.2.2.1, hS.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.1⟩
theorem checkExecutable_extract (h : checkExecutable p err s = .ok () s') : accIsExecutable s p ≠ 0 ∧ s' = s := by
  simp only [checkExecutable, AccountView.isExecutable, bind_ok_iff, rawLoadU8_ok_iff, pure_ok_iff, require_ok_iff] at h
  rcases h with ⟨_, _, ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl⟩, hne, rfl⟩
  exact ⟨bne_iff_ne.mp hne, rfl⟩
theorem checkOwned_extract (h : checkOwned p progPtr exactLen s = .ok () s') :
    accOwner s p = readPubkey s progPtr ∧ accDataLen s p = exactLen ∧ s' = s := by
  rcases (bind_ok_iff ..).mp h with ⟨_, _, hReq, hLenB⟩
  obtain ⟨hOwn, rfl⟩ := (requireKeyEq_ok_iff ..).mp hReq
  simp only [AccountView.dataLen, bind_ok_iff, rawLoadU64_ok_iff, require_ok_iff, beq_iff_eq] at hLenB
  rcases hLenB with ⟨_, _, ⟨rfl, rfl⟩, hEq, rfl⟩
  exact ⟨hOwn, hEq, rfl⟩
theorem checkOwnedMagic_extract {magic : UInt32} (h : checkOwnedMagic p progPtr exactLen magic err s = .ok () s') :
    accOwner s p = readPubkey s progPtr ∧ accDataLen s p = exactLen ∧ s.readU32 (accDataPtr p) = magic ∧ s' = s := by
  rcases (bind_ok_iff ..).mp h with ⟨_, _, hOwn, hMag⟩
  obtain ⟨hO, hL, rfl⟩ := checkOwned_extract hOwn
  simp only [checkMagic, AccountView.readDataU32, bind_ok_iff, rawLoadU32_ok_iff, require_ok_iff, beq_iff_eq,
    u64_add_0] at hMag
  rcases hMag with ⟨_, _, ⟨rfl, rfl⟩, hM, rfl⟩
  exact ⟨hO, hL, hM, rfl⟩
theorem bundle_signer_of_hdrEq {i : Fin k} (hnd : b.nonDup i = true)
    (hH : HdrEq b.sPre s (b.slotPtr i.val)) (hS : accIsSigner s (b.slotPtr i.val) ≠ 0) : b.key i ∈ signers :=
  (slot_hdr_facts b hnd).2.2.2.2.2.1.mp (hH.isSigner_eq ▸ hS)
theorem bundle_writable_of_hdrEq {i : Fin k} (hnd : b.nonDup i = true)
    (hH : HdrEq b.sPre s (b.slotPtr i.val)) (hW : accIsWritable s (b.slotPtr i.val) ≠ 0) :
    metaIsWritable metas (b.key i) = true := (slot_hdr_facts b hnd).2.2.2.2.2.2.1.mp (hH.isWritable_eq ▸ hW)
theorem bundle_owner_of_hdrEq {i : Fin k} (hnd : b.nonDup i = true) {ownerId : Pubkey}
    (hH : HdrEq b.sPre s (b.slotPtr i.val)) (hO : accOwner s (b.slotPtr i.val) = ownerId) :
    (b.acct i).owner = ownerId := ((slot_hdr_facts b hnd).2.2.1.symm.trans hH.owner_eq).trans hO
theorem bundle_dataSize_of_hdrEq {i : Fin k} (hnd : b.nonDup i = true)
    (hH : HdrEq b.sPre s (b.slotPtr i.val)) (hL : accDataLen s (b.slotPtr i.val) = exactLen) :
    (b.acct i).data.size = exactLen.toNat := by
  have hLt : (b.acct i).data.size < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _)
    (b.hB.2.1 (b.accMeta i) (List.getElem_mem (Nat.lt_of_lt_of_le i.isLt b.hLen)))
  have hEq := congrArg UInt64.toNat (((slot_hdr_facts b hnd).2.2.2.2.1.symm.trans hH.dataLen_eq).trans hL)
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt] at hEq
  exact hEq
theorem bundle_executable_of_hdrEq {i : Fin k} (hnd : b.nonDup i = true)
    (hH : HdrEq b.sPre s (b.slotPtr i.val)) (hE : accIsExecutable s (b.slotPtr i.val) ≠ 0) :
    (b.acct i).executable = true := by
  rw [← hH.isExecutable_eq, (slot_hdr_facts b hnd).2.2.2.2.2.2.2] at hE
  cases h : (b.acct i).executable with | false => exact absurd (by simp [h]) hE | true => rfl
end AcctBindLemmas
/-! ### 4. Pure `TacticM` Exported Tactics `svm_hdr_frame` and `svm_acct_bind` -/
section Tactics
open Lean Elab Tactic Meta
open LeanSVM.Verify.MetaTacticCore
private partial def isConjOf (p : Expr → Bool) (e : Expr) : Bool :=
  let e := headZeta e
  if e.isAppOfArity ``And 2 then isConjOf p e.appFn!.appArg! && isConjOf p e.appArg! else p e
private def eqRed (a b : Expr) : MetaM Bool :=
  if a == b then pure true else withTransparency .reducible (isDefEq a b)
private def hdrAccMap : Array (Name × Name) := #[
  (``accDupMarker, ``HdrEq.dupMarker_eq), (``accIsSigner, ``HdrEq.isSigner_eq),
  (``accIsWritable, ``HdrEq.isWritable_eq), (``accIsExecutable, ``HdrEq.isExecutable_eq),
  (``accLamports, ``HdrEq.lamports_eq), (``accDataLen, ``HdrEq.dataLen_eq),
  (``accKey, ``HdrEq.key_eq), (``accOwner, ``HdrEq.owner_eq)]
private def isHdrRead (e : Expr) : Bool := (e.consumeMData.getAppFn.constName?).any fun n =>
  hdrAccMap.any (·.1 == n) || #[``SvmState.readU8, ``SvmState.mem, ``SvmState.readU64, ``readPubkey].contains n
private def isHdrFrameTarget : Expr → Bool := isConjOf fun e => e.isAppOf ``HdrEq ||
  e.isAppOf ``AllHeadersPreserved || (e.eq?.map fun (_, l, r) => isHdrRead l && isHdrRead r).getD false
private def hasAcctAtom (e : Expr) : Bool := (e.find? fun t => isHdrRead t || (t.getAppFn.constName?).any
  (#[``TxSlotBundle.key, ``TxSlotBundle.acct, ``TxSlotBundle.slotPtr, ``ChainAcct.owner, ``ChainAcct.lamports,
    ``ChainAcct.executable, ``ChainAcct.data, ``metaIsWritable, ``SerializedAccSpec.key, ``SerializedAccSpec.owner,
    ``SerializedAccSpec.lamports, ``SerializedAccSpec.dataLen].contains ·)).isSome
private def isAcctBindTarget : Expr → Bool := isConjOf fun e => isHdrFrameTarget e || match e.eq? with
  | some (ty, l, r) =>
    #[``Pubkey, ``UInt64, ``UInt8, ``Bool, ``Nat].any ty.consumeMData.isConstOf && (hasAcctAtom l || hasAcctAtom r)
  | none => (e.isAppOf ``Ne || e.isAppOf ``Not || e.isAppOf ``Membership.mem) && hasAcctAtom e
private def parseHdrRead? (e : Expr) : MetaM (Option (Expr × Expr × Name)) := do
  let e := e.consumeMData
  let (some fn, some s, some a1) := (e.getAppFn.constName?, e.getAppArgs[0]?, e.getAppArgs[1]?) | return none
  if let some (_, pr) := hdrAccMap.find? (·.1 == fn) then return some (s, a1, pr)
  if fn == ``readPubkey && (a1.isAppOfArity ``AccountView.keyPtr 1 || a1.isAppOfArity ``AccountView.ownerPtr 1) then
    return some (s, a1.appArg!, if a1.isAppOf ``AccountView.keyPtr then ``HdrEq.key_eq else ``HdrEq.owner_eq)
  if a1.isAppOfArity ``HAdd.hAdd 6 then
    let tbl := match fn with
      | ``SvmState.readU8 | ``SvmState.mem => #[(``ABI.accIsSignerOffset, ``HdrEq.isSigner_eq),
        (``ABI.accIsWritableOffset, ``HdrEq.isWritable_eq), (``ABI.accIsExecutableOffset, ``HdrEq.isExecutable_eq),
        (``ABI.accDupOffset, ``HdrEq.dupMarker_eq)]
      | ``SvmState.readU64 => #[(``ABI.accLamportsOffset, ``HdrEq.lamports_eq),
        (``ABI.accDataLenOffset, ``HdrEq.dataLen_eq)]
      | ``readPubkey => #[(``ABI.accKeyOffset, ``HdrEq.key_eq), (``ABI.accOwnerOffset, ``HdrEq.owner_eq)] | _ => #[]
    for (c, pr) in tbl do if ← eqRed a1.appArg! (mkConst c) then return some (s, a1.appFn!.appArg!, pr)
  else if fn == ``SvmState.readU8 || fn == ``SvmState.mem then return some (s, a1, ``HdrEq.dupMarker_eq)
  return none
private def tryApplyEdge? (nm : Name) (hPf hTy expectedTy : Expr) : MetaM (Option Expr) := do
  let saved ← saveState
  try
    let mv ← mkFreshExprSyntheticOpaqueMVar expectedTy
    let mut used := false
    let mut ok := true
    let gs ← applyConstR mv.mvarId! nm
    for g in gs do
      if !used && !(← g.isAssigned) && (← eqRed (← instantiateMVars (← g.getType)) hTy) then
        g.assign hPf
        used := true
    if used then
      for g in gs do
        if ok && !(← g.isAssigned) then
          let closed ← tryBasicClose g <||>
            tryCommit do
              let [h] ← applyConstR g ``bundle_hdr_spanValid | return false
              tryAssumption h
          if !closed then ok := false
    let pf ← instantiateMVars mv
    if ok && used && !pf.hasSorry && !pf.hasMVar then return some pf
  catch _ => pure ()
  restoreState saved
  return none
private def stepCands (isAll : Bool) (hd : Option Name) : Array Name := match isAll, hd with
  | true, some ``MemStackOr => #[``AllHeadersPreserved.of_memStackOr_data, ``AllHeadersPreserved.of_memStackOr_slotData]
  | false, some ``MemStackOr => #[``HdrEq.of_memStackOr_data, ``HdrEq.of_memStackOr_disj, ``HdrEq.of_memStackOr]
  | true, some ``memEqOutside => #[``AllHeadersPreserved.of_memEqOutside_data]
  | false, some ``memEqOutside => #[``HdrEq.of_memEqOutside_data, ``HdrEq.of_memEqOutside]
  | _, some ``MemBelowBoundOr =>
    #[if isAll then ``AllHeadersPreserved.of_memBelowBoundOr_data else ``HdrEq.of_memBelowBoundOr]
  | _, some ``MemBelowSpOr => #[if isAll then ``AllHeadersPreserved.of_memBelowSpOr_data else ``HdrEq.of_memBelowSpOr]
  | _, some ``StepFrame => #[if isAll then ``AllHeadersPreserved.of_stepFrame_data else ``HdrEq.of_stepFrame]
  | true, some ``Eq => #[``AllHeadersPreserved.of_mem_eq, ``AllHeadersPreserved.of_state_eq]
  | false, some ``Eq => #[``HdrEq.of_mem_eq, ``HdrEq.of_state_eq]
  | false, some ``AllHeadersPreserved => #[``AllHeadersPreserved.at_slot] | _, _ => #[]
private def frameEndpoints? (ty : Expr) : Option (Expr × Expr) :=
  let (a, hd) := (ty.consumeMData.getAppArgs, ty.consumeMData.getAppFn.constName?)
  let pair i j := (a[i]?).bind fun x => (a[j]?).map (x, ·)
  let memOw (e : Expr) := match e.consumeMData with
    | .proj ``SvmState 0 s => some s
    | _ => if e.isAppOfArity ``SvmState.mem 1 then some e.appArg! else none
  match hd with
  | some ``HdrEq | some ``MemStackOr | some ``MemBelowSpOr => pair 0 1
  | some ``AllHeadersPreserved => pair 7 8
  | some ``MemBelowBoundOr => pair 1 2
  | some ``StepFrame => pair 2 3
  | some ``memEqOutside => (pair 0 1).bind fun (m2, m1) => (memOw m1).bind fun x => (memOw m2).map (x, ·)
  | some ``Eq => (a[0]?).bind fun t => (pair 1 2).bind fun (l, r) =>
    if t.consumeMData.isConstOf ``SvmState then some (l, r) else (memOw l).bind fun x => (memOw r).map (x, ·)
  | _ => none
private def bfsChain? (isAll : Bool) (sSrc sDst : Expr) (mkRel : Expr → Expr → MetaM Expr)
    (mkR : Expr → MetaM Expr) (symmNm transNm : Name) (bundle? : Option Expr := none) :
    TacticM (Option Expr) := do
  if ← eqRed sSrc sDst then return some (← mkR sSrc)
  let mkEdge a b hPf : TacticM (Option Expr) := do
    let (tgt, rev, hTy) := (← mkRel a b, ← mkRel b a, (← instantiateMVars (← inferType hPf)).consumeMData)
    if ← eqRed hTy tgt then return some hPf
    if ← eqRed hTy rev then return some (← mkAppM symmNm #[hPf])
    for nm in stepCands isAll hTy.getAppFn.constName? do
      if let some pf ← tryApplyEdge? nm hPf hTy tgt then return some pf
    if !isAll then
      if let some bd := bundle? then
        if (hTy.find? (· == bd)).isSome then
          let allTy ← mkAppM ``AllHeadersPreserved #[bd, a, b]
          for nm in stepCands true hTy.getAppFn.constName? do
            if let some ap ← tryApplyEdge? nm hPf hTy allTy then
              if let some pf ← tryApplyEdge? ``AllHeadersPreserved.at_slot ap allTy tgt then
                return some pf
    return none
  let mut edges : Array (Expr × Expr × Expr) := #[]
  let lctx ← getLCtx
  let wws := lctx.foldl (init := #[]) fun acc w =>
    if !w.isImplementationDetail && w.type.isAppOfArity ``WritesWithin 3 then acc.push w else acc
  for d in lctx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if let some (a, b) := frameEndpoints? ty then
      if let some pf ← mkEdge a b d.toExpr then edges := (edges.push (a, b, pf)).push (b, a, ← mkAppM symmNm #[pf])
    else if let some (_, lhs, rhs) := ty.eq? then
      if rhs.isAppOfArity ``SvmStep.ok 3 && lhs.isApp then
        let (s1, s2) := (lhs.appArg!, rhs.appArg!)
        for w in wws do if ← eqRed (← instantiateMVars w.type).appArg! lhs.appFn! then
          let pfDirect := mkAppN w.toExpr #[s1, rhs.getAppArgs[1]!, s2, d.toExpr]
          if let some e ← mkEdge s1 s2 pfDirect then
            edges := (edges.push (s1, s2, e)).push (s2, s1, ← mkAppM symmNm #[e])
          else
            try
              let pf ← withTransparency .reducible (mkAppM ``MemStackOr.of_writesWithin #[w.toExpr, d.toExpr])
              if let some e ← mkEdge s1 s2 pf then
                edges := (edges.push (s1, s2, e)).push (s2, s1, ← mkAppM symmNm #[e])
            catch _ => pure ()
  let mut vis : Array Expr := #[sSrc]
  let mut q : Array (Expr × Expr) := #[(sSrc, ← mkR sSrc)]
  let mut hd := 0
  while h : hd < q.size do
    let (cur, pfCur) := q[hd]
    hd := hd + 1
    for (u, v, pfE) in edges do if ← eqRed cur u then
      let pfN ← mkAppM transNm #[pfCur, pfE]
      if ← eqRed v sDst then return some pfN
      if !(← vis.anyM (eqRed · v)) then
        vis := vis.push v
        q := q.push (v, pfN)
  return none
private def findAllHdrs? (b s1 s2 : Expr) : TacticM (Option Expr) :=
  bfsChain? true s1 s2 (fun a c => mkAppM ``AllHeadersPreserved #[b, a, c])
    (fun s => mkAppM ``AllHeadersPreserved.refl #[b, s]) ``AllHeadersPreserved.symm ``AllHeadersPreserved.trans
private def findHdrEq? (p s1 s2 : Expr) : TacticM (Option Expr) := do
  let bundle? : Option Expr := if p.isAppOfArity ``TxSlotBundle.slotPtr 8 then p.getAppArgs[6]? else none
  if let some bd := bundle? then
    if let some ap ← findAllHdrs? bd s1 s2 then
      let ty ← mkAppM ``HdrEq #[s1, s2, p]
      if let some pf ← tryApplyEdge? ``AllHeadersPreserved.at_slot ap (← inferType ap) ty then return some pf
  bfsChain? false s1 s2 (fun a c => mkAppM ``HdrEq #[a, c, p])
    (mkAppM ``HdrEq.refl #[·, p]) ``HdrEq.symm ``HdrEq.trans bundle?
private partial def solveConj (leaf : Expr → TacticM Bool) : TacticM Bool := do
  for g in ← getGoals do
    setGoals [g]
    let ok ← withMainContext do
      let tgt := (← instantiateMVars (← getMainTarget)).consumeMData
      if tgt.isLet then
        let g ← getMainGoal
        match ← dsimpTargetOnly? g with
        | none =>
          replaceMainGoal []
          return true
        | some g' =>
          if g' == g then return false
          replaceMainGoal [g']
          return ← solveConj leaf
      if tgt.isAppOfArity ``And 2 then
        replaceMainGoal (← applyConstR (← getMainGoal) ``And.intro)
        return ← solveConj leaf
      if ← withTransparency .reducible (tryAssumption (← getMainGoal)) then
        replaceMainGoal []
        return true
      leaf tgt
    unless ok do return false
  setGoals []
  return true
private def hdrFrameLeaf (tgt : Expr) : TacticM Bool := do
  unless isHdrFrameTarget tgt do return false
  let a := tgt.getAppArgs
  let close pf : TacticM Bool := do
    (← getMainGoal).assign pf
    replaceMainGoal []
    return true
  match tgt.getAppFn.constName?, a[0]?, a[1]?, a[2]? with
  | some ``AllHeadersPreserved, _, _, _ =>
    if let (some b, some s1, some s2) := (a[6]?, a[7]?, a[8]?) then
      if let some pf ← findAllHdrs? b s1 s2 then return ← close pf
  | some ``HdrEq, some s1, some s2, some p => if let some pf ← findHdrEq? p s1 s2 then return ← close pf
  | some ``Eq, _, some lhs, some rhs =>
    if ← eqRed lhs rhs then return ← close (← mkEqRefl lhs)
    if let (some (s1, p1, pr1), some (s2, p2, pr2)) := (← parseHdrRead? lhs, ← parseHdrRead? rhs) then
      if pr1 == pr2 && (← eqRed p1 p2) then if let some hPf ← findHdrEq? p1 s1 s2 then
        let eqPf ← mkAppM pr1 #[hPf]
        if ← isDefEq (← inferType eqPf) tgt then return ← close eqPf
  | _, _, _, _ => pure ()
  return false
/-- Close single or conjunctive SVM account-header preservation goals across 1..N frame/equality hops. -/
elab "svm_hdr_frame" : tactic => focus do
  if (← getGoals).isEmpty then return
  let saved ← saveState
  unless isHdrFrameTarget (← instantiateMVars (← getMainTarget)) && (← solveConj hdrFrameLeaf) do
    restoreState saved
    throwError "svm_hdr_frame: goal is not a provable account-header preservation goal"
private partial def projAnd (pf ty : Expr) : Array Expr :=
  if ty.isAppOfArity ``And 2 then #[mkProj ``And 0 pf] ++ projAnd (mkProj ``And 1 pf) ty.appArg! else #[pf]
private def bundleOfNonDup? (lhs : Expr) : Option Expr := match lhs.consumeMData with
  | .app (.proj ``TxSlotBundle 2 b) _ => some b
  | _ => if lhs.isAppOfArity ``TxSlotBundle.nonDup 8 then lhs.getAppArgs[6]? else none
private def okExtractMap : Array (Name × Name × Bool) := #[
  (``requireSigner, ``requireSigner_ok_iff, true), (``requireWritable, ``requireWritable_ok_iff, true),
  (``requireNonDup, ``requireNonDup_ok_iff, true), (``requireKeyEq, ``requireKeyEq_ok_iff, true),
  (``requireKeyNe, ``requireKeyNe_ok_iff, true), (``checkSigner, ``requireSigner_ok_iff, true),
  (``checkWritable, ``requireWritable_ok_iff, true), (``checkExecutable, ``checkExecutable_extract, false),
  (``checkOwned, ``checkOwned_extract, false), (``checkOwnedMagic, ``checkOwnedMagic_extract, false)]
private def liftMap : Array (Name × Name) := #[
  (``HdrEq.isSigner_eq, ``bundle_signer_of_hdrEq), (``HdrEq.isWritable_eq, ``bundle_writable_of_hdrEq),
  (``HdrEq.owner_eq, ``bundle_owner_of_hdrEq), (``HdrEq.dataLen_eq, ``bundle_dataSize_of_hdrEq),
  (``HdrEq.isExecutable_eq, ``bundle_executable_of_hdrEq)]
private def assertNewFacts (build : (Expr → TacticM Unit) → TacticM Unit) : TacticM (Array FVarId) := withMainContext do
  let (seenRef, hsRef) := (← IO.mkRef ({} : Std.HashSet Expr), ← IO.mkRef (#[] : Array Hypothesis))
  for d in ← getLCtx do seenRef.modify (·.insert (← instantiateMVars d.type))
  build fun pf => do
    for f in projAnd pf (← instantiateMVars (← inferType pf)) do
      let ty ← instantiateMVars (← inferType f)
      if !(← seenRef.get).contains ty then
        seenRef.modify (·.insert ty)
        hsRef.modify (·.push { userName := ← mkFreshUserName `hab, type := ty, value := f })
  let hs ← hsRef.get
  if hs.isEmpty then return #[]
  let (fvars, g') ← (← getMainGoal).assertHypotheses hs
  replaceMainGoal [g']
  return fvars
private def extractAcctBindFacts : TacticM (Array FVarId) := assertNewFacts fun addPf => do
  let addApp nm args := try addPf (← withTransparency .reducible (mkAppM nm args)) catch _ => pure ()
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if let some (_, lhs, rhs) := ty.eq? then
      if rhs.isAppOf ``SvmStep.ok then
        if let some (_, nm, isIff) := lhs.getAppFn.constName?.bind fun fn => okExtractMap.find? (·.1 == fn) then
          if isIff then
            try addApp ``Iff.mp #[← withTransparency .reducible (mkAppM nm (lhs.getAppArgs.push rhs.appArg!)), d.toExpr]
            catch _ => pure ()
          else addApp nm #[d.toExpr]
      else if rhs.isConstOf ``Bool.true then if let some b := bundleOfNonDup? lhs then
        addApp ``slot_hdr_facts #[b, d.toExpr]
        addApp ``TxSlotBundle.lift_progId #[b]
    else if ty.isAppOfArity ``ValidSerializedInput 4 then
      for nd in ← getLCtx do if let some (_, l, r) := (← instantiateMVars nd.type).eq? then
        if !nd.isImplementationDetail && l.isAppOf ``SerializedAccSpec.isDup && r.isConstOf ``Bool.false then
          addApp ``validInput_hdr_facts #[d.toExpr, nd.toExpr]
private def liftBundleDerivedFacts : TacticM (Array FVarId) := assertNewFacts fun addPf => do
  for nd in ← getLCtx do
    let some (_, ndL, ndR) := (← instantiateMVars nd.type).eq? | continue
    unless !nd.isImplementationDetail && ndR.isConstOf ``Bool.true do continue
    let some b := bundleOfNonDup? ndL | continue
    let sPre ← mkAppM ``TxSlotBundle.sPre #[b]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      let some lhs := ty.eq?.map (·.2.1) <|>
        (if ty.isAppOfArity ``Ne 3 then ty.getAppArgs[1]?
         else if ty.isAppOfArity ``Not 1 then ty.appArg!.eq?.map (·.2.1) else none) | continue
      let some (s, p, proj) ← parseHdrRead? lhs | continue
      let some hHdr ← findHdrEq? p sPre s | continue
      if ty.isEq && !(← eqRed s sPre) then
        try addPf (← mkAppM ``Eq.trans #[← mkAppM proj #[hHdr], d.toExpr]) catch _ => pure ()
      if let some (_, nm) := liftMap.find? (·.1 == proj) then
        try
          let pf ← withTransparency .reducible (mkAppM nm #[b, nd.toExpr, hHdr, d.toExpr])
          match (← instantiateMVars (← inferType pf)).eq? with
          | some (_, l, r) => if !(← eqRed l r) then addPf pf
          | none => addPf pf
        catch _ => pure ()
/-- Extract account facts from `TxSlotBundle`, `ValidSerializedInput`, and `check*`/`require*` hypotheses. -/
elab "svm_acct_bind" : tactic => focus do
  if (← getGoals).isEmpty then return
  let saved ← saveState
  try
    unless isAcctBindTarget (← instantiateMVars (← getMainTarget)) do
      throwError "svm_acct_bind: goal is not an account-binding or header goal"
    let (f1, f2) := (← extractAcctBindFacts, ← liftBundleDerivedFacts)
    let ctx ← withMainContext do
      let mut ths : SimpTheorems := {}
      for (fvs, prio) in #[(f1, 1000), (f2, 1010)] do
        for fv in fvs do if let some (_, l, r) := (← instantiateMVars (← fv.getDecl).type).eq? then
          if !(← eqRed l r) then try ths ← ths.add (.fvar fv) #[] (mkFVar fv) (prio := prio) catch _ => pure ()
      Simp.mkContext (config := { failIfUnchanged := false }) (simpTheorems := #[ths])
        (congrTheorems := ← getSimpCongrTheorems)
    let closed ← solveConj fun tgt => do
      if ← hdrFrameLeaf tgt then return true
      if let some (_, lhs, rhs) := tgt.eq? then
        for side in #[lhs, rhs] do
          if let some (s, p, proj) ← parseHdrRead? side then
            if p.isAppOfArity ``TxSlotBundle.slotPtr 8 then
              if let some bd := p.getAppArgs[6]? then
                let sPre ← mkAppM ``TxSlotBundle.sPre #[bd]
                if !(← eqRed s sPre) then
                  if let some hHdr ← findHdrEq? p sPre s then
                    try
                      let eqPf ← mkAppM proj #[← mkAppM ``HdrEq.symm #[hHdr]]
                      let r ← (← getMainGoal).rewrite (← getMainTarget) eqPf
                      replaceMainGoal [← (← getMainGoal).replaceTargetEq r.eNew r.eqProof]
                    catch _ => pure ()
      if ← withTransparency .reducible (← getMainGoal).assumptionCore then
        replaceMainGoal []
        return true
      let stSymm ← saveState
      try
        let gs ← (← getMainGoal).applyConst ``Eq.symm
        if gs.length == 1 && (← withTransparency .reducible gs[0]!.assumptionCore) then
          replaceMainGoal []
          return true
      catch _ => pure ()
      restoreState stSymm
      try match (← withTransparency .reducible (simpGoal (← getMainGoal) ctx)).1 with
        | none => replaceMainGoal []
                  return true
        | some (_, g') =>
          if ← tryReflOrAssumption g' then
            replaceMainGoal []
            return true
          replaceMainGoal [g']
          return false
      catch _ => return false
    unless closed do throwError "svm_acct_bind: could not close account-binding goal"
  catch e => restoreState saved
             throw e
end Tactics
/-! ### 5. Self-Contained Synthetic Benchmarks (`< 20k` Heartbeats) & Negative Regression -/
namespace SelfTest
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {k : Nat}
open Lean Elab Tactic in
local elab "check_hdr_budget " name:str tac:tacticSeq : tactic => do
  let t0 ← IO.getNumHeartbeats
  evalTactic tac
  let u := ((← IO.getNumHeartbeats) - t0) / 1000
  if u ≥ 20000 then throwError "{name.getString}: {u} >= 20000" else logInfo m!"{name.getString}: {u} heartbeats"
private theorem bench_multihop_bundle_hdr_frame (b : TxSlotBundle c metas signers ix progId k) (i : Fin k)
    (hnd : b.nonDup i = true) (s1 s2 s3 : SvmState) (d1 d2 : List Nat) (n : Nat)
    (h1 : MemStackOr b.sPre s1 (b.inDirtyDataSlots d1)) (hSp : s1.stackSp.toNat ≤ ACC_MEM_LO.toNat)
    (h2 : StepFrame (b.inDirtyDataSlots d2) n s1 s2) (h3 : memEqOutside s3.mem s2.mem (b.inDirtyDataSlots d1)) :
    let p := b.slotPtr i.val
    AllHeadersPreserved b b.sPre s3 ∧ accOwner s3 p = accOwner b.sPre p ∧ accLamports s3 p = accLamports b.sPre p ∧
    accDataLen s3 p = accDataLen b.sPre p ∧ accKey s3 p = accKey b.sPre p ∧ accIsSigner s3 p = accIsSigner b.sPre p ∧
    accIsWritable s3 p = accIsWritable b.sPre p ∧ accIsExecutable s3 p = accIsExecutable b.sPre p ∧
    accDupMarker s3 p = accDupMarker b.sPre p := by check_hdr_budget "Bench 1: 3-hop (svm_hdr_frame)" svm_hdr_frame
private theorem bench_single_ptr_own_data_frame (s0 s1 s2 : SvmState) (p len : UInt64) (hv : SpanValid p 88)
    (h1 : MemStackOr s0 s1 (inSpan (accDataPtr p) len)) (h2 : s2.mem = s1.mem) : let q := p
    HdrEq s0 s2 q ∧ s2.readU64 (q + ABI.accDataLenOffset) = s0.readU64 (q + ABI.accDataLenOffset) ∧
    readPubkey s2 (AccountView.ownerPtr q) = readPubkey s0 (AccountView.ownerPtr q) := by
  check_hdr_budget "Bench 2: Own-data + mem-eq + let (svm_hdr_frame)" svm_hdr_frame
private theorem bench_acct_bind_bundle_checks (b : TxSlotBundle c metas signers ix progId k) (i : Fin k)
    (hnd : b.nonDup i = true) (exactLen : UInt64) (s1 s2 s3 s4 : SvmState)
    (hSig : checkSigner (b.slotPtr i.val) Err.missingRequiredSignature b.sPre = .ok () s1)
    (hWrt : checkWritable (b.slotPtr i.val) Err.invalidAccountData s1 = .ok () s2)
    (hEx : checkExecutable (b.slotPtr i.val) Err.invalidAccountData s2 = .ok () s3)
    (hOwn : checkOwned (b.slotPtr i.val) b.progIdPtr exactLen s3 = .ok () s4) : let p := b.slotPtr i.val
    b.key i ∈ signers ∧ metaIsWritable metas (b.key i) = true ∧ (b.acct i).executable = true ∧
    (b.acct i).owner = progId ∧ (b.acct i).data.size = exactLen.toNat ∧ accKey s4 p = b.key i ∧
    accDataLen s4 p = exactLen := by check_hdr_budget "Bench 3: Bundle check* (svm_acct_bind)" svm_acct_bind
private theorem bench_acct_bind_valid_input (s : SvmState) (input : Ptr) (accs : List SerializedAccSpec)
    (ixLen : UInt64) (hv : ValidSerializedInput s input accs ixLen) (i : Nat) (hi : i < accs.length)
    (hnd : (accs[i]'hi).isDup = false) : let p := accPtr input accs i
    accDupMarker s p = ABI.nonDupMarker ∧ accKey s p = (accs[i]'hi).key ∧ accOwner s p = (accs[i]'hi).owner ∧
    accLamports s p = (accs[i]'hi).lamports ∧ accDataLen s p = (accs[i]'hi).dataLen := by
  check_hdr_budget "Bench 4: ValidSerializedInput (svm_acct_bind)" svm_acct_bind
example (s0 s1 : SvmState) (p len : UInt64) (hv : SpanValid p 88)
    (h1 : MemStackOr s0 s1 (inSpan (accDataPtr p) len)) (a b : String) (hStr : a = b) : HdrEq s0 s1 p ∧ a = b := by
  fail_if_success (have _ : True := by svm_hdr_frame)
  fail_if_success (have _ : True := by svm_acct_bind)
  fail_if_success (have _ : a = b := by svm_hdr_frame)
  fail_if_success (have _ : a = b := by svm_acct_bind)
  constructor
  · have _hKeep : True := trivial
    svm_hdr_frame
  · guard_target = a = b
    exact hStr
example (b : TxSlotBundle c metas signers ix progId k) (i : Fin k) (hnd : b.nonDup i = true)
    (s1 : SvmState) (d : List Nat) (h1 : MemStackOr b.sPre s1 (b.inDirtyDataSlots d)) :
    let pair := ((fun p => p) (b.slotPtr i.val), b.slotPtr i.val)
    HdrEq b.sPre s1 pair.1 ∧ accOwner s1 pair.2 = accOwner b.sPre pair.2 := by
  svm_hdr_frame
end SelfTest
end LeanSVM.Verify.AccountHeaderTactic
open Lean Elab Command in
#eval liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.AccountHeaderTactic.")
