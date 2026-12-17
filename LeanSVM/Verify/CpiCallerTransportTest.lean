import LeanSVM.Verify.CpiCallerTransport

/-! Regression tests for `CpiCallerTransport`: real lamports writes, `storeU8` `WritesWithin`
writes, and `StepFrame` account-data writes on a serialized transaction keep `CallerSlotConsistent`
and `accCallerWritable` for every non-duplicate slot. -/

namespace LeanSVM.Verify.CpiCallerTransportTest

open LeanSVM LeanSVM.Verify AgaveAuto SplTokenSpecs HandlerAuto CpiCallerFrame CpiCallerTransport

variable {s' : SvmState} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
  {progId : Pubkey} {n : Nat} (b : TxSlotBundle c metas signers ix progId n) {i j : Fin n}

private theorem writeU8_frame (p : Ptr) (v : UInt8) :
    MemStackOr b.sPre (b.sPre.writeU8 p v) (· = p) := by
  intro x hx
  have hne : (x == p) = false := beq_eq_false_iff_ne.mpr fun h => hx (.inr h)
  simp only [SvmState.writeU8, hne, Bool.false_eq_true, ↓reduceIte]

private theorem data_avoids (hj : b.nonDup j = true) (x : Ptr) (hx : x = b.dataPtr j.val) :
    ¬ CallerHeaderByte ACC_MEM_LO b.specs x :=
  not_callerHeaderByte_of_inDirtyDataSlots b (dirty := [j.val]) ⟨j, List.mem_singleton_self _, hj,
    hx ▸ ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (Nat.add_pos_right _ (by decide))⟩⟩

/-- A lamports write (the footprint of a SOL-transfer CPI) keeps a must-be-non-executable slot. -/
theorem test_lamports_write_consistent (hi : b.nonDup i = true) (hj : b.nonDup j = true)
    (hNx : (b.acct i).executable = false) (v : UInt8) :
    CallerSlotConsistent (b.sPre.writeU8 (b.slotPtr j.val + ABI.accLamportsOffset) v)
      (b.slotPtr i.val) true :=
  (callerSlotCert_of_serialized b hi (hNx ▸ rfl)).of_memStackOr (s' := b.sPre.writeU8 _ v) rfl
    (writeU8_frame b _ v) fun _ hx => CallerHeaderByte.not_lamports b.validInput _ (b.hNonDup j hj)
      (hx ▸ ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (by decide)⟩)

/-- A real `storeU8` into account data exercises `of_writesWithin`. -/
theorem test_data_storeU8_writesWithin_consistent (hi : b.nonDup i = true) (hj : b.nonDup j = true)
    (v : UInt8) :
    CallerSlotConsistent (b.sPre.writeU8 (b.dataPtr j.val + 0) v) (b.slotPtr i.val) :=
  (callerSlotCert_of_serialized b hi rfl).of_writesWithin (op := storeU8 (b.dataPtr j.val) 0 v)
    rfl (WritesWithin.storeU8 (b.dataPtr j.val) 0 v) rfl fun x hx =>
      data_avoids b hj x (by
        unfold inSpan at hx
        have h0 : (b.dataPtr j.val + 0).toNat = (b.dataPtr j.val).toNat := by simp
        have h1 : (1 : UInt64).toNat = 1 := rfl
        have hEq : x.toNat = (b.dataPtr j.val).toNat := by omega
        exact UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hEq))

/-- An account-data write, seen as a `StepFrame`, keeps the slot. -/
theorem test_data_stepFrame_consistent (hi : b.nonDup i = true) (hj : b.nonDup j = true) (v : UInt8) :
    CallerSlotConsistent (b.sPre.writeU8 (b.dataPtr j.val) v) (b.slotPtr i.val) :=
  (callerSlotCert_of_serialized b hi rfl).of_stepFrame (s' := b.sPre.writeU8 _ v) rfl
    ⟨writeU8_frame b _ v, Nat.le_refl _, rfl⟩ (Nat.le_refl _) (data_avoids b hj)

/-- An account-data write preserves `accCallerWritable`. -/
theorem test_data_write_writable_preserved (hi : b.nonDup i = true) (hj : b.nonDup j = true) (v : UInt8) :
    accCallerWritable (b.sPre.writeU8 (b.dataPtr j.val) v) (b.slotPtr i.val) =
      accCallerWritable b.sPre (b.slotPtr i.val) :=
  have hB := (callerSlotCert_of_serialized (m := false) b hi rfl).writableByte
  accCallerWritable_of_memStackOr (s' := b.sPre.writeU8 _ v) rfl (writeU8_frame b _ v)
    (Nat.le_trans (by decide) (CallerHeaderByte.input_le b.validInput hB))
    fun h => data_avoids b hj _ h hB

/-- Passing `requireWritable` on a serialized bundle yields `accCallerWritable = true`. -/
theorem test_requireWritable_implies_callerWritable (hi : b.nonDup i = true) {err : UInt64}
    (hOk : requireWritable (b.slotPtr i.val) err b.sPre = .ok () s') :
    accCallerWritable s' (b.slotPtr i.val) = true :=
  accCallerWritable_of_bundle_requireWritable b hi rfl rfl hOk

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CpiCallerTransportTest."

end LeanSVM.Verify.CpiCallerTransportTest
