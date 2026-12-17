import LeanSVM.Verify.Layout
import LeanSVM.Verify.Hygiene

/-! The serialized-input bytes a CPI caller must keep fixed.

`CallerHeaderByte` is the part of the input buffer that decides the account layout and
privileges: everything `ValidSerializedInput` reads except lamports and owners.  Account data,
lamports and owners lie outside it (`CallerHeaderByte.not_body`).  `CpiCallerReread` shows a
serialized input stays valid at any state agreeing with it on that footprint, and
`CpiCallerTransport` builds the CPI-facing lemmas on top. -/

namespace LeanSVM.Verify.CpiCallerFrame

open LeanSVM LeanSVM.Verify

/-- The layout bytes of a serialized input: the account count, the instruction length, every
duplicate marker and, for every non-duplicate slot, header bytes `[0, 40)` (marker, flags, key)
and the data length at `[80, 88)`.  Owner `[40, 72)` and lamports `[72, 80)` are excluded. -/
def CallerHeaderByte (input : Ptr) (accs : List SerializedAccSpec) (x : Ptr) : Prop :=
  inSpan input 8 x ∨ inSpan (afterAccsPtr input accs) 8 x ∨
    ∃ k, ∃ hk : k < accs.length,
      if (accs[k]'hk).isDup then x = accPtr input accs k
      else inSpanNat (accPtr input accs k) 40 x ∨ inSpan (accPtr input accs k + ABI.accDataLenOffset) 8 x

variable {s : SvmState} {input : Ptr} {accs : List SerializedAccSpec} {ixLen : UInt64}
  {x : Ptr} {k : Nat}

theorem afterAccsPtr_toNat (hv : ValidSerializedInput s input accs ixLen) :
    (afterAccsPtr input accs).toNat = input.toNat + 8 + totalAccsBytes accs :=
  hv.accPtr_toNat (Nat.le_refl _)

/-- A non-duplicate slot spans its 88-byte header, its data, the realloc slack and padding. -/
theorem nonDup_stride_ge (hv : ValidSerializedInput s input accs ixLen) (hk : k < accs.length)
    (hNd : (accs[k]'hk).isDup = false) :
    88 + (accs[k]'hk).dataLen.toNat + ABI.maxPermittedDataIncrease.toNat + 8 ≤
      (accs[k]'hk).stride.toNat := by
  have hs := hv.slotsValid k hk
  unfold ValidAccSlot at hs
  simp only [hNd, Bool.false_eq_true, ↓reduceIte] at hs
  simp only [SerializedAccSpec.stride, hNd, Bool.false_eq_true, ↓reduceIte]
  exact (accStride_bounds _ hs.2.2.2.2.2.2.2.2).1

/-- Header offsets of a non-duplicate slot never wrap. -/
theorem hdr_add_toNat (hv : ValidSerializedInput s input accs ixLen) (hk : k < accs.length)
    (hNd : (accs[k]'hk).isDup = false) {o : UInt64} (ho : o.toNat ≤ 88) :
    (accPtr input accs k + o).toNat = (accPtr input accs k).toNat + o.toNat := by
  have hp := hv.accPtr_toNat (Nat.le_of_lt hk)
  have hS := nonDup_stride_ge hv hk hNd
  have hT := accOffsetNat_add_stride_le_total hk
  have hNo := hv.noWrap
  exact u64_add_toNat_noWrap (by omega)

theorem CallerHeaderByte.input_le (hv : ValidSerializedInput s input accs ixLen)
    (hx : CallerHeaderByte input accs x) : input.toNat ≤ x.toNat := by
  rcases hx with h | h | ⟨j, hj, h⟩
  · exact h.1
  · exact Nat.le_trans (by rw [afterAccsPtr_toNat hv]
                           omega) h.1
  · have hp := hv.accPtr_toNat (Nat.le_of_lt hj)
    cases hd : (accs[j]'hj).isDup
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at h
      have h80 := hdr_add_toNat hv hj hd (o := ABI.accDataLenOffset) (by decide)
      rcases h with h | h
      · exact Nat.le_trans (by omega) h.1
      · exact Nat.le_trans (by omega) h.1
    · simp only [hd, ↓reduceIte] at h
      rw [h]
      omega

/-- The owner, lamports and data (with realloc slack) of a non-duplicate slot hold no layout
byte, in `Nat` offsets from the slot pointer. -/
theorem CallerHeaderByte.not_body (hv : ValidSerializedInput s input accs ixLen)
    (hk : k < accs.length) (hNd : (accs[k]'hk).isDup = false)
    (hx : (accPtr input accs k).toNat + 40 ≤ x.toNat ∧ x.toNat < (accPtr input accs k).toNat + 80 ∨
      (accPtr input accs k).toNat + 88 ≤ x.toNat ∧ x.toNat < (accPtr input accs k).toNat + 88 +
        (accs[k]'hk).dataLen.toNat + ABI.maxPermittedDataIncrease.toNat) :
    ¬ CallerHeaderByte input accs x := by
  have hp := hv.accPtr_toNat (Nat.le_of_lt hk)
  have hT := accOffsetNat_add_stride_le_total hk
  have hS := nonDup_stride_ge hv hk hNd
  have hA := afterAccsPtr_toNat hv
  have h80 {j : Nat} (hj : j < accs.length) (hd : (accs[j]'hj).isDup = false) :=
    hdr_add_toNat hv hj hd (o := ABI.accDataLenOffset) (by decide)
  have e80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have e8 : (8 : UInt64).toNat = 8 := rfl
  rintro (h | h | ⟨j, hj, h⟩)
  · unfold inSpan at h
    omega
  · unfold inSpan at h
    omega
  · by_cases hjk : j = k
    · subst hjk
      have h80k := h80 hj hNd
      simp only [hNd, Bool.false_eq_true, ↓reduceIte, inSpanNat, inSpan] at h
      omega
    · have hDisj := hv.slots_disjoint hj hk hjk
      unfold spansDisjoint at hDisj
      cases hd : (accs[j]'hj).isDup
      · have hSj := nonDup_stride_ge hv hj hd
        have h80j := h80 hj hd
        simp only [hd, Bool.false_eq_true, ↓reduceIte, inSpanNat, inSpan] at h
        omega
      · simp only [hd, ↓reduceIte] at h
        subst h
        omega

/-- Lamports writes on a non-duplicate slot avoid every layout byte. -/
theorem CallerHeaderByte.not_lamports (hv : ValidSerializedInput s input accs ixLen)
    (hk : k < accs.length) (hNd : (accs[k]'hk).isDup = false)
    (hx : inSpan (accPtr input accs k + ABI.accLamportsOffset) 8 x) :
    ¬ CallerHeaderByte input accs x := by
  have h72 := hdr_add_toNat hv hk hNd (o := ABI.accLamportsOffset) (by decide)
  have e72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have e8 : (8 : UInt64).toNat = 8 := rfl
  unfold inSpan at hx
  exact CallerHeaderByte.not_body hv hk hNd (.inl ⟨by omega, by omega⟩)

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM
  (Hygiene.auditNamespace "LeanSVM.Verify.CpiCallerFrame.")

end LeanSVM.Verify.CpiCallerFrame
