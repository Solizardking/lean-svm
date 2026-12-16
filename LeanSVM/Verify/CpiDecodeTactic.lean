/- LeanSVM.Verify.CpiDecodeTactic: Tier-2 linked-CPI invocation decoding & post-CPI writable
   commit-writeback bundles + pure `TacticM` tactics (`CpiDecodedInv`, `CpiWritebackBundle`,
   `svm_cpi_decode`, `svm_cpi_writeback`). Pure Lean 4 kernel proofs only. -/
import LeanSVM.Verify.CpiCommitAuto
import LeanSVM.Verify.CpiInvokeAuto
import LeanSVM.Verify.LinkedCpiAuto
import LeanSVM.Verify.CpiStageTactic
import LeanSVM.Verify.AccountHeaderTactic
import LeanSVM.Verify.ByteArrayReadbackTactic
import LeanSVM.Verify.Hygiene
set_option autoImplicit false
namespace LeanSVM.Verify.CpiDecodeTactic
open LeanSVM LeanSVM.Verify LeanSVM.Verify.CpiCommitAuto LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.LinkedCpiAuto LeanSVM.Verify.CpiStageTactic
open LeanSVM.Verify.AccountHeaderTactic LeanSVM.Verify.ByteArrayReadbackTactic
/-! ### 1. `CpiDecodedInv` Bundle & Linked-CPI Decode Projections -/
section DecodeBundle
variable {origMem : UInt64 → UInt8}
private theorem nodup_getElem_inj {α : Type} {l : List α} (h : l.Nodup) {i j : Nat}
    (hi : i < l.length) (hj : j < l.length) (heq : l[i]'hi = l[j]'hj) : i = j := by
  induction l generalizing i j with
  | nil => cases hi
  | cons _ _ ih =>
    rw [List.nodup_cons] at h
    match i, j with
    | 0, 0 => rfl
    | 0, _ + 1 => exact absurd ((by simpa using heq) ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hj)) h.1
    | _ + 1, 0 => exact absurd ((by simpa using heq.symm) ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hi)) h.1
    | _ + 1, _ + 1 => exact congrArg Nat.succ (ih h.2 (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) heq)
/-- Bundle tying a decoded `CpiInvocation` to `progId`, `metas`, `ixData`, `signers`, and `resolveCpiInfos`. -/
structure CpiDecodedInv (origMem : UInt64 → UInt8) (inv : CpiInvocation) (progId : Pubkey)
    (metas : List CpiAccountMeta) (ixData : ByteSlice) (signers : Ptr × UInt64)
    (resolved : List CpiAccountInfo) : Prop where
  progId_eq : memReadPubkey origMem inv.progKeyPtr = progId
  metas_eq : decodeCpiMetas origMem inv.metasPtr inv.metasLen.toNat = metas
  ixDataPtr_eq : inv.dataPtr = ixData.ptr
  ixDataLen_eq : inv.dataLen = ixData.len
  signersPtr_eq : inv.seedsPtr = signers.1
  signersLen_eq : inv.seedsLen = signers.2
  resolved_eq : resolveCpiInfos origMem inv = some resolved
  nodup_keys : (resolved.map (cpiInfoKey origMem)).Nodup
namespace CpiDecodedInv
variable {inv : CpiInvocation} {progId : Pubkey} {metas : List CpiAccountMeta}
  {ixData : ByteSlice} {signers : Ptr × UInt64} {resolved : List CpiAccountInfo}
theorem of_invokeSpec {s u : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : ByteSlice} {entries : List MetaEntry} {views : List AccountView}
    (wire : CpiInvokeSpec s u call program ix entries views) (hProg : AccountHeader program)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hRes : resolveCpiInfos u.mem (call.inv u) = some resolved)
    (hNd : (resolved.map (cpiInfoKey u.mem)).Nodup) :
    CpiDecodedInv u.mem (call.inv u) (accKey s program) (expectedCpiMetasList entries)
      ix (call.seedsPtr, call.seedsLen) resolved :=
  ⟨wire.programKey hProg hHi, wire.metas, wire.dataPtr, wire.dataLen, rfl, rfl, hRes, hNd⟩
variable (h : CpiDecodedInv origMem inv progId metas ixData signers resolved)
include h
theorem metasLen_eq : inv.metasLen.toNat = metas.length := by
  simpa [decodeCpiMetas_length] using congrArg List.length h.metas_eq
theorem resolved_length : resolved.length = metas.length := (resolveCpiInfos_length h.resolved_eq).trans h.metasLen_eq
theorem resolved_length_metasLen : resolved.length = inv.metasLen.toNat := resolveCpiInfos_length h.resolved_eq
theorem specs_length : (cpiCalleeAccSpecs origMem inv).length = resolved.length :=
  cpiCalleeAccSpecs_length h.resolved_eq
theorem specs_eq_map : cpiCalleeAccSpecs origMem inv = resolved.map (cpiCalleeAccSpec origMem inv) := by
  unfold cpiCalleeAccSpecs
  rw [h.resolved_eq]
  exact cpiCalleeAccSpecsOf_eq_map_of_nodup origMem inv resolved h.nodup_keys
theorem specs_nonDup {k : Nat} (hk : k < resolved.length) :
    ((cpiCalleeAccSpecs origMem inv)[k]'(h.specs_length.symm ▸ hk)).isDup = false := by
  have hEq : (cpiCalleeAccSpecs origMem inv)[k]'(h.specs_length.symm ▸ hk) =
      (cpiCalleeAccSpecsOf origMem inv resolved)[k]'(cpiCalleeAccSpecsOf_length origMem inv resolved ▸ hk) := by
    simp [cpiCalleeAccSpecs, h.resolved_eq]
  exact hEq ▸ specs_nonDup_of_nodup h.nodup_keys k hk
theorem specs_getElem {k : Nat} (hk : k < resolved.length) :
    (cpiCalleeAccSpecs origMem inv)[k]'(h.specs_length.symm ▸ hk) = cpiCalleeAccSpec origMem inv (resolved[k]'hk) := by
  have hEq : (cpiCalleeAccSpecs origMem inv)[k]'(h.specs_length.symm ▸ hk) =
      (resolved.map (cpiCalleeAccSpec origMem inv))[k]'(by simp [hk]) := by
    simp [h.specs_eq_map]
  rw [hEq, List.getElem_map]
theorem resolved_keys_eq : resolved.map (cpiInfoKey origMem) = metas.map (cpiMetaKey origMem) := by
  rw [resolveCpiInfos_keys_eq h.resolved_eq, h.metas_eq]
theorem resolved_mem_subset : ∀ info ∈ resolved, info ∈ cpiInfoPool inv := resolveCpiInfos_mem_subset h.resolved_eq
theorem metaAllowsWrite_true (hPriv : cpiPrivilegesValid origMem inv = true) {i : Nat} (hi : i < resolved.length)
    (hW : (metas[i]'(h.resolved_length ▸ hi)).isWritable = true)
    (hCallerW : (cpiCallerPrivileges inv.callerSlotPrivileges origMem (resolved[i]'hi)).2 = true) :
    cpiMetaAllowsWrite origMem inv (resolved[i]'hi) = true := by
  have hm : i < metas.length := h.resolved_length ▸ hi
  obtain ⟨_, _, nonnull, _⟩ := (cpiMetasResolveOk_eq_true_iff origMem inv).mp hPriv
  have hLenNz : inv.metasLen ≠ 0 := by
    intro hz
    rw [h.resolved_length_metasLen, hz] at hi
    exact Nat.not_lt_zero _ hi
  have hKey : cpiInfoKey origMem (resolved[i]'hi) = cpiMetaKey origMem (metas[i]'hm) := by
    simpa [List.getElem?_map, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem hm] using congrArg (fun l => l[i]?) h.resolved_keys_eq
  have hEq32 : memEq32 origMem (resolved[i]'hi).keyPtr (metas[i]'hm).pubkeyPtr = true :=
    (memEq32_iff_memReadPubkey origMem _ _).mpr hKey
  have hBad : (!(cpiCallerPrivileges inv.callerSlotPrivileges origMem (resolved[i]'hi)).2 ||
      inv.metasLen == 0 || inv.metasPtr == 0) = false := by
    simp [hCallerW, beq_false_of_ne hLenNz, beq_false_of_ne (nonnull hLenNz)]
  unfold cpiMetaAllowsWrite
  simp only [hBad, Bool.false_eq_true, ↓reduceIte, List.any_eq_true]
  refine ⟨metas[i]'hm, h.metas_eq ▸ List.getElem_mem hm, ?_⟩
  simp [hW, hEq32]
theorem metaAllowsWrite_false {i : Nat} (hi : i < resolved.length)
    (hRO : (metas[i]'(h.resolved_length ▸ hi)).isWritable = false) :
    cpiMetaAllowsWrite origMem inv (resolved[i]'hi) = false := by
  unfold cpiMetaAllowsWrite
  split
  · rfl
  · rw [h.metas_eq, List.any_eq_false]
    intro m hm
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hm
    cases hW : (metas[j]'hj).isWritable with
    | false => simp
    | true =>
      have hNe : j ≠ i := fun hEq => by
        subst hEq
        rw [hRO] at hW
        cases hW
      have hjR : j < resolved.length := h.resolved_length.symm ▸ hj
      have hKeyJ : cpiInfoKey origMem (resolved[j]'hjR) = cpiMetaKey origMem (metas[j]'hj) := by
        simpa [List.getElem?_map, List.getElem?_eq_getElem hjR, List.getElem?_eq_getElem hj] using
          congrArg (fun l => l[j]?) h.resolved_keys_eq
      have hNeKey : cpiInfoKey origMem (resolved[i]'hi) ≠ cpiMetaKey origMem (metas[j]'hj) := fun hEq =>
        hNe (nodup_getElem_inj h.nodup_keys (i := i) (j := j)
          (by simp [hi]) (by simp [hjR]) (by simpa [hKeyJ] using hEq)).symm
      cases hEq32 : memEq32 origMem (resolved[i]'hi).keyPtr (metas[j]'hj).pubkeyPtr with
      | false => simp
      | true => exact absurd ((memEq32_iff_memReadPubkey origMem _ _).mp hEq32) hNeKey
theorem ix_readU8 (off : UInt64) : origMem (inv.dataPtr + off) = origMem (ixData.ptr + off) := h.ixDataPtr_eq ▸ rfl
theorem ix_readU32 (off : UInt64) : memReadU32 origMem (inv.dataPtr + off) = memReadU32 origMem (ixData.ptr + off) :=
  h.ixDataPtr_eq ▸ rfl
theorem ix_readU64 (off : UInt64) : memReadU64 origMem (inv.dataPtr + off) = memReadU64 origMem (ixData.ptr + off) :=
  h.ixDataPtr_eq ▸ rfl
theorem ix_readPubkey (off : UInt64) :
    memReadPubkey origMem (inv.dataPtr + off) = memReadPubkey origMem (ixData.ptr + off) := h.ixDataPtr_eq ▸ rfl
end CpiDecodedInv
end DecodeBundle
/-! ### 2. `CpiWritebackBundle` & Post-CPI Readback / Frame / Lamport Conservation -/
section WritebackBundle
/-- Bundle tying `CpiSlotsGeom`, `marshalCpiCalleeStateWith`, and `commitCpiCalleeWritable` to readback & frame. -/
structure CpiWritebackBundle (calleeProgId : Pubkey) (origMem : UInt64 → UInt8)
    (inv : CpiInvocation) (resolved : List CpiAccountInfo) (views : List AccountView)
    (cs0 cs' : SvmState) (innerCpi : VerifyCpiHandler := defaultCpiHandler) : Prop where
  resolved_eq : resolveCpiInfos origMem inv = some resolved
  nodup_keys : (resolved.map (cpiInfoKey origMem)).Nodup
  geom : CpiSlotsGeom resolved views
  marshaled : marshalCpiCalleeStateWith calleeProgId origMem inv innerCpi = some cs0
private theorem ptr_add_ofNat_u64 {p off : UInt64} {k : Nat} (h : p.toNat + off.toNat + k < 2 ^ 64) :
    p + off + UInt64.ofNat k = p + UInt64.ofNat (off.toNat + k) :=
  UInt64.toNat_inj.mp (by
    have h1 := u64_add_toNat_noWrap (a := p) (b := off) (by omega)
    rw [u64_add_ofNat_toNat_noWrap (by omega), h1, u64_add_ofNat_toNat_noWrap (by omega)]
    omega)
private theorem off_add_ofNat_eq {off : UInt64} {k : Nat} (h : off.toNat + k < 2 ^ 64) :
    off + UInt64.ofNat k = UInt64.ofNat (off.toNat + k) :=
  UInt64.toNat_inj.mp (by simp [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
    Nat.mod_eq_of_lt h])
/-- Callee account-data pointer for resolved slot `i` in `marshalCpiCalleeState`. -/
abbrev rawCalSlot (origMem : UInt64 → UInt8) (inv : CpiInvocation) (i : Nat) : Ptr :=
  AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs origMem inv) i)
section RawWriteback
variable {origMem : UInt64 → UInt8} {inv : CpiInvocation} {cs' sPre sPost : SvmState}
  {resolved : List CpiAccountInfo} {views : List AccountView} {i n : Nat} {off : UInt64}
  (hRes : resolveCpiInfos origMem inv = some resolved) (hNd : (resolved.map (cpiInfoKey origMem)).Nodup)
  (geom : CpiSlotsGeom resolved views)
include hRes hNd geom
section Writable
variable (hi : i < resolved.length) (hW : cpiMetaAllowsWrite origMem inv (resolved[i]'hi) = true)
include hi hW
private theorem wb_writable_step {k : Nat} (hFit : off.toNat + k < (resolved[i]'hi).dataLen.toNat) :
    commitCpiCalleeWritable origMem inv cs' ((resolved[i]'hi).dataPtr + off + UInt64.ofNat k) =
      cs'.mem (rawCalSlot origMem inv i + off + UInt64.ofNat k) := by
  obtain ⟨-, -, -, dtNW, -⟩ := (geom.shape i hi).ptrs
  have aNW := (geom.shape i hi).accNW
  have h1 : (resolved[i]'hi).dataPtr + off + UInt64.ofNat k =
      (resolved[i]'hi).dataPtr + UInt64.ofNat (off.toNat + k) := ptr_add_ofNat_u64 (by omega)
  have h2 : rawCalSlot origMem inv i + off + UInt64.ofNat k =
      rawCalSlot origMem inv i + UInt64.ofNat (off.toNat + k) := by rw [u64_add_assoc, off_add_ofNat_eq (by omega)]
  rw [h1, h2]
  exact (commitCpiCalleeWritable_slot_readback (cs' := cs') hRes hNd geom hi hW).2.2.2.2 (off.toNat + k) hFit
theorem wb_writable_data_byte (hFit : off.toNat < (resolved[i]'hi).dataLen.toNat) :
    commitCpiCalleeWritable origMem inv cs' ((resolved[i]'hi).dataPtr + off) =
      cs'.mem (rawCalSlot origMem inv i + off) := by
  simpa only [UInt64.ofNat_toNat] using
    (commitCpiCalleeWritable_slot_readback (cs' := cs') hRes hNd geom hi hW).2.2.2.2 off.toNat hFit
theorem wb_writable_data_memReadU32 (hFit : off.toNat + 4 ≤ (resolved[i]'hi).dataLen.toNat) :
    memReadU32 (commitCpiCalleeWritable origMem inv cs') ((resolved[i]'hi).dataPtr + off) =
      cs'.readU32 (rawCalSlot origMem inv i + off) := by
  rw [← memReadU32_eq_readU32]
  exact memReadU32_eq_of_4bytes_ptrs fun _ hk => wb_writable_step hRes hNd geom hi hW (by omega)
theorem wb_writable_data_memReadPubkey (hFit : off.toNat + 32 ≤ (resolved[i]'hi).dataLen.toNat) :
    memReadPubkey (commitCpiCalleeWritable origMem inv cs') ((resolved[i]'hi).dataPtr + off) =
      readPubkey cs' (rawCalSlot origMem inv i + off) := by
  have hW8 (d : UInt64) (hd : d.toNat + 8 ≤ 32) :
      memReadU64 (commitCpiCalleeWritable origMem inv cs') ((resolved[i]'hi).dataPtr + off + d) =
        cs'.readU64 (rawCalSlot origMem inv i + off + d) := by
    have hD := u64_add_toNat_noWrap (a := off) (b := d) (by have := (resolved[i]'hi).dataLen.toNat_lt
                                                            omega)
    rw [u64_add_assoc, u64_add_assoc]
    exact commitCpiCalleeWritable_slot_data_u64 hRes hNd geom hi hW (by omega)
  unfold memReadPubkey readPubkey
  have h0 := hW8 0 (by decide)
  rw [u64_add_0, u64_add_0] at h0
  rw [h0, hW8 8 (by decide), hW8 16 (by decide), hW8 24 (by decide)]
variable (hPost : sPost.mem = commitCpiCalleeWritable origMem inv cs')
include hPost
theorem wb_writable_data_readU8 (hFit : off.toNat < (resolved[i]'hi).dataLen.toNat) :
    sPost.readU8 ((resolved[i]'hi).dataPtr + off) = cs'.readU8 (rawCalSlot origMem inv i + off) :=
  show sPost.mem _ = cs'.mem _ from hPost ▸ wb_writable_data_byte hRes hNd geom hi hW hFit
theorem wb_writable_data_readU32 (hFit : off.toNat + 4 ≤ (resolved[i]'hi).dataLen.toNat) :
    sPost.readU32 ((resolved[i]'hi).dataPtr + off) = cs'.readU32 (rawCalSlot origMem inv i + off) := by
  rw [← memReadU32_eq_readU32, hPost]
  exact wb_writable_data_memReadU32 hRes hNd geom hi hW hFit
theorem wb_writable_data_readU64 (hFit : off.toNat + 8 ≤ (resolved[i]'hi).dataLen.toNat) :
    sPost.readU64 ((resolved[i]'hi).dataPtr + off) = cs'.readU64 (rawCalSlot origMem inv i + off) := by
  rw [← memReadU64_eq_readU64, hPost]
  exact commitCpiCalleeWritable_slot_data_u64 hRes hNd geom hi hW hFit
theorem wb_writable_data_readPubkey (hFit : off.toNat + 32 ≤ (resolved[i]'hi).dataLen.toNat) :
    readPubkey sPost ((resolved[i]'hi).dataPtr + off) = readPubkey cs' (rawCalSlot origMem inv i + off) := by
  rw [← memReadPubkey_eq_readPubkey, hPost]
  exact wb_writable_data_memReadPubkey hRes hNd geom hi hW hFit
theorem wb_writable_data_readByteArray (hFit : off.toNat + n ≤ (resolved[i]'hi).dataLen.toNat) :
    readByteArray sPost ((resolved[i]'hi).dataPtr + off) n = readByteArray cs' (rawCalSlot origMem inv i + off) n := by
  refine byteArray_ext_of_read_eq (by rw [readByteArray_size, readByteArray_size]) fun k hk => ?_
  rw [readByteArray_size] at hk
  rw [byteArrayRead_readByteArray sPost _ n k hk, byteArrayRead_readByteArray cs' _ n k hk, hPost]
  exact wb_writable_step hRes hNd geom hi hW (by omega)
end Writable
section ReadOnly
variable (hi : i < resolved.length) (hRO : cpiMetaAllowsWrite origMem inv (resolved[i]'hi) = false)
include hi hRO
theorem wb_ro_data_byte (hFit : off.toNat < (resolved[i]'hi).dataLen.toNat) :
    commitCpiCalleeWritable origMem inv cs' ((resolved[i]'hi).dataPtr + off) =
      origMem ((resolved[i]'hi).dataPtr + off) := by
  obtain ⟨-, -, -, dtNW, -⟩ := (geom.shape i hi).ptrs
  have aNW := (geom.shape i hi).accNW
  have hA : ((resolved[i]'hi).dataPtr + off).toNat = (views[i]'(geom.lenEq ▸ hi)).toNat + 88 + off.toNat := by
    rw [u64_add_toNat_noWrap (by omega), dtNW]
  exact commitCpiCalleeWritable_ro_slot hRes hNd geom hi hRO _ ⟨by omega, by omega⟩
private theorem wb_ro_step {k : Nat} (hFit : off.toNat + k < (resolved[i]'hi).dataLen.toNat) :
    commitCpiCalleeWritable origMem inv cs' ((resolved[i]'hi).dataPtr + off + UInt64.ofNat k) =
      origMem ((resolved[i]'hi).dataPtr + off + UInt64.ofNat k) := by
  have hLt := (resolved[i]'hi).dataLen.toNat_lt
  rw [u64_add_assoc, off_add_ofNat_eq (by omega)]
  exact wb_ro_data_byte (cs' := cs') (off := UInt64.ofNat (off.toNat + k)) hRes hNd geom hi hRO
    (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        exact hFit)
variable (hPost : sPost.mem = commitCpiCalleeWritable origMem inv cs') (hPre : sPre.mem = origMem)
include hPost hPre
theorem wb_ro_data_readU8 (hFit : off.toNat < (resolved[i]'hi).dataLen.toNat) :
    sPost.readU8 ((resolved[i]'hi).dataPtr + off) = sPre.readU8 ((resolved[i]'hi).dataPtr + off) :=
  show sPost.mem _ = sPre.mem _ from hPost ▸ hPre ▸ wb_ro_data_byte hRes hNd geom hi hRO hFit
theorem wb_ro_data_readU32 (hFit : off.toNat + 4 ≤ (resolved[i]'hi).dataLen.toNat) :
    sPost.readU32 ((resolved[i]'hi).dataPtr + off) = sPre.readU32 ((resolved[i]'hi).dataPtr + off) := by
  rw [← memReadU32_eq_readU32, ← memReadU32_eq_readU32, hPost, hPre]
  exact memReadU32_eq_of_4bytes_ptrs fun _ hk => wb_ro_step hRes hNd geom hi hRO (by omega)
theorem wb_ro_data_readU64 (hFit : off.toNat + 8 ≤ (resolved[i]'hi).dataLen.toNat) :
    sPost.readU64 ((resolved[i]'hi).dataPtr + off) = sPre.readU64 ((resolved[i]'hi).dataPtr + off) := by
  rw [← memReadU64_eq_readU64, ← memReadU64_eq_readU64, hPost, hPre]
  exact memReadU64_eq_of_8bytes fun _ hk => wb_ro_step hRes hNd geom hi hRO (by omega)
theorem wb_ro_data_readPubkey (hFit : off.toNat + 32 ≤ (resolved[i]'hi).dataLen.toNat) :
    readPubkey sPost ((resolved[i]'hi).dataPtr + off) = readPubkey sPre ((resolved[i]'hi).dataPtr + off) := by
  have hR8 (d : UInt64) (hd : d.toNat + 8 ≤ 32) :
      sPost.readU64 ((resolved[i]'hi).dataPtr + off + d) = sPre.readU64 ((resolved[i]'hi).dataPtr + off + d) := by
    have hD := u64_add_toNat_noWrap (a := off) (b := d) (by have := (resolved[i]'hi).dataLen.toNat_lt
                                                            omega)
    rw [u64_add_assoc]
    exact wb_ro_data_readU64 hRes hNd geom hi hRO hPost hPre (by omega)
  unfold readPubkey
  have h0 := hR8 0 (by decide)
  rw [u64_add_0] at h0
  rw [h0, hR8 8 (by decide), hR8 16 (by decide), hR8 24 (by decide)]
theorem wb_ro_data_readByteArray (hFit : off.toNat + n ≤ (resolved[i]'hi).dataLen.toNat) :
    readByteArray sPost ((resolved[i]'hi).dataPtr + off) n = readByteArray sPre ((resolved[i]'hi).dataPtr + off) n :=
  readByteArray_congr_mem fun _ hk => hPost ▸ hPre ▸ wb_ro_step hRes hNd geom hi hRO (by omega)
end ReadOnly
end RawWriteback
namespace CpiWritebackBundle
variable {calleeProgId : Pubkey} {origMem : UInt64 → UInt8} {inv : CpiInvocation}
  {resolved : List CpiAccountInfo} {views : List AccountView} {cs0 cs' sPre sPost : SvmState}
  {innerCpi : VerifyCpiHandler} {i n : Nat} {off x : UInt64}
theorem of_decoded {progId : Pubkey} {metas : List CpiAccountMeta} {ixData : ByteSlice} {signers : Ptr × UInt64}
    (dec : CpiDecodedInv origMem inv progId metas ixData signers resolved) (geom : CpiSlotsGeom resolved views)
    (hMar : marshalCpiCalleeStateWith calleeProgId origMem inv innerCpi = some cs0) :
    CpiWritebackBundle calleeProgId origMem inv resolved views cs0 cs' innerCpi :=
  ⟨dec.resolved_eq, dec.nodup_keys, geom, hMar⟩
variable (wb : CpiWritebackBundle calleeProgId origMem inv resolved views cs0 cs' innerCpi)
include wb
theorem valid_input : ValidSerializedInput cs0 ACC_MEM_LO (cpiCalleeAccSpecs origMem inv) inv.dataLen :=
  marshalCpiCalleeState_valid_input wb.marshaled
section RoBundle
variable (hi : i < resolved.length) (hRO : cpiMetaAllowsWrite origMem inv (resolved[i]'hi) = false)
include hi hRO
theorem ro_slot_unchanged (hx : x.toNat < (views[i]'(wb.geom.lenEq ▸ hi)).toNat + 88 + (resolved[i]'hi).dataLen.toNat ∧
    (views[i]'(wb.geom.lenEq ▸ hi)).toNat ≤ x.toNat) : commitCpiCalleeWritable origMem inv cs' x = origMem x :=
  commitCpiCalleeWritable_ro_slot wb.resolved_eq wb.nodup_keys wb.geom hi hRO x hx
theorem ro_slot_data_byte (hFit : off.toNat < (resolved[i]'hi).dataLen.toNat) :
    commitCpiCalleeWritable origMem inv cs' ((resolved[i]'hi).dataPtr + off) =
      origMem ((resolved[i]'hi).dataPtr + off) :=
  wb_ro_data_byte wb.resolved_eq wb.nodup_keys wb.geom hi hRO hFit
variable (hPost : sPost.mem = commitCpiCalleeWritable origMem inv cs') (hPre : sPre.mem = origMem)
include hPost hPre
theorem ro_slot_data_readU8 (hFit : off.toNat < (resolved[i]'hi).dataLen.toNat) :
    sPost.readU8 ((resolved[i]'hi).dataPtr + off) = sPre.readU8 ((resolved[i]'hi).dataPtr + off) :=
  wb_ro_data_readU8 wb.resolved_eq wb.nodup_keys wb.geom hi hRO hPost hPre hFit
theorem ro_slot_data_readU32 (hFit : off.toNat + 4 ≤ (resolved[i]'hi).dataLen.toNat) :
    sPost.readU32 ((resolved[i]'hi).dataPtr + off) = sPre.readU32 ((resolved[i]'hi).dataPtr + off) :=
  wb_ro_data_readU32 wb.resolved_eq wb.nodup_keys wb.geom hi hRO hPost hPre hFit
theorem ro_slot_data_readU64 (hFit : off.toNat + 8 ≤ (resolved[i]'hi).dataLen.toNat) :
    sPost.readU64 ((resolved[i]'hi).dataPtr + off) = sPre.readU64 ((resolved[i]'hi).dataPtr + off) :=
  wb_ro_data_readU64 wb.resolved_eq wb.nodup_keys wb.geom hi hRO hPost hPre hFit
theorem ro_slot_data_readPubkey (hFit : off.toNat + 32 ≤ (resolved[i]'hi).dataLen.toNat) :
    readPubkey sPost ((resolved[i]'hi).dataPtr + off) = readPubkey sPre ((resolved[i]'hi).dataPtr + off) :=
  wb_ro_data_readPubkey wb.resolved_eq wb.nodup_keys wb.geom hi hRO hPost hPre hFit
theorem ro_slot_data_readByteArray (hFit : off.toNat + n ≤ (resolved[i]'hi).dataLen.toNat) :
    readByteArray sPost ((resolved[i]'hi).dataPtr + off) n = readByteArray sPre ((resolved[i]'hi).dataPtr + off) n :=
  wb_ro_data_readByteArray wb.resolved_eq wb.nodup_keys wb.geom hi hRO hPost hPre hFit
end RoBundle
section WritableBundle
variable (hi : i < resolved.length) (hW : cpiMetaAllowsWrite origMem inv (resolved[i]'hi) = true)
include hi hW
theorem writable_slot_data_byte (hFit : off.toNat < (resolved[i]'hi).dataLen.toNat) :
    commitCpiCalleeWritable origMem inv cs' ((resolved[i]'hi).dataPtr + off) =
      cs'.mem (rawCalSlot origMem inv i + off) :=
  wb_writable_data_byte wb.resolved_eq wb.nodup_keys wb.geom hi hW hFit
theorem writable_slot_data_memReadU32 (hFit : off.toNat + 4 ≤ (resolved[i]'hi).dataLen.toNat) :
    memReadU32 (commitCpiCalleeWritable origMem inv cs') ((resolved[i]'hi).dataPtr + off) =
      cs'.readU32 (rawCalSlot origMem inv i + off) :=
  wb_writable_data_memReadU32 wb.resolved_eq wb.nodup_keys wb.geom hi hW hFit
theorem writable_slot_data_memReadU64 (hFit : off.toNat + 8 ≤ (resolved[i]'hi).dataLen.toNat) :
    memReadU64 (commitCpiCalleeWritable origMem inv cs') ((resolved[i]'hi).dataPtr + off) =
      cs'.readU64 (rawCalSlot origMem inv i + off) :=
  commitCpiCalleeWritable_slot_data_u64 wb.resolved_eq wb.nodup_keys wb.geom hi hW hFit
theorem writable_slot_data_memReadPubkey (hFit : off.toNat + 32 ≤ (resolved[i]'hi).dataLen.toNat) :
    memReadPubkey (commitCpiCalleeWritable origMem inv cs') ((resolved[i]'hi).dataPtr + off) =
      readPubkey cs' (rawCalSlot origMem inv i + off) :=
  wb_writable_data_memReadPubkey wb.resolved_eq wb.nodup_keys wb.geom hi hW hFit
theorem writable_slot_lamports :
    memReadU64 (commitCpiCalleeWritable origMem inv cs') (resolved[i]'hi).lamportsPtr =
      cs'.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs origMem inv) i + ABI.accLamportsOffset) :=
  (commitCpiCalleeWritable_slot_readback wb.resolved_eq wb.nodup_keys wb.geom hi hW).1
variable (hPost : sPost.mem = commitCpiCalleeWritable origMem inv cs')
include hPost
theorem writable_slot_lamports_state :
    sPost.readU64 (resolved[i]'hi).lamportsPtr =
      cs'.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs origMem inv) i + ABI.accLamportsOffset) := by
  rw [← memReadU64_eq_readU64, hPost]
  exact wb.writable_slot_lamports hi hW
theorem writable_slot_data_readU8 (hFit : off.toNat < (resolved[i]'hi).dataLen.toNat) :
    sPost.readU8 ((resolved[i]'hi).dataPtr + off) = cs'.readU8 (rawCalSlot origMem inv i + off) :=
  wb_writable_data_readU8 wb.resolved_eq wb.nodup_keys wb.geom hi hW hPost hFit
theorem writable_slot_data_readU32 (hFit : off.toNat + 4 ≤ (resolved[i]'hi).dataLen.toNat) :
    sPost.readU32 ((resolved[i]'hi).dataPtr + off) = cs'.readU32 (rawCalSlot origMem inv i + off) :=
  wb_writable_data_readU32 wb.resolved_eq wb.nodup_keys wb.geom hi hW hPost hFit
theorem writable_slot_data_readU64 (hFit : off.toNat + 8 ≤ (resolved[i]'hi).dataLen.toNat) :
    sPost.readU64 ((resolved[i]'hi).dataPtr + off) = cs'.readU64 (rawCalSlot origMem inv i + off) :=
  wb_writable_data_readU64 wb.resolved_eq wb.nodup_keys wb.geom hi hW hPost hFit
theorem writable_slot_data_readPubkey (hFit : off.toNat + 32 ≤ (resolved[i]'hi).dataLen.toNat) :
    readPubkey sPost ((resolved[i]'hi).dataPtr + off) = readPubkey cs' (rawCalSlot origMem inv i + off) :=
  wb_writable_data_readPubkey wb.resolved_eq wb.nodup_keys wb.geom hi hW hPost hFit
theorem writable_slot_data_readByteArray (hFit : off.toNat + n ≤ (resolved[i]'hi).dataLen.toNat) :
    readByteArray sPost ((resolved[i]'hi).dataPtr + off) n = readByteArray cs' (rawCalSlot origMem inv i + off) n :=
  wb_writable_data_readByteArray wb.resolved_eq wb.nodup_keys wb.geom hi hW hPost hFit
end WritableBundle
theorem outside_slots_unchanged
    (hxOut : ∀ (j : Nat) (hj : j < resolved.length),
      (x.toNat < (views[j]'(wb.geom.lenEq ▸ hj)).toNat ∨
        (views[j]'(wb.geom.lenEq ▸ hj)).toNat + 88 + (resolved[j]'hj).dataLen.toNat ≤ x.toNat) ∧
      (x.toNat < (resolved[j]'hj).infoPtr.toNat + 16 ∨ (resolved[j]'hj).infoPtr.toNat + 24 ≤ x.toNat)) :
    commitCpiCalleeWritable origMem inv cs' x = origMem x :=
  commitCpiCalleeWritable_outside_views wb.resolved_eq wb.nodup_keys wb.geom hxOut
omit wb in
theorem lamports_conserved (l : List CpiAccountInfo)
    (hLam : ∀ info ∈ l, cpiMetaAllowsWrite origMem inv info = true →
      memReadU64 (commitCpiCalleeWritable origMem inv cs') info.lamportsPtr = memReadU64 origMem info.lamportsPtr) :
    let prop := commitCpiCalleeWritable origMem inv cs'
    cpiLamportsSumDedup origMem prop inv prop l = cpiLamportsSumDedup origMem prop inv origMem l :=
  cpiLamportsSumDedup_eq_of_pointwise l hLam
end CpiWritebackBundle
end WritebackBundle
/-! ### 3. Pure `TacticM` Exported Tactics `svm_cpi_decode` and `svm_cpi_writeback` -/
section Tactics
open Lean Elab Tactic Meta
private def eqRed (a b : Expr) : MetaM Bool :=
  if a == b then pure true else withTransparency .reducible (isDefEq a b)
private partial def hasConstEnv (ns : Array Name) (env : Array Expr) (e : Expr) :
    StateM (Std.HashSet Expr) Bool := do
  let e := e.consumeMData
  if (← get).contains e then return false
  modify (·.insert e)
  match e with
  | .const n _ => return ns.contains n
  | .bvar i =>
    if i < env.size then hasConstEnv ns (env.extract 0 (env.size - 1 - i)) env[env.size - 1 - i]! else return false
  | .app f a => if ← hasConstEnv ns env f then return true else hasConstEnv ns env a
  | .lam _ t b _ | .forallE _ t b _ =>
    if ← hasConstEnv ns env t then return true else hasConstEnv ns (env.push (mkConst `_bound)) b
  | .letE _ _ v b _ =>
    if ← hasConstEnv ns env v then return true else hasConstEnv ns (env.push v) b
  | .proj n _ s => if ns.contains n then return true else hasConstEnv ns env s
  | _ => return false
private partial def resolveEnv (env : Array Expr) : Expr → Expr
  | .mdata _ e => resolveEnv env e
  | .bvar i => if i < env.size then resolveEnv (env.extract 0 (env.size - 1 - i)) env[env.size - 1 - i]! else .bvar i
  | e => e
private partial def checkTargetM (ns : Array Name) (env : Array Expr) (e : Expr) :
    StateM (Array (Option Bool) × Std.HashSet Expr) Bool := do
  let e := e.consumeMData
  match e with
  | .letE _ _ v b _ =>
    let (cache, vis) ← get
    set (cache.push none, vis)
    let res ← checkTargetM ns (env.push v) b
    let (cache', vis') ← get
    set (cache'.pop, vis')
    return res
  | .bvar i =>
    if i < env.size then
      let idx := env.size - 1 - i
      let (cache, _) ← get
      if let some b := cache[idx]?.join then return b
      let res ← checkTargetM ns (env.extract 0 idx) env[idx]!
      modify fun (c, v) => (if idx < c.size then c.set! idx (some res) else c, v)
      return res
    else return false
  | _ =>
    if (← get).2.contains e then return true
    if e.isAppOfArity ``And 2 then
      if ← checkTargetM ns env e.appFn!.appArg! then
        if ← checkTargetM ns env e.appArg! then
          modify fun (c, v) => (c, v.insert e)
          return true
      return false
    let ok := (match e.eq? with
      | some (ty, _, _) => !(resolveEnv env ty).consumeMData.isConstOf ``String
      | none => !e.isConstOf ``True) && (hasConstEnv ns env e).run' {}
    if ok then modify fun (c, v) => (c, v.insert e)
    return ok
private def isTargetOf (ns : Array Name) (e : Expr) : Bool := (checkTargetM ns #[] e).run' (#[], {})
private def decodeConsts : Array Name := #[
  ``decodeCpiInvocation, ``decodeCpiMetas, ``decodeCpiInfos, ``resolveCpiInfos, ``resolveCpiInfo,
  ``cpiMetaAllowsWrite, ``cpiCalleeAccSpecs, ``cpiCalleeAccSpecsOf, ``cpiCalleeAccSpec, ``CpiInvocation,
  ``CpiAccountInfo, ``CpiAccountMeta, ``CpiInvocation.progKeyPtr, ``CpiInvocation.metasPtr, ``CpiInvocation.metasLen,
  ``CpiInvocation.dataPtr, ``CpiInvocation.dataLen, ``CpiInvocation.infos, ``CpiInvocation.seedsPtr,
  ``CpiInvocation.seedsLen, ``CpiCallArgs.inv, ``CpiCallArgs.infosPtr, ``CpiCallArgs.ixPtr, ``CpiCallArgs.infosLen,
  ``CpiCallArgs.seedsPtr, ``CpiCallArgs.seedsLen, ``cpiMetaInfo, ``cpiInfoKey, ``cpiMetaKey, ``CpiDecodedInv,
  ``CpiInvokeSpec]
private def writebackConsts : Array Name := #[
  ``commitCpiCalleeWritable, ``cpiLamportsSumDedup, ``cpiTotalDataIncrease, ``cpiDataLensValid,
  ``cpiCommittedWritebackOk, ``CpiWritebackBundle, ``CpiSlotsGeom, ``ValidSerializedInput, ``readByteArray,
  ``SvmState.readU8, ``SvmState.readU32, ``SvmState.readU64, ``readPubkey, ``SvmState.mem, ``memReadU32,
  ``memReadU64, ``memReadPubkey]
private def closeSideGoal (g : MVarId) : TacticM Bool := do
  if ← withTransparency .reducible g.assumptionCore then return true
  let (orig, saved) := (← getGoals, ← saveState)
  try
    let mut cur := g
    while (← instantiateMVars (← cur.getType)).consumeMData.isForall ||
          (← instantiateMVars (← cur.getType)).consumeMData.isAppOfArity ``Not 1 do cur := (← cur.intro1).2
    setGoals [cur]
    let tryQ := try evalTactic (← `(tactic| first | rfl | assumption | decide | omega)) catch _ => pure ()
    tryQ
    if !(← getGoals).isEmpty then
      let t := (← instantiateMVars (← getMainTarget)).consumeMData
      if t.isAppOf ``IxField || t.isAppOf ``And then try evalTactic (← `(tactic| constructor)) catch _ => pure ()
      let mut allOk := true
      for sg in ← getGoals do if allOk then
        setGoals [sg]
        tryQ
        if !(← getGoals).isEmpty then
          evalTactic (← `(tactic| simp -failIfUnchanged only [UInt64.reduceToNat, UInt64.toNat_zero,
            UInt64.toNat_ofNat', List.length_cons, List.length_nil, List.getElem_cons_zero, List.getElem_cons_succ,
            expectedCpiMetasList, expectedCpiMeta, CpiDecodedInv.resolved_length, CpiDecodedInv.metasLen_eq,
            CpiDecodedInv.specs_length] at *))
        if !(← getGoals).isEmpty then tryQ
        if !(← getGoals).isEmpty then allOk := false
      if allOk then setGoals []
    if (← getGoals).isEmpty then
      setGoals orig
      return true
  catch _ => pure ()
  restoreState saved
  return false
private def closeMainWith (g : MVarId) (pf : Expr) : TacticM Bool := do
  g.assign pf
  replaceMainGoal []
  return true
private def closeGoalWithProof (pf : Expr) : TacticM Bool := do
  let saved ← saveState
  try
    let (g, tgt, pfTy) := (← getMainGoal, ← instantiateMVars (← getMainTarget), ← instantiateMVars (← inferType pf))
    if ← withTransparency .instances (isDefEq pfTy tgt) then return ← closeMainWith g pf
    if pfTy.isEq then
      let pfS ← mkEqSymm pf
      if ← withTransparency .instances (isDefEq (← instantiateMVars (← inferType pfS)) tgt) then
        return ← closeMainWith g pfS
      replaceMainGoal [(← (← g.note `hCpiPf pf).2.note `hCpiPfSymm pfS).2]
    else replaceMainGoal [(← g.note `hCpiPf pf).2]
    evalTactic (← `(tactic| simp -failIfUnchanged only [List.length_cons, List.length_nil, u64_add_0,
      UInt64.add_zero, UInt64.ofNat_toNat, memReadU64_eq_readU64, memReadU32_eq_readU32,
      memReadPubkey_eq_readPubkey] at *))
    if (← getGoals).isEmpty then return true
    try evalTactic (← `(tactic| first | rfl | assumption | omega)) catch _ => pure ()
    if (← getGoals).isEmpty then return true
  catch _ => pure ()
  restoreState saved
  return false
private partial def solveSubgoals : List MVarId → TacticM Bool
  | [] => return true
  | g :: rest => do
    if ← g.isAssigned then return ← solveSubgoals rest
    let (ty, isP) ← g.withContext do
      let t ← instantiateMVars (← g.getType)
      return (t, ← isProp t)
    if isP then
      let lctx ← g.withContext getLCtx
      for d in lctx do if !d.isImplementationDetail then
        let s0 ← saveState
        try
          if ← g.withContext (withTransparency .reducible (isDefEq (← instantiateMVars d.type) ty)) then
            g.assign d.toExpr
            if ← solveSubgoals rest then return true
        catch _ => pure ()
        restoreState s0
    let s1 ← saveState
    if ← closeSideGoal g then if ← solveSubgoals rest then return true
    restoreState s1
    return false
private def tryApplyTheorem (nm : Name) : TacticM Bool := do
  let saved ← saveState
  try
    let gs ← withTransparency .reducible ((← getMainGoal).apply (← mkConstWithFreshMVarLevels nm))
    let mut (bundleGs, propGs, otherGs) := (#[], #[], #[])
    for g in gs do
      let (t, isP) ← g.withContext do
        let ty := (← instantiateMVars (← g.getType)).consumeMData
        return (ty, ← isProp ty)
      if isP && #[``CpiWritebackBundle, ``CpiDecodedInv, ``CpiInvokeSpec, ``CpiSlotsGeom].any t.isAppOf then
        bundleGs := bundleGs.push g
      else if isP then propGs := propGs.push g
      else otherGs := otherGs.push g
    if ← solveSubgoals (bundleGs ++ propGs ++ otherGs).toList then
      replaceMainGoal []
      return true
  catch _ => pure ()
  restoreState saved
  return false
private def bareReadPtr? (e : Expr) : MetaM (Option Expr) := do
  let e := e.consumeMData
  let p? := match e.getAppFn.constName?, e.getAppArgs with
    | some ``commitCpiCalleeWritable, a => a[3]?
    | some n, a =>
      if #[``SvmState.readU8, ``SvmState.readU32, ``SvmState.readU64, ``readPubkey, ``SvmState.mem,
        ``memReadU32, ``memReadU64, ``memReadPubkey, ``readByteArray, ``SvmState.readBytes, ``memReadBytes].contains n
      then a[1]? else none
    | none, _ => if e.isApp then some e.appArg! else none
  if let some p := p? then
    let p := p.consumeMData
    if !p.isAppOfArity ``HAdd.hAdd 6 && (← eqRed (← inferType p) (mkConst ``UInt64)) then return some p
  return none
private def tryWithZeroOff (act : TacticM Bool) : TacticM Bool := do
  let saved ← saveState
  try
    let tgt := (← instantiateMVars (← getMainTarget)).consumeMData
    if let some (_, l, r) := tgt.eq? then
      let mut ptrs : Array Expr := #[]
      for side in #[l, r] do
        if let some p ← bareReadPtr? side then if !(← ptrs.anyM (eqRed · p)) then ptrs := ptrs.push p
      if !ptrs.isEmpty then
        let mut g ← getMainGoal
        for p in ptrs do
          let eqPf ← mkEqSymm (mkApp (mkConst ``u64_add_0) p)
          let r ← g.rewrite (← instantiateMVars (← g.getType)) eqPf
          g ← g.replaceTargetEq r.eNew r.eqProof
        replaceMainGoal [g]
        if ← act then return true
  catch _ => pure ()
  restoreState saved
  return false
private partial def runConj (pred : Expr → Bool) (atom : Expr → TacticM Bool) : TacticM Bool := do
  if (← getGoals).isEmpty then return true
  let saved ← saveState
  try
    if pred (← instantiateMVars (← getMainTarget)) then
      let mut go := true
      while go && !(← getGoals).isEmpty do
        go := false
        if let .letE _ ty _ _ _ := (← instantiateMVars (← getMainTarget)).consumeMData then
          if ← isProp ty then replaceMainGoal [(← (← getMainGoal).intro1).2] else evalTactic (← `(tactic| dsimp only))
          go := true
      if (← getGoals).isEmpty then return true
      let tgt := (← instantiateMVars (← getMainTarget)).consumeMData
      if tgt.isAppOfArity ``And 2 then
        evalTactic (← `(tactic| constructor))
        let mut ok := true
        for g in ← getGoals do if ok then
          setGoals [g]
          ok := ← runConj pred atom
        if ok then
          setGoals []
          return true
      else if ← withTransparency .reducible (← getMainGoal).assumptionCore then
        replaceMainGoal []
        return true
      else
        if let some (_, l, r) := tgt.eq? then if ← eqRed l r then return ← closeMainWith (← getMainGoal) (← mkEqRefl l)
        if ← withMainContext (atom tgt) then return true
  catch _ => pure ()
  restoreState saved
  return false
private def decodeCands : Array Name := #[
  ``CpiDecodedInv.progId_eq, ``CpiDecodedInv.metas_eq, ``CpiDecodedInv.ixDataPtr_eq, ``CpiDecodedInv.ixDataLen_eq,
  ``CpiDecodedInv.signersPtr_eq, ``CpiDecodedInv.signersLen_eq, ``CpiDecodedInv.resolved_eq, ``CpiDecodedInv.nodup_keys,
  ``CpiDecodedInv.metasLen_eq, ``CpiDecodedInv.resolved_length, ``CpiDecodedInv.resolved_length_metasLen,
  ``CpiDecodedInv.specs_length, ``CpiDecodedInv.specs_eq_map, ``CpiDecodedInv.resolved_keys_eq,
  ``CpiDecodedInv.resolved_mem_subset, ``CpiDecodedInv.metaAllowsWrite_true, ``CpiDecodedInv.metaAllowsWrite_false,
  ``CpiDecodedInv.specs_nonDup, ``CpiDecodedInv.specs_getElem, ``CpiDecodedInv.ix_readU8, ``CpiDecodedInv.ix_readU32,
  ``CpiDecodedInv.ix_readU64, ``CpiDecodedInv.ix_readPubkey, ``CpiDecodedInv.of_invokeSpec,
  ``CpiInvokeSpec.programPtr, ``CpiInvokeSpec.dataPtr, ``CpiInvokeSpec.dataLen, ``CpiInvokeSpec.metas,
  ``CpiInvokeSpec.infos, ``CpiInvokeSpec.infosEnd, ``CpiInvokeSpec.programKey, ``CpiInvokeSpec.readU8,
  ``CpiInvokeSpec.readU32, ``CpiInvokeSpec.readU64, ``CpiInvokeSpec.readPubkey, ``CpiInvokeSpec.readBytes,
  ``CpiInvokeSpec.metaInfo, ``CpiInvokeSpec.lookup]
private def writebackCands : Array Name := #[
  ``CpiWritebackBundle.valid_input, ``CpiWritebackBundle.writable_slot_data_readByteArray,
  ``wb_writable_data_readByteArray, ``CpiWritebackBundle.ro_slot_data_readByteArray, ``wb_ro_data_readByteArray,
  ``CpiWritebackBundle.writable_slot_data_readPubkey, ``wb_writable_data_readPubkey,
  ``CpiWritebackBundle.writable_slot_data_memReadPubkey, ``wb_writable_data_memReadPubkey,
  ``CpiWritebackBundle.ro_slot_data_readPubkey, ``wb_ro_data_readPubkey,
  ``CpiWritebackBundle.writable_slot_data_readU64, ``wb_writable_data_readU64,
  ``CpiWritebackBundle.writable_slot_data_memReadU64, ``commitCpiCalleeWritable_slot_data_u64,
  ``CpiWritebackBundle.writable_slot_lamports, ``CpiWritebackBundle.writable_slot_lamports_state,
  ``CpiWritebackBundle.ro_slot_data_readU64, ``wb_ro_data_readU64,
  ``CpiWritebackBundle.writable_slot_data_readU32, ``wb_writable_data_readU32,
  ``CpiWritebackBundle.writable_slot_data_memReadU32, ``wb_writable_data_memReadU32,
  ``CpiWritebackBundle.ro_slot_data_readU32, ``wb_ro_data_readU32,
  ``CpiWritebackBundle.writable_slot_data_readU8, ``wb_writable_data_readU8,
  ``CpiWritebackBundle.ro_slot_data_readU8, ``wb_ro_data_readU8,
  ``CpiWritebackBundle.writable_slot_data_byte, ``wb_writable_data_byte,
  ``CpiWritebackBundle.ro_slot_data_byte, ``wb_ro_data_byte,
  ``CpiWritebackBundle.ro_slot_unchanged, ``commitCpiCalleeWritable_ro_slot,
  ``CpiWritebackBundle.outside_slots_unchanged, ``commitCpiCalleeWritable_outside_views,
  ``CpiWritebackBundle.lamports_conserved, ``cpiLamportsSumDedup_eq_of_pointwise,
  ``cpiLamportsSumDedup_eq_of_transfer, ``CpiWritebackBundle.of_decoded]
private def decodeAtom (_tgt : Expr) : TacticM Bool := do
  let saved ← saveState
  try
    evalTactic (← `(tactic| simp -failIfUnchanged only [decodeCpiInvocation] at *))
    if (← getGoals).isEmpty then return true
    if ← withTransparency .reducible (← getMainGoal).assumptionCore then
      replaceMainGoal []
      return true
  catch _ => restoreState saved
  if ← decodeCands.anyM tryApplyTheorem then return true
  if ← tryWithZeroOff (decodeCands.anyM tryApplyTheorem) then return true
  for d in ← getLCtx do if !d.isImplementationDetail then
    let ty := (← instantiateMVars d.type).consumeMData
    let ps := if ty.isAppOf ``CpiDecodedInv then #[``CpiDecodedInv.resolved_length, ``CpiDecodedInv.specs_length]
      else if ty.isAppOf ``CpiInvokeSpec then #[``CpiInvokeSpec.programPtr, ``CpiInvokeSpec.dataPtr,
        ``CpiInvokeSpec.dataLen] else #[]
    for p in ps do try if ← closeGoalWithProof (← mkAppM p #[d.toExpr]) then return true catch _ => pure ()
  return false
private def writebackAtom (_tgt : Expr) : TacticM Bool := do
  if ← writebackCands.anyM tryApplyTheorem then return true
  tryWithZeroOff (writebackCands.anyM tryApplyTheorem)
private def runExported (nm : String) (ns : Array Name) (atom : Expr → TacticM Bool) : TacticM Unit := focus do
  if (← getGoals).isEmpty then return
  let (saved, pred) := (← saveState, isTargetOf ns)
  if pred (← instantiateMVars (← getMainTarget)) then if ← runConj pred atom then return
  restoreState saved
  throwError "{nm}: could not close CPI goal"
/-- Close single or conjunctive CPI-invocation decode / `resolveCpiInfos` / `cpiMetaAllowsWrite` / `ixData` goals. -/
elab "svm_cpi_decode" : tactic => runExported "svm_cpi_decode" decodeConsts decodeAtom
/-- Close single or conjunctive post-`commitCpiCalleeWritable` readback, RO, frame, and lamport-conservation goals. -/
elab "svm_cpi_writeback" : tactic => runExported "svm_cpi_writeback" writebackConsts writebackAtom
end Tactics
/-! ### 4. Self-Contained Synthetic Benchmarks (`< 20k` Heartbeats) & Negative Regression -/
namespace SelfTest
open Lean Elab Tactic in
local elab "check_cpi_dec_budget " name:str tac:tacticSeq : tactic => do
  let t0 ← IO.getNumHeartbeats
  evalTactic tac
  let u := ((← IO.getNumHeartbeats) - t0) / 1000
  if u ≥ 20000 then throwError "{name.getString}: {u} >= 20000" else logInfo m!"{name.getString}: {u} heartbeats"
private theorem bench_cpi_decode_bundle {origMem : UInt64 → UInt8} {inv : CpiInvocation}
    {progId : Pubkey} {m0 m1 : CpiAccountMeta} {ixData : ByteSlice} {signers : Ptr × UInt64}
    {resolved : List CpiAccountInfo} (hDec : CpiDecodedInv origMem inv progId [m0, m1] ixData signers resolved)
    (hPriv : cpiPrivilegesValid origMem inv = true) (hW0 : m0.isWritable = true) (hRO1 : m1.isWritable = false)
    (h0 : 0 < resolved.length) (h1 : 1 < resolved.length)
    (hCallerW0 : (cpiCallerPrivileges inv.callerSlotPrivileges origMem (resolved[0]'h0)).2 = true) :
    memReadPubkey origMem inv.progKeyPtr = progId ∧ resolveCpiInfos origMem inv = some resolved ∧
    resolved.length = 2 ∧ (cpiCalleeAccSpecs origMem inv).length = resolved.length ∧
    cpiMetaAllowsWrite origMem inv (resolved[0]'h0) = true ∧
    cpiMetaAllowsWrite origMem inv (resolved[1]'h1) = false ∧
    memReadU64 origMem (inv.dataPtr + 8) = memReadU64 origMem (ixData.ptr + 8) := by
  check_cpi_dec_budget "Bench 1: CpiDecodedInv conjunctive decode (svm_cpi_decode)" svm_cpi_decode
private theorem bench_cpi_decode_invokeSpec {s u : SvmState} {call : CpiCallArgs}
    {program : AccountView} {ix : ByteSlice} {entries : List MetaEntry} {views : List AccountView}
    (wire : CpiInvokeSpec s u call program ix entries views) (hProg : AccountHeader program)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hLive : s.stackSp.toNat ≤ ix.ptr.toNat)
    (hNW : ix.ptr.toNat + ix.len.toNat ≤ 2 ^ 64) (hLen : 40 ≤ ix.len.toNat) : let inv := call.inv u
    memReadPubkey u.mem inv.progKeyPtr = accKey s program ∧ inv.dataPtr = ix.ptr ∧ inv.dataLen = ix.len ∧
    memReadU32 u.mem (inv.dataPtr + 0) = s.readU32 (ix.ptr + 0) ∧
    memReadU64 u.mem (inv.dataPtr + 8) = s.readU64 (ix.ptr + 8) := by
  check_cpi_dec_budget "Bench 2: CpiInvokeSpec + ixData readback under let (svm_cpi_decode)" svm_cpi_decode
private theorem bench_cpi_writeback_bundle {calleeProgId : Pubkey} {origMem : UInt64 → UInt8}
    {inv : CpiInvocation} {resolved : List CpiAccountInfo} {views : List AccountView}
    {cs0 cs' sPre sPost : SvmState} {i j : Nat} {x : UInt64}
    (wb : CpiWritebackBundle calleeProgId origMem inv resolved views cs0 cs')
    (hPost : sPost.mem = commitCpiCalleeWritable origMem inv cs') (hPre : sPre.mem = origMem)
    (hi : i < resolved.length) (hWi : cpiMetaAllowsWrite origMem inv (resolved[i]'hi) = true)
    (hLenI : 64 ≤ (resolved[i]'hi).dataLen.toNat) (hj : j < resolved.length)
    (hROj : cpiMetaAllowsWrite origMem inv (resolved[j]'hj) = false) (hLenJ : 32 ≤ (resolved[j]'hj).dataLen.toNat)
    (hxOut : ∀ (k : Nat) (hk : k < resolved.length),
      (x.toNat < (views[k]'(wb.geom.lenEq ▸ hk)).toNat ∨
        (views[k]'(wb.geom.lenEq ▸ hk)).toNat + 88 + (resolved[k]'hk).dataLen.toNat ≤ x.toNat) ∧
      (x.toNat < (resolved[k]'hk).infoPtr.toNat + 16 ∨ (resolved[k]'hk).infoPtr.toNat + 24 ≤ x.toNat))
    (hLam : ∀ info ∈ inv.infos, cpiMetaAllowsWrite origMem inv info = true →
      memReadU64 (commitCpiCalleeWritable origMem inv cs') info.lamportsPtr = memReadU64 origMem info.lamportsPtr) :
    let slotI := accPtr ACC_MEM_LO (cpiCalleeAccSpecs origMem inv) i
    let prop := commitCpiCalleeWritable origMem inv cs'
    ValidSerializedInput cs0 ACC_MEM_LO (cpiCalleeAccSpecs origMem inv) inv.dataLen ∧
    sPost.readU8 ((resolved[i]'hi).dataPtr + 0) = cs'.readU8 (AccountView.dataPtr slotI + 0) ∧
    sPost.readU32 ((resolved[i]'hi).dataPtr + 4) = cs'.readU32 (AccountView.dataPtr slotI + 4) ∧
    sPost.readU64 ((resolved[i]'hi).dataPtr + 8) = cs'.readU64 (AccountView.dataPtr slotI + 8) ∧
    readPubkey sPost ((resolved[i]'hi).dataPtr + 16) = readPubkey cs' (AccountView.dataPtr slotI + 16) ∧
    readByteArray sPost ((resolved[i]'hi).dataPtr + 8) 32 = readByteArray cs' (AccountView.dataPtr slotI + 8) 32 ∧
    sPost.readU64 ((resolved[j]'hj).dataPtr + 8) = sPre.readU64 ((resolved[j]'hj).dataPtr + 8) ∧
    prop x = origMem x ∧
    cpiLamportsSumDedup origMem prop inv prop inv.infos = cpiLamportsSumDedup origMem prop inv origMem inv.infos := by
  check_cpi_dec_budget "Bench 3: Full CpiWritebackBundle (svm_cpi_writeback)" svm_cpi_writeback
private theorem bench_cpi_writeback_raw_geom {origMem : UInt64 → UInt8} {inv : CpiInvocation}
    {resolved : List CpiAccountInfo} {views : List AccountView} {cs' sPost : SvmState} {i : Nat}
    (hRes : resolveCpiInfos origMem inv = some resolved) (hNd : (resolved.map (cpiInfoKey origMem)).Nodup)
    (geom : CpiSlotsGeom resolved views) (hPost : sPost.mem = commitCpiCalleeWritable origMem inv cs')
    (hi : i < resolved.length) (hW : cpiMetaAllowsWrite origMem inv (resolved[i]'hi) = true)
    (hLen : 32 ≤ (resolved[i]'hi).dataLen.toNat) : let slot := accPtr ACC_MEM_LO (cpiCalleeAccSpecs origMem inv) i
    memReadU64 (commitCpiCalleeWritable origMem inv cs') ((resolved[i]'hi).dataPtr + 8) =
      cs'.readU64 (AccountView.dataPtr slot + 8) ∧
    readByteArray sPost ((resolved[i]'hi).dataPtr + 0) 16 = readByteArray cs' (AccountView.dataPtr slot + 0) 16 := by
  check_cpi_dec_budget "Bench 4: Raw CpiSlotsGeom writeback (svm_cpi_writeback)" svm_cpi_writeback
example (s1 s2 : String) (hEq : s1 = s2) : s1 = s2 ∧ True := by
  fail_if_success (have _ : True := by svm_cpi_decode)
  fail_if_success (have _ : True := by svm_cpi_writeback)
  fail_if_success (have _ : s1 = s2 := by svm_cpi_decode)
  fail_if_success (have _ : s1 = s2 := by svm_cpi_writeback)
  exact ⟨hEq, trivial⟩
end SelfTest
end LeanSVM.Verify.CpiDecodeTactic
open Lean Elab Command in
#eval liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CpiDecodeTactic.")
