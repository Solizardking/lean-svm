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
theorem resolved_mem_subset : ∀ info ∈ resolved, info ∈ inv.infos := resolveCpiInfos_mem_subset h.resolved_eq
theorem metaAllowsWrite_true (hPriv : cpiPrivilegesValid origMem inv = true) {i : Nat} (hi : i < resolved.length)
    (hW : (metas[i]'(h.resolved_length ▸ hi)).isWritable = true) :
    cpiMetaAllowsWrite origMem inv (resolved[i]'hi) = true := by
  have hm : i < (decodeCpiMetas origMem inv.metasPtr inv.metasLen.toNat).length :=
    h.metas_eq.symm ▸ (h.resolved_length ▸ hi)
  obtain ⟨info, hInfo, hSpec⟩ := resolveMeta hPriv (show (decodeCpiMetas origMem inv.metasPtr inv.metasLen.toNat)[i]? =
    some (metas[i]'(h.resolved_length ▸ hi)) by rw [h.metas_eq, List.getElem?_eq_getElem])
  have hEqInfo : some info = some (resolved[i]'hi) := by
    rw [← hInfo, cpiMetaInfo, List.getElem?_eq_getElem hm]
    exact resolveCpiInfos_getElem h.resolved_eq hm hi
  exact Option.some.inj hEqInfo ▸ hSpec.writeAllowed hW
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
private abbrev rawCalSlot (origMem : UInt64 → UInt8) (inv : CpiInvocation) (i : Nat) : Ptr :=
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
variable (hPost : sPost.mem = commitCpiCalleeWritable origMem inv cs')
include hPost
theorem wb_writable_data_readU8 (hFit : off.toNat < (resolved[i]'hi).dataLen.toNat) :
    sPost.readU8 ((resolved[i]'hi).dataPtr + off) = cs'.readU8 (rawCalSlot origMem inv i + off) :=
  show sPost.mem _ = cs'.mem _ from hPost ▸ wb_writable_data_byte hRes hNd geom hi hW hFit
theorem wb_writable_data_readU32 (hFit : off.toNat + 4 ≤ (resolved[i]'hi).dataLen.toNat) :
    sPost.readU32 ((resolved[i]'hi).dataPtr + off) = cs'.readU32 (rawCalSlot origMem inv i + off) := by
  rw [← memReadU32_eq_readU32, ← memReadU32_eq_readU32, hPost]
  exact memReadU32_eq_of_4bytes_ptrs fun _ hk => wb_writable_step hRes hNd geom hi hW (by omega)
theorem wb_writable_data_readU64 (hFit : off.toNat + 8 ≤ (resolved[i]'hi).dataLen.toNat) :
    sPost.readU64 ((resolved[i]'hi).dataPtr + off) = cs'.readU64 (rawCalSlot origMem inv i + off) := by
  rw [← memReadU64_eq_readU64, hPost]
  exact commitCpiCalleeWritable_slot_data_u64 hRes hNd geom hi hW hFit
theorem wb_writable_data_readPubkey (hFit : off.toNat + 32 ≤ (resolved[i]'hi).dataLen.toNat) :
    readPubkey sPost ((resolved[i]'hi).dataPtr + off) = readPubkey cs' (rawCalSlot origMem inv i + off) := by
  have hW8 (d : UInt64) (hd : d.toNat + 8 ≤ 32) : sPost.readU64 ((resolved[i]'hi).dataPtr + off + d) =
      cs'.readU64 (rawCalSlot origMem inv i + off + d) := by
    have hD := u64_add_toNat_noWrap (a := off) (b := d) (by have := (resolved[i]'hi).dataLen.toNat_lt
                                                            omega)
    rw [u64_add_assoc, u64_add_assoc]
    exact wb_writable_data_readU64 hRes hNd geom hi hW hPost (by omega)
  unfold readPubkey
  have h0 := hW8 0 (by decide)
  rw [u64_add_0, u64_add_0] at h0
  rw [h0, hW8 8 (by decide), hW8 16 (by decide), hW8 24 (by decide)]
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
theorem wb_ro_data_readU64 (hFit : off.toNat + 8 ≤ (resolved[i]'hi).dataLen.toNat) :
    sPost.readU64 ((resolved[i]'hi).dataPtr + off) = sPre.readU64 ((resolved[i]'hi).dataPtr + off) := by
  rw [← memReadU64_eq_readU64, ← memReadU64_eq_readU64, hPost, hPre]
  exact memReadU64_eq_of_8bytes fun _ hk => wb_ro_step hRes hNd geom hi hRO (by omega)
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
theorem ro_slot_unchanged (hi : i < resolved.length) (hRO : cpiMetaAllowsWrite origMem inv (resolved[i]'hi) = false)
    (hx : x.toNat < (views[i]'(wb.geom.lenEq ▸ hi)).toNat + 88 + (resolved[i]'hi).dataLen.toNat ∧
      (views[i]'(wb.geom.lenEq ▸ hi)).toNat ≤ x.toNat) : commitCpiCalleeWritable origMem inv cs' x = origMem x :=
  commitCpiCalleeWritable_ro_slot wb.resolved_eq wb.nodup_keys wb.geom hi hRO x hx
theorem ro_slot_data_readU64 (hPost : sPost.mem = commitCpiCalleeWritable origMem inv cs') (hPre : sPre.mem = origMem)
    (hi : i < resolved.length) (hRO : cpiMetaAllowsWrite origMem inv (resolved[i]'hi) = false)
    (hFit : off.toNat + 8 ≤ (resolved[i]'hi).dataLen.toNat) :
    sPost.readU64 ((resolved[i]'hi).dataPtr + off) = sPre.readU64 ((resolved[i]'hi).dataPtr + off) :=
  wb_ro_data_readU64 wb.resolved_eq wb.nodup_keys wb.geom hi hRO hPost hPre hFit
section WritableBundle
variable (hPost : sPost.mem = commitCpiCalleeWritable origMem inv cs') (hi : i < resolved.length)
  (hW : cpiMetaAllowsWrite origMem inv (resolved[i]'hi) = true)
include hPost hi hW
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
private partial def stripMetaLets : Expr → Expr
  | .mdata _ e => stripMetaLets e | .letE _ _ v b _ => stripMetaLets (b.instantiate1 v) | e => e
private partial def isConjOf (p : Expr → Bool) (e : Expr) : Bool :=
  let e := stripMetaLets e
  if e.isAppOfArity ``And 2 then isConjOf p e.appFn!.appArg! && isConjOf p e.appArg! else p e
private def eqRed (a b : Expr) : MetaM Bool :=
  if a == b then pure true else withTransparency .reducible (isDefEq a b)
private def isValidAtom (ns : Array Name) (e : Expr) : Bool :=
  let e := stripMetaLets e
  (match e.eq? with | some (ty, _, _) => !ty.consumeMData.isConstOf ``String | none => !e.isConstOf ``True) &&
  (e.find? fun t => (t.getAppFn.constName?).any ns.contains).isSome
private def decodeConsts : Array Name := #[
  ``decodeCpiInvocation, ``decodeCpiMetas, ``decodeCpiInfos, ``resolveCpiInfos, ``resolveCpiInfo,
  ``cpiMetaAllowsWrite, ``cpiCalleeAccSpecs, ``cpiCalleeAccSpecsOf, ``cpiCalleeAccSpec, ``CpiInvocation,
  ``CpiAccountInfo, ``CpiAccountMeta, ``CpiInvocation.progKeyPtr, ``CpiInvocation.metasPtr, ``CpiInvocation.metasLen,
  ``CpiInvocation.dataPtr, ``CpiInvocation.dataLen, ``CpiInvocation.infos, ``CpiInvocation.seedsPtr,
  ``CpiInvocation.seedsLen, ``CpiCallArgs.inv, ``cpiMetaInfo, ``cpiInfoKey, ``cpiMetaKey, ``CpiDecodedInv,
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
private def tryApplyTheorem (nm : Name) : TacticM Bool := do
  let saved ← saveState
  try
    let gs ← withTransparency .reducible ((← getMainGoal).apply (← mkConstWithFreshMVarLevels nm))
    for g in gs do if !(← g.isAssigned) then
      try if ← g.withContext (isProp (← g.getType)) then
        let _ ← withTransparency .reducible g.assumptionCore catch _ => pure ()
    let mut ok := true
    for g in gs do if ok && !(← g.isAssigned) then ok := ← closeSideGoal g
    if ok then
      replaceMainGoal []
      return true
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
  ``wb_writable_data_readByteArray, ``wb_ro_data_readByteArray, ``CpiWritebackBundle.writable_slot_data_readPubkey,
  ``wb_writable_data_readPubkey, ``CpiWritebackBundle.writable_slot_data_readU64, ``wb_writable_data_readU64,
  ``commitCpiCalleeWritable_slot_data_u64, ``CpiWritebackBundle.ro_slot_data_readU64, ``wb_ro_data_readU64,
  ``CpiWritebackBundle.writable_slot_data_readU32, ``wb_writable_data_readU32,
  ``CpiWritebackBundle.writable_slot_data_readU8, ``wb_writable_data_readU8, ``wb_writable_data_byte,
  ``CpiWritebackBundle.ro_slot_unchanged, ``commitCpiCalleeWritable_ro_slot, ``wb_ro_data_byte,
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
  for d in ← getLCtx do if !d.isImplementationDetail then
    let ty := (← instantiateMVars d.type).consumeMData
    let ps := if ty.isAppOf ``CpiDecodedInv then #[``CpiDecodedInv.resolved_length, ``CpiDecodedInv.specs_length]
      else if ty.isAppOf ``CpiInvokeSpec then #[``CpiInvokeSpec.programPtr, ``CpiInvokeSpec.dataPtr,
        ``CpiInvokeSpec.dataLen] else #[]
    for p in ps do try if ← closeGoalWithProof (← mkAppM p #[d.toExpr]) then return true catch _ => pure ()
  return false
private def runExported (nm : String) (ns : Array Name) (atom : Expr → TacticM Bool) : TacticM Unit := focus do
  if (← getGoals).isEmpty then return
  let (saved, pred) := (← saveState, isConjOf (isValidAtom ns))
  if pred (← instantiateMVars (← getMainTarget)) then if ← runConj pred atom then return
  restoreState saved
  throwError "{nm}: could not close CPI goal"
/-- Close single or conjunctive CPI-invocation decode / `resolveCpiInfos` / `cpiMetaAllowsWrite` / `ixData` goals. -/
elab "svm_cpi_decode" : tactic => runExported "svm_cpi_decode" decodeConsts decodeAtom
/-- Close single or conjunctive post-`commitCpiCalleeWritable` readback, RO, frame, and lamport-conservation goals. -/
elab "svm_cpi_writeback" : tactic =>
  runExported "svm_cpi_writeback" writebackConsts fun _ => writebackCands.anyM tryApplyTheorem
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
    (h0 : 0 < resolved.length) (h1 : 1 < resolved.length) :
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
