/- LeanSVM.Verify.ByteArrayReadbackTactic: Tier-2 `ByteArray` / `readByteArray` / `SlotReadback`
   field-readback & memory-frame lemmas + pure `TacticM` tactics (`svm_bytes_read`, `svm_bytes_frame`). -/
import LeanSVM.Verify.AccountFrameAuto
import LeanSVM.Verify.TxBuilderAuto
import LeanSVM.Verify.Hygiene
set_option autoImplicit false
namespace LeanSVM.Verify.ByteArrayReadbackTactic
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.AccountFrameAuto
open LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.TxBuilderAuto

/-! ### 1. Generic `ByteArray` ↔ `SvmState` Readback Lemmas -/
section ReadbackLemmas
variable {ba : ByteArray} {s : SvmState} {p : Ptr} {sz off : Nat}

private theorem u64_add_ofNat_zero (p : Ptr) : p + UInt64.ofNat 0 = p := u64_add_0 p
private theorem ptr_step (p : Ptr) (off : Nat) (c : UInt64) {w : Nat}
    (hc : c.toNat < w) (hNW : p.toNat + off + w ≤ 2 ^ 64) :
    p + UInt64.ofNat off + c = p + UInt64.ofNat (off + c.toNat) := by
  apply UInt64.toNat_inj.mp
  have h1 := u64_add_ofNat_toNat_noWrap (a := p) (k := off) (by omega)
  have h2 := u64_add_toNat_noWrap (a := p + UInt64.ofNat off) (b := c) (by omega)
  have h3 := u64_add_ofNat_toNat_noWrap (a := p) (k := off + c.toNat) (by omega)
  omega
theorem byteArray_size_of_readByteArray (h : ba = readByteArray s p sz) : ba.size = sz :=
  h ▸ readByteArray_size s p sz
theorem byteArrayRead_of_readByteArray (h : ba = readByteArray s p sz) (hFit : off < sz) :
    byteArrayRead ba off = s.mem (p + UInt64.ofNat off) := h ▸ byteArrayRead_readByteArray s p sz off hFit
theorem byteArrayReadU8_of_readByteArray (h : ba = readByteArray s p sz) (hFit : off < sz) :
    byteArrayReadU8 ba off = s.readU8 (p + UInt64.ofNat off) := byteArrayRead_of_readByteArray h hFit
theorem byteArrayReadU16_of_readByteArray (h : ba = readByteArray s p sz) (hFit : off + 2 ≤ sz)
    (hNW : p.toNat + off + 2 ≤ 2 ^ 64) : byteArrayReadU16 ba off = s.readU16 (p + UInt64.ofNat off) := by
  subst h
  unfold byteArrayReadU16 SvmState.readU16
  rw [byteArrayRead_readByteArray s p sz off (by omega),
      byteArrayRead_readByteArray s p sz (off + 1) (by omega), ptr_step p off 1 (by decide) hNW]
  rfl
theorem byteArrayReadU32_of_readByteArray (h : ba = readByteArray s p sz) (hFit : off + 4 ≤ sz)
    (hNW : p.toNat + off + 4 ≤ 2 ^ 64) : byteArrayReadU32 ba off = s.readU32 (p + UInt64.ofNat off) := by
  subst h
  unfold byteArrayReadU32 SvmState.readU32
  rw [byteArrayRead_readByteArray s p sz off (by omega),
      byteArrayRead_readByteArray s p sz (off + 1) (by omega),
      byteArrayRead_readByteArray s p sz (off + 2) (by omega),
      byteArrayRead_readByteArray s p sz (off + 3) (by omega),
      ptr_step p off 1 (by decide) hNW, ptr_step p off 2 (by decide) hNW, ptr_step p off 3 (by decide) hNW]
  rfl
theorem byteArrayReadU64_of_readByteArray (h : ba = readByteArray s p sz) (hFit : off + 8 ≤ sz)
    (hNW : p.toNat + off + 8 ≤ 2 ^ 64) : byteArrayReadU64 ba off = s.readU64 (p + UInt64.ofNat off) :=
  h ▸ byteArrayReadU64_readByteArray s p sz off hFit hNW
theorem byteArrayReadPubkey_of_readByteArray (h : ba = readByteArray s p sz) (hFit : off + 32 ≤ sz)
    (hNW : p.toNat + off + 32 ≤ 2 ^ 64) : byteArrayReadPubkey ba off = readPubkey s (p + UInt64.ofNat off) := by
  subst h
  unfold byteArrayReadPubkey readPubkey
  rw [byteArrayReadU64_readByteArray s p sz off (by omega) (by omega),
      byteArrayReadU64_readByteArray s p sz (off + 8) (by omega) (by omega),
      byteArrayReadU64_readByteArray s p sz (off + 16) (by omega) (by omega),
      byteArrayReadU64_readByteArray s p sz (off + 24) (by omega) (by omega),
      ptr_step p off 8 (by decide) hNW, ptr_step p off 16 (by decide) hNW, ptr_step p off 24 (by decide) hNW]
  rfl
end ReadbackLemmas
/-! ### 2. Pointwise `ByteArray` Agreement Lemmas -/
section PointwiseLemmas
variable {ba1 ba2 : ByteArray} {sz off : Nat}
theorem byteArrayRead_eq_getBang (ba : ByteArray) (i : Nat) : byteArrayRead ba i = ba.get! i := by
  unfold byteArrayRead ByteArray.get!
  change (if h : i < ba.data.size then ba.data[i] else 0) = ba.data[i]!
  rw [Array.getElem!_eq_getD, Array.getD]
  split
  · rfl
  · rfl
theorem byteArrayRead_eq_of_pointwise (h : ∀ i, i < sz → byteArrayRead ba1 i = byteArrayRead ba2 i) (hFit : off < sz) :
    byteArrayRead ba1 off = byteArrayRead ba2 off := h off hFit
theorem byteArrayReadU8_eq_of_pointwise (h : ∀ i, i < sz → byteArrayRead ba1 i = byteArrayRead ba2 i)
    (hFit : off < sz) : byteArrayReadU8 ba1 off = byteArrayReadU8 ba2 off := h off hFit
theorem byteArrayReadU16_eq_of_pointwise (h : ∀ i, i < sz → byteArrayRead ba1 i = byteArrayRead ba2 i)
    (hFit : off + 2 ≤ sz) : byteArrayReadU16 ba1 off = byteArrayReadU16 ba2 off :=
  byteArrayReadU16_eq_of_bytes fun i hi => h (off + i) (by omega)
theorem byteArrayReadU32_eq_of_pointwise (h : ∀ i, i < sz → byteArrayRead ba1 i = byteArrayRead ba2 i)
    (hFit : off + 4 ≤ sz) : byteArrayReadU32 ba1 off = byteArrayReadU32 ba2 off :=
  byteArrayReadU32_eq_of_bytes fun i hi => h (off + i) (by omega)
theorem byteArrayReadU64_eq_of_pointwise (h : ∀ i, i < sz → byteArrayRead ba1 i = byteArrayRead ba2 i)
    (hFit : off + 8 ≤ sz) : byteArrayReadU64 ba1 off = byteArrayReadU64 ba2 off :=
  byteArrayReadU64_eq_of_bytes fun i hi => h (off + i) (by omega)
theorem byteArrayReadPubkey_eq_of_pointwise (h : ∀ i, i < sz → byteArrayRead ba1 i = byteArrayRead ba2 i)
    (hFit : off + 32 ≤ sz) : byteArrayReadPubkey ba1 off = byteArrayReadPubkey ba2 off :=
  byteArrayReadPubkey_eq_of_bytes fun i hi => h (off + i) (by omega)
theorem byteArrayRead_eq_of_getBang_eq (h : ∀ i, i < sz → ba1.get! i = ba2.get! i) (hFit : off < sz) :
    byteArrayRead ba1 off = byteArrayRead ba2 off := by
  rw [byteArrayRead_eq_getBang, byteArrayRead_eq_getBang]
  exact h off hFit
theorem byteArrayReadU8_eq_of_getBang_eq (h : ∀ i, i < sz → ba1.get! i = ba2.get! i) (hFit : off < sz) :
    byteArrayReadU8 ba1 off = byteArrayReadU8 ba2 off := byteArrayRead_eq_of_getBang_eq h hFit
theorem byteArrayReadU16_eq_of_getBang_eq (h : ∀ i, i < sz → ba1.get! i = ba2.get! i) (hFit : off + 2 ≤ sz) :
    byteArrayReadU16 ba1 off = byteArrayReadU16 ba2 off :=
  byteArrayReadU16_eq_of_pointwise (fun _ hi => byteArrayRead_eq_of_getBang_eq h hi) hFit
theorem byteArrayReadU32_eq_of_getBang_eq (h : ∀ i, i < sz → ba1.get! i = ba2.get! i) (hFit : off + 4 ≤ sz) :
    byteArrayReadU32 ba1 off = byteArrayReadU32 ba2 off :=
  byteArrayReadU32_eq_of_pointwise (fun _ hi => byteArrayRead_eq_of_getBang_eq h hi) hFit
theorem byteArrayReadU64_eq_of_getBang_eq (h : ∀ i, i < sz → ba1.get! i = ba2.get! i) (hFit : off + 8 ≤ sz) :
    byteArrayReadU64 ba1 off = byteArrayReadU64 ba2 off :=
  byteArrayReadU64_eq_of_pointwise (fun _ hi => byteArrayRead_eq_of_getBang_eq h hi) hFit
theorem byteArrayReadPubkey_eq_of_getBang_eq (h : ∀ i, i < sz → ba1.get! i = ba2.get! i) (hFit : off + 32 ≤ sz) :
    byteArrayReadPubkey ba1 off = byteArrayReadPubkey ba2 off :=
  byteArrayReadPubkey_eq_of_pointwise (fun _ hi => byteArrayRead_eq_of_getBang_eq h hi) hFit
end PointwiseLemmas

/-! ### 3. `readByteArray` Memory Congruence & Framing Lemmas -/
section FrameLemmas
variable {s1 s2 : SvmState} {p q qLen : Ptr} {sz : Nat} {W : Ptr → Prop}
theorem readByteArray_congr_mem
    (h : ∀ i : Nat, i < sz → s1.mem (p + UInt64.ofNat i) = s2.mem (p + UInt64.ofNat i)) :
    readByteArray s1 p sz = readByteArray s2 p sz := by
  apply byteArray_ext_of_read_eq (by rw [readByteArray_size, readByteArray_size])
  intro i hi
  rw [readByteArray_size] at hi
  rw [byteArrayRead_readByteArray s1 p sz i hi, byteArrayRead_readByteArray s2 p sz i hi]
  exact h i hi
theorem readByteArray_congr_state_eq (h : s1 = s2) : readByteArray s1 p sz = readByteArray s2 p sz := h ▸ rfl
theorem readByteArray_congr_mem_eq (h : s1.mem = s2.mem) : readByteArray s1 p sz = readByteArray s2 p sz :=
  readByteArray_congr_mem fun i _ => congrFun h (p + UInt64.ofNat i)
theorem readByteArray_congr_memEqRange {len : UInt64} (hLen : sz ≤ len.toNat) (hNW : p.toNat + sz ≤ 2 ^ 64)
    (hM : memEqRange s1.mem s2.mem p len) : readByteArray s1 p sz = readByteArray s2 p sz :=
  readByteArray_congr_mem fun i hi =>
    have hA := u64_add_ofNat_toNat_noWrap (a := p) (k := i) (by omega)
    hM (p + UInt64.ofNat i) ⟨by omega, by omega⟩
theorem readByteArray_congr_memEqOutside (hNW : p.toNat + sz ≤ 2 ^ 64) (hM : memEqOutside s2.mem s1.mem W)
    (hDisj : ∀ x : Ptr, inSpanNat p sz x → ¬ W x) : readByteArray s2 p sz = readByteArray s1 p sz :=
  readByteArray_congr_mem fun i hi =>
    have hA := u64_add_ofNat_toNat_noWrap (a := p) (k := i) (by omega)
    hM (p + UInt64.ofNat i) (hDisj _ ⟨by omega, by omega⟩)
theorem readByteArray_congr_memStackOr (hLo : STACK_MEM_HI.toNat ≤ p.toNat) (hNW : p.toNat + sz ≤ 2 ^ 64)
    (hM : MemStackOr s1 s2 W) (hDisj : ∀ x : Ptr, inSpanNat p sz x → ¬ W x) :
    readByteArray s2 p sz = readByteArray s1 p sz :=
  readByteArray_congr_memEqOutside hNW hM fun x hx hS =>
    hS.elim (fun hLt => Nat.not_lt_of_ge (Nat.le_trans hLo hx.1) hLt) (hDisj x hx)
theorem readByteArray_congr_memStackOr_disj (hLo : STACK_MEM_HI.toNat ≤ p.toNat) (hNW : p.toNat + sz ≤ 2 ^ 64)
    (hM : MemStackOr s1 s2 (inSpan q qLen)) (hDisj : p.toNat + sz ≤ q.toNat ∨ q.toNat + qLen.toNat ≤ p.toNat) :
    readByteArray s2 p sz = readByteArray s1 p sz :=
  readByteArray_congr_memStackOr hLo hNW hM fun _ hx hq => by
    unfold inSpanNat at hx
    unfold inSpan at hq
    omega
theorem readByteArray_congr_memBelowBoundOr {b : Nat} (hB : b ≤ p.toNat) (hNW : p.toNat + sz ≤ 2 ^ 64)
    (hM : MemBelowBoundOr b s1 s2 W) (hDisj : ∀ x : Ptr, inSpanNat p sz x → ¬ W x) :
    readByteArray s2 p sz = readByteArray s1 p sz :=
  readByteArray_congr_memEqOutside hNW hM fun x hx hS =>
    hS.elim (fun hLt => Nat.not_lt_of_ge (Nat.le_trans hB hx.1) hLt) (hDisj x hx)
theorem readByteArray_congr_memBelowSpOr (hSp : s1.stackSp.toNat ≤ p.toNat) (hNW : p.toNat + sz ≤ 2 ^ 64)
    (hM : MemBelowSpOr s1 s2 W) (hDisj : ∀ x : Ptr, inSpanNat p sz x → ¬ W x) :
    readByteArray s2 p sz = readByteArray s1 p sz := readByteArray_congr_memBelowBoundOr hSp hNW hM hDisj
theorem readByteArray_congr_stepFrame {k : Nat} (hSp : s1.stackSp.toNat ≤ p.toNat) (hNW : p.toNat + sz ≤ 2 ^ 64)
    (hF : StepFrame W k s1 s2) (hDisj : ∀ x : Ptr, inSpanNat p sz x → ¬ W x) :
    readByteArray s2 p sz = readByteArray s1 p sz := readByteArray_congr_memBelowSpOr hSp hNW hF.mem hDisj
end FrameLemmas
/-! ### 4. `TxCommitFrame.SlotReadback` / `commitTx` Convenience Bridges -/
section SlotReadbackBridges
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
  {progId : Pubkey} {n : Nat} {b : TxSlotBundle c metas signers ix progId n} {sPost : SvmState}
  {i : Fin n} {off : Nat}
private theorem slot_nw (h : SlotReadback b sPost i) {w : Nat} (hFit : off + w ≤ (b.acct i).data.size) :
    (b.dataPtr i.val).toNat + off + w ≤ 2 ^ 64 :=
  Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.add_assoc _ _ _ ▸ Nat.add_le_add_left hFit _) h.span_valid.2)
theorem slotReadback_size (h : SlotReadback b sPost i) :
    ((commitTx c metas signers sPost).acctOrEmpty (b.key i)).data.size = (b.acct i).data.size := h.data_size_eq
theorem slotReadback_read (h : SlotReadback b sPost i) (hFit : off < (b.acct i).data.size) :
    byteArrayRead ((commitTx c metas signers sPost).acctOrEmpty (b.key i)).data off =
      sPost.mem (b.dataPtr i.val + UInt64.ofNat off) := byteArrayRead_of_readByteArray h.data_eq hFit
theorem slotReadback_readU8 (h : SlotReadback b sPost i) (hFit : off < (b.acct i).data.size) :
    byteArrayReadU8 ((commitTx c metas signers sPost).acctOrEmpty (b.key i)).data off =
      sPost.readU8 (b.dataPtr i.val + UInt64.ofNat off) := byteArrayReadU8_of_readByteArray h.data_eq hFit
theorem slotReadback_readU16 (h : SlotReadback b sPost i) (hFit : off + 2 ≤ (b.acct i).data.size) :
    byteArrayReadU16 ((commitTx c metas signers sPost).acctOrEmpty (b.key i)).data off =
      sPost.readU16 (b.dataPtr i.val + UInt64.ofNat off) :=
  byteArrayReadU16_of_readByteArray h.data_eq hFit (slot_nw h hFit)
theorem slotReadback_readU32 (h : SlotReadback b sPost i) (hFit : off + 4 ≤ (b.acct i).data.size) :
    byteArrayReadU32 ((commitTx c metas signers sPost).acctOrEmpty (b.key i)).data off =
      sPost.readU32 (b.dataPtr i.val + UInt64.ofNat off) :=
  byteArrayReadU32_of_readByteArray h.data_eq hFit (slot_nw h hFit)
theorem slotReadback_readU64 (h : SlotReadback b sPost i) (hFit : off + 8 ≤ (b.acct i).data.size) :
    byteArrayReadU64 ((commitTx c metas signers sPost).acctOrEmpty (b.key i)).data off =
      sPost.readU64 (b.dataPtr i.val + UInt64.ofNat off) :=
  byteArrayReadU64_of_readByteArray h.data_eq hFit (slot_nw h hFit)
theorem slotReadback_readPubkey (h : SlotReadback b sPost i) (hFit : off + 32 ≤ (b.acct i).data.size) :
    byteArrayReadPubkey ((commitTx c metas signers sPost).acctOrEmpty (b.key i)).data off =
      readPubkey sPost (b.dataPtr i.val + UInt64.ofNat off) :=
  byteArrayReadPubkey_of_readByteArray h.data_eq hFit (slot_nw h hFit)
end SlotReadbackBridges
/-! ### 5. Pure `TacticM` Exported Tactics `svm_bytes_read` and `svm_bytes_frame` -/
section Tactics
open Lean Elab Tactic Meta
private partial def stripMetaLets : Expr → Expr
  | .mdata _ e => stripMetaLets e
  | .letE _ _ v b _ => stripMetaLets (b.instantiate1 v)
  | e => e
private partial def isConjOf (p : Expr → Bool) (e : Expr) : Bool :=
  let e := stripMetaLets e
  if e.isAppOfArity ``And 2 then isConjOf p e.appFn!.appArg! && isConjOf p e.appArg! else p e
private def eqRed (a b : Expr) : MetaM Bool :=
  if a == b then pure true else withTransparency .reducible (isDefEq a b)
private def isBytesAtom (e : Expr) : Bool :=
  match e.consumeMData.eq? with
  | some (ty, l, r) =>
    #[``ByteArray, ``UInt8, ``UInt16, ``UInt32, ``UInt64, ``Pubkey, ``Nat].any ty.consumeMData.isConstOf &&
    ([l, r].any fun s => (s.consumeMData.getAppFn.constName?).any fun n =>
      #[``byteArrayRead, ``byteArrayReadU8, ``byteArrayReadU16, ``byteArrayReadU32,
        ``byteArrayReadU64, ``byteArrayReadPubkey, ``readByteArray, ``ByteArray.size].contains n)
  | none => false
private def isBytesTarget : Expr → Bool := isConjOf isBytesAtom
private def closeSideGoal (g : MVarId) : TacticM Bool := do
  if ← withTransparency .reducible g.assumptionCore then return true
  let (orig, saved) := (← getGoals, ← saveState)
  try
    let mut cur := g
    while (← instantiateMVars (← cur.getType)).consumeMData.isForall ||
          (← instantiateMVars (← cur.getType)).consumeMData.isAppOfArity ``Not 1 do
      cur := (← cur.intro1).2
    setGoals [cur]
    try evalTactic (← `(tactic| first | rfl | assumption | decide | omega)) catch _ => pure ()
    if !(← getGoals).isEmpty then
      evalTactic (← `(tactic| simp -failIfUnchanged only [inSpanNat, inSpan, spansDisjoint, SpanValid,
        STACK_MEM_HI, ACC_MEM_LO, readByteArray_size, SlotReadback.data_size_eq, UInt64.toNat_ofNat'] at *))
    if !(← getGoals).isEmpty then
      evalTactic (← `(tactic| first | rfl | assumption | decide | omega))
    if (← getGoals).isEmpty then
      setGoals orig
      return true
  catch _ => pure ()
  restoreState saved
  return false
private def closeMainWith (pf : Expr) : TacticM Bool := do
  (← getMainGoal).assign pf
  replaceMainGoal []
  return true
private def closeEqWithProof (pf : Expr) : TacticM Bool := do
  let saved ← saveState
  try
    let (g, pfS, tgt) := (← getMainGoal, ← mkEqSymm pf, ← instantiateMVars (← getMainTarget))
    for p in #[pf, pfS] do
      if ← withTransparency .instances (isDefEq (← instantiateMVars (← inferType p)) tgt) then
        return ← closeMainWith p
    let (_, g1) ← g.note `hBytesPf pf
    replaceMainGoal [(← g1.note `hBytesPfSymm pfS).2]
    evalTactic (← `(tactic| simp -failIfUnchanged only [u64_add_ofNat_zero, u64_add_0, UInt64.add_zero] at *))
    if (← getGoals).isEmpty then return true
    if ← withTransparency .instances (← getMainGoal).assumptionCore then
      replaceMainGoal []
      return true
  catch _ => pure ()
  restoreState saved
  return false
private def trySynthWithHyp (nm : Name) (hPf : Expr) (extraArgs : Array Expr := #[]) : TacticM (Option Expr) := do
  let saved ← saveState
  try
    let fn ← mkConstWithFreshMVarLevels nm
    let (mvs, _, _) ← forallMetaTelescopeReducing (← inferType fn)
    let assignOne (e : Expr) : TacticM Bool := do
      let ty ← instantiateMVars (← inferType e)
      for mv in mvs do if !(← mv.mvarId!.isAssigned) && (← eqRed (← instantiateMVars (← mv.mvarId!.getType)) ty) then
        mv.mvarId!.assign e
        return true
      return false
    if ← assignOne hPf then
      for arg in extraArgs do let _ ← assignOne arg
      let mut ok := true
      for mv in mvs do
        if ok && !(← mv.mvarId!.isAssigned) && (← mv.mvarId!.withContext (isProp (← mv.mvarId!.getType))) then
          ok := ← closeSideGoal mv.mvarId!
      if ok && (← mvs.allM (·.mvarId!.isAssigned)) then
        let app ← instantiateMVars (mkAppN fn mvs)
        if !app.hasSorry && !app.hasMVar then return some app
  catch _ => pure ()
  restoreState saved
  return none
private partial def runConjBytes (atom : Expr → Expr → Expr → TacticM Bool) : TacticM Bool := do
  if (← getGoals).isEmpty then return true
  let saved ← saveState
  try
    if isBytesTarget (← instantiateMVars (← getMainTarget)) then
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
          ok := ← runConjBytes atom
        if ok then
          setGoals []
          return true
      else if ← withTransparency .reducible (← getMainGoal).assumptionCore then
        replaceMainGoal []
        return true
      else if let some (ty, l, r) := tgt.eq? then
        if ← eqRed l r then return ← closeMainWith (← mkEqRefl l)
        if ← withMainContext (atom ty l r) then return true
  catch _ => pure ()
  restoreState saved
  return false
private def runExported (nm : String) (atom : Expr → Expr → Expr → TacticM Bool) : TacticM Unit := focus do
  if (← getGoals).isEmpty then return
  let saved ← saveState
  if isBytesTarget (← instantiateMVars (← getMainTarget)) then
    if ← runConjBytes atom then return
  restoreState saved
  throwError "{nm}: could not close ByteArray readback/frame goal"
private def readTable : Array (Name × Name × Name) := #[
  (``byteArrayRead, ``byteArrayRead_of_readByteArray, ``slotReadback_read),
  (``byteArrayReadU8, ``byteArrayReadU8_of_readByteArray, ``slotReadback_readU8),
  (``byteArrayReadU16, ``byteArrayReadU16_of_readByteArray, ``slotReadback_readU16),
  (``byteArrayReadU32, ``byteArrayReadU32_of_readByteArray, ``slotReadback_readU32),
  (``byteArrayReadU64, ``byteArrayReadU64_of_readByteArray, ``slotReadback_readU64),
  (``byteArrayReadPubkey, ``byteArrayReadPubkey_of_readByteArray, ``slotReadback_readPubkey),
  (``ByteArray.size, ``byteArray_size_of_readByteArray, ``slotReadback_size)]
private def tryReadFromSide (side : Expr) : TacticM Bool := do
  let e := side.consumeMData
  let (some fn, some ba) := (e.getAppFn.constName?, e.getAppArgs[0]?) | return false
  let some (_, rbLm, srLm) := readTable.find? (·.1 == fn) | return false
  let offArgs := if fn == ``ByteArray.size then #[] else e.getAppArgs[1]?.map (#[·]) |>.getD #[]
  let mut cands ← if ba.consumeMData.isAppOfArity ``readByteArray 3 then
    pure #[(← mkEqRefl ba, false)] else pure #[]
  for d in ← getLCtx do if !d.isImplementationDetail then
    let ty := (← instantiateMVars d.type).consumeMData
    if ty.isAppOf ``SlotReadback then cands := cands.push (d.toExpr, true)
    else if let some (_, l, r) := ty.eq? then
      if r.consumeMData.isAppOfArity ``readByteArray 3 && (← eqRed l ba) then cands := cands.push (d.toExpr, false)
      else if l.consumeMData.isAppOfArity ``readByteArray 3 && (← eqRed r ba) then
        cands := cands.push (← mkEqSymm d.toExpr, false)
  for (hPf, isSlot) in cands do if let some pf ← trySynthWithHyp (if isSlot then srLm else rbLm) hPf offArgs then
    if ← closeEqWithProof pf then return true
  return false

/-- Close single or conjunctive `byteArrayRead{,U8,U16,U32,U64,Pubkey}` / `ByteArray.size`
    readback equalities from `ba = readByteArray s p sz` or `SlotReadback` hypotheses. -/
elab "svm_bytes_read" : tactic => runExported "svm_bytes_read" fun _ l r => do
  if ← tryReadFromSide l then return true
  tryReadFromSide r
private def frameStepCands : Option Name → Array Name
  | some ``MemStackOr => #[``readByteArray_congr_memStackOr_disj, ``readByteArray_congr_memStackOr]
  | some ``memEqOutside => #[``readByteArray_congr_memEqOutside]
  | some ``memEqRange => #[``readByteArray_congr_memEqRange]
  | some ``MemBelowBoundOr => #[``readByteArray_congr_memBelowBoundOr]
  | some ``MemBelowSpOr => #[``readByteArray_congr_memBelowSpOr]
  | some ``StepFrame => #[``readByteArray_congr_stepFrame]
  | some ``Eq => #[``readByteArray_congr_mem_eq, ``readByteArray_congr_state_eq]
  | _ => #[]
private def frameEndpoints? (ty : Expr) : Option (Expr × Expr) :=
  let (a, hd) := (ty.consumeMData.getAppArgs, ty.consumeMData.getAppFn.constName?)
  let pair i j := (a[i]?).bind fun x => (a[j]?).map (x, ·)
  let memOw (e : Expr) := match e.consumeMData with
    | .proj ``SvmState 0 s => some s
    | _ => if e.isAppOfArity ``SvmState.mem 1 then some e.appArg! else none
  match hd with
  | some ``MemStackOr | some ``MemBelowSpOr => pair 0 1
  | some ``MemBelowBoundOr => pair 1 2
  | some ``StepFrame => pair 2 3
  | some ``memEqOutside => (pair 0 1).bind fun (m2, m1) => (memOw m1).bind fun x => (memOw m2).map (x, ·)
  | some ``memEqRange => (pair 0 1).bind fun (m1, m2) => (memOw m1).bind fun x => (memOw m2).map (x, ·)
  | some ``Eq => (a[0]?).bind fun t => (pair 1 2).bind fun (l, r) =>
    if t.consumeMData.isConstOf ``SvmState then some (l, r)
    else if t.consumeMData.isConstOf ``ByteArray &&
        l.consumeMData.isAppOfArity ``readByteArray 3 && r.consumeMData.isAppOfArity ``readByteArray 3 then
      some (l.consumeMData.getAppArgs[0]!, r.consumeMData.getAppArgs[0]!)
    else (memOw l).bind fun x => (memOw r).map (x, ·)
  | _ => none
private def tryApplyFrameEdge? (nm : Name) (hPf hTy expectedTy : Expr) : TacticM (Option Expr) := do
  let saved ← saveState
  try
    let mv ← mkFreshExprSyntheticOpaqueMVar expectedTy
    let subgoals ← withTransparency .reducible (mv.mvarId!.apply (← mkConstWithFreshMVarLevels nm))
    let mut used := false
    for g in subgoals do if !used && !(← g.isAssigned) && (← eqRed (← instantiateMVars (← g.getType)) hTy) then
      g.assign hPf
      used := true
    if used then
      let mut ok := true
      for g in subgoals do if ok && !(← g.isAssigned) then ok := ← closeSideGoal g
      let pf ← instantiateMVars mv
      if ok && !pf.hasSorry && !pf.hasMVar then return some pf
  catch _ => pure ()
  restoreState saved
  return none
private def bfsReadByteArray? (p sz sSrc sDst : Expr) : TacticM (Option Expr) := do
  let mkR s := mkApp3 (mkConst ``readByteArray) s p sz
  if ← eqRed sSrc sDst then return some (← mkEqRefl (mkR sSrc))
  let mkEdge a b hPf : TacticM (Option Expr) := do
    let (tgt, rev) := (← mkEq (mkR a) (mkR b), ← mkEq (mkR b) (mkR a))
    let hTy := (← instantiateMVars (← inferType hPf)).consumeMData
    if ← eqRed hTy tgt then return some hPf
    if ← eqRed hTy rev then return some (← mkEqSymm hPf)
    for nm in frameStepCands hTy.getAppFn.constName? do
      if let some pf ← tryApplyFrameEdge? nm hPf hTy tgt then return some pf
      if let some pf ← tryApplyFrameEdge? nm hPf hTy rev then return some (← mkEqSymm pf)
    return none
  let mut edges : Array (Expr × Expr × Expr) := #[]
  let lctx ← getLCtx
  let wws := lctx.foldl (init := #[]) fun acc w =>
    if !w.isImplementationDetail && w.type.isAppOfArity ``WritesWithin 3 then acc.push w else acc
  for d in lctx do if !d.isImplementationDetail then
    let ty ← instantiateMVars d.type
    if let some (a, b) := frameEndpoints? ty then
      if let some pf ← mkEdge a b d.toExpr then edges := (edges.push (a, b, pf)).push (b, a, ← mkEqSymm pf)
    else if let some (_, lhs, rhs) := ty.eq? then if rhs.isAppOfArity ``SvmStep.ok 3 && lhs.isApp then
      for w in wws do if ← eqRed (← instantiateMVars w.type).appArg! lhs.appFn! then
        try
          let pf ← withTransparency .reducible (mkAppM ``MemStackOr.of_writesWithin #[w.toExpr, d.toExpr])
          if let some e ← mkEdge lhs.appArg! rhs.appArg! pf then
            edges := (edges.push (lhs.appArg!, rhs.appArg!, e)).push (rhs.appArg!, lhs.appArg!, ← mkEqSymm e)
        catch _ => pure ()
  let mut vis : Array Expr := #[sSrc]
  let mut q : Array (Expr × Expr) := #[(sSrc, ← mkEqRefl (mkR sSrc))]
  let mut hd := 0
  while h : hd < q.size do
    let (cur, pfCur) := q[hd]
    hd := hd + 1
    for (u, v, pfE) in edges do if ← eqRed cur u then
      let pfN ← mkEqTrans pfCur pfE
      if ← eqRed v sDst then return some pfN
      if !(← vis.anyM (eqRed · v)) then
        vis := vis.push v
        q := q.push (v, pfN)
  return none
private def proveByteArrayEq? (ba1 ba2 : Expr) : TacticM (Option Expr) := do
  if ← eqRed ba1 ba2 then return some (← mkEqRefl ba1)
  let resolve (ba : Expr) : TacticM (Array (Expr × Expr × Expr × Expr)) := do
    let add (e pf : Expr) (acc : Array (Expr × Expr × Expr × Expr)) :=
      if e.consumeMData.isAppOfArity ``readByteArray 3 then
        let a := e.consumeMData.getAppArgs
        acc.push (a[0]!, a[1]!, a[2]!, pf)
      else acc
    let mut out := add ba (← mkEqRefl ba) #[]
    for d in ← getLCtx do if !d.isImplementationDetail then
      let ty := (← instantiateMVars d.type).consumeMData
      if ty.isAppOf ``SlotReadback then
        let pf ← mkAppM ``SlotReadback.data_eq #[d.toExpr]
        if let some (_, l, r) := (← instantiateMVars (← inferType pf)).eq? then
          if ← eqRed l ba then out := add r pf out
      else if let some (_, l, r) := ty.eq? then
        if ← eqRed l ba then out := add r d.toExpr out
        else if ← eqRed r ba then out := add l (← mkEqSymm d.toExpr) out
    return out
  for (s1, p1, sz1, h1) in ← resolve ba1 do for (s2, p2, sz2, h2) in ← resolve ba2 do
    if (← eqRed p1 p2) && (← eqRed sz1 sz2) then
      if let some hMid ← bfsReadByteArray? p1 sz1 s1 s2 then
        return some (← mkEqTrans h1 (← mkEqTrans hMid (← mkEqSymm h2)))
  return none
private def pwTable : Array (Name × Array Name) := #[
  (``byteArrayRead, #[``byteArrayRead_eq_of_pointwise, ``byteArrayRead_eq_of_getBang_eq]),
  (``byteArrayReadU8, #[``byteArrayReadU8_eq_of_pointwise, ``byteArrayReadU8_eq_of_getBang_eq]),
  (``byteArrayReadU16, #[``byteArrayReadU16_eq_of_pointwise, ``byteArrayReadU16_eq_of_getBang_eq]),
  (``byteArrayReadU32, #[``byteArrayReadU32_eq_of_pointwise, ``byteArrayReadU32_eq_of_getBang_eq]),
  (``byteArrayReadU64, #[``byteArrayReadU64_eq_of_pointwise, ``byteArrayReadU64_eq_of_getBang_eq]),
  (``byteArrayReadPubkey, #[``byteArrayReadPubkey_eq_of_pointwise, ``byteArrayReadPubkey_eq_of_getBang_eq])]

/-- Close single or conjunctive `readByteArray` or `byteArrayRead*` preservation goals across
    `MemStackOr` / `memEqOutside` / `memEqRange` / `StepFrame` / pointwise-agreement hops. -/
elab "svm_bytes_frame" : tactic => runExported "svm_bytes_frame" fun ty l r => do
  if ty.consumeMData.isConstOf ``ByteArray then
    if let some pf ← proveByteArrayEq? l r then return ← closeMainWith pf
    return false
  let (el, er) := (l.consumeMData, r.consumeMData)
  let (some fnL, some fnR) := (el.getAppFn.constName?, er.getAppFn.constName?) | return false
  unless fnL == fnR do return false
  let (al, ar) := (el.getAppArgs, er.getAppArgs)
  let (some ba1, some ba2) := (al[0]?, ar[0]?) | return false
  if al.size == 2 && ar.size == 2 && (← eqRed al[1]! ar[1]!) then
    for lm in (pwTable.find? (·.1 == fnL)).map (·.2) |>.getD #[] do
      for d in ← getLCtx do if !d.isImplementationDetail && d.type.isForall then
        if let some pf ← trySynthWithHyp lm d.toExpr #[al[1]!] then
          if ← closeEqWithProof pf then return true
  if let some hBa ← proveByteArrayEq? ba1 ba2 then
    let f ← withLocalDeclD `ba (mkConst ``ByteArray) fun x =>
      mkLambdaFVars #[x] (if al.size == 1 then mkApp el.getAppFn x else mkApp2 el.getAppFn x al[1]!)
    if ← closeEqWithProof (← mkCongrArg f hBa) then return true
  return false
end Tactics
/-! ### 6. Self-Contained Synthetic Benchmarks (`< 20k` Heartbeats) & Negative Regression -/
namespace SelfTest
open Lean Elab Tactic in
local elab "check_bytes_budget " name:str tac:tacticSeq : tactic => do
  let start ← IO.getNumHeartbeats
  evalTactic tac
  let used := (← IO.getNumHeartbeats) - start
  if used ≥ 20000 * 1000 then throwError "{name.getString} used {used / 1000} heartbeats (limit: 20000)"
  logInfo m!"{name.getString}: {used / 1000} heartbeats"
private theorem bench_readback_multi_field (a : ChainAcct) (s : SvmState) (p : Ptr)
    (hData : a.data = readByteArray s p 64) (hNW : p.toNat + 64 ≤ 2 ^ 64) :
    a.data.size = 64 ∧ byteArrayRead a.data 0 = s.mem p ∧
    byteArrayReadU8 a.data 1 = s.readU8 (p + 1) ∧ byteArrayReadU16 a.data 2 = s.readU16 (p + 2) ∧
    byteArrayReadU32 a.data 4 = s.readU32 (p + 4) ∧ byteArrayReadU64 a.data 8 = s.readU64 (p + 8) ∧
    byteArrayReadPubkey a.data 32 = readPubkey s (p + 32) := by
  check_bytes_budget "Benchmark 1: Multi-field readback (svm_bytes_read)" svm_bytes_read
private theorem bench_slotReadback_bundle
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    {n : Nat} (b : TxSlotBundle c metas signers ix progId n) (sPost : SvmState) (i : Fin n)
    (hSR : SlotReadback b sPost i) (hSz : 48 ≤ (b.acct i).data.size) :
    let d := ((commitTx c metas signers sPost).acctOrEmpty (b.key i)).data
    byteArrayReadU8 d 0 = sPost.readU8 (b.dataPtr i.val) ∧
    byteArrayReadU64 d 8 = sPost.readU64 (b.dataPtr i.val + 8) ∧
    byteArrayReadPubkey d 16 = readPubkey sPost (b.dataPtr i.val + 16) := by
  check_bytes_budget "Benchmark 2: SlotReadback readback under let (svm_bytes_read)" svm_bytes_read
private theorem bench_frame_multihop (s0 s1 s2 s3 : SvmState) (p q : Ptr)
    (hLo : STACK_MEM_HI.toNat ≤ p.toNat) (hNW : p.toNat + 64 ≤ 2 ^ 64)
    (hSp : s1.stackSp.toNat ≤ p.toNat) (hDisj : p.toNat + 64 ≤ q.toNat)
    (h01 : MemStackOr s0 s1 (inSpan q 32)) (h12 : StepFrame (inSpan q 32) 16 s1 s2)
    (h23 : memEqRange s2.mem s3.mem p 64) :
    readByteArray s3 p 64 = readByteArray s0 p 64 ∧
    byteArrayReadU64 (readByteArray s3 p 64) 8 = byteArrayReadU64 (readByteArray s0 p 64) 8 ∧
    byteArrayReadPubkey (readByteArray s3 p 64) 32 = byteArrayReadPubkey (readByteArray s0 p 64) 32 := by
  check_bytes_budget "Benchmark 3: 3-hop MemStackOr+StepFrame+memEqRange (svm_bytes_frame)" svm_bytes_frame
private theorem bench_pointwise_getBang (ba1 ba2 : ByteArray)
    (hPt : ∀ i, i < 48 → ba1.get! i = ba2.get! i) :
    byteArrayReadU16 ba1 2 = byteArrayReadU16 ba2 2 ∧ byteArrayReadU32 ba1 4 = byteArrayReadU32 ba2 4 ∧
    byteArrayReadU64 ba1 8 = byteArrayReadU64 ba2 8 ∧ byteArrayReadPubkey ba1 16 = byteArrayReadPubkey ba2 16 := by
  check_bytes_budget "Benchmark 4: Pointwise get! agreement (svm_bytes_frame)" svm_bytes_frame
example (ba : ByteArray) (s : SvmState) (p : Ptr) (s1 s2 : String) (hEq : s1 = s2)
    (hData : ba = readByteArray s p 16) (hNW : p.toNat + 16 ≤ 2 ^ 64) :
    byteArrayReadU64 ba 8 = s.readU64 (p + 8) ∧ s1 = s2 := by
  fail_if_success (have _ : True := by svm_bytes_read)
  fail_if_success (have _ : True := by svm_bytes_frame)
  fail_if_success (have _ : s1 = s2 := by svm_bytes_read)
  fail_if_success (have _ : s1 = s2 := by svm_bytes_frame)
  constructor
  · svm_bytes_read
  · guard_target = s1 = s2
    exact hEq
example (s1 s2 : String) (hEq : s1 = s2) :
    let _ := 0
    s1 = s2 := by
  fail_if_success svm_bytes_read
  fail_if_success svm_bytes_frame
  exact hEq
example :
    let _ := 0
    True := by
  fail_if_success svm_bytes_read
  fail_if_success svm_bytes_frame
  trivial
end SelfTest
end LeanSVM.Verify.ByteArrayReadbackTactic
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.ByteArrayReadbackTactic."
