/-
  LeanSVM.Verify.StepWpRules
  Continuation-passing `StepWp` weakest-precondition judgement (`StepWp_iff_triple` over
  `Std.Do.Triple`), core monadic combinators, and the `DiscrTree`-indexed `@[step_wp]`
  attribute registry (`getStepWpMatches`).
-/
import LeanSVM.Verify.Specs
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace LeanSVM.Verify.StepWp

open LeanSVM LeanSVM.Verify Std.Do

/-- Weakest-precondition / Hoare judgement for `SolanaM α` actions. -/
def StepWp {α : Type} (m : SolanaM α) (P : SvmState → Prop)
    (Qok : α → SvmState → Prop) (Qerr : UInt64 → SvmState → Prop) : Prop :=
  ∀ s : SvmState, P s →
    match m s with
    | .ok a s' => Qok a s'
    | .err e s' => Qerr e s'

theorem StepWp_iff_triple {α : Type} (m : SolanaM α) (P : SvmState → Prop)
    (Qok : α → SvmState → Prop) (Qerr : UInt64 → SvmState → Prop) :
    StepWp m P Qok Qerr ↔
      ⦃fun s => ⌜P s⌝⦄ m ⦃post⟨fun a s => ⌜Qok a s⌝, fun e s => ⌜Qerr e s⌝⟩⦄ :=
  (triple_iff m P Qok Qerr).symm

theorem StepWp.of_triple {α : Type} {m : SolanaM α} {P : SvmState → Prop}
    {Qok : α → SvmState → Prop} {Qerr : UInt64 → SvmState → Prop}
    (h : ⦃fun s => ⌜P s⌝⦄ m ⦃post⟨fun a s => ⌜Qok a s⌝, fun e s => ⌜Qerr e s⌝⟩⦄) :
    StepWp m P Qok Qerr :=
  (StepWp_iff_triple m P Qok Qerr).mpr h

theorem StepWp.to_match {α : Type} {m : SolanaM α} {P : SvmState → Prop}
    {Qok : α → SvmState → Prop} {Qerr : UInt64 → SvmState → Prop}
    (h : StepWp m P Qok Qerr) :
    ∀ s : SvmState, P s → match m s with | .ok a s' => Qok a s' | .err e s' => Qerr e s' :=
  h

theorem step_wp_weaken {α : Type} {m : SolanaM α} {P P' : SvmState → Prop}
    {Qok Qok' : α → SvmState → Prop} {Qerr Qerr' : UInt64 → SvmState → Prop}
    (hPre : ∀ s, P s → P' s) (hOk : ∀ a s, Qok' a s → Qok a s)
    (hErr : ∀ e s, Qerr' e s → Qerr e s)
    (hWp : StepWp m P' Qok' Qerr') : StepWp m P Qok Qerr := by
  intro s hp
  have h1 := hWp s (hPre s hp)
  cases hm : m s with
  | ok a s' =>
    rw [hm] at h1
    exact hOk a s' h1
  | err e s' =>
    rw [hm] at h1
    exact hErr e s' h1

theorem step_wp_bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {P : SvmState → Prop} {Qok : β → SvmState → Prop} {Qerr : UInt64 → SvmState → Prop}
    (h : StepWp m P (fun a s => StepWp (f a) (fun s' => s' = s) Qok Qerr) Qerr) :
    StepWp (m >>= f) P Qok Qerr := by
  intro s hp
  have h1 := h s hp
  change match SolanaM.bind m f s with | .ok b s'' => Qok b s'' | .err e s'' => Qerr e s''
  unfold SolanaM.bind
  cases hm : m s with
  | err e s' =>
    rw [hm] at h1
    exact h1
  | ok a s' =>
    rw [hm] at h1
    exact h1 s' rfl

theorem step_wp_solana_bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {P : SvmState → Prop} {Qok : β → SvmState → Prop} {Qerr : UInt64 → SvmState → Prop}
    (h : StepWp m P (fun a s => StepWp (f a) (fun s' => s' = s) Qok Qerr) Qerr) :
    StepWp (SolanaM.bind m f) P Qok Qerr :=
  step_wp_bind h

theorem step_wp_pure_ret {α : Type} (a : α) (P : SvmState → Prop)
    (Qok : α → SvmState → Prop) (Qerr : UInt64 → SvmState → Prop)
    (h : ∀ s, P s → Qok a s) : StepWp (pure a) P Qok Qerr :=
  fun s hp => h s hp

theorem step_wp_solana_pure {α : Type} (a : α) (P : SvmState → Prop)
    (Qok : α → SvmState → Prop) (Qerr : UInt64 → SvmState → Prop)
    (h : ∀ s, P s → Qok a s) : StepWp (SolanaM.pure a) P Qok Qerr :=
  fun s hp => h s hp

theorem step_wp_fail {α : Type} (code : UInt64) (P : SvmState → Prop)
    (Qok : α → SvmState → Prop) (Qerr : UInt64 → SvmState → Prop)
    (h : ∀ s, P s → Qerr code s) : StepWp (SolanaM.fail code) P Qok Qerr :=
  fun s hp => h s hp

theorem step_wp_ite {α : Type} (c : Bool) (t e : SolanaM α) (P : SvmState → Prop)
    (Qok : α → SvmState → Prop) (Qerr : UInt64 → SvmState → Prop)
    (ht : c = true → StepWp t P Qok Qerr) (he : c = false → StepWp e P Qok Qerr) :
    StepWp (if c then t else e) P Qok Qerr := by
  cases hc : c with
  | true => exact ht hc
  | false => exact he hc

theorem getClockSlot_slot_eq {s s' : SvmState} {r : UInt64}
    (h : getClockSlot s = .ok r s') : s'.slot = s.slot := by
  unfold getClockSlot at h
  dsimp only [Bind.bind, SolanaM.bind] at h
  cases ha : stackAlloc 40 s with
  | err =>
    rw [ha] at h
    cases h
  | ok buf s1 =>
    rw [ha] at h
    dsimp only at h
    cases hg : getClock buf s1 with
    | err =>
      rw [hg] at h
      cases h
    | ok rc s2 =>
      rw [hg] at h
      dsimp only at h
      unfold getClock at hg
      have hS1 : s1.slot = s.slot := by
        unfold stackAlloc rawStackAlloc at ha
        cases ha
        rfl
      have hS2 : s2.slot = s1.slot := by
        cases hs : sysGetClock buf s1 with
        | err =>
          rw [hs] at hg
          cases hg
        | ok _ _ =>
          rw [hs] at hg
          cases hg
          unfold sysGetClock at hs
          split at hs
          · cases hs
            rfl
          · split at hs
            · cases hs
            · cases hs
              rfl
      unfold SolanaM.require at h
      cases hRc : (rc == 0)
      · rw [hRc] at h
        cases h
      · rw [hRc] at h
        simp only [↓reduceIte, SolanaM.pure] at h
        cases h
        exact hS2.trans hS1

theorem readU64_eq_of_outside_span {s s' : SvmState} {b len p : Ptr}
    (hp : p.toNat + 8 ≤ 2 ^ 64)
    (hMem : ∀ x : Ptr, ¬ inSpan b len x → s'.mem x = s.mem x)
    (hDisj : p.toNat + 8 ≤ b.toNat ∨ b.toNat + len.toNat ≤ p.toNat) :
    s'.readU64 p = s.readU64 p :=
  readU64_eq_of_memEqRange hp fun _ hx => hMem _ fun hin => by
    unfold inSpan at hx hin
    have h8 : (8 : UInt64).toNat = 8 := rfl
    omega

theorem step_wp_require (cond : Bool) (code : UInt64) (P : SvmState → Prop)
    (Qok : Unit → SvmState → Prop) (Qerr : UInt64 → SvmState → Prop)
    (hOk : ∀ s, P s → cond = true → Qok () s) (hErr : ∀ s, P s → cond = false → Qerr code s) :
    StepWp (SolanaM.require cond code) P Qok Qerr := fun s hp => by
  unfold SolanaM.require
  cases hc : cond with | true => exact hOk s hp hc | false => exact hErr s hp hc

theorem step_wp_loadU8 (ptr off : UInt64) (P : SvmState → Prop) (Qok : UInt8 → SvmState → Prop)
    (Qerr : UInt64 → SvmState → Prop) (h : ∀ s, P s → Qok (s.readU8 (ptr + off)) s) :
    StepWp (loadU8 ptr off) P Qok Qerr := fun s hp => h s hp
theorem step_wp_loadU16 (ptr off : UInt64) (P : SvmState → Prop) (Qok : UInt16 → SvmState → Prop)
    (Qerr : UInt64 → SvmState → Prop) (h : ∀ s, P s → Qok (s.readU16 (ptr + off)) s) :
    StepWp (loadU16 ptr off) P Qok Qerr := fun s hp => h s hp
theorem step_wp_loadU32 (ptr off : UInt64) (P : SvmState → Prop) (Qok : UInt32 → SvmState → Prop)
    (Qerr : UInt64 → SvmState → Prop) (h : ∀ s, P s → Qok (s.readU32 (ptr + off)) s) :
    StepWp (loadU32 ptr off) P Qok Qerr := fun s hp => h s hp
theorem step_wp_loadU64 (ptr off : UInt64) (P : SvmState → Prop) (Qok : UInt64 → SvmState → Prop)
    (Qerr : UInt64 → SvmState → Prop) (h : ∀ s, P s → Qok (s.readU64 (ptr + off)) s) :
    StepWp (loadU64 ptr off) P Qok Qerr := fun s hp => h s hp
theorem step_wp_storeU8 (ptr off : UInt64) (v : UInt8) (P : SvmState → Prop) (Qok : Unit → SvmState → Prop)
    (Qerr : UInt64 → SvmState → Prop) (h : ∀ s, P s → Qok () (s.writeU8 (ptr + off) v)) :
    StepWp (storeU8 ptr off v) P Qok Qerr := fun s hp => h s hp
theorem step_wp_storeU16 (ptr off : UInt64) (v : UInt16) (P : SvmState → Prop) (Qok : Unit → SvmState → Prop)
    (Qerr : UInt64 → SvmState → Prop) (h : ∀ s, P s → Qok () (s.writeU16 (ptr + off) v)) :
    StepWp (storeU16 ptr off v) P Qok Qerr := fun s hp => h s hp
theorem step_wp_storeU32 (ptr off : UInt64) (v : UInt32) (P : SvmState → Prop) (Qok : Unit → SvmState → Prop)
    (Qerr : UInt64 → SvmState → Prop) (h : ∀ s, P s → Qok () (s.writeU32 (ptr + off) v)) :
    StepWp (storeU32 ptr off v) P Qok Qerr := fun s hp => h s hp
theorem step_wp_storeU64 (ptr off v : UInt64) (P : SvmState → Prop) (Qok : Unit → SvmState → Prop)
    (Qerr : UInt64 → SvmState → Prop) (h : ∀ s, P s → Qok () (s.writeU64 (ptr + off) v)) :
    StepWp (storeU64 ptr off v) P Qok Qerr := fun s hp => h s hp

theorem step_wp_checkedAdd64 (a b : UInt64) (P : SvmState → Prop)
    (Qok : UInt64 → SvmState → Prop) (Qerr : UInt64 → SvmState → Prop)
    (hOk : ∀ s, P s → a.toNat + b.toNat < 2 ^ 64 → Qok (a + b) s)
    (hErr : ∀ s, P s → 2 ^ 64 ≤ a.toNat + b.toNat → Qerr Err.arithmeticOverflow s) :
    StepWp (checkedAdd64 a b) P Qok Qerr := fun s hp => by
  cases hc : checkedAdd64 a b s with
  | ok _ _ =>
    rcases triple_ok (checkedAdd64_spec a b s) rfl hc with ⟨hLt, rfl, _, hEqS⟩
    exact hEqS ▸ hOk s hp hLt
  | err _ _ =>
    rcases triple_err (checkedAdd64_spec a b s) rfl hc with ⟨hGe, rfl, hEqS⟩
    exact hEqS ▸ hErr s hp hGe

theorem step_wp_checkedSub64 (a b err : UInt64) (P : SvmState → Prop)
    (Qok : UInt64 → SvmState → Prop) (Qerr : UInt64 → SvmState → Prop)
    (hOk : ∀ s, P s → b.toNat ≤ a.toNat → Qok (a - b) s)
    (hErr : ∀ s, P s → a.toNat < b.toNat → Qerr err s) :
    StepWp (checkedSub64 a b err) P Qok Qerr := fun s hp => by
  cases hc : checkedSub64 a b err s with
  | ok _ _ =>
    rcases triple_ok (checkedSub64_spec a b err s) rfl hc with ⟨hLe, rfl, _, hEqS⟩
    exact hEqS ▸ hOk s hp hLe
  | err _ _ =>
    rcases triple_err (checkedSub64_spec a b err s) rfl hc with ⟨hLt, rfl, hEqS⟩
    exact hEqS ▸ hErr s hp hLt

theorem step_wp_getClockSlot (P : SvmState → Prop)
    (Qok : UInt64 → SvmState → Prop) (Qerr : UInt64 → SvmState → Prop)
    (hBound : ∀ s, P s → 40 ≤ s.stackSp.toNat ∧ s.stackSp - 40 ≠ 0 ∧
      s.stackSp.toNat < ACC_MEM_LO.toNat ∧ s.stackSp.toNat % 8 = 0)
    (hOk : ∀ s s', P s → s'.slot = s.slot → s'.stackSp = s.stackSp - 40 →
      (∀ x : UInt64, ¬ inSpan (s.stackSp - 40) 40 x → s'.mem x = s.mem x) → Qok s.slot s') :
    StepWp getClockSlot P Qok Qerr := fun s hp => by
  rcases getClockSlot_succeeds s (hBound s hp).1 (hBound s hp).2.1
    (hBound s hp).2.2.1 (hBound s hp).2.2.2 with ⟨s', hEq, hSp', hMem⟩
  rw [hEq]
  exact hOk s s' hp (getClockSlot_slot_eq hEq) hSp' hMem

theorem step_wp_stackAlloc (size : UInt64) (P : SvmState → Prop)
    (Qok : Ptr → SvmState → Prop) (Qerr : UInt64 → SvmState → Prop)
    (hOk : ∀ s, P s → Qok (s.stackSp - ((size + 7) &&& 0xFFFFFFFFFFFFFFF8))
      { s with stackSp := s.stackSp - ((size + 7) &&& 0xFFFFFFFFFFFFFFF8) }) :
    StepWp (stackAlloc size) P Qok Qerr := fun s hp => by
  cases hc : stackAlloc size s with
  | ok _ _ =>
    rcases triple_ok (stackAlloc_spec size s) rfl hc with ⟨rfl, hEqS⟩
    exact hEqS ▸ hOk s hp
  | err _ _ => exact False.elim (triple_err (stackAlloc_spec size s) rfl hc)

theorem step_wp_readDataU64 (acc : AccountView) (off : UInt64) (P : SvmState → Prop)
    (Qok : UInt64 → SvmState → Prop) (Qerr : UInt64 → SvmState → Prop)
    (hOk : ∀ s, P s → Qok (s.readU64 (AccountView.dataPtr acc + off)) s) :
    StepWp (AccountView.readDataU64 acc off) P Qok Qerr := fun s hp => by
  cases hc : AccountView.readDataU64 acc off s with
  | ok _ _ =>
    rcases triple_ok (readDataU64_spec acc off s) rfl hc with ⟨rfl, hEqS⟩
    rw [hEqS, ← u64_add_assoc acc ABI.accDataOffset off]
    exact hOk s hp
  | err _ _ => exact False.elim (triple_err (readDataU64_spec acc off s) rfl hc)

theorem step_wp_writeDataU64 (acc : AccountView) (off v : UInt64) (P : SvmState → Prop)
    (Qok : Unit → SvmState → Prop) (Qerr : UInt64 → SvmState → Prop)
    (hOk : ∀ s, P s → Qok () (s.writeU64 (AccountView.dataPtr acc + off) v)) :
    StepWp (AccountView.writeDataU64 acc off v) P Qok Qerr := fun s hp => by
  cases hc : AccountView.writeDataU64 acc off v s with
  | ok _ _ =>
    rw [triple_ok (writeDataU64_spec acc off v s) rfl hc, ← u64_add_assoc acc ABI.accDataOffset off]
    exact hOk s hp
  | err _ _ => exact False.elim (triple_err (writeDataU64_spec acc off v s) rfl hc)

section Registry
open Lean Meta

initialize registerTraceClass `svm.wp

private def stepWpThmKeys (decl : Name) : MetaM (Array DiscrTree.Key × Name) := do
  let .thmInfo info ← getConstInfo decl
    | throwError "step_wp: `{decl}` must be a theorem"
  forallTelescope info.type fun fvs concl => do
    let concl := concl.consumeMData
    unless concl.isAppOfArity ``StepWp 5 do
      throwError "step_wp: `{decl}` conclusion must have shape `StepWp m P Qok Qerr`"
    let m := (concl.getArg! 1).consumeMData
    let mvs ← fvs.mapM fun _ => mkFreshExprMVar none
    let mMeta := m.replaceFVars fvs mvs
    let keys ← DiscrTree.mkPath mMeta
    return (keys, decl)

private initialize stepWpExt :
    SimpleScopedEnvExtension (Array DiscrTree.Key × Name) (DiscrTree Name) ← do
  let ext ← registerSimpleScopedEnvExtension {
    initial := ({} : DiscrTree Name)
    addEntry := fun tree (keys, decl) => tree.insertKeyValue keys decl
  }
  registerBuiltinAttribute {
    name := `step_wp
    descr := "register a StepWp Hoare rule indexed in a DiscrTree by action head"
    add := fun decl _ kind => MetaM.run' do ext.add (← stepWpThmKeys decl) kind
  }
  return ext

/-- Lookup candidate `@[step_wp]` rule theorem names matching action expression `m`. -/
def getStepWpMatches (env : Environment) (m : Expr) : MetaM (Array Name) := do
  (stepWpExt.getState env).getMatch m

end Registry

end LeanSVM.Verify.StepWp

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM
  (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.StepWp.")
