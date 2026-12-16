/-
  LeanSVM.Verify.AutoCong - Footprint congruence algebra (`SvmFootprint`, `AgreeOn`),
  disjoint-write bridges, projection congruence lemmas, `svm_autocong`, and `#autocong_check`.
-/
import LeanSVM.Verify.CalleeLink
import LeanSVM.Verify.Hygiene
set_option autoImplicit false
namespace LeanSVM.Verify.AutoCong
open LeanSVM LeanSVM.Verify
/-! ### 1. Composable `SvmFootprint` Algebra & `AgreeOn` -/
/-- Read-footprint over `SvmState`: byte spans in `mem` plus metadata dependency flags. -/
structure SvmFootprint where
  memSpans        : List (Ptr × Nat) := []
  readsSlot       : Bool := false
  readsCallerProg : Bool := false
  readsStackSp    : Bool := false
  readsCpiHandler : Bool := false
  readsLinked     : Bool := false
  deriving Repr, BEq, DecidableEq

namespace SvmFootprint
def empty : SvmFootprint := {}
def span (base : Ptr) (len : Nat) : SvmFootprint := { memSpans := [(base, len)] }
def union (f₁ f₂ : SvmFootprint) : SvmFootprint where
  memSpans        := f₁.memSpans ++ f₂.memSpans
  readsSlot       := f₁.readsSlot || f₂.readsSlot
  readsCallerProg := f₁.readsCallerProg || f₂.readsCallerProg
  readsStackSp    := f₁.readsStackSp || f₂.readsStackSp
  readsCpiHandler := f₁.readsCpiHandler || f₂.readsCpiHandler
  readsLinked     := f₁.readsLinked || f₂.readsLinked
end SvmFootprint

def InFootprintMem (spans : List (Ptr × Nat)) (x : Ptr) : Prop := ∃ p ∈ spans, inSpanNat p.1 p.2 x
def HasSpan (F : SvmFootprint) (base : Ptr) (len : Nat) : Prop :=
  ∀ x : Ptr, inSpanNat base len x → InFootprintMem F.memSpans x
def SpanDisjointList (wBase : Ptr) (wLen : Nat) (spans : List (Ptr × Nat)) : Prop :=
  ∀ p ∈ spans, wBase.toNat + wLen ≤ p.1.toNat ∨ p.1.toNat + p.2 ≤ wBase.toNat
def SvmFootprint.sub (F₁ F₂ : SvmFootprint) : Prop :=
  (∀ x, InFootprintMem F₁.memSpans x → InFootprintMem F₂.memSpans x) ∧
  (F₁.readsSlot = true → F₂.readsSlot = true) ∧
  (F₁.readsCallerProg = true → F₂.readsCallerProg = true) ∧
  (F₁.readsStackSp = true → F₂.readsStackSp = true) ∧
  (F₁.readsCpiHandler = true → F₂.readsCpiHandler = true) ∧
  (F₁.readsLinked = true → F₂.readsLinked = true)
theorem HasSpan.of_mem {F : SvmFootprint} {base : Ptr} {len : Nat}
    (hMem : (base, len) ∈ F.memSpans) : HasSpan F base len := fun _ hx => ⟨(base, len), hMem, hx⟩
theorem HasSpan.self (p : Ptr) (len : Nat) : HasSpan (SvmFootprint.span p len) p len :=
  HasSpan.of_mem (by simp [SvmFootprint.span])
theorem not_inFootprintMem_span1_of_ne {p q : Ptr} (hne : q ≠ p) :
    ¬ InFootprintMem (SvmFootprint.span p 1).memSpans q := by
  rintro ⟨r, hr, hrx⟩
  simp only [SvmFootprint.span, List.mem_singleton] at hr
  subst hr
  unfold inSpanNat at hrx
  dsimp only at hrx
  exact hne (UInt64.toNat_inj.mp (by omega))
theorem HasSpan.mono {F : SvmFootprint} {b₁ b₂ : Ptr} {l₁ l₂ : Nat}
    (hSub : b₂.toNat ≤ b₁.toNat ∧ b₁.toNat + l₁ ≤ b₂.toNat + l₂) (hHas : HasSpan F b₂ l₂) :
    HasSpan F b₁ l₁ := fun x hx => by
  have hx' := hx
  unfold inSpanNat at hx'
  exact hHas x ⟨by omega, by omega⟩
theorem SpanDisjointList.not_in {wBase : Ptr} {wLen : Nat} {spans : List (Ptr × Nat)}
    (hDisj : SpanDisjointList wBase wLen spans) : ∀ x : Ptr, inSpanNat wBase wLen x → ¬ InFootprintMem spans x := by
  intro x hx ⟨p, hp, hpx⟩
  have hd := hDisj p hp
  unfold inSpanNat at hx hpx
  omega
theorem inFootprintMem_append (s₁ s₂ : List (Ptr × Nat)) (x : Ptr) :
    InFootprintMem (s₁ ++ s₂) x ↔ InFootprintMem s₁ x ∨ InFootprintMem s₂ x :=
  ⟨fun ⟨p, hp, hx⟩ => (List.mem_append.mp hp).elim (fun h1 => Or.inl ⟨p, h1, hx⟩) (fun h2 => Or.inr ⟨p, h2, hx⟩),
   fun h => h.elim (fun ⟨p, h1, hx⟩ => ⟨p, List.mem_append_left _ h1, hx⟩)
     (fun ⟨p, h2, hx⟩ => ⟨p, List.mem_append_right _ h2, hx⟩)⟩

/-- Two `SvmState`s agree on every byte and metadata component named in `F`. -/
def AgreeOn (F : SvmFootprint) (s₁ s₂ : SvmState) : Prop :=
  (∀ x : Ptr, InFootprintMem F.memSpans x → s₁.mem x = s₂.mem x) ∧
  (F.readsSlot = true → s₁.slot = s₂.slot) ∧
  (F.readsCallerProg = true → s₁.callerProgramId = s₂.callerProgramId) ∧
  (F.readsStackSp = true → s₁.stackSp = s₂.stackSp) ∧
  (F.readsCpiHandler = true → s₁.cpiHandler = s₂.cpiHandler) ∧
  (F.readsLinked = true → s₁.linkedCalleeProgs = s₂.linkedCalleeProgs)

theorem AgreeOn_refl (F : SvmFootprint) (s : SvmState) : AgreeOn F s s :=
  ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
theorem AgreeOn_symm {F : SvmFootprint} {s₁ s₂ : SvmState} (h : AgreeOn F s₁ s₂) : AgreeOn F s₂ s₁ :=
  ⟨fun x hx => (h.1 x hx).symm, fun f => (h.2.1 f).symm, fun f => (h.2.2.1 f).symm,
   fun f => (h.2.2.2.1 f).symm, fun f => (h.2.2.2.2.1 f).symm, fun f => (h.2.2.2.2.2 f).symm⟩
theorem AgreeOn_trans {F : SvmFootprint} {s₁ s₂ s₃ : SvmState}
    (h₁₂ : AgreeOn F s₁ s₂) (h₂₃ : AgreeOn F s₂ s₃) : AgreeOn F s₁ s₃ :=
  ⟨fun x hx => (h₁₂.1 x hx).trans (h₂₃.1 x hx), fun f => (h₁₂.2.1 f).trans (h₂₃.2.1 f),
   fun f => (h₁₂.2.2.1 f).trans (h₂₃.2.2.1 f), fun f => (h₁₂.2.2.2.1 f).trans (h₂₃.2.2.2.1 f),
   fun f => (h₁₂.2.2.2.2.1 f).trans (h₂₃.2.2.2.2.1 f),
   fun f => (h₁₂.2.2.2.2.2 f).trans (h₂₃.2.2.2.2.2 f)⟩
theorem AgreeOn_mono {F₁ F₂ : SvmFootprint} {s₁ s₂ : SvmState}
    (hSub : F₁.sub F₂) (h : AgreeOn F₂ s₁ s₂) : AgreeOn F₁ s₁ s₂ :=
  ⟨fun x hx => h.1 x (hSub.1 x hx), fun f => h.2.1 (hSub.2.1 f),
   fun f => h.2.2.1 (hSub.2.2.1 f), fun f => h.2.2.2.1 (hSub.2.2.2.1 f),
   fun f => h.2.2.2.2.1 (hSub.2.2.2.2.1 f), fun f => h.2.2.2.2.2 (hSub.2.2.2.2.2 f)⟩
theorem AgreeOn_union {F₁ F₂ : SvmFootprint} {s₁ s₂ : SvmState} :
    AgreeOn (F₁.union F₂) s₁ s₂ ↔ AgreeOn F₁ s₁ s₂ ∧ AgreeOn F₂ s₁ s₂ := by
  simp only [AgreeOn, SvmFootprint.union, inFootprintMem_append, Bool.or_eq_true]
  exact ⟨fun h => ⟨⟨fun x hx => h.1 x (Or.inl hx), fun f => h.2.1 (Or.inl f),
    fun f => h.2.2.1 (Or.inl f), fun f => h.2.2.2.1 (Or.inl f),
    fun f => h.2.2.2.2.1 (Or.inl f), fun f => h.2.2.2.2.2 (Or.inl f)⟩,
    ⟨fun x hx => h.1 x (Or.inr hx), fun f => h.2.1 (Or.inr f),
    fun f => h.2.2.1 (Or.inr f), fun f => h.2.2.2.1 (Or.inr f),
    fun f => h.2.2.2.2.1 (Or.inr f), fun f => h.2.2.2.2.2 (Or.inr f)⟩⟩,
   fun ⟨h₁, h₂⟩ => ⟨fun x hx => hx.elim (h₁.1 x) (h₂.1 x),
    fun f => f.elim h₁.2.1 h₂.2.1, fun f => f.elim h₁.2.2.1 h₂.2.2.1,
    fun f => f.elim h₁.2.2.2.1 h₂.2.2.2.1, fun f => f.elim h₁.2.2.2.2.1 h₂.2.2.2.2.1,
    fun f => f.elim h₁.2.2.2.2.2 h₂.2.2.2.2.2⟩⟩

/-! ### 2. Write-Disjointness Bridges (`WritesWithin`, `memWriteU8/U64`, `memPatchRange`) -/

theorem AgreeOn_of_write_disjoint {F : SvmFootprint} {R : Ptr → Prop} {α : Type} {m : SolanaM α}
    {s₁ s₂ : SvmState} {a : α} (hw : WritesWithin R m) (hok : m s₁ = .ok a s₂)
    (hDisj : ∀ x : Ptr, InFootprintMem F.memSpans x → ¬ R x) (hSlot : F.readsSlot = true → s₁.slot = s₂.slot)
    (hCaller : F.readsCallerProg = true → s₁.callerProgramId = s₂.callerProgramId)
    (hSp : F.readsStackSp = true → s₁.stackSp = s₂.stackSp)
    (hCpi : F.readsCpiHandler = true → s₁.cpiHandler = s₂.cpiHandler)
    (hLnk : F.readsLinked = true → s₁.linkedCalleeProgs = s₂.linkedCalleeProgs) : AgreeOn F s₁ s₂ :=
  ⟨fun x hx => (hw s₁ a s₂ hok x (hDisj x hx)).symm, hSlot, hCaller, hSp, hCpi, hLnk⟩
theorem AgreeOn_of_writesWithin_meta {F : SvmFootprint} {R : Ptr → Prop} {α : Type} {m : SolanaM α}
    {s₁ s₂ : SvmState} {a : α} (hw : WritesWithin R m) (hMeta : PreservesMeta m) (hSp : PreservesStackSp m)
    (hCpi : F.readsCpiHandler = false) (hLnk : F.readsLinked = false) (hok : m s₁ = .ok a s₂)
    (hDisj : ∀ x : Ptr, InFootprintMem F.memSpans x → ¬ R x) : AgreeOn F s₁ s₂ :=
  have hm := hMeta s₁ a s₂ hok
  AgreeOn_of_write_disjoint hw hok hDisj (fun _ => hm.1.symm) (fun _ => hm.2.2.2.2.2.2.1.symm)
    (fun _ => (hSp s₁ a s₂ hok).symm) (fun h => absurd h (by simp [hCpi])) (fun h => absurd h (by simp [hLnk]))
theorem AgreeOn_memWriteU8 {F : SvmFootprint} (s : SvmState) (addr : Ptr) (v : UInt8)
    (hDisj : ¬ InFootprintMem F.memSpans addr) :
    AgreeOn F s { s with mem := memWriteU8 s.mem addr v } :=
  ⟨fun x hx => by simp [memWriteU8, show x ≠ addr from fun h => hDisj (h ▸ hx)],
   fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
theorem AgreeOn_writeU8 {F : SvmFootprint} (s : SvmState) (addr : Ptr) (v : UInt8)
    (hDisj : ¬ InFootprintMem F.memSpans addr) : AgreeOn F s (s.writeU8 addr v) :=
  AgreeOn_memWriteU8 s addr v hDisj
theorem AgreeOn_memWriteU64 {F : SvmFootprint} (s : SvmState) (addr v : UInt64)
    (hNW : addr.toNat + 8 ≤ 2 ^ 64)
    (hDisj : ∀ x : Ptr, inSpanNat addr 8 x → ¬ InFootprintMem F.memSpans x) :
    AgreeOn F s { s with mem := memWriteU64 s.mem addr v } := by
  refine ⟨fun x hx => ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have hNot : ¬ inSpanNat addr 8 x := fun hi => hDisj x hi hx
  have hNe : ∀ k : UInt64, k.toNat < 8 → x ≠ addr + k := fun k hk heq => hNot (by
    have hA := u64_add_toNat_noWrap (a := addr) (b := k) (by omega)
    subst heq
    unfold inSpanNat
    omega)
  simp only [memWriteU64, memWriteU8, beq_iff_eq, show x ≠ addr by simpa using hNe 0 (by decide),
    hNe 1 (by decide), hNe 2 (by decide), hNe 3 (by decide), hNe 4 (by decide),
    hNe 5 (by decide), hNe 6 (by decide), hNe 7 (by decide), ↓reduceIte]
theorem AgreeOn_writeU64 {F : SvmFootprint} (s : SvmState) (addr v : UInt64)
    (hNW : addr.toNat + 8 ≤ 2 ^ 64)
    (hDisj : ∀ x : Ptr, inSpanNat addr 8 x → ¬ InFootprintMem F.memSpans x) :
    AgreeOn F s (s.writeU64 addr v) :=
  ⟨fun x hx => (mem_writeU64_outside_span s addr x v hNW
    (fun hi => hDisj x (by simpa [inSpanNat, inSpan] using hi) hx)).symm,
   fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
theorem AgreeOn_memPatchRange {F : SvmFootprint} (s : SvmState) (srcMem : Ptr → UInt8)
    (dst src : Ptr) (len : Nat) (hDisj : ∀ x : Ptr, inSpanNat dst len x → ¬ InFootprintMem F.memSpans x) :
    AgreeOn F s { s with mem := memPatchRange s.mem srcMem dst src len } :=
  ⟨fun x hx => (memPatchRange_outside s.mem srcMem dst src x len (fun hi => hDisj x hi hx)).symm,
   fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-! ### 3. Projection-Footprint Congruence Lemmas -/

def accLamports (s : SvmState) (acc : AccountView) : UInt64 := s.readU64 (acc + ABI.accLamportsOffset)
def accDataLen (s : SvmState) (acc : AccountView) : UInt64 := s.readU64 (acc + ABI.accDataLenOffset)
private theorem memEqRange_of_AgreeOn {F : SvmFootprint} {s₁ s₂ : SvmState} {p len : UInt64}
    (hHas : HasSpan F p len.toNat) (hAg : AgreeOn F s₁ s₂) : memEqRange s₁.mem s₂.mem p len :=
  fun x hx => hAg.1 x (hHas x hx)

theorem readU8_agree {F : SvmFootprint} {s₁ s₂ : SvmState} {p : Ptr}
    (hHas : HasSpan F p 1) (hAg : AgreeOn F s₁ s₂) : s₁.readU8 p = s₂.readU8 p :=
  readU8_eq_of_memEqRange (memEqRange_of_AgreeOn hHas hAg)
theorem readU16_agree {F : SvmFootprint} {s₁ s₂ : SvmState} {p : Ptr} (hNW : p.toNat + 2 ≤ 2 ^ 64)
    (hHas : HasSpan F p 2) (hAg : AgreeOn F s₁ s₂) : s₁.readU16 p = s₂.readU16 p :=
  readU16_eq_of_memEqRange hNW (memEqRange_of_AgreeOn hHas hAg)
theorem readU32_agree {F : SvmFootprint} {s₁ s₂ : SvmState} {p : Ptr} (hNW : p.toNat + 4 ≤ 2 ^ 64)
    (hHas : HasSpan F p 4) (hAg : AgreeOn F s₁ s₂) : s₁.readU32 p = s₂.readU32 p :=
  readU32_eq_of_memEqRange hNW (memEqRange_of_AgreeOn hHas hAg)
theorem readU64_agree {F : SvmFootprint} {s₁ s₂ : SvmState} {p : Ptr} (hNW : p.toNat + 8 ≤ 2 ^ 64)
    (hHas : HasSpan F p 8) (hAg : AgreeOn F s₁ s₂) : s₁.readU64 p = s₂.readU64 p :=
  readU64_eq_of_memEqRange hNW (memEqRange_of_AgreeOn hHas hAg)
theorem readPubkey_agree {F : SvmFootprint} {s₁ s₂ : SvmState} {p : Ptr} (hNW : p.toNat + 32 ≤ 2 ^ 64)
    (hHas : HasSpan F p 32) (hAg : AgreeOn F s₁ s₂) : readPubkey s₁ p = readPubkey s₂ p :=
  readPubkey_eq_of_memEqRange hNW (memEqRange_of_AgreeOn hHas hAg)
theorem accKey_agree {F : SvmFootprint} {s₁ s₂ : SvmState} {acc : AccountView}
    (hNW : (AccountView.keyPtr acc).toNat + 32 ≤ 2 ^ 64) (hHas : HasSpan F (AccountView.keyPtr acc) 32)
    (hAg : AgreeOn F s₁ s₂) : accKey s₁ acc = accKey s₂ acc := readPubkey_agree hNW hHas hAg
theorem accOwner_agree {F : SvmFootprint} {s₁ s₂ : SvmState} {acc : AccountView}
    (hNW : (AccountView.ownerPtr acc).toNat + 32 ≤ 2 ^ 64) (hHas : HasSpan F (AccountView.ownerPtr acc) 32)
    (hAg : AgreeOn F s₁ s₂) : accOwner s₁ acc = accOwner s₂ acc := readPubkey_agree hNW hHas hAg
theorem accLamports_agree {F : SvmFootprint} {s₁ s₂ : SvmState} {acc : AccountView}
    (hNW : (acc + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64) (hHas : HasSpan F (acc + ABI.accLamportsOffset) 8)
    (hAg : AgreeOn F s₁ s₂) : accLamports s₁ acc = accLamports s₂ acc := readU64_agree hNW hHas hAg
theorem accDataLen_agree {F : SvmFootprint} {s₁ s₂ : SvmState} {acc : AccountView}
    (hNW : (acc + ABI.accDataLenOffset).toNat + 8 ≤ 2 ^ 64) (hHas : HasSpan F (acc + ABI.accDataLenOffset) 8)
    (hAg : AgreeOn F s₁ s₂) : accDataLen s₁ acc = accDataLen s₂ acc := readU64_agree hNW hHas hAg

theorem getClockSlot_agree {F : SvmFootprint} {s₁ s₂ s₁' s₂' : SvmState} {out₁ out₂ : UInt64}
    (hFlag : F.readsSlot = true) (hAg : AgreeOn F s₁ s₂)
    (hSp₁ : 40 ≤ s₁.stackSp.toNat) (hNe₁ : s₁.stackSp - 40 ≠ 0)
    (hSp₂ : 40 ≤ s₂.stackSp.toNat) (hNe₂ : s₂.stackSp - 40 ≠ 0)
    (hOk₁ : getClockSlot s₁ = .ok out₁ s₁') (hOk₂ : getClockSlot s₂ = .ok out₂ s₂') :
    out₁ = out₂ := by
  rw [(getClockSlot_ok_spec out₁ s₁ s₁' hSp₁ hNe₁ hOk₁).1,
      (getClockSlot_ok_spec out₂ s₂ s₂' hSp₂ hNe₂ hOk₂).1, hAg.2.1 hFlag]
/-- Pure reader combinator specification (`CongOn F f`: `f` depends only on footprint `F`). -/
def CongOn (F : SvmFootprint) {α : Type} (f : SvmState → α) : Prop :=
  ∀ s₁ s₂ : SvmState, AgreeOn F s₁ s₂ → f s₁ = f s₂
theorem CongOn.const {F : SvmFootprint} {α : Type} (a : α) : CongOn F (fun _ => a) := fun _ _ _ => rfl
theorem CongOn.map₁ {F : SvmFootprint} {α β : Type} {f : SvmState → α} (g : α → β)
    (hf : CongOn F f) : CongOn F (fun s => g (f s)) := fun s₁ s₂ h => congrArg g (hf s₁ s₂ h)
theorem CongOn.map₂ {F₁ F₂ : SvmFootprint} {α β γ : Type}
    {f : SvmState → α} {g : SvmState → β} (op : α → β → γ)
    (hf : CongOn F₁ f) (hg : CongOn F₂ g) : CongOn (F₁.union F₂) (fun s => op (f s) (g s)) := by
  intro s₁ s₂ h
  dsimp only
  have hu := AgreeOn_union.mp h
  rw [hf s₁ s₂ hu.1, hg s₁ s₂ hu.2]
theorem CongOn.ite {F₁ F₂ F₃ : SvmFootprint} {α : Type} {c : SvmState → Bool} {t e : SvmState → α}
    (hc : CongOn F₁ c) (ht : CongOn F₂ t) (he : CongOn F₃ e) :
    CongOn (F₁.union (F₂.union F₃)) (fun s => if c s then t s else e s) := by
  intro s₁ s₂ h
  dsimp only
  have hu := AgreeOn_union.mp h
  have hu2 := AgreeOn_union.mp hu.2
  rw [hc s₁ s₂ hu.1]
  cases c s₂ with | true => exact ht s₁ s₂ hu2.1 | false => exact he s₁ s₂ hu2.2
theorem CongOn.mono {F₁ F₂ : SvmFootprint} {α : Type} {f : SvmState → α}
    (hSub : F₁.sub F₂) (hf : CongOn F₁ f) : CongOn F₂ f := fun s₁ s₂ h => hf s₁ s₂ (AgreeOn_mono hSub h)
/-! ### 4. `MetaM` Congruence Tactic (`svm_autocong`) & Command (`#autocong_check`) -/
open Lean Meta Elab Tactic Command
private def agLemForFn? (fn : Expr) : Option Name :=
  [(``SvmState.readU8, ``readU8_agree), (``SvmState.readU16, ``readU16_agree),
   (``SvmState.readU32, ``readU32_agree), (``SvmState.readU64, ``readU64_agree),
   (``readPubkey, ``readPubkey_agree), (``accKey, ``accKey_agree),
   (``accOwner, ``accOwner_agree), (``accLamports, ``accLamports_agree),
   (``accDataLen, ``accDataLen_agree)].findSome? fun (k, v) =>
     if fn.isConstOf k then some v else none
private def agreeOnWriteLem? (s₂ : Expr) : MetaM (Option Name) := do
  let s₂ := (← withReducible (whnf s₂)).consumeMData
  let fn := s₂.getAppFn
  if fn.isConstOf ``SvmState.writeU8 then return some ``AgreeOn_writeU8
  else if fn.isConstOf ``SvmState.writeU64 then return some ``AgreeOn_writeU64
  else if fn.isConstOf ``SvmState.mk && s₂.getAppNumArgs > 0 then
    let memFn := (← withReducible (whnf (s₂.getArg! 0))).consumeMData.getAppFn
    return [(``memWriteU8, ``AgreeOn_memWriteU8), (``memWriteU64, ``AgreeOn_memWriteU64),
     (``memPatchRange, ``AgreeOn_memPatchRange)].findSome? fun (k, v) =>
       if memFn.isConstOf k then some v else none
  else return none

private partial def tryCloseAutoCongGoal : Nat → MVarId → TacticM Bool
  | 0, _ => return false
  | depth + 1, g => do
    setGoals [g]
    g.withContext do
      let tgt := (← instantiateMVars (← g.getType)).consumeMData
      if tgt.isFalse || !(← Meta.isProp tgt) then return false
      if ← g.assumptionCore then return true
      let tryList (gs : List MVarId) : TacticM Bool := do
        let mut dataGoals : List MVarId := []
        for sub in gs do
          if !(← sub.isAssigned) then
            let st := (← instantiateMVars (← sub.getType)).consumeMData
            if !(← Meta.isProp st) then
              dataGoals := dataGoals ++ [sub]
            else if !(← tryCloseAutoCongGoal depth sub) then
              return false
        for dg in dataGoals do
          if !(← dg.isAssigned) then return false
        return true
      let tryApply (lem : Name) (rev : Bool := false) : TacticM Bool := do
        let s ← saveState
        try
          let gs ← g.apply (mkConst lem)
          if ← tryList (if rev then gs.reverse else gs) then return true
        catch _ => pure ()
        restoreState s
        return false
      let tryTac (tac : TacticM Unit) : TacticM Bool := do
        let s ← saveState
        try
          tac
          if (← getGoals).isEmpty then return true
        catch _ => pure ()
        restoreState s
        return false
      if tgt.isAppOfArity ``And 2 then
        return (← tryList (← g.apply (mkConst ``And.intro)))
      if tgt.isAppOf ``HasSpan then
        if ← tryTac (do
          setGoals (← g.apply (mkConst ``HasSpan.of_mem))
          evalTactic (← `(tactic| try assumption))
          if !(← getGoals).isEmpty then
            evalTactic (← `(tactic| simp +zetaDelta only [SvmFootprint.span, SvmFootprint.union,
              List.mem_append, List.mem_cons, List.not_mem_nil, true_or, or_true]))) then return true
        if ← tryApply ``HasSpan.self then return true
      if tgt.isAppOf ``Not then
        if ← tryApply ``not_inFootprintMem_span1_of_ne then return true
        if ← tryApply ``SpanDisjointList.not_in then return true
      if tgt.isAppOfArity ``Ne 3 then
        if ← tryTac (evalTactic (← `(tactic| exact Ne.symm (by assumption)))) then return true
      if tgt.isAppOf ``AgreeOn then
        let hasHyp (c : Name) : TacticM Bool := do
          return (← getLCtx).any fun d => !d.isImplementationDetail && d.type.consumeMData.isAppOf c
        if (← hasHyp ``AgreeOn) && (← tryApply ``AgreeOn_symm true) then return true
        let args := tgt.getAppArgs
        if let some s₂ := args[2]? then
          if let some wLem := ← agreeOnWriteLem? s₂ then
            if ← tryApply wLem then return true
        if let some s₁ := args[1]? then
          if let some wLem := ← agreeOnWriteLem? s₁ then
            let sSym ← saveState
            try
              if let [symG] ← g.apply (mkConst ``AgreeOn_symm) then
                setGoals [symG]
                if ← symG.withContext (do tryList (← symG.apply (mkConst wLem))) then return true
            catch _ => pure ()
            restoreState sSym
        if (← hasHyp ``WritesWithin) && (← tryApply ``AgreeOn_of_writesWithin_meta true) then
          return true
      if tgt.isAppOfArity ``LE.le 4 || tgt.isAppOfArity ``LT.lt 4 then
        if ← tryTac Lean.Elab.Tactic.Omega.omegaDefault then return true
      if let some (_, lhs, rhs) := tgt.eq? then
        let lhs := lhs.consumeMData
        let rhs := rhs.consumeMData
        let sR ← saveState
        try
          if ← withReducible (isDefEq lhs rhs) then
            g.assign (← Meta.mkEqRefl rhs)
            return true
        catch _ => pure ()
        restoreState sR
        let lhsFn := (← withReducible (whnf lhs)).consumeMData.getAppFn
        if let some lem := agLemForFn? lhsFn then
          if ← tryApply lem true then return true
          if ← tryApply lem false then return true
          let sC ← saveState
          try
            let gs ← g.apply (mkConst lem)
            let spanOk ← gs.anyM fun sub => do
              let st := (← instantiateMVars (← sub.getType)).consumeMData
              if st.isAppOf ``HasSpan then
                try
                  let _ ← sub.apply (mkConst ``HasSpan.self)
                  return true
                catch _ => return false
              else return false
            if spanOk && (← tryList gs) then return true
          catch _ => pure ()
          restoreState sC
        else if !(← inferType lhs).isConstOf ``SvmState then
          let sCon ← saveState
          try
            evalTactic (← `(tactic| congr 1))
            let gs ← getGoals
            if !gs.isEmpty && gs != [g] then
              if ← tryList gs then return true
          catch _ => pure ()
          restoreState sCon
      return false

/-- Discharge `f s₁ = f s₂` goals from `AgreeOn F s₁ s₂` or disjoint write hypotheses,
    preserving any sibling goals in the tactic state. -/
elab "svm_autocong" : tactic => do
  let s0 ← saveState
  match ← getGoals with
  | [] => throwError "svm_autocong: no goals to be solved"
  | g :: rest =>
    if !(← tryCloseAutoCongGoal 16 g) then
      restoreState s0
      throwError "svm_autocong: could not close goal via SvmFootprint congruence"
    setGoals rest

/-- Verify in `CommandElabM` that theorem/lemma `id` elaborates cleanly with standard axioms. -/
elab "#autocong_check " id:ident : command => do
  let nm ← liftCoreM <| Elab.realizeGlobalConstNoOverloadWithInfo id
  let info ← getConstInfo nm
  let axs ← collectAxioms nm
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let bad := axs.filter (fun a => !allowed.contains a)
  if !bad.isEmpty then
    throwError "#autocong_check {nm}: disallowed axioms {bad.toList}"
  logInfo m!"[AutoCong PASSED] `{nm}` : {info.type}"

/-! ### 5. Self-Tests & Congruence Demos -/

theorem demo_agreeOn_u64_and_pubkey (F : SvmFootprint) (s₁ s₂ : SvmState)
    (p q : Ptr) (hp : (p, 8) ∈ F.memSpans) (hq : (q, 32) ∈ F.memSpans)
    (hNWp : p.toNat + 8 ≤ 2 ^ 64) (hNWq : q.toNat + 32 ≤ 2 ^ 64) (hAg : AgreeOn F s₁ s₂) :
    s₁.readU64 p + (readPubkey s₁ q).w0 = s₂.readU64 p + (readPubkey s₂ q).w0 := by svm_autocong
theorem demo_writeU64_disjoint_accFields (s : SvmState) (acc wAddr val : UInt64)
    (hNWw : wAddr.toNat + 8 ≤ 2 ^ 64) (hNWlam : (acc + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64)
    (hNWkey : (AccountView.keyPtr acc).toNat + 32 ≤ 2 ^ 64)
    (hDisjLam : wAddr.toNat + 8 ≤ (acc + ABI.accLamportsOffset).toNat ∨
                (acc + ABI.accLamportsOffset).toNat + 8 ≤ wAddr.toNat)
    (hDisjKey : wAddr.toNat + 8 ≤ (AccountView.keyPtr acc).toNat ∨
                (AccountView.keyPtr acc).toNat + 32 ≤ wAddr.toNat) :
    let s' := { s with mem := memWriteU64 s.mem wAddr val }
    accLamports s acc = accLamports s' acc ∧ accKey s acc = accKey s' acc := by
  let F : SvmFootprint := (SvmFootprint.span (acc + ABI.accLamportsOffset) 8).union
    (SvmFootprint.span (AccountView.keyPtr acc) 32)
  have hAg : AgreeOn F s { s with mem := memWriteU64 s.mem wAddr val } :=
    AgreeOn_memWriteU64 s wAddr val hNWw (SpanDisjointList.not_in (fun p hp => by
      simp only [F, SvmFootprint.union, SvmFootprint.span, List.mem_append, List.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact hDisjLam
      · exact hDisjKey))
  exact ⟨by svm_autocong, by svm_autocong⟩
theorem witness_agreeOn_decide :
    let F : SvmFootprint := (SvmFootprint.span 0x100 8).union { readsSlot := true }
    let s₁ : SvmState := { SvmState.empty with slot := 77 }
    let s₂ := { s₁ with mem := memWriteU64 s₁.mem 0x200 999 }
    (F.readsSlot && !F.readsLinked && (0x200 + 8 ≤ 0x100 || 0x100 + 8 ≤ 0x200)) = true ∧
    s₂.slot = 77 := by decide +kernel
theorem demo_writeU8_and_sibling_regression (F : SvmFootprint) (s t : SvmState)
    (p q r : Ptr) (v : UInt8) (hp : (p, 1) ∈ F.memSpans) (hne : p ≠ r)
    (hDisj : ¬ InFootprintMem F.memSpans q) (hAg : AgreeOn (SvmFootprint.span p 1) s t) :
    (s.readU8 p = t.readU8 p ∧ s.readU8 p = (s.writeU8 q v).readU8 p ∧
     s.readU8 p = (s.writeU8 r v).readU8 p ∧ (fun x => x) (s.readU8 p) = s.readU8 p) ∧ True := by
  have a : True := trivial
  constructor
  · svm_autocong
  · exact a
example (s : SvmState) (p : Ptr) (v : UInt8) : True := by
  fail_if_success (have _ : s.readU8 p = (s.writeU8 p v).readU8 p := by svm_autocong)
  exact (fun _ _ _ => trivial) s p v
theorem auditReverse (s : SvmState) (p q : Ptr) (v : UInt8) (hne : p ≠ q) :
    (s.writeU8 q v).readU8 p = s.readU8 p := by svm_autocong
theorem auditBetaWrite (s : SvmState) (p q : Ptr) (v : UInt8) (hne : p ≠ q) :
    s.readU8 p = ((fun x => x) (s.writeU8 q v)).readU8 p := by svm_autocong
theorem auditLocalWrite (s : SvmState) (p q : Ptr) (v : UInt8) (hne : p ≠ q) :
    s.readU8 p = (s.writeU8 q v).readU8 p := by
  let t := s.writeU8 q v
  change s.readU8 p = t.readU8 p
  svm_autocong
#autocong_check demo_agreeOn_u64_and_pubkey
#autocong_check demo_writeU64_disjoint_accFields
#autocong_check demo_writeU8_and_sibling_regression
#autocong_check auditReverse
#autocong_check auditBetaWrite
#autocong_check auditLocalWrite
end LeanSVM.Verify.AutoCong
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM
  (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.AutoCong.")