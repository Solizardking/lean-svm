/-
  LeanSVM.Verify.SepHeapIris
  Iris-Lean (`leanprover-community/iris-lean` v4.36.0) integration for `SepHeap.HeapPred`:
  - `BIBase HeapPred` / `COFE HeapPred` / `BI HeapPred` instances whose entailment, `emp`, `∗` and
    `-∗` are literally `SepHeap.entails` / `emp` / `sep` / `wand`, with the BI laws discharged by
    the existing `SepHeap` algebra (`sep_mono`, `sep_comm`, `sep_assoc`, `sep_emp_left`, `wand_adj`).
  - `HeapPred` is a classical (non-affine) separation logic: `heapPred_not_biAffine`.
  - MoSeL proof-mode demos (`iintro`, `iframe`, `isplitl`, `isplitr`, `iapply`, `icombine`, ...).
  - `demo_3acct_cpi_sep_frame_mosel`: the 3-account CPI separation frame of `SepHeap.lean` with all
    `sep_assoc` / `sep_comm` / `sep_mono` plumbing replaced by MoSeL.

  Deliberately an explicit leaf (NOT imported by `LeanSVM.Verify` / `LeanSVM`): Iris declares
  global tokens such as `[#`, `∗` and `-∗`, which would break `[#[...]` array literals (e.g.
  `Examples/Issue47Regression.lean`) in every downstream importer of the root module. Build with
  `lake build LeanSVM.Verify.SepHeapIris`.
-/
import Iris.BI
import Iris.ProofMode
import LeanSVM.Verify.SepHeap

set_option autoImplicit false

namespace LeanSVM.Verify.SepHeapIris

open LeanSVM LeanSVM.Verify Iris Iris.BI
open LeanSVM.Verify.SepHeap (PartialHeap HeapPred HeapEmpty HeapSingleton HeapDisjoint HeapUnion
  ptsTo ptsToPred restrictToDom)

/-! ### 1. `BIBase` / `COFE` / `BI` instances for `HeapPred` -/

/-- BI connectives of `HeapPred`: the spatial fragment is exactly the `SepHeap` one. -/
instance heapPredBIBase : BIBase HeapPred where
  Entails := SepHeap.entails
  emp := SepHeap.emp
  pure φ := fun _ => φ
  and P Q := fun h => P h ∧ Q h
  or P Q := fun h => P h ∨ Q h
  imp P Q := fun h => P h → Q h
  sForall Ψ := fun h => ∀ p, Ψ p → p h
  sExists Ψ := fun h => ∃ p, Ψ p ∧ p h
  sep := SepHeap.sep
  wand := SepHeap.wand
  persistently P := fun _ => P HeapEmpty
  later P := P

/-- `HeapPred` carries the discrete (Leibniz) COFE. -/
instance heapPredCOFE : COFE HeapPred := COFE.ofDiscrete _

/-- `HeapPred` is a BI: every spatial law is the corresponding `SepHeap` theorem. -/
instance heapPredBI : BI HeapPred where
  entails_refl := SepHeap.entails_refl _
  entails_trans := SepHeap.entails_trans
  equiv_iff := ⟨fun h => h ▸ ⟨SepHeap.entails_refl _, SepHeap.entails_refl _⟩,
    fun ⟨h₁, h₂⟩ => funext fun σ => propext ⟨h₁ σ, h₂ σ⟩⟩
  and_ne := ⟨fun _ _ _ h₁ _ _ h₂ => congr (congrArg _ h₁) h₂⟩
  or_ne := ⟨fun _ _ _ h₁ _ _ h₂ => congr (congrArg _ h₁) h₂⟩
  imp_ne := ⟨fun _ _ _ h₁ _ _ h₂ => congr (congrArg _ h₁) h₂⟩
  sep_ne := ⟨fun _ _ _ h₁ _ _ h₂ => congr (congrArg _ h₁) h₂⟩
  wand_ne := ⟨fun _ _ _ h₁ _ _ h₂ => congr (congrArg _ h₁) h₂⟩
  persistently_ne := ⟨fun _ _ _ h => congrArg _ h⟩
  later_ne := ⟨fun _ _ _ h => congrArg _ h⟩
  sForall_ne h := congrArg _ (liftRel_eq.mp h)
  sExists_ne h := congrArg _ (liftRel_eq.mp h)
  pure_intro hφ _ _ := hφ
  pure_elim' hP σ hφ := hP hφ σ trivial
  and_elim_l _ hPQ := hPQ.1
  and_elim_r _ hPQ := hPQ.2
  and_intro hQ hR σ hP := ⟨hQ σ hP, hR σ hP⟩
  or_intro_l _ hP := Or.inl hP
  or_intro_r _ hQ := Or.inr hQ
  or_elim hP hQ σ hPQ := hPQ.elim (hP σ) (hQ σ)
  imp_intro hPQ σ hP hQ := hPQ σ ⟨hP, hQ⟩
  imp_elim hPQ σ hPQ' := hPQ σ hPQ'.1 hPQ'.2
  sForall_intro hΨ σ hP p hp := hΨ p hp σ hP
  sForall_elim hp _ hΨ := hΨ _ hp
  sExists_intro hp _ hP := ⟨_, hp, hP⟩
  sExists_elim hΦ σ hE := hE.elim fun p hp => hΦ p hp.1 σ hp.2
  sep_mono := SepHeap.sep_mono
  emp_sep := ⟨fun σ hP => (SepHeap.sep_emp_left _ σ).mp hP, fun σ hP => (SepHeap.sep_emp_left _ σ).mpr hP⟩
  sep_symm := SepHeap.sep_comm _ _
  sep_assoc_l := SepHeap.sep_assoc _ _ _
  wand_intro := SepHeap.wand_intro
  wand_elim := (SepHeap.wand_adj _ _ _).mpr
  persistently_mono hPQ _ hP := hPQ HeapEmpty hP
  persistently_idem_2 _ hP := hP
  persistently_emp_2 _ _ := rfl
  persistently_and_2 _ hPQ := hPQ
  persistently_absorb_l _ hPQ := hPQ.elim fun _ h => h.elim fun _ h' => h'.2.2.1
  persistently_and_l σ hPQ :=
    ⟨HeapEmpty, σ, SepHeap.HeapDisjoint_empty_left σ, rfl, hPQ.1, hPQ.2⟩
  later_mono hPQ := hPQ
  later_intro _ hP := hP
  later_sForall_2 _ hΦ _ hp := hΦ _ ⟨_, rfl⟩ hp
  later_sExists_false _ hE := hE.elim fun _ hp => Or.inr ⟨_, ⟨_, rfl⟩, hp⟩
  later_sep := ⟨fun _ hP => hP, fun _ hP => hP⟩
  later_persistently := ⟨fun _ hP => hP, fun _ hP => hP⟩
  later_false_em _ hP := Or.inr fun _ => hP

/-- Points-to notation inside `iprop(...)`: `k ↦ a` is `SepHeap.ptsTo k a`. -/
scoped syntax:52 term:53 " ↦ " term:53 : term

macro_rules
  | `(iprop($k ↦%$tk $a)) => `($(BI.wrapIprop tk ``SepHeap.ptsTo) $k $a)

delab_rule SepHeap.ptsTo
  | `($_ $k $a) => `(iprop($k ↦ $a))

/-! ### 2. Bridge to `SepHeap` & Non-Affinity -/

theorem sep_eq (P Q : HeapPred) : iprop(P ∗ Q) = SepHeap.sep P Q := rfl

theorem wand_eq (P Q : HeapPred) : iprop(P -∗ Q) = SepHeap.wand P Q := rfl

theorem emp_eq : (iprop(emp) : HeapPred) = SepHeap.emp := rfl

/-- Adequacy bridge: an Iris entailment (e.g. one proved in MoSeL) transports satisfaction on
    any concrete heap, such as `Chain.accts`. -/
theorem sat_mono {P Q : HeapPred} (hPQ : P ⊢ Q) {σ : PartialHeap} (hP : P σ) : Q σ := hPQ σ hP

/-- Iris entailment over `HeapPred` is exactly `SepHeap.entails`. -/
theorem entails_iff (P Q : HeapPred) : (P ⊢ Q) ↔ SepHeap.entails P Q := Iff.rfl

/-- `HeapPred` is a classical (linear) separation logic: `True ⊢ emp` fails on a singleton heap,
    so there is NO `BIAffine HeapPred` instance and resources cannot be silently dropped. -/
theorem heapPred_not_biAffine : ¬ BIAffine HeapPred := fun hA => by
  let a : ChainAcct := { key := Pubkey.zero, owner := Pubkey.zero, lamports := 0, data := ByteArray.empty }
  have hEmp : HeapSingleton Pubkey.zero a = HeapEmpty := (hA.affine iprop(True)).affine _ trivial
  have hNone := congrFun hEmp Pubkey.zero
  simp [HeapSingleton, HeapEmpty] at hNone

/-! ### 3. Points-To Proof-Mode Instances -/

/-- `icombine H₁ H₂ gives %hne`: two separated points-to facts yield key distinctness while both
    hypotheses stay in the spatial context. -/
instance ptsTo_combineSepGives (k₁ k₂ : Pubkey) (a₁ a₂ : ChainAcct) :
    ProofMode.CombineSepGives iprop(k₁ ↦ a₁) iprop(k₂ ↦ a₂) iprop(⌜k₁ ≠ k₂⌝) where
  combine_sep_gives _ hSep := SepHeap.sep_ptsTo_ne hSep

/-- `ptsToPred` is an existential points-to with a pure side condition. -/
theorem ptsToPred_iff (k : Pubkey) (p : ChainAcct → Prop) :
    ptsToPred k p ⊣⊢ ∃ a, k ↦ a ∧ ⌜p a⌝ :=
  ⟨fun _ ⟨a, hEq, hp⟩ => ⟨_, ⟨a, rfl⟩, hEq, hp⟩,
   fun _ ⟨_, ⟨a, hEq⟩, hσ⟩ => ⟨a, (hEq ▸ hσ).1, (hEq ▸ hσ).2⟩⟩

theorem ptsTo_pair_intro {k₁ k₂ : Pubkey} (a₁ a₂ : ChainAcct) (hne : k₁ ≠ k₂) :
    iprop(k₁ ↦ a₁ ∗ k₂ ↦ a₂) (HeapUnion (HeapSingleton k₁ a₁) (HeapSingleton k₂ a₂)) := by
  refine ⟨_, _, fun k => ?_, rfl, rfl, rfl⟩
  by_cases hk : k = k₁
  · exact Or.inr (by simp [HeapSingleton, hk, hne])
  · exact Or.inl (by simp [HeapSingleton, hk])

/-- Footprint update for a two-account callee: if the successor heap `σ'` stores `a₁'` / `a₂'` at
    the two owned keys, the restriction of `σ'` to the owned footprint is the updated pair. -/
theorem ptsTo_pair_restrict {k₁ k₂ : Pubkey} {a₁ a₂ a₁' a₂' : ChainAcct} {σ σ' : PartialHeap}
    (hσ : iprop(k₁ ↦ a₁ ∗ k₂ ↦ a₂) σ) (h₁ : σ' k₁ = some a₁') (h₂ : σ' k₂ = some a₂') :
    iprop(k₁ ↦ a₁' ∗ k₂ ↦ a₂') (restrictToDom σ' σ) := by
  have hne := SepHeap.sep_ptsTo_ne hσ
  obtain ⟨_, _, _, rfl, rfl, rfl⟩ := hσ
  rw [SepHeap.restrictToDom_pair_eq σ' k₁ k₂ a₁ a₂ a₁' a₂' h₁ h₂]
  exact ptsTo_pair_intro a₁' a₂' hne

/-! ### 4. MoSeL Proof-Mode Demonstrations -/

theorem mosel_sep_comm (P Q : HeapPred) : P ∗ Q ⊢ Q ∗ P := by
  iintro ⟨HP, HQ⟩
  isplitl [HQ]
  · iexact HQ
  · iexact HP

/-- `iframe` solves arbitrary associativity / commutativity rearrangements in one step. -/
theorem mosel_sep_rotate (P Q R S : HeapPred) : ((P ∗ Q) ∗ R) ∗ S ⊢ S ∗ (R ∗ Q) ∗ P := by
  iintro ⟨⟨⟨HP, HQ⟩, HR⟩, HS⟩
  iframe

theorem mosel_wand_apply (P Q : HeapPred) : P ∗ (P -∗ Q) ⊢ Q := by
  iintro ⟨HP, HPQ⟩
  iapply HPQ $$ HP

/-- Frame rule: a Lean-level entailment is applied under an arbitrary frame `R`. -/
theorem mosel_frame_rule {P Q : HeapPred} (R : HeapPred) (hPQ : P ⊢ Q) : P ∗ R ⊢ Q ∗ R := by
  iintro ⟨HP, HR⟩
  isplitr [HR]
  · iapply hPQ $$ HP
  · iexact HR

theorem mosel_wand_trans (P Q R : HeapPred) : (P -∗ Q) ∗ (Q -∗ R) ⊢ P -∗ R := by
  iintro ⟨HPQ, HQR⟩ HP
  iapply HQR
  iapply HPQ $$ HP

theorem mosel_wand_curry (P Q R : HeapPred) : (P ∗ Q -∗ R) ⊢ P -∗ Q -∗ R := by
  iintro HPQR HP HQ
  iapply HPQR
  isplitl [HP]
  · iexact HP
  · iexact HQ

theorem mosel_sep_or_distrib (P Q R : HeapPred) : (P ∨ Q) ∗ R ⊢ (P ∗ R) ∨ (Q ∗ R) := by
  iintro ⟨(HP | HQ), HR⟩
  · ileft
    iframe
  · iright
    iframe

theorem mosel_sep_exists {α : Type} (Φ : α → HeapPred) (R : HeapPred) :
    (∃ x, Φ x) ∗ R ⊢ ∃ x, R ∗ Φ x := by
  iintro ⟨⟨%x, HΦ⟩, HR⟩
  iexists x
  iframe

/-- Weakening the refinement of a `ptsToPred` cell under a frame, via `ptsToPred_iff`. -/
theorem mosel_ptsToPred_mono (k : Pubkey) (p q : ChainAcct → Prop) (R : HeapPred)
    (hpq : ∀ a, p a → q a) : ptsToPred k p ∗ R ⊢ R ∗ ptsToPred k q := by
  iintro ⟨Hk, HR⟩
  icases (ptsToPred_iff k p).1 $$ Hk with ⟨%a, Hk⟩
  iframe HR
  iapply (ptsToPred_iff k q).2
  iexists a
  isplit
  · icases Hk with ⟨Hk, -⟩
    iexact Hk
  · icases Hk with ⟨-, %hp⟩
    ipureintro
    exact hpq a hp

/-- A key is owned at most once: no `k₁ ≠ k₂` side condition is ever stated by hand. -/
theorem mosel_ptsTo_exclusive (k : Pubkey) (a b : ChainAcct) : k ↦ a ∗ k ↦ b ⊢ False := by
  iintro ⟨Ha, Hb⟩
  icombine Ha Hb gives %hne
  exact absurd rfl hne

/-- All three pairwise key-distinctness facts of a 3-account footprint, read off from `∗`. -/
theorem mosel_3acct_distinct (k₁ k₂ k₃ : Pubkey) (a₁ a₂ a₃ : ChainAcct) :
    (k₁ ↦ a₁ ∗ k₂ ↦ a₂) ∗ k₃ ↦ a₃ ⊢ ⌜k₁ ≠ k₃ ∧ k₂ ≠ k₃ ∧ k₁ ≠ k₂⌝ := by
  iintro ⟨⟨H1, H2⟩, H3⟩
  icombine H1 H3 gives %h13
  icombine H2 H3 gives %h23
  icombine H1 H2 gives %h12
  ipureintro
  exact ⟨h13, h23, h12⟩

/-! ### 5. CPI Frame Rule in Entailment Form -/

/-- Weakest precondition of a heap transition relation: `Q` holds in EVERY `step` successor. -/
def wpStep (step : PartialHeap → PartialHeap → Prop) (Q : HeapPred) : HeapPred :=
  fun σ => ∀ σ', step σ σ' → Q σ'

theorem wpStep_mono {step : PartialHeap → PartialHeap → Prop} {Q Q' : HeapPred} (hQ : Q ⊢ Q') :
    wpStep step Q ⊢ wpStep step Q' :=
  fun _ hwp σ' hStep => hQ σ' (hwp σ' hStep)

/-- `SepHeap.cpi_sep_frame` as an entailment usable with `iapply`: a local CPI spec `{P} step {Q}`
    frames any disjoint `R`. -/
theorem cpi_wp_frame {step : PartialHeap → PartialHeap → Prop} {P Q : HeapPred} (R : HeapPred)
    (hSpec : SepHeap.CpiSubHeapSpec step P Q) : P ∗ R ⊢ wpStep step iprop(Q ∗ R) :=
  fun _ hPR _ hStep => SepHeap.cpi_sep_frame hSpec hPR hStep

/-- MoSeL picks the callee footprint `P` out of the middle of the caller's resources and frames
    BOTH remaining resources across the CPI, then reorders the postcondition. -/
theorem mosel_cpi_frame_middle {step : PartialHeap → PartialHeap → Prop} {P Q : HeapPred}
    (R₁ R₂ : HeapPred) (hSpec : SepHeap.CpiSubHeapSpec step P Q) :
    R₁ ∗ P ∗ R₂ ⊢ wpStep step iprop(R₂ ∗ Q ∗ R₁) := by
  iintro ⟨HR1, HP, HR2⟩
  iapply wpStep_mono (Q := iprop(Q ∗ R₁ ∗ R₂))
  · iintro ⟨HQ, HR1, HR2⟩
    iframe
  · iapply cpi_wp_frame iprop(R₁ ∗ R₂) hSpec
    iframe

/-! ### 6. 3-Account CPI Separation Frame via MoSeL -/

/-- **DEMO (`demo_3acct_cpi_sep_frame_mosel`)**: same statement as
    `SepHeap.demo_3acct_cpi_sep_frame` (checked by `rfl` below). Key distinctness is
    `mosel_3acct_distinct`, the error branch and the final `∗` reordering are MoSeL one-liners, and
    the only model-level step left is the callee footprint update `ptsTo_pair_restrict`. -/
theorem demo_3acct_cpi_sep_frame_mosel (c : Chain) (progId vault auth untouched : Pubkey)
    (v v' a u : ChainAcct) (entrypoint : Ptr → SolanaM Unit)
    (signers : List Pubkey) (ix : ByteArray) (hCpi : VerifyCpiHandler)
    (hPre : iprop((vault ↦ v ∗ auth ↦ a) ∗ untouched ↦ u) c.accts)
    (hPost : ∀ sPost,
      let metas := [{ key := vault, isWritable := true },
                    { key := auth, isWritable := false }]
      entrypoint ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost →
      (commitTx c metas signers sPost).accts vault = some v' ∧
      (commitTx c metas signers sPost).accts auth = some a) :
    let metas := [{ key := vault, isWritable := true },
                  { key := auth, isWritable := false }]
    let c' := executeChainTxnWithCpi c progId entrypoint metas signers ix hCpi
    vault ≠ untouched ∧ auth ≠ untouched ∧ vault ≠ auth ∧
    iprop(((vault ↦ v' ∗ auth ↦ a) ∨ (vault ↦ v ∗ auth ↦ a)) ∗ untouched ↦ u) c'.accts ∧
    c'.accts untouched = some u := by
  have hFrame := SepHeap.cpi_sep_frame_executeChainTxnWithCpi c progId entrypoint _ signers ix hCpi
    iprop(vault ↦ v ∗ auth ↦ a) iprop((vault ↦ v' ∗ auth ↦ a) ∨ (vault ↦ v ∗ auth ↦ a))
    iprop(untouched ↦ u) hPre
    (fun hP _ sPost _ _ hVA hRun => ⟨fun m hm hw => ?_,
      Or.inl (ptsTo_pair_restrict hVA (hPost sPost hRun).1 (hPost sPost hRun).2)⟩)
    ((entails_iff _ _).mp (by
      iintro HVA
      iright
      iexact HVA))
  · obtain ⟨hvu, hau, hva⟩ := mosel_3acct_distinct vault auth untouched v a u _ hPre
    exact ⟨hvu, hau, hva, hFrame, SepHeap.sep_ptsTo_lookup (mosel_sep_comm _ _ _ hFrame)⟩
  · rcases List.mem_cons.mp hm with rfl | hm
    · exact SepHeap.sep_ptsTo_lookup hVA ▸ rfl
    · cases List.mem_singleton.mp hm ▸ hw

/-- The MoSeL demo proves literally the statement of the manual `SepHeap` demo. -/
example : @demo_3acct_cpi_sep_frame_mosel = @SepHeap.demo_3acct_cpi_sep_frame := rfl

end LeanSVM.Verify.SepHeapIris

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM
  (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.SepHeapIris.")
