/-
  LeanSVM.Verify.SepHeap
  True Iris/Bedrock2 Separation Logic (`P ∗ Q`, `P -∗ Q`, `emp`, `k ↦ a`, `⊢ₕ`) over
  `PartialHeap := Pubkey → Option ChainAcct`:
  - Complete BI algebra (`sep_comm`, `sep_assoc`, `sep_emp_left/right`, `sep_mono`,
    `wand_intro`, `wand_elim`, `wand_adj`, `sep_ptsTo_ne`)
  - Ownership-transferring CPI Frame Rules (`cpi_sep_frame`, `cpi_sep_frame_commitTx`,
    `cpi_sep_frame_executeChainTxnWithCpi`)
  - 3-account CPI framing demos with zero manual `k₁ ≠ k₂` boilerplate.
-/
import LeanSVM.Verify.ChainExt
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace LeanSVM.Verify.SepHeap

open LeanSVM LeanSVM.Verify

/-! ### 1. `PartialHeap` Algebra & BI Separation Logic Connectives -/

/-- Partial ownership map from Solana `Pubkey` to `ChainAcct`. -/
abbrev PartialHeap : Type := Pubkey → Option ChainAcct

/-- Predicate over partial account heaps. -/
abbrev HeapPred : Type := PartialHeap → Prop

def HeapEmpty : PartialHeap := fun _ => none

def HeapSingleton (k : Pubkey) (a : ChainAcct) : PartialHeap :=
  fun k' => if k' == k then some a else none

def HeapDisjoint (h₁ h₂ : PartialHeap) : Prop :=
  ∀ k : Pubkey, h₁ k = none ∨ h₂ k = none

def HeapUnion (h₁ h₂ : PartialHeap) : PartialHeap :=
  fun k => match h₁ k with | some a => some a | none => h₂ k

def emp : HeapPred := fun h => h = HeapEmpty

def ptsTo (k : Pubkey) (a : ChainAcct) : HeapPred :=
  fun h => h = HeapSingleton k a

def ptsToPred (k : Pubkey) (p : ChainAcct → Prop) : HeapPred :=
  fun h => ∃ a, h = HeapSingleton k a ∧ p a

def sep (P Q : HeapPred) : HeapPred :=
  fun h => ∃ h₁ h₂, HeapDisjoint h₁ h₂ ∧ h = HeapUnion h₁ h₂ ∧ P h₁ ∧ Q h₂

def wand (P Q : HeapPred) : HeapPred :=
  fun h => ∀ h', HeapDisjoint h h' → P h' → Q (HeapUnion h h')

def entails (P Q : HeapPred) : Prop :=
  ∀ h : PartialHeap, P h → Q h

scoped infixr:35 " ∗ " => sep
scoped infixr:25 " -∗ " => wand
scoped infix:55 " ↦ " => ptsTo
scoped infix:20 " ⊢ₕ " => entails

/-! ### 2. `HeapDisjoint` & `HeapUnion` Algebraic Laws -/

theorem HeapDisjoint_symm {h₁ h₂ : PartialHeap} (h : HeapDisjoint h₁ h₂) :
    HeapDisjoint h₂ h₁ :=
  fun k => (h k).symm

theorem HeapDisjoint_empty_left (h : PartialHeap) : HeapDisjoint HeapEmpty h :=
  fun _ => Or.inl rfl

theorem HeapDisjoint_empty_right (h : PartialHeap) : HeapDisjoint h HeapEmpty :=
  fun _ => Or.inr rfl

theorem HeapUnion_empty_left (h : PartialHeap) : HeapUnion HeapEmpty h = h := rfl

theorem HeapUnion_empty_right (h : PartialHeap) : HeapUnion h HeapEmpty = h := by
  funext k
  unfold HeapUnion HeapEmpty
  cases h k with
  | none => rfl
  | some _ => rfl

theorem HeapUnion_comm {h₁ h₂ : PartialHeap} (hd : HeapDisjoint h₁ h₂) :
    HeapUnion h₁ h₂ = HeapUnion h₂ h₁ := by
  funext k
  unfold HeapUnion
  rcases hd k with h1 | h2
  · rw [h1]
    exact match h₂ k with | none => rfl | some _ => rfl
  · rw [h2]
    exact match h₁ k with | none => rfl | some _ => rfl

theorem HeapUnion_assoc (h₁ h₂ h₃ : PartialHeap) :
    HeapUnion (HeapUnion h₁ h₂) h₃ = HeapUnion h₁ (HeapUnion h₂ h₃) := by
  funext k
  unfold HeapUnion
  exact match h₁ k with | none => rfl | some _ => rfl

theorem HeapDisjoint_union_left {h₁ h₂ h₃ : PartialHeap} :
    HeapDisjoint (HeapUnion h₁ h₂) h₃ ↔ HeapDisjoint h₁ h₃ ∧ HeapDisjoint h₂ h₃ := by
  constructor
  · intro h
    refine ⟨fun k => ?_, fun k => ?_⟩
    · cases h1 : h₁ k with
      | none => exact Or.inl rfl
      | some _ => exact (h k).elim (fun hu => by simp [HeapUnion, h1] at hu) Or.inr
    · cases h1 : h₁ k with
      | none => exact (h k).elim (fun hu => Or.inl (by simpa [HeapUnion, h1] using hu)) Or.inr
      | some _ => exact (h k).elim (fun hu => by simp [HeapUnion, h1] at hu) Or.inr
  · rintro ⟨h13, h23⟩ k
    cases h1 : h₁ k with
    | none => simpa [HeapUnion, h1] using h23 k
    | some _ => exact (h13 k).elim (fun hn => absurd h1 (by simp [hn])) Or.inr

theorem HeapDisjoint_union_right {h₁ h₂ h₃ : PartialHeap} :
    HeapDisjoint h₁ (HeapUnion h₂ h₃) ↔ HeapDisjoint h₁ h₂ ∧ HeapDisjoint h₁ h₃ :=
  ⟨fun h => have hL := HeapDisjoint_union_left.mp (HeapDisjoint_symm h)
    ⟨HeapDisjoint_symm hL.1, HeapDisjoint_symm hL.2⟩,
   fun ⟨h12, h13⟩ => HeapDisjoint_symm
    (HeapDisjoint_union_left.mpr ⟨HeapDisjoint_symm h12, HeapDisjoint_symm h13⟩)⟩

/-! ### 3. Complete BI / Separation Logic Algebra -/

theorem entails_refl (P : HeapPred) : P ⊢ₕ P := fun _ h => h

theorem entails_trans {P Q R : HeapPred} (h1 : P ⊢ₕ Q) (h2 : Q ⊢ₕ R) : P ⊢ₕ R :=
  fun h hp => h2 h (h1 h hp)

theorem sep_comm_iff (P Q : HeapPred) (h : PartialHeap) : (P ∗ Q) h ↔ (Q ∗ P) h := by
  constructor
  · rintro ⟨h₁, h₂, hd, rfl, hp, hq⟩
    exact ⟨h₂, h₁, HeapDisjoint_symm hd, HeapUnion_comm hd, hq, hp⟩
  · rintro ⟨h₁, h₂, hd, rfl, hq, hp⟩
    exact ⟨h₂, h₁, HeapDisjoint_symm hd, HeapUnion_comm hd, hp, hq⟩

theorem sep_comm (P Q : HeapPred) : (P ∗ Q) ⊢ₕ (Q ∗ P) :=
  fun h hp => (sep_comm_iff P Q h).mp hp

theorem sep_assoc_iff (P Q R : HeapPred) (h : PartialHeap) :
    ((P ∗ Q) ∗ R) h ↔ (P ∗ (Q ∗ R)) h := by
  constructor
  · rintro ⟨h₁₂, h₃, hd₁₂₃, rfl, ⟨h₁, h₂, hd₁₂, rfl, hp, hq⟩, hr⟩
    have hd := HeapDisjoint_union_left.mp hd₁₂₃
    exact ⟨h₁, HeapUnion h₂ h₃, HeapDisjoint_union_right.mpr ⟨hd₁₂, hd.1⟩,
      HeapUnion_assoc h₁ h₂ h₃, hp, ⟨h₂, h₃, hd.2, rfl, hq, hr⟩⟩
  · rintro ⟨h₁, h₂₃, hd₁₂₃, rfl, hp, ⟨h₂, h₃, hd₂₃, rfl, hq, hr⟩⟩
    have hd := HeapDisjoint_union_right.mp hd₁₂₃
    exact ⟨HeapUnion h₁ h₂, h₃, HeapDisjoint_union_left.mpr ⟨hd.2, hd₂₃⟩,
      (HeapUnion_assoc h₁ h₂ h₃).symm, ⟨h₁, h₂, hd.1, rfl, hp, hq⟩, hr⟩

theorem sep_assoc (P Q R : HeapPred) : ((P ∗ Q) ∗ R) ⊢ₕ (P ∗ (Q ∗ R)) :=
  fun h hp => (sep_assoc_iff P Q R h).mp hp

theorem sep_emp_left (P : HeapPred) (h : PartialHeap) : (emp ∗ P) h ↔ P h :=
  ⟨fun ⟨_, _, _, hEq, hEmp, hp⟩ => by
    rw [hEq, hEmp, HeapUnion_empty_left]
    exact hp,
   fun hp => ⟨HeapEmpty, h, HeapDisjoint_empty_left h, rfl, rfl, hp⟩⟩

theorem sep_emp_right (P : HeapPred) (h : PartialHeap) : (P ∗ emp) h ↔ P h := by
  rw [sep_comm_iff, sep_emp_left]

theorem sep_mono {P₁ P₂ Q₁ Q₂ : HeapPred} (hP : P₁ ⊢ₕ P₂) (hQ : Q₁ ⊢ₕ Q₂) :
    (P₁ ∗ Q₁) ⊢ₕ (P₂ ∗ Q₂) := by
  rintro h ⟨h₁, h₂, hd, rfl, hp, hq⟩
  exact ⟨h₁, h₂, hd, rfl, hP h₁ hp, hQ h₂ hq⟩

theorem wand_intro {P Q R : HeapPred} (hImp : (R ∗ P) ⊢ₕ Q) : R ⊢ₕ (P -∗ Q) :=
  fun hR hRsat hP hd hPsat => hImp (HeapUnion hR hP) ⟨hR, hP, hd, rfl, hRsat, hPsat⟩

theorem wand_modus_ponens {P Q : HeapPred} {h₁ h₂ : PartialHeap}
    (hw : (P -∗ Q) h₁) (hp : P h₂) (hd : HeapDisjoint h₁ h₂) : Q (HeapUnion h₁ h₂) :=
  hw h₂ hd hp

theorem wand_elim (P Q : HeapPred) : ((P -∗ Q) ∗ P) ⊢ₕ Q := by
  rintro h ⟨h₁, h₂, hd, rfl, hw, hp⟩
  exact hw h₂ hd hp

theorem wand_adj (P Q R : HeapPred) : ((R ∗ P) ⊢ₕ Q) ↔ (R ⊢ₕ (P -∗ Q)) :=
  ⟨wand_intro, fun hR h hRP => by
    rcases hRP with ⟨h₁, h₂, hd, rfl, hr, hp⟩
    exact hR h₁ hr h₂ hd hp⟩

theorem sep_ptsTo_ne {k₁ k₂ : Pubkey} {a₁ a₂ : ChainAcct} {h : PartialHeap}
    (hSep : ((k₁ ↦ a₁) ∗ (k₂ ↦ a₂)) h) : k₁ ≠ k₂ := by
  rcases hSep with ⟨_, _, hd, _, rfl, rfl⟩
  intro hEq
  subst hEq
  exact (hd k₁).elim (by simp [HeapSingleton]) (by simp [HeapSingleton])

theorem sep_ptsToPred_ne {k₁ k₂ : Pubkey} {p₁ p₂ : ChainAcct → Prop} {h : PartialHeap}
    (hSep : (ptsToPred k₁ p₁ ∗ ptsToPred k₂ p₂) h) : k₁ ≠ k₂ := by
  rcases hSep with ⟨h₁, h₂, hd, _, ⟨a₁, rfl, _⟩, ⟨a₂, rfl, _⟩⟩
  exact sep_ptsTo_ne ⟨HeapSingleton k₁ a₁, HeapSingleton k₂ a₂, hd, rfl, rfl, rfl⟩

theorem sep_ptsTo_frame_ne {k₁ k₂ : Pubkey} {a₁ a₂ : ChainAcct} {R : HeapPred} {h : PartialHeap}
    (hSep : ((k₁ ↦ a₁) ∗ ((k₂ ↦ a₂) ∗ R)) h) : k₁ ≠ k₂ := by
  rcases hSep with ⟨h₁, h₂₃, hd, rfl, rfl, ⟨h₂, h₃, hd₂₃, rfl, rfl, _⟩⟩
  have h12 := (HeapDisjoint_union_right.mp hd).1
  exact sep_ptsTo_ne ⟨HeapSingleton k₁ a₁, HeapSingleton k₂ a₂, h12, rfl, rfl, rfl⟩

theorem sep_ptsTo_lookup {k : Pubkey} {a : ChainAcct} {R : HeapPred} {h : PartialHeap}
    (hSep : ((k ↦ a) ∗ R) h) : h k = some a := by
  rcases hSep with ⟨h₁, h₂, _, rfl, rfl, _⟩
  simp [HeapUnion, HeapSingleton]

theorem sep_ptsTo_update {k : Pubkey} {a a' : ChainAcct} {R : HeapPred} {h : PartialHeap}
    (hSep : ((k ↦ a) ∗ R) h) :
    ((k ↦ a') ∗ R) (fun k' => if k' == k then some a' else h k') := by
  rcases hSep with ⟨_, h₂, hd, rfl, rfl, hr⟩
  refine ⟨HeapSingleton k a', h₂, fun k' => (hd k').elim (fun hL => Or.inl ?_) Or.inr, ?_, rfl, hr⟩
  · by_cases hEq : k' = k
    · subst hEq
      simp [HeapSingleton] at hL
    · simp [HeapSingleton, hEq]
  · funext k'
    by_cases hEq : k' = k
    · subst hEq
      simp [HeapUnion, HeapSingleton]
    · simp [HeapUnion, HeapSingleton, hEq]

/-! ### 4. Ownership-Transferring CPI Frame Rules (`cpi_sep_frame`) -/

/-- Restrict a global `PartialHeap` `h'` to keys currently in `dom(hP)`. -/
def restrictToDom (h' hP : PartialHeap) : PartialHeap :=
  fun k => match hP k with | some _ => h' k | none => none

private theorem heapUnion_restrict_eq {hP hR h' : PartialHeap}
    (hd : HeapDisjoint hP hR) (hPres : ∀ k, hP k = none → h' k = (HeapUnion hP hR) k) :
    h' = HeapUnion (restrictToDom h' hP) hR := by
  funext k
  unfold HeapUnion restrictToDom
  cases hPk : hP k with
  | none =>
    have hEq := hPres k hPk
    rw [hEq]
    simp [HeapUnion, hPk]
  | some a =>
    rcases hd k with hN | hRnone
    · rw [hPk] at hN
      cases hN
    · cases h'k : h' k with
      | none => exact hRnone.symm
      | some a' => rfl

private theorem HeapDisjoint_restrictToDom {hP hR h' : PartialHeap} (hd : HeapDisjoint hP hR) :
    HeapDisjoint (restrictToDom h' hP) hR := by
  intro k
  unfold restrictToDom
  cases hPk : hP k with
  | none => exact Or.inl rfl
  | some _ =>
    rcases hd k with hN | hRnone
    · rw [hPk] at hN
      cases hN
    · exact Or.inr hRnone

/-- Universal local-footprint CPI specification: for any callee-owned sub-heap `hP` satisfying `P`,
    any disjoint frame `hR`, and ANY actual successor `h'` reached via `step (HeapUnion hP hR) h'`,
    `step` preserves all keys outside `dom(hP)` and establishes `Q` on `restrictToDom h' hP`. -/
def CpiSubHeapSpec (step : PartialHeap → PartialHeap → Prop) (P Q : HeapPred) : Prop :=
  ∀ hP hR h', HeapDisjoint hP hR → P hP → step (HeapUnion hP hR) h' →
    (∀ k, hP k = none → h' k = (HeapUnion hP hR) k) ∧ Q (restrictToDom h' hP)

/-- **THEOREM (`cpi_sep_frame`)**: Universal ownership-transferring CPI frame rule.
    For EVERY actual post-state `h'` satisfying `step h h'`, transforming `P` into `Q`
    automatically preserves any arbitrary disjoint caller frame `R` with zero `k₁ ≠ k₂` side lists. -/
theorem cpi_sep_frame {step : PartialHeap → PartialHeap → Prop} {P Q R : HeapPred}
    {h h' : PartialHeap}
    (hSpec : CpiSubHeapSpec step P Q) (hPR : (P ∗ R) h) (hStep : step h h') :
    (Q ∗ R) h' := by
  rcases hPR with ⟨hP, hR, hd, rfl, hPsat, hRsat⟩
  obtain ⟨hPres, hQsat⟩ := hSpec hP hR h' hd hPsat hStep
  exact ⟨restrictToDom h' hP, hR, HeapDisjoint_restrictToDom hd,
    heapUnion_restrict_eq hd hPres, hQsat, hRsat⟩

theorem metaIsWritable_false_of_none (metas : List TxAccMeta) (hP : PartialHeap)
    (hOwn : ∀ m ∈ metas, m.isWritable = true → (hP m.key).isSome)
    {k : Pubkey} (hNone : hP k = none) :
    metaIsWritable metas k = false := by
  unfold metaIsWritable
  rw [Bool.eq_false_iff]
  intro hAny
  rw [List.any_eq_true] at hAny
  rcases hAny with ⟨m, hm, hCond⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at hCond
  have hSome := hOwn m hm hCond.2
  rw [hCond.1, hNone] at hSome
  cases hSome

/-- **THEOREM (`cpi_sep_frame_commitTx`)**: Transaction-commit framing over `Chain.accts`.
    If `(P ∗ R) c.accts` holds and `P` owns every writable key in `metas`, then `commitTx`
    transforms `P` into `Q` while preserving the disjoint frame `R` unchanged. -/
theorem cpi_sep_frame_commitTx (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (sPost : SvmState) (P Q R : HeapPred)
    (hPR : (P ∗ R) c.accts)
    (hPost : ∀ hP hR, HeapDisjoint hP hR → c.accts = HeapUnion hP hR → P hP →
      (∀ m ∈ metas, m.isWritable = true → (hP m.key).isSome) ∧
      Q (restrictToDom (commitTx c metas signers sPost).accts hP)) :
    (Q ∗ R) (commitTx c metas signers sPost).accts := by
  refine cpi_sep_frame
    (step := fun h h' => h = c.accts ∧ h' = (commitTx c metas signers sPost).accts) ?_ hPR ⟨rfl, rfl⟩
  rintro hP hR _ hd hPsat ⟨hEq, rfl⟩
  obtain ⟨hOwn, hQ⟩ := hPost hP hR hd hEq.symm hPsat
  exact ⟨fun k hk => by
    rw [hEq]
    exact commitTx_readOnly_eq c metas signers sPost (metaIsWritable_false_of_none metas hP hOwn hk), hQ⟩

/-- **THEOREM (`cpi_sep_frame_executeChainTxnWithCpi`)**: Full CPI-enabled transaction frame rule.
    Covers both `.ok () sPost` (via `cpi_sep_frame_commitTx`) and `.err` (atomic revert). -/
theorem cpi_sep_frame_executeChainTxnWithCpi (c : Chain) (progId : Pubkey)
    (entrypoint : Ptr → SolanaM Unit) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (hCpi : VerifyCpiHandler) (P Q R : HeapPred)
    (hPR : (P ∗ R) c.accts)
    (hOk : ∀ hP hR sPost, HeapDisjoint hP hR → c.accts = HeapUnion hP hR → P hP →
      entrypoint ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost →
      (∀ m ∈ metas, m.isWritable = true → (hP m.key).isSome) ∧
      Q (restrictToDom (commitTx c metas signers sPost).accts hP))
    (hErr : P ⊢ₕ Q) :
    (Q ∗ R) (executeChainTxnWithCpi c progId entrypoint metas signers ix hCpi).accts := by
  unfold executeChainTxnWithCpi
  dsimp only
  cases hRun : entrypoint ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) with
  | err _ _ =>
    exact sep_mono hErr (entails_refl R) c.accts hPR
  | ok u sPost =>
    cases u
    exact cpi_sep_frame_commitTx c metas signers sPost P Q R hPR
      (fun hP hR hd hEq hPsat => hOk hP hR sPost hd hEq hPsat hRun)

/-! ### 5. Zero-Boilerplate 3-Account CPI Frame Demo & Kernel Witness -/

theorem restrictToDom_pair_eq (h' : PartialHeap) (k₁ k₂ : Pubkey) (a₁ a₂ a₁' a₂' : ChainAcct)
    (hk₁ : h' k₁ = some a₁') (hk₂ : h' k₂ = some a₂') :
    restrictToDom h' (HeapUnion (HeapSingleton k₁ a₁) (HeapSingleton k₂ a₂)) =
      HeapUnion (HeapSingleton k₁ a₁') (HeapSingleton k₂ a₂') := by
  funext k
  unfold restrictToDom HeapUnion HeapSingleton
  by_cases h1 : k = k₁
  · subst h1
    simp [hk₁]
  · by_cases h2 : k = k₂
    · subst h2
      simp [h1, hk₂]
    · simp [h1, h2]

/-- **DEMO (`demo_3acct_cpi_sep_frame`)**: 3-account CPI call (`vault`, `auth`, `untouched`)
    with ZERO manual `k₁ ≠ k₂` hypotheses. Both key-distinctness obligations and
    preservation of `untouched ↦ u` follow directly from `∗`. -/
theorem demo_3acct_cpi_sep_frame (c : Chain) (progId vault auth untouched : Pubkey)
    (v v' a u : ChainAcct) (entrypoint : Ptr → SolanaM Unit)
    (signers : List Pubkey) (ix : ByteArray) (hCpi : VerifyCpiHandler)
    (hPre : (((vault ↦ v) ∗ (auth ↦ a)) ∗ (untouched ↦ u)) c.accts)
    (hPost : ∀ sPost,
      let metas := [{ key := vault, isWritable := true },
                    { key := auth, isWritable := false }]
      entrypoint ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost →
      (commitTx c metas signers sPost).accts vault = some v' ∧
      (commitTx c metas signers sPost).accts auth = some a) :
    let metas := [{ key := vault, isWritable := true },
                  { key := auth, isWritable := false }]
    let c' := executeChainTxnWithCpi c progId entrypoint metas signers ix hCpi
    let Q := fun h => ((vault ↦ v') ∗ (auth ↦ a)) h ∨ ((vault ↦ v) ∗ (auth ↦ a)) h
    vault ≠ untouched ∧ auth ≠ untouched ∧ vault ≠ auth ∧
    ((Q ∗ (untouched ↦ u)) c'.accts) ∧ c'.accts untouched = some u := by
  dsimp only
  let metas : List TxAccMeta :=
    [{ key := vault, isWritable := true },
     { key := auth, isWritable := false }]
  let Q : HeapPred := fun h => ((vault ↦ v') ∗ (auth ↦ a)) h ∨ ((vault ↦ v) ∗ (auth ↦ a)) h
  have hAssoc1 : ((vault ↦ v) ∗ ((auth ↦ a) ∗ (untouched ↦ u))) c.accts :=
    sep_assoc (vault ↦ v) (auth ↦ a) (untouched ↦ u) c.accts hPre
  have hAssoc2 : ((auth ↦ a) ∗ ((untouched ↦ u) ∗ (vault ↦ v))) c.accts := by
    have hSwap := sep_mono (sep_comm (vault ↦ v) (auth ↦ a)) (entails_refl (untouched ↦ u)) c.accts hPre
    have hA := sep_assoc (auth ↦ a) (vault ↦ v) (untouched ↦ u) c.accts hSwap
    exact sep_mono (entails_refl (auth ↦ a)) (sep_comm (vault ↦ v) (untouched ↦ u)) c.accts hA
  have hVaultUntouched : vault ≠ untouched := by
    have hSwap := sep_mono (entails_refl (vault ↦ v)) (sep_comm (auth ↦ a) (untouched ↦ u)) c.accts hAssoc1
    exact sep_ptsTo_frame_ne hSwap
  have hAuthUntouched : auth ≠ untouched := sep_ptsTo_frame_ne hAssoc2
  have hVaultAuth : vault ≠ auth := sep_ptsTo_frame_ne hAssoc1
  have hFrame : (Q ∗ (untouched ↦ u))
      (executeChainTxnWithCpi c progId entrypoint metas signers ix hCpi).accts := by
    apply cpi_sep_frame_executeChainTxnWithCpi c progId entrypoint metas signers ix hCpi
      ((vault ↦ v) ∗ (auth ↦ a)) Q (untouched ↦ u) hPre
    · intro hP hR sPost _hd _hEq hPva hRun
      obtain ⟨hV, hA, hdVA, hPV, hVeq, hAeq⟩ := hPva
      simp only [ptsTo] at hVeq hAeq
      refine ⟨fun m hm hw => ?_, ?_⟩
      · simp only [metas, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · simp [hPV, hVeq, HeapUnion, HeapSingleton]
        · cases hw
      · obtain ⟨hV', hA'⟩ := hPost sPost hRun
        left
        refine ⟨HeapSingleton vault v', HeapSingleton auth a, ?_, ?_, rfl, rfl⟩
        · intro k
          rcases hdVA k with hL | hR
          · by_cases hVk : k = vault
            · subst hVk
              rw [hVeq] at hL
              simp [HeapSingleton] at hL
            · exact Or.inl (by simp [HeapSingleton, hVk])
          · rw [hAeq] at hR
            exact Or.inr hR
        · rw [hPV, hVeq, hAeq]
          exact restrictToDom_pair_eq (commitTx c metas signers sPost).accts
            vault auth v a v' a hV' hA'
    · intro h hp
      exact Or.inr hp
  have hUntouched :
      (executeChainTxnWithCpi c progId entrypoint metas signers ix hCpi).accts untouched = some u := by
    have hComm := sep_comm Q (untouched ↦ u) _ hFrame
    exact sep_ptsTo_lookup hComm
  exact ⟨hVaultUntouched, hAuthUntouched, hVaultAuth, hFrame, hUntouched⟩

theorem witness_3acct_sep_decide :
    let k1 : Pubkey := ⟨1, 0, 0, 0⟩
    let k2 : Pubkey := ⟨2, 0, 0, 0⟩
    let k3 : Pubkey := ⟨3, 0, 0, 0⟩
    let a1 : ChainAcct := { key := k1, owner := Pubkey.zero, lamports := 100, data := ByteArray.empty }
    let a2 : ChainAcct := { key := k2, owner := Pubkey.zero, lamports := 200, data := ByteArray.empty }
    let a3 : ChainAcct := { key := k3, owner := Pubkey.zero, lamports := 300, data := ByteArray.empty }
    let a1' : ChainAcct := { a1 with lamports := 900 }
    let hP := HeapUnion (HeapSingleton k1 a1) (HeapSingleton k2 a2)
    let hR := HeapSingleton k3 a3
    let hAll := HeapUnion hP hR
    let hNext : PartialHeap := fun k => if k == k1 then some a1' else hAll k
    let hRecomp := HeapUnion (restrictToDom hNext hP) hR
    let metas : List TxAccMeta := [{ key := k1, isWritable := true }, { key := k2, isWritable := false }]
    ([k1, k2, k3].all (fun k =>
      ((HeapSingleton k1 a1 k).isNone || (HeapSingleton k2 a2 k).isNone) &&
      ((hP k).isNone || (hR k).isNone)) &&
     !metaIsWritable metas k3 && metaIsWritable metas k1 &&
     (hAll k1).map ChainAcct.lamports == some 100 &&
     (hRecomp k1).map ChainAcct.lamports == some 900 &&
     (hRecomp k2).map ChainAcct.lamports == some 200 &&
     (hRecomp k3).map ChainAcct.lamports == some 300) = true := by
  decide +kernel

end LeanSVM.Verify.SepHeap

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM
  (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.SepHeap.")
