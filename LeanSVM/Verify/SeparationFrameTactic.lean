/-
  LeanSVM.Verify.SeparationFrameTactic
  Tier-2 reusable SDK abstraction implementing:
    1. First-order `AccountDb` / `Chain` Separation Logic PCM (`AcctPred`, `owns`, `ownsSome`,
       `ownsNone`, `ownsOpt`, `ModifiesOnly`, `FrameOn`, 1-line `acct_frame_rule`, and
       compositional framing combinators for `And`, `Or`, `Not`, `Imp`, `Forall`, `Exists`,
       `commitTx`, `executeChainTxn`, `executeChainTxnWithCpi`, and `MultiSlotCommitFrame`).
    2. Verified reflective sorted-interval layout disjointness (`Interval`, `LayoutEntry`,
       `checkSortedIntervals`, `checkSortedDisjoint`, `checkLayoutDisjoint`, single-base &
       multi-base `checkSortedDisjoint_sound` / `multiBase_disjoint_sound` with `UInt64`
       non-wrap and `inSpan` containment).
    3. Pure `TacticM` tactics `svm_acct_frame` and `svm_layout_disjoint` (0 macros,
       `focus`-wrapped, early-return, memoized `mdata`/`letE` DAG stripping, backtracking
       across multiple local hypotheses).
  Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only).
-/
import LeanSVM.Verify.World
import LeanSVM.Verify.ChainExt
import LeanSVM.Verify.OwnerNiAuto
import LeanSVM.Verify.MultiAccountFrameAuto
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace LeanSVM.Verify.SeparationFrameTactic

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.Verify.OwnerNiAuto LeanSVM.Verify.MultiAccountFrameAuto

/-! ### 1. First-Order `AccountDb` / `Chain` Separation Logic PCM (`AcctPred`) -/

section AcctSepLogic

/-- First-order predicate over the persistent Solana account database `Chain`. -/
abbrev AcctPred : Type := Chain → Prop

/-- Account at key `k` exists in `c` and satisfies `p`. -/
def owns (k : Pubkey) (p : ChainAcct → Prop) : AcctPred :=
  fun c => ∃ a, c.accts k = some a ∧ p a

/-- Account at key `k` equals `some a` in `c`. -/
def ownsSome (k : Pubkey) (a : ChainAcct) : AcctPred :=
  fun c => c.accts k = some a

/-- Account at key `k` is absent (`none`) in `c`. -/
def ownsNone (k : Pubkey) : AcctPred :=
  fun c => c.accts k = none

/-- Account lookup `c.accts k` satisfies predicate `p : Option ChainAcct → Prop`. -/
def ownsOpt (k : Pubkey) (p : Option ChainAcct → Prop) : AcctPred :=
  fun c => p (c.accts k)

/-- Transition from `c` to `c'` modifies only account keys in `W`. -/
def ModifiesOnly (W : List Pubkey) (c c' : Chain) : Prop :=
  ∀ k : Pubkey, k ∉ W → c'.accts k = c.accts k

/-- Predicate `R` depends only on account keys outside `S` (framing footprint). -/
def FrameOn (S : List Pubkey) (R : AcctPred) : Prop :=
  ∀ c₁ c₂ : Chain, (∀ k : Pubkey, k ∉ S → c₁.accts k = c₂.accts k) → R c₁ → R c₂

/-- Two key lists are disjoint. -/
def DisjointKeys (A B : List Pubkey) : Prop :=
  ∀ k : Pubkey, k ∈ A → k ∉ B

theorem owns_iff_acctAt (k : Pubkey) (p : ChainAcct → Prop) (c : Chain) :
    owns k p c ↔ AcctAt p c k := Iff.rfl

theorem owns_of_ownsSome {k : Pubkey} {a : ChainAcct} {p : ChainAcct → Prop} {c : Chain}
    (hSome : ownsSome k a c) (hp : p a) : owns k p c :=
  ⟨a, hSome, hp⟩

theorem owns_mono {k : Pubkey} {p q : ChainAcct → Prop} {c : Chain}
    (hImpl : ∀ a, p a → q a) (hOwns : owns k p c) : owns k q c := by
  obtain ⟨a, hLk, hp⟩ := hOwns
  exact ⟨a, hLk, hImpl a hp⟩

theorem ownsSome_unique {k : Pubkey} {a₁ a₂ : ChainAcct} {c : Chain}
    (h1 : ownsSome k a₁ c) (h2 : ownsSome k a₂ c) : a₁ = a₂ :=
  Option.some.inj (h1.symm.trans h2)

/-- **1-Line Frame Rule (`acct_frame_rule`)**: if a step modifies only keys in `W` and
    `FrameOn W R`, then `R c` transfers directly to `R c'`. -/
theorem acct_frame_rule {W : List Pubkey} {R : AcctPred} {c c' : Chain}
    (hMod : ∀ k : Pubkey, k ∉ W → c'.accts k = c.accts k)
    (hFrame : FrameOn W R) (hR : R c) : R c' :=
  hFrame c c' (fun k hk => (hMod k hk).symm) hR

/-- 1-line frame rule taking `ModifiesOnly W c c'`. -/
theorem acct_frame_rule_modifiesOnly {W : List Pubkey} {R : AcctPred} {c c' : Chain}
    (hMod : ModifiesOnly W c c') (hFrame : FrameOn W R) (hR : R c) : R c' :=
  acct_frame_rule hMod hFrame hR

/-- Symmetric-equality variant of `acct_frame_rule`. -/
theorem acct_frame_rule_symm {W : List Pubkey} {R : AcctPred} {c c' : Chain}
    (hMod : ∀ k : Pubkey, k ∉ W → c.accts k = c'.accts k)
    (hFrame : FrameOn W R) (hR : R c) : R c' :=
  hFrame c c' hMod hR

/-! #### `ModifiesOnly` Monoid & Chain-Transition Bridges -/

namespace ModifiesOnly

theorem refl (W : List Pubkey) (c : Chain) : ModifiesOnly W c c :=
  fun _ _ => rfl

theorem symm {W : List Pubkey} {c c' : Chain} (h : ModifiesOnly W c c') :
    ModifiesOnly W c' c :=
  fun k hk => (h k hk).symm

theorem trans {W₁ W₂ : List Pubkey} {c₀ c₁ c₂ : Chain}
    (h1 : ModifiesOnly W₁ c₀ c₁) (h2 : ModifiesOnly W₂ c₁ c₂) :
    ModifiesOnly (W₁ ++ W₂) c₀ c₂ := fun k hk =>
  have h1' : k ∉ W₁ := fun hm => hk (List.mem_append_left W₂ hm)
  have h2' : k ∉ W₂ := fun hm => hk (List.mem_append_right W₁ hm)
  (h2 k h2').trans (h1 k h1')

theorem trans_same {W : List Pubkey} {c₀ c₁ c₂ : Chain}
    (h1 : ModifiesOnly W c₀ c₁) (h2 : ModifiesOnly W c₁ c₂) :
    ModifiesOnly W c₀ c₂ :=
  fun k hk => (h2 k hk).trans (h1 k hk)

theorem mono {W₁ W₂ : List Pubkey} {c c' : Chain}
    (hSub : ∀ k, k ∈ W₁ → k ∈ W₂) (h : ModifiesOnly W₁ c c') :
    ModifiesOnly W₂ c c' :=
  fun k hk => h k (fun hm => hk (hSub k hm))

theorem of_accts_eq {W : List Pubkey} {c c' : Chain} (h : c'.accts = c.accts) :
    ModifiesOnly W c c' :=
  fun k _ => congrFun h k

theorem of_eq {W : List Pubkey} {c c' : Chain} (h : c' = c) :
    ModifiesOnly W c c' :=
  h ▸ refl W c

theorem at_key {W : List Pubkey} {c c' : Chain} (h : ModifiesOnly W c c')
    {k : Pubkey} (hk : k ∉ W) : c'.accts k = c.accts k :=
  h k hk

theorem of_commitTx_ro (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (sPost : SvmState) (W : List Pubkey)
    (hRO : ∀ k, k ∉ W → metaIsWritable metas k = false) :
    ModifiesOnly W c (commitTx c metas signers sPost) :=
  fun k hk => commitTx_readOnly_eq c metas signers sPost (hRO k hk)

theorem of_commitTx (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (sPost : SvmState) (W : List Pubkey)
    (hSub : ∀ m ∈ metas, m.isWritable = true → m.key ∈ W) :
    ModifiesOnly W c (commitTx c metas signers sPost) :=
  fun _ hk => commitTx_readOnly_of_forall c metas signers sPost fun m hm hw hEq =>
    hk (hEq ▸ hSub m hm hw)

theorem of_executeChainTxn (c : Chain) (progId : Pubkey) (prog : SvmProgram)
    (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (W : List Pubkey)
    (hSub : ∀ m ∈ metas, m.isWritable = true → m.key ∈ W) :
    ModifiesOnly W c (executeChainTxn c progId prog metas signers ix) :=
  fun _ hk => executeChainTxn_readOnly_eq c progId prog metas signers ix fun m hm hw hEq =>
    hk (hEq ▸ hSub m hm hw)

theorem of_executeChainTxnWithCpi (c : Chain) (progId : Pubkey) (prog : SvmProgram)
    (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (hCpi : VerifyCpiHandler) (W : List Pubkey)
    (hSub : ∀ m ∈ metas, m.isWritable = true → m.key ∈ W) :
    ModifiesOnly W c (executeChainTxnWithCpi c progId prog metas signers ix hCpi) := by
  intro k hk
  exact OwnerNiAuto.executeChainTxnWithCpi_readOnly_eq c progId prog metas signers ix hCpi
    fun m hm hw hEq => hk (hEq ▸ hSub m hm hw)

theorem of_multiSlotCommitFrame {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {sPost : SvmState} {dirty : List Nat}
    (fr : MultiSlotCommitFrame c metas signers sPost dirty) :
    ModifiesOnly (dirtyKeysOfMetas metas dirty) c (commitTx c metas signers sPost) :=
  fr.untouched

end ModifiesOnly

/-! #### Compositional `FrameOn` Rules & Separating Combinators -/

theorem frameOn_antitone {S₁ S₂ : List Pubkey} {R : AcctPred}
    (hSub : ∀ k, k ∈ S₁ → k ∈ S₂) (h : FrameOn S₂ R) : FrameOn S₁ R :=
  fun c₁ c₂ hEq hR => h c₁ c₂ (fun k hk => hEq k (fun hm => hk (hSub k hm))) hR

theorem sepFrame_and {S : List Pubkey} {P Q : AcctPred}
    (hP : FrameOn S P) (hQ : FrameOn S Q) : FrameOn S (fun c => P c ∧ Q c) :=
  fun c₁ c₂ hEq ⟨hp, hq⟩ => ⟨hP c₁ c₂ hEq hp, hQ c₁ c₂ hEq hq⟩

theorem sepFrame_or {S : List Pubkey} {P Q : AcctPred}
    (hP : FrameOn S P) (hQ : FrameOn S Q) : FrameOn S (fun c => P c ∨ Q c) :=
  fun c₁ c₂ hEq h => h.elim (fun hp => Or.inl (hP c₁ c₂ hEq hp))
    (fun hq => Or.inr (hQ c₁ c₂ hEq hq))

theorem sepFrame_not {S : List Pubkey} {P : AcctPred}
    (hP : FrameOn S P) : FrameOn S (fun c => ¬ P c) :=
  fun c₁ c₂ hEq hNot hP2 => hNot (hP c₂ c₁ (fun k hk => (hEq k hk).symm) hP2)

theorem sepFrame_imp {S : List Pubkey} {P Q : AcctPred}
    (hP : FrameOn S P) (hQ : FrameOn S Q) : FrameOn S (fun c => P c → Q c) :=
  fun c₁ c₂ hEq hImp hP2 => hQ c₁ c₂ hEq (hImp (hP c₂ c₁ (fun k hk => (hEq k hk).symm) hP2))

theorem sepFrame_forall {α : Sort _} {S : List Pubkey} {P : α → AcctPred}
    (hP : ∀ x, FrameOn S (P x)) : FrameOn S (fun c => ∀ x, P x c) :=
  fun c₁ c₂ hEq h x => hP x c₁ c₂ hEq (h x)

theorem sepFrame_exists {α : Sort _} {S : List Pubkey} {P : α → AcctPred}
    (hP : ∀ x, FrameOn S (P x)) : FrameOn S (fun c => ∃ x, P x c) :=
  fun c₁ c₂ hEq ⟨x, hx⟩ => ⟨x, hP x c₁ c₂ hEq hx⟩

theorem sepFrame_owns_of_not_mem {S : List Pubkey} {k : Pubkey} {p : ChainAcct → Prop}
    (hk : k ∉ S) : FrameOn S (owns k p) := by
  intro c₁ c₂ hEq ⟨a, hLk, hp⟩
  exact ⟨a, (hEq k hk).symm.trans hLk, hp⟩

theorem sepFrame_ownsSome_of_not_mem {S : List Pubkey} {k : Pubkey} {a : ChainAcct}
    (hk : k ∉ S) : FrameOn S (ownsSome k a) :=
  fun _ _ hEq hLk => (hEq k hk).symm.trans hLk

theorem sepFrame_ownsNone_of_not_mem {S : List Pubkey} {k : Pubkey}
    (hk : k ∉ S) : FrameOn S (ownsNone k) :=
  fun _ _ hEq hLk => (hEq k hk).symm.trans hLk

theorem sepFrame_ownsOpt_of_not_mem {S : List Pubkey} {k : Pubkey} {p : Option ChainAcct → Prop}
    (hk : k ∉ S) : FrameOn S (ownsOpt k p) := by
  intro c₁ c₂ hEq hp
  unfold ownsOpt at hp ⊢
  rw [← hEq k hk]
  exact hp

theorem sepFrame_acctAt_of_not_mem {S : List Pubkey} {k : Pubkey} {p : ChainAcct → Prop}
    (hk : k ∉ S) : FrameOn S (fun c => AcctAt p c k) :=
  sepFrame_owns_of_not_mem hk

theorem sepFrame_acctOrEmpty_of_not_mem {S : List Pubkey} {k : Pubkey} {p : ChainAcct → Prop}
    (hk : k ∉ S) : FrameOn S (fun c => p (c.acctOrEmpty k)) := by
  intro c₁ c₂ hEq hp
  rw [acctOrEmpty_eq_of_accts_eq (hEq k hk).symm]
  exact hp

theorem sepFrame_chain_step {W : List Pubkey} {R : AcctPred} {c c' : Chain}
    (hMod : ModifiesOnly W c c') (hFrame : FrameOn W R) (hR : R c) : R c' :=
  acct_frame_rule hMod hFrame hR

theorem sepFrame_accts_eq {W : List Pubkey} {R : AcctPred} {c c' : Chain}
    (hAccts : c'.accts = c.accts) (hFrame : FrameOn W R) (hR : R c) : R c' :=
  acct_frame_rule (ModifiesOnly.of_accts_eq hAccts) hFrame hR

theorem sepFrame_trans {W₁ W₂ : List Pubkey} {R : AcctPred} {c₀ c₁ c₂ : Chain}
    (h1 : ModifiesOnly W₁ c₀ c₁) (h2 : ModifiesOnly W₂ c₁ c₂)
    (hFrame : FrameOn (W₁ ++ W₂) R) (hR : R c₀) : R c₂ :=
  acct_frame_rule (h1.trans h2) hFrame hR

theorem sepFrame_trans_split {W₁ W₂ : List Pubkey} {R : AcctPred} {c₀ c₁ c₂ : Chain}
    (h1 : ModifiesOnly W₁ c₀ c₁) (h2 : ModifiesOnly W₂ c₁ c₂)
    (hF1 : FrameOn W₁ R) (hF2 : FrameOn W₂ R) (hR : R c₀) : R c₂ :=
  acct_frame_rule h2 hF2 (acct_frame_rule h1 hF1 hR)

theorem sepFrame_commitTx {W : List Pubkey} {R : AcctPred} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {sPost : SvmState}
    (hSub : ∀ m ∈ metas, m.isWritable = true → m.key ∈ W)
    (hFrame : FrameOn W R) (hR : R c) :
    R (commitTx c metas signers sPost) :=
  acct_frame_rule (ModifiesOnly.of_commitTx c metas signers sPost W hSub) hFrame hR

theorem sepFrame_commitTx_ro {W : List Pubkey} {R : AcctPred} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {sPost : SvmState}
    (hRO : ∀ k, k ∉ W → metaIsWritable metas k = false)
    (hFrame : FrameOn W R) (hR : R c) :
    R (commitTx c metas signers sPost) :=
  acct_frame_rule (ModifiesOnly.of_commitTx_ro c metas signers sPost W hRO) hFrame hR

theorem sepFrame_executeChainTxn {W : List Pubkey} {R : AcctPred} {c : Chain}
    {progId : Pubkey} {prog : SvmProgram} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray}
    (hSub : ∀ m ∈ metas, m.isWritable = true → m.key ∈ W)
    (hFrame : FrameOn W R) (hR : R c) :
    R (executeChainTxn c progId prog metas signers ix) :=
  acct_frame_rule (ModifiesOnly.of_executeChainTxn c progId prog metas signers ix W hSub) hFrame hR

theorem sepFrame_executeChainTxnWithCpi {W : List Pubkey} {R : AcctPred} {c : Chain}
    {progId : Pubkey} {prog : SvmProgram} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (hSub : ∀ m ∈ metas, m.isWritable = true → m.key ∈ W)
    (hFrame : FrameOn W R) (hR : R c) :
    R (executeChainTxnWithCpi c progId prog metas signers ix hCpi) :=
  acct_frame_rule
    (ModifiesOnly.of_executeChainTxnWithCpi c progId prog metas signers ix hCpi W hSub)
    hFrame hR

theorem sepFrame_multiSlotCommit {R : AcctPred} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {sPost : SvmState} {dirty : List Nat}
    (fr : MultiSlotCommitFrame c metas signers sPost dirty)
    (hFrame : FrameOn (dirtyKeysOfMetas metas dirty) R) (hR : R c) :
    R (commitTx c metas signers sPost) :=
  acct_frame_rule fr.untouched hFrame hR

theorem owns_of_modifiesOnly {W : List Pubkey} {k : Pubkey} {p : ChainAcct → Prop}
    {c c' : Chain} (hMod : ModifiesOnly W c c') (hk : k ∉ W) (h : owns k p c) :
    owns k p c' :=
  acct_frame_rule hMod (sepFrame_owns_of_not_mem hk) h

theorem ownsSome_of_modifiesOnly {W : List Pubkey} {k : Pubkey} {a : ChainAcct}
    {c c' : Chain} (hMod : ModifiesOnly W c c') (hk : k ∉ W) (h : ownsSome k a c) :
    ownsSome k a c' :=
  acct_frame_rule hMod (sepFrame_ownsSome_of_not_mem hk) h

theorem ownsNone_of_modifiesOnly {W : List Pubkey} {k : Pubkey}
    {c c' : Chain} (hMod : ModifiesOnly W c c') (hk : k ∉ W) (h : ownsNone k c) :
    ownsNone k c' :=
  acct_frame_rule hMod (sepFrame_ownsNone_of_not_mem hk) h

theorem ownsOpt_of_modifiesOnly {W : List Pubkey} {k : Pubkey} {p : Option ChainAcct → Prop}
    {c c' : Chain} (hMod : ModifiesOnly W c c') (hk : k ∉ W) (h : ownsOpt k p c) :
    ownsOpt k p c' :=
  acct_frame_rule hMod (sepFrame_ownsOpt_of_not_mem hk) h

end AcctSepLogic

/-! ### 2. Verified Reflective Sorted-Interval Layout Disjointness -/

section ReflectiveLayout

/-- Half-open natural-number byte interval `[base, base + len)`. -/
structure Interval where
  base : Nat
  len  : Nat
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Relative struct-field layout entry `[off, off + len)` inside a base region. -/
structure LayoutEntry where
  off : Nat
  len : Nat
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Linear-time checker verifying sortedness, non-overlap, and `≤ bound` for `Interval`s. -/
def checkSortedIntervalsAux (prevEnd : Nat) : List Interval → Nat → Bool
  | [], bound => decide (prevEnd ≤ bound)
  | iv :: rest, bound =>
    decide (prevEnd ≤ iv.base) && checkSortedIntervalsAux (iv.base + iv.len) rest bound

/-- Reflective checker for sorted non-overlapping `Interval`s bounded by `bound`. -/
def checkSortedIntervals (xs : List Interval) (bound : Nat) : Bool :=
  checkSortedIntervalsAux 0 xs bound

private theorem checkSortedIntervalsAux_bounds {prevEnd bound : Nat} {xs : List Interval}
    (h : checkSortedIntervalsAux prevEnd xs bound = true) :
    prevEnd ≤ bound ∧
    ∀ (i : Nat) (hi : i < xs.length),
      prevEnd ≤ (xs[i]'hi).base ∧ (xs[i]'hi).base + (xs[i]'hi).len ≤ bound := by
  induction xs generalizing prevEnd with
  | nil =>
    simp only [checkSortedIntervalsAux, decide_eq_true_eq] at h
    exact ⟨h, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | cons iv rest ih =>
    simp only [checkSortedIntervalsAux, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hLe, hRest⟩ := h
    obtain ⟨hEndLe, hAll⟩ := ih hRest
    refine ⟨Nat.le_trans hLe (Nat.le_trans (Nat.le_add_right _ _) hEndLe), fun i hi => ?_⟩
    cases i with
    | zero => exact ⟨hLe, hEndLe⟩
    | succ k =>
      have hk : k < rest.length := Nat.lt_of_succ_lt_succ hi
      obtain ⟨hLo, hHi⟩ := hAll k hk
      exact ⟨Nat.le_trans hLe (Nat.le_trans (Nat.le_add_right _ _) hLo), hHi⟩

private theorem checkSortedIntervalsAux_ordered {prevEnd bound : Nat} {xs : List Interval}
    (h : checkSortedIntervalsAux prevEnd xs bound = true) :
    ∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length),
      i < j → (xs[i]'hi).base + (xs[i]'hi).len ≤ (xs[j]'hj).base := by
  induction xs generalizing prevEnd with
  | nil =>
    intro _ _ hi
    exact absurd hi (Nat.not_lt_zero _)
  | cons iv rest ih =>
    simp only [checkSortedIntervalsAux, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨_, hRest⟩ := h
    obtain ⟨_, hBounds⟩ := checkSortedIntervalsAux_bounds hRest
    intro i j hi hj hij
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd hij (Nat.lt_irrefl 0)
      | succ k => exact (hBounds k (Nat.lt_of_succ_lt_succ hj)).1
    | succ i' =>
      cases j with
      | zero => exact absurd hij (Nat.not_lt_zero _)
      | succ j' =>
        exact ih hRest i' j' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
          (Nat.lt_of_succ_lt_succ hij)

/-- Reflective soundness for `checkSortedIntervals`: all intervals fit in `bound` and every
    distinct pair `(i, j)` is disjoint. -/
theorem checkSortedIntervals_sound {xs : List Interval} {bound : Nat}
    (h : checkSortedIntervals xs bound = true)
    {i j : Nat} (hi : i < xs.length) (hj : j < xs.length) (hne : i ≠ j) :
    (xs[i]'hi).base + (xs[i]'hi).len ≤ (xs[j]'hj).base ∨
    (xs[j]'hj).base + (xs[j]'hj).len ≤ (xs[i]'hi).base := by
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact Or.inl (checkSortedIntervalsAux_ordered h i j hi hj hlt)
  · exact Or.inr (checkSortedIntervalsAux_ordered h j i hj hi hgt)

theorem checkSortedIntervals_bound {xs : List Interval} {bound : Nat}
    (h : checkSortedIntervals xs bound = true) {i : Nat} (hi : i < xs.length) :
    (xs[i]'hi).base + (xs[i]'hi).len ≤ bound :=
  ((checkSortedIntervalsAux_bounds h).2 i hi).2

/-- Linear-time checker for sorted non-overlapping `(off, len)` pairs bounded by `bound`. -/
def checkSortedDisjointAux (prevEnd : Nat) : List (Nat × Nat) → Nat → Bool
  | [], bound => decide (prevEnd ≤ bound)
  | (off, len) :: rest, bound =>
    decide (prevEnd ≤ off) && checkSortedDisjointAux (off + len) rest bound

/-- Reflective checker for sorted non-overlapping `(off, len)` field layouts bounded by `bound`. -/
def checkSortedDisjoint (xs : List (Nat × Nat)) (bound : Nat) : Bool :=
  checkSortedDisjointAux 0 xs bound

private theorem checkSortedDisjointAux_eq_intervals (prevEnd bound : Nat) (xs : List (Nat × Nat)) :
    checkSortedDisjointAux prevEnd xs bound =
      checkSortedIntervalsAux prevEnd (xs.map fun p => ⟨p.1, p.2⟩) bound := by
  induction xs generalizing prevEnd with
  | nil => rfl
  | cons p rest ih =>
    simp only [checkSortedDisjointAux, checkSortedIntervalsAux, List.map_cons, ih]

theorem checkSortedDisjoint_bound {xs : List (Nat × Nat)} {bound : Nat}
    (hChk : checkSortedDisjoint xs bound = true) {i : Nat} (hi : i < xs.length) :
    (xs[i]'hi).1 + (xs[i]'hi).2 ≤ bound := by
  have hIv : checkSortedIntervals (xs.map fun p => ⟨p.1, p.2⟩) bound = true := by
    unfold checkSortedIntervals
    rw [← checkSortedDisjointAux_eq_intervals]
    exact hChk
  have h := checkSortedIntervals_bound hIv (i := i) (by simp [hi])
  simpa only [List.getElem_map] using h

theorem checkSortedDisjoint_ordered {xs : List (Nat × Nat)} {bound : Nat}
    (hChk : checkSortedDisjoint xs bound = true)
    {i j : Nat} (hi : i < xs.length) (hj : j < xs.length) (hlt : i < j) :
    (xs[i]'hi).1 + (xs[i]'hi).2 ≤ (xs[j]'hj).1 := by
  have hIv : checkSortedIntervals (xs.map fun p => ⟨p.1, p.2⟩) bound = true := by
    unfold checkSortedIntervals
    rw [← checkSortedDisjointAux_eq_intervals]
    exact hChk
  have h := checkSortedIntervalsAux_ordered hIv i j (by simp [hi]) (by simp [hj]) hlt
  simpa only [List.getElem_map] using h

/-- Every field in a `checkSortedDisjoint`-verified layout is free of `UInt64` wraparound. -/
theorem checkSortedDisjoint_noWrap {xs : List (Nat × Nat)} {bound : Nat} {base : UInt64}
    (hChk : checkSortedDisjoint xs bound = true) (hNW : base.toNat + bound < 2 ^ 64)
    {i : Nat} (hi : i < xs.length) :
    (base + UInt64.ofNat (xs[i]'hi).1).toNat + (UInt64.ofNat (xs[i]'hi).2).toNat ≤ UInt64.size := by
  have hBd := checkSortedDisjoint_bound hChk hi
  have hOff := u64_add_ofNat_toNat_noWrap (a := base) (k := (xs[i]'hi).1) (by omega)
  have hLen : (UInt64.ofNat (xs[i]'hi).2).toNat = (xs[i]'hi).2 := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hSz : UInt64.size = 2 ^ 64 := rfl
  omega

/-- **One-Time Reflective Soundness Theorem (`checkSortedDisjoint_sound`)**:
    A single `rfl`/`decide` check `checkSortedDisjoint xs bound = true` proves ALL `O(n^2)`
    pairwise `spansDisjoint` obligations for `(base + off_i, len_i)` vs `(base + off_j, len_j)`. -/
theorem checkSortedDisjoint_sound {xs : List (Nat × Nat)} {bound : Nat} {base : UInt64}
    (hChk : checkSortedDisjoint xs bound = true) (hNW : base.toNat + bound < 2 ^ 64)
    {i j : Nat} (hi : i < xs.length) (hj : j < xs.length) (hne : i ≠ j) :
    spansDisjoint (base + UInt64.ofNat (xs[i]'hi).1) (UInt64.ofNat (xs[i]'hi).2)
                  (base + UInt64.ofNat (xs[j]'hj).1) (UInt64.ofNat (xs[j]'hj).2) := by
  have hBi := checkSortedDisjoint_bound hChk hi
  have hBj := checkSortedDisjoint_bound hChk hj
  have hOi := u64_add_ofNat_toNat_noWrap (a := base) (k := (xs[i]'hi).1) (by omega)
  have hOj := u64_add_ofNat_toNat_noWrap (a := base) (k := (xs[j]'hj).1) (by omega)
  have hLi : (UInt64.ofNat (xs[i]'hi).2).toNat = (xs[i]'hi).2 := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hLj : (UInt64.ofNat (xs[j]'hj).2).toNat = (xs[j]'hj).2 := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  unfold spansDisjoint
  rw [hOi, hOj, hLi, hLj]
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hOrd := checkSortedDisjoint_ordered hChk hi hj hlt
    exact Or.inl (by omega)
  · have hOrd := checkSortedDisjoint_ordered hChk hj hi hgt
    exact Or.inr (by omega)

/-- Every field in a `checkSortedDisjoint`-verified layout is contained in `inSpan base bound`. -/
theorem checkSortedDisjoint_inSpan {xs : List (Nat × Nat)} {bound : Nat} {base : UInt64}
    (hChk : checkSortedDisjoint xs bound = true) (hNW : base.toNat + bound < 2 ^ 64)
    {i : Nat} (hi : i < xs.length) {x : UInt64}
    (hx : inSpan (base + UInt64.ofNat (xs[i]'hi).1) (UInt64.ofNat (xs[i]'hi).2) x) :
    inSpan base (UInt64.ofNat bound) x := by
  have hBi := checkSortedDisjoint_bound hChk hi
  have hOi := u64_add_ofNat_toNat_noWrap (a := base) (k := (xs[i]'hi).1) (by omega)
  have hLi : (UInt64.ofNat (xs[i]'hi).2).toNat = (xs[i]'hi).2 := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hB : (UInt64.ofNat bound).toNat = bound := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  unfold inSpan at hx ⊢
  rw [hOi, hLi] at hx
  rw [hB]
  omega

/-- Every field in a `checkSortedDisjoint`-verified layout is contained in `inSpanNat base bound`. -/
theorem checkSortedDisjoint_inSpanNat {xs : List (Nat × Nat)} {bound : Nat} {base : UInt64}
    (hChk : checkSortedDisjoint xs bound = true) (hNW : base.toNat + bound < 2 ^ 64)
    {i : Nat} (hi : i < xs.length) {x : UInt64}
    (hx : inSpan (base + UInt64.ofNat (xs[i]'hi).1) (UInt64.ofNat (xs[i]'hi).2) x) :
    inSpanNat base bound x := by
  have h := checkSortedDisjoint_inSpan hChk hNW hi hx
  have hB : (UInt64.ofNat bound).toNat = bound := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  unfold inSpan at h
  rw [hB] at h
  exact h

/-- Membership in field `j` implies non-membership in any distinct field `i ≠ j`. -/
theorem checkSortedDisjoint_not_inSpan {xs : List (Nat × Nat)} {bound : Nat} {base : UInt64}
    (hChk : checkSortedDisjoint xs bound = true) (hNW : base.toNat + bound < 2 ^ 64)
    {i j : Nat} (hi : i < xs.length) (hj : j < xs.length) (hne : i ≠ j) {x : UInt64}
    (hx : inSpan (base + UInt64.ofNat (xs[j]'hj).1) (UInt64.ofNat (xs[j]'hj).2) x) :
    ¬ inSpan (base + UInt64.ofNat (xs[i]'hi).1) (UInt64.ofNat (xs[i]'hi).2) x :=
  not_inSpan_of_spansDisjoint (checkSortedDisjoint_sound hChk hNW hi hj hne) hx

/-- Reflective checker for `List LayoutEntry` layouts. -/
def checkLayoutDisjoint (entries : List LayoutEntry) (bound : Nat) : Bool :=
  checkSortedDisjoint (entries.map fun e => (e.off, e.len)) bound

theorem checkLayoutDisjoint_sound {entries : List LayoutEntry} {bound : Nat} {base : UInt64}
    (hChk : checkLayoutDisjoint entries bound = true) (hNW : base.toNat + bound < 2 ^ 64)
    {i j : Nat} (hi : i < entries.length) (hj : j < entries.length) (hne : i ≠ j) :
    spansDisjoint (base + UInt64.ofNat (entries[i]'hi).off) (UInt64.ofNat (entries[i]'hi).len)
                  (base + UInt64.ofNat (entries[j]'hj).off) (UInt64.ofNat (entries[j]'hj).len) := by
  have h := checkSortedDisjoint_sound hChk hNW (i := i) (j := j)
    (by simp [hi]) (by simp [hj]) hne
  simpa only [List.getElem_map] using h

theorem checkLayoutDisjoint_inSpan {entries : List LayoutEntry} {bound : Nat} {base : UInt64}
    (hChk : checkLayoutDisjoint entries bound = true) (hNW : base.toNat + bound < 2 ^ 64)
    {i : Nat} (hi : i < entries.length) {x : UInt64}
    (hx : inSpan (base + UInt64.ofNat (entries[i]'hi).off) (UInt64.ofNat (entries[i]'hi).len) x) :
    inSpan base (UInt64.ofNat bound) x := by
  have hx' : inSpan (base + UInt64.ofNat ((entries.map fun e => (e.off, e.len))[i]'(by simp [hi])).1)
      (UInt64.ofNat ((entries.map fun e => (e.off, e.len))[i]'(by simp [hi])).2) x := by
    simpa only [List.getElem_map] using hx
  exact checkSortedDisjoint_inSpan hChk hNW (i := i) (by simp [hi]) hx'

theorem checkLayoutDisjoint_noWrap {entries : List LayoutEntry} {bound : Nat} {base : UInt64}
    (hChk : checkLayoutDisjoint entries bound = true) (hNW : base.toNat + bound < 2 ^ 64)
    {i : Nat} (hi : i < entries.length) :
    (base + UInt64.ofNat (entries[i]'hi).off).toNat +
      (UInt64.ofNat (entries[i]'hi).len).toNat ≤ UInt64.size := by
  have h := checkSortedDisjoint_noWrap hChk hNW (i := i) (by simp [hi])
  simpa only [List.getElem_map] using h

/-! #### Multi-Base & Single-Pair Reflective Layout Helpers -/

/-- Lift disjointness of two base regions to any sub-spans inside them. -/
theorem spansDisjoint_of_sub_disjoint {base₁ sz₁ base₂ sz₂ off₁ len₁ off₂ len₂ : UInt64}
    (hBase : spansDisjoint base₁ sz₁ base₂ sz₂)
    (hNW₁ : base₁.toNat + off₁.toNat < 2 ^ 64) (hNW₂ : base₂.toNat + off₂.toNat < 2 ^ 64)
    (hFit₁ : off₁.toNat + len₁.toNat ≤ sz₁.toNat)
    (hFit₂ : off₂.toNat + len₂.toNat ≤ sz₂.toNat) :
    spansDisjoint (base₁ + off₁) len₁ (base₂ + off₂) len₂ := by
  have h1 := u64_add_toNat_noWrap hNW₁
  have h2 := u64_add_toNat_noWrap hNW₂
  unfold spansDisjoint at hBase ⊢
  rw [h1, h2]
  exact hBase.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))

/-- Lift `Nat`-level disjointness of two base regions to `UInt64` sub-spans. -/
theorem spansDisjoint_of_sub_disjoint_nat {base₁ base₂ off₁ len₁ off₂ len₂ : UInt64}
    {sz₁ sz₂ : Nat}
    (hBase : base₁.toNat + sz₁ ≤ base₂.toNat ∨ base₂.toNat + sz₂ ≤ base₁.toNat)
    (hNW₁ : base₁.toNat + sz₁ < 2 ^ 64) (hNW₂ : base₂.toNat + sz₂ < 2 ^ 64)
    (hFit₁ : off₁.toNat + len₁.toNat ≤ sz₁) (hFit₂ : off₂.toNat + len₂.toNat ≤ sz₂) :
    spansDisjoint (base₁ + off₁) len₁ (base₂ + off₂) len₂ := by
  have h1 := u64_add_toNat_noWrap (a := base₁) (b := off₁) (by omega)
  have h2 := u64_add_toNat_noWrap (a := base₂) (b := off₂) (by omega)
  unfold spansDisjoint
  rw [h1, h2]
  exact hBase.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))

/-- Multi-base reflective layout descriptor: base pointer, region size, and sorted field list. -/
structure BaseRegion where
  base   : UInt64
  bound  : Nat
  fields : List (Nat × Nat)

/-- **Multi-Base Reflective Soundness Theorem (`multiBase_disjoint_sound`)**:
    Given a list of `BaseRegion`s whose bases are pairwise disjoint and each region's field list
    passes `checkSortedDisjoint`, ANY two distinct `(regionIdx, fieldIdx)` pairs are
    `spansDisjoint`. -/
theorem multiBase_disjoint_sound {regs : List BaseRegion}
    (hValid : ∀ (r : Nat) (hr : r < regs.length),
      checkSortedDisjoint (regs[r]'hr).fields (regs[r]'hr).bound = true ∧
      (regs[r]'hr).base.toNat + (regs[r]'hr).bound < 2 ^ 64)
    (hSep : ∀ (r₁ r₂ : Nat) (hr₁ : r₁ < regs.length) (hr₂ : r₂ < regs.length), r₁ ≠ r₂ →
      (regs[r₁]'hr₁).base.toNat + (regs[r₁]'hr₁).bound ≤ (regs[r₂]'hr₂).base.toNat ∨
      (regs[r₂]'hr₂).base.toNat + (regs[r₂]'hr₂).bound ≤ (regs[r₁]'hr₁).base.toNat)
    {r₁ r₂ i₁ i₂ : Nat} (hr₁ : r₁ < regs.length) (hr₂ : r₂ < regs.length)
    (hi₁ : i₁ < (regs[r₁]'hr₁).fields.length) (hi₂ : i₂ < (regs[r₂]'hr₂).fields.length)
    (hne : r₁ ≠ r₂ ∨ i₁ ≠ i₂) :
    spansDisjoint
      ((regs[r₁]'hr₁).base + UInt64.ofNat ((regs[r₁]'hr₁).fields[i₁]'hi₁).1)
      (UInt64.ofNat ((regs[r₁]'hr₁).fields[i₁]'hi₁).2)
      ((regs[r₂]'hr₂).base + UInt64.ofNat ((regs[r₂]'hr₂).fields[i₂]'hi₂).1)
      (UInt64.ofNat ((regs[r₂]'hr₂).fields[i₂]'hi₂).2) := by
  by_cases hEq : r₁ = r₂
  · subst hEq
    have hNeI : i₁ ≠ i₂ := hne.elim (fun h => absurd rfl h) id
    exact checkSortedDisjoint_sound (hValid r₁ hr₁).1 (hValid r₁ hr₁).2 hi₁ hi₂ hNeI
  · obtain ⟨hC1, hNW1⟩ := hValid r₁ hr₁
    obtain ⟨hC2, hNW2⟩ := hValid r₂ hr₂
    have hB1 := checkSortedDisjoint_bound hC1 hi₁
    have hB2 := checkSortedDisjoint_bound hC2 hi₂
    have hO1 : (UInt64.ofNat ((regs[r₁]'hr₁).fields[i₁]'hi₁).1).toNat =
        ((regs[r₁]'hr₁).fields[i₁]'hi₁).1 := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hL1 : (UInt64.ofNat ((regs[r₁]'hr₁).fields[i₁]'hi₁).2).toNat =
        ((regs[r₁]'hr₁).fields[i₁]'hi₁).2 := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hO2 : (UInt64.ofNat ((regs[r₂]'hr₂).fields[i₂]'hi₂).1).toNat =
        ((regs[r₂]'hr₂).fields[i₂]'hi₂).1 := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hL2 : (UInt64.ofNat ((regs[r₂]'hr₂).fields[i₂]'hi₂).2).toNat =
        ((regs[r₂]'hr₂).fields[i₂]'hi₂).2 := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    exact spansDisjoint_of_sub_disjoint_nat (hSep r₁ r₂ hr₁ hr₂ hEq) hNW1 hNW2
      (by omega) (by omega)

/-- Congruence helper for normalizing bare base pointers to `base + 0` individually. -/
theorem spansDisjoint_congr_bases {a₁ a₂ b₁ b₂ l₁ l₂ : UInt64}
    (h₁ : a₁ = a₂) (h₂ : b₁ = b₂)
    (h : spansDisjoint a₂ l₁ b₂ l₂) : spansDisjoint a₁ l₁ b₁ l₂ :=
  h₁ ▸ h₂ ▸ h

/-- 1-step reflective single-base pair disjointness from a common `base.toNat + bound < 2 ^ 64`. -/
theorem spansDisjoint_of_bound_check {base off₁ len₁ off₂ len₂ : UInt64} {bound : Nat}
    (hNW : base.toNat + bound < 2 ^ 64)
    (hChk : decide (off₁.toNat + len₁.toNat ≤ bound ∧ off₂.toNat + len₂.toNat ≤ bound ∧
      (off₁.toNat + len₁.toNat ≤ off₂.toNat ∨ off₂.toNat + len₂.toNat ≤ off₁.toNat)) = true) :
    spansDisjoint (base + off₁) len₁ (base + off₂) len₂ := by
  simp only [decide_eq_true_eq] at hChk
  obtain ⟨h1, h2, hDisj⟩ := hChk
  have hO1 := u64_add_toNat_noWrap (a := base) (b := off₁) (by omega)
  have hO2 := u64_add_toNat_noWrap (a := base) (b := off₂) (by omega)
  unfold spansDisjoint
  rw [hO1, hO2]
  exact hDisj.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))

/-- 1-step reflective single-base pair disjointness from individual no-wrap bounds. -/
theorem spansDisjoint_of_offset_check {base off₁ len₁ off₂ len₂ : UInt64}
    (hNW₁ : base.toNat + off₁.toNat < 2 ^ 64) (hNW₂ : base.toNat + off₂.toNat < 2 ^ 64)
    (hChk : decide (off₁.toNat + len₁.toNat ≤ off₂.toNat ∨
      off₂.toNat + len₂.toNat ≤ off₁.toNat) = true) :
    spansDisjoint (base + off₁) len₁ (base + off₂) len₂ := by
  simp only [decide_eq_true_eq] at hChk
  have hO1 := u64_add_toNat_noWrap hNW₁
  have hO2 := u64_add_toNat_noWrap hNW₂
  unfold spansDisjoint
  rw [hO1, hO2]
  exact hChk.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))

/-- 1-step reflective single-base pair disjointness from `inAccMem base sz`. -/
theorem spansDisjoint_of_inAccMem_check {base off₁ len₁ off₂ len₂ : UInt64} {sz : Nat}
    (hm : inAccMem base sz)
    (hChk : decide (off₁.toNat + len₁.toNat ≤ sz ∧ off₂.toNat + len₂.toNat ≤ sz ∧
      (off₁.toNat + len₁.toNat ≤ off₂.toNat ∨ off₂.toNat + len₂.toNat ≤ off₁.toNat)) = true) :
    spansDisjoint (base + off₁) len₁ (base + off₂) len₂ :=
  spansDisjoint_of_bound_check hm.2 hChk

/-- 1-step reflective `inSpan` containment from `base.toNat + bound < 2 ^ 64`. -/
theorem inSpan_of_bound_check {base off len bound x : UInt64}
    (hNW : base.toNat + bound.toNat < 2 ^ 64)
    (hFit : decide (off.toNat + len.toNat ≤ bound.toNat) = true)
    (hx : inSpan (base + off) len x) : inSpan base bound x := by
  simp only [decide_eq_true_eq] at hFit
  exact inSpan_sub_offset (by omega) hFit hx

/-- 1-step reflective `inSpanNat` containment from `base.toNat + bound < 2 ^ 64`. -/
theorem inSpanNat_of_bound_check {base off len x : UInt64} {bound : Nat}
    (hNW : base.toNat + bound < 2 ^ 64)
    (hFit : decide (off.toNat + len.toNat ≤ bound) = true)
    (hx : inSpan (base + off) len x) : inSpanNat base bound x := by
  simp only [decide_eq_true_eq] at hFit
  have hO := u64_add_toNat_noWrap (a := base) (b := off) (by omega)
  unfold inSpan at hx
  unfold inSpanNat
  rw [hO] at hx
  omega

end ReflectiveLayout

/-! ### 3. Pure `TacticM` Tactics `svm_acct_frame` & `svm_layout_disjoint` -/

section Tactics

open Lean Elab Tactic Meta

/-! #### Shared Memoized `mdata`/`letE` DAG-Safe Target Recognizers -/

private partial def hasConstEnv (ns : Array Name) (env : Array Expr) (e : Expr) :
    StateM (Std.HashSet Expr) Bool := do
  let e := e.consumeMData
  if (← get).contains e then return false
  modify (·.insert e)
  match e with
  | .const n _ => return ns.contains n
  | .bvar i =>
    if i < env.size then
      hasConstEnv ns (env.extract 0 (env.size - 1 - i)) env[env.size - 1 - i]!
    else return false
  | .app f a =>
    if ← hasConstEnv ns env f then return true else hasConstEnv ns env a
  | .lam _ t b _ | .forallE _ t b _ =>
    if ← hasConstEnv ns env t then return true
    else hasConstEnv ns (env.push (mkConst `_bound)) b
  | .letE _ _ v b _ =>
    if ← hasConstEnv ns env v then return true else hasConstEnv ns (env.push v) b
  | .proj n _ s =>
    if ns.contains n then return true else hasConstEnv ns env s
  | _ => return false

private partial def resolveEnv (env : Array Expr) : Expr → Expr
  | .mdata _ e => resolveEnv env e
  | .bvar i =>
    if i < env.size then
      resolveEnv (env.extract 0 (env.size - 1 - i)) env[env.size - 1 - i]!
    else .bvar i
  | e => e

private partial def betaHeadEnv (env : Array Expr) (e : Expr) : Expr :=
  let e := resolveEnv env e
  let fn := resolveEnv env e.getAppFn
  if fn.isLambda && e.isApp then
    let args := e.getAppArgs
    let rec go (f : Expr) (i : Nat) : Expr :=
      match f with
      | .lam _ _ body _ =>
        if h : i < args.size then go (body.instantiate1 args[i]) (i + 1) else f
      | _ => mkAppN f (args.extract i args.size)
    betaHeadEnv env (go fn 0)
  else e

private def isOffTopicLeaf (env : Array Expr) (e : Expr) : Bool :=
  let e := betaHeadEnv env e
  if e.isConstOf ``True then true
  else match e.eq? with
    | some (ty, _, _) => (resolveEnv env ty).consumeMData.isConstOf ``String
    | none => false

private partial def checkConjTargetM (leafPred : Array Expr → Expr → MetaM Bool)
    (env : Array Expr) (e : Expr) :
    StateT (Array (Option Bool) × Std.HashSet Expr) MetaM Bool := do
  let e := e.consumeMData
  match e with
  | .letE _ _ v b _ =>
    let (cache, vis) ← get
    set (cache.push none, vis)
    let res ← checkConjTargetM leafPred (env.push v) b
    let (cache', vis') ← get
    set (cache'.pop, vis')
    return res
  | .bvar i =>
    if i < env.size then
      let idx := env.size - 1 - i
      let (cache, _) ← get
      if let some b := cache[idx]?.join then return b
      let res ← checkConjTargetM leafPred (env.extract 0 idx) env[idx]!
      modify fun (c, v) => (if idx < c.size then c.set! idx (some res) else c, v)
      return res
    else return false
  | _ =>
    if (← get).2.contains e then return true
    let e' := betaHeadEnv env e
    if e' != e then
      let ok ← checkConjTargetM leafPred env e'
      if ok then modify fun (c, v) => (c, v.insert e)
      return ok
    if e.isAppOfArity ``And 2 then
      if ← checkConjTargetM leafPred env e.appFn!.appArg! then
        if ← checkConjTargetM leafPred env e.appArg! then
          modify fun (c, v) => (c, v.insert e)
          return true
      return false
    if isOffTopicLeaf env e then return false
    let ok ← liftM (leafPred env e)
    if ok then modify fun (c, v) => (c, v.insert e)
    return ok

private def eqRed (a b : Expr) : MetaM Bool :=
  if a == b then pure true else withTransparency .reducible (isDefEq a b)

private def closeMainWith (g : MVarId) (pf : Expr) : TacticM Bool := do
  g.assign pf
  replaceMainGoal []
  return true

private partial def solveConjMemo (memo : IO.Ref (Std.HashMap Expr FVarId))
    (pred : Expr → MetaM Bool) (atom : Expr → TacticM Bool) (e : Expr) :
    TacticM (Option Expr) := withMainContext do
  let e := (← instantiateMVars e).consumeMData
  if let some fv := (← memo.get)[e]? then
    return some (mkFVar fv)
  if let .fvar fvid := e then
    if let some ldecl := (← getLCtx).find? fvid then
      if let some val := ldecl.value? then
        if let some pf ← solveConjMemo memo pred atom val then
          let g ← getMainGoal
          let (fv, g') ← g.note (← mkFreshUserName `hConj) pf e
          replaceMainGoal [g']
          memo.modify (·.insert e fv)
          return some (mkFVar fv)
        return none
  if e.isLet then
    let gSub ← mkFreshExprSyntheticOpaqueMVar e
    let orig ← getGoals
    setGoals [gSub.mvarId!]
    let mut go := true
    let mut reducedNonProp := false
    while go && !(← getGoals).isEmpty do
      go := false
      if let .letE _ ty _ _ _ := (← instantiateMVars (← getMainTarget)).consumeMData then
        if ty.consumeMData.isProp || (← withMainContext (isProp ty)) then
          replaceMainGoal [(← (← getMainGoal).intro1).2]
        else
          evalTactic (← `(tactic| dsimp only))
          reducedNonProp := true
        go := true
    if (← getGoals).isEmpty then
      setGoals orig
      return some (← instantiateMVars gSub)
    let subTgt ← withMainContext (instantiateMVars (← getMainTarget))
    if reducedNonProp then
      unless ← withMainContext (pred subTgt) do
        setGoals orig
        return none
    let subMemo ← IO.mkRef ({} : Std.HashMap Expr FVarId)
    let ok? ← solveConjMemo subMemo pred atom subTgt
    if let some pf := ok? then
      (← getMainGoal).assign pf
      setGoals orig
      return some (← instantiateMVars gSub)
    setGoals orig
    return none
  if e.isAppOfArity ``And 2 then
    let a := e.appFn!.appArg!
    let b := e.appArg!
    let some pfA ← solveConjMemo memo pred atom a | return none
    let some pfB ← solveConjMemo memo pred atom b | return none
    let pf := mkApp4 (mkConst ``And.intro) a b pfA pfB
    let g ← getMainGoal
    let (fv, g') ← g.note (← mkFreshUserName `hConj) pf e
    replaceMainGoal [g']
    memo.modify (·.insert e fv)
    return some (mkFVar fv)
  let gSub ← mkFreshExprSyntheticOpaqueMVar e
  let orig ← getGoals
  setGoals [gSub.mvarId!]
  let mut solved := false
  if ← withTransparency .reducible gSub.mvarId!.assumptionCore then
    solved := true
  else if ← withMainContext (atom e) then
    solved := true
  setGoals orig
  if solved then
    let pf ← instantiateMVars gSub
    let g ← getMainGoal
    let (fv, g') ← g.note (← mkFreshUserName `hConj) pf e
    replaceMainGoal [g']
    memo.modify (·.insert e fv)
    return some (mkFVar fv)
  return none

private partial def runConjTactic (pred : Expr → MetaM Bool) (atom : Expr → TacticM Bool) :
    TacticM Bool := do
  if (← getGoals).isEmpty then return true
  let saved ← saveState
  try
    let tgt0 ← withMainContext (instantiateMVars (← getMainTarget))
    unless ← withMainContext (pred tgt0) do
      restoreState saved
      return false
    let mut go := true
    let mut reducedNonProp := false
    while go && !(← getGoals).isEmpty do
      go := false
      if let .letE _ ty _ _ _ := (← instantiateMVars (← getMainTarget)).consumeMData then
        if ty.consumeMData.isProp || (← withMainContext (isProp ty)) then
          replaceMainGoal [(← (← getMainGoal).intro1).2]
        else
          evalTactic (← `(tactic| dsimp only))
          reducedNonProp := true
        go := true
    if (← getGoals).isEmpty then return true
    let tgt ← withMainContext (instantiateMVars (← getMainTarget))
    if reducedNonProp then
      unless ← withMainContext (pred tgt) do
        restoreState saved
        return false
    let tgt := tgt.consumeMData
    let isLetPropFVar ← withMainContext do
      if let .fvar fvid := tgt then
        if let some ldecl := (← getLCtx).find? fvid then
          return ldecl.value?.isSome
      return false
    if tgt.isAppOfArity ``And 2 || isLetPropFVar then
      let memo ← IO.mkRef ({} : Std.HashMap Expr FVarId)
      if let some pf ← solveConjMemo memo pred atom tgt then
        (← getMainGoal).assign pf
        replaceMainGoal []
        return true
    else
      if ← withTransparency .reducible (← getMainGoal).assumptionCore then
        replaceMainGoal []
        return true
      if ← withMainContext (atom tgt) then return true
  catch _ => pure ()
  restoreState saved
  return false

/-! #### `svm_acct_frame`: First-Order `AccountDb` / `Chain` Framing Tactic -/

private def acctFrameConsts : Array Name := #[
  ``FrameOn, ``ModifiesOnly, ``owns, ``ownsSome, ``ownsNone, ``ownsOpt, ``AcctAt,
  ``Chain.accts, ``Chain.acctOrEmpty, ``commitTx, ``executeChainTxn,
  ``executeChainTxnWithCpi, ``MultiSlotCommitFrame, ``dirtyKeysOfMetas]

private def hasChainArg (env : Array Expr) (e : Expr) : MetaM Bool := do
  let e := resolveEnv env e
  for arg in e.getAppArgs do
    let a := resolveEnv env arg
    if !a.hasLooseBVars then
      try
        let ty ← inferType a
        if ty.consumeMData.isConstOf ``Chain then return true
      catch _ => pure ()
  return false

private def isAcctFrameLeaf (env : Array Expr) (e : Expr) : MetaM Bool := do
  if Id.run ((hasConstEnv acctFrameConsts env e).run' {}) then return true
  hasChainArg env e

private def isAcctFrameTarget (e : Expr) : MetaM Bool :=
  (checkConjTargetM isAcctFrameLeaf #[] e).run' (#[], {})

private partial def closeNotMemGoal : TacticM Bool := do
  if (← getGoals).isEmpty then return true
  let saved ← saveState
  try
    if ← withTransparency .reducible (← getMainGoal).assumptionCore then
      replaceMainGoal []
      return true
    try
      evalTactic (← `(tactic| first | decide | exact List.not_mem_nil))
      if (← getGoals).isEmpty then return true
    catch _ => pure ()
    evalTactic (← `(tactic| simp -failIfUnchanged only [List.mem_cons, List.mem_append,
      List.mem_nil_iff, List.not_mem_nil, or_false, false_or, not_or]))
    if (← getGoals).isEmpty then return true
    let tgt := (← instantiateMVars (← getMainTarget)).consumeMData
    if tgt.isAppOfArity ``And 2 then
      evalTactic (← `(tactic| constructor))
      let mut ok := true
      for g in ← getGoals do
        if ok then
          setGoals [g]
          ok := ← closeNotMemGoal
      if ok then
        setGoals []
        return true
      restoreState saved
      return false
    try
      evalTactic (← `(tactic| first | assumption | exact Ne.symm (by assumption) | decide | omega))
      if (← getGoals).isEmpty then return true
    catch _ => pure ()
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let dty ← instantiateMVars d.type
      if dty.isAppOfArity ``Ne 3 then
        let s0 ← saveState
        try
          let pf ← mkAppM ``Ne.symm #[d.toExpr]
          if ← withTransparency .reducible (isDefEq (← inferType pf) tgt) then
            return ← closeMainWith (← getMainGoal) pf
        catch _ => pure ()
        restoreState s0
  catch _ => pure ()
  restoreState saved
  return false

private def closeWritableSubGoal : TacticM Bool := do
  if (← getGoals).isEmpty then return true
  let saved ← saveState
  try
    if ← withTransparency .reducible (← getMainGoal).assumptionCore then
      replaceMainGoal []
      return true
    try
      evalTactic (← `(tactic| decide))
      if (← getGoals).isEmpty then return true
    catch _ => pure ()
    let mut cur ← getMainGoal
    while (← instantiateMVars (← cur.getType)).consumeMData.isForall do
      cur := (← cur.intro1).2
    replaceMainGoal [cur]
    evalTactic (← `(tactic| simp -failIfUnchanged only [List.mem_cons, List.mem_append,
      List.mem_nil_iff, List.not_mem_nil, or_false, false_or] at *))
    if (← getGoals).isEmpty then return true
    try
      evalTactic (← `(tactic| first | rfl | assumption | decide | omega))
      if (← getGoals).isEmpty then return true
    catch _ => pure ()
    evalTactic (← `(tactic| simp_all))
    if (← getGoals).isEmpty then return true
  catch _ => pure ()
  restoreState saved
  return false

private partial def solveFrameOnGoal : TacticM Bool := do
  if (← getGoals).isEmpty then return true
  let saved ← saveState
  try
    if ← withTransparency .reducible (← getMainGoal).assumptionCore then
      replaceMainGoal []
      return true
    let tgt := (← instantiateMVars (← getMainTarget)).consumeMData
    unless tgt.isAppOfArity ``FrameOn 2 do
      restoreState saved
      return false
    let rExpr := tgt.appArg!.consumeMData
    let trySimple (nm : Name) : TacticM Bool := do
      let s0 ← saveState
      try
        let gs ← withTransparency .reducible ((← getMainGoal).apply (← mkConstWithFreshMVarLevels nm))
        let mut ok := true
        for g in gs do
          if ok && !(← g.isAssigned) then
            setGoals [g]
            ok := ← closeNotMemGoal
        if ok then
          setGoals []
          return true
      catch _ => pure ()
      restoreState s0
      return false
    let trySplit (nm : Name) (nSub : Nat) : TacticM Bool := do
      let s0 ← saveState
      try
        let gs ← withTransparency .reducible ((← getMainGoal).apply (← mkConstWithFreshMVarLevels nm))
        let mut ok := gs.length == nSub
        for g in gs do
          if ok && !(← g.isAssigned) then
            setGoals [g]
            let mut cur := g
            while (← instantiateMVars (← cur.getType)).consumeMData.isForall do
              cur := (← cur.intro1).2
            replaceMainGoal [cur]
            ok := ← solveFrameOnGoal
        if ok then
          setGoals []
          return true
      catch _ => pure ()
      restoreState s0
      return false
    if rExpr.isAppOf ``owns then
      if ← trySimple ``sepFrame_owns_of_not_mem then return true
    if rExpr.isAppOf ``ownsSome then
      if ← trySimple ``sepFrame_ownsSome_of_not_mem then return true
    if rExpr.isAppOf ``ownsNone then
      if ← trySimple ``sepFrame_ownsNone_of_not_mem then return true
    if rExpr.isAppOf ``ownsOpt then
      if ← trySimple ``sepFrame_ownsOpt_of_not_mem then return true
    if let .lam _ _ body _ := rExpr then
      let b := body.consumeMData
      if b.isAppOfArity ``And 2 then
        if ← trySplit ``sepFrame_and 2 then return true
      else if b.isAppOfArity ``Or 2 then
        if ← trySplit ``sepFrame_or 2 then return true
      else if b.isAppOfArity ``Not 1 then
        if ← trySplit ``sepFrame_not 1 then return true
      else if b.isAppOfArity ``Exists 2 then
        if ← trySplit ``sepFrame_exists 1 then return true
      else if b.isForall then
        if b.isArrow then
          if ← trySplit ``sepFrame_imp 2 then return true
        if ← trySplit ``sepFrame_forall 1 then return true
      else if b.isAppOf ``owns then
        if ← trySimple ``sepFrame_owns_of_not_mem then return true
      else if b.isAppOf ``ownsSome then
        if ← trySimple ``sepFrame_ownsSome_of_not_mem then return true
      else if b.isAppOf ``ownsNone then
        if ← trySimple ``sepFrame_ownsNone_of_not_mem then return true
      else if b.isAppOf ``ownsOpt then
        if ← trySimple ``sepFrame_ownsOpt_of_not_mem then return true
      else if b.isAppOf ``AcctAt then
        if ← trySimple ``sepFrame_acctAt_of_not_mem then return true
      else
        if ← trySimple ``sepFrame_acctOrEmpty_of_not_mem then return true
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let dty := (← instantiateMVars d.type).consumeMData
      if dty.isAppOfArity ``FrameOn 2 then
        let s0 ← saveState
        try
          let gs ← withTransparency .reducible
            ((← getMainGoal).apply (← mkConstWithFreshMVarLevels ``frameOn_antitone))
          let mut gFrame? : Option MVarId := none
          let mut subGs : Array MVarId := #[]
          for g in gs do
            let gty := (← g.withContext (instantiateMVars (← g.getType))).consumeMData
            if gty.isAppOfArity ``FrameOn 2 && gFrame?.isNone then
              gFrame? := some g
            else
              subGs := subGs.push g
          if let some gFrame := gFrame? then
            if ← gFrame.withContext (withTransparency .reducible
                (isDefEq dty (← instantiateMVars (← gFrame.getType)))) then
              gFrame.assign d.toExpr
              let mut ok := true
              for g in subGs do
                if ok && !(← g.isAssigned) then
                  let isP ← g.withContext (isProp (← instantiateMVars (← g.getType)))
                  if isP then
                    setGoals [g]
                    ok := ← closeWritableSubGoal
                  else
                    ok := false
              if ok then
                setGoals []
                return true
        catch _ => pure ()
        restoreState s0
  catch _ => pure ()
  restoreState saved
  return false

private def solveFrameSideGoal (g : MVarId) : TacticM Bool := do
  if ← g.isAssigned then return true
  let orig ← getGoals
  let saved ← saveState
  try
    setGoals [g]
    if ← withTransparency .reducible g.assumptionCore then
      setGoals orig
      return true
    let ty := (← instantiateMVars (← g.getType)).consumeMData
    let ok ←
      if ty.isAppOfArity ``FrameOn 2 then solveFrameOnGoal
      else if ty.isAppOfArity ``Not 1 then closeNotMemGoal
      else closeWritableSubGoal
    if ok then
      setGoals orig
      return true
  catch _ => pure ()
  restoreState saved
  return false

private partial def solveFrameSubgoals : List MVarId → TacticM Bool
  | [] => return true
  | g :: rest => do
    if ← g.isAssigned then return ← solveFrameSubgoals rest
    let ty ← g.withContext (instantiateMVars (← g.getType))
    let isP ← g.withContext (isProp ty)
    if isP then
      let lctx ← g.withContext getLCtx
      for d in lctx do
        if !d.isImplementationDetail then
          let s0 ← saveState
          try
            if ← g.withContext (withTransparency .reducible
                (isDefEq (← instantiateMVars d.type) ty)) then
              g.assign d.toExpr
              if ← solveFrameSubgoals rest then return true
          catch _ => pure ()
          restoreState s0
          let dty := (← instantiateMVars d.type).consumeMData
          if dty.isForall && !dty.isArrow then
            let s1 ← saveState
            try
              let sub ← g.withContext (withTransparency .reducible (g.apply d.toExpr))
              let mut allOk := true
              for sg in sub do
                if allOk && !(← sg.isAssigned) then
                  if !(← sg.withContext (withTransparency .reducible sg.assumptionCore)) then
                    allOk := false
              if allOk then
                if ← solveFrameSubgoals rest then return true
            catch _ => pure ()
            restoreState s1
      let s1 ← saveState
      if ← solveFrameSideGoal g then
        if ← solveFrameSubgoals rest then return true
      restoreState s1
      return false
    else
      return ← solveFrameSubgoals rest

private def tryApplyFrameLemma (pf : Expr) : TacticM Bool := do
  let saved ← saveState
  try
    let gs ← withTransparency .reducible ((← getMainGoal).apply pf)
    let mut (modGs, preGs, frameGs, otherGs, dataGs) := (#[], #[], #[], #[], #[])
    for g in gs do
      let (ty, isP) ← g.withContext do
        let t := (← instantiateMVars (← g.getType)).consumeMData
        return (t, ← isProp t)
      if !isP then
        dataGs := dataGs.push g
      else if ty.isAppOf ``ModifiesOnly || ty.isAppOf ``MultiSlotCommitFrame then
        modGs := modGs.push g
      else if ty.isAppOf ``FrameOn then
        frameGs := frameGs.push g
      else if ty.isAppOf ``Not then
        otherGs := otherGs.push g
      else
        preGs := preGs.push g
    if ← solveFrameSubgoals (modGs ++ preGs ++ frameGs ++ otherGs).toList then
      let mut allDone := true
      for g in dataGs do
        if !(← g.isAssigned) then allDone := false
      if allDone then
        replaceMainGoal []
        return true
  catch _ => pure ()
  restoreState saved
  return false

private def tryApplyFrameConst (nm : Name) : TacticM Bool := do
  tryApplyFrameLemma (← mkConstWithFreshMVarLevels nm)

private partial def acctFrameAtom (tgt : Expr) : TacticM Bool := do
  if tgt.isAppOfArity ``FrameOn 2 then
    return ← solveFrameOnGoal
  if tgt.isAppOfArity ``ModifiesOnly 3 then
    for nm in #[``ModifiesOnly.refl, ``ModifiesOnly.of_accts_eq, ``ModifiesOnly.of_eq,
        ``ModifiesOnly.of_multiSlotCommitFrame, ``ModifiesOnly.of_commitTx,
        ``ModifiesOnly.of_commitTx_ro, ``ModifiesOnly.of_executeChainTxn,
        ``ModifiesOnly.of_executeChainTxnWithCpi, ``ModifiesOnly.trans,
        ``ModifiesOnly.trans_same, ``ModifiesOnly.mono] do
      if ← tryApplyFrameConst nm then return true
    return false
  if tgt.isForall && !tgt.isArrow then
    let saved ← saveState
    try
      let (_, g') ← (← getMainGoal).intro1
      replaceMainGoal [g']
      if ← withMainContext (acctFrameAtom (← instantiateMVars (← getMainTarget)).consumeMData) then
        return true
    catch _ => pure ()
    restoreState saved
  for nm in #[``owns_of_modifiesOnly, ``ownsSome_of_modifiesOnly,
      ``ownsNone_of_modifiesOnly, ``ownsOpt_of_modifiesOnly,
      ``sepFrame_multiSlotCommit, ``sepFrame_commitTx, ``sepFrame_commitTx_ro,
      ``sepFrame_executeChainTxn, ``sepFrame_executeChainTxnWithCpi,
      ``sepFrame_accts_eq, ``acct_frame_rule_modifiesOnly, ``sepFrame_chain_step,
      ``acct_frame_rule, ``acct_frame_rule_symm,
      ``sepFrame_trans_split, ``sepFrame_trans] do
    if ← tryApplyFrameConst nm then return true
  if let some (_, l, r) := tgt.eq? then
    if l.isAppOf ``Chain.accts && r.isAppOf ``Chain.accts then
      for nm in #[``ModifiesOnly.at_key, ``commitTx_readOnly_eq, ``commitTx_readOnly_of_forall,
          ``executeChainTxn_readOnly_eq, ``OwnerNiAuto.executeChainTxnWithCpi_readOnly_eq] do
        if ← tryApplyFrameConst nm then return true
  return false

/-- Discharge `FrameOn`, `ModifiesOnly`, and account-database preservation goals (`R c'` from
    `R c` + modified-keys / `commitTx` / `executeChainTxn` / `MultiSlotCommitFrame` hypotheses).
    Fails cleanly without disturbing sibling goals on off-topic targets. -/
elab "svm_acct_frame" : tactic => focus do
  if (← getGoals).isEmpty then return
  let saved ← saveState
  unless ← runConjTactic isAcctFrameTarget acctFrameAtom do
    restoreState saved
    throwError "svm_acct_frame: goal is not a provable account-database framing goal"

/-! #### `svm_layout_disjoint`: Reflective Sorted-Interval Layout Disjointness Tactic -/

private def layoutLeafConsts : Array Name := #[
  ``spansDisjoint, ``inSpan, ``inSpanNat, ``checkSortedDisjoint, ``checkLayoutDisjoint,
  ``checkSortedIntervals, ``FieldSpan.disjoint]

private def isLayoutLeaf (env : Array Expr) (e : Expr) : MetaM Bool := do
  let e := resolveEnv env e
  let hd := e.getAppFn.constName?
  if hd == some ``spansDisjoint || hd == some ``inSpan || hd == some ``inSpanNat then
    return true
  if hd == some ``Not then
    let arg := resolveEnv env e.appArg!
    return arg.isAppOf ``inSpan || arg.isAppOf ``inSpanNat
  if let some (_, l, _) := e.eq? then
    let l := resolveEnv env l
    return l.isAppOf ``checkSortedDisjoint || l.isAppOf ``checkLayoutDisjoint ||
      l.isAppOf ``checkSortedIntervals || l.isAppOf ``FieldSpan.disjoint
  if (e.isAppOfArity ``LE.le 4 || e.isAppOfArity ``LT.lt 4) then
    return Id.run ((hasConstEnv #[``UInt64.size, ``UInt64.toNat, ``HAdd.hAdd] env e).run' {}) &&
      Id.run ((hasConstEnv #[``UInt64.size, ``UInt64.toNat] env e).run' {})
  return false

private def isLayoutDisjointTarget (e : Expr) : MetaM Bool :=
  (checkConjTargetM isLayoutLeaf #[] e).run' (#[], {})

private def evalNatExpr? (e : Expr) : MetaM (Option Nat) := do
  let e := e.consumeMData
  if let some n := e.rawNatLit? then return some n
  if let some n ← evalNat e |>.run then return some n
  return none

private def evalUInt64Nat? (e : Expr) : MetaM (Option Nat) := do
  let e := e.consumeMData
  if e.isAppOfArity ``OfNat.ofNat 3 then
    if let some n := e.getAppArgs[1]!.rawNatLit? then return some n
  if e.isAppOfArity ``UInt64.ofNat 1 then
    return ← evalNatExpr? e.appArg!
  return none

private def splitBaseOff (p : Expr) : MetaM (Expr × Expr × Option Nat) := do
  let p := p.consumeMData
  if p.isAppOfArity ``HAdd.hAdd 6 then
    let base := p.appFn!.appArg!
    let off := p.appArg!
    let offN? ← evalUInt64Nat? off
    return (base, off, offN?)
  return (p, ← mkAppOptM ``OfNat.ofNat #[mkConst ``UInt64, mkRawNatLit 0, none], some 0)

private def closeDecideOrArith (g : MVarId) : TacticM Bool := do
  if ← g.isAssigned then return true
  let orig ← getGoals
  let saved ← saveState
  try
    setGoals [g]
    if ← withTransparency .reducible g.assumptionCore then
      setGoals orig
      return true
    try
      evalTactic (← `(tactic| first | rfl | decide | omega))
      if (← getGoals).isEmpty then
        setGoals orig
        return true
    catch _ => pure ()
    evalTactic (← `(tactic| simp -failIfUnchanged only [UInt64.reduceToNat, UInt64.toNat_zero,
      UInt64.toNat_ofNat', Nat.mod_eq_of_lt]))
    if (← getGoals).isEmpty then
      setGoals orig
      return true
    evalTactic (← `(tactic| first | rfl | decide | omega))
    if (← getGoals).isEmpty then
      setGoals orig
      return true
  catch _ => pure ()
  restoreState saved
  return false

private partial def solveLayoutSubgoals : List MVarId → TacticM Bool
  | [] => return true
  | g :: rest => do
    if ← g.isAssigned then return ← solveLayoutSubgoals rest
    let ty ← g.withContext (instantiateMVars (← g.getType))
    let isP ← g.withContext (isProp ty)
    if isP then
      let lctx ← g.withContext getLCtx
      for d in lctx do
        if !d.isImplementationDetail then
          let s0 ← saveState
          try
            if ← g.withContext (withTransparency .reducible
                (isDefEq (← instantiateMVars d.type) ty)) then
              g.assign d.toExpr
              if ← solveLayoutSubgoals rest then return true
          catch _ => pure ()
          restoreState s0
    let s1 ← saveState
    if ← closeDecideOrArith g then
      if ← solveLayoutSubgoals rest then return true
    restoreState s1
    return false

private def tryApplyLayoutLemma (pf : Expr) (useDefault : Bool := false) : TacticM Bool := do
  let saved ← saveState
  try
    let gs ←
      if useDefault then (← getMainGoal).apply pf
      else withTransparency .reducible ((← getMainGoal).apply pf)
    let mut (hypGs, decGs, otherGs) := (#[], #[], #[])
    for g in gs do
      let ty := (← g.withContext (instantiateMVars (← g.getType))).consumeMData
      if ty.isAppOf ``inAccMem || ty.isAppOf ``spansDisjoint || ty.isAppOf ``inSpan ||
         ty.isAppOf ``LT.lt then
        hypGs := hypGs.push g
      else if ty.isEq then
        decGs := decGs.push g
      else
        otherGs := otherGs.push g
    if ← solveLayoutSubgoals (hypGs ++ otherGs ++ decGs).toList then
      replaceMainGoal []
      return true
  catch _ => pure ()
  restoreState saved
  return false

private def extractListPairs (xs : Expr) : MetaM (Option (Array (Nat × Nat))) := do
  let mut cur ← whnfR xs
  let mut acc : Array (Nat × Nat) := #[]
  while cur.isAppOfArity ``List.cons 3 do
    let hd ← whnfR cur.getAppArgs[1]!
    let tl ← whnfR cur.getAppArgs[2]!
    if hd.isAppOfArity ``Prod.mk 4 then
      let some o ← evalNatExpr? hd.getAppArgs[2]! | return none
      let some l ← evalNatExpr? hd.getAppArgs[3]! | return none
      acc := acc.push (o, l)
    else if hd.isAppOfArity ``LayoutEntry.mk 2 then
      let some o ← evalNatExpr? hd.getAppArgs[0]! | return none
      let some l ← evalNatExpr? hd.getAppArgs[1]! | return none
      acc := acc.push (o, l)
    else
      return none
    cur := tl
  if cur.isAppOf ``List.nil then return some acc else return none

private def tryReflectiveTableDisjoint (base : Expr) (o1 l1 o2 l2 : Nat) : TacticM Bool := do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).consumeMData
    let some (_, lhs, rhs) := ty.eq? | continue
    unless rhs.consumeMData.isConstOf ``Bool.true do continue
    let lhs := lhs.consumeMData
    let isSorted := lhs.isAppOfArity ``checkSortedDisjoint 2
    let isLayout := lhs.isAppOfArity ``checkLayoutDisjoint 2
    unless isSorted || isLayout do continue
    let xsExpr := lhs.appFn!.appArg!
    let boundExpr := lhs.appArg!
    let some pairs ← extractListPairs xsExpr | continue
    let mut idxs1 : Array Nat := #[]
    let mut idxs2 : Array Nat := #[]
    for idx in [:pairs.size] do
      if pairs[idx]! == (o1, l1) then idxs1 := idxs1.push idx
      if pairs[idx]! == (o2, l2) then idxs2 := idxs2.push idx
    let thmNm := if isSorted then ``checkSortedDisjoint_sound else ``checkLayoutDisjoint_sound
    let lenExpr ← mkAppM ``List.length #[xsExpr]
    let nwTy ← mkAppM ``LT.lt #[
      ← mkAppM ``HAdd.hAdd #[← mkAppM ``UInt64.toNat #[base], boundExpr],
      ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]]
    for i in idxs1 do
      for j in idxs2 do
        if i != j then
          let s0 ← saveState
          try
            let hNWMVar ← mkFreshExprSyntheticOpaqueMVar nwTy
            if ← closeDecideOrArith hNWMVar.mvarId! then
              let hNW ← instantiateMVars hNWMVar
              let iE := mkNatLit i
              let jE := mkNatLit j
              let hi ← mkDecideProof (← mkAppM ``LT.lt #[iE, lenExpr])
              let hj ← mkDecideProof (← mkAppM ``LT.lt #[jE, lenExpr])
              let hne ← mkDecideProof (← mkAppM ``Ne #[iE, jE])
              let pf ← mkAppOptM thmNm
                #[none, none, some base, some d.toExpr, some hNW, some iE, some jE,
                  some hi, some hj, some hne]
              if ← isDefEq (← inferType pf) (← instantiateMVars (← getMainTarget)) then
                return ← closeMainWith (← getMainGoal) pf
          catch _ => pure ()
          restoreState s0
  return false

private def normalizeBareBases (p1 l1 p2 l2 : Expr) : TacticM Bool := do
  let bare1 := !p1.consumeMData.isAppOfArity ``HAdd.hAdd 6
  let bare2 := !p2.consumeMData.isAppOfArity ``HAdd.hAdd 6
  unless bare1 || bare2 do return false
  let h1 ← if bare1 then mkEqSymm (mkApp (mkConst ``u64_add_0) p1) else mkEqRefl p1
  let h2 ← if bare2 then mkEqSymm (mkApp (mkConst ``u64_add_0) p2) else mkEqRefl p2
  let pf ← mkAppOptM ``spansDisjoint_congr_bases
    #[none, none, none, none, some l1, some l2, some h1, some h2]
  let gs ← withTransparency .reducible ((← getMainGoal).apply pf)
  if gs.length == 1 then
    replaceMainGoal gs
    return true
  return false

private def solveSpansDisjointGoal (tgt : Expr) : TacticM Bool := do
  if ← withTransparency .reducible (← getMainGoal).assumptionCore then
    replaceMainGoal []
    return true
  let a := tgt.getAppArgs
  let (p1, l1, p2, l2) := (a[0]!, a[1]!, a[2]!, a[3]!)
  let (b1, _, o1?) ← splitBaseOff p1
  let (b2, _, o2?) ← splitBaseOff p2
  let l1? ← evalUInt64Nat? l1
  let l2? ← evalUInt64Nat? l2
  if ← eqRed b1 b2 then
    if let (some o1, some l1n, some o2, some l2n) := (o1?, l1?, o2?, l2?) then
      if ← tryReflectiveTableDisjoint b1 o1 l1n o2 l2n then return true
      let s0 ← saveState
      try
        if ← normalizeBareBases p1 l1 p2 l2 then
          if ← tryReflectiveTableDisjoint b1 o1 l1n o2 l2n then return true
      catch _ => pure ()
      restoreState s0
    for nm in #[``spansDisjoint_of_inAccMem_check, ``spansDisjoint_of_bound_check,
        ``spansDisjoint_of_offset_check] do
      if ← tryApplyLayoutLemma (← mkConstWithFreshMVarLevels nm) then return true
    let s1 ← saveState
    try
      if ← normalizeBareBases p1 l1 p2 l2 then
        for nm in #[``spansDisjoint_of_inAccMem_check, ``spansDisjoint_of_bound_check,
            ``spansDisjoint_of_offset_check] do
          if ← tryApplyLayoutLemma (← mkConstWithFreshMVarLevels nm) then return true
    catch _ => pure ()
    restoreState s1
  for nm in #[``spansDisjoint_of_sub_disjoint, ``spansDisjoint_of_sub_disjoint_nat] do
    if ← tryApplyLayoutLemma (← mkConstWithFreshMVarLevels nm) then return true
  let s2 ← saveState
  try
    if ← normalizeBareBases p1 l1 p2 l2 then
      for nm in #[``spansDisjoint_of_sub_disjoint, ``spansDisjoint_of_sub_disjoint_nat] do
        if ← tryApplyLayoutLemma (← mkConstWithFreshMVarLevels nm) then return true
  catch _ => pure ()
  restoreState s2
  let s3 ← saveState
  try
    let gs ← (← getMainGoal).apply (← mkConstWithFreshMVarLevels ``spansDisjoint_symm)
    if gs.length == 1 then
      replaceMainGoal gs
      if ← withTransparency .reducible (← getMainGoal).assumptionCore then
        replaceMainGoal []
        return true
  catch _ => pure ()
  restoreState s3
  return false

private def layoutDisjointAtom (tgt : Expr) : TacticM Bool := do
  if tgt.isEq then
    return ← closeDecideOrArith (← getMainGoal)
  if tgt.isAppOfArity ``spansDisjoint 4 then
    return ← solveSpansDisjointGoal tgt
  if tgt.isAppOfArity ``inSpan 3 then
    for nm in #[``inSpan_of_bound_check, ``inSpan_sub_offset,
        ``checkSortedDisjoint_inSpan, ``checkLayoutDisjoint_inSpan] do
      if ← tryApplyLayoutLemma (← mkConstWithFreshMVarLevels nm) then return true
    return false
  if tgt.isAppOfArity ``inSpanNat 3 then
    for nm in #[``inSpanNat_of_bound_check, ``checkSortedDisjoint_inSpanNat] do
      if ← tryApplyLayoutLemma (← mkConstWithFreshMVarLevels nm) then return true
    return false
  if tgt.isAppOfArity ``Not 1 then
    let s0 ← saveState
    try
      let gs ← withTransparency .reducible
        ((← getMainGoal).apply (← mkConstWithFreshMVarLevels ``not_inSpan_of_spansDisjoint))
      let mut gDisj? : Option MVarId := none
      let mut gIn? : Option MVarId := none
      for g in gs do
        let gty := (← g.withContext (instantiateMVars (← g.getType))).consumeMData
        if gty.isAppOfArity ``spansDisjoint 4 then gDisj? := some g
        else if gty.isAppOfArity ``inSpan 3 then gIn? := some g
      if let (some gDisj, some gIn) := (gDisj?, gIn?) then
        let mut ok := false
        let lctx ← gIn.withContext getLCtx
        for d in lctx do
          if !ok && !d.isImplementationDetail then
            let s1 ← saveState
            try
              if ← gIn.withContext (withTransparency .reducible
                  (isDefEq (← instantiateMVars d.type) (← instantiateMVars (← gIn.getType)))) then
                gIn.assign d.toExpr
                setGoals [gDisj]
                if ← solveSpansDisjointGoal (← instantiateMVars (← getMainTarget)) then
                  ok := true
                  for g in gs do
                    if !(← g.isAssigned) then ok := false
            catch _ => pure ()
            unless ok do restoreState s1
        if ok then
          setGoals []
          return true
    catch _ => pure ()
    restoreState s0
    return false
  if tgt.isAppOfArity ``LE.le 4 || tgt.isAppOfArity ``LT.lt 4 then
    for nm in #[``checkSortedDisjoint_noWrap, ``checkLayoutDisjoint_noWrap] do
      if ← tryApplyLayoutLemma (← mkConstWithFreshMVarLevels nm) then return true
    return ← closeDecideOrArith (← getMainGoal)
  return false

/-- Discharge `spansDisjoint`, `inSpan`, `inSpanNat`, `¬ inSpan`, and reflective sorted-layout
    checks (`checkSortedDisjoint` / `checkLayoutDisjoint` / `checkSortedIntervals`) in 1 reflective
    step. Fails cleanly without disturbing sibling goals on off-topic targets. -/
elab "svm_layout_disjoint" : tactic => focus do
  if (← getGoals).isEmpty then return
  let saved ← saveState
  unless ← runConjTactic isLayoutDisjointTarget layoutDisjointAtom do
    restoreState saved
    throwError "svm_layout_disjoint: goal is not a provable layout-disjointness goal"

end Tactics

/-! ### 4. Self-Contained Synthetic Benchmarks (`< 20k` Heartbeats) & Negative Regression -/

namespace SelfTest

open Lean Elab Tactic in
local elab "check_sep_budget " name:str tac:tacticSeq : tactic => do
  let t0 ← IO.getNumHeartbeats
  evalTactic tac
  let used := ((← IO.getNumHeartbeats) - t0) / 1000
  if used ≥ 20000 then
    throwError "{name.getString} used {used} heartbeats (limit: 20000)"
  logInfo m!"{name.getString}: {used} heartbeats"

/-- Synthetic 12-field struct layout (192 bytes total) for reflective disjointness benchmark. -/
private abbrev bench12Layout : List (Nat × Nat) :=
  [(0, 8), (8, 32), (40, 32), (72, 8), (80, 8), (88, 16),
   (104, 16), (120, 8), (128, 8), (136, 16), (152, 32), (184, 8)]

/-- Benchmark 1a: All `12 * 11 = 132` pairwise `spansDisjoint` facts for a 12-field struct layout
    discharged in 1 reflective check (`checkSortedDisjoint_sound` + `svm_layout_disjoint`). -/
private theorem bench_12field_all_pairs (base : UInt64) (hNW : base.toNat + 192 < 2 ^ 64) :
    ∀ (i j : Nat) (hi : i < bench12Layout.length) (hj : j < bench12Layout.length), i ≠ j →
      spansDisjoint (base + UInt64.ofNat (bench12Layout[i]'hi).1)
                    (UInt64.ofNat (bench12Layout[i]'hi).2)
                    (base + UInt64.ofNat (bench12Layout[j]'hj).1)
                    (UInt64.ofNat (bench12Layout[j]'hj).2) := by
  check_sep_budget "Bench 1a: 12-field all 132 pairs (1 reflective check)"
    have hChk : checkSortedDisjoint bench12Layout 192 = true := by svm_layout_disjoint
    intro i j hi hj hne
    exact checkSortedDisjoint_sound hChk hNW hi hj hne

/-- Benchmark 1b: Concrete 12-field pairwise `spansDisjoint` + `inSpan` + `¬ inSpan` via
    `svm_layout_disjoint` (target `< 2,000` hb). -/
private theorem bench_12field_layout_disjoint (base x : UInt64)
    (hNW : base.toNat + 192 < 2 ^ 64)
    (hx : inSpan (base + 152) 32 x) :
    spansDisjoint (base + 0) 8 (base + 8) 32 ∧
    spansDisjoint (base + 8) 32 (base + 40) 32 ∧
    spansDisjoint (base + 40) 32 (base + 152) 32 ∧
    spansDisjoint (base + 72) 8 (base + 184) 8 ∧
    spansDisjoint (base + 88) 16 (base + 104) 16 ∧
    spansDisjoint (base + 120) 8 (base + 136) 16 ∧
    inSpan base 192 x ∧
    ¬ inSpan (base + 8) 32 x := by
  check_sep_budget "Bench 1b: 12-field concrete pairs + inSpan (svm_layout_disjoint)"
    svm_layout_disjoint

/-- Benchmark 2: Multi-base 2-region struct layout disjointness (`svm_layout_disjoint`). -/
private theorem bench_multibase_layout_disjoint (base₁ base₂ : UInt64)
    (hSep : spansDisjoint base₁ 128 base₂ 96)
    (hNW₁ : base₁.toNat + 128 < 2 ^ 64) (hNW₂ : base₂.toNat + 96 < 2 ^ 64) :
    spansDisjoint (base₁ + 0) 32 (base₂ + 0) 32 ∧
    spansDisjoint (base₁ + 32) 64 (base₂ + 32) 32 ∧
    spansDisjoint (base₁ + 96) 32 (base₂ + 64) 32 ∧
    spansDisjoint (base₁ + 0) 32 (base₁ + 64) 32 := by
  check_sep_budget "Bench 2: Multi-base layout (svm_layout_disjoint)"
    svm_layout_disjoint

/-- Benchmark 3: Multi-account `FrameOn` + `commitTx` transfer (`owns`, `ownsSome`,
    `ownsNone`, `∀`, `And`) via `svm_acct_frame`. -/
private theorem bench_multi_acct_commit_frame (c : Chain) (metas : List TxAccMeta)
    (signers : List Pubkey) (sPost : SvmState)
    (kW1 kW2 kA kB kC : Pubkey) (aB : ChainAcct) (P : ChainAcct → Prop)
    (Q : Nat → ChainAcct → Prop)
    (hSub : ∀ m ∈ metas, m.isWritable = true → m.key ∈ [kW1, kW2])
    (hNeA1 : kA ≠ kW1) (hNeA2 : kA ≠ kW2)
    (hNeB1 : kB ≠ kW1) (hNeB2 : kB ≠ kW2)
    (hNeC1 : kC ≠ kW1) (hNeC2 : kC ≠ kW2)
    (hPreA : owns kA P c) (hPreB : ownsSome kB aB c) (hPreC : ownsNone kC c)
    (hPreAll : ∀ n : Nat, owns kA (Q n) c) :
    owns kA P (commitTx c metas signers sPost) ∧
    ownsSome kB aB (commitTx c metas signers sPost) ∧
    ownsNone kC (commitTx c metas signers sPost) ∧
    (∀ n : Nat, owns kA (Q n) (commitTx c metas signers sPost)) := by
  check_sep_budget "Bench 3: Multi-account commitTx frame (svm_acct_frame)"
    svm_acct_frame

/-- Benchmark 4: 2-hop `ModifiesOnly` framing with distractor hypothesis backtracking. -/
private theorem bench_twohop_backtrack_frame (c₀ c₁ c₂ : Chain)
    (kW1 kW2 kKeep : Pubkey) (R : AcctPred)
    (hBad : ModifiesOnly [kKeep] c₀ c₂)
    (hStep1 : ModifiesOnly [kW1] c₀ c₁)
    (hStep2 : ModifiesOnly [kW2] c₁ c₂)
    (hF1 : FrameOn [kW1] R) (hF2 : FrameOn [kW2] R)
    (hR : R c₀) : R c₂ := by
  have _ := hBad
  check_sep_budget "Bench 4: 2-hop backtracking frame (svm_acct_frame)"
    svm_acct_frame

/-- Negative regression & sibling-goal preservation. -/
example (base : UInt64) (hNW : base.toNat + 64 < 2 ^ 64)
    (c c' : Chain) (kW kA : Pubkey) (P : ChainAcct → Prop)
    (hMod : ModifiesOnly [kW] c c') (hNe : kA ≠ kW) (hPre : owns kA P c)
    (a b : String) (hStr : a = b) :
    spansDisjoint (base + 0) 8 (base + 16) 8 ∧ owns kA P c' ∧ a = b := by
  fail_if_success (have _ : True := by svm_acct_frame)
  fail_if_success (have _ : True := by svm_layout_disjoint)
  fail_if_success (have _ : a = b := by svm_acct_frame)
  fail_if_success (have _ : a = b := by svm_layout_disjoint)
  constructor
  · svm_layout_disjoint
  · constructor
    · svm_acct_frame
    · guard_target = a = b
      exact hStr

end SelfTest

end LeanSVM.Verify.SeparationFrameTactic

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.SeparationFrameTactic."
