/-
  LeanSVM.Verify.ExactTrace
  Generic compiled multi-transaction trace plumbing for any `lean-svm` Solana program
  `(progId, prog, hCpi)`:
    1. `CompiledTxStep progId prog hCpi metas signers ix op c c'`: records exact account metas,
       the supplied signer list, instruction bytes, explicit opcode byte, `AgaveTxBounds`,
       `prog ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () t`,
       and `c' = commitTx c metas signers t` (signer eligibility is established by the Agave
       lifting theorems `toProgramAgaveStep_targetTx`, `toProgramAgaveStep_inboundCpi`,
       `toProgramAgaveStep_matcherTx`, `toProgramAgaveStep_permissionless`).
    2. `CompiledTickStep c c'`: slot-advancing clock tick (`c.slot.toNat ≤ c'.slot.toNat`,
       `c'.accts = c.accts`) with `.refl`, `.trans`, `.toProgramAgaveStep`, `.toProgramAgaveTrace`.
    3. `CompiledTxSeq progId prog hCpi steps c0 cN`: ordered multi-transaction trace with
       `.single`, `.append`, `.snoc`, `.length`, and `.toProgramAgaveTrace` lifts.
    4. `SnapLogContinuous` / `SnapLogBounded` / `SnapLogMatchesSeq`: generic snapshot-log
       continuity and step-by-step correspondence helpers (`snapLogContinuous_of_compiledTxSeq`).

  Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only).
  Clean default-budget kernel proofs with zero warnings.
-/
import LeanSVM.Verify.ProgramTrace
import LeanSVM.Verify.ChainLiveness
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace LeanSVM.Verify.ExactTrace

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLiveness

/-! ### 1. Exact Compiled Transaction Step (`CompiledTxStep`) -/

/-- Metadata tuple for one compiled transaction in a `CompiledTxSeq`. -/
abbrev CompiledTxEntry := List TxAccMeta × List Pubkey × ByteArray × UInt8

/-- One compiled transaction step for `(progId, prog, hCpi)` retaining exact account metas,
    signer list, instruction bytes, explicit opcode byte, `AgaveTxBounds`, execution witness
    `prog ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () t`, and
    exact committed post-state `c' = commitTx c metas signers t`. -/
structure CompiledTxStep (progId : Pubkey) (prog : SvmProgram) (hCpi : VerifyCpiHandler)
    (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (op : UInt8)
    (c c' : Chain) : Prop where
  bounds : AgaveTxBounds c metas signers ix
  ixNonEmpty : 1 ≤ ix.size
  opcode : byteArrayRead ix 0 = op
  dispatched : ∃ t, prog ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () t ∧
    c' = commitTx c metas signers t

namespace CompiledTxStep

/-- Construct a `CompiledTxStep` directly from a successful `serializeTxWithCpi` run. -/
theorem mkOfOk {progId : Pubkey} {prog : SvmProgram} {hCpi : VerifyCpiHandler}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {op : UInt8}
    {c c' : Chain} {t : SvmState}
    (bounds : AgaveTxBounds c metas signers ix)
    (hRun : prog ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () t)
    (hComm : c' = commitTx c metas signers t)
    (hLen : 1 ≤ ix.size) (hOp : byteArrayRead ix 0 = op) :
    CompiledTxStep progId prog hCpi metas signers ix op c c' :=
  ⟨bounds, hLen, hOp, ⟨t, hRun, hComm⟩⟩

/-- Construct a `CompiledTxStep` under `defaultCpiHandler` from a `serializeTx` run. -/
theorem mkOfDefaultOk {progId : Pubkey} {prog : SvmProgram}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {op : UInt8}
    {c c' : Chain} {t : SvmState}
    (bounds : AgaveTxBounds c metas signers ix)
    (hRun : prog ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () t)
    (hComm : c' = commitTx c metas signers t)
    (hLen : 1 ≤ ix.size) (hOp : byteArrayRead ix 0 = op) :
    CompiledTxStep progId prog defaultCpiHandler metas signers ix op c c' := by
  refine ⟨bounds, hLen, hOp, ⟨t, ?_, hComm⟩⟩
  rw [serializeTxWithCpi_default]
  exact hRun

/-- Exact `executeChainTxnWithCpi` post-chain equality for any `CompiledTxStep`. -/
theorem execute_eq {progId : Pubkey} {prog : SvmProgram} {hCpi : VerifyCpiHandler}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {op : UInt8}
    {c c' : Chain}
    (h : CompiledTxStep progId prog hCpi metas signers ix op c c') :
    executeChainTxnWithCpi c progId prog metas signers ix hCpi = c' := by
  obtain ⟨t, hRun, hComm⟩ := h.dispatched
  unfold executeChainTxnWithCpi
  dsimp only
  rw [hRun, hComm]

/-- Lift a `defaultCpiHandler` `CompiledTxStep` with valid on-curve signers to
    `ProgramAgaveStep.targetTx`. -/
theorem toProgramAgaveStep_targetTx {progId : Pubkey} {prog : SvmProgram}
    {isOffCurve : IsOffCurvePda}
    {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {op : UInt8}
    {c c' : Chain}
    (h : CompiledTxStep progId prog defaultCpiHandler metas signers ix op c c')
    (hSign : ∀ k ∈ signers, allowedSigners k ∧ ¬ isOffCurve k) :
    ProgramAgaveStep progId prog isOffCurve isProgPda allowedSigners allowedInboundPdas
      matcherIxGuard c c' signers := by
  have hExec := h.execute_eq
  rw [← hExec]
  exact ProgramAgaveStep.targetTx c metas signers ix h.bounds hSign

/-- Lift a `defaultCpiHandler` `CompiledTxStep` with `ExtendedSignerOk` signers to
    `ProgramAgaveStep.inboundCpi`. -/
theorem toProgramAgaveStep_inboundCpi {progId : Pubkey} {prog : SvmProgram}
    {isOffCurve : IsOffCurvePda}
    {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {op : UInt8}
    {c c' : Chain}
    (h : CompiledTxStep progId prog defaultCpiHandler metas signers ix op c c')
    (hSign : ExtendedSignerOk isOffCurve allowedSigners allowedInboundPdas signers) :
    ProgramAgaveStep progId prog isOffCurve isProgPda allowedSigners allowedInboundPdas
      matcherIxGuard c c' signers := by
  have hExec := h.execute_eq
  rw [← hExec]
  exact ProgramAgaveStep.inboundCpi c metas signers ix h.bounds hSign

/-- Lift a `CompiledTxStep` under any `CpiPolicyAgave`-compliant `hCpi` to
    `ProgramAgaveStep.matcherTx`. -/
theorem toProgramAgaveStep_matcherTx {progId : Pubkey} {prog : SvmProgram}
    {hCpi : VerifyCpiHandler} {isOffCurve : IsOffCurvePda}
    {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {op : UInt8}
    {c c' : Chain}
    (h : CompiledTxStep progId prog hCpi metas signers ix op c c')
    (hPol : CpiPolicyAgave progId hCpi)
    (hGuard : matcherIxGuard ix)
    (hSign : ExtendedSignerOk isOffCurve allowedSigners allowedInboundPdas signers) :
    ProgramAgaveStep progId prog isOffCurve isProgPda allowedSigners allowedInboundPdas
      matcherIxGuard c c' signers := by
  have hExec := h.execute_eq
  rw [← hExec]
  exact ProgramAgaveStep.matcherTx c metas signers ix hCpi hPol hGuard h.bounds hSign

/-- Lift a permissionless (`signers = []`) `defaultCpiHandler` `CompiledTxStep` to
    `ProgramAgaveStep`. -/
theorem toProgramAgaveStep_permissionless {progId : Pubkey} {prog : SvmProgram}
    {isOffCurve : IsOffCurvePda}
    {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop}
    {metas : List TxAccMeta} {ix : ByteArray} {op : UInt8}
    {c c' : Chain}
    (h : CompiledTxStep progId prog defaultCpiHandler metas [] ix op c c') :
    ProgramAgaveStep progId prog isOffCurve isProgPda allowedSigners allowedInboundPdas
      matcherIxGuard c c' [] :=
  h.toProgramAgaveStep_targetTx (fun _ hMem => by cases hMem)

end CompiledTxStep

/-! ### 2. Slot-Advancing Clock Tick Step (`CompiledTickStep`) -/

/-- One slot-advancing `Chain` clock tick retaining monotonicity and exact account preservation. -/
structure CompiledTickStep (c c' : Chain) : Prop where
  slotLe : c.slot.toNat ≤ c'.slot.toNat
  acctsEq : c'.accts = c.accts

namespace CompiledTickStep

theorem refl (c : Chain) : CompiledTickStep c c :=
  ⟨Nat.le_refl _, rfl⟩

theorem trans {c0 c1 c2 : Chain} (h1 : CompiledTickStep c0 c1) (h2 : CompiledTickStep c1 c2) :
    CompiledTickStep c0 c2 :=
  ⟨Nat.le_trans h1.slotLe h2.slotLe, h2.acctsEq.trans h1.acctsEq⟩

theorem toProgramAgaveStep {progId : Pubkey} {prog : SvmProgram}
    {isOffCurve : IsOffCurvePda}
    {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop} {c c' : Chain}
    (h : CompiledTickStep c c') :
    ProgramAgaveStep progId prog isOffCurve isProgPda allowedSigners allowedInboundPdas
      matcherIxGuard c c' [] :=
  ProgramAgaveStep.tick h.slotLe h.acctsEq

theorem toProgramAgaveTrace {progId : Pubkey} {prog : SvmProgram}
    {isOffCurve : IsOffCurvePda}
    {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop} {c c' : Chain}
    (h : CompiledTickStep c c') :
    ProgramAgaveTrace progId prog isOffCurve isProgPda allowedSigners allowedInboundPdas
      matcherIxGuard c c' :=
  trace_single h.toProgramAgaveStep

end CompiledTickStep

/-! ### 3. Ordered Multi-Transaction Sequence (`CompiledTxSeq`) -/

/-- Ordered sequence of compiled `(progId, prog, hCpi)` transactions retaining every step's
    exact `(metas, signers, ix, op)` and committed intermediate chain. -/
inductive CompiledTxSeq (progId : Pubkey) (prog : SvmProgram) (hCpi : VerifyCpiHandler) :
    List CompiledTxEntry → Chain → Chain → Prop where
  | nil (c : Chain) :
      CompiledTxSeq progId prog hCpi [] c c
  | cons {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {op : UInt8}
      {rest : List CompiledTxEntry} {c c1 c2 : Chain} :
      CompiledTxStep progId prog hCpi metas signers ix op c c1 →
      CompiledTxSeq progId prog hCpi rest c1 c2 →
      CompiledTxSeq progId prog hCpi ((metas, signers, ix, op) :: rest) c c2

namespace CompiledTxSeq

/-- Number of compiled transactions recorded in a `CompiledTxSeq`. -/
def length {progId : Pubkey} {prog : SvmProgram} {hCpi : VerifyCpiHandler}
    {steps : List CompiledTxEntry} {c0 cN : Chain}
    (_h : CompiledTxSeq progId prog hCpi steps c0 cN) : Nat :=
  steps.length

theorem single {progId : Pubkey} {prog : SvmProgram} {hCpi : VerifyCpiHandler}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {op : UInt8}
    {c c' : Chain}
    (h : CompiledTxStep progId prog hCpi metas signers ix op c c') :
    CompiledTxSeq progId prog hCpi [(metas, signers, ix, op)] c c' :=
  .cons h (.nil c')

theorem append {progId : Pubkey} {prog : SvmProgram} {hCpi : VerifyCpiHandler}
    {xs ys : List CompiledTxEntry} {a b c : Chain}
    (hx : CompiledTxSeq progId prog hCpi xs a b)
    (hy : CompiledTxSeq progId prog hCpi ys b c) :
    CompiledTxSeq progId prog hCpi (xs ++ ys) a c := by
  induction hx with
  | nil => exact hy
  | cons hStep _ ih => exact .cons hStep (ih hy)

theorem snoc {progId : Pubkey} {prog : SvmProgram} {hCpi : VerifyCpiHandler}
    {xs : List CompiledTxEntry} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {op : UInt8} {a b c : Chain}
    (hx : CompiledTxSeq progId prog hCpi xs a b)
    (hLast : CompiledTxStep progId prog hCpi metas signers ix op b c) :
    CompiledTxSeq progId prog hCpi (xs ++ [(metas, signers, ix, op)]) a c :=
  hx.append (single hLast)

theorem length_nil {progId : Pubkey} {prog : SvmProgram} {hCpi : VerifyCpiHandler} (c : Chain) :
    (CompiledTxSeq.nil (progId := progId) (prog := prog) (hCpi := hCpi) c).length = 0 := rfl

theorem length_cons {progId : Pubkey} {prog : SvmProgram} {hCpi : VerifyCpiHandler}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {op : UInt8}
    {rest : List CompiledTxEntry} {c c1 c2 : Chain}
    (hStep : CompiledTxStep progId prog hCpi metas signers ix op c c1)
    (hRest : CompiledTxSeq progId prog hCpi rest c1 c2) :
    (CompiledTxSeq.cons hStep hRest).length = hRest.length + 1 := rfl

theorem length_append {progId : Pubkey} {prog : SvmProgram} {hCpi : VerifyCpiHandler}
    {xs ys : List CompiledTxEntry} {a b c : Chain}
    (hx : CompiledTxSeq progId prog hCpi xs a b)
    (hy : CompiledTxSeq progId prog hCpi ys b c) :
    (hx.append hy).length = hx.length + hy.length :=
  List.length_append

/-- Lift a `defaultCpiHandler` `CompiledTxSeq` with valid on-curve signers on every step
    to `ProgramAgaveTrace`. -/
theorem toProgramAgaveTrace {progId : Pubkey} {prog : SvmProgram}
    {isOffCurve : IsOffCurvePda}
    {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop}
    {steps : List CompiledTxEntry} {c0 cN : Chain}
    (h : CompiledTxSeq progId prog defaultCpiHandler steps c0 cN)
    (hSignAll : ∀ e ∈ steps, ∀ k ∈ e.2.1, allowedSigners k ∧ ¬ isOffCurve k) :
    ProgramAgaveTrace progId prog isOffCurve isProgPda allowedSigners allowedInboundPdas
      matcherIxGuard c0 cN := by
  induction h with
  | nil c => exact ProgramAgaveTrace.refl c
  | cons hStep _ ih =>
    have hTail := ih (fun e he => hSignAll e (List.mem_cons_of_mem _ he))
    exact trace_trans
      (trace_single (hStep.toProgramAgaveStep_targetTx (hSignAll _ (List.mem_cons_self ..))))
      hTail

/-- Lift a `CompiledTxSeq` under any `CpiPolicyAgave`-compliant `hCpi` to `ProgramAgaveTrace`
    via `ProgramAgaveStep.matcherTx`. -/
theorem toProgramAgaveTrace_matcherTx {progId : Pubkey} {prog : SvmProgram}
    {hCpi : VerifyCpiHandler} {isOffCurve : IsOffCurvePda}
    {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop}
    {steps : List CompiledTxEntry} {c0 cN : Chain}
    (h : CompiledTxSeq progId prog hCpi steps c0 cN)
    (hPol : CpiPolicyAgave progId hCpi)
    (hGuardAll : ∀ e ∈ steps, matcherIxGuard e.2.2.1)
    (hSignAll : ∀ e ∈ steps, ExtendedSignerOk isOffCurve allowedSigners allowedInboundPdas e.2.1) :
    ProgramAgaveTrace progId prog isOffCurve isProgPda allowedSigners allowedInboundPdas
      matcherIxGuard c0 cN := by
  induction h with
  | nil c => exact ProgramAgaveTrace.refl c
  | cons hStep _ ih =>
    have hTail := ih (fun e he => hGuardAll e (List.mem_cons_of_mem _ he))
      (fun e he => hSignAll e (List.mem_cons_of_mem _ he))
    exact trace_trans
      (trace_single (hStep.toProgramAgaveStep_matcherTx hPol
        (hGuardAll _ (List.mem_cons_self ..))
        (hSignAll _ (List.mem_cons_self ..))))
      hTail

/-- Lift a permissionless `defaultCpiHandler` `CompiledTxSeq` to `ProgramAgaveTrace`. -/
theorem toProgramAgaveTrace_permissionless {progId : Pubkey} {prog : SvmProgram}
    {isOffCurve : IsOffCurvePda}
    {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop}
    {steps : List CompiledTxEntry} {c0 cN : Chain}
    (h : CompiledTxSeq progId prog defaultCpiHandler steps c0 cN)
    (hNoSign : ∀ e ∈ steps, e.2.1 = []) :
    ProgramAgaveTrace progId prog isOffCurve isProgPda allowedSigners allowedInboundPdas
      matcherIxGuard c0 cN :=
  h.toProgramAgaveTrace (fun e he k hk => by
    rw [hNoSign e he] at hk
    cases hk)

end CompiledTxSeq

/-! ### 4. Snapshot-Log Continuity (`SnapLogContinuous`, `SnapLogBounded`) -/

/-- Continuity of a list of `(pre, post)` snapshots: every consecutive pair shares its boundary
    (`p.2 = q.1`). -/
def SnapLogContinuous {α : Type} : List (α × α) → Prop
  | [] => True
  | [_] => True
  | p :: q :: rest => p.2 = q.1 ∧ SnapLogContinuous (q :: rest)

/-- Continuity of a snapshot log together with exact start and end boundary endpoints
    (`s0` to `sN`). -/
def SnapLogBounded {α : Type} (s0 sN : α) : List (α × α) → Prop
  | [] => s0 = sN
  | [(a, b)] => a = s0 ∧ b = sN
  | (a, b) :: q :: rest => a = s0 ∧ b = q.1 ∧ SnapLogBounded q.1 sN (q :: rest)

theorem snapLogContinuous_cons_cons {α : Type} {p q : α × α} {rest : List (α × α)}
    (hLink : p.2 = q.1) (hRest : SnapLogContinuous (q :: rest)) :
    SnapLogContinuous (p :: q :: rest) :=
  ⟨hLink, hRest⟩

theorem snapLogBounded_to_continuous {α : Type} {s0 sN : α} {log : List (α × α)}
    (h : SnapLogBounded s0 sN log) : SnapLogContinuous log := by
  induction log generalizing s0 with
  | nil => trivial
  | cons p rest ih =>
    cases rest with
    | nil => trivial
    | cons q tail =>
      rcases p with ⟨a, b⟩
      obtain ⟨_, hLink, hRest⟩ := h
      exact ⟨hLink, ih hRest⟩

theorem snapLogBounded_nil {α : Type} (s : α) : SnapLogBounded s s [] := rfl

theorem snapLogBounded_singleton {α : Type} (a b : α) : SnapLogBounded a b [(a, b)] :=
  ⟨rfl, rfl⟩

theorem snapLogBounded_cons {α : Type} {a b c : α} {rest : List (α × α)}
    (h : SnapLogBounded b c rest) :
    SnapLogBounded a c ((a, b) :: rest) := by
  cases rest with
  | nil =>
    cases h
    exact ⟨rfl, rfl⟩
  | cons q tail =>
    cases tail with
    | nil =>
      rcases q with ⟨q1, q2⟩
      obtain ⟨hq1, hq2⟩ := h
      exact ⟨rfl, hq1.symm, ⟨rfl, hq2⟩⟩
    | cons r tail' =>
      rcases q with ⟨q1, q2⟩
      obtain ⟨hq1, hq2, hRest⟩ := h
      exact ⟨rfl, hq1.symm, ⟨rfl, hq2, hRest⟩⟩

theorem snapLogBounded_append {α : Type} {s0 s1 s2 : α} {xs ys : List (α × α)}
    (hx : SnapLogBounded s0 s1 xs) (hy : SnapLogBounded s1 s2 ys) :
    SnapLogBounded s0 s2 (xs ++ ys) := by
  induction xs generalizing s0 with
  | nil =>
    cases hx
    exact hy
  | cons p rest ih =>
    cases rest with
    | nil =>
      rcases p with ⟨a, b⟩
      obtain ⟨rfl, rfl⟩ := hx
      exact snapLogBounded_cons hy
    | cons q tail =>
      rcases p with ⟨a, b⟩
      obtain ⟨rfl, hLink, hRest⟩ := hx
      have hTail := ih hRest
      rw [hLink]
      exact snapLogBounded_cons hTail

/-- Inductive step-by-step correspondence pinning every `(pre, post)` snapshot pair in `log` to
    the exact intermediate chain transition of the corresponding `CompiledTxStep`, so no
    intermediate log entry can fabricate unreachable states. -/
inductive SnapLogMatchesSeq {α : Type} (progId : Pubkey) (prog : SvmProgram)
    (hCpi : VerifyCpiHandler) (snap : Chain → α) :
    List CompiledTxEntry → Chain → Chain → List (α × α) → Prop where
  | nil (c : Chain) :
      SnapLogMatchesSeq progId prog hCpi snap [] c c []
  | cons {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {op : UInt8}
      {rest : List CompiledTxEntry} {c c1 c2 : Chain} {log : List (α × α)} :
      CompiledTxStep progId prog hCpi metas signers ix op c c1 →
      SnapLogMatchesSeq progId prog hCpi snap rest c1 c2 log →
      SnapLogMatchesSeq progId prog hCpi snap
        ((metas, signers, ix, op) :: rest) c c2 ((snap c, snap c1) :: log)

theorem SnapLogMatchesSeq.toCompiledTxSeq {α : Type} {progId : Pubkey} {prog : SvmProgram}
    {hCpi : VerifyCpiHandler} {snap : Chain → α}
    {steps : List CompiledTxEntry} {c0 cN : Chain} {log : List (α × α)}
    (h : SnapLogMatchesSeq progId prog hCpi snap steps c0 cN log) :
    CompiledTxSeq progId prog hCpi steps c0 cN := by
  induction h with
  | nil c => exact .nil c
  | cons hStep _ ih => exact .cons hStep ih

theorem SnapLogMatchesSeq.toSnapLogBounded {α : Type} {progId : Pubkey} {prog : SvmProgram}
    {hCpi : VerifyCpiHandler} {snap : Chain → α}
    {steps : List CompiledTxEntry} {c0 cN : Chain} {log : List (α × α)}
    (h : SnapLogMatchesSeq progId prog hCpi snap steps c0 cN log) :
    SnapLogBounded (snap c0) (snap cN) log := by
  induction h with
  | nil c => exact snapLogBounded_nil (snap c)
  | @cons _ _ _ _ _ c _ _ _ _ _ ih => exact snapLogBounded_cons (a := snap c) ih

/-- Extract a step-matched, continuous, endpoint-pinned snapshot log of length `steps.length`
    from any `CompiledTxSeq` and arbitrary chain projection `snap : Chain → α`. -/
theorem snapLogContinuous_of_compiledTxSeq {α : Type} {progId : Pubkey} {prog : SvmProgram}
    {hCpi : VerifyCpiHandler} {steps : List CompiledTxEntry} {c0 cN : Chain}
    (snap : Chain → α)
    (hSeq : CompiledTxSeq progId prog hCpi steps c0 cN) :
    ∃ log : List (α × α),
      log.length = steps.length ∧
      SnapLogMatchesSeq progId prog hCpi snap steps c0 cN log ∧
      SnapLogBounded (snap c0) (snap cN) log ∧
      SnapLogContinuous log := by
  induction hSeq with
  | nil c =>
    exact ⟨[], rfl, .nil c, snapLogBounded_nil (snap c), trivial⟩
  | @cons _ _ _ _ _ c c1 _ hStep _ ih =>
    obtain ⟨log, hLen, hMatch, hBnd, _⟩ := ih
    have hCons := snapLogBounded_cons (a := snap c) hBnd
    exact ⟨(snap c, snap c1) :: log, congrArg Nat.succ hLen, .cons hStep hMatch, hCons,
      snapLogBounded_to_continuous hCons⟩

end LeanSVM.Verify.ExactTrace

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.ExactTrace."
