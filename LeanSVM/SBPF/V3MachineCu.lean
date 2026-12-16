/-
  LeanSVM.SBPF.V3MachineCu
  Exact compute-unit accounting for `LeanSVM.SBPF.V3Machine` (issue #92): every executed
  instruction costs `1` CU plus its Agave syscall charge `insnSyscallCu`.
  - `v3StepAt_cu`: one decoded instruction lowers the meter by exactly its syscall charge.
  - `v3StepCu` / `v3RunCu`: the CU charged by one step and by a `k`-step run.
  - `v3MachineRun_cu_exact`: `cuRemaining` after `k` steps is the budget minus `v3RunCu`.
  - `v3MachineRun_cu_covered`: a run that has not faulted never truncated the meter, so its
    consumption `v3RunCu` is at most the starting budget.
-/
import LeanSVM.SBPF.V3Machine

set_option autoImplicit false

namespace LeanSVM.SBPF.V3MachineCu

open LeanSVM LeanSVM.SBPF LeanSVM.SBPF.RawBytes LeanSVM.SBPF.RawDecoder LeanSVM.SBPF.AssembleSound
open LeanSVM.SBPF.V3Decode LeanSVM.SBPF.RequisiteVerifier LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.ProgramMachine LeanSVM.Compiler.LowerObservation
open LeanSVM.SBPF.SyscallCost LeanSVM.SBPF.V3Machine

/-! ### 1. One decoded instruction -/

/-- Agave syscall charge of a decoded `V3Insn` (`0` unless it is a syscall). -/
def v3InsnSyscallCu (vs : V3MachineState) : V3Insn → Nat
  | .core c => insnSyscallCu vs c
  | _ => 0

theorem v3CallSyscall_cu (vs : V3MachineState) (adv : Nat) (sym : String) :
    (v3CallSyscall vs adv sym).cuRemaining =
      vs.cuRemaining - insnSyscallCu vs (.callSyscall sym) := by
  unfold v3CallSyscall
  split
  · next h => exact (Nat.sub_eq_zero_of_le (Nat.le_of_lt h)).symm
  · cases solanaSyscallSem.call sym (v3SyscallArgs vs) vs.mem vs.host with
    | none => rfl | some _ => rfl

theorem v3StepCore_cu (vs : V3MachineState) (insn : SBPF.Insn) (adv : Nat) :
    (v3StepCore vs insn adv).cuRemaining = vs.cuRemaining - insnSyscallCu vs insn := by
  have hJ : ∀ t, (v3Jump vs adv t).cuRemaining = vs.cuRemaining := fun t => by
    simp only [v3Jump]
    split
    · rfl
    · rfl
  cases insn with
  | ja t => exact hJ t
  | jccReg _ _ _ t | jccImm _ _ _ t =>
    simp only [v3StepCore, insnSyscallCu, Nat.sub_zero]
    split
    · exact hJ t
    · rfl
  | callLocal t =>
    simp only [v3StepCore, insnSyscallCu, Nat.sub_zero]
    split
    · rfl
    · split
      · rfl
      · rfl
  | callSyscall sym => exact v3CallSyscall_cu vs adv sym
  | exit =>
    simp only [v3StepCore, insnSyscallCu, Nat.sub_zero]
    cases vs.frames with | nil => rfl | cons _ _ => rfl
  | ldx _ _ _ _ | stx _ _ _ _ | stImm _ _ _ _ =>
    simp only [v3StepCore, v3ApplyCoreStraight, insnSyscallCu, Nat.sub_zero]
    split
    · rfl
    · rfl
  | label _ | alu64Reg _ _ _ | alu64Imm _ _ _ | alu32Reg _ _ _ | alu32Imm _ _ _
  | neg64 _ | lddw _ _ | lddwRodata _ _ =>
    simp only [v3StepCore, v3ApplyCoreStraight, insnSyscallCu, Nat.sub_zero]
    cases execInsnChecked _ _ with
    | error e =>
      cases e
      exact rfl
    | ok _ => rfl

/-- **THEOREM (`v3StepAt_cu`)**: executing one decoded instruction lowers the meter by exactly
    its Agave syscall charge (truncating at `0` when the charge exceeds the meter). -/
theorem v3StepAt_cu (bytes : ByteArray) (vs : V3MachineState) (insn : V3Insn) (adv : Nat) :
    (v3StepAt bytes vs insn adv).cuRemaining = vs.cuRemaining - v3InsnSyscallCu vs insn := by
  have hJump : ∀ t, (v3Jump vs adv t).cuRemaining = vs.cuRemaining := fun t => by
    simp only [v3Jump]
    split
    · rfl
    · rfl
  cases insn with
  | jmp32Reg _ _ _ t | jmp32Imm _ _ _ t =>
    simp only [v3StepAt, v3InsnSyscallCu, Nat.sub_zero]
    split
    · exact hJump t
    · rfl
  | endian _ _ _ | neg32 _ => rfl
  | callReg _ =>
    simp only [v3StepAt, v3InsnSyscallCu, Nat.sub_zero]
    split
    · rfl
    · split
      · rfl
      · rfl
  | core c => exact v3StepCore_cu vs c adv

/-- A step that does not fault was fully paid for: the syscall charge fit in the meter. -/
theorem v3StepAt_cu_covered (bytes : ByteArray) (vs : V3MachineState) (insn : V3Insn) (adv : Nat)
    (hOk : ∀ f, (v3StepAt bytes vs insn adv).status ≠ .fault f) :
    v3InsnSyscallCu vs insn ≤ vs.cuRemaining := by
  cases insn with
  | core c =>
    cases c with
    | callSyscall sym =>
      refine Nat.le_of_not_lt (fun hlt => hOk .computationalBudgetExceeded ?_)
      have hlt' : vs.cuRemaining < insnSyscallCu vs (.callSyscall sym) := hlt
      simp only [v3StepAt, v3StepCore, v3CallSyscall, hlt', ↓reduceIte]
    | _ => exact Nat.zero_le _
  | _ => exact Nat.zero_le _

/-! ### 2. Steps and runs -/

/-- CU charged by the step taken from `vs`: nothing once stopped, otherwise `1` for the
    instruction plus its syscall charge. -/
def v3StepCu (bytes : ByteArray) (vs : V3MachineState) : Nat :=
  match vs.status with
  | .halted | .fault _ => 0
  | .running =>
    match decodeV3InsnAt bytes vs.pc with
    | .error _ => 1
    | .ok (insn, _) => 1 + v3InsnSyscallCu vs insn

/-- Total CU charged by the first `k` steps from `vs`. -/
def v3RunCu (bytes : ByteArray) : Nat → V3MachineState → Nat
  | 0, _ => 0
  | k + 1, vs => v3RunCu bytes k vs + v3StepCu bytes (v3MachineRun bytes k vs)

theorem v3StepCu_not_running (bytes : ByteArray) (vs : V3MachineState)
    (h : vs.status ≠ .running) : v3StepCu bytes vs = 0 := by
  unfold v3StepCu
  cases hs : vs.status with
  | running => exact absurd hs h
  | halted | fault _ => rfl

/-- **THEOREM (`v3MachineStep?_cu_exact`)**: a machine step charges exactly `v3StepCu`. -/
theorem v3MachineStep?_cu_exact {bytes : ByteArray} {vs vs' : V3MachineState}
    (hStep : v3MachineStep? bytes vs = some vs') :
    vs'.cuRemaining = vs.cuRemaining - v3StepCu bytes vs := by
  unfold v3MachineStep? at hStep
  unfold v3StepCu
  cases hSt : vs.status with
  | halted | fault _ => simp [hSt] at hStep
  | running =>
    simp only [hSt] at hStep
    by_cases hZero : (vs.cuRemaining == 0) = true
    · simp only [hZero, ↓reduceIte, Option.some.injEq] at hStep
      subst hStep
      have hZ : vs.cuRemaining = 0 := beq_iff_eq.mp hZero
      simp only [hZ, Nat.zero_sub]
    · have hFalse : (vs.cuRemaining == 0) = false := Bool.eq_false_iff.mpr hZero
      simp only [hFalse, Bool.false_eq_true, ↓reduceIte] at hStep
      cases hDec : decodeV3InsnAt bytes vs.pc with
      | error err =>
        simp only [hDec, Option.some.injEq] at hStep
        subst hStep
        rfl
      | ok p =>
        rcases p with ⟨insn, adv⟩
        simp only [hDec, Option.some.injEq] at hStep
        subst hStep
        rw [v3StepAt_cu]
        exact Nat.sub_sub _ _ _

/-- A step that lands in a non-fault state was fully paid for. -/
theorem v3MachineStep?_cu_covered {bytes : ByteArray} {vs vs' : V3MachineState}
    (hStep : v3MachineStep? bytes vs = some vs') (hOk : ∀ f, vs'.status ≠ .fault f) :
    v3StepCu bytes vs ≤ vs.cuRemaining := by
  unfold v3MachineStep? at hStep
  unfold v3StepCu
  cases hSt : vs.status with
  | halted | fault _ => simp [hSt] at hStep
  | running =>
    simp only [hSt] at hStep
    by_cases hZero : (vs.cuRemaining == 0) = true
    · simp only [hZero, ↓reduceIte, Option.some.injEq] at hStep
      subst hStep
      exact absurd rfl (hOk .exceededMaxInstructions)
    · have hFalse : (vs.cuRemaining == 0) = false := Bool.eq_false_iff.mpr hZero
      have hPos : 0 < vs.cuRemaining := Nat.pos_of_ne_zero (fun h => hZero (beq_iff_eq.mpr h))
      simp only [hFalse, Bool.false_eq_true, ↓reduceIte] at hStep
      cases hDec : decodeV3InsnAt bytes vs.pc with
      | error err => exact hPos
      | ok p =>
        rcases p with ⟨insn, adv⟩
        simp only [hDec, Option.some.injEq] at hStep
        subst hStep
        have hC := v3StepAt_cu_covered bytes
          { vs with cuRemaining := vs.cuRemaining - 1, status := .running } insn adv hOk
        have hEq : v3InsnSyscallCu { vs with cuRemaining := vs.cuRemaining - 1, status := .running } insn =
            v3InsnSyscallCu vs insn := by
          cases insn with
          | core c => cases c with
            | callSyscall _ => rfl
            | _ => rfl
          | _ => rfl
        rw [hEq] at hC
        change v3InsnSyscallCu vs insn ≤ vs.cuRemaining - 1 at hC
        change 1 + v3InsnSyscallCu vs insn ≤ vs.cuRemaining
        omega

/-- Only a stopped state has no successor. -/
theorem v3MachineStep?_none_not_running {bytes : ByteArray} {vs : V3MachineState}
    (h : v3MachineStep? bytes vs = none) : vs.status ≠ .running := fun hR => by
  simp only [v3MachineStep?, hR] at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h

/-- **THEOREM (`v3MachineRun_cu_exact`)**: after `k` steps the meter equals the starting budget
    minus the exact instruction and syscall CU charged so far. -/
theorem v3MachineRun_cu_exact (bytes : ByteArray) (k : Nat) (vs : V3MachineState) :
    (v3MachineRun bytes k vs).cuRemaining = vs.cuRemaining - v3RunCu bytes k vs := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [v3MachineRun, v3RunCu]
    cases hStep : v3MachineStep? bytes (v3MachineRun bytes k vs) with
    | none =>
      have hNR := v3MachineStep?_none_not_running hStep
      rw [v3StepCu_not_running bytes _ hNR, Nat.add_zero]
      exact ih
    | some vs' =>
      have hE := v3MachineStep?_cu_exact hStep
      rw [ih] at hE
      exact hE.trans (Nat.sub_sub _ _ _)

/-- The meter never increases. -/
theorem v3MachineRun_cu_le (bytes : ByteArray) (k : Nat) (vs : V3MachineState) :
    (v3MachineRun bytes k vs).cuRemaining ≤ vs.cuRemaining := by
  rw [v3MachineRun_cu_exact]
  exact Nat.sub_le _ _

theorem v3MachineStep?_not_running (bytes : ByteArray) (vs : V3MachineState)
    (h : vs.status ≠ .running) : v3MachineStep? bytes vs = none := by
  cases hs : vs.status with
  | running => exact absurd hs h
  | halted | fault _ => simp [v3MachineStep?, hs]

/-- **THEOREM (`v3MachineRun_cu_covered`)**: a run that has not faulted paid for every step in
    full, so its exact consumption `v3RunCu` fits in the starting budget. -/
theorem v3MachineRun_cu_covered (bytes : ByteArray) (k : Nat) (vs : V3MachineState)
    (hOk : ∀ f, (v3MachineRun bytes k vs).status ≠ .fault f) :
    v3RunCu bytes k vs ≤ vs.cuRemaining := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [v3RunCu]
    cases hStep : v3MachineStep? bytes (v3MachineRun bytes k vs) with
    | none =>
      have hEq : v3MachineRun bytes (k + 1) vs = v3MachineRun bytes k vs := by
        rw [v3MachineRun, hStep]
      rw [hEq] at hOk
      have hNR := v3MachineStep?_none_not_running hStep
      rw [v3StepCu_not_running bytes _ hNR, Nat.add_zero]
      exact ih hOk
    | some vs' =>
      have hEq : v3MachineRun bytes (k + 1) vs = vs' := by rw [v3MachineRun, hStep]
      rw [hEq] at hOk
      have hRun : (v3MachineRun bytes k vs).status = .running := by
        cases hS : (v3MachineRun bytes k vs).status with
        | running => rfl
        | halted =>
          rw [v3MachineStep?_not_running bytes _ (by simp [hS])] at hStep
          cases hStep
        | fault _ =>
          rw [v3MachineStep?_not_running bytes _ (by simp [hS])] at hStep
          cases hStep
      have hPrev := ih (fun f hf => by
        rw [hRun] at hf
        cases hf)
      have hCov := v3MachineStep?_cu_covered hStep hOk
      rw [v3MachineRun_cu_exact] at hCov
      omega

end LeanSVM.SBPF.V3MachineCu

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM
  (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.SBPF.V3MachineCu.")
