/-
  LeanSVM.Verify.CostedSyscallRegression
  Regression for issue #92 ("V3Machine / CostedLiveness bill a syscall 1 CU, Agave bills 101").
  The issue's program calls `sol_log_compute_units_` three times, then exits with `r0 = 0`.
  It is 5 instructions and 3 syscalls, so Agave needs `5 + 3 * 100 = 305` CU. Before the fix
  `CostedHaltsWithinMaxCu … 5` held for it. Here, on the real assembled `.text`:
  - budget `305` halts with `r0 = 0` and consumes exactly `305` CU,
  - budget `304` runs out of compute at the final `exit`,
  - budget `250` (the issue's 400 CU limit minus the 150 CU ComputeBudget instruction) runs out
    of compute inside the third syscall,
  - budget `5` runs out of compute inside the first syscall,
  and `CostedHalts` is refuted at `5`, `250` and `304` and proved at `305`.
-/
import LeanSVM.Verify.CostedLiveness

set_option autoImplicit false

namespace LeanSVM.Verify.CostedSyscallRegression

open LeanSVM LeanSVM.SBPF LeanSVM.SBPF.RequisiteVerifier LeanSVM.SBPF.V3Machine
open LeanSVM.SBPF.SyscallCost LeanSVM.SBPF.V3MachineCu LeanSVM.Verify.CostedLiveness
open LeanSVM.Compiler.ProgramMachine LeanSVM.Compiler.LowerObservation

/-! ### 1. The issue's program -/

/-- Three `sol_log_compute_units_` calls, then `r0 := 0` and `exit`. -/
def logCu3Insns : Array SBPF.Insn :=
  #[.callSyscall "sol_log_compute_units_", .callSyscall "sol_log_compute_units_",
    .callSyscall "sol_log_compute_units_", .alu64Imm .mov .r0 0, .exit]

/-- The assembled `.text` of `logCu3Insns`. -/
def logCu3Text : ByteArray :=
  match SBPF.assemble logCu3Insns 0 0 with
  | .ok asm => asm.bytes
  | .error _ => ByteArray.empty

def logCu3Input : Input :=
  { ptr := 0x100, initMem := fun _ => 0, initStackSp := 0x2000, hostState := {} }

def logCu3Regions : List MemoryRegion :=
  defaultRegions 0x8 0 0x1000 0x2000 0x300000000 4096 0x100 64

/-- No CPI is made, so the callee-side oracle is irrelevant and fixed to `0`. -/
def noCalleeCu : CalleeCuOracle := fun _ _ => 0

/-- The issue's program started with `budget` compute units. -/
def logCu3Start (budget : Nat) : V3MachineState :=
  initV3State 0 logCu3Regions noCalleeCu budget logCu3Input

/-- The assembled text is 5 instruction slots and passes the sBPF v3 verifier. -/
theorem logCu3Text_verified :
    logCu3Text.size = 40 ∧ verifyProgram logCu3Text = .ok () := by decide +kernel

/-! ### 2. Exact threshold: 305 CU -/

/-- **REGRESSION (#92)**: with budget `305` the program halts with `r0 = 0` having consumed
    exactly `305` CU, which is `5` instructions plus `3 * 100` for the syscalls. -/
theorem logCu3_budget_305_halts :
    (v3MachineRun logCu3Text 5 (logCu3Start 305)).status = .halted ∧
    (v3MachineRun logCu3Text 5 (logCu3Start 305)).regs .r0 = 0 ∧
    (v3MachineRun logCu3Text 5 (logCu3Start 305)).cuRemaining = 0 ∧
    v3RunCu logCu3Text 5 (logCu3Start 305) = 305 := by decide +kernel

/-- **REGRESSION (#92)**: with budget `304` the three syscalls and the `mov` consume all 304 CU
    and the final `exit` runs out of compute. -/
theorem logCu3_budget_304_ooc :
    (v3MachineRun logCu3Text 5 (logCu3Start 304)).status = .fault .exceededMaxInstructions ∧
    (v3MachineRun logCu3Text 5 (logCu3Start 304)).pc = 4 ∧
    (v3MachineRun logCu3Text 5 (logCu3Start 304)).cuRemaining = 0 := by decide +kernel

/-- **REGRESSION (#92)**: with the issue's budget `250` the third `sol_log_compute_units_`
    fails its `consume_checked` (47 CU left, 100 needed), matching LiteSVM. -/
theorem logCu3_budget_250_ooc_in_third_syscall :
    (v3MachineRun logCu3Text 2 (logCu3Start 250)).status = .running ∧
    (v3MachineRun logCu3Text 2 (logCu3Start 250)).cuRemaining = 48 ∧
    (v3MachineRun logCu3Text 3 (logCu3Start 250)).status = .fault .computationalBudgetExceeded ∧
    (v3MachineRun logCu3Text 3 (logCu3Start 250)).pc = 2 ∧
    (v3MachineRun logCu3Text 3 (logCu3Start 250)).cuRemaining = 0 := by decide +kernel

/-- **REGRESSION (#92)**: with budget `5` (the budget the pre-fix model accepted) the very
    first syscall fails its `consume_checked` (4 CU left, 100 needed). -/
theorem logCu3_budget_5_ooc :
    (v3MachineRun logCu3Text 1 (logCu3Start 5)).status = .fault .computationalBudgetExceeded ∧
    (v3MachineRun logCu3Text 1 (logCu3Start 5)).pc = 0 ∧
    (v3MachineRun logCu3Text 1 (logCu3Start 5)).cuRemaining = 0 := by decide +kernel

/-! ### 3. `CostedHalts` at each budget -/

/-- **REGRESSION (#92)**: the issue's witness is now refuted. `CostedHalts` fails at budget
    `5` for every output. -/
theorem logCu3_not_costed_halts_5 (y : Output) :
    ¬ CostedHalts logCu3Text ByteArray.empty logCu3Regions 0 noCalleeCu 5 logCu3Input y :=
  not_costed_halts_of_fault y 1 .computationalBudgetExceeded logCu3_budget_5_ooc.1

/-- `CostedHalts` fails at the issue's budget `250` for every output. -/
theorem logCu3_not_costed_halts_250 (y : Output) :
    ¬ CostedHalts logCu3Text ByteArray.empty logCu3Regions 0 noCalleeCu 250 logCu3Input y :=
  not_costed_halts_of_fault y 3 .computationalBudgetExceeded
    logCu3_budget_250_ooc_in_third_syscall.2.2.1

/-- `CostedHalts` fails one CU below the threshold, at budget `304`, for every output. -/
theorem logCu3_not_costed_halts_304 (y : Output) :
    ¬ CostedHalts logCu3Text ByteArray.empty logCu3Regions 0 noCalleeCu 304 logCu3Input y :=
  not_costed_halts_of_fault y 5 .exceededMaxInstructions logCu3_budget_304_ooc.1

/-- Final state of the 5-step run at budget `305`. -/
def logCu3End : V3MachineState := v3MachineRun logCu3Text 5 (logCu3Start 305)

/-- Output observed at the end of the budget-`305` run. -/
def logCu3Out : Output :=
  { retCode := logCu3End.regs .r0, finalMem := logCu3End.mem, finalHost := logCu3End.host }

/-- **REGRESSION (#92)**: at budget `305` the program satisfies `CostedHaltsWithinMaxCu` with
    return code `0`. -/
theorem logCu3_costed_halts_305 :
    CostedHaltsWithinMaxCu logCu3Text ByteArray.empty logCu3Regions 0 noCalleeCu 305
      logCu3Input logCu3Out ∧ logCu3Out.retCode = 0 := by
  obtain ⟨hSt, hR0, hCu, _⟩ := logCu3_budget_305_halts
  have hSt' : logCu3End.status = .halted := hSt
  have hCu' : logCu3End.cuRemaining = 0 := hCu
  have hIn : V3InputRel ByteArray.empty logCu3Regions 0 noCalleeCu 305 logCu3Input (logCu3Start 305) :=
    ⟨⟨rfl, fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩, rfl, rfl, rfl, rfl, rfl⟩
  have hHalt : logCu3End.toMachineState.status = .halted := by
    simp only [V3MachineState.toMachineState, hSt', V3Status.toStatus]
  have hOut : MachineOutputRel logCu3End.toMachineState logCu3Out := ⟨hHalt, rfl, rfl, rfl⟩
  have hLe : logCu3End.cuRemaining ≤ 305 := by
    rw [hCu']
    exact Nat.zero_le _
  have hRet : logCu3Out.retCode = 0 := by
    simp only [logCu3Out, logCu3End]
    exact hR0
  exact ⟨⟨by decide, logCu3Start 305, logCu3End, 305 - logCu3End.cuRemaining, hIn,
    ⟨5, by decide, rfl⟩, hSt', hOut, rfl, Nat.sub_le _ _, hLe⟩, hRet⟩

/-- Every `CostedHalts` run of the program at budget `305` returns `0` and consumes exactly
    `305` CU. -/
theorem logCu3_costed_cu_exact_305 (y : Output)
    (h : CostedHalts logCu3Text ByteArray.empty logCu3Regions 0 noCalleeCu 305 logCu3Input y) :
    y.retCode = 0 ∧ 305 - logCu3End.cuRemaining = 305 := by
  obtain ⟨⟨_, h'⟩, hR⟩ := logCu3_costed_halts_305
  have hY := costed_halts_deterministic rfl h h'
  subst hY
  have hCu : logCu3End.cuRemaining = 0 := logCu3_budget_305_halts.2.2.1
  exact ⟨hR, by rw [hCu]⟩

end LeanSVM.Verify.CostedSyscallRegression

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM
  (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CostedSyscallRegression.")
