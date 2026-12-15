/-
  Examples.Issue86Regression
  Regression suite for `aeyakovenko/lean-svm#86` (sBPF long-branch relaxation > 32,767 slots):
  1. Universal & kernel-checked fast-path identity (`relaxLongBranches` leaves in-range code intact).
  2. `> 36,000`-slot `#86` shape (`jcc` to far `mov64 r0, 1000` + `exit` and `lddw r0, 0xb00000000` + `exit`):
     fails raw `SBPF.assemble` with slot/total-slot diagnostics before relaxation, succeeds
     `SBPF.assemble` + `validateSbpfProgram` + `RequisiteVerifier.verifyProgram` after relaxation,
     and halts identically in `ProgramMachine` and `RawSbpfMachine` on taken and fallthrough paths.
  3. `> 36,000`-slot far non-exit join block (`ja` / `jcc` / non-invertible `jset`), `> 70,000`-slot
     multi-island chaining, and `> 36,000`-slot backward long branches.
  4. Real compiler `compileEntrypoint`, `--certify` (`compileEntrypointCertifiedStrict` /
     `diagnoseStrict`), and `ElfReplay` zero-regression verification.
-/
import LeanSVM
import LeanSVM.Compiler.CertifyBase
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace Examples.Issue86Regression

open LeanSVM
open LeanSVM.SBPF
open LeanSVM.SBPF.LongBranch
open LeanSVM.SBPF.AssembleSound
open LeanSVM.SBPF.RequisiteVerifier
open LeanSVM.Compiler
open LeanSVM.Compiler.ProgramMachine
open LeanSVM.Compiler.LowerObservation

/-! ## 1. Tail-Recursive Machine Steppers (Proved Equal to `machineRun` / `rawMachineRun`) -/

def runProgTail (insns : Array Insn) (rodata : ByteArray) : Nat → MachineState → MachineState
  | 0, s => s
  | n + 1, s =>
    match machineStep? insns rodata s with
    | some s' => runProgTail insns rodata n s'
    | none => s

private theorem machineStep?_none_stable (insns : Array Insn) (rodata : ByteArray)
    (s : MachineState) (h : machineStep? insns rodata s = none) :
    ∀ n, machineRun insns rodata n s = s := by
  intro n
  induction n with
  | zero => rfl
  | succ k ih => simp [machineRun, ih, h]

private theorem machineRun_shift (insns : Array Insn) (rodata : ByteArray)
    (s s' : MachineState) (h : machineStep? insns rodata s = some s') :
    ∀ n, machineRun insns rodata (n + 1) s = machineRun insns rodata n s' := by
  intro n
  induction n with
  | zero => simp [machineRun, h]
  | succ k ih =>
    rw [machineRun_succ, ih, ← machineRun_succ]

theorem runProgTail_eq_machineRun (insns : Array Insn) (rodata : ByteArray) :
    ∀ n s, runProgTail insns rodata n s = machineRun insns rodata n s
  | 0, _ => rfl
  | n + 1, s => by
    cases h : machineStep? insns rodata s with
    | none =>
      simp [runProgTail, h, machineStep?_none_stable insns rodata s h (n + 1)]
    | some s' =>
      simp [runProgTail, h, machineRun_shift insns rodata s s' h n,
        runProgTail_eq_machineRun insns rodata n s']

def runRawTail (bytes rodata : ByteArray) : Nat → MachineState → MachineState
  | 0, s => s
  | n + 1, s =>
    match rawMachineStep? bytes rodata s with
    | some s' => runRawTail bytes rodata n s'
    | none => s

private theorem rawMachineStep?_none_stable (bytes rodata : ByteArray)
    (s : MachineState) (h : rawMachineStep? bytes rodata s = none) :
    ∀ n, rawMachineRun bytes rodata n s = s := by
  intro n
  induction n with
  | zero => rfl
  | succ k ih => simp [rawMachineRun, ih, h]

private theorem rawMachineRun_shift (bytes rodata : ByteArray)
    (s s' : MachineState) (h : rawMachineStep? bytes rodata s = some s') :
    ∀ n, rawMachineRun bytes rodata (n + 1) s = rawMachineRun bytes rodata n s' := by
  intro n
  induction n with
  | zero => simp [rawMachineRun, h]
  | succ k ih =>
    rw [rawMachineRun, ih, ← rawMachineRun]

theorem runRawTail_eq_rawMachineRun (bytes rodata : ByteArray) :
    ∀ n s, runRawTail bytes rodata n s = rawMachineRun bytes rodata n s
  | 0, _ => rfl
  | n + 1, s => by
    cases h : rawMachineStep? bytes rodata s with
    | none =>
      simp [runRawTail, h, rawMachineStep?_none_stable bytes rodata s h (n + 1)]
    | some s' =>
      simp [runRawTail, h, rawMachineRun_shift bytes rodata s s' h n,
        runRawTail_eq_rawMachineRun bytes rodata n s']

/-! ## 2. Kernel-Checked Fast-Path Identity & Execution Witnesses (`decide +kernel`) -/

def smallSample : Array Insn :=
  #[.label "entrypoint",
    .jccImm .eq .r1 0 "err",
    .alu64Imm .mov .r0 0,
    .exit,
    .label "err",
    .alu64Imm .mov .r0 1000,
    .exit]

theorem smallSample_inRange : allBranchesInRange smallSample = true := by
  decide +kernel

theorem smallSample_identity : relaxLongBranches smallSample = smallSample :=
  relaxLongBranches_eq_self_of_allInRange smallSample smallSample_inRange

theorem smallSample_assembles :
    (SBPF.assemble (relaxLongBranches smallSample) 0 0).isOk = true := by
  decide +kernel

theorem smallSample_exec_matches :
    let x0 : Input := { ptr := 0, initMem := fun _ => 0, initStackSp := 0x200000000, hostState := {} }
    let x1 : Input := { x0 with ptr := 1 }
    let asmBytes :=
      match SBPF.assemble (relaxLongBranches smallSample) 0 0 with
      | .ok a => a.bytes
      | .error _ => ByteArray.empty
    (machineRun smallSample ByteArray.empty 8 (initState x0)).status = .halted ∧
    (machineRun smallSample ByteArray.empty 8 (initState x0)).regs Reg.r0 = 1000 ∧
    (rawMachineRun asmBytes ByteArray.empty 8 (initState x0)).status = .halted ∧
    (rawMachineRun asmBytes ByteArray.empty 8 (initState x0)).regs Reg.r0 = 1000 ∧
    (machineRun smallSample ByteArray.empty 8 (initState x1)).status = .halted ∧
    (machineRun smallSample ByteArray.empty 8 (initState x1)).regs Reg.r0 = 0 ∧
    (rawMachineRun asmBytes ByteArray.empty 8 (initState x1)).status = .halted ∧
    (rawMachineRun asmBytes ByteArray.empty 8 (initState x1)).regs Reg.r0 = 0 := by
  decide +kernel

/-! ## 3. Full `> 36,000`-Slot & `> 70,000`-Slot Regression Suite + `--certify` Checks -/

private def mkInput (ptrVal : UInt64) : Input :=
  { ptr := ptrVal
    initMem := fun _ => 0
    initStackSp := 0x200000000
    hostState := {} }

private def containsSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

private def verifyExecutionParity (label : String) (orig relaxed : Array Insn)
    (bytes : ByteArray) (ptrVal expectedR0 : UInt64) (fuel : Nat) : Lean.Elab.Term.TermElabM Unit := do
  let s0 := initState (mkInput ptrVal)
  let stOrig := runProgTail orig ByteArray.empty fuel s0
  let stRel := runProgTail relaxed ByteArray.empty fuel s0
  let stRaw := runRawTail bytes ByteArray.empty fuel s0
  if stOrig.status != .halted || stOrig.regs Reg.r0 != expectedR0 then
    throwError
      "{label} (ptr={ptrVal}): orig ProgramMachine status={repr stOrig.status} r0={stOrig.regs Reg.r0}"
  if stRel.status != .halted || stRel.regs Reg.r0 != expectedR0 then
    throwError
      "{label} (ptr={ptrVal}): relaxed ProgramMachine status={repr stRel.status} r0={stRel.regs Reg.r0}"
  if stRaw.status != .halted || stRaw.regs Reg.r0 != expectedR0 then
    throwError
      "{label} (ptr={ptrVal}): RawSbpfMachine status={repr stRaw.status} r0={stRaw.regs Reg.r0}"

private def checkRelaxedAssemblesAndVerifies (label : String) (orig : Array Insn) :
    Lean.Elab.Term.TermElabM (Array Insn × ByteArray) := do
  match SBPF.assemble orig 0 0 with
  | .ok _ => throwError "{label}: expected raw SBPF.assemble to fail before relaxation"
  | .error msg =>
    if !containsSubstr msg "out of Int16 range" ||
       !containsSubstr msg "at slot " ||
       !containsSubstr msg "total slots " then
      throwError "{label}: unexpected assemble error diagnostic: {msg}"
  let relaxed := SBPF.relaxLongBranches orig
  if !SBPF.allBranchesInRange relaxed then
    throwError "{label}: allBranchesInRange failed after relaxLongBranches"
  if let .error err := validateSbpfProgram label relaxed 0 then
    throwError "{label}: validateSbpfProgram failed: {err}"
  let asm ← match SBPF.assemble relaxed 0 0 with
    | .ok a => pure a
    | .error err => throwError "{label}: SBPF.assemble failed after relaxation: {err}"
  if let .error verr := verifyProgram asm.bytes then
    throwError "{label}: RequisiteVerifier.verifyProgram failed: {repr verr}"
  return (relaxed, asm.bytes)

namespace CertifyCheck
def entrypoint (input : Ptr) : SolanaM Unit := do
  let v ← loadU64 input 0
  SolanaM.require (v == 42) 7
end CertifyCheck

open Lean Elab Command in
run_elab do
  -- (A) #86 exact shape (> 36,000 slots): jcc to far `mov64 r0, 1000` + `exit` and `lddw r0, 0xb00000000` + `exit`
  let filler36k := Array.replicate 18050 (Insn.lddw .r2 1)
  let progTinyExit : Array Insn :=
    #[.label "entrypoint",
      .jccImm .eq .r1 0 "far_err1",
      .jccImm .eq .r1 2 "far_err2"] ++
    filler36k ++
    #[.alu64Imm .mov .r0 0, .exit,
      .label "far_err1", .alu64Imm .mov .r0 1000, .exit,
      .label "far_err2", .lddw .r0 0xb00000000, .exit]
  let (relTiny, bytesTiny) ← checkRelaxedAssemblesAndVerifies "tiny_exit_36k" progTinyExit
  verifyExecutionParity "tiny_exit_36k" progTinyExit relTiny bytesTiny 0 1000 18100
  verifyExecutionParity "tiny_exit_36k" progTinyExit relTiny bytesTiny 2 0xb00000000 18100
  verifyExecutionParity "tiny_exit_36k" progTinyExit relTiny bytesTiny 1 0 18100

  -- (B) > 36,000-slot forward ja / jcc / non-invertible jset to far non-exit join block (trampoline islands)
  let progJoin : Array Insn :=
    (#[.label "entrypoint",
        .jccImm .eq .r1 0 "far_join",
        .jccImm .set .r1 4 "far_join",
        .jccImm .eq .r1 1 "fallthrough_ok",
        .ja "far_join",
        .label "fallthrough_ok"] : Array Insn) ++
    filler36k ++
    #[.alu64Imm .mov .r0 77, .exit,
      .label "far_join",
      .alu64Imm .mov .r0 10,
      .alu64Imm .add .r0 20,
      .alu64Imm .add .r0 30,
      .alu64Imm .add .r0 40,
      .exit]
  let (relJoin, bytesJoin) ← checkRelaxedAssemblesAndVerifies "trampoline_join_36k" progJoin
  verifyExecutionParity "trampoline_join_36k" progJoin relJoin bytesJoin 0 100 18100
  verifyExecutionParity "trampoline_join_36k" progJoin relJoin bytesJoin 4 100 18100
  verifyExecutionParity "trampoline_join_36k" progJoin relJoin bytesJoin 9 100 18100
  verifyExecutionParity "trampoline_join_36k" progJoin relJoin bytesJoin 1 77 18100

  -- (C) > 70,000-slot multi-island chaining + > 36,000-slot backward long branch
  let filler70k := Array.replicate 35500 (Insn.lddw .r2 1)
  let progChainBwd : Array Insn :=
    (#[.label "entrypoint",
        .jccImm .eq .r1 0 "far_fwd",
        .ja "after_early_ret",
        .label "early_ret",
        .alu64Imm .mov .r0 99,
        .exit,
        .label "after_early_ret"] : Array Insn) ++
    filler70k ++
    #[.jccImm .eq .r1 9 "early_ret",
      .alu64Imm .mov .r0 11,
      .exit,
      .label "far_fwd",
      .alu64Imm .mov .r0 50,
      .alu64Imm .add .r0 5,
      .alu64Imm .add .r0 0,
      .alu64Imm .add .r0 0,
      .exit]
  let (relChain, bytesChain) ← checkRelaxedAssemblesAndVerifies "chain_and_bwd_70k" progChainBwd
  verifyExecutionParity "chain_and_bwd_70k" progChainBwd relChain bytesChain 0 55 35600
  verifyExecutionParity "chain_and_bwd_70k" progChainBwd relChain bytesChain 9 99 35600
  verifyExecutionParity "chain_and_bwd_70k" progChainBwd relChain bytesChain 1 11 35600

  -- (D) Compiler Driver + --certify + ElfReplay zero-regression check
  let env ← getEnv
  match compileEntrypoint env ``CertifyCheck.entrypoint {} with
  | .error err => throwError "compileEntrypoint failed: {err}"
  | .ok res =>
    if !allBranchesInRange res.insns then
      throwError "compileEntrypoint produced out-of-range branches"
    if relaxLongBranches res.insns != res.insns then
      throwError "relaxLongBranches mutated an in-range compiled program"
  match diagnoseStrict env ``CertifyCheck.entrypoint {} with
  | .error err => throwError "diagnoseStrict failed: {repr err}"
  | .ok _ => pure ()
  match compileEntrypointCertifiedStrict env ``CertifyCheck.entrypoint {} with
  | .error err => throwError "compileEntrypointCertifiedStrict failed: {err}"
  | .ok certRes =>
    if !allBranchesInRange certRes.insns then
      throwError "certified compilation produced out-of-range branches"
    if relaxLongBranches certRes.insns != certRes.insns then
      throwError "relaxLongBranches mutated an in-range certified program"
  if relaxLongBranches ElfReplay.demoInsns != ElfReplay.demoInsns then
    throwError "relaxLongBranches mutated ElfReplay.demoInsns"

  -- (E) Negative tests: unresolved references to `__lb_skip_0` / `__lb_isl_0` must NOT be captured
  let progUnresSkip : Array Insn :=
    (#[.label "entrypoint",
        .jccImm .eq .r1 0 "far_err1",
        .jccImm .eq .r1 5 "__lb_skip_0"] : Array Insn) ++
    filler36k ++
    #[.alu64Imm .mov .r0 0, .exit,
      .label "far_err1", .alu64Imm .mov .r0 1000, .exit]
  let relUnresSkip := SBPF.relaxLongBranches progUnresSkip
  match SBPF.assemble relUnresSkip 0 0 with
  | .ok _ => throwError "unresolved __lb_skip_0 was accidentally captured by relaxLongBranches!"
  | .error msg =>
    if !containsSubstr msg "undefined sBPF label: __lb_skip_0" then
      throwError "expected undefined __lb_skip_0 error, got: {msg}"

  let progUnresIsl : Array Insn :=
    (#[.label "entrypoint",
        .jccImm .eq .r1 0 "far_join",
        .callLocal "__lb_isl_0"] : Array Insn) ++
    filler36k ++
    #[.alu64Imm .mov .r0 0, .exit,
      .label "far_join",
      .alu64Imm .mov .r0 10,
      .alu64Imm .add .r0 20,
      .alu64Imm .add .r0 30,
      .alu64Imm .add .r0 40,
      .exit]
  let relUnresIsl := SBPF.relaxLongBranches progUnresIsl
  match SBPF.assemble relUnresIsl 0 0 with
  | .ok _ => throwError "unresolved __lb_isl_0 was accidentally captured by relaxLongBranches!"
  | .error msg =>
    if !containsSubstr msg "undefined sBPF label: __lb_isl_0" then
      throwError "expected undefined __lb_isl_0 error, got: {msg}"

end Examples.Issue86Regression

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM
  (LeanSVM.Verify.Hygiene.auditNamespace "Examples.Issue86Regression.")
