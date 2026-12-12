import LeanSVM.Compiler.CertifiedExecutionGate
import LeanSVM.Compiler.ProgramMachine

/-! Restricted whole-machine validation for the runtime addition-by-seven
fixture. Full structural equality of the emitted instruction stream, not a
hash or unchecked Boolean equality, selects a kernel-proved machine run.
No general IR-to-machine theorem or ELF loader correspondence is claimed. -/
namespace LeanSVM.Compiler.ScalarMachineGate

open LeanSVM.SBPF
open LowerSource LowerSemantics LowerObservation LoweringScalarFragment
open ProgramMachine CertifiedElf

deriving instance DecidableEq for Insn

inductive Shape where
  | r1
  | r2
  | r0
  | r6
  | r6r7
  deriving DecidableEq

def code : Shape → Array Insn
  | .r1 => #[.label "entrypoint", .alu64Imm .add .r1 7, .alu64Reg .mov .r0 .r1, .exit]
  | .r2 => #[.label "entrypoint", .alu64Reg .mov .r2 .r1, .alu64Imm .add .r2 7, .alu64Reg .mov .r0 .r2, .exit]
  | .r0 => #[.label "entrypoint", .alu64Reg .mov .r0 .r1, .alu64Imm .add .r0 7, .exit]
  | .r6 => #[.label "entrypoint", .alu64Reg .mov .r6 .r1, .alu64Imm .add .r6 7, .alu64Reg .mov .r0 .r6, .exit]
  | .r6r7 => #[.label "entrypoint", .alu64Reg .mov .r6 .r1, .alu64Reg .mov .r7 .r6, .alu64Imm .add .r7 7, .alu64Reg .mov .r0 .r7, .exit]

def fuel : Shape → Nat
  | .r1 => 4
  | .r2 => 5
  | .r0 => 4
  | .r6 => 5
  | .r6r7 => 6

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem machine_halts (s : Shape) (x : Input) :
    MachineHalts (code s) ByteArray.empty x (output (.inputAdd 7) x) := by
  refine ⟨initState x, machineRun (code s) ByteArray.empty (fuel s) (initState x),
    ⟨rfl, ?_⟩, ⟨fuel s, rfl⟩, ?_⟩
  · intro k hk
    have hSize : ByteArray.empty.size = 0 := rfl
    rw [hSize] at hk
    exact absurd hk (Nat.not_lt_zero k)
  · cases s <;> exact ⟨rfl, rfl, rfl, rfl⟩

def shapes : List Shape := [.r1, .r2, .r0, .r6, .r6r7]

def checkMachine (r : CertifiedCompileResult) : Bool :=
  decide (r.optProg.rodata = ByteArray.empty) &&
    shapes.any (fun s => decide (r.insns = code s))

theorem checkMachine_sound (r : CertifiedCompileResult)
    (h : checkMachine r = true) (x : Input) :
    MachineHalts r.insns r.optProg.rodata x (output (.inputAdd 7) x) := by
  simp only [checkMachine, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  obtain ⟨hr, s, _, hs⟩ := h
  rw [hr, hs]
  exact machine_halts s x

/-- Exact compiler-result check plus a concrete reference source match.
The theorem establishes source/IR/machine observations for every input,
not merely a finite test vector. The input source is deliberately fixed. -/
def check (m : MonoProgram) (r : CertifiedCompileResult) : Bool :=
  match ScalarTranslationValidator.recognize m with
  | some w =>
    match w.val with
    | .inputAdd b => b == 7 && CertifiedExecutionGate.checkResult m r && checkMachine r
    | _ => false
  | none => false

theorem accepted_machine_observation (m : MonoProgram) (r : CertifiedCompileResult)
    (h : check m r = true) (x : Input) (y : Output)
    (hy : MonoHalts m [] x y) :
    MachineHalts r.insns r.optProg.rodata x y ∧
      CertifiedImage r.elfBytes r.insns r.optProg.rodata := by
  cases hs : ScalarTranslationValidator.recognize m with
  | none => simp [check, hs] at h
  | some w =>
    have hm := w.property
    cases hf : w.val with
    | literal v => simp [check, hs, hf] at h
    | add a b => simp [check, hs, hf] at h
    | inputAdd b =>
      simp only [check, hs, hf, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨hb, hg⟩, hc⟩ := h
      rw [hf, hb] at hm
      rw [hm] at hy
      have he := monoHalts_deterministic hy (source_halts (.inputAdd 7) x)
      subst y
      exact ⟨checkMachine_sound r hc x, (CertifiedExecutionGate.checkResult_sound m r hg).2.1⟩

theorem literal_code_mutation_rejected :
    (shapes.any (fun s => decide
      (#[.label "entrypoint", .alu64Imm .mov .r0 7, .exit] = code s))) = false := by decide

/-- A production-only wrapper: every success must come from extraction
and certified compilation of the same environment and entrypoint. -/
def compileMachineChecked (env : Lean.Environment) (entry : Lean.Name)
    (opts : CompileOptions := {}) : Except String CertifiedCompileResult :=
  match LowerExtract.extractMono env entry with
  | .error msg => .error msg
  | .ok m =>
    match compileEntrypointCertified env entry opts with
    | .error msg => .error msg
    | .ok r =>
      if check m r then .ok r
      else .error "restricted scalar whole-machine gate rejected compiler output"

theorem compileMachineChecked_binding (env : Lean.Environment) (entry : Lean.Name)
    (opts : CompileOptions) (r : CertifiedCompileResult)
    (h : compileMachineChecked env entry opts = .ok r) :
    ∃ m, LowerExtract.extractMono env entry = .ok m ∧
      compileEntrypointCertified env entry opts = .ok r ∧ check m r = true := by
  unfold compileMachineChecked at h
  cases hs : LowerExtract.extractMono env entry with
  | error msg => simp [hs] at h
  | ok m =>
    simp only [hs] at h
    cases hc : compileEntrypointCertified env entry opts with
    | error msg => simp [hc] at h
    | ok result =>
      simp only [hc] at h
      split at h
      · rename_i hg
        cases h
        exact ⟨m, rfl, rfl, hg⟩
      · cases h

theorem compileMachineChecked_sound (env : Lean.Environment) (entry : Lean.Name)
    (opts : CompileOptions) (r : CertifiedCompileResult)
    (h : compileMachineChecked env entry opts = .ok r) :
    ∃ m, LowerExtract.extractMono env entry = .ok m ∧
      compileEntrypointCertified env entry opts = .ok r ∧
      ∀ x y, MonoHalts m [] x y →
        MachineHalts r.insns r.optProg.rodata x y ∧
          CertifiedImage r.elfBytes r.insns r.optProg.rodata := by
  obtain ⟨m, hs, hc, hg⟩ := compileMachineChecked_binding env entry opts r h
  exact ⟨m, hs, hc, fun x y hy => accepted_machine_observation m r hg x y hy⟩

/-- The accepted source is exactly the supported input-add program. Expose
    the checker facts so the optimized-IR and machine theorems can compose. -/
theorem accepted_source (m : MonoProgram) (r : CertifiedCompileResult)
    (h : check m r = true) :
    m = source (.inputAdd 7) ∧ CertifiedExecutionGate.checkResult m r = true := by
  cases hs : ScalarTranslationValidator.recognize m with
  | none => simp [check, hs] at h
  | some w =>
    have hm := w.property
    cases hf : w.val with
    | literal v => simp [check, hs, hf] at h
    | add a b => simp [check, hs, hf] at h
    | inputAdd b =>
      simp only [check, hs, hf, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨hb, hg⟩, _⟩ := h
      rw [hf, hb] at hm
      exact ⟨hm, hg⟩

/-- Discharge the optimized-IR to complete symbolic-machine correspondence
    for every halting observation of the accepted production scalar program.
    The source has a concrete halting witness for every input, so this
    composition needs no caller-supplied source termination premise. -/
theorem compileMachineChecked_ir_refines (env : Lean.Environment)
    (entry : Lean.Name) (opts : CompileOptions) (r : CertifiedCompileResult)
    (h : compileMachineChecked env entry opts = .ok r)
    (x : Input) (z : Output) (hz : IRHalts r.optProg x z) :
    ∃ y, MachineHalts r.insns r.optProg.rodata x y ∧ ObsEq x z y := by
  obtain ⟨m, _, hc, hg⟩ := compileMachineChecked_binding env entry opts r h
  obtain ⟨hm, hi⟩ := accepted_source m r hg
  have hs : MonoHalts m [] x (output (.inputAdd 7) x) := by
    rw [hm]
    exact source_halts (.inputAdd 7) x
  obtain ⟨q, hq, he⟩ :=
    CertifiedExecutionGate.checked_optimized_refines env entry opts m r hc hi x _ hs
  have eq := IRHalts_deterministic hz hq
  subst z
  exact ⟨_, (accepted_machine_observation m r hg x _ hs).1, he.symm⟩

end LeanSVM.Compiler.ScalarMachineGate

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.ScalarMachineGate.")
