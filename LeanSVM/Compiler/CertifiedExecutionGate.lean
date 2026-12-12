import LeanSVM.Compiler.ScalarTranslationValidator
import LeanSVM.Compiler.CertifiedElf
import LeanSVM.Compiler.CertificateArtifact
import LeanSVM.Compiler.ProgramBlockRefinement
import LeanSVM.Compiler.ProgramEdgeRefinement

/-! Opt-in integration gate for the previously verified narrow scalar
fragment. This is not a general execution theorem: block and edge
simulation retain their upstream state, placement and safety premises.
Call-containing blocks are not supported by this gate. -/
namespace LeanSVM.Compiler.CertifiedExecutionGate

open LowerSource LowerSemantics LowerObservation
open ProgramRefinement ProgramBlockRefinement ProgramEdgeRefinement
open CertifiedElf CertifiedEmission CertificateArtifact

def checkFunc (fc : FuncCert) : Bool :=
  checkEntryPrologue fc &&
    fc.func.blocks.toList.all (fun b =>
      checkBlockRefinement fc b && checkEdgeRefinement fc b)

theorem checkFunc_sound (fc : FuncCert) (h : checkFunc fc = true) :
    checkEntryPrologue fc = true ∧
    ∀ b ∈ fc.func.blocks.toList, BlockSimulation fc b ∧ EdgeSimulation fc b := by
  unfold checkFunc at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨h.1, ?_⟩
  intro b hb
  have he := Bool.and_eq_true_iff.mp (h.2 b hb)
  exact ⟨checkBlockRefinement_sound fc b he.1, checkEdgeRefinement_sound fc b he.2⟩

def checkResult (m : MonoProgram) (r : CertifiedCompileResult) : Bool :=
  ScalarTranslationValidator.check m r.rawProg &&
  checkCertifiedImage r &&
  checkFunc r.entryCert &&
  r.helperCerts.all checkFunc

theorem checkResult_sound (m : MonoProgram) (r : CertifiedCompileResult)
    (h : checkResult m r = true) :
    LowerRefines m [] r.rawProg ∧
    CertifiedImage r.elfBytes r.insns r.optProg.rodata ∧
    (∀ b ∈ r.entryCert.func.blocks.toList,
      BlockSimulation r.entryCert b ∧ EdgeSimulation r.entryCert b) ∧
    (∀ fc ∈ r.helperCerts, ∀ b ∈ fc.func.blocks.toList,
      BlockSimulation fc b ∧ EdgeSimulation fc b) := by
  simp only [checkResult, Bool.and_eq_true, List.all_eq_true] at h
  rcases h with ⟨⟨⟨hl, hi⟩, he⟩, hh⟩
  exact ⟨ScalarTranslationValidator.check_sound m r.rawProg hl,
    checkCertifiedImage_sound r hi, (checkFunc_sound _ he).2,
    fun fc hf => (checkFunc_sound _ (hh fc hf)).2⟩

/-- Compose actual accepted source-to-raw-IR refinement with the certified
optimizer's observation preservation. No IR-to-machine composition is
assumed or claimed by this theorem. -/
theorem checked_optimized_refines (e : Lean.Environment) (n : Lean.Name)
    (o : CompileOptions) (m : MonoProgram) (r : CertifiedCompileResult)
    (hc : compileEntrypointCertified e n o = .ok r)
    (hg : checkResult m r = true) :
    LowerRefines m [] r.optProg := by
  have hl := (checkResult_sound m r hg).1
  have ho := (LeanSVM.Compiler.Proofs.compileEntrypointCertified_certifies_all e n o r hc).2.2.2.1
  intro x y hy
  obtain ⟨z, ⟨fuel, hz⟩, heq⟩ := hl x y hy
  obtain ⟨fuel', hz'⟩ := ho fuel x.ptr x.initMem x.initStackSp x.rodataBase
    x.hostState z.retCode z.finalMem z.finalHost hz
  exact ⟨z, ⟨fuel', hz'⟩, heq⟩

/-- Compile and check the actual raw IR, optimized code certificates, and
exact emitted ELF from one invocation. No unsupported case is accepted. -/
def compileChecked (env : Lean.Environment) (entry : Lean.Name)
    (opts : CompileOptions := {}) : Except String CertifiedCompileResult :=
  match LowerExtract.extractMono env entry with
  | .error msg => .error msg
  | .ok m =>
    match compileEntrypointCertified env entry opts with
    | .error msg => .error msg
    | .ok r =>
      if checkResult m r then .ok r
      else .error "restricted semantic execution gate rejected compiler result"

/-- A successful gate invocation binds the result to the actual compiler
    invocation and extracted source; no caller-supplied simulation proof. -/
theorem compileChecked_sound (env : Lean.Environment) (entry : Lean.Name)
    (opts : CompileOptions) (r : CertifiedCompileResult)
    (h : compileChecked env entry opts = .ok r) :
    ∃ m, LowerExtract.extractMono env entry = .ok m ∧
      compileEntrypointCertified env entry opts = .ok r ∧
      LowerRefines m [] r.optProg ∧
      CertifiedImage r.elfBytes r.insns r.optProg.rodata := by
  unfold compileChecked at h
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
        exact ⟨m, rfl, rfl, checked_optimized_refines env entry opts m _ hc hg,
          (checkResult_sound m _ hg).2.1⟩
      · cases h

end LeanSVM.Compiler.CertifiedExecutionGate

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.CertifiedExecutionGate.")
