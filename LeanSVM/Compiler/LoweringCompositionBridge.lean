import LeanSVM.Compiler.LowerSemantics
import LeanSVM.Compiler.LowerIRBridge
import LeanSVM.Compiler.ExecutionComposition

/-! Bridge upstream's concrete halting relations into the conditional
composition interface. The forward lowering premise is not a proof of reverse
refinement or fault freedom; these obligations remain separate. -/
namespace LeanSVM.Compiler.LoweringCompositionBridge

open LowerSource LowerSemantics LowerObservation LowerIRBridge ExecutionComposition

theorem forward_of_lowerRefines {m : MonoProgram} {ro : MonoRodata} {p : Program}
    (h : LowerRefines m ro p) :
    Refines (MonoHalts m ro) (IRHalts p) := by
  exact h

theorem cursor_refines_eval (p : Program) :
    Refines (IRRun p) (IRHalts p) := by
  intro x y h
  exact ⟨y, (irRun_iff_evalIRProg p x y).mp h, ObsEq.refl x y⟩

theorem eval_refines_cursor (p : Program) :
    Refines (IRHalts p) (IRRun p) := by
  intro x y h
  exact ⟨y, (irRun_iff_evalIRProg p x y).mpr h, ObsEq.refl x y⟩

theorem forward_to_cursor {m : MonoProgram} {ro : MonoRodata} {p : Program}
    (h : LowerRefines m ro p) :
    Refines (MonoHalts m ro) (IRRun p) :=
  refines_trans (forward_of_lowerRefines h) (eval_refines_cursor p)

/-- A separately established reverse relation permits transfer of source
safety properties to halting IR runs. The forward premise alone cannot
justify this conclusion. -/
theorem cursor_property {m : MonoProgram} {ro : MonoRodata} {p : Program}
    (reverse : Refines (IRHalts p) (MonoHalts m ro))
    (property : Input → Output → Prop)
    (hinv : ObservationInvariant property)
    (hsafe : ∀ x y, MonoHalts m ro x y → property x y) :
    ∀ x y, IRRun p x y → property x y :=
  lift_property (refines_trans (cursor_refines_eval p) reverse) hinv hsafe

end LeanSVM.Compiler.LoweringCompositionBridge

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LoweringCompositionBridge.")
