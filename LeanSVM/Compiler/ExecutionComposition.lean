import LeanSVM.Compiler.LowerObservation
import LeanSVM.Compiler.CertificateConsumer

/-! Conditional composition lemmas for downstream users. Neither a source
    semantics nor an ELF execution relation is supplied by this module.
    In particular, matching halting observations does not by itself exclude
    faults, divergence, or invalid runtime environments. -/
namespace LeanSVM.Compiler.ExecutionComposition

open LowerObservation

abbrev Runs := Input → Output → Prop

/-- Every observed run of the left relation matches a run of the right. -/
def Refines (left right : Runs) : Prop :=
  ∀ x a, left x a → ∃ b, right x b ∧ ObsEq x a b

theorem refines_refl (r : Runs) : Refines r r := by
  intro x a ha
  exact ⟨a, ha, ObsEq.refl x a⟩

theorem refines_trans {a b c : Runs}
    (hab : Refines a b) (hbc : Refines b c) : Refines a c := by
  intro x y hy
  obtain ⟨z, hz, hyz⟩ := hab x y hy
  obtain ⟨w, hw, hzw⟩ := hbc x z hz
  exact ⟨w, hw, ObsEq.trans hyz hzw⟩

/-- Two directions of halting correspondence. Fault freedom is separate. -/
def HaltingCorrespondence (a b : Runs) : Prop :=
  Refines a b ∧ Refines b a

theorem halting_trans {a b c : Runs}
    (hab : HaltingCorrespondence a b)
    (hbc : HaltingCorrespondence b c) : HaltingCorrespondence a c :=
  ⟨refines_trans hab.1 hbc.1, refines_trans hbc.2 hab.2⟩

/-- Safety properties must respect the SAME observation boundary. -/
def ObservationInvariant (property : Input → Output → Prop) : Prop :=
  ∀ x a b, ObsEq x a b → property x b → property x a

theorem lift_property {a b : Runs} {property : Input → Output → Prop}
    (href : Refines a b) (hinv : ObservationInvariant property)
    (hsafe : ∀ x y, b x y → property x y) :
    ∀ x y, a x y → property x y := by
  intro x y hy
  obtain ⟨z, hz, heq⟩ := href x y hy
  exact hinv x y z heq (hsafe x z hz)

/-- Conditional consumer theorem. Caller must supply a real semantics for
    the exact ELF bytes, checked semantic refinement, and a source property.
    The manifest check is identity evidence only. -/
theorem bound_property
    (manifest : CertificateEncoding.CertificateManifest)
    (version : UInt32) (entry : String) (elf : ByteArray)
    (exec : ByteArray → Runs) (source lowered : Runs)
    (identity : CertificateConsumer.check manifest version entry elf = true)
    (lowering : Refines lowered source)
    (execution : Refines (exec elf) lowered)
    (property : Input → Output → Prop)
    (hinv : ObservationInvariant property)
    (hsafe : ∀ x y, source x y → property x y) :
    CertificateConsumer.Matches manifest version entry elf ∧
      (∀ x y, exec elf x y → property x y) :=
  ⟨CertificateConsumer.check_sound manifest version entry elf identity,
    lift_property (refines_trans execution lowering) hinv hsafe⟩

end LeanSVM.Compiler.ExecutionComposition

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.ExecutionComposition.")
