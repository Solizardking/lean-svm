import LeanSVM.Compiler.CertificateEncoding

/-!
Consumer-side identity check for a decoded manifest. This is intentionally
independent of the semantics of any manifest version or certificate checker.
It establishes name/version/digest equality, not executable refinement,
authenticity, or cryptographic collision resistance.
-/

namespace LeanSVM.Compiler.CertificateConsumer

open CertificateEncoding

def Matches (c : CertificateManifest) (version : UInt32)
    (entry : String) (elf : ByteArray) : Prop :=
  c.version = version ∧ c.entryName = entry ∧
    c.elfSHA256 = CertificateSHA256.sha256 elf

def check (c : CertificateManifest) (version : UInt32)
    (entry : String) (elf : ByteArray) : Bool :=
  decide (c.version = version ∧ c.entryName = entry ∧
    c.elfSHA256 = CertificateSHA256.sha256 elf)

theorem check_sound (c : CertificateManifest) (version : UInt32)
    (entry : String) (elf : ByteArray)
    (h : check c version entry elf = true) :
    Matches c version entry elf := by
  unfold check at h
  unfold Matches
  exact of_decide_eq_true h

theorem check_complete (c : CertificateManifest) (version : UInt32)
    (entry : String) (elf : ByteArray)
    (h : Matches c version entry elf) :
    check c version entry elf = true := by
  unfold check
  exact decide_eq_true h

theorem accepted_digest (c : CertificateManifest) (version : UInt32)
    (entry : String) (elf : ByteArray)
    (h : check c version entry elf = true) :
    c.elfSHA256 = CertificateSHA256.sha256 elf :=
  (check_sound c version entry elf h).2.2

theorem example_accepts :
    check exampleManifest 1 exampleManifest.entryName ByteArray.empty = true := by
  apply check_complete
  exact ⟨rfl, rfl, rfl⟩

theorem wrong_version_rejected :
    check exampleManifest 2 exampleManifest.entryName ByteArray.empty = false := by
  simp [check, exampleManifest]

theorem wrong_entry_rejected :
    check exampleManifest 1 "wrong.entrypoint" ByteArray.empty = false := by
  simp [check, exampleManifest]

end LeanSVM.Compiler.CertificateConsumer

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.CertificateConsumer.")
