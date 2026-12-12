import Examples.ScalarValidatorAddInput
import LeanSVM.Compiler.ScalarMachineGate

open Lean Elab Command
open LeanSVM.Compiler

run_cmd do
  let env ← getEnv
  let m ← match LowerExtract.extractMono env `entry with
    | .ok m => pure m
    | .error msg => throwError "{msg}"
  let r ← match compileEntrypointCertified env `entry with
    | .ok r => pure r
    | .error msg => throwError "{msg}"
  logInfo m!"Actual certified instructions: {repr r.insns}"
  unless ScalarMachineGate.check m r do
    throwError "Scalar machine gate rejected actual production output"
  logInfo "Production scalar machine gate accepted"
  let checked ← match ScalarMachineGate.compileMachineChecked env `entry with
    | .ok result => pure result
    | .error msg => throwError "Production-bound machine wrapper: {msg}"
  unless checked.elfBytes.data == r.elfBytes.data do
    throwError "Production-bound wrapper emitted different ELF bytes"
  logInfo "Production-bound machine wrapper accepted identical ELF"
  let mutated := { r with insns := r.insns.push .exit }
  if ScalarMachineGate.checkMachine mutated then
    throwError "Machine checker accepted trailing instruction mutation"
  logInfo "Machine instruction mutation rejected"

  -- Export only after the positive gate and negative instruction test pass.
  -- This is the existing v1 artifact manifest; no general lowering certificate
  -- is supplied. The fixture and checked proof module are retained separately.
  let sourceBytes ← IO.FS.readBinFile "Examples/ScalarValidatorAddInput.lean"
  let sidecar := CertificateArtifact.certificateBytes checked sourceBytes
  unless CertificateArtifact.checkCertificate checked sidecar sourceBytes do
    throwError "Generated certificate sidecar failed readback check"
  IO.FS.createDirAll "scalar-machine-evidence"
  IO.FS.writeBinFile "scalar-machine-evidence/entry.so" checked.elfBytes
  IO.FS.writeBinFile "scalar-machine-evidence/entry.cert" sidecar
  let imageReadback ← IO.FS.readBinFile "scalar-machine-evidence/entry.so"
  let certReadback ← IO.FS.readBinFile "scalar-machine-evidence/entry.cert"
  unless imageReadback.data == checked.elfBytes.data do
    throwError "Written ELF differs from accepted compiler output"
  unless CertificateArtifact.checkCertificate checked certReadback sourceBytes do
    throwError "Written certificate failed readback check"
  logInfo "Accepted production ELF and certificate sidecar exported"
