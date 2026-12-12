import Examples.ScalarValidatorAddInput
import LeanSVM.Compiler.CertifiedElf
import LeanSVM.Compiler.CertificateSHA256

/-! Independent production ELF acceptance and exhaustive one-bit-per-byte
mutation regression on the small scalar fixture. No experimental lowering
or machine gate is imported, so their failure cannot skip this test. -/

open Lean Elab Command
open LeanSVM.Compiler
open LeanSVM.Compiler.CertifiedElf

run_cmd do
  let env ← getEnv
  let r ← match compileEntrypointCertified env `entry with
    | .ok r => pure r
    | .error msg => throwError "Certified compile failed: {msg}"
  unless checkCertifiedImage r do
    throwError "Production certified ELF rejected"
  unless r.elfBytes.size > 0 do
    throwError "Empty production ELF"
  logInfo m!"Independent production ELF accepted ({r.elfBytes.size} bytes)"
  logInfo m!"Production symbolic sBPF instructions: {repr r.insns}"
  logInfo m!"ELF SHA256: {CertificateSHA256.toHex (CertificateSHA256.sha256 r.elfBytes)}"
  for i in [0:r.elfBytes.size] do
    let changed := r.elfBytes.set! i (r.elfBytes[i]! ^^^ (1 : UInt8))
    if changed.data == r.elfBytes.data then
      throwError "Mutation at offset {i} did not change the image"
    if checkCertifiedImage { r with elfBytes := changed } then
      throwError "Modified production ELF accepted at offset {i}"
  logInfo m!"All {r.elfBytes.size} single-byte bit-flip mutations rejected"
  if checkCertifiedImage { r with elfBytes := ByteArray.empty } then
    throwError "Empty image accepted"
  let again ← match compileEntrypointCertified env `entry with
    | .ok r => pure r
    | .error msg => throwError "Repeat compilation failed: {msg}"
  unless again.elfBytes.data == r.elfBytes.data do
    throwError "Repeated compilation changed ELF bytes"
  logInfo "Independent production ELF reproducibility passed"
