import Examples.ScalarValidatorAddInput
import LeanSVM.Compiler.CertifiedExecutionGate

open Lean Elab Command
open LeanSVM.Compiler
open LeanSVM.Compiler.CertifiedExecutionGate
open LeanSVM.Compiler.CertifiedElf

run_cmd do
  let env ← getEnv
  let m ← match LowerExtract.extractMono env `entry with
    | .ok m => pure m
    | .error msg => throwError "Source extraction: {msg}"
  let r ← match compileEntrypointCertified env `entry with
    | .ok r => pure r
    | .error msg => throwError "Certified compiler: {msg}"
  let lower := ScalarTranslationValidator.check m r.rawProg
  let image := checkCertifiedImage r
  let entry := checkFunc r.entryCert
  let helpers := r.helperCerts.all checkFunc
  logInfo m!"Gate components: lowering={lower} image={image} entry={entry} helpers={helpers}"
  unless image do
    throwError "Unmodified production ELF rejected by image validator"
  -- Check image readback independently: a false lowering or block checker
  -- must not make a negative image regression pass vacuously.
  if r.elfBytes.size == 0 then
    throwError "Empty production ELF"
  let changed := { r with elfBytes := r.elfBytes.set! 0 0 }
  if changed.elfBytes.data == r.elfBytes.data then
    throwError "ELF mutation did not alter bytes"
  if checkCertifiedImage changed then
    throwError "Image validator accepted changed production ELF"
  logInfo "Independent production ELF mutation rejected"
  let empty := { r with elfBytes := ByteArray.empty }
  if checkCertifiedImage empty then
    throwError "Image validator accepted empty ELF"
  logInfo "Independent empty ELF rejected"
  -- Require successful end-to-end gate acceptance before counting its
  -- negative cases. No checker failure can substitute for positive acceptance.
  match compileChecked env `entry with
  | .error msg => throwError "Production certified execution gate: {msg}"
  | .ok accepted =>
    unless accepted.elfBytes.data == r.elfBytes.data do
      throwError "Repeated certified compilation produced different ELF"
    logInfo "Production certified execution gate accepted"
    unless checkResult m accepted do
      throwError "Accepted result failed repeated gate validation"
    if checkResult m changed then
      throwError "Gate accepted mutated production ELF"
    if checkResult m empty then
      throwError "Gate accepted empty production ELF"
    logInfo "Mutated and empty production ELF rejected by integrated gate"
