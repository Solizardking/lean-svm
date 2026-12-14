/-
  LeanSVM.Compiler.CertificateExport
  Modular Lean certificate exporter and regression witness (#169 M5).

  Emits separate Lean 4 source modules for shared IR blocks, lowering graph metadata,
  per-function certificates, 64-byte-aligned ELF byte chunks, SHA-256 chunk state
  chains, and a top-level index module so downstream consumers can import shareable
  certificate leaves without a monolithic declaration.
  Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only).
-/
import LeanSVM.Compiler.CertificateReify
import LeanSVM.Compiler.CertifiedEndToEnd

set_option autoImplicit false

namespace LeanSVM.Compiler.CertificateExport

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open CertificateReify CertificateSHA256 CertificateSHA256Chunks

/-! ### Export Configuration and Module Representation -/

/-- Configuration controlling module names and namespaces of exported certificate leaves. -/
structure ExportConfig where
  rootModule       : String := "CertExport"
  programNamespace : String := "CertExport"
  deriving Repr, DecidableEq

/-- A single generated Lean 4 certificate leaf or index module. -/
structure ExportedModule where
  moduleName   : String
  relativePath : String
  source       : String
  deriving Repr, DecidableEq

private def moduleRelPath (modName : String) : String :=
  modName.replace "." "/" ++ ".lean"

private def hexDigitChar (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

private def renderByteHex (b : UInt8) : String :=
  "0x" ++ String.ofList [hexDigitChar (b.toNat / 16), hexDigitChar (b.toNat % 16)]

private def renderU32Hex (w : Nat) : String :=
  let rec go : Nat → Nat → List Char → List Char
    | 0, _, acc => acc
    | n + 1, v, acc => go n (v / 16) (hexDigitChar (v % 16) :: acc)
  "0x" ++ String.ofList (go 8 w [])

private def renderByteRows (bs : List UInt8) : String :=
  let rows := (splitListBy 12 bs).map (fun row =>
    "  " ++ String.intercalate ", " (row.map renderByteHex))
  if rows.isEmpty then "[]"
  else "[\n" ++ String.intercalate ",\n" rows ++ "\n]"

private def renderNatList (ns : List Nat) : String :=
  "[" ++ String.intercalate ", " (ns.map toString) ++ "]"

private def renderSha256State : Sha256State → String
  | ⟨a, b, c, d, e, f, g, h⟩ =>
    let ws := [a, b, c, d, e, f, g, h].map renderU32Hex
    "⟨" ++ String.intercalate ", " ws ++ "⟩"

private def mkHeader (modName ns : String) (imports : List String) : String :=
  let impLines := imports.map (fun i => "import " ++ i)
  let impBlock := if impLines.isEmpty then "" else String.intercalate "\n" impLines ++ "\n\n"
  "-- Auto-generated certificate module " ++ modName ++ "\n" ++ impBlock ++
    "set_option autoImplicit false\n\nnamespace " ++ ns ++ "\n\n"

private def mkFooter (ns : String) : String :=
  "\nend " ++ ns ++ "\n"

/-! ### Modular Leaf Emitters -/

/-- Emit `<root>.Blocks` containing shared, deduplicated IR block metadata declarations. -/
def exportBlocksModule (cfg : ExportConfig) (rp : ReifiedProgram) : ExportedModule :=
  let modName := cfg.rootModule ++ ".Blocks"
  let ns := cfg.programNamespace ++ ".Blocks"
  let blkDefs := (List.range rp.blockPool.size).filterMap (fun idx =>
    rp.blockPool[idx]?.map fun b =>
      s!"def block_{idx}_id : Nat := {b.id}\n" ++
      s!"def block_{idx}_params : Nat := {b.params.size}\n" ++
      s!"def block_{idx}_stmts : Nat := {b.stmts.size}")
  let body := s!"def blockPoolSize : Nat := {rp.blockPool.size}\n" ++
    (if blkDefs.isEmpty then "" else "\n" ++ String.intercalate "\n" blkDefs ++ "\n")
  { moduleName := modName
    relativePath := moduleRelPath modName
    source := mkHeader modName ns [] ++ body ++ mkFooter ns }

/-- Emit `<root>.LowerGraph` containing shared lowering-graph index metadata. -/
def exportLowerGraphModule (cfg : ExportConfig) (rp : ReifiedProgram) : ExportedModule :=
  let modName := cfg.rootModule ++ ".LowerGraph"
  let ns := cfg.programNamespace ++ ".LowerGraph"
  let lg := rp.lowerGraph
  let body :=
    s!"def lowerNodeCount : Nat := {lg.nodes.size}\n" ++
    s!"def lowerEntryNode : Nat := {lg.entry}\n" ++
    s!"def lowerHelperCount : Nat := {lg.helpers.size}\n" ++
    s!"def cursorScratch : Bool := {lg.cursorScratch}\n"
  { moduleName := modName
    relativePath := moduleRelPath modName
    source := mkHeader modName ns [] ++ body ++ mkFooter ns }

/-- Emit `<root>.Func<idx>` referencing shared blocks and lowering nodes by index. -/
def exportFunctionModule (cfg : ExportConfig) (idx : Nat) (fn : ReifiedFunction) : ExportedModule :=
  let modName := cfg.rootModule ++ ".Func" ++ toString idx
  let ns := cfg.programNamespace ++ ".Func" ++ toString idx
  let imports := [cfg.rootModule ++ ".Blocks", cfg.rootModule ++ ".LowerGraph"]
  let body :=
    s!"def funcName : String := {reprStr fn.name}\n" ++
    s!"def labelPrefix : String := {reprStr fn.labelPrefix}\n" ++
    s!"def isEntry : Bool := {fn.isEntry}\n" ++
    s!"def rawBlockIds : List Nat := {renderNatList fn.rawBlockIds.toList}\n" ++
    s!"def optBlockIds : List Nat := {renderNatList fn.optBlockIds.toList}\n" ++
    s!"def optTraceSteps : Nat := {fn.optTrace.length}\n" ++
    s!"def totalStackBytes : Nat := {fn.funcCert.alloc.totalStackBytes}\n" ++
    s!"def spillCount : Nat := {fn.funcCert.alloc.spillCount}\n" ++
    s!"def usesScratch : Bool := {fn.funcCert.alloc.usesScratch}\n" ++
    s!"def lowerNodeIds : List Nat := {renderNatList fn.lowerNodeIds.toList}\n" ++
    s!"def insnChunkSize : Nat := {fn.insnChunk.size}\n"
  { moduleName := modName
    relativePath := moduleRelPath modName
    source := mkHeader modName ns imports ++ body ++ mkFooter ns }

/-- Emit `<root>.ElfChunk<idx>` containing one ELF byte chunk and optional SHA-256 transition. -/
def exportElfChunkModule (cfg : ExportConfig) (idx : Nat) (chunk : ByteArray)
    (entry? : Option SHA256ChunkEntry) : ExportedModule :=
  let modName := cfg.rootModule ++ ".ElfChunk" ++ toString idx
  let ns := cfg.programNamespace ++ ".ElfChunk" ++ toString idx
  let shaLines := match entry? with
    | none => ""
    | some e =>
      s!"\ndef chunkNumBlocks : Nat := {e.numBlocks}\n" ++
      s!"def chunkInitState : LeanSVM.Verify.Sha256State := {renderSha256State e.initState}\n" ++
      s!"def chunkFinalState : LeanSVM.Verify.Sha256State := {renderSha256State e.finalState}\n"
  let imports := match entry? with
    | none => []
    | some _ => ["LeanSVM.Verify.CryptoPda"]
  let body :=
    s!"def elfChunkSize : Nat := {chunk.size}\n" ++
    s!"def elfChunkBytes : List UInt8 :=\n{renderByteRows chunk.data.toList}\n" ++
    shaLines
  { moduleName := modName
    relativePath := moduleRelPath modName
    source := mkHeader modName ns imports ++ body ++ mkFooter ns }

/-- Emit `<root>.Sha256` composing all ELF chunk leaves into the final digest certificate. -/
def exportSha256Module (cfg : ExportConfig) (rp : ReifiedProgram) : ExportedModule :=
  let modName := cfg.rootModule ++ ".Sha256"
  let ns := cfg.programNamespace ++ ".Sha256"
  let chunkImports := (List.range rp.elfByteChunks.size).map (fun i =>
    cfg.rootModule ++ ".ElfChunk" ++ toString i)
  let imports := "LeanSVM.Verify.CryptoPda" :: chunkImports
  let cert := rp.sha256ChunkCert
  let body :=
    s!"def blocksPerChunk : Nat := {cert.blocksPerChunk}\n" ++
    s!"def bodyChunkCount : Nat := {cert.bodyChunks.size}\n" ++
    s!"def tailBlocks : Nat := {cert.tailBlocks}\n" ++
    s!"def tailInitState : LeanSVM.Verify.Sha256State := {renderSha256State cert.tailInitState}\n" ++
    s!"def finalState : LeanSVM.Verify.Sha256State := {renderSha256State cert.finalState}\n" ++
    s!"def expectedDigestBytes : List UInt8 :=\n{renderByteRows cert.digest.data.toList}\n" ++
    s!"def expectedSha256Hex : String := {reprStr cert.digestHex}\n"
  { moduleName := modName
    relativePath := moduleRelPath modName
    source := mkHeader modName ns imports ++ body ++ mkFooter ns }

/-- Emit `<root>.Index` importing all certificate leaves and referencing chunks by declaration. -/
def exportIndexModule (cfg : ExportConfig) (rp : ReifiedProgram) : ExportedModule :=
  let modName := cfg.rootModule ++ ".Index"
  let ns := cfg.programNamespace ++ ".Index"
  let funcImports := (List.range rp.functions.size).map (fun i =>
    cfg.rootModule ++ ".Func" ++ toString i)
  let elfImports := (List.range rp.elfByteChunks.size).map (fun i =>
    cfg.rootModule ++ ".ElfChunk" ++ toString i)
  let imports :=
    [cfg.rootModule ++ ".Blocks", cfg.rootModule ++ ".LowerGraph"] ++
      funcImports ++ elfImports ++ [cfg.rootModule ++ ".Sha256"]
  let chunkRefs := (List.range rp.elfByteChunks.size).map (fun i =>
    cfg.programNamespace ++ ".ElfChunk" ++ toString i ++ ".elfChunkBytes")
  let body :=
    s!"def entryName : String := {reprStr rp.entryName}\n" ++
    s!"def elfSize : Nat := {rp.elfSize}\n" ++
    s!"def elfSha256Hex : String := {reprStr rp.elfSha256Hex}\n" ++
    s!"def functionCount : Nat := {rp.functions.size}\n" ++
    s!"def elfChunkCount : Nat := {rp.elfByteChunks.size}\n" ++
    "def elfByteChunks : List (List UInt8) := [" ++
      String.intercalate ", " chunkRefs ++ "]\n"
  { moduleName := modName
    relativePath := moduleRelPath modName
    source := mkHeader modName ns imports ++ body ++ mkFooter ns }

/-- Export a `ReifiedProgram` into separate modular Lean certificate source files. -/
def exportCertificateModules (cfg : ExportConfig) (rp : ReifiedProgram) : Array ExportedModule :=
  let blocksMod := exportBlocksModule cfg rp
  let lowerMod := exportLowerGraphModule cfg rp
  let funcMods := (List.range rp.functions.size).filterMap (fun i =>
    rp.functions[i]?.map (exportFunctionModule cfg i))
  let elfMods := (List.range rp.elfByteChunks.size).filterMap (fun i =>
    rp.elfByteChunks[i]?.map (fun ch =>
      exportElfChunkModule cfg i ch rp.sha256ChunkCert.bodyChunks[i]?))
  let shaMod := exportSha256Module cfg rp
  let idxMod := exportIndexModule cfg rp
  ([blocksMod, lowerMod] ++ funcMods ++ elfMods ++ [shaMod, idxMod]).toArray

/-! ### Structural Theorems on Modular Certificate Export -/

private theorem filterMap_range_getElem?_length_aux {α β : Type} (xs : Array α) (f : Nat → α → β) :
    ∀ n, n ≤ xs.size → ((List.range n).filterMap (fun i => xs[i]?.map (f i))).length = n
  | 0, _ => rfl
  | k + 1, hk => by
    rw [List.range_succ, List.filterMap_append, List.length_append,
      filterMap_range_getElem?_length_aux xs f k (by omega)]
    have hLt : k < xs.size := by omega
    simp [Array.getElem?_eq_getElem hLt]

private theorem filterMap_range_getElem?_length {α β : Type} (xs : Array α) (f : Nat → α → β) :
    ((List.range xs.size).filterMap (fun i => xs[i]?.map (f i))).length = xs.size :=
  filterMap_range_getElem?_length_aux xs f xs.size (Nat.le_refl _)

theorem exportCertificateModules_size (cfg : ExportConfig) (rp : ReifiedProgram) :
    (exportCertificateModules cfg rp).size = 4 + rp.functions.size + rp.elfByteChunks.size := by
  unfold exportCertificateModules
  simp only [List.size_toArray, List.length_append, List.length_cons, List.length_nil]
  rw [filterMap_range_getElem?_length rp.functions (exportFunctionModule cfg)]
  rw [filterMap_range_getElem?_length rp.elfByteChunks
    (fun i ch => exportElfChunkModule cfg i ch rp.sha256ChunkCert.bodyChunks[i]?)]
  omega

theorem exportCertificateModules_nonempty (cfg : ExportConfig) (rp : ReifiedProgram) :
    0 < (exportCertificateModules cfg rp).size := by
  rw [exportCertificateModules_size]
  omega

private theorem back?_toArray_append_pair {α : Type} (xs : List α) (a b : α) :
    (xs ++ [a, b]).toArray.back? = some b := by
  simp only [Array.back?, List.size_toArray]
  rw [← Array.getElem?_toList]
  have hLen : (xs ++ [a, b]).length = xs.length + 2 := by simp
  rw [hLen]
  have hIdx : xs.length + 2 - 1 = xs.length + 1 := by omega
  rw [hIdx, List.getElem?_append_right (by omega)]
  have hSub : xs.length + 1 - xs.length = 1 := by omega
  rw [hSub]
  rfl

theorem exportCertificateModules_index_last (cfg : ExportConfig) (rp : ReifiedProgram) :
    (exportCertificateModules cfg rp).back? = some (exportIndexModule cfg rp) := by
  unfold exportCertificateModules
  exact back?_toArray_append_pair _ _ _

private theorem string_append_ne_empty_of_right {a b : String} (hb : b ≠ "") : a ++ b ≠ "" := by
  intro h
  have hLen := congrArg String.length h
  rw [String.length_append] at hLen
  have hbPos : 0 < b.length := by
    cases hEq : b.length with
    | zero => exact False.elim (hb (String.length_eq_zero_iff.mp hEq))
    | succ _ => omega
  have hZero : ("" : String).length = 0 := rfl
  omega

private theorem string_append_ne_empty_of_left {a b : String} (ha : a ≠ "") : a ++ b ≠ "" := by
  intro h
  have hLen := congrArg String.length h
  rw [String.length_append] at hLen
  have haPos : 0 < a.length := by
    cases hEq : a.length with
    | zero => exact False.elim (ha (String.length_eq_zero_iff.mp hEq))
    | succ _ => omega
  have hZero : ("" : String).length = 0 := rfl
  omega

private theorem mkHeader_append_ne_empty (modName ns : String) (imports : List String)
    (body : String) : mkHeader modName ns imports ++ body ++ mkFooter ns ≠ "" :=
  string_append_ne_empty_of_right (by
    unfold mkFooter
    exact string_append_ne_empty_of_right (by decide))

private theorem moduleRelPath_ne_empty (modName : String) : moduleRelPath modName ≠ "" :=
  string_append_ne_empty_of_right (by decide)

/-- Every module produced by `exportCertificateModules` has non-empty source, name, and path. -/
theorem exportCertificateModules_nonempty_fields (cfg : ExportConfig) (rp : ReifiedProgram) :
    ∀ m ∈ (exportCertificateModules cfg rp).toList,
      m.source ≠ "" ∧ m.moduleName ≠ "" ∧ m.relativePath ≠ "" := by
  intro m hm
  unfold exportCertificateModules at hm
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with (((rfl | rfl) | hFunc) | hElf) | (rfl | rfl)
  · exact ⟨mkHeader_append_ne_empty _ _ _ _, string_append_ne_empty_of_right (by decide),
      moduleRelPath_ne_empty _⟩
  · exact ⟨mkHeader_append_ne_empty _ _ _ _, string_append_ne_empty_of_right (by decide),
      moduleRelPath_ne_empty _⟩
  · rcases List.mem_filterMap.mp hFunc with ⟨i, _, hMap⟩
    cases hGet : rp.functions[i]? with
    | none => simp [hGet] at hMap
    | some fn =>
      simp only [hGet, Option.map_some, Option.some.injEq] at hMap
      rw [← hMap]
      exact ⟨mkHeader_append_ne_empty _ _ _ _,
        string_append_ne_empty_of_left (string_append_ne_empty_of_right (by decide)),
        moduleRelPath_ne_empty _⟩
  · rcases List.mem_filterMap.mp hElf with ⟨i, _, hMap⟩
    cases hGet : rp.elfByteChunks[i]? with
    | none => simp [hGet] at hMap
    | some ch =>
      simp only [hGet, Option.map_some, Option.some.injEq] at hMap
      rw [← hMap]
      exact ⟨mkHeader_append_ne_empty _ _ _ _,
        string_append_ne_empty_of_left (string_append_ne_empty_of_right (by decide)),
        moduleRelPath_ne_empty _⟩
  · exact ⟨mkHeader_append_ne_empty _ _ _ _, string_append_ne_empty_of_right (by decide),
      moduleRelPath_ne_empty _⟩
  · exact ⟨mkHeader_append_ne_empty _ _ _ _, string_append_ne_empty_of_right (by decide),
      moduleRelPath_ne_empty _⟩

/-- Any non-empty ELF image splits into at least one byte chunk. -/
theorem splitElfByteChunks_nonempty (blocksPerChunk : Nat) (elfBytes : ByteArray)
    (hPos : 0 < elfBytes.size) : 0 < (splitElfByteChunks blocksPerChunk elfBytes).size := by
  cases hSz : (splitElfByteChunks blocksPerChunk elfBytes).size with
  | succ _ => exact Nat.succ_pos _
  | zero =>
    have hEmpty : splitElfByteChunks blocksPerChunk elfBytes = #[] :=
      Array.eq_empty_of_size_eq_zero hSz
    have hRec := concatByteArrays_splitElfByteChunks blocksPerChunk elfBytes
    rw [hEmpty] at hRec
    have hEq := congrArg ByteArray.size hRec
    change 0 = elfBytes.size at hEq
    omega

private theorem reifyCheckedArtifact_functions_size {sz hex} (art : CheckedArtifact sz hex)
    (k ic : Nat) :
    (reifyCheckedArtifact art k ic).functions.size = 1 + art.result.optProg.helpers.size :=
  reifyCertifiedResult_functions_size _ k ic

private theorem reifyCheckedArtifact_elfByteChunks {sz hex} (art : CheckedArtifact sz hex)
    (k ic : Nat) :
    (reifyCheckedArtifact art k ic).elfByteChunks =
      splitElfByteChunks (max k 1) art.result.elfBytes :=
  rfl

/-! ### Concrete Regression Witness on `CertifiedEndToEnd.constantResult` -/

/-- Concrete `CheckedArtifact` built from the real strict-compiled `constantSuccess` fixture. -/
def constantCheckedArtifact :
    CheckedArtifact
      CertifiedEndToEnd.constantResult.elfBytes.size
      (sha256Hex CertifiedEndToEnd.constantResult.elfBytes) where
  result := CertifiedEndToEnd.constantResult
  evidence := CertifiedEndToEnd.constantEvidence
  elfSha256 := CertificateSHA256.sha256 CertifiedEndToEnd.constantResult.elfBytes
  lowerAccepted := by decide +kernel
  optAccepted := CertifiedEndToEnd.constant_frontend.2
  machineAccepted := CertifiedEndToEnd.constant_accepts.1
  insnsEq := CertifiedEndToEnd.constant_emits
  imageAccepted := CertifiedEndToEnd.constant_accepts.2
  sha256_eq := rfl
  size_eq := rfl
  digest_eq := rfl

/-- Reified modular certificate for the concrete `constantSuccess` `CheckedArtifact`. -/
def constantReified : ReifiedProgram :=
  reifyCheckedArtifact constantCheckedArtifact 2 16

def constantExportConfig : ExportConfig :=
  { rootModule := "Witness.Constant", programNamespace := "Witness.Constant" }

def constantExportedModules : Array ExportedModule :=
  exportCertificateModules constantExportConfig constantReified

/-- Round-trip soundness witness: `constantReified` recovers exact ELF bytes, instructions,
    size, and SHA-256 hex digest matching `constantCheckedArtifact`. -/
theorem witness_constant_matches_checkedArtifact :
    constantReified.elfSize = constantCheckedArtifact.result.elfBytes.size ∧
    constantReified.elfSha256Hex = sha256Hex constantCheckedArtifact.result.elfBytes ∧
    constantReified.reconstructElfBytes = constantCheckedArtifact.result.elfBytes ∧
    constantReified.reconstructInsns = constantCheckedArtifact.result.insns :=
  reifyCheckedArtifact_binding constantCheckedArtifact 2 16

/-- Modular export witness: `exportCertificateModules` produces non-empty modular leaf
    modules (blocks, lower graph, entry function, ELF chunks, SHA-256, and index). -/
theorem witness_constant_modular_export :
    0 < constantReified.elfByteChunks.size ∧
    0 < constantReified.functions.size ∧
    5 < constantExportedModules.size ∧
    constantExportedModules.back?.map (·.moduleName) = some "Witness.Constant.Index" ∧
    (∀ m ∈ constantExportedModules.toList,
      m.source ≠ "" ∧ m.moduleName ≠ "" ∧ m.relativePath ≠ "") := by
  have hElfPos : 0 < constantCheckedArtifact.result.elfBytes.size := by decide +kernel
  have hChunksPos : 0 < constantReified.elfByteChunks.size := by
    rw [constantReified, reifyCheckedArtifact_elfByteChunks]
    exact splitElfByteChunks_nonempty 2 constantCheckedArtifact.result.elfBytes hElfPos
  have hFuncsPos : 0 < constantReified.functions.size := by
    rw [constantReified, reifyCheckedArtifact_functions_size]
    omega
  have hModSz : 5 < constantExportedModules.size := by
    rw [constantExportedModules, exportCertificateModules_size]
    omega
  refine ⟨hChunksPos, hFuncsPos, hModSz, ?_,
    exportCertificateModules_nonempty_fields constantExportConfig constantReified⟩
  rw [constantExportedModules, exportCertificateModules_index_last]
  rfl

end LeanSVM.Compiler.CertificateExport

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.CertificateExport.")
