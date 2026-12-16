/-
  LeanSVM.Compiler.CertificateReify
  Shareable, chunked certificate reifier (#169 M5).

  Extracts a `CertifiedCompileResult` or `CheckedArtifact` into modular, indexed
  per-function, per-instruction-chunk, and 64-byte-aligned ELF / SHA-256 chunk
  structures, sharing repeated IR blocks and lowering graph nodes by index
  reference rather than a monolithic `ToExpr`.
  Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only).
-/
import LeanSVM.Compiler.CheckedArtifact
import LeanSVM.Compiler.CertificateSHA256Chunks

set_option autoImplicit false

namespace LeanSVM.Compiler.CertificateReify

open LeanSVM LeanSVM.Verify LeanSVM.Compiler
open ProgramRefinement OptimizeProofs LowerSource LowerCertificate
open CertificateSHA256 CertificateSHA256Chunks

/-! ### Deterministic Chunking and Concatenation -/

def splitListByFuel {α : Type} (chunkSize : Nat) : Nat → List α → List (List α)
  | 0, [] => []
  | 0, xs => [xs]
  | _ + 1, [] => []
  | fuel + 1, xs =>
    if chunkSize == 0 then [xs]
    else xs.take chunkSize :: splitListByFuel chunkSize fuel (xs.drop chunkSize)

def splitListBy {α : Type} (chunkSize : Nat) (xs : List α) : List (List α) :=
  splitListByFuel chunkSize xs.length xs

theorem splitListByFuel_flatten {α : Type} (chunkSize : Nat) :
    ∀ (fuel : Nat) (xs : List α), (splitListByFuel chunkSize fuel xs).flatten = xs
  | 0, [] => rfl
  | 0, _ :: _ => by simp [splitListByFuel]
  | _ + 1, [] => rfl
  | fuel + 1, x :: xs => by
    unfold splitListByFuel
    split
    · simp
    · simp only [List.flatten_cons]
      rw [splitListByFuel_flatten chunkSize fuel]
      exact List.take_append_drop chunkSize (x :: xs)

theorem splitListBy_flatten {α : Type} (chunkSize : Nat) (xs : List α) :
    (splitListBy chunkSize xs).flatten = xs :=
  splitListByFuel_flatten chunkSize xs.length xs

private theorem splitListByFuel_mod64 {α : Type} (k : Nat) (hk : 0 < k) :
    ∀ (fuel : Nat) (xs : List α),
      xs.length % 64 = 0 → ∀ c ∈ splitListByFuel (64 * k) fuel xs, c.length % 64 = 0
  | 0, [], _, _, hc => by simp [splitListByFuel] at hc
  | 0, _ :: _, hMod, _, hc => by
    simp [splitListByFuel] at hc
    exact hc ▸ hMod
  | _ + 1, [], _, _, hc => by simp [splitListByFuel] at hc
  | fuel + 1, x :: xs, hMod, c, hc => by
    have hNe : (64 * k == 0) = false := by
      simp only [beq_eq_false_iff_ne]
      omega
    simp only [splitListByFuel, hNe, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hc
    rcases hc with rfl | hcRest
    · simp only [List.length_take]
      omega
    · have hDrop : ((x :: xs).drop (64 * k)).length % 64 = 0 := by
        simp only [List.length_drop]
        omega
      exact splitListByFuel_mod64 k hk fuel ((x :: xs).drop (64 * k)) hDrop c hcRest

def concatByteArrays (chunks : Array ByteArray) : ByteArray :=
  ByteArray.mk (chunks.toList.map (fun b => b.data.toList)).flatten.toArray
def concatArrays {α : Type} (chunks : Array (Array α)) : Array α :=
  (chunks.toList.map Array.toList).flatten.toArray
theorem concatByteArrays_of_lists (cs : List (List UInt8)) :
    concatByteArrays (cs.toArray.map (fun bs => ByteArray.mk bs.toArray)) =
      ByteArray.mk cs.flatten.toArray := by
  unfold concatByteArrays
  simp [List.map_map, Function.comp_def]
theorem concatArrays_of_lists {α : Type} (cs : List (List α)) :
    concatArrays (cs.toArray.map List.toArray) = cs.flatten.toArray := by
  unfold concatArrays
  simp [List.map_map, Function.comp_def]
/-! ### Shared Subterm Pool (Index-Based Deduplication) -/
def internItem {α : Type} [BEq α] (pool : Array α) (x : α) : Array α × Nat :=
  match pool.findIdx? (· == x) with
  | some idx => (pool, idx)
  | none => (pool.push x, pool.size)
def internList {α : Type} [BEq α] (pool : Array α) : List α → Array α × List Nat
  | [] => (pool, [])
  | x :: xs =>
    let (pool1, idx) := internItem pool x
    let (pool2, idxs) := internList pool1 xs
    (pool2, idx :: idxs)
def internArray {α : Type} [BEq α] (pool : Array α) (xs : Array α) : Array α × Array Nat :=
  let (pool', idxs) := internList pool xs.toList
  (pool', idxs.toArray)
def resolveRefs {α : Type} (pool : Array α) (refs : Array Nat) : Array (Option α) :=
  refs.map (fun i => pool[i]?)

private theorem internItem_spec {α : Type} [BEq α] [LawfulBEq α] (pool : Array α) (x : α) :
    pool.size ≤ (internItem pool x).1.size ∧
    (internItem pool x).2 < (internItem pool x).1.size ∧
    (internItem pool x).1[(internItem pool x).2]? = some x ∧
    (∀ i, i < pool.size → (internItem pool x).1[i]? = pool[i]?) := by
  unfold internItem
  cases h : pool.findIdx? (· == x) with
  | some idx =>
    have hFind := Array.findIdx?_eq_some_iff_getElem.mp h
    refine ⟨Nat.le_refl _, hFind.1, ?_, fun _ _ => rfl⟩
    rw [Array.getElem?_eq_getElem hFind.1]
    exact congrArg some (beq_iff_eq.mp hFind.2.1)
  | none =>
    refine ⟨by simp, by simp, by simp, fun i hi => ?_⟩
    rw [Array.getElem?_push_lt hi, Array.getElem?_eq_getElem hi]

private theorem internList_prefix {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (xs : List α) (pool : Array α) (i : Nat), i < pool.size →
      (internList pool xs).1[i]? = pool[i]? ∧ pool.size ≤ (internList pool xs).1.size
  | [], _, _, _ => ⟨rfl, Nat.le_refl _⟩
  | x :: xs, pool, i, hi => by
    unfold internList
    have hS := internItem_spec pool x
    have hRec := internList_prefix xs (internItem pool x).1 i (Nat.lt_of_lt_of_le hi hS.1)
    exact ⟨hRec.1.trans (hS.2.2.2 i hi), Nat.le_trans hS.1 hRec.2⟩

private theorem internList_resolve {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (xs : List α) (pool : Array α),
      (internList pool xs).2.map (fun i => (internList pool xs).1[i]?) = xs.map some
  | [], _ => rfl
  | x :: xs, pool => by
    unfold internList
    simp only [List.map_cons]
    have hS := internItem_spec pool x
    have hHead := (internList_prefix xs (internItem pool x).1 _ hS.2.1).1.trans hS.2.2.1
    rw [hHead, internList_resolve xs (internItem pool x).1]

theorem internArray_resolve {α : Type} [BEq α] [LawfulBEq α] (pool xs : Array α) :
    resolveRefs (internArray pool xs).1 (internArray pool xs).2 = xs.map some := by
  unfold resolveRefs internArray
  apply Array.ext'
  simp only [Array.toList_map]
  exact internList_resolve xs.toList pool

/-! ### SHA-256 Chunk Certificate Extraction -/

structure SHA256ChunkEntry where
  chunkIdx : Nat
  numBlocks : Nat
  initState : Sha256State
  finalState : Sha256State
  deriving Repr, DecidableEq
structure SHA256ChunkCert where
  blocksPerChunk : Nat
  bodyChunks : Array SHA256ChunkEntry
  tailBytes : List UInt8
  tailBlocks : Nat
  tailInitState : Sha256State
  finalState : Sha256State
  digest : ByteArray
  digestHex : String
def buildBodyChunkEntries (startIdx : Nat) (st : Sha256State) :
    List (List UInt8) → List SHA256ChunkEntry × Sha256State
  | [] => ([], st)
  | c :: rest =>
    let nb := c.length / 64
    let st' := sha256CompressBlocks nb c st
    let (entries, finalSt) := buildBodyChunkEntries (startIdx + 1) st' rest
    (⟨startIdx, nb, st, st'⟩ :: entries, finalSt)
def buildSHA256ChunkCert (blocksPerChunk : Nat) (bytes : ByteArray) : SHA256ChunkCert :=
  let k := max blocksPerChunk 1
  let raw := bytes.data.toList
  let bodyLen := 64 * (raw.length / 64)
  let (entries, midSt) := buildBodyChunkEntries 0 sha256InitState
    (splitListBy (64 * k) (raw.take bodyLen))
  let tail := raw.drop bodyLen
  let tailBlocks := (tail.length + 72) / 64
  let finalSt := sha256CompressBlocks tailBlocks (tail ++ sha256PadSuffix raw.length) midSt
  let digest := ByteArray.mk (sha256StateToBytes finalSt).toArray
  ⟨k, entries.toArray, tail, tailBlocks, midSt, finalSt, digest, CertificateSHA256.toHex digest⟩
private theorem flatten_length_mod64 {α : Type} :
    ∀ (cs : List (List α)), (∀ c ∈ cs, c.length % 64 = 0) → cs.flatten.length % 64 = 0
  | [], _ => rfl
  | c :: rest, h => by
    simp only [List.flatten_cons, List.length_append]
    have hc := h c (List.mem_cons_self ..)
    have hr := flatten_length_mod64 rest (fun x hx => h x (List.mem_cons_of_mem c hx))
    omega

theorem buildBodyChunkEntries_state :
    ∀ (chunks : List (List UInt8)) (idx : Nat) (st : Sha256State),
      (∀ c ∈ chunks, c.length % 64 = 0) →
      (buildBodyChunkEntries idx st chunks).2 =
        sha256CompressBlocks (chunks.flatten.length / 64) chunks.flatten st
  | [], _, _, _ => rfl
  | c :: rest, idx, st, hMod => by
    have hcMod : c.length % 64 = 0 := hMod c (List.mem_cons_self ..)
    have hRestMod : ∀ x ∈ rest, x.length % 64 = 0 :=
      fun x hx => hMod x (List.mem_cons_of_mem c hx)
    have hFlatRestMod := flatten_length_mod64 rest hRestMod
    have hAdd : (c ++ rest.flatten).length / 64 = c.length / 64 + rest.flatten.length / 64 := by
      rw [List.length_append]
      omega
    unfold buildBodyChunkEntries
    dsimp only
    rw [buildBodyChunkEntries_state rest (idx + 1) _ hRestMod]
    simp only [List.flatten_cons, hAdd]
    exact (sha256CompressBlocks_append (c.length / 64) (rest.flatten.length / 64)
      c rest.flatten st (by omega)).symm

/-- Soundness: `buildSHA256ChunkCert` always computes the exact FIPS 180-4 digest. -/
theorem buildSHA256ChunkCert_digest (blocksPerChunk : Nat) (bytes : ByteArray) :
    (buildSHA256ChunkCert blocksPerChunk bytes).digest = CertificateSHA256.sha256 bytes := by
  unfold buildSHA256ChunkCert
  dsimp only
  let k := max blocksPerChunk 1
  let raw := bytes.data.toList
  let body := raw.take (64 * (raw.length / 64))
  let tail := raw.drop (64 * (raw.length / 64))
  have hBodyLen : body.length = 64 * (raw.length / 64) := by
    simp only [body, List.length_take]
    omega
  have hChunksMod : ∀ c ∈ splitListBy (64 * k) body, c.length % 64 = 0 :=
    splitListByFuel_mod64 k (by omega) body.length body (by omega)
  have hMid : (buildBodyChunkEntries 0 sha256InitState (splitListBy (64 * k) body)).2 =
      sha256CompressBlocks (raw.length / 64) body sha256InitState := by
    rw [buildBodyChunkEntries_state _ 0 sha256InitState hChunksMod, splitListBy_flatten, hBodyLen]
    have hDiv : 64 * (raw.length / 64) / 64 = raw.length / 64 := by omega
    rw [hDiv]
  have hSplit : body ++ tail = raw := List.take_append_drop _ raw
  have hPad : sha256PadSuffix raw.length =
      sha256PadSuffix (64 * (raw.length / 64) + tail.length) := by
    apply congrArg sha256PadSuffix
    have hL : (body ++ tail).length = raw.length := congrArg List.length hSplit
    rw [List.length_append, hBodyLen] at hL
    omega
  change ByteArray.mk (sha256StateToBytes (sha256CompressBlocks ((tail.length + 72) / 64)
    (tail ++ sha256PadSuffix raw.length)
    (buildBodyChunkEntries 0 sha256InitState (splitListBy (64 * k) body)).2)).toArray =
    CertificateSHA256.sha256 bytes
  rw [hMid, hPad]
  unfold CertificateSHA256.sha256
  have hDecomp := sha256_decompose body tail (raw.length / 64) hBodyLen
  rw [hSplit] at hDecomp
  rw [hDecomp]

theorem buildSHA256ChunkCert_hex (blocksPerChunk : Nat) (bytes : ByteArray) :
    (buildSHA256ChunkCert blocksPerChunk bytes).digestHex = sha256Hex bytes := by
  unfold sha256Hex
  rw [← buildSHA256ChunkCert_digest blocksPerChunk bytes]
  rfl

/-! ### Shareable Reified Program Structures and Reifier -/

structure ReifiedLowerGraph where
  nodes : Array LowerNode
  entry : Nat
  helpers : Array HelperBinding
  cursorScratch : Bool
structure ReifiedFunction where
  name : String
  labelPrefix : String
  isEntry : Bool
  monoDecl? : Option MonoDecl
  rawFunc? : Option Func
  optFunc : Func
  rawBlockIds : Array Nat
  optBlockIds : Array Nat
  optTrace : List (OptStep × OptStepCert)
  funcCert : FuncCert
  lowerNodeIds : Array Nat
  insnChunk : Array SBPF.Insn
structure ReifiedProgram where
  entryName : String
  blockPool : Array Block
  functions : Array ReifiedFunction
  lowerGraph : ReifiedLowerGraph
  rodata : ByteArray
  rodataTables : Array RodataTable
  insnChunks : Array (Array SBPF.Insn)
  elfChunkBytes : Nat
  elfByteChunks : Array ByteArray
  sha256ChunkCert : SHA256ChunkCert
  elfSize : Nat
  elfSha256Hex : String
private def reifyLowerGraph : Option LowerEvidence → ReifiedLowerGraph
  | none => ⟨#[], 0, #[], false⟩
  | some ev => ⟨ev.lowerCert.nodes, ev.lowerCert.entry, ev.lowerCert.helpers, ev.cursorScratch⟩
private def collectLowerNodeIds (nodes : Array LowerNode) (lbl? : Option String) : Array Nat :=
  (List.range nodes.size).filterMap (fun i =>
    match nodes[i]? with
    | some n => if n.irLoc.helperLabel? == lbl? then some i else none
    | none => none) |>.toArray

private def reifyHelperList (ev? : Option LowerEvidence) (lg : ReifiedLowerGraph)
    (rawHelpers : Array Func) (helperTraces : List (List (OptStep × OptStepCert)))
    (helperCerts : List FuncCert) (pool : Array Block) :
    List Func → Array Block × List ReifiedFunction
  | [] => (pool, [])
  | hf :: rest =>
    let rawIdx? := rawHelpers.findIdx? (fun rf => rf.labelPrefix == hf.labelPrefix)
    let rawFunc? := rawIdx?.bind (fun idx => rawHelpers[idx]?)
    let optTrace := (rawIdx?.bind (fun idx => helperTraces[idx]?)).getD []
    let fCert := (helperCerts.find? (fun fc => fc.func.labelPrefix == hf.labelPrefix)).getD
      ⟨hf, ⟨{}, hf.blocks, hf.stackAllocBytes, 0, false⟩, [], []⟩
    let monoDecl? := ev?.bind (fun ev =>
      (lg.helpers.find? (fun hb => hb.helperLabel == hf.labelPrefix)).bind (fun hb =>
        ev.monoProg.decls.find? (fun d => d.name == hb.declName)))
    let (pool1, rawIds) := match rawFunc? with | some rf => internArray pool rf.blocks | none => (pool, #[])
    let (pool2, optIds) := internArray pool1 hf.blocks
    let fn : ReifiedFunction :=
      ⟨hf.name, hf.labelPrefix, false, monoDecl?, rawFunc?, hf, rawIds, optIds, optTrace, fCert,
        collectLowerNodeIds lg.nodes (some hf.labelPrefix), #[]⟩
    let (pool3, restFns) := reifyHelperList ev? lg rawHelpers helperTraces helperCerts pool2 rest
    (pool3, fn :: restFns)

private theorem reifyHelperList_length (ev? : Option LowerEvidence) (lg : ReifiedLowerGraph)
    (rawHelpers : Array Func) (helperTraces : List (List (OptStep × OptStepCert)))
    (helperCerts : List FuncCert) :
    ∀ (hfs : List Func) (pool : Array Block),
      (reifyHelperList ev? lg rawHelpers helperTraces helperCerts pool hfs).2.length = hfs.length
  | [], _ => rfl
  | _ :: rest, pool => by
    unfold reifyHelperList
    dsimp only
    simp only [List.length_cons, reifyHelperList_length]

/-- Split ELF bytes into 64-byte-aligned body chunks (`64 * k` bytes) plus optional tail chunk. -/
def splitElfByteChunks (blocksPerChunk : Nat) (elfBytes : ByteArray) : Array ByteArray :=
  let k := max blocksPerChunk 1
  let raw := elfBytes.data.toList
  let bodyLen := 64 * (raw.length / 64)
  let bodyLists := splitListBy (64 * k) (raw.take bodyLen)
  let tail := raw.drop bodyLen
  let allLists := if tail.isEmpty then bodyLists else bodyLists ++ [tail]
  allLists.toArray.map (fun cs => ByteArray.mk cs.toArray)

theorem concatByteArrays_splitElfByteChunks (blocksPerChunk : Nat) (elfBytes : ByteArray) :
    concatByteArrays (splitElfByteChunks blocksPerChunk elfBytes) = elfBytes := by
  unfold splitElfByteChunks
  dsimp only
  rw [concatByteArrays_of_lists]
  let k := max blocksPerChunk 1
  let raw := elfBytes.data.toList
  let bodyLen := 64 * (raw.length / 64)
  have hSplit : raw.take bodyLen ++ raw.drop bodyLen = raw := List.take_append_drop bodyLen raw
  have hFlat :
      (if (raw.drop bodyLen).isEmpty then splitListBy (64 * k) (raw.take bodyLen)
       else splitListBy (64 * k) (raw.take bodyLen) ++ [raw.drop bodyLen]).flatten = raw := by
    split
    · rename_i hEmpty
      rw [splitListBy_flatten]
      simpa [List.isEmpty_iff.mp hEmpty] using hSplit
    · simp only [List.flatten_append, List.flatten_singleton, splitListBy_flatten]
      exact hSplit
  change ByteArray.mk (if (raw.drop bodyLen).isEmpty then splitListBy (64 * k) (raw.take bodyLen)
    else splitListBy (64 * k) (raw.take bodyLen) ++ [raw.drop bodyLen]).flatten.toArray = elfBytes
  rw [hFlat]

/-- Pure, deterministic extraction from `CertifiedCompileResult` into a shareable `ReifiedProgram`. -/
def reifyCertifiedResult (r : CertifiedCompileResult)
    (blocksPerChunk : Nat := 4) (insnChunkSize : Nat := 64) : ReifiedProgram :=
  let k := max blocksPerChunk 1
  let ic := max insnChunkSize 1
  let ev? := r.lowerEvidence?
  let lg := reifyLowerGraph ev?
  let entryMono? := ev?.bind (fun ev =>
    ev.monoProg.decls.find? (fun d => d.name == ev.monoProg.entry))
  let (pool1, entryRawIds) := internArray #[] r.rawProg.entry.blocks
  let (pool2, entryOptIds) := internArray pool1 r.optProg.entry.blocks
  let entryFn : ReifiedFunction :=
    ⟨r.optProg.entry.name, r.optProg.entry.labelPrefix, true, entryMono?, some r.rawProg.entry,
      r.optProg.entry, entryRawIds, entryOptIds, r.optCert.entryTrace, r.entryCert,
      collectLowerNodeIds lg.nodes none, if r.optProg.helpers.isEmpty then r.insns else #[]⟩
  let (poolFinal, helperFns) := reifyHelperList ev? lg r.rawProg.helpers
    r.optCert.helperTraces r.helperCerts pool2 r.optProg.helpers.toList
  let shaCert := buildSHA256ChunkCert k r.elfBytes
  ⟨r.optProg.entry.name, poolFinal, (entryFn :: helperFns).toArray, lg, r.optProg.rodata,
    r.optProg.rodataTables, (splitListBy ic r.insns.toList).toArray.map List.toArray, 64 * k,
    splitElfByteChunks k r.elfBytes, shaCert, r.elfBytes.size, shaCert.digestHex⟩

def reifyCheckedArtifact {sz hex} (art : CheckedArtifact sz hex)
    (blocksPerChunk : Nat := 4) (insnChunkSize : Nat := 64) : ReifiedProgram :=
  reifyCertifiedResult { art.result with lowerEvidence? := some art.evidence }
    blocksPerChunk insnChunkSize

/-! ### Lookup, Reconstruction, and Round-Trip Soundness -/

def ReifiedProgram.reconstructElfBytes (rp : ReifiedProgram) : ByteArray :=
  concatByteArrays rp.elfByteChunks
def ReifiedProgram.reconstructInsns (rp : ReifiedProgram) : Array SBPF.Insn :=
  concatArrays rp.insnChunks
def ReifiedProgram.entryFunction? (rp : ReifiedProgram) : Option ReifiedFunction :=
  rp.functions.find? (·.isEntry)
def ReifiedProgram.findFunction (rp : ReifiedProgram) (name : String) : Option ReifiedFunction :=
  rp.functions.find? (fun fn => fn.name == name)

theorem reifyCertifiedResult_elfBytes (r : CertifiedCompileResult) (k ic : Nat) :
    (reifyCertifiedResult r k ic).reconstructElfBytes = r.elfBytes :=
  concatByteArrays_splitElfByteChunks (max k 1) r.elfBytes
theorem reifyCertifiedResult_insns (r : CertifiedCompileResult) (k ic : Nat) :
    (reifyCertifiedResult r k ic).reconstructInsns = r.insns := by
  unfold ReifiedProgram.reconstructInsns reifyCertifiedResult
  dsimp only
  rw [concatArrays_of_lists, splitListBy_flatten]
theorem reifyCertifiedResult_elfSize (r : CertifiedCompileResult) (k ic : Nat) :
    (reifyCertifiedResult r k ic).elfSize = r.elfBytes.size := rfl
theorem reifyCertifiedResult_sha256 (r : CertifiedCompileResult) (k ic : Nat) :
    (reifyCertifiedResult r k ic).sha256ChunkCert.digest = CertificateSHA256.sha256 r.elfBytes :=
  buildSHA256ChunkCert_digest (max k 1) r.elfBytes
theorem reifyCertifiedResult_sha256Hex (r : CertifiedCompileResult) (k ic : Nat) :
    (reifyCertifiedResult r k ic).elfSha256Hex = sha256Hex r.elfBytes :=
  buildSHA256ChunkCert_hex (max k 1) r.elfBytes
theorem reifyCertifiedResult_functions_size (r : CertifiedCompileResult) (k ic : Nat) :
    (reifyCertifiedResult r k ic).functions.size = 1 + r.optProg.helpers.size := by
  unfold reifyCertifiedResult
  dsimp only
  simp only [List.size_toArray, List.length_cons, reifyHelperList_length, Array.length_toList]
  omega
theorem reifyCertifiedResult_entryFunction (r : CertifiedCompileResult) (k ic : Nat) :
    ∃ fn, (reifyCertifiedResult r k ic).entryFunction? = some fn ∧
      fn.isEntry = true ∧ fn.name = r.optProg.entry.name ∧ fn.optFunc = r.optProg.entry := by
  unfold ReifiedProgram.entryFunction? reifyCertifiedResult
  dsimp only
  rw [← Array.find?_toList]
  simp only [List.find?_cons_of_pos]
  exact ⟨_, rfl, rfl, rfl, rfl⟩
theorem reifyCertifiedResult_findFunction_entry (r : CertifiedCompileResult) (k ic : Nat) :
    (reifyCertifiedResult r k ic).findFunction r.optProg.entry.name =
      (reifyCertifiedResult r k ic).entryFunction? := by
  unfold ReifiedProgram.findFunction ReifiedProgram.entryFunction? reifyCertifiedResult
  dsimp only
  rw [← Array.find?_toList, ← Array.find?_toList]
  simp
theorem reifyCheckedArtifact_binding {sz hex} (art : CheckedArtifact sz hex) (k ic : Nat) :
    let rp := reifyCheckedArtifact art k ic
    rp.elfSize = sz ∧ rp.elfSha256Hex = hex ∧
    rp.reconstructElfBytes = art.result.elfBytes ∧ rp.reconstructInsns = art.result.insns :=
  ⟨art.size_eq, (reifyCertifiedResult_sha256Hex _ _ _).trans art.sha256Hex_eq,
   reifyCertifiedResult_elfBytes _ _ _, reifyCertifiedResult_insns _ _ _⟩

end LeanSVM.Compiler.CertificateReify

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.CertificateReify.")
