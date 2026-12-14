import LeanSVM.Compiler.LowerABIEndToEnd
import LeanSVM.Compiler.LowerFactsReplay
import LeanSVM.Verify.Hygiene

/-!
Scalable per-function lowering validation replay (`LeanSVM.Compiler.LowerProgramReplay`).

Decomposes `validateLowerProgramABICert` (direct ABI) and
`validateLowerProgramABICursorScratchWith` (cursor-scratch ABI) into per-function lowering
witnesses (`LowerFunctionReplay`) and whole-program composition (`LowerProgramReplay`)
bundled with `CheckedRegFacts` and `CheckedNarrowFacts` from `LowerFactsReplay`.
Each function's certificate nodes are validated in their own kernel reduction and composed
without monolithic whole-program reduction, then lifted to `LowerRefinesOutsideAt` and
`LowerRefinesCursorAt`.
-/

namespace LeanSVM.Compiler.LowerProgramReplay

open LeanSVM SBPF Compiler LowerSource LowerSemantics LowerObservation
open LowerCertificate LowerHelperABI LowerABIEndToEnd LowerScratchObs
open LowerRegFacts LowerNarrowMask LowerFactsReplay

/-! ### Per-Function Lowering Replay (`LowerFunctionReplay`) -/

/-- Lowering validation mode supported by `LowerProgramReplay`. -/
inductive LowerReplayMode where
  | direct
  | cursorScratch
  deriving DecidableEq, Repr

/-- Per-node lowering predicate selected by `LowerReplayMode`, matching the exact node check
    in `validateLowerProgramABICert` and `validateLowerProgramABICursorScratchWith`. -/
def replayNodePred (mode : LowerReplayMode) (tbl : ABITables) (outs : List OutSlotSummary)
    (rf : RegFactsCert) (nf : NarrowFactsCert) (ctx : LowerCtx) (n : LowerNode) : Bool :=
  match mode with
  | .direct =>
      validateLowerNodeABICertWithTbl tbl outs rf nf ctx n &&
        checkABICoreFactsCertWithTbl tbl outs rf nf ctx n
  | .cursorScratch =>
      checkCursorScratchNodeCertWithTbl tbl outs rf nf ctx n

/-- Certificate nodes belonging to the function identified by `label?` (`none` = entry). -/
def funcNodes (cert : LowerCert) (label? : Option String) : List LowerNode :=
  cert.nodes.toList.filter (fun n => n.irLoc.helperLabel? == label?)

/-- Per-function lowering validation witness certifying every `LowerNode` for `label?`. -/
structure LowerFunctionReplay (cert : LowerCert) (nodePred : LowerNode → Bool) where
  label? : Option String
  hNodes : (funcNodes cert label?).all nodePred = true

/-- List-step helper to assemble a function's node checks one node at a time. -/
theorem checkNodes_cons {pred : LowerNode → Bool} {n : LowerNode} {ns : List LowerNode}
    (hn : pred n = true) (hns : ns.all pred = true) :
    (n :: ns).all pred = true := by
  simp only [List.all_cons, hn, hns, Bool.and_self]

/-- Lightweight coverage check verifying every node belongs to a replayed function label. -/
def checkNodeCoverage (cert : LowerCert) (labels : List (Option String)) : Bool :=
  cert.nodes.toList.all (fun n => labels.contains n.irLoc.helperLabel?)

/-- A `LowerFunctionReplay` certifies every node in `cert` whose `helperLabel?` matches. -/
theorem LowerFunctionReplay.mem_ok {cert : LowerCert} {nodePred : LowerNode → Bool}
    (r : LowerFunctionReplay cert nodePred) {n : LowerNode}
    (hn : n ∈ cert.nodes.toList) (hLbl : n.irLoc.helperLabel? = r.label?) :
    nodePred n = true := by
  have hMem : n ∈ funcNodes cert r.label? := by
    unfold funcNodes
    rw [List.mem_filter]
    exact ⟨hn, by simp [hLbl]⟩
  exact List.all_eq_true.mp r.hNodes n hMem

/-- Composing per-function `LowerFunctionReplay` witnesses proves `cert.nodes.toList.all`
    without unfolding `nodePred` monolithically. -/
theorem all_nodes_of_replays {cert : LowerCert} {nodePred : LowerNode → Bool}
    (replays : List (LowerFunctionReplay cert nodePred))
    (hCov : checkNodeCoverage cert (replays.map (·.label?)) = true) :
    cert.nodes.toList.all nodePred = true := by
  rw [List.all_eq_true]
  intro n hn
  have hCont : (replays.map (·.label?)).contains n.irLoc.helperLabel? = true :=
    List.all_eq_true.mp hCov n hn
  have hMemMap : n.irLoc.helperLabel? ∈ replays.map (·.label?) :=
    List.elem_iff.mp hCont
  obtain ⟨r, _, hLbl⟩ := List.mem_map.mp hMemMap
  exact r.mem_ok hn hLbl.symm

/-! ### Whole-Program Lowering Replay (`LowerProgramReplay`) -/

/-- Whole-program lowering replay composing `CheckedRegFacts`, `CheckedNarrowFacts`,
    independent preamble checks, and per-function `LowerFunctionReplay` witnesses. -/
structure LowerProgramReplay (mode : LowerReplayMode) where
  monoProg : MonoProgram
  rodata : MonoRodata
  target : Program
  cert : LowerCert
  regFacts : CheckedRegFacts target
  narrowFacts : CheckedNarrowFacts target
  hMono : checkMonoProgram monoProg = true
  hCFG : checkProgramCFG target = true
  hCertProg : OptimizeProofs.certifyLoweredProg target = true
  hRodata : checkRodataCert target target.rodataTables = true
  hKinds : checkFunctionKinds target = true
  hRoot : checkRootBindingABI monoProg rodata target cert = true
  hLinks : checkNodeLinksABI ⟨monoProg, rodata, target, cert⟩ = true
  entryReplay : LowerFunctionReplay cert
    (replayNodePred mode (buildABITables ⟨monoProg, rodata, target, cert⟩)
      (helperOutSummaries target narrowFacts.cert)
      regFacts.cert narrowFacts.cert ⟨monoProg, rodata, target, cert⟩)
  helperReplays : List (LowerFunctionReplay cert
    (replayNodePred mode (buildABITables ⟨monoProg, rodata, target, cert⟩)
      (helperOutSummaries target narrowFacts.cert)
      regFacts.cert narrowFacts.cert ⟨monoProg, rodata, target, cert⟩))
  hEntryLabel : entryReplay.label? = none
  hCoverage : checkNodeCoverage cert (none :: helperReplays.map (·.label?)) = true

/-- Lowering context induced by a `LowerProgramReplay`. -/
def LowerProgramReplay.ctx {mode : LowerReplayMode} (r : LowerProgramReplay mode) : LowerCtx :=
  ⟨r.monoProg, r.rodata, r.target, r.cert⟩

/-- **Direct-ABI Validation Composition (`LowerProgramReplay.direct_validate`)**:
    Proves `validateLowerProgramABICert = true` from decomposed per-function replays and
    `CheckedRegFacts` / `CheckedNarrowFacts` without monolithic reduction. -/
theorem LowerProgramReplay.direct_validate (r : LowerProgramReplay .direct) :
    validateLowerProgramABICert r.regFacts.cert r.narrowFacts.cert
      r.monoProg r.rodata r.target r.cert .exactHost = true := by
  unfold validateLowerProgramABICert
  dsimp only
  simp only [Bool.and_eq_true, Bool.or_eq_true]
  refine ⟨⟨r.regFacts.hCheck, Or.inr r.narrowFacts.hCheck⟩, Or.inr ?_⟩
  refine ⟨⟨⟨⟨⟨⟨⟨r.hMono, r.hCFG⟩, r.hCertProg⟩, r.hRodata⟩, r.hKinds⟩, r.hRoot⟩, r.hLinks⟩, ?_⟩
  have hCov :
      checkNodeCoverage r.cert ((r.entryReplay :: r.helperReplays).map (·.label?)) = true := by
    simpa only [List.map_cons, r.hEntryLabel] using r.hCoverage
  exact all_nodes_of_replays (r.entryReplay :: r.helperReplays) hCov

/-- Bridge from `LowerProgramReplay.direct_validate` to `validateLowerProgramABI = true`. -/
theorem LowerProgramReplay.direct_validate_abi (r : LowerProgramReplay .direct)
    (hNoAlloc : certHasStackAlloc r.cert = false)
    (hRf : r.regFacts.cert = computeRegFacts r.target)
    (hNf : r.narrowFacts.cert = [] ∨ r.narrowFacts.cert = computeNarrowFacts r.target) :
    validateLowerProgramABI r.monoProg r.rodata r.target r.cert .exactHost = true := by
  unfold validateLowerProgramABI
  simp only [hNoAlloc, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true]
  have hv := r.direct_validate
  rw [hRf] at hv
  rcases hNf with hNil | hComp
  · rw [hNil] at hv
    exact Or.inl hv
  · rw [hComp] at hv
    exact Or.inr hv

/-- **Direct-ABI Soundness (`LowerProgramReplay.direct_sound`)**:
    Lifts a direct-ABI `LowerProgramReplay` directly to `LowerRefinesOutsideAt`. -/
theorem LowerProgramReplay.direct_sound (r : LowerProgramReplay .direct)
    (hNoAlloc : certHasStackAlloc r.cert = false)
    (hRf : r.regFacts.cert = computeRegFacts r.target)
    (hNf : r.narrowFacts.cert = [] ∨ r.narrowFacts.cert = computeNarrowFacts r.target)
    (priv : Input → Ptr → Prop) (x : Input)
    (hscratch : ReachableScratchAt priv r.ctx x)
    (haccess : ∀ s, MonoStepStar r.monoProg r.rodata (MonoState.init r.monoProg x) s →
      LowerMemory.LoadsOutsidePrivate { x with privateRegion := priv x } s) :
    LowerRefinesOutsideAt priv r.monoProg r.rodata r.target x :=
  validateLowerProgramABI_sound_at r.monoProg r.rodata r.target r.cert priv x
    (r.direct_validate_abi hNoAlloc hRf hNf) hscratch haccess

/-- Universal direct-ABI soundness over all runtime inputs via `validateLowerProgramABI_sound`. -/
theorem LowerProgramReplay.direct_sound_all (r : LowerProgramReplay .direct)
    (hNoAlloc : certHasStackAlloc r.cert = false)
    (hRf : r.regFacts.cert = computeRegFacts r.target)
    (hNf : r.narrowFacts.cert = [] ∨ r.narrowFacts.cert = computeNarrowFacts r.target)
    (priv : Input → Ptr → Prop)
    (hscratch : ReachableScratch priv r.ctx)
    (haccess : ∀ x s, MonoStepStar r.monoProg r.rodata (MonoState.init r.monoProg x) s →
      LowerMemory.LoadsOutsidePrivate { x with privateRegion := priv x } s) :
    LowerRefinesOutside priv r.monoProg r.rodata r.target :=
  validateLowerProgramABI_sound r.monoProg r.rodata r.target r.cert priv
    (r.direct_validate_abi hNoAlloc hRf hNf) hscratch haccess

/-- **Cursor-Scratch Validation Composition (`LowerProgramReplay.cursor_validate`)**:
    Proves `validateLowerProgramABICursorScratchWith = true` from decomposed per-function
    replays and `CheckedRegFacts` / `CheckedNarrowFacts` without monolithic reduction. -/
theorem LowerProgramReplay.cursor_validate (r : LowerProgramReplay .cursorScratch) :
    validateLowerProgramABICursorScratchWith r.regFacts.cert r.narrowFacts.cert
      r.monoProg r.rodata r.target r.cert = true := by
  unfold validateLowerProgramABICursorScratchWith
  dsimp only
  simp only [Bool.and_eq_true, Bool.or_eq_true]
  refine ⟨⟨r.regFacts.hCheck, Or.inr r.narrowFacts.hCheck⟩, Or.inl ?_⟩
  refine ⟨⟨⟨⟨⟨⟨⟨r.hMono, r.hCFG⟩, r.hCertProg⟩, r.hRodata⟩, r.hKinds⟩, r.hRoot⟩, r.hLinks⟩, ?_⟩
  have hCov :
      checkNodeCoverage r.cert ((r.entryReplay :: r.helperReplays).map (·.label?)) = true := by
    simpa only [List.map_cons, r.hEntryLabel] using r.hCoverage
  exact all_nodes_of_replays (r.entryReplay :: r.helperReplays) hCov

/-- Bridge from `LowerProgramReplay.cursor_validate` to
    `validateLowerProgramABICursorScratch = true`. -/
theorem LowerProgramReplay.cursor_validate_abi (r : LowerProgramReplay .cursorScratch)
    (hRf : r.regFacts.cert = computeRegFacts r.target)
    (hNf : r.narrowFacts.cert = computeNarrowFacts r.target) :
    validateLowerProgramABICursorScratch r.monoProg r.rodata r.target r.cert = true := by
  unfold validateLowerProgramABICursorScratch
  rw [← hRf, ← hNf]
  exact r.cursor_validate

/-- **Cursor-Scratch Soundness (`LowerProgramReplay.cursor_sound`)**:
    Lifts a cursor-scratch `LowerProgramReplay` directly to `LowerRefinesCursorAt`. -/
theorem LowerProgramReplay.cursor_sound (r : LowerProgramReplay .cursorScratch)
    (hRf : r.regFacts.cert = computeRegFacts r.target)
    (hNf : r.narrowFacts.cert = computeNarrowFacts r.target)
    (priv : Input → Ptr → Prop) (x : Input)
    (hscratch : ReachableScratchAt priv r.ctx x)
    (haccess : ∀ s, MonoStepStar r.monoProg r.rodata (MonoState.init r.monoProg x) s →
      LowerCursorDisplaced.BoundaryLoadsOutsidePrivate r.ctx
        { x with privateRegion := priv x } s)
    (hfrontier : Cursor.ReachableFrontierAt r.ctx x)
    (hclock : ReachableDisplacedClockAt priv r.ctx x) :
    LowerRefinesCursorAt priv r.monoProg r.rodata r.target x :=
  validateLowerProgramABICursorScratch_sound_at r.monoProg r.rodata r.target r.cert priv x
    (r.cursor_validate_abi hRf hNf) hscratch haccess hfrontier hclock

/-! ### Concrete Kernel-Checked Direct-ABI and Cursor-Scratch Witnesses -/

private def mixUnitBody : MonoCode :=
  .cases 10 [(0, [], .letBind 11 (.ctor 0 [.erased, .erased]) (.ret 11))]
    (some (.letBind 12 (.ctor 0 []) (.letBind 13 (.ctor 0 [.var 12, .erased]) (.ret 13))))

private def mixUnitHelper : Func :=
  { name := "mixUnit", labelPrefix := "mixUnit", isEntry := false, params := #[0, 1],
    blocks := #[⟨0, #[], #[], .brCmpImm .eq 0 0 1 #[] 2 #[]⟩,
      ⟨1, #[], #[.constImm 2 0, .store .b8 1 0 2, .constImm 3 0], .ret 3⟩,
      ⟨2, #[], #[.constImm 4 0, .store .b8 1 0 4, .constImm 5 0], .ret 5⟩] }

private def directEntry : MonoCode :=
  .letBind 1 (.app `mixUnit [.var 0])
    (.cases 1 [(0, [2, 3], .letBind 4 (.atom (.lit (.uint64 0))) (.ret 4)), (1, [2, 3], .ret 2)]
      none)

def directWitnessSrc : MonoProgram :=
  ⟨`entry, [⟨`entry, [0], directEntry⟩, ⟨`mixUnit, [10], mixUnitBody⟩]⟩

def directWitnessIR : Program :=
  { entry := { name := "entry", params := #[0], stackAllocBytes := 16, blocks := #[
      ⟨0, #[], #[.stackAddr 1 (-16), .call (some 2) "mixUnit" #[0, 1]],
        .brCmpImm .eq 2 0 1 #[] 2 #[]⟩,
      ⟨1, #[], #[.constImm 4 0], .ret 4⟩, ⟨2, #[], #[.loadStack .b8 3 (-8)], .ret 3⟩] },
    helpers := #[mixUnitHelper], rodata := ByteArray.empty }

def directWitnessCert (arm0Pay : VarRep := .erased) : LowerCert :=
  let cont := match directEntry with | .letBind _ _ b => b | _ => .unreach
  ⟨#[⟨0, directEntry, ⟨none, 0, 0⟩, [(0, .reg 0)], [], some 0, .helperCall, [1, 6, 9], .direct none⟩,
     ⟨1, mixUnitBody, ⟨some "mixUnit", 0, 0⟩, [(10, .reg 0)], [], some 1, .control, [2, 4], .direct none⟩,
     ⟨2, .letBind 11 (.ctor 0 [.erased, .erased]) (.ret 11), ⟨some "mixUnit", 1, 0⟩,
       [(10, .reg 0)], [], some 1, .layout, [3], .direct none⟩,
     ⟨3, .ret 11, ⟨some "mixUnit", 1, 0⟩, [(11, .ctorTag 0 [arm0Pay, .erased])], [], some 1,
       .fallibleRet, List.range 12, .direct none⟩,
     ⟨4, .letBind 12 (.ctor 0 []) (.letBind 13 (.ctor 0 [.var 12, .erased]) (.ret 13)),
       ⟨some "mixUnit", 2, 0⟩, [(10, .reg 0)], [], some 1, .layout, [5], .direct none⟩,
     ⟨5, .letBind 13 (.ctor 0 [.var 12, .erased]) (.ret 13), ⟨some "mixUnit", 2, 0⟩,
       [(12, .ctorTag 0 [])], [], some 1, .layout, [11], .direct none⟩,
     ⟨6, cont, ⟨none, 1, 0⟩, [(1, .ctorTag 0 [.unitAny, .erased])], [], some 0, .control, [7], .direct none⟩,
     ⟨7, .letBind 4 (.atom (.lit (.uint64 0))) (.ret 4), ⟨none, 1, 0⟩,
       [(2, .unitAny), (3, .erased)], [], some 0, .val, [8], .direct none⟩,
     ⟨8, .ret 4, ⟨none, 1, 1⟩, [(4, .reg 4)], [], some 0, .ret, [], .direct none⟩,
     ⟨9, cont, ⟨none, 2, 1⟩, [(1, .ctorTag 1 [.reg 3, .erased])], [], some 0, .control, [10], .direct none⟩,
     ⟨10, .ret 2, ⟨none, 2, 1⟩, [(2, .reg 3), (3, .erased)], [], some 0, .ret, [], .direct none⟩,
     ⟨11, .ret 13, ⟨some "mixUnit", 2, 0⟩, [(13, .ctorTag 0 [.ctorTag 0 [], .erased])], [], some 1,
       .fallibleRet, List.range 12, .direct none⟩], 0, #[⟨`mixUnit, "mixUnit", 1⟩]⟩

private def directRegFacts : CheckedRegFacts directWitnessIR :=
  CheckedRegFacts.ofParts directWitnessIR (computeRegFacts directWitnessIR)
    (by decide) (by decide) [⟨mixUnitHelper, by decide, by decide⟩] rfl

private def directNarrowFacts : CheckedNarrowFacts directWitnessIR :=
  CheckedNarrowFacts.ofParts directWitnessIR (computeNarrowFacts directWitnessIR)
    (by decide) (by decide) [⟨mixUnitHelper, by decide, by decide⟩] rfl

private def directCtx : LowerCtx :=
  ⟨directWitnessSrc, [], directWitnessIR, directWitnessCert⟩

private theorem directEntry_nodes_valid :
    (funcNodes directWitnessCert none).all
      (replayNodePred .direct (buildABITables directCtx)
        (helperOutSummaries directWitnessIR directNarrowFacts.cert)
        directRegFacts.cert directNarrowFacts.cert directCtx) = true := by decide

private theorem directHelper_nodes_valid :
    (funcNodes directWitnessCert (some "mixUnit")).all
      (replayNodePred .direct (buildABITables directCtx)
        (helperOutSummaries directWitnessIR directNarrowFacts.cert)
        directRegFacts.cert directNarrowFacts.cert directCtx) = true := by decide

/-- Assembled direct-ABI `LowerProgramReplay` composing entry and `mixUnit` independently. -/
def directWitnessReplay : LowerProgramReplay .direct :=
  { monoProg := directWitnessSrc, rodata := [], target := directWitnessIR,
    cert := directWitnessCert, regFacts := directRegFacts, narrowFacts := directNarrowFacts,
    hMono := by decide, hCFG := by decide, hCertProg := by decide, hRodata := by decide,
    hKinds := by decide, hRoot := by decide, hLinks := by decide,
    entryReplay := ⟨none, directEntry_nodes_valid⟩,
    helperReplays := [⟨some "mixUnit", directHelper_nodes_valid⟩],
    hEntryLabel := rfl, hCoverage := by decide }

/-- Direct-ABI witness validation via `LowerProgramReplay.direct_validate` (decomposed). -/
theorem directWitness_validate :
    validateLowerProgramABICert directRegFacts.cert directNarrowFacts.cert
      directWitnessSrc [] directWitnessIR directWitnessCert .exactHost = true :=
  directWitnessReplay.direct_validate

/-- Direct-ABI witness semantic soundness via `LowerProgramReplay.direct_sound`. -/
theorem directWitness_sound (priv : Input → Ptr → Prop) (x : Input)
    (hscratch : ReachableScratchAt priv directWitnessReplay.ctx x)
    (haccess : ∀ s, MonoStepStar directWitnessSrc [] (MonoState.init directWitnessSrc x) s →
      LowerMemory.LoadsOutsidePrivate { x with privateRegion := priv x } s) :
    LowerRefinesOutsideAt priv directWitnessSrc [] directWitnessIR x :=
  directWitnessReplay.direct_sound (by decide) rfl (Or.inr rfl) priv x hscratch haccess

private def cursorEntry : MonoCode :=
  .letBind 1 (.app `LeanSVM.rawStackAlloc [.lit (.uint64 8), .erased])
    (.letBind 2 (.app `mixUnit [.var 0])
      (.cases 2 [(0, [3, 4], .letBind 5 (.atom (.lit (.uint64 0))) (.ret 5)), (1, [3, 4], .ret 3)]
        none))

def cursorWitnessSrc : MonoProgram :=
  ⟨`entry, [⟨`entry, [0], cursorEntry⟩, ⟨`mixUnit, [10], mixUnitBody⟩]⟩

def cursorWitnessIR (allocOff : Int16 := -8) : Program :=
  { entry := { name := "entry", params := #[0], stackAllocBytes := 24, blocks := #[
      ⟨0, #[], #[.stackAddr 6 allocOff, .stackAddr 1 (-24), .call (some 2) "mixUnit" #[0, 1]],
        .brCmpImm .eq 2 0 1 #[] 2 #[]⟩,
      ⟨1, #[], #[.constImm 4 0], .ret 4⟩, ⟨2, #[], #[.loadStack .b8 3 (-16)], .ret 3⟩] },
    helpers := #[mixUnitHelper], rodata := ByteArray.empty }

def cursorWitnessCert : LowerCert :=
  let afterAlloc := match cursorEntry with | .letBind _ _ b => b | _ => .unreach
  let cont := match afterAlloc with | .letBind _ _ b => b | _ => .unreach
  ⟨#[⟨0, cursorEntry, ⟨none, 0, 0⟩, [(0, .reg 0)], [], some 0, .mem, [1], .direct none⟩,
     ⟨1, afterAlloc, ⟨none, 0, 1⟩, [(1, .ctorTag 0 [.reg 6, .erased]), (0, .reg 0)], [], some 0,
       .helperCall, [2, 7, 10], .direct none⟩,
     ⟨2, mixUnitBody, ⟨some "mixUnit", 0, 0⟩, [(10, .reg 0)], [], some 1, .control, [3, 5], .direct none⟩,
     ⟨3, .letBind 11 (.ctor 0 [.erased, .erased]) (.ret 11), ⟨some "mixUnit", 1, 0⟩,
       [(10, .reg 0)], [], some 1, .layout, [4], .direct none⟩,
     ⟨4, .ret 11, ⟨some "mixUnit", 1, 0⟩, [(11, .ctorTag 0 [.erased, .erased])], [], some 1,
       .fallibleRet, List.range 13, .direct none⟩,
     ⟨5, .letBind 12 (.ctor 0 []) (.letBind 13 (.ctor 0 [.var 12, .erased]) (.ret 13)),
       ⟨some "mixUnit", 2, 0⟩, [(10, .reg 0)], [], some 1, .layout, [6], .direct none⟩,
     ⟨6, .letBind 13 (.ctor 0 [.var 12, .erased]) (.ret 13), ⟨some "mixUnit", 2, 0⟩,
       [(12, .ctorTag 0 [])], [], some 1, .layout, [12], .direct none⟩,
     ⟨7, cont, ⟨none, 1, 0⟩, [(2, .ctorTag 0 [.unitAny, .erased])], [], some 0, .control, [8], .direct none⟩,
     ⟨8, .letBind 5 (.atom (.lit (.uint64 0))) (.ret 5), ⟨none, 1, 0⟩,
       [(3, .unitAny), (4, .erased)], [], some 0, .val, [9], .direct none⟩,
     ⟨9, .ret 5, ⟨none, 1, 1⟩, [(5, .reg 4)], [], some 0, .ret, [], .direct none⟩,
     ⟨10, cont, ⟨none, 2, 1⟩, [(2, .ctorTag 1 [.reg 3, .erased])], [], some 0, .control, [11], .direct none⟩,
     ⟨11, .ret 3, ⟨none, 2, 1⟩, [(3, .reg 3), (4, .erased)], [], some 0, .ret, [], .direct none⟩,
     ⟨12, .ret 13, ⟨some "mixUnit", 2, 0⟩, [(13, .ctorTag 0 [.ctorTag 0 [], .erased])], [], some 1,
       .fallibleRet, List.range 13, .direct none⟩], 0, #[⟨`mixUnit, "mixUnit", 2⟩]⟩

private def cursorRegFacts : CheckedRegFacts (cursorWitnessIR (-8)) :=
  CheckedRegFacts.ofParts (cursorWitnessIR (-8)) (computeRegFacts (cursorWitnessIR (-8)))
    (by decide) (by decide) [⟨mixUnitHelper, by decide, by decide⟩] rfl

private def cursorNarrowFacts : CheckedNarrowFacts (cursorWitnessIR (-8)) :=
  CheckedNarrowFacts.ofParts (cursorWitnessIR (-8)) (computeNarrowFacts (cursorWitnessIR (-8)))
    (by decide) (by decide) [⟨mixUnitHelper, by decide, by decide⟩] rfl

private def cursorCtx : LowerCtx :=
  ⟨cursorWitnessSrc, [], cursorWitnessIR (-8), cursorWitnessCert⟩

private theorem cursorEntry_nodes_valid :
    (funcNodes cursorWitnessCert none).all
      (replayNodePred .cursorScratch (buildABITables cursorCtx)
        (helperOutSummaries (cursorWitnessIR (-8)) cursorNarrowFacts.cert)
        cursorRegFacts.cert cursorNarrowFacts.cert cursorCtx) = true := by decide

private theorem cursorHelper_nodes_valid :
    (funcNodes cursorWitnessCert (some "mixUnit")).all
      (replayNodePred .cursorScratch (buildABITables cursorCtx)
        (helperOutSummaries (cursorWitnessIR (-8)) cursorNarrowFacts.cert)
        cursorRegFacts.cert cursorNarrowFacts.cert cursorCtx) = true := by decide

/-- Assembled cursor-scratch `LowerProgramReplay` composing entry and `mixUnit` independently. -/
def cursorWitnessReplay : LowerProgramReplay .cursorScratch :=
  { monoProg := cursorWitnessSrc, rodata := [], target := cursorWitnessIR (-8),
    cert := cursorWitnessCert, regFacts := cursorRegFacts, narrowFacts := cursorNarrowFacts,
    hMono := by decide, hCFG := by decide, hCertProg := by decide, hRodata := by decide,
    hKinds := by decide, hRoot := by decide, hLinks := by decide,
    entryReplay := ⟨none, cursorEntry_nodes_valid⟩,
    helperReplays := [⟨some "mixUnit", cursorHelper_nodes_valid⟩],
    hEntryLabel := rfl, hCoverage := by decide }

/-- Cursor-scratch witness validation via `LowerProgramReplay.cursor_validate` (decomposed). -/
theorem cursorWitness_validate :
    validateLowerProgramABICursorScratchWith cursorRegFacts.cert cursorNarrowFacts.cert
      cursorWitnessSrc [] (cursorWitnessIR (-8)) cursorWitnessCert = true :=
  cursorWitnessReplay.cursor_validate

/-- Cursor-scratch witness semantic soundness via `LowerProgramReplay.cursor_sound`. -/
theorem cursorWitness_sound (priv : Input → Ptr → Prop) (x : Input)
    (hscratch : ReachableScratchAt priv cursorWitnessReplay.ctx x)
    (haccess : ∀ s, MonoStepStar cursorWitnessSrc [] (MonoState.init cursorWitnessSrc x) s →
      LowerCursorDisplaced.BoundaryLoadsOutsidePrivate cursorWitnessReplay.ctx
        { x with privateRegion := priv x } s)
    (hfrontier : Cursor.ReachableFrontierAt cursorWitnessReplay.ctx x)
    (hclock : ReachableDisplacedClockAt priv cursorWitnessReplay.ctx x) :
    LowerRefinesCursorAt priv cursorWitnessSrc [] (cursorWitnessIR (-8)) x :=
  cursorWitnessReplay.cursor_sound rfl rfl priv x hscratch haccess hfrontier hclock

/-! ### Negative Kernel Checks (Corrupted Lowering Certificates Rejected) -/

/-- Negative check: corrupted direct-ABI helper return representation is rejected. -/
theorem negative_corrupted_direct_rejected :
    validateLowerProgramABICert directRegFacts.cert directNarrowFacts.cert
      directWitnessSrc [] directWitnessIR (directWitnessCert (.reg 0)) .exactHost ≠ true := by
  decide

/-- Negative check: corrupted cursor-scratch stack allocation offset (`+8`) is rejected. -/
theorem negative_corrupted_cursor_rejected :
    validateLowerProgramABICursorScratchWith (computeRegFacts (cursorWitnessIR 8))
      (computeNarrowFacts (cursorWitnessIR 8))
      cursorWitnessSrc [] (cursorWitnessIR 8) cursorWitnessCert ≠ true := by
  decide

/-- Negative check: `decide` cannot certify corrupted direct-ABI or cursor-scratch inputs. -/
example : True := by
  fail_if_success
    (have _ : validateLowerProgramABICert directRegFacts.cert directNarrowFacts.cert
        directWitnessSrc [] directWitnessIR (directWitnessCert (.reg 0)) .exactHost = true := by
      decide)
  fail_if_success
    (have _ : validateLowerProgramABICursorScratchWith (computeRegFacts (cursorWitnessIR 8))
        (computeNarrowFacts (cursorWitnessIR 8))
        cursorWitnessSrc [] (cursorWitnessIR 8) cursorWitnessCert = true := by
      decide)
  trivial

end LeanSVM.Compiler.LowerProgramReplay

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerProgramReplay.")
