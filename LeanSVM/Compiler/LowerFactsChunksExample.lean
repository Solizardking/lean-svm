import LeanSVM.Compiler.LowerFactsChunks
import LeanSVM.Compiler.LowerProgramReplay
import LeanSVM.Verify.Hygiene

/-!
End-to-end example and regression test for chunked fact-table certification
(`LeanSVM.Compiler.LowerFactsChunksExample`).

The target `exTarget` is the cursor-scratch witness IR of `LowerProgramReplay` (three entry
blocks, three-block helper `mixUnit`) extended with a seven-block helper `maskAux`. The source
program and the 13-node lower cursor certificate are `cursorWitnessSrc` and `cursorWitnessCert`.
`maskAux` exists only in the target and is never called, so it exercises the fact checkers and
the out-slot summary path but not the helper-entry call-site path. That path is covered in the
second section on `LowerFactsReplay.witnessProg`, whose helper has masked entry facts.

Every table below is a hand-written literal. `exRegFacts` and `exNarrowFacts` are pruned and
differ from the output of `computeRegFacts` and `computeNarrowFacts`, so nothing here depends
on running a solver in the kernel or on definitional equality with one.

## Trust boundary shown by this file

* Untrusted: `exRegFacts`, `exNarrowFacts`, `exOuts`, `exEntrySites`, `exEntryNarrowSites`.
* Kernel-checked: every chunk produced by `certify_block_chunks`, `certify_reg_func`,
  `certify_narrow_func` and `certify_out_summary`, and each small side equation
  (`decide +kernel`).
* Result: `exCheckedRegFacts` and `exCheckedNarrowFacts` feed `exReplay`, and
  `ex_cursor_sound` is `LowerProgramReplay.cursor_sound_checked` for that replay. No whole-table
  `checkRegFacts` or `checkNarrowFacts` reduction occurs on the positive path.
-/

namespace LeanSVM.Compiler.LowerFactsChunksExample

open LeanSVM SBPF Compiler LowerSource LowerSemantics LowerObservation
open LowerCertificate LowerIRBridge LowerProofs LowerHelperABI LowerABIEndToEnd LowerScratchObs
open LowerRegFacts LowerNarrowMask LowerFactsReplay LowerFactsChunks LowerProgramReplay

/-! ### Reified target program and supplied fact tables -/

/-- Three-block entry: allocates scratch, calls `mixUnit`, branches on the returned tag. -/
def exEntry : Func :=
  { name := "entry", params := #[0], stackAllocBytes := 24, blocks := #[
      ⟨0, #[], #[.stackAddr 6 (-8), .stackAddr 1 (-24), .call (some 2) "mixUnit" #[0, 1]],
        .brCmpImm .eq 2 0 1 #[] 2 #[]⟩,
      ⟨1, #[], #[.constImm 4 0], .ret 4⟩,
      ⟨2, #[], #[.loadStack .b8 3 (-16)], .ret 3⟩] }

/-- Three-block fallible helper writing its payload through the out-pointer `v1`. -/
def exMixUnit : Func :=
  { name := "mixUnit", labelPrefix := "mixUnit", isEntry := false, params := #[0, 1],
    blocks := #[⟨0, #[], #[], .brCmpImm .eq 0 0 1 #[] 2 #[]⟩,
      ⟨1, #[], #[.constImm 2 0, .store .b8 1 0 2, .constImm 3 0], .ret 3⟩,
      ⟨2, #[], #[.constImm 4 0, .store .b8 1 0 4, .constImm 5 0], .ret 5⟩] }

/-- Seven-block helper: masks `v0`, branches, joins and stores the masked value through `v1`. -/
def exMaskAux : Func :=
  { name := "maskAux", labelPrefix := "maskAux", isEntry := false, params := #[0, 1],
    blocks := #[
      ⟨0, #[], #[.binImm .and64 2 0 0xff], .jmp 1 #[2]⟩,
      ⟨1, #[3], #[.cmp .eq 4 3 3], .br 4 2 #[3] 3 #[3]⟩,
      ⟨2, #[5], #[], .jmp 4 #[5]⟩,
      ⟨3, #[6], #[], .jmp 5 #[6]⟩,
      ⟨4, #[7], #[.binImm .and64 8 7 0xff], .jmp 6 #[8]⟩,
      ⟨5, #[9], #[], .jmp 6 #[9]⟩,
      ⟨6, #[10], #[.store .b8 1 0 10], .ret 10⟩] }

/-- Reified multi-block, two-helper target program (13 blocks in total). -/
def exTarget : Program :=
  { entry := exEntry, helpers := #[exMixUnit, exMaskAux], rodata := ByteArray.empty }

/-- Supplied register-fact table. -/
def exRegFacts : RegFactsCert :=
  [ (("entry", 1), [.eqImm 2 0, .isBit 2]),
    (("entry", 2), [.neZero 2]),
    (("mixUnit", 1), [.eqImm 0 0, .isBit 0]),
    (("mixUnit", 2), [.neZero 0]),
    (("maskAux", 1), [.masked 2 255, .masked 3 255]),
    (("maskAux", 2), [.masked 3 255, .isBit 4, .neZero 4, .masked 5 255]),
    (("maskAux", 3), [.masked 3 255, .isBit 4, .eqImm 4 0, .masked 6 255]),
    (("maskAux", 4), [.masked 5 255, .masked 7 255]),
    (("maskAux", 5), [.masked 6 255, .masked 9 255]),
    (("maskAux", 6), [.masked 10 255]) ]

/-- Supplied narrow-mask table. -/
def exNarrowFacts : NarrowFactsCert :=
  [ (("entry", 1), [.reg (.eqImm 2 0), .reg (.isBit 2)]),
    (("entry", 2), [.reg (.neZero 2)]),
    (("mixUnit", 1), [.reg (.eqImm 0 0), .reg (.isBit 0)]),
    (("mixUnit", 2), [.reg (.neZero 0)]),
    (("maskAux", 1), [.reg (.masked 2 255), .reg (.masked 3 255)]),
    (("maskAux", 2), [.reg (.masked 3 255), .reg (.eqImm 4 1), .reg (.masked 5 255)]),
    (("maskAux", 3), [.reg (.masked 3 255), .reg (.eqImm 4 0), .reg (.masked 6 255)]),
    (("maskAux", 4), [.reg (.masked 5 255), .reg (.masked 7 255)]),
    (("maskAux", 5), [.reg (.masked 6 255), .reg (.masked 9 255)]),
    (("maskAux", 6), [.reg (.masked 10 255)]) ]

/-- Supplied out-slot summaries: one per helper. -/
def exOuts : List OutSlotSummary := [("mixUnit", 1, 1), ("maskAux", 1, 255)]

/-- Supplied register call sites of the entry function (the helpers make no calls). -/
def exEntrySites : List CallSite :=
  [("mixUnit", #[0, 1], [.stackPtrOff 6 (-8), .stackPtrOff 1 (-24)])]

/-- Supplied narrow call sites of the entry function. -/
def exEntryNarrowSites : List NarrowCallSite :=
  [("mixUnit", #[0, 1], [.stackBase 6 (-8), .stackBase 1 (-24)])]

/-! ### `CheckedRegFacts` by chunks -/

theorem exEntry_reg : checkFunc exRegFacts exEntry = true := by certify_reg_func 2

theorem exMixUnit_reg : checkFunc exRegFacts exMixUnit = true := by certify_reg_func 2

/-- Seven blocks in chunks of three: slices `[0, 3)`, `[3, 6)` and `[6, 7)`. -/
theorem exMaskAux_reg : checkFunc exRegFacts exMaskAux = true := by certify_reg_func 3

/-- Call-site list pinned to literals, split into the entry part and the helper part. -/
theorem exSites_eq : sites exTarget exRegFacts = exEntrySites ++ [] :=
  sites_of_parts (by decide +kernel) (by decide +kernel)

/-- `CheckedRegFacts` assembled from chunked block checks and per-helper entry checks. -/
def exCheckedRegFacts : CheckedRegFacts exTarget :=
  CheckedRegFacts.ofParts exTarget exRegFacts (by decide +kernel) exEntry_reg
    [⟨exMixUnit, exMixUnit_reg, checkHelperEntry_of_sites exSites_eq (by decide +kernel)⟩,
     ⟨exMaskAux, exMaskAux_reg, checkHelperEntry_of_isEmpty (by decide +kernel)⟩]
    rfl

/-! ### Out-slot summaries and `CheckedNarrowFacts` by chunks -/

theorem exPropose : proposeOutSummaries exTarget exNarrowFacts = exOuts := by decide +kernel

theorem exMixUnit_out : checkHelperOutSummary exOuts exNarrowFacts exMixUnit 1 1 = true := by
  certify_out_summary 2

theorem exMaskAux_out : checkHelperOutSummary exOuts exNarrowFacts exMaskAux 1 255 = true := by
  certify_out_summary 3

/-- The summary solver result is pinned to the literal `exOuts` once, summary by summary. -/
theorem exOuts_eq : helperOutSummaries exTarget exNarrowFacts = exOuts :=
  helperOutSummaries_eq_of_checks exPropose
    (all_cons_of (outSummaryOk_of_helper (hf := exMixUnit) rfl exMixUnit_out)
      (all_cons_of (outSummaryOk_of_helper (hf := exMaskAux) rfl exMaskAux_out)
        rfl))

theorem exEntry_narrow : checkNarrowFuncWith exOuts exNarrowFacts exEntry = true := by
  certify_narrow_func 2

theorem exMixUnit_narrow : checkNarrowFuncWith exOuts exNarrowFacts exMixUnit = true := by
  certify_narrow_func 2

theorem exMaskAux_narrow : checkNarrowFuncWith exOuts exNarrowFacts exMaskAux = true := by
  certify_narrow_func 3

theorem exNarrowSites_eq :
    narrowSitesWith exOuts exTarget exNarrowFacts = exEntryNarrowSites ++ [] :=
  narrowSitesWith_of_parts (by decide +kernel) (by decide +kernel)

/-- `CheckedNarrowFacts` assembled against the literal `exOuts`. -/
def exCheckedNarrowFacts : CheckedNarrowFacts exTarget :=
  CheckedNarrowFacts.ofPartsOuts exTarget exNarrowFacts exOuts_eq (by decide +kernel)
    exEntry_narrow
    [CheckedNarrowHelper.ofOuts exOuts_eq exMixUnit exMixUnit_narrow
       (checkHelperEntryNarrow_of_sites exNarrowSites_eq (by decide +kernel)),
     CheckedNarrowHelper.ofOuts exOuts_eq exMaskAux exMaskAux_narrow
       (checkHelperEntryNarrow_of_isEmpty (by decide +kernel))]
    rfl

/-- Both whole-table checkers hold, obtained by composition only. -/
theorem ex_checkRegFacts : checkRegFacts exTarget exRegFacts = true :=
  exCheckedRegFacts.hCheck

theorem ex_checkNarrowFacts : checkNarrowFacts exTarget exNarrowFacts = true :=
  exCheckedNarrowFacts.hCheck

/-! ### Cursor-scratch replay fed by both checked tables -/

/-- Lowering context of the example. -/
def exCtx : LowerCtx := ⟨cursorWitnessSrc, [], exTarget, cursorWitnessCert⟩

/-- Entry certificate nodes in chunks of three, against the literal `exOuts`. -/
theorem exEntry_nodes :
    (funcNodes cursorWitnessCert none).all
      (replayNodePred .cursorScratch (buildABITables exCtx)
        (helperOutSummaries exTarget exNarrowFacts) exRegFacts exNarrowFacts exCtx) = true := by
  rw [exOuts_eq]
  certify_block_chunks 3

/-- `mixUnit` certificate nodes in chunks of three. -/
theorem exMixUnit_nodes :
    (funcNodes cursorWitnessCert (some "mixUnit")).all
      (replayNodePred .cursorScratch (buildABITables exCtx)
        (helperOutSummaries exTarget exNarrowFacts) exRegFacts exNarrowFacts exCtx) = true := by
  rw [exOuts_eq]
  certify_block_chunks 3

/-- Cursor-scratch `LowerProgramReplay` consuming `exCheckedRegFacts` and
    `exCheckedNarrowFacts`. -/
def exReplay : LowerProgramReplay .cursorScratch :=
  { monoProg := cursorWitnessSrc, rodata := [], target := exTarget, cert := cursorWitnessCert,
    regFacts := exCheckedRegFacts, narrowFacts := exCheckedNarrowFacts,
    hMono := by decide +kernel, hCFG := by decide +kernel, hCertProg := by decide +kernel,
    hRodata := by decide +kernel, hKinds := by decide +kernel, hRoot := by decide +kernel,
    hLinks := by decide +kernel,
    entryReplay := ⟨none, exEntry_nodes⟩,
    helperReplays := [⟨some "mixUnit", exMixUnit_nodes⟩],
    hEntryLabel := rfl, hCoverage := by decide +kernel }

/-- **End-to-end cursor soundness from chunk-certified fact tables.** -/
theorem ex_cursor_sound (priv : Input → Ptr → Prop) (x : Input)
    (hscratch : ReachableScratchAt priv exReplay.ctx x)
    (haccess : ∀ s, MonoStepStar cursorWitnessSrc [] (MonoState.init cursorWitnessSrc x) s →
      LowerCursorDisplaced.BoundaryLoadsOutsidePrivate exReplay.ctx
        { x with privateRegion := priv x } s)
    (hfrontier : ReachableFrontierCertAt exRegFacts exReplay.ctx x)
    (hclock : ReachableDisplacedClockAt priv exReplay.ctx x) :
    LowerRefinesCursorAt priv cursorWitnessSrc [] exTarget x :=
  exReplay.cursor_sound_checked priv x hscratch haccess hfrontier hclock

/-- Operational register-fact soundness on every reachable cursor stack. -/
theorem ex_regFacts_sound {x : LowerObservation.Input} {blk : Block} {cs : List IRCursor}
    (hb : findBlock? exTarget.entry.blocks.toList 0 = some blk)
    (steps : StackSegs exTarget [initCursor exTarget x blk] cs) :
    StackFactsOk exTarget exRegFacts cs :=
  exCheckedRegFacts.sound hb steps

/-- Operational narrow-fact soundness on every reachable cursor stack. -/
theorem ex_narrowFacts_sound {x : LowerObservation.Input} {blk : Block} {cs : List IRCursor}
    (hb : findBlock? exTarget.entry.blocks.toList 0 = some blk)
    (steps : StackSegs exTarget [initCursor exTarget x blk] cs) :
    StackNarrowFactsOk exTarget exNarrowFacts cs :=
  exCheckedNarrowFacts.sound hb steps

/-! ### Helper-entry call sites with real entry facts (`LowerFactsReplay.witnessProg`) -/

/-- Supplied call sites of `witnessProg`: the entry calls `mask_helper` with a masked `v2`. -/
def witnessSites : List CallSite := [("mask_helper", #[2], [.masked 2 0xff])]

/-- Reachability of the entry, reduced once and shared by the register and narrow paths. -/
theorem witnessEntry_reach : reachableSet witnessEntry = #[true, true] := by decide +kernel

theorem witnessEntry_ur : useReach witnessRegCert witnessEntry = true :=
  (useReachFor_of_reach witnessEntry_reach).trans (by decide +kernel)

theorem witnessEntry_urNarrow : useReachNarrow witnessNarrowCert witnessEntry = true :=
  (useReachFor_of_reach witnessEntry_reach).trans (by decide +kernel)

theorem witnessSites_eq : sites witnessProg witnessRegCert = witnessSites ++ [] :=
  sites_of_parts
    (funcSites_of_reach witnessEntry_reach witnessEntry_ur
      (flatMap_of_take_drop (a := []) 1 (by decide +kernel) (by decide +kernel)))
    (by decide +kernel)

/-- `mask_helper` has the entry fact `masked 0 0xff`, justified by the literal call sites. -/
def witnessChunkedRegFacts : CheckedRegFacts witnessProg :=
  CheckedRegFacts.ofParts witnessProg witnessRegCert (by decide +kernel)
    (by certify_reg_func 1)
    [⟨witnessHelper, by certify_reg_func 2,
      checkHelperEntry_of_sites witnessSites_eq (by decide +kernel)⟩]
    rfl

/-- `witnessProg` has no out-slot summaries. -/
theorem witnessOuts_eq : helperOutSummaries witnessProg witnessNarrowCert = [] :=
  helperOutSummaries_eq_of_checks (by decide +kernel) rfl

/-- Supplied narrow call sites of `witnessProg`. -/
def witnessNarrowSites : List NarrowCallSite :=
  [("mask_helper", #[2], [.reg (.masked 2 0xff)])]

theorem witnessNarrowSites_eq :
    narrowSitesWith [] witnessProg witnessNarrowCert = witnessNarrowSites ++ [] :=
  narrowSitesWith_of_parts
    (funcNarrowSites_of_reach witnessEntry_reach witnessEntry_urNarrow (by decide +kernel))
    (by decide +kernel)

/-- Narrow table of `witnessProg` with a call-site justified helper entry fact. -/
def witnessChunkedNarrowFacts : CheckedNarrowFacts witnessProg :=
  CheckedNarrowFacts.ofPartsOuts witnessProg witnessNarrowCert witnessOuts_eq (by decide +kernel)
    (by certify_narrow_func 1)
    [CheckedNarrowHelper.ofOuts witnessOuts_eq witnessHelper (by certify_narrow_func 2)
      (checkHelperEntryNarrow_of_sites witnessNarrowSites_eq (by decide +kernel))]
    rfl

theorem witness_chunked_checks :
    checkRegFacts witnessProg witnessRegCert = true ∧
      checkNarrowFacts witnessProg witnessNarrowCert = true :=
  ⟨witnessChunkedRegFacts.hCheck, witnessChunkedNarrowFacts.hCheck⟩

/-! ### Tactic regression and negative checks -/

/-- Chunk size that does not divide the length (7 = 3 + 3 + 1), and the `using` form. -/
theorem chunks_uneven : (List.range 7).all (fun n => n < 7) = true ∧
    [1, 2, 3, 4, 5].all (fun n => n != 0) = true :=
  ⟨by certify_block_chunks 3, by certify_block_chunks 2 using decide⟩

/-- Reach-aware variant: literal reachability vector, all seven blocks reachable. -/
theorem exMaskAux_reg_reach : checkFunc exRegFacts exMaskAux = true :=
  checkFunc_of_reach (reach := #[true, true, true, true, true, true, true]) (ur := true)
    (by decide +kernel) (by decide +kernel) (by certify_block_chunks 3)

/-- Corrupted register table: claims the unsupported 1-bit mask at `maskAux` block 6. -/
def exBadRegFacts : RegFactsCert :=
  exRegFacts.map fun e => if e.1 == ("maskAux", 6) then (e.1, [.masked 10 1]) else e

/-- Corrupted narrow table: claims `v4 = 0` on the true branch of `br v4` in `maskAux`. -/
def exBadNarrowFacts : NarrowFactsCert :=
  exNarrowFacts.map fun e =>
    if e.1 == ("maskAux", 2) then (e.1, [.reg (.eqImm 4 0), .reg (.masked 5 255)]) else e

/-- Negative check: both corrupted tables are rejected by the whole-table checkers. -/
theorem negative_corrupted_tables_rejected :
    checkRegFacts exTarget exBadRegFacts ≠ true ∧
      checkNarrowFacts exTarget exBadNarrowFacts ≠ true :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- Negative check: the chunk tactics cannot certify corrupted tables, a zero chunk size, or a
    false chunk. The first line is the positive control. -/
example : True := by
  have _ : checkFunc exRegFacts exMaskAux = true := by certify_reg_func 3
  fail_if_success (have _ : checkFunc exBadRegFacts exMaskAux = true := by certify_reg_func 3)
  fail_if_success
    (have _ : checkNarrowFuncWith exOuts exBadNarrowFacts exMaskAux = true := by
      certify_narrow_func 3)
  fail_if_success
    (have _ : checkHelperOutSummary exOuts exNarrowFacts exMaskAux 1 1 = true := by
      certify_out_summary 3)
  fail_if_success
    (have _ : (List.range 7).all (fun n => n < 6) = true := by certify_block_chunks 3)
  fail_if_success
    (have _ : (List.range 7).all (fun n => n < 7) = true := by certify_block_chunks 0)
  trivial

end LeanSVM.Compiler.LowerFactsChunksExample

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM
    (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerFactsChunksExample.")
