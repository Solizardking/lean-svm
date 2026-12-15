/-
  LeanSVM.SBPF.LongBranch
  Zero-regression sBPF v3 long-branch relaxation pass for `ja` / `jccReg` / `jccImm`
  whose signed 16-bit slot offset falls outside `[-32768, 32767]`.

  Fast path: if every branch offset is already in `[-32768, 32767]`, returns `insns` unchanged.
  Relaxation:
    1. Tiny-exit inversion: rewrites long `jcc` targeting a <=3-insn straight-line `.exit` block
       into an inverted short branch around an inline copy of that exit block.
    2. Trampoline island chaining: inserts guarded `.ja` islands (~24,000 slots per hop) for any
       remaining forward or backward out-of-range branches, iterating up to a fixed point.
-/
import LeanSVM.SBPF.ISA
import LeanSVM.Verify.Hygiene
import Std.Data.TreeMap
import Std.Data.TreeSet

set_option autoImplicit false

namespace LeanSVM.SBPF.LongBranch

open LeanSVM.SBPF

abbrev LabelPcMap := Std.TreeMap String Nat compare
abbrev LabelSet := Std.TreeSet String compare

def minInt16Offset : Int := -32768
def maxInt16Offset : Int := 32767
def islandStride : Nat := 24000
def maxIslandsPerPass : Nat := 500
def maxRelaxPasses : Nat := 128

def inInt16Range (delta : Int) : Bool :=
  minInt16Offset ≤ delta && delta ≤ maxInt16Offset

private def collectLabelPcsAux (insns : Array Insn) (i pc : Nat) (m : LabelPcMap) : LabelPcMap :=
  if h : i < insns.size then
    match insns[i] with
    | .label name => collectLabelPcsAux insns (i + 1) pc (m.insert name pc)
    | insn => collectLabelPcsAux insns (i + 1) (pc + insn.slotCount) m
  else m
termination_by insns.size - i

def collectLabelPcs (insns : Array Insn) : LabelPcMap :=
  collectLabelPcsAux insns 0 0 {}

def branchTarget? : Insn → Option String
  | .ja tgt => some tgt
  | .jccReg _ _ _ tgt => some tgt
  | .jccImm _ _ _ tgt => some tgt
  | _ => none

def rewriteBranchTarget (insn : Insn) (newTgt : String) : Insn :=
  match insn with
  | .ja _ => .ja newTgt
  | .jccReg cond dst src _ => .jccReg cond dst src newTgt
  | .jccImm cond dst imm _ => .jccImm cond dst imm newTgt
  | other => other

private def allBranchesInRangeAux (insns : Array Insn) (labelPcs : LabelPcMap) (i pc : Nat) : Bool :=
  if h : i < insns.size then
    let insn := insns[i]
    let ok :=
      match branchTarget? insn with
      | some tgt =>
        match labelPcs.get? tgt with
        | some tPc => inInt16Range ((tPc : Int) - ((pc + 1 : Nat) : Int))
        | none => true
      | none => true
    if ok then
      allBranchesInRangeAux insns labelPcs (i + 1) (pc + insn.slotCount)
    else
      false
  else true
termination_by insns.size - i

def allBranchesInRange (insns : Array Insn) : Bool :=
  allBranchesInRangeAux insns (collectLabelPcs insns) 0 0

private structure ProgIndex where
  labelPcs : LabelPcMap
  labelIdxs : LabelPcMap
  usedLabels : LabelSet
  slotOf : Array Nat
  lastNonLabelIdx? : Option Nat
  firstSafeIdx : Nat

private def referencedTarget? : Insn → Option String
  | .ja tgt => some tgt
  | .jccReg _ _ _ tgt => some tgt
  | .jccImm _ _ _ tgt => some tgt
  | .callLocal tgt => some tgt
  | _ => none

private def indexProgramGo (insns : Array Insn) (i pc : Nat) (lp li : LabelPcMap) (ul : LabelSet)
    (slots : Array Nat) (lastNL? : Option Nat) (firstSafe : Nat) : ProgIndex :=
  if h : i < insns.size then
    let slots' := slots.push pc
    let insn := insns[i]
    match insn with
    | .label name =>
      let firstSafe' := if name == "entrypoint" && pc == 0 then i + 1 else firstSafe
      indexProgramGo insns (i + 1) pc (lp.insert name pc) (li.insert name i) (ul.insert name)
        slots' lastNL? firstSafe'
    | _ =>
      let ul' := match referencedTarget? insn with
        | some tgt => ul.insert tgt
        | none => ul
      indexProgramGo insns (i + 1) (pc + insn.slotCount) lp li ul' slots' (some i) firstSafe
  else
    { labelPcs := lp
      labelIdxs := li
      usedLabels := ul
      slotOf := slots.push pc
      lastNonLabelIdx? := lastNL?
      firstSafeIdx := firstSafe }
termination_by insns.size - i

private def indexProgram (insns : Array Insn) : ProgIndex :=
  indexProgramGo insns 0 0 {} {} {} (Array.emptyWithCapacity (insns.size + 1)) none 0

private def freshLabelAux (used : LabelSet) (stem : String) (ctr fuel : Nat) :
    String × Nat × LabelSet :=
  match fuel with
  | 0 =>
    let lbl := s!"{stem}_{ctr}"
    (lbl, ctr + 1, used.insert lbl)
  | fuel' + 1 =>
    let lbl := s!"{stem}_{ctr}"
    if used.contains lbl then
      freshLabelAux used stem (ctr + 1) fuel'
    else
      (lbl, ctr + 1, used.insert lbl)

private def freshLabel (used : LabelSet) (stem : String) (ctr : Nat) :
    String × Nat × LabelSet :=
  freshLabelAux used stem ctr (used.size + 1)

def isStraightNonBranch : Insn → Bool
  | .alu64Reg _ _ _
  | .alu64Imm _ _ _
  | .alu32Reg _ _ _
  | .alu32Imm _ _ _
  | .neg64 _
  | .lddw _ _
  | .lddwRodata _ _
  | .ldx _ _ _ _
  | .stx _ _ _ _
  | .stImm _ _ _ _ => true
  | _ => false

private def extractTinyExitAux (insns : Array Insn) (idx rem : Nat) (acc : Array Insn) :
    Option (Array Insn) :=
  match rem with
  | 0 => none
  | rem' + 1 =>
    if h : idx < insns.size then
      let insn := insns[idx]
      match insn with
      | .exit => some (acc.push .exit)
      | _ =>
        if isStraightNonBranch insn then
          extractTinyExitAux insns (idx + 1) rem' (acc.push insn)
        else
          none
    else none

def extractTinyExit (insns : Array Insn) (lblIdx : Nat) : Option (Array Insn) :=
  extractTinyExitAux insns (lblIdx + 1) 3 #[]

private def tryInvertJcc (insns : Array Insn) (idx : ProgIndex) (i lastNL ctr : Nat)
    (used : LabelSet) : Option (Array Insn × Nat × LabelSet) :=
  if i ≥ lastNL then none
  else
    let insn := insns[i]!
    match insn with
    | .jccReg cond dst src tgt => do
      let tPc ← idx.labelPcs.get? tgt
      let curPc := idx.slotOf[i]!
      let delta : Int := (tPc : Int) - ((curPc + 1 : Nat) : Int)
      if inInt16Range delta then none
      let invCond ← cond.invert
      let lblIdx ← idx.labelIdxs.get? tgt
      let body ← extractTinyExit insns lblIdx
      let (skipLbl, ctr', used') := freshLabel used "__lb_skip" ctr
      let seq := #[.jccReg invCond dst src skipLbl] ++ body ++ #[.label skipLbl]
      some (seq, ctr', used')
    | .jccImm cond dst imm tgt => do
      let tPc ← idx.labelPcs.get? tgt
      let curPc := idx.slotOf[i]!
      let delta : Int := (tPc : Int) - ((curPc + 1 : Nat) : Int)
      if inInt16Range delta then none
      let invCond ← cond.invert
      let lblIdx ← idx.labelIdxs.get? tgt
      let body ← extractTinyExit insns lblIdx
      let (skipLbl, ctr', used') := freshLabel used "__lb_skip" ctr
      let seq := #[.jccImm invCond dst imm skipLbl] ++ body ++ #[.label skipLbl]
      some (seq, ctr', used')
    | _ => none

private def invertTinyExitsAux (insns : Array Insn) (idx : ProgIndex) (lastNL i ctr : Nat)
    (used : LabelSet) (changed : Bool) (out : Array Insn) :
    Array Insn × Bool × Nat × LabelSet :=
  if h : i < insns.size then
    match tryInvertJcc insns idx i lastNL ctr used with
    | some (seq, ctr', used') =>
      invertTinyExitsAux insns idx lastNL (i + 1) ctr' used' true (out ++ seq)
    | none =>
      invertTinyExitsAux insns idx lastNL (i + 1) ctr used changed (out.push insns[i])
  else
    (out, changed, ctr, used)
termination_by insns.size - i

private def invertTinyExitsPass (insns : Array Insn) (ctr : Nat) :
    Array Insn × Bool × Nat :=
  let idx := indexProgram insns
  match idx.lastNonLabelIdx? with
  | none => (insns, false, ctr)
  | some lastNL =>
    let (out, changed, ctr', _) :=
      invertTinyExitsAux insns idx lastNL 0 ctr idx.usedLabels false
        (Array.emptyWithCapacity insns.size)
    (if changed then out else insns, changed, ctr')

private def bsearchMaxLe (slots : Array Nat) (wantPc lo hi : Nat) : Nat :=
  if lo < hi then
    let mid := (lo + hi + 1) / 2
    if slots[mid]! ≤ wantPc then
      bsearchMaxLe slots wantPc mid hi
    else
      bsearchMaxLe slots wantPc lo (mid - 1)
  else lo
termination_by hi - lo

private def bsearchMinGe (slots : Array Nat) (wantPc lo hi : Nat) : Nat :=
  if lo < hi then
    let mid := (lo + hi) / 2
    if slots[mid]! ≥ wantPc then
      bsearchMinGe slots wantPc lo mid
    else
      bsearchMinGe slots wantPc (mid + 1) hi
  else lo
termination_by hi - lo

private def rewindLabels (insns : Array Insn) (minIdx k : Nat) : Nat :=
  if k > minIdx then
    match insns[k - 1]! with
    | .label _ => rewindLabels insns minIdx (k - 1)
    | _ => k
  else k
termination_by k

private def findForwardInsertIdx (insns : Array Insn) (idx : ProgIndex) (srcIdx lastNL : Nat) :
    Option Nat :=
  if srcIdx + 1 > lastNL then none
  else
    let wantPc := idx.slotOf[srcIdx]! + 1 + islandStride
    let k0 := bsearchMaxLe idx.slotOf wantPc (srcIdx + 1) lastNL
    some (rewindLabels insns (srcIdx + 1) k0)

private def findBackwardInsertIdx (idx : ProgIndex) (srcIdx : Nat) : Option Nat :=
  if srcIdx ≤ idx.firstSafeIdx then none
  else
    let srcNext := idx.slotOf[srcIdx]! + 1
    let wantPc := if srcNext > islandStride then srcNext - islandStride else 0
    some (bsearchMinGe idx.slotOf wantPc idx.firstSafeIdx (srcIdx - 1))

private abbrev PlacedMap := Std.TreeMap String (Array (Nat × String)) compare
private abbrev RewriteMap := Std.TreeMap Nat Insn compare
private abbrev InsertMap := Std.TreeMap Nat (Array Insn) compare

private def findReusableIsland (entries : Array (Nat × String)) (srcNext : Nat) (isFwd : Bool) :
    Option String :=
  entries.findSome? fun (islSlot, islLbl) =>
    let ok :=
      if isFwd then srcNext < islSlot && islSlot ≤ srcNext + islandStride
      else islSlot < srcNext && srcNext ≤ islSlot + islandStride
    if ok then some islLbl else none

private structure TrampolineState where
  rewrites : RewriteMap
  inserts : InsertMap
  placed : PlacedMap
  used : LabelSet
  ctr : Nat
  newIslands : Nat
  changed : Bool

private def trampolineScan (insns : Array Insn) (idx : ProgIndex) (lastNL i : Nat)
    (st : TrampolineState) : TrampolineState :=
  if h : i < insns.size then
    let insn := insns[i]
    let st' :=
      match branchTarget? insn with
      | none => st
      | some tgt =>
        match idx.labelPcs.get? tgt with
        | none => st
        | some tPc =>
          let srcNext := idx.slotOf[i]! + 1
          let delta : Int := (tPc : Int) - (srcNext : Int)
          if inInt16Range delta then st
          else
            let isFwd := delta > maxInt16Offset
            match findReusableIsland (st.placed.getD tgt #[]) srcNext isFwd with
            | some islLbl =>
              { st with
                rewrites := st.rewrites.insert i (rewriteBranchTarget insn islLbl)
                changed := true }
            | none =>
              if st.newIslands ≥ maxIslandsPerPass then st
              else
                let k? :=
                  if isFwd then findForwardInsertIdx insns idx i lastNL
                  else findBackwardInsertIdx idx i
                match k? with
                | none => st
                | some k =>
                  let (islLbl, c1, u1) := freshLabel st.used "__lb_isl" st.ctr
                  let (aftLbl, c2, u2) := freshLabel u1 "__lb_aft" c1
                  let blk : Array Insn := #[.ja aftLbl, .label islLbl, .ja tgt, .label aftLbl]
                  let prevIns := st.inserts.getD k #[]
                  let prevPlaced := st.placed.getD tgt #[]
                  let islSlot := idx.slotOf[k]! + 1
                  { rewrites := st.rewrites.insert i (rewriteBranchTarget insn islLbl)
                    inserts := st.inserts.insert k (prevIns ++ blk)
                    placed := st.placed.insert tgt (prevPlaced.push (islSlot, islLbl))
                    used := u2
                    ctr := c2
                    newIslands := st.newIslands + 1
                    changed := true }
    trampolineScan insns idx lastNL (i + 1) st'
  else st
termination_by insns.size - i

private def applyPlan (insns : Array Insn) (rewrites : RewriteMap) (inserts : InsertMap)
    (i : Nat) (out : Array Insn) : Array Insn :=
  if h : i < insns.size then
    let out1 :=
      match inserts.get? i with
      | some extra => out ++ extra
      | none => out
    let insn := (rewrites.get? i).getD insns[i]
    applyPlan insns rewrites inserts (i + 1) (out1.push insn)
  else out
termination_by insns.size - i

private def trampolinePass (insns : Array Insn) (ctr : Nat) : Array Insn × Bool × Nat :=
  let idx := indexProgram insns
  match idx.lastNonLabelIdx? with
  | none => (insns, false, ctr)
  | some lastNL =>
    let initSt : TrampolineState :=
      { rewrites := {}, inserts := {}, placed := {}, used := idx.usedLabels,
        ctr := ctr, newIslands := 0, changed := false }
    let st := trampolineScan insns idx lastNL 0 initSt
    if !st.changed then (insns, false, ctr)
    else
      let out := applyPlan insns st.rewrites st.inserts 0
        (Array.emptyWithCapacity (insns.size + st.newIslands * 4))
      (out, true, st.ctr)

private def relaxLoop (fuel ctr : Nat) (insns : Array Insn) : Array Insn :=
  match fuel with
  | 0 => insns
  | fuel' + 1 =>
    if allBranchesInRange insns then insns
    else
      let (afterInv, c1, ctr1) := invertTinyExitsPass insns ctr
      if allBranchesInRange afterInv then afterInv
      else
        let (afterTramp, c2, ctr2) := trampolinePass afterInv ctr1
        if !c1 && !c2 then afterTramp
        else relaxLoop fuel' ctr2 afterTramp

/-- Relax any `ja`/`jccReg`/`jccImm` branch whose offset falls outside signed `Int16`
    (`[-32768, 32767]` slots). Guaranteed identity (`= insns`) when all offsets are in range. -/
def relaxLongBranches (insns : Array Insn) : Array Insn :=
  if allBranchesInRange insns then insns
  else relaxLoop maxRelaxPasses 0 insns

/-! ### Formal Fast-Path Identity & Kernel-Checked Witnesses -/

theorem allBranchesInRange_empty : allBranchesInRange #[] = true := by
  decide +kernel

/-- **Zero-regression fast-path identity**: whenever every branch offset in `insns` fits in
    signed `Int16`, `relaxLongBranches` returns `insns` byte-for-byte unchanged. -/
theorem relaxLongBranches_eq_self_of_allInRange (insns : Array Insn)
    (h : allBranchesInRange insns = true) :
    relaxLongBranches insns = insns := by
  simp [relaxLongBranches, h]

theorem relaxLongBranches_idempotent_of_allInRange (insns : Array Insn)
    (h : allBranchesInRange (relaxLongBranches insns) = true) :
    relaxLongBranches (relaxLongBranches insns) = relaxLongBranches insns :=
  relaxLongBranches_eq_self_of_allInRange (relaxLongBranches insns) h

private def compactInRangeSample : Array Insn :=
  #[.label "entrypoint", .jccImm .eq .r1 0 "err", .alu64Imm .mov .r0 0, .exit,
    .label "err", .alu64Imm .mov .r0 1000, .exit]

theorem witness_compact_allInRange :
    allBranchesInRange compactInRangeSample = true := by
  decide +kernel

theorem witness_compact_identity :
    relaxLongBranches compactInRangeSample = compactInRangeSample :=
  relaxLongBranches_eq_self_of_allInRange compactInRangeSample witness_compact_allInRange

end LeanSVM.SBPF.LongBranch

namespace LeanSVM.SBPF

export LongBranch (allBranchesInRange relaxLongBranches relaxLongBranches_eq_self_of_allInRange)

end LeanSVM.SBPF

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM
  (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.SBPF.LongBranch.")
