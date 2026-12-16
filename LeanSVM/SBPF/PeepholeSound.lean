/-
  LeanSVM.SBPF.PeepholeSound — Verified straight-line peephole pass (`straightPairPass_sound`),
  composed multi-round optimizer `verifiedPeepholeOptimize`, universal soundness theorem
  `verifiedPeepholeOptimize_sound`, and `decide +kernel` concrete execution witnesses.
-/
import LeanSVM.SBPF.PeepholeShrink
import LeanSVM.SBPF.PeepholeBranchInv
import LeanSVM.SBPF.PeepholePairPass

set_option autoImplicit false

namespace LeanSVM.SBPF.PeepholeSound

open LeanSVM LeanSVM.SBPF
open LeanSVM.Compiler.Proofs LeanSVM.Compiler.ProgramMachine LeanSVM.Compiler.LowerObservation
open LeanSVM.SBPF.AssembleBridge LeanSVM.SBPF.PeepholeBisim LeanSVM.SBPF.PeepholeControl
open LeanSVM.SBPF.PeepholeShrink LeanSVM.SBPF.PeepholeBranchInv
open LeanSVM.SBPF.PeepholePair LeanSVM.SBPF.PeepholePairPass

/-! ### 1. Straight-Line Sequence Execution Helper -/

private theorem execInsnChecked_rodata (i : Insn) (m m' : MachState) (h : execInsnChecked i m = .ok m') :
    m'.rodataBase = m.rodataBase := by
  cases i with
  | alu64Reg op d s =>
    simp only [execInsnChecked, bind, Except.bind, pure, Except.pure] at h
    cases hE : evalAlu64Checked op (m.regs d) (m.regs s) with
    | error _ => simp [hE] at h
    | ok _ =>
      simp only [hE, Except.ok.injEq] at h
      subst h
      rfl
  | alu64Imm op d imm =>
    simp only [execInsnChecked, bind, Except.bind, pure, Except.pure] at h
    cases hE : evalAlu64Checked op (m.regs d) (signExt32 imm) with
    | error _ => simp [hE] at h
    | ok _ =>
      simp only [hE, Except.ok.injEq] at h
      subst h
      rfl
  | alu32Reg op d s =>
    simp only [execInsnChecked, bind, Except.bind, pure, Except.pure] at h
    cases hE : evalAlu32SBPFChecked op (m.regs d) (m.regs s) with
    | error _ => simp [hE] at h
    | ok _ =>
      simp only [hE, Except.ok.injEq] at h
      subst h
      rfl
  | alu32Imm op d imm =>
    simp only [execInsnChecked, bind, Except.bind, pure, Except.pure] at h
    cases hE : evalAlu32SBPFChecked op (m.regs d) (zeroExt32 imm) with
    | error _ => simp [hE] at h
    | ok _ =>
      simp only [hE, Except.ok.injEq] at h
      subst h
      rfl
  | label _ | neg64 _ | lddw _ _ | lddwRodata _ _ | ldx _ _ _ _ | stx _ _ _ _ | stImm _ _ _ _
  | ja _ | jccReg _ _ _ _ | jccImm _ _ _ _ | callLocal _ | callSyscall _ | exit =>
    simp only [execInsnChecked, Except.ok.injEq] at h
    subst h
    rfl

private theorem machineRun_straightList (arr : Array Insn) (rodata : ByteArray) :
    ∀ (out : List Insn) (t : MachineState) (m' : MachState),
      t.status = .running →
      t.pc + out.length ≤ arr.size →
      (∀ j (hj : j < out.length), ∃ hLt : t.pc + j < arr.size, arr[t.pc + j]'hLt = out[j]'hj) →
      (∀ o ∈ out, isStraightNoControl o = true) →
      execCheckedList out { regs := t.regs, mem := t.mem, rodataBase := t.rodataBase } = .ok m' →
      machineRun arr rodata out.length t =
        { t with pc := t.pc + out.length, regs := m'.regs, mem := m'.mem }
  | [], t, m', _, _, _, _, hCk => by
    cases hCk
    simp [machineRun]
  | o :: rest, t, m', hRun, hSz, hEl, hSt, hCk => by
    obtain ⟨hLt0, hArr0⟩ := hEl 0 (Nat.zero_lt_succ _)
    have hLt0' : t.pc < arr.size := by simpa using hLt0
    have hArr0' : arr[t.pc]'hLt0' = o := by simpa using hArr0
    have hO : isStraightNoControl o = true := hSt o (by simp)
    simp only [execCheckedList] at hCk
    cases h1 : execInsnChecked o { regs := t.regs, mem := t.mem, rodataBase := t.rodataBase } with
    | error _ => simp [h1] at hCk
    | ok m1 =>
      rw [h1] at hCk
      have hRo1 := execInsnChecked_rodata o _ m1 h1
      have hStep : machineStep? arr rodata t =
          some { t with pc := t.pc + 1, regs := m1.regs, mem := m1.mem } := by
        simp only [machineStep?, hRun, hLt0', ↓reduceDIte, hArr0', isStraightNoControl_stepAt arr t hO,
          applyStraight, h1]
      have hM1 : { regs := m1.regs, mem := m1.mem, rodataBase := t.rodataBase : MachState } = m1 := by
        cases m1
        exact congrArg (MachState.mk _ _) hRo1.symm
      have hRestEl : ∀ j (hj : j < rest.length),
          ∃ hLt : (t.pc + 1) + j < arr.size, arr[(t.pc + 1) + j]'hLt = rest[j]'hj := by
        intro j hj
        obtain ⟨hL, hEq⟩ := hEl (j + 1) (Nat.succ_lt_succ hj)
        refine ⟨by simpa [Nat.add_assoc, Nat.add_comm 1 j] using hL, ?_⟩
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using hEq
      have hIH := machineRun_straightList arr rodata rest
        { t with pc := t.pc + 1, regs := m1.regs, mem := m1.mem } m'
        hRun (by
          dsimp only
          simp only [List.length_cons] at hSz
          omega)
        hRestEl (fun x hx => hSt x (by simp [hx])) (by simpa [hM1] using hCk)
      rw [List.length_cons, Nat.add_comm rest.length 1, machineRun_add, machineRun, machineRun]
      simp only [hStep]
      simpa [Nat.add_assoc, Nat.add_comm 1 rest.length] using hIH

/-! ### 2. Universal `straightPairPass` Soundness -/

private def SimPair (insns : Array Insn) (s t : MachineState) : Prop :=
  t.regs = s.regs ∧ t.mem = s.mem ∧ t.host = s.host ∧ t.rodataBase = s.rodataBase ∧
  t.status = s.status ∧ (∀ fr ∈ s.frames, pairMiddle insns.toList fr.retPc = false) ∧
  t.frames = s.frames.map (fun fr => { fr with retPc := pairMapIdx insns.toList fr.retPc }) ∧
  (s.status = .running → pairMiddle insns.toList s.pc = false ∧ t.pc = pairMapIdx insns.toList s.pc)

private theorem jumpTo_pair_sim (insns : Array Insn) (s t : MachineState)
    (hReg : t.regs = s.regs) (hMem : t.mem = s.mem) (hHost : t.host = s.host)
    (hRo : t.rodataBase = s.rodataBase) (hSt : t.status = s.status)
    (hFrM : ∀ fr ∈ s.frames, pairMiddle insns.toList fr.retPc = false)
    (hFr : t.frames = s.frames.map fun fr => { fr with retPc := pairMapIdx insns.toList fr.retPc })
    (tgt : String) : SimPair insns (jumpTo insns s tgt) (jumpTo (straightPairPass insns) t tgt) := by
  simp only [jumpTo, straightPairPass, findLabelIdx, straightPairPassList_findLabel]
  cases hF : findLabelList tgt insns.toList with
  | none =>
    simp only [Option.map_none]
    exact ⟨hReg, hMem, hHost, hRo, rfl, hFrM, hFr, fun h => by cases h⟩
  | some p =>
    have hMidP := pairMiddle_false_of_findLabel insns.toList tgt p hF
    simp only [Option.map_some]
    exact ⟨hReg, hMem, hHost, hRo, hSt, hFrM, hFr, fun _ => ⟨hMidP, rfl⟩⟩

theorem straightPairPass_sound (insns : Array Insn) (hU : uniqueLabels (labelNames insns.toList) = true)
    (rodata : ByteArray) (x : Input) (y : Output) :
    MachineHalts (straightPairPass insns) rodata x y ↔ MachineHalts insns rodata x y := by
  have _ := hU
  symm
  refine bisim_halts_iff insns (straightPairPass insns) rodata (SimPair insns)
    (fun x => ⟨rfl, rfl, rfl, rfl, rfl, (fun _ h => by cases h), rfl,
      fun _ => ⟨by simp [initState, pairMiddle_zero], by simp [initState, pairMapIdx_zero]⟩⟩)
    (fun _ _ hR => ⟨hR.2.2.2.2.1, fun _ => ⟨hR.1, hR.2.1, hR.2.2.1⟩⟩) ?_ x y
  intro s t hR hRun
  rcases hR with ⟨hReg, hMem, hHost, hRo, hSt, hFrM, hFr, hPc⟩
  obtain ⟨hMidS, hTpc⟩ := hPc hRun
  have hRunT : t.status = .running := hSt.trans hRun
  by_cases hLt : s.pc < insns.size
  · have hLtL : s.pc < insns.toList.length := by simpa using hLt
    rcases straightPairPassList_step_spec insns.toList s.pc hLtL hMidS with
      ⟨hLt1, out, hRw, hLen, hOut, hMap2, hMid2⟩ | ⟨hMLt, hMEq, hMap1, hMid1⟩
    · have hLt1' : s.pc + 1 < insns.size := by simpa using hLt1
      have hRw' : straightPairRewrite insns[s.pc] (insns[s.pc + 1]'hLt1') = some out := hRw
      have hSpec := straightPairRewrite_spec hRw' { regs := s.regs, mem := s.mem, rodataBase := s.rodataBase }
      rcases hSpec with ⟨hSa, hSb, hSout, _, hErr, hOk⟩
      cases hCk1 : execInsnChecked insns[s.pc] { regs := s.regs, mem := s.mem, rodataBase := s.rodataBase } with
      | error e =>
        have hOutEq := hErr e hCk1
        subst hOutEq
        obtain ⟨hMLt, hEl0⟩ := hOut 0 (Nat.zero_lt_succ _)
        have hMLt' : t.pc < (straightPairPass insns).size := by simpa [straightPairPass, hTpc] using hMLt
        have hTEl : (straightPairPass insns)[t.pc]'hMLt' = insns[s.pc] := by simpa [straightPairPass, hTpc] using hEl0
        have hStepS : machineStep? insns rodata s = some { s with status := .trapped } := by
          simp only [machineStep?, hRun, hLt, ↓reduceDIte, isStraightNoControl_stepAt insns s hSa,
            applyStraight, hCk1]
        have hStepT : machineStep? (straightPairPass insns) rodata t = some { t with status := .trapped } := by
          simp only [machineStep?, hRunT, hMLt', ↓reduceDIte, hTEl, isStraightNoControl_stepAt _ t hSa,
            applyStraight, hReg, hMem, hRo, hCk1]
        refine ⟨1, 1, Nat.le_refl _, fun h => absurd h (by decide), ?_⟩
        simp only [machineRun, hStepS, hStepT]
        exact ⟨hReg, hMem, hHost, hRo, rfl, hFrM, hFr, fun h => by cases h⟩
      | ok m1 =>
        obtain ⟨hCk2, hCkOut⟩ := hOk m1 hCk1
        have hRo1 := execInsnChecked_rodata _ _ m1 hCk1
        have hStepS1 : machineStep? insns rodata s =
            some { s with pc := s.pc + 1, regs := m1.regs, mem := m1.mem } := by
          simp only [machineStep?, hRun, hLt, ↓reduceDIte, isStraightNoControl_stepAt insns s hSa,
            applyStraight, hCk1]
        let s1 : MachineState := { s with pc := s.pc + 1, regs := m1.regs, mem := m1.mem }
        let m2 := execInsn (insns[s.pc + 1]'hLt1') m1
        have hCk2' : execInsnChecked (insns[s.pc + 1]'hLt1')
            { regs := m1.regs, mem := m1.mem, rodataBase := s.rodataBase } = .ok m2 := by
          have hM1 : { regs := m1.regs, mem := m1.mem, rodataBase := s.rodataBase : MachState } = m1 := by
            cases m1
            exact congrArg (MachState.mk _ _) hRo1.symm
          rw [hM1]
          exact hCk2
        have hStepS2 : machineStep? insns rodata s1 =
            some { s1 with pc := s.pc + 2, regs := m2.regs, mem := m2.mem } := by
          simp only [machineStep?, s1, hRun, hLt1', ↓reduceDIte]
          rw [isStraightNoControl_stepAt insns _ hSb]
          simp only [applyStraight, hCk2']
        have hOutEl : ∀ j (hj : j < out.length),
            ∃ hLtT : t.pc + j < (straightPairPass insns).size,
              (straightPairPass insns)[t.pc + j]'hLtT = out[j]'hj := by
          intro j hj
          obtain ⟨hMLt, hElJ⟩ := hOut j hj
          refine ⟨by simpa [straightPairPass, hTpc] using hMLt, ?_⟩
          simpa [straightPairPass, hTpc] using hElJ
        have hCkOutT : execCheckedList out { regs := t.regs, mem := t.mem, rodataBase := t.rodataBase } = .ok m2 := by
          simpa [hReg, hMem, hRo] using hCkOut
        have hRunT' := machineRun_straightList (straightPairPass insns) rodata out t m2 hRunT
          (by simpa [straightPairPass, hTpc] using hLen) hOutEl hSout hCkOutT
        refine ⟨2, out.length, by omega, fun _ => ⟨hLt, by simp [machineRun, hStepS1, hStepS2, s1]⟩, ?_⟩
        rw [hRunT']
        simp only [machineRun, hStepS1, hStepS2, s1]
        exact ⟨rfl, rfl, hHost, hRo, hSt, hFrM, hFr, fun _ => ⟨hMid2, by rw [hTpc, hMap2]⟩⟩
    · have hMLt' : t.pc < (straightPairPass insns).size := by simpa [straightPairPass, hTpc] using hMLt
      have hTEl : (straightPairPass insns)[t.pc]'hMLt' = insns[s.pc] := by simpa [straightPairPass, hTpc] using hMEq
      refine ⟨1, 1, Nat.le_refl _, fun h => absurd h (by decide), ?_⟩
      simp only [machineRun, machineStep?, hRun, hRunT, hLt, hMLt', hTEl, ↓reduceDIte]
      have hSuccPc : t.pc + 1 = pairMapIdx insns.toList (s.pc + 1) := by rw [hTpc, hMap1]
      cases hI : insns[s.pc] with
      | ja tgt => exact jumpTo_pair_sim insns s t hReg hMem hHost hRo hSt hFrM hFr tgt
      | jccReg c d st tgt | jccImm c d _ tgt =>
        simp only [stepAt, hReg]
        split
        · exact jumpTo_pair_sim insns s t hReg hMem hHost hRo hSt hFrM hFr tgt
        · exact ⟨rfl, hMem, hHost, hRo, hSt, hFrM, hFr, fun _ => ⟨hMid1, hSuccPc⟩⟩
      | callLocal tgt =>
        simp only [stepAt, hFr, List.length_map]
        by_cases hDep : s.frames.length + 1 ≥ maxCallDepth
        · simp only [hDep, ↓reduceIte]
          exact ⟨hReg, hMem, hHost, hRo, rfl, hFrM, rfl, fun h => by cases h⟩
        · simp only [hDep, ↓reduceIte, straightPairPass, findLabelIdx, straightPairPassList_findLabel]
          cases hF : findLabelList tgt insns.toList with
          | none =>
            simp only [Option.map_none]
            exact ⟨hReg, hMem, hHost, hRo, rfl, hFrM, rfl, fun h => by cases h⟩
          | some p =>
            have hMidP := pairMiddle_false_of_findLabel insns.toList tgt p hF
            simp only [Option.map_some, pushFrame]
            refine ⟨by simp [hReg], hMem, hHost, hRo, hSt, ?_, by simp [hReg, hFr, hSuccPc], fun _ => ⟨hMidP, rfl⟩⟩
            intro fr hMemFr
            rcases List.mem_cons.mp hMemFr with rfl | hOld
            · exact hMid1
            · exact hFrM fr hOld
      | callSyscall sym =>
        simp only [stepAt, callSyscall, hReg, hMem, hHost]
        split
        · exact ⟨rfl, rfl, rfl, hRo, rfl, hFrM, hFr, fun h => by cases h⟩
        · exact ⟨rfl, rfl, rfl, hRo, hSt, hFrM, hFr, fun _ => ⟨hMid1, hSuccPc⟩⟩
      | exit =>
        simp only [stepAt, hFr]
        cases hSFr : s.frames with
        | nil =>
          simp only [List.map_nil]
          exact ⟨hReg, hMem, hHost, hRo, rfl, (fun _ hf => by cases hf), rfl, fun h => by cases h⟩
        | cons fr tl =>
          have hFrOk := hFrM fr (by simp [hSFr])
          have hFrTl : ∀ fr' ∈ tl, pairMiddle insns.toList fr'.retPc = false :=
            fun fr' hf => hFrM fr' (by simp [hSFr, hf])
          simp only [List.map_cons, popFrame]
          exact ⟨by simp [hReg], hMem, hHost, hRo, hSt, hFrTl, rfl, fun _ => ⟨hFrOk, rfl⟩⟩
      | label _ | alu64Reg _ _ _ | alu64Imm _ _ _ | alu32Reg _ _ _ | alu32Imm _ _ _ | neg64 _
      | lddw _ _ | lddwRodata _ _ | ldx _ _ _ _ | stx _ _ _ _ | stImm _ _ _ _ =>
        dsimp only [stepAt]
        simp only [applyStraight, hReg, hMem, hRo]
        cases hCk : execInsnChecked _ { regs := s.regs, mem := s.mem, rodataBase := s.rodataBase } with
        | error _ => exact ⟨rfl, rfl, hHost, rfl, rfl, hFrM, hFr, fun h => by cases h⟩
        | ok _ => exact ⟨rfl, rfl, hHost, rfl, rfl, hFrM, hFr, fun _ => ⟨hMid1, hSuccPc⟩⟩
  · have hTge : ¬ (t.pc < (straightPairPass insns).size) := by
      rw [hTpc, pairMapIdx_ge insns.toList s.pc (by simpa using Nat.le_of_not_lt hLt)]
      simp [straightPairPass]
    refine ⟨1, 1, Nat.le_refl _, fun h => absurd h (by decide), ?_⟩
    simp only [machineRun, machineStep?, hRun, hRunT, hLt, hTge, ↓reduceDIte]
    exact ⟨hReg, hMem, hHost, hRo, rfl, hFrM, hFr, fun h => by cases h⟩

/-! ### 3. Verified Multi-Round Peephole Optimizer & Universal `verifiedPeepholeOptimize_sound` -/

def verifiedPeepholeOptimizeRound (insns : Array Insn) : Array Insn :=
  straightPairPass (branchInvPass (fallthroughPass (shrinkPass insns)))

def verifiedPeepholeOptimize (insns : Array Insn) : Nat → Array Insn
  | 0 => insns
  | n + 1 => verifiedPeepholeOptimize (verifiedPeepholeOptimizeRound insns) n

theorem verifiedPeepholeOptimizeRound_labelNames (insns : Array Insn) :
    labelNames (verifiedPeepholeOptimizeRound insns).toList = labelNames insns.toList := by
  simp only [verifiedPeepholeOptimizeRound, straightPairPass, branchInvPass, fallthroughPass, shrinkPass,
    List.toList_toArray, straightPairPassList_labelNames, branchInvPassList_labelNames,
    fallthroughPassList_labelNames, shrinkPassList_labelNames]

theorem verifiedPeepholeOptimize_labelNames (insns : Array Insn) :
    ∀ rounds, labelNames (verifiedPeepholeOptimize insns rounds).toList = labelNames insns.toList
  | 0 => rfl
  | n + 1 => by
    simp only [verifiedPeepholeOptimize]
    rw [verifiedPeepholeOptimize_labelNames _ n, verifiedPeepholeOptimizeRound_labelNames]

/-- **THEOREM (`verifiedPeepholeOptimize_sound`)**: Universal halting equivalence for multi-round
    verified peephole optimization (`verifiedPeepholeOptimize`, composing `shrinkPass` +
    `fallthroughPass` + `branchInvPass` + `straightPairPass`) under unique labels. Note that
    default non-`--certify` compilation uses `SBPF.peepholeOptimize` in `Peephole.lean`. -/
theorem verifiedPeepholeOptimize_sound (insns : Array Insn) :
    ∀ (rounds : Nat), uniqueLabels (labelNames insns.toList) = true →
      ∀ (rodata : ByteArray) (x : Input) (y : Output),
        MachineHalts (verifiedPeepholeOptimize insns rounds) rodata x y ↔
        MachineHalts insns rodata x y
  | 0, _, _, _, _ => Iff.rfl
  | n + 1, hU, rodata, x, y => by
    have hU1 : uniqueLabels (labelNames (shrinkPass insns).toList) = true := by
      simpa [shrinkPass, shrinkPassList_labelNames] using hU
    have hU2 : uniqueLabels (labelNames (fallthroughPass (shrinkPass insns)).toList) = true := by
      simpa [fallthroughPass, fallthroughPassList_labelNames] using hU1
    have hU3 : uniqueLabels (labelNames (branchInvPass (fallthroughPass (shrinkPass insns))).toList) = true := by
      simpa [branchInvPass, branchInvPassList_labelNames] using hU2
    have hUr : uniqueLabels (labelNames (verifiedPeepholeOptimizeRound insns).toList) = true := by
      simpa [verifiedPeepholeOptimizeRound_labelNames] using hU
    have hIH := verifiedPeepholeOptimize_sound (verifiedPeepholeOptimizeRound insns) n hUr rodata x y
    have h4 := straightPairPass_sound (branchInvPass (fallthroughPass (shrinkPass insns))) hU3 rodata x y
    have h3 := branchInvPass_sound (fallthroughPass (shrinkPass insns)) hU2 rodata x y
    have h2 := fallthroughPass_sound (shrinkPass insns) hU1 rodata x y
    have h1 := shrinkPass_sound insns rodata x y
    exact hIH.trans (h4.trans (h3.trans (h2.trans h1)))

/-! ### 4. Kernel-Checked Concrete Witnesses (`decide +kernel`) -/

private def samplePeepholeProg : Array Insn :=
  #[ .label "entry"
   , .lddw .r1 42
   , .alu64Imm .add .r1 0
   , .alu64Imm .mov .r2 10
   , .alu64Imm .add .r2 3
   , .alu64Imm .add .r2 5
   , .alu64Imm .add .r2 7
   , .alu64Imm .add .r2 (-7)
   , .alu32Imm .or .r2 0
   , .alu32Reg .mov .r2 .r2
   , .jccImm .eq .r1 42 "L_ok"
   , .ja "L_fail"
   , .label "L_ok"
   , .alu64Reg .mov .r0 .r2
   , .ja "L_done"
   , .label "L_done"
   , .exit
   , .label "L_fail"
   , .alu64Imm .mov .r0 99
   , .exit ]

theorem witness_peephole_shrinks :
    (verifiedPeepholeOptimize samplePeepholeProg 2).size = 13 ∧
    samplePeepholeProg.size = 20 := by
  decide +kernel

theorem witness_peephole_exec_agrees :
    let opt := verifiedPeepholeOptimize samplePeepholeProg 2
    let inp : Input := { ptr := 0x100, initMem := fun _ => 0, initStackSp := 0x2000, hostState := {} }
    let st0 := initState inp
    let s1 := machineRun samplePeepholeProg ByteArray.empty 30 st0
    let s2 := machineRun opt ByteArray.empty 30 st0
    s1.status = .halted ∧ s2.status = .halted ∧ s1.regs .r0 = 18 ∧ s2.regs .r0 = 18 := by
  decide +kernel

private def callLocalExitFusionProg : Array Insn :=
  #[ .label "entrypoint"
   , .alu64Imm .mov .r2 0
   , .callLocal "callee"
   , .alu64Reg .mov .r0 .r2
   , .exit
   , .label "callee"
   , .alu64Imm .mov .r2 7
   , .alu64Reg .mov .r0 .r2
   , .exit ]

/-- Regression witness for `callLocal` + non-`r0` write before `.exit`: original,
    production `SBPF.peepholeOptimize`, and `verifiedPeepholeOptimize` all halt with `r0 = 7`. -/
theorem witness_callLocal_exit_fusion_fixed :
    let optProd := SBPF.peepholeOptimize callLocalExitFusionProg
    let optVer := verifiedPeepholeOptimize callLocalExitFusionProg 2
    let inp : Input := { ptr := 0x100, initMem := fun _ => 0, initStackSp := 0x2000, hostState := {} }
    let st0 := initState inp
    let sOrig := machineRun callLocalExitFusionProg ByteArray.empty 20 st0
    let sProd := machineRun optProd ByteArray.empty 20 st0
    let sVer := machineRun optVer ByteArray.empty 20 st0
    uniqueLabels (labelNames callLocalExitFusionProg.toList) = true ∧
    sOrig.status = .halted ∧ sOrig.regs .r0 = 7 ∧
    sProd.status = .halted ∧ sProd.regs .r0 = 7 ∧
    sVer.status = .halted ∧ sVer.regs .r0 = 7 := by
  decide +kernel

end LeanSVM.SBPF.PeepholeSound

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM
  (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.SBPF.PeepholeSound.")
