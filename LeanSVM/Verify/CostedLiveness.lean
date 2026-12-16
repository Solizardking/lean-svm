/-
  LeanSVM.Verify.CostedLiveness
  Costed CU operational semantics (`SOLANA_MAX_TX_CU := 1_400_000`, `CostedHalts`) over
  `LeanSVM.SBPF.V3Machine`, Costed Liveness Lifter (`costed_halts_of_raw_bounded`,
  `costed_halts_of_assembled`), zero-trap guarantee (`costed_halts_no_fault`), determinism,
  and a `decide +kernel` witness proving a real assembled `.text` exit program halts within
  `SOLANA_MAX_TX_CU`.
-/
import LeanSVM.SBPF.V3Machine
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace LeanSVM.Verify.CostedLiveness

open LeanSVM LeanSVM.SBPF LeanSVM.SBPF.RawBytes LeanSVM.SBPF.RawDecoder LeanSVM.SBPF.AssembleBridge
open LeanSVM.SBPF.AssembleSound LeanSVM.SBPF.V3Decode LeanSVM.SBPF.RequisiteVerifier LeanSVM.SBPF.V3Machine
open LeanSVM.Compiler.Proofs LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.ProgramRefinement
open LeanSVM.Compiler.ProgramMachine LeanSVM.Compiler.LowerObservation

/-! ### 1. Solana Compute-Unit Budget & Costed Halting Semantics -/

/-- Canonical Solana transaction compute-unit cap (`1,400,000` CUs). -/
abbrev SOLANA_MAX_TX_CU : Nat := 1_400_000

/-- Construct the initial `V3MachineState` for input `x` with CU budget `budget`, code base
    `textBase`, and region map `regions`. Matches `initState x` on all core machine fields. -/
def initV3State (textBase : UInt64) (regions : List MemoryRegion)
    (budget : Nat) (x : Input) : V3MachineState :=
  let s0 := initState x
  { pc := s0.pc, cuRemaining := budget, regs := s0.regs, mem := s0.mem, host := s0.host,
    frames := s0.frames, rodataBase := s0.rodataBase, textBase := textBase,
    regions := regions, status := .running }
theorem initV3State_toMachineState (textBase : UInt64) (regions : List MemoryRegion)
    (budget : Nat) (x : Input) :
    (initV3State textBase regions budget x).toMachineState = initState x := rfl
/-- Initial V3 machine relation tying `x` and `rodata` to `vs0`. -/
def V3InputRel (rodata : ByteArray) (regions : List MemoryRegion) (textBase : UInt64)
    (budget : Nat) (x : Input) (vs0 : V3MachineState) : Prop :=
  MachineInputRel rodata x vs0.toMachineState ∧ vs0.status = .running ∧
  vs0.cuRemaining = budget ∧ vs0.textBase = textBase ∧ vs0.regions = regions
theorem v3InputRel_eq_initV3State {rodata : ByteArray} {regions : List MemoryRegion}
    {textBase : UInt64} {budget : Nat} {x : Input} {vs0 : V3MachineState}
    (h : V3InputRel rodata regions textBase budget x vs0) :
    vs0 = initV3State textBase regions budget x := by
  rcases h with ⟨⟨hTo, _⟩, hSt, hCu, hTxt, hReg⟩
  cases vs0
  simp only [V3MachineState.toMachineState] at hTo
  have hPc := congrArg MachineState.pc hTo
  have hRegs := congrArg MachineState.regs hTo
  have hMem := congrArg MachineState.mem hTo
  have hHost := congrArg MachineState.host hTo
  have hFr := congrArg MachineState.frames hTo
  have hRo := congrArg MachineState.rodataBase hTo
  subst hSt hCu hTxt hReg
  simp only [initV3State, initState] at hPc hRegs hMem hHost hFr hRo ⊢
  subst hPc hRegs hMem hHost hFr hRo
  rfl
/-- Halted V3 output relation recording exact `cuUsed ≤ budget` with zero faults. -/
def V3CostedOutputRel (budget : Nat) (vsN : V3MachineState) (y : Output) (cuUsed : Nat) : Prop :=
  vsN.status = .halted ∧ MachineOutputRel vsN.toMachineState y ∧
  cuUsed = budget - vsN.cuRemaining ∧ cuUsed ≤ budget ∧ vsN.cuRemaining ≤ budget

/-- **Costed Halting (`CostedHalts`)**: executing `bytes` on `V3Machine` starting from `x` with
    budget `budget` halts in `k ≤ budget` steps producing `y` and `cuUsed ≤ budget` without
    exceeding CUs or faulting on memory accesses. -/
def CostedHalts (bytes rodata : ByteArray) (regions : List MemoryRegion) (textBase : UInt64)
    (budget : Nat) (x : Input) (y : Output) : Prop :=
  ∃ vs0 vsN cuUsed,
    V3InputRel rodata regions textBase budget x vs0 ∧
    (∃ k, k ≤ budget ∧ v3MachineRun bytes k vs0 = vsN) ∧
    V3CostedOutputRel budget vsN y cuUsed

/-- Costed halting within the global Solana cap `SOLANA_MAX_TX_CU` (`1,400,000`). -/
def CostedHaltsWithinMaxCu (bytes rodata : ByteArray) (regions : List MemoryRegion)
    (textBase : UInt64) (budget : Nat) (x : Input) (y : Output) : Prop :=
  budget ≤ SOLANA_MAX_TX_CU ∧ CostedHalts bytes rodata regions textBase budget x y

/-! ### 2. CU Meter Monotonicity, Step Stability & Determinism -/

theorem v3StepAt_cu (bytes : ByteArray) (vs : V3MachineState) (insn : V3Insn) (adv : Nat) :
    (v3StepAt bytes vs insn adv).cuRemaining = vs.cuRemaining := by
  have hJump : ∀ t, (v3Jump vs adv t).cuRemaining = vs.cuRemaining := fun t => by
    simp only [v3Jump]
    cases decodeDelta16 t >>= fun off => addSlotDelta vs.pc adv off.toInt with
    | none => rfl | some _ => rfl
  cases insn with
  | jmp32Reg _ _ _ t | jmp32Imm _ _ _ t =>
    simp only [v3StepAt]
    split
    · exact hJump t
    · rfl
  | endian _ _ _ | neg32 _ => rfl
  | callReg _ =>
    simp only [v3StepAt]
    split
    · rfl
    · split
      · rfl
      · rfl
  | core c =>
    cases c with
    | ja t => exact hJump t
    | jccReg _ _ _ t | jccImm _ _ _ t =>
      simp only [v3StepAt, v3StepCore]
      split
      · exact hJump t
      · rfl
    | callLocal t =>
      simp only [v3StepAt, v3StepCore]
      split
      · rfl
      · cases decodeDelta32 t >>= fun dlt => addSlotDelta vs.pc adv dlt.toInt with
        | none => rfl | some _ => rfl
    | callSyscall sym =>
      simp only [v3StepAt, v3StepCore, v3CallSyscall]
      cases solanaSyscallSem.call sym _ vs.mem vs.host with | none => rfl | some _ => rfl
    | exit =>
      simp only [v3StepAt, v3StepCore]
      cases vs.frames with | nil => rfl | cons _ _ => rfl
    | ldx _ _ _ _ | stx _ _ _ _ | stImm _ _ _ _ =>
      simp only [v3StepAt, v3StepCore, v3ApplyCoreStraight]
      split
      · rfl
      · rfl
    | label _ | alu64Reg _ _ _ | alu64Imm _ _ _ | alu32Reg _ _ _ | alu32Imm _ _ _
    | neg64 _ | lddw _ _ | lddwRodata _ _ =>
      simp only [v3StepAt, v3StepCore, v3ApplyCoreStraight]
      cases execInsnChecked _ _ with
      | error e =>
        cases e
        exact rfl
      | ok _ => rfl

theorem v3MachineStep?_cu_bounds {bytes : ByteArray} {vs vs' : V3MachineState}
    (hStep : v3MachineStep? bytes vs = some vs') :
    vs.cuRemaining - 1 ≤ vs'.cuRemaining ∧ vs'.cuRemaining ≤ vs.cuRemaining := by
  unfold v3MachineStep? at hStep
  cases hSt : vs.status with
  | halted | fault _ => simp [hSt] at hStep
  | running =>
    simp only [hSt] at hStep
    by_cases hZero : (vs.cuRemaining == 0) = true
    · simp only [hZero, ↓reduceIte, Option.some.injEq] at hStep
      subst hStep
      exact ⟨Nat.sub_le _ _, Nat.le_refl _⟩
    · have hFalse : (vs.cuRemaining == 0) = false := Bool.eq_false_iff.mpr hZero
      simp only [hFalse, Bool.false_eq_true, ↓reduceIte] at hStep
      cases hDec : decodeV3InsnAt bytes vs.pc with
      | error err =>
        simp only [hDec, Option.some.injEq] at hStep
        subst hStep
        exact ⟨Nat.le_refl _, Nat.sub_le _ _⟩
      | ok p =>
        rcases p with ⟨insn, adv⟩
        simp only [hDec, Option.some.injEq] at hStep
        subst hStep
        rw [v3StepAt_cu]
        exact ⟨Nat.le_refl _, Nat.sub_le _ _⟩

theorem v3MachineRun_cu_bounds (bytes : ByteArray) (k : Nat) (vs : V3MachineState) :
    vs.cuRemaining - k ≤ (v3MachineRun bytes k vs).cuRemaining ∧
    (v3MachineRun bytes k vs).cuRemaining ≤ vs.cuRemaining := by
  induction k with
  | zero => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | succ k ih =>
    rw [v3MachineRun]
    cases hStep : v3MachineStep? bytes (v3MachineRun bytes k vs) with
    | none =>
      dsimp only
      have h1 := ih.1
      have h2 := ih.2
      omega
    | some vs' =>
      dsimp only
      have hB := v3MachineStep?_cu_bounds hStep
      have h1 := ih.1
      have h2 := ih.2
      omega

theorem v3MachineStep?_not_running (bytes : ByteArray) (vs : V3MachineState)
    (h : vs.status ≠ .running) : v3MachineStep? bytes vs = none := by
  cases hs : vs.status with
  | running => exact absurd hs h
  | halted | fault _ => simp [v3MachineStep?, hs]

theorem v3MachineRun_status_stable (bytes : ByteArray) (vs : V3MachineState) (n k : Nat)
    (h : (v3MachineRun bytes n vs).status ≠ .running) :
    v3MachineRun bytes (n + k) vs = v3MachineRun bytes n vs := by
  induction k with
  | zero => rfl | succ k ih => rw [Nat.add_succ, v3MachineRun, v3MachineStep?_not_running bytes _ (ih ▸ h), ih]
theorem v3MachineRun_add (bytes : ByteArray) (n k : Nat) (vs : V3MachineState) :
    v3MachineRun bytes (n + k) vs = v3MachineRun bytes k (v3MachineRun bytes n vs) := by
  induction k with | zero => rfl | succ k ih => rw [Nat.add_succ, v3MachineRun, v3MachineRun, ih]

/-- **THEOREM (`costed_halts_no_fault`)**: Any `CostedHalts` execution terminates cleanly in
    `.halted` with zero faults (no `.exceededMaxInstructions`, no `.accessViolation`) and
    `cuUsed ≤ budget`. -/
theorem costed_halts_no_fault {bytes rodata : ByteArray} {regions : List MemoryRegion}
    {textBase : UInt64} {budget : Nat} {x : Input} {y : Output}
    (h : CostedHalts bytes rodata regions textBase budget x y) :
    ∃ vs0 vsN cuUsed,
      V3InputRel rodata regions textBase budget x vs0 ∧
      (∃ k, k ≤ budget ∧ v3MachineRun bytes k vs0 = vsN) ∧
      vsN.status = .halted ∧
      (∀ f : V3Fault, vsN.status ≠ .fault f) ∧
      cuUsed = budget - vsN.cuRemaining ∧
      cuUsed ≤ budget := by
  rcases h with ⟨vs0, vsN, cuUsed, hIn, hk, hSt, _, hCuEq, hLe, _⟩
  refine ⟨vs0, vsN, cuUsed, hIn, hk, hSt, fun f hEq => ?_, hCuEq, hLe⟩
  rw [hSt] at hEq
  cases hEq

/-- **THEOREM (`costed_halts_deterministic`)**: `CostedHalts` uniquely determines `y`. -/
theorem costed_halts_deterministic {bytes rodata : ByteArray} {regions : List MemoryRegion}
    {textBase : UInt64} {budget₁ budget₂ : Nat} {x : Input} {y₁ y₂ : Output}
    (hB : budget₁ = budget₂)
    (h₁ : CostedHalts bytes rodata regions textBase budget₁ x y₁)
    (h₂ : CostedHalts bytes rodata regions textBase budget₂ x y₂) :
    y₁ = y₂ := by
  subst hB
  rcases h₁ with ⟨vs1, vsN1, _, hIn1, ⟨k1, _, hR1⟩, hSt1, ⟨_, hRet1, hMem1, hHost1⟩, _⟩
  rcases h₂ with ⟨vs2, vsN2, _, hIn2, ⟨k2, _, hR2⟩, hSt2, ⟨_, hRet2, hMem2, hHost2⟩, _⟩
  have hv1 := v3InputRel_eq_initV3State hIn1
  have hv2 := v3InputRel_eq_initV3State hIn2
  subst hv1 hv2
  have hSame : vsN1 = vsN2 := by
    by_cases hle : k1 ≤ k2
    · have hS := v3MachineRun_status_stable bytes (initV3State textBase regions budget₁ x) k1
        (k2 - k1) (fun h => by
          rw [hR1, hSt1] at h
          cases h)
      rw [Nat.add_sub_of_le hle, hR2] at hS
      exact hR1.symm.trans hS.symm
    · have hge : k2 ≤ k1 := Nat.le_of_not_ge hle
      have hS := v3MachineRun_status_stable bytes (initV3State textBase regions budget₁ x) k2
        (k1 - k2) (fun h => by
          rw [hR2, hSt2] at h
          cases h)
      rw [Nat.add_sub_of_le hge, hR1] at hS
      exact hS.trans hR2
  subst hSame
  cases y₁
  cases y₂
  simp only [Output.mk.injEq]
  exact ⟨hRet1.trans hRet2.symm, hMem1.trans hMem2.symm, hHost1.trans hHost2.symm⟩

/-! ### 3. Costed Liveness Lifter (`costed_halts_of_raw_bounded` & `assemble_sound` Bridge) -/

/-- **THEOREM (`costed_halts_of_raw_bounded`)**: Universal Costed Liveness Lifter from
    `RawSbpfMachine` to `V3Machine`.
    If a raw sBPF program halts in `k ≤ budget ≤ SOLANA_MAX_TX_CU` steps with output `y` and every
    executed step is in-bounds of valid `regions` (`v3CoreStepSafe`), then `V3Machine` halts within
    `SOLANA_MAX_TX_CU` with identical output `y`, zero CU/memory traps, and `cuUsed ≤ k`. -/
theorem costed_halts_of_raw_bounded (bytes rodata : ByteArray) (regions : List MemoryRegion)
    (textBase : UInt64) (budget k : Nat) (x : Input) (y : Output)
    (hMax : budget ≤ SOLANA_MAX_TX_CU) (hk : k ≤ budget)
    (hRo : RodataMirror x.initMem x.rodataBase rodata)
    (hRaw : MachineOutputRel (rawMachineRun bytes rodata k (initState x)) y)
    (hSafe : ∀ j, j < k → v3CoreStepSafe bytes
      (v3MachineRun bytes j (initV3State textBase regions budget x))) :
    CostedHaltsWithinMaxCu bytes rodata regions textBase budget x y ∧
    (v3MachineRun bytes k (initV3State textBase regions budget x)).status = .halted ∧
    budget - (v3MachineRun bytes k (initV3State textBase regions budget x)).cuRemaining ≤ k ∧
    budget - (v3MachineRun bytes k (initV3State textBase regions budget x)).cuRemaining ≤
      SOLANA_MAX_TX_CU := by
  let vs0 := initV3State textBase regions budget x
  let vsN := v3MachineRun bytes k vs0
  have hAg : vsN.toMachineState = rawMachineRun bytes rodata k (initState x) :=
    v3_agrees_with_raw bytes rodata k vs0 hk hSafe
  have hStN : vsN.status = .halted := by
    have hToSt : vsN.toMachineState.status = .halted := by
      rw [hAg]
      exact hRaw.1
    cases hS : vsN.status with
    | halted => rfl
    | running =>
      simp [V3MachineState.toMachineState, hS, V3Status.toStatus] at hToSt
    | fault _ =>
      simp [V3MachineState.toMachineState, hS, V3Status.toStatus] at hToSt
  have hOutV3 : MachineOutputRel vsN.toMachineState y := by
    rw [hAg]
    exact hRaw
  have hCuB := v3MachineRun_cu_bounds bytes k vs0
  change budget - k ≤ vsN.cuRemaining ∧ vsN.cuRemaining ≤ budget at hCuB
  have hCuUsedLeK : budget - vsN.cuRemaining ≤ k := by omega
  have hCuUsedLeBud : budget - vsN.cuRemaining ≤ budget := Nat.le_trans hCuUsedLeK hk
  have hCuUsedLeMax : budget - vsN.cuRemaining ≤ SOLANA_MAX_TX_CU :=
    Nat.le_trans hCuUsedLeBud hMax
  have hIn : V3InputRel rodata regions textBase budget x vs0 :=
    ⟨⟨rfl, hRo⟩, rfl, rfl, rfl, rfl⟩
  have hHalts : CostedHalts bytes rodata regions textBase budget x y :=
    ⟨vs0, vsN, budget - vsN.cuRemaining, hIn, ⟨k, hk, rfl⟩,
     ⟨hStN, hOutV3, rfl, hCuUsedLeBud, hCuB.2⟩⟩
  exact ⟨⟨hMax, hHalts⟩, hStN, hCuUsedLeK, hCuUsedLeMax⟩

/-- Composes `assemble_sound` + `costed_halts_of_raw_bounded`: any assembled program whose
    raw execution halts safely within `k ≤ budget ≤ SOLANA_MAX_TX_CU` yields `CostedHaltsWithinMaxCu`
    on the assembled `.text` bytecode (and matches `ProgramMachine.MachineHalts`). -/
theorem costed_halts_of_assembled (insns : Array SBPF.Insn) (roBase : UInt64) (roSz : Nat)
    (asm : SBPF.AssembledText) (hAsm : SBPF.assemble insns roBase roSz = .ok asm)
    (hUniq : AssembleBridge.uniqueLabels (AssembleBridge.labelNames insns.toList) = true)
    (hRegs : insns.toList.all insnRegsFit4 = true)
    (hCall32 : callOffsetsFitInt32 (collectLabelsFrom insns.toList [] 0).1 insns.toList 0 = true)
    (hSys : noSyscallCollision insns = true)
    (rodata : ByteArray) (regions : List MemoryRegion) (textBase : UInt64)
    (budget k : Nat) (x : Input) (y : Output)
    (hRoBase : x.rodataBase = roBase)
    (hMax : budget ≤ SOLANA_MAX_TX_CU) (hk : k ≤ budget)
    (hRo : RodataMirror x.initMem x.rodataBase rodata)
    (hRaw : MachineOutputRel (rawMachineRun asm.bytes rodata k (initState x)) y)
    (hSafe : ∀ j, j < k → v3CoreStepSafe asm.bytes
      (v3MachineRun asm.bytes j (initV3State textBase regions budget x))) :
    CostedHaltsWithinMaxCu asm.bytes rodata regions textBase budget x y ∧
    MachineHalts insns rodata x y := by
  have hCosted := (costed_halts_of_raw_bounded asm.bytes rodata regions textBase budget k x y
    hMax hk hRo hRaw hSafe).1
  have hRawHalts : RawMachineHalts asm.bytes rodata x y :=
    ⟨initState x, rawMachineRun asm.bytes rodata k (initState x), ⟨rfl, hRo⟩, ⟨k, rfl⟩, hRaw⟩
  have hProgHalts : MachineHalts insns rodata x y :=
    (assemble_sound insns roBase roSz asm hAsm hUniq hRegs hCall32 hSys rodata x y hRoBase).mpr
      hRawHalts
  exact ⟨hCosted, hProgHalts⟩

/-! ### 4. Kernel-Checked Concrete Witness (`decide +kernel`) -/

private def costedExitInsns : Array SBPF.Insn :=
  #[.alu64Imm .mov .r0 42, .exit]

theorem witness_assembled_exit_costed_decide :
    let inp : Input := { ptr := 0x100, initMem := fun _ => 0, initStackSp := 0x2000, hostState := {} }
    let regs := defaultRegions 0x8 0 0x1000 0x2000 0x300000000 4096 0x100 64
    (match SBPF.assemble costedExitInsns 0 0 with
    | .ok asm =>
      let vs0 := initV3State 0 regs SOLANA_MAX_TX_CU inp
      let sEnd := v3MachineRun asm.bytes 2 vs0
      let cuUsed := SOLANA_MAX_TX_CU - sEnd.cuRemaining
      (match verifyProgram asm.bytes with | .ok () => true | .error _ => false) &&
      (sEnd.status == .halted) &&
      (sEnd.regs .r0 == 42) &&
      (cuUsed == 2) &&
      decide (cuUsed ≤ SOLANA_MAX_TX_CU)
    | .error _ => false) = true := by
  decide +kernel

theorem witness_assembled_exit_costed_halts :
    ∃ asm : SBPF.AssembledText,
      SBPF.assemble costedExitInsns 0 0 = .ok asm ∧
      verifyProgram asm.bytes = .ok () ∧
      let inp : Input := { ptr := 0x100, initMem := fun _ => 0, initStackSp := 0x2000, hostState := {} }
      let regs := defaultRegions 0x8 0 0x1000 0x2000 0x300000000 4096 0x100 64
      let sEnd := v3MachineRun asm.bytes 2 (initV3State 0 regs SOLANA_MAX_TX_CU inp)
      CostedHaltsWithinMaxCu asm.bytes ByteArray.empty regs 0 SOLANA_MAX_TX_CU inp
        { retCode := 42, finalMem := inp.initMem, finalHost := inp.hostState } ∧
      MachineHalts costedExitInsns ByteArray.empty inp
        { retCode := 42, finalMem := inp.initMem, finalHost := inp.hostState } ∧
      SOLANA_MAX_TX_CU - sEnd.cuRemaining = 2 := by
  let b0 := rawWordBytes (alu64ImmOpc .mov) 0 0 0 42
  let b1 := rawWordBytes 0x95 0 0 0 0
  let expected := b0 ++ b1
  let asm : SBPF.AssembledText := { bytes := expected, insnCount := 2 }
  have hOk : SBPF.assemble costedExitInsns 0 0 = .ok asm := by
    have hEq : (match SBPF.assemble costedExitInsns 0 0 with
      | .ok a => a.bytes == expected && a.insnCount == 2 | .error _ => false) = true := by
      decide +kernel
    cases hA : SBPF.assemble costedExitInsns 0 0 with
    | error e => simp [hA] at hEq
    | ok a =>
      rw [hA] at hEq
      simp only [Bool.and_eq_true, beq_iff_eq] at hEq
      rcases a with ⟨bs, cnt⟩
      rcases hEq with ⟨rfl, rfl⟩
      rfl
  have hChecks : verifyProgram expected = .ok () ∧
      uniqueLabels (labelNames costedExitInsns.toList) = true ∧
      costedExitInsns.toList.all insnRegsFit4 = true ∧
      callOffsetsFitInt32 (collectLabelsFrom costedExitInsns.toList [] 0).1
        costedExitInsns.toList 0 = true ∧
      noSyscallCollision costedExitInsns = true := by
    decide +kernel
  rcases hChecks with ⟨hVer, hUniq, hRegs, hCall32, hSys⟩
  have hD0 : decodeInsnAt expected 0 = some (.alu64Imm .mov .r0 42, 1) := by
    have hEqPre : ByteArray.empty ++ b0 ++ b1 = expected := by
      simp [expected, b0, b1, ByteArray.empty_append]
    obtain ⟨dec, hExp, hDec⟩ := encodeInsn_decodeInsn_roundtrip [] 0 0 0 (.alu64Imm .mov .r0 42)
      b0 ByteArray.empty b1 (fun n h => by cases h) (by decide) rfl rfl
    cases hExp
    simpa [hEqPre, Insn.slotCount] using hDec
  have hD1 : decodeInsnAt expected 1 = some (.exit, 1) := by
    have hEqPre : b0 ++ b1 ++ ByteArray.empty = expected := by
      simp [expected, b0, b1, ByteArray.append_empty]
    obtain ⟨dec, hExp, hDec⟩ := encodeInsn_decodeInsn_roundtrip [] 0 0 1 .exit
      b1 b0 ByteArray.empty (fun n h => by cases h) (by decide) (by decide) rfl
    cases hExp
    simpa [hEqPre, Insn.slotCount] using hDec
  let inp : Input := { ptr := 0x100, initMem := fun _ => 0, initStackSp := 0x2000, hostState := {} }
  let regs := defaultRegions 0x8 0 0x1000 0x2000 0x300000000 4096 0x100 64
  let vs0 := initV3State 0 regs SOLANA_MAX_TX_CU inp
  have hD0V := decodeV3InsnAt_extends_raw expected 0 (.alu64Imm .mov .r0 42) 1 hD0
  have hD1V := decodeV3InsnAt_extends_raw expected 1 .exit 1 hD1
  let regs42 : Reg → UInt64 := fun r => if r == .r0 then 42 else vs0.regs r
  have hV1 : v3MachineRun expected 1 vs0 =
      ⟨1, SOLANA_MAX_TX_CU - 1, regs42, vs0.mem, vs0.host, vs0.frames,
       vs0.rodataBase, vs0.textBase, vs0.regions, .running⟩ := by
    rw [v3MachineRun]
    simp only [v3MachineRun, v3MachineStep?, vs0, initV3State, initState, hD0V, v3StepAt, v3StepCore,
      v3ApplyCoreStraight, regs42, Reg.r0]
    rfl
  have hStep1Cu : (v3MachineRun expected 2 vs0).cuRemaining = SOLANA_MAX_TX_CU - 2 := by
    rw [v3MachineRun, hV1]
    simp [v3MachineStep?, hD1V, v3StepAt, v3StepCore, vs0, initV3State, initState]
    rfl
  have hR1 : rawMachineRun expected ByteArray.empty 1 (initState inp) =
      ⟨1, regs42, (initState inp).mem, (initState inp).host, (initState inp).frames,
       (initState inp).rodataBase, .running⟩ := by
    rw [rawMachineRun]
    simp only [rawMachineRun, rawMachineStep?, initState, hD0, rawStepAt, rawApplyStraight,
      regs42, vs0, initV3State, Reg.r0]
    rfl
  have hOutRaw : MachineOutputRel (rawMachineRun expected ByteArray.empty 2 (initState inp))
      { retCode := 42, finalMem := inp.initMem, finalHost := inp.hostState } := by
    rw [rawMachineRun, hR1]
    simp [MachineOutputRel, rawMachineStep?, hD1, rawStepAt, initState, regs42, vs0, initV3State]
  have hRo : RodataMirror inp.initMem inp.rodataBase ByteArray.empty :=
    fun _ hi => False.elim (Nat.not_lt_zero _ hi)
  have hSafe : ∀ j, j < 2 → v3CoreStepSafe expected (v3MachineRun expected j vs0) := fun j hj _ => by
    have hj01 : j = 0 ∨ j = 1 := by omega
    rcases hj01 with rfl | rfl
    · exact ⟨.alu64Imm .mov .r0 42, 1, hD0, rfl⟩
    · rw [hV1]
      exact ⟨.exit, 1, hD1, rfl⟩
  obtain ⟨hCosted, hProg⟩ := costed_halts_of_assembled costedExitInsns 0 0 asm hOk hUniq hRegs
    hCall32 hSys ByteArray.empty regs 0 SOLANA_MAX_TX_CU 2 inp
    { retCode := 42, finalMem := inp.initMem, finalHost := inp.hostState }
    rfl (Nat.le_refl _) (by decide) hRo hOutRaw hSafe
  exact ⟨asm, hOk, hVer, hCosted, hProg, by
    rw [hStep1Cu]
    decide⟩

end LeanSVM.Verify.CostedLiveness

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM
  (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CostedLiveness.")
