/-
  LeanSVM.SBPF.V3Machine
  Complete sBPF v3 VM operational semantics with:
  - Region-bounded memory fault model (`MemoryRegion`, `AccessDir`, `V3Fault.accessViolation`)
  - Independent compute-unit meter (`cuRemaining`, `V3Fault.exceededMaxInstructions`)
  - Full execution for all `V3Insn` extensions (`JMP32`, `LE`/`BE`, `NEG32`, `CALL_REG`)
  - Universal single-step & multi-step agreement with `RawSbpfMachine` (`v3_agrees_with_raw`)
  - `decide +kernel` witnesses incl. real `emitElf` + `verifyProgram` + `v3MachineRun`.
-/
import LeanSVM.SBPF.RequisiteVerifier
import LeanSVM.SBPF.AssembleSound

set_option autoImplicit false

namespace LeanSVM.SBPF.V3Machine

open LeanSVM LeanSVM.SBPF LeanSVM.SBPF.RawBytes LeanSVM.SBPF.RawDecoder LeanSVM.SBPF.AssembleSound
open LeanSVM.SBPF.V3Decode LeanSVM.SBPF.RequisiteVerifier LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.ProgramMachine LeanSVM.Compiler.LowerObservation

/-! ### 1. Memory Regions, Fault Model, and Compute-Unit Meter -/

inductive AccessDir where | load | store deriving DecidableEq, Repr
inductive V3Fault where
  | accessViolation (dir : AccessDir) (addr : UInt64) (size : Nat)
  | exceededMaxInstructions | divideByZero | callDepthExceeded
  | callOutsideTextSegment (addr : UInt64) | invalidJumpTarget
  | unknownSyscall (sym : String) | decodeError (err : VerifyError)
  deriving DecidableEq, Repr
inductive V3Status where | running | halted | fault (f : V3Fault) deriving DecidableEq, Repr
structure MemoryRegion where (base : UInt64) (len : Nat) (writable : Bool) deriving DecidableEq, Repr

def memSizeBytes : MemSize → Nat
  | .b1 => 1 | .b2 => 2 | .b4 => 4 | .b8 => 8
def MemoryRegion.contains (r : MemoryRegion) (dir : AccessDir) (addr : UInt64) (size : Nat) : Bool :=
  addr.toNat ≥ r.base.toNat && addr.toNat + size ≤ r.base.toNat + r.len &&
  addr.toNat + size < 18446744073709551616 && (match dir with | .load => true | .store => r.writable)
def checkMemoryAccess (regions : List MemoryRegion) (dir : AccessDir)
    (addr : UInt64) (size : Nat) : Bool :=
  regions.any (fun r => r.contains dir addr size)
def defaultRegions (roBase : UInt64) (roLen : Nat) (stackBase : UInt64) (stackLen : Nat)
    (heapBase : UInt64) (heapLen : Nat) (inputBase : UInt64) (inputLen : Nat) : List MemoryRegion :=
  [⟨roBase, roLen, false⟩, ⟨stackBase, stackLen, true⟩, ⟨heapBase, heapLen, true⟩, ⟨inputBase, inputLen, true⟩]

structure V3MachineState where
  (pc cuRemaining : Nat) (regs : Reg → UInt64) (mem : Mem) (host : Host)
  (frames : List CallFrame) (rodataBase textBase : UInt64)
  (regions : List MemoryRegion) (status : V3Status)

def V3Status.toStatus : V3Status → Status
  | .running => .running | .halted => .halted | .fault _ => .trapped
def V3MachineState.toMachineState (vs : V3MachineState) : MachineState :=
  { pc := vs.pc, regs := vs.regs, mem := vs.mem, host := vs.host,
    frames := vs.frames, rodataBase := vs.rodataBase, status := vs.status.toStatus }
/-! ### 2. Full sBPF V3 Operational Semantics -/
def evalJmpCond32 (c : JmpCond) (a b : UInt32) : Bool :=
  match c with
  | .eq  => a == b | .ne  => a != b | .gt  => a > b | .ge  => a >= b
  | .lt  => a < b  | .le  => a <= b | .sgt => a.toInt32 > b.toInt32
  | .sge => a.toInt32 >= b.toInt32 | .slt => a.toInt32 < b.toInt32
  | .sle => a.toInt32 <= b.toInt32 | .set => (a &&& b) != 0

def bswap16 (v : UInt16) : UInt16 := ((v &&& 0xFF) <<< 8) ||| ((v >>> 8) &&& 0xFF)
def bswap32 (v : UInt32) : UInt32 :=
  ((v &&& 0xFF) <<< 24) ||| (((v >>> 8) &&& 0xFF) <<< 16) |||
  (((v >>> 16) &&& 0xFF) <<< 8) ||| ((v >>> 24) &&& 0xFF)
def bswap64 (v : UInt64) : UInt64 :=
  ((bswap32 v.toUInt32).toUInt64 <<< 32) ||| (bswap32 (v >>> 32).toUInt32).toUInt64

def evalEndian (isBe : Bool) (width : EndianWidth) (v : UInt64) : UInt64 :=
  if isBe then match width with
    | .w16 => (bswap16 v.toUInt16).toUInt64 | .w32 => (bswap32 v.toUInt32).toUInt64 | .w64 => bswap64 v
  else match width with
    | .w16 => v.toUInt16.toUInt64 | .w32 => v.toUInt32.toUInt64 | .w64 => v

def hasSlotBoundary (bytes : ByteArray) (slot rem target : Nat) : Bool :=
  match rem with
  | 0 => false
  | rem' + 1 =>
    if slot == target then true else if slot > target then false
    else match decodeV3InsnAt bytes slot with
      | .ok (_, adv) => hasSlotBoundary bytes (slot + adv) rem' target
      | .error _ => false

def v3Jump (vs : V3MachineState) (adv : Nat) (tgt : String) : V3MachineState :=
  match decodeDelta16 tgt >>= fun off => addSlotDelta vs.pc adv off.toInt with
  | some tpc => { vs with pc := tpc }
  | none => { vs with status := .fault .invalidJumpTarget }

def v3PushFrame (vs : V3MachineState) (retPc tpc : Nat) : V3MachineState :=
  let fr : CallFrame :=
    { r6 := vs.regs Reg.r6, r7 := vs.regs Reg.r7, r8 := vs.regs Reg.r8
      r9 := vs.regs Reg.r9, r10 := vs.regs Reg.r10, retPc := retPc }
  { vs with frames := fr :: vs.frames
            pc := tpc
            regs := fun r => if r == Reg.r10 then vs.regs Reg.r10 + frameBytes else vs.regs r }
def v3PopFrame (vs : V3MachineState) (fr : CallFrame) (rest : List CallFrame) : V3MachineState :=
  { vs with frames := rest
            pc := fr.retPc
            regs := fun r =>
              if r == Reg.r6 then fr.r6 else if r == Reg.r7 then fr.r7 else if r == Reg.r8 then fr.r8
              else if r == Reg.r9 then fr.r9 else if r == Reg.r10 then fr.r10 else vs.regs r }
def v3CallSyscall (vs : V3MachineState) (adv : Nat) (sym : String) : V3MachineState :=
  let args := (vs.regs Reg.r1, vs.regs Reg.r2, vs.regs Reg.r3, vs.regs Reg.r4, vs.regs Reg.r5)
  match solanaSyscallSem.call sym args vs.mem vs.host with
  | none => { vs with status := .fault (.unknownSyscall sym) }
  | some (rv, mem', host') =>
    { vs with pc := vs.pc + adv
              mem := mem'
              host := host'
              regs := fun r => if r == Reg.r0 then rv else vs.regs r }
def v3SetReg (vs : V3MachineState) (adv : Nat) (r : Reg) (v : UInt64) : V3MachineState :=
  { vs with pc := vs.pc + adv
            regs := fun r' => if r' == r then v else vs.regs r' }

def v3ApplyCoreStraight (vs : V3MachineState) (adv : Nat) (insn : SBPF.Insn) : V3MachineState :=
  match insn with
  | .ldx sz d s off =>
    let addr := vs.regs s + signExt16 off
    if checkMemoryAccess vs.regions .load addr (memSizeBytes sz) then
      v3SetReg vs adv d (loadBytes vs.mem addr sz)
    else { vs with status := .fault (.accessViolation .load addr (memSizeBytes sz)) }
  | .stx sz d s off =>
    let addr := vs.regs d + signExt16 off
    if checkMemoryAccess vs.regions .store addr (memSizeBytes sz) then
      { vs with mem := storeBytes vs.mem addr sz (vs.regs s), pc := vs.pc + adv }
    else { vs with status := .fault (.accessViolation .store addr (memSizeBytes sz)) }
  | .stImm sz d off imm =>
    let addr := vs.regs d + signExt16 off
    if checkMemoryAccess vs.regions .store addr (memSizeBytes sz) then
      { vs with mem := storeBytes vs.mem addr sz (signExt32 imm), pc := vs.pc + adv }
    else { vs with status := .fault (.accessViolation .store addr (memSizeBytes sz)) }
  | other =>
    match execInsnChecked other { regs := vs.regs, mem := vs.mem, rodataBase := vs.rodataBase } with
    | .error .divideByZero => { vs with status := .fault .divideByZero }
    | .ok m' => { vs with regs := m'.regs, mem := m'.mem, pc := vs.pc + adv, status := .running }

def v3StepCore (vs : V3MachineState) (insn : SBPF.Insn) (adv : Nat) : V3MachineState :=
  match insn with
  | .ja tgt => v3Jump vs adv tgt
  | .jccReg cond dst src tgt =>
    if evalJmpCond cond (vs.regs dst) (vs.regs src) then v3Jump vs adv tgt else { vs with pc := vs.pc + adv }
  | .jccImm cond dst imm tgt =>
    if evalJmpCond cond (vs.regs dst) (signExt32 imm) then v3Jump vs adv tgt else { vs with pc := vs.pc + adv }
  | .callLocal tgt =>
    if vs.frames.length + 1 ≥ maxCallDepth then { vs with status := .fault .callDepthExceeded }
    else match decodeDelta32 tgt >>= fun dlt => addSlotDelta vs.pc adv dlt.toInt with
      | some tpc => v3PushFrame vs (vs.pc + adv) tpc
      | none => { vs with status := .fault .invalidJumpTarget }
  | .callSyscall sym => v3CallSyscall vs adv sym
  | .exit => match vs.frames with | [] => { vs with status := .halted } | fr :: rest => v3PopFrame vs fr rest
  | other => v3ApplyCoreStraight vs adv other

def v3StepAt (bytes : ByteArray) (vs : V3MachineState) (insn : V3Insn) (adv : Nat) : V3MachineState :=
  match insn with
  | .core c => v3StepCore vs c adv
  | .jmp32Reg cond dst src tgt =>
    if evalJmpCond32 cond (vs.regs dst).toUInt32 (vs.regs src).toUInt32 then v3Jump vs adv tgt
    else { vs with pc := vs.pc + adv }
  | .jmp32Imm cond dst imm tgt =>
    if evalJmpCond32 cond (vs.regs dst).toUInt32 imm.toUInt32 then v3Jump vs adv tgt
    else { vs with pc := vs.pc + adv }
  | .endian isBe width dst => v3SetReg vs adv dst (evalEndian isBe width (vs.regs dst))
  | .neg32 dst => v3SetReg vs adv dst (0 - (vs.regs dst).toUInt32).toUInt64
  | .callReg src =>
    if vs.frames.length + 1 ≥ maxCallDepth then { vs with status := .fault .callDepthExceeded }
    else
      let va := vs.regs src
      if va.toNat ≥ vs.textBase.toNat && (va.toNat - vs.textBase.toNat) % 8 == 0 then
        let tSlot := (va.toNat - vs.textBase.toNat) / 8
        if tSlot * 8 < bytes.size && hasSlotBoundary bytes 0 (tSlot + 1) tSlot then
          v3PushFrame vs (vs.pc + adv) tSlot
        else { vs with status := .fault (.callOutsideTextSegment va) }
      else { vs with status := .fault (.callOutsideTextSegment va) }

def v3MachineStep? (bytes : ByteArray) (vs : V3MachineState) : Option V3MachineState :=
  match vs.status with
  | .halted | .fault _ => none
  | .running =>
    if vs.cuRemaining == 0 then some { vs with status := .fault .exceededMaxInstructions }
    else
      let vs1 := { vs with cuRemaining := vs.cuRemaining - 1 }
      match decodeV3InsnAt bytes vs1.pc with
      | .error err => some { vs1 with status := .fault (.decodeError err) }
      | .ok (insn, adv) => some (v3StepAt bytes vs1 insn adv)

def v3MachineRun (bytes : ByteArray) : Nat → V3MachineState → V3MachineState
  | 0, vs => vs
  | n + 1, vs => match v3MachineStep? bytes (v3MachineRun bytes n vs) with
    | some vs' => vs'
    | none => v3MachineRun bytes n vs

/-! ### 3. Universal Agreement with `RawSbpfMachine` (`v3_agrees_with_raw`) -/

def memAccessOk (vs : V3MachineState) : SBPF.Insn → Bool
  | .ldx sz _ s off => checkMemoryAccess vs.regions .load (vs.regs s + signExt16 off) (memSizeBytes sz)
  | .stx sz d _ off => checkMemoryAccess vs.regions .store (vs.regs d + signExt16 off) (memSizeBytes sz)
  | .stImm sz d off _ => checkMemoryAccess vs.regions .store (vs.regs d + signExt16 off) (memSizeBytes sz)
  | _ => true

private theorem v3ApplyCoreStraight_eq (vs : V3MachineState) (adv : Nat) (insn : SBPF.Insn)
    (hRun : vs.status = .running) (hMem : memAccessOk vs insn = true) :
    (v3ApplyCoreStraight vs adv insn).toMachineState = rawApplyStraight vs.toMachineState adv insn := by
  cases insn with
  | ldx sz d s off =>
    simp only [memAccessOk] at hMem
    simp [v3ApplyCoreStraight, hMem, rawApplyStraight, execInsnChecked, execInsn,
      MachState.setReg, v3SetReg, V3MachineState.toMachineState, V3Status.toStatus, hRun]
  | stx sz d s off =>
    simp only [memAccessOk] at hMem
    simp [v3ApplyCoreStraight, hMem, rawApplyStraight, execInsnChecked, execInsn,
      MachState.setMem, V3MachineState.toMachineState, V3Status.toStatus, hRun]
  | stImm sz d off imm =>
    simp only [memAccessOk] at hMem
    simp [v3ApplyCoreStraight, hMem, rawApplyStraight, execInsnChecked, execInsn,
      MachState.setMem, V3MachineState.toMachineState, V3Status.toStatus, hRun]
  | label _ | alu64Reg _ _ _ | alu64Imm _ _ _ | alu32Reg _ _ _ | alu32Imm _ _ _
  | neg64 _ | lddw _ _ | lddwRodata _ _ | ja _ | jccReg _ _ _ _ | jccImm _ _ _ _
  | callLocal _ | callSyscall _ | exit =>
    simp only [v3ApplyCoreStraight, rawApplyStraight, V3MachineState.toMachineState]
    cases execInsnChecked _ { regs := vs.regs, mem := vs.mem, rodataBase := vs.rodataBase } with
    | error err =>
      cases err
      exact rfl
    | ok _ => rfl

private theorem v3Jump_eq (vs : V3MachineState) (adv : Nat) (tgt : String) :
    (v3Jump vs adv tgt).toMachineState = rawJump vs.toMachineState adv tgt := by
  simp only [v3Jump, rawJump, V3MachineState.toMachineState]
  cases decodeDelta16 tgt >>= fun off => addSlotDelta vs.pc adv off.toInt with
  | none => rfl | some _ => rfl

private theorem v3StepCore_eq (vs : V3MachineState) (insn : SBPF.Insn) (adv : Nat)
    (hRun : vs.status = .running) (hMem : memAccessOk vs insn = true) :
    (v3StepCore vs insn adv).toMachineState = rawStepAt vs.toMachineState insn adv := by
  cases insn with
  | ja tgt => exact v3Jump_eq vs adv tgt
  | jccReg c d s tgt =>
    simp only [v3StepCore, rawStepAt]
    change (if evalJmpCond c (vs.regs d) (vs.regs s) then v3Jump vs adv tgt
      else { vs with pc := vs.pc + adv }).toMachineState =
      if evalJmpCond c (vs.regs d) (vs.regs s) then rawJump vs.toMachineState adv tgt
      else { vs.toMachineState with pc := vs.pc + adv }
    by_cases hC : evalJmpCond c (vs.regs d) (vs.regs s) = true
    · simp [hC, v3Jump_eq]
    · simp [hC, V3MachineState.toMachineState]
  | jccImm c d i tgt =>
    simp only [v3StepCore, rawStepAt]
    change (if evalJmpCond c (vs.regs d) (signExt32 i) then v3Jump vs adv tgt
      else { vs with pc := vs.pc + adv }).toMachineState =
      if evalJmpCond c (vs.regs d) (signExt32 i) then rawJump vs.toMachineState adv tgt
      else { vs.toMachineState with pc := vs.pc + adv }
    by_cases hC : evalJmpCond c (vs.regs d) (signExt32 i) = true
    · simp [hC, v3Jump_eq]
    · simp [hC, V3MachineState.toMachineState]
  | callLocal tgt =>
    simp only [v3StepCore, rawStepAt]
    change (if vs.frames.length + 1 ≥ maxCallDepth then { vs with status := .fault .callDepthExceeded }
      else match decodeDelta32 tgt >>= fun dlt => addSlotDelta vs.pc adv dlt.toInt with
        | some tpc => v3PushFrame vs (vs.pc + adv) tpc
        | none => { vs with status := .fault .invalidJumpTarget }).toMachineState =
      if vs.frames.length + 1 ≥ maxCallDepth then { vs.toMachineState with status := .trapped }
      else match decodeDelta32 tgt >>= fun dlt => addSlotDelta vs.pc adv dlt.toInt with
        | some tpc => pushFrame vs.toMachineState (vs.pc + adv) tpc
        | none => { vs.toMachineState with status := .trapped }
    split
    · rfl
    · cases decodeDelta32 tgt >>= fun dlt => addSlotDelta vs.pc adv dlt.toInt with
      | none => rfl | some _ => rfl
  | callSyscall sym =>
    simp only [v3StepCore, rawStepAt, v3CallSyscall, rawCallSyscall, V3MachineState.toMachineState]
    cases solanaSyscallSem.call sym (vs.regs Reg.r1, vs.regs Reg.r2, vs.regs Reg.r3,
      vs.regs Reg.r4, vs.regs Reg.r5) vs.mem vs.host with
    | none => rfl | some _ => rfl
  | exit =>
    simp only [v3StepCore, rawStepAt, V3MachineState.toMachineState]
    cases vs.frames with | nil => rfl | cons _ _ => rfl
  | label _ | alu64Reg _ _ _ | alu64Imm _ _ _ | alu32Reg _ _ _ | alu32Imm _ _ _
  | neg64 _ | lddw _ _ | lddwRodata _ _ | ldx _ _ _ _ | stx _ _ _ _ | stImm _ _ _ _ =>
    exact v3ApplyCoreStraight_eq vs adv _ hRun hMem

private theorem v3StepCore_cu (vs : V3MachineState) (insn : SBPF.Insn) (adv : Nat) :
    (v3StepCore vs insn adv).cuRemaining = vs.cuRemaining := by
  have hJ : ∀ t, (v3Jump vs adv t).cuRemaining = vs.cuRemaining := fun t => by
    simp only [v3Jump]
    cases decodeDelta16 t >>= fun off => addSlotDelta vs.pc adv off.toInt with | none => rfl | some _ => rfl
  cases insn with
  | ja t => exact hJ t
  | jccReg _ _ _ t | jccImm _ _ _ t =>
    simp only [v3StepCore]
    split
    · exact hJ t
    · rfl
  | callLocal t =>
    simp only [v3StepCore]
    split
    · rfl
    · cases decodeDelta32 t >>= fun dlt => addSlotDelta vs.pc adv dlt.toInt with
      | none => rfl | some _ => rfl
  | callSyscall sym =>
    simp only [v3StepCore, v3CallSyscall]
    cases solanaSyscallSem.call sym _ vs.mem vs.host with | none => rfl | some _ => rfl
  | exit =>
    simp only [v3StepCore]
    cases vs.frames with | nil => rfl | cons _ _ => rfl
  | ldx _ _ _ _ | stx _ _ _ _ | stImm _ _ _ _ =>
    simp only [v3StepCore, v3ApplyCoreStraight]
    split
    · rfl
    · rfl
  | label _ | alu64Reg _ _ _ | alu64Imm _ _ _ | alu32Reg _ _ _ | alu32Imm _ _ _
  | neg64 _ | lddw _ _ | lddwRodata _ _ =>
    simp only [v3StepCore, v3ApplyCoreStraight]
    cases execInsnChecked _ _ with
    | error e =>
      cases e
      exact rfl
    | ok _ => rfl

/-- **THEOREM (`v3_agrees_with_raw_step`)**: Single-step agreement between `V3Machine` and
    `RawSbpfMachine` whenever `cuRemaining > 0`, `decodeInsnAt` yields a core instruction, and all
    memory accesses lie in mapped regions with matching write permissions. -/
theorem v3_agrees_with_raw_step (bytes rodata : ByteArray) (vs : V3MachineState)
    (insn : SBPF.Insn) (adv : Nat) (hRun : vs.status = .running) (hCu : vs.cuRemaining > 0)
    (hDec : decodeInsnAt bytes vs.pc = some (insn, adv)) (hMem : memAccessOk vs insn = true) :
    (v3MachineStep? bytes vs).map V3MachineState.toMachineState =
      rawMachineStep? bytes rodata vs.toMachineState := by
  have hNe : (vs.cuRemaining == 0) = false := beq_false_of_ne (Nat.ne_of_gt hCu)
  have hV3Dec := decodeV3InsnAt_extends_raw bytes vs.pc insn adv hDec
  have hSt : vs.toMachineState.status = .running := by simp [V3MachineState.toMachineState, hRun, V3Status.toStatus]
  have hPc : vs.toMachineState.pc = vs.pc := rfl
  simp only [v3MachineStep?, rawMachineStep?, hRun, hSt, hPc, hNe, Bool.false_eq_true, ↓reduceIte,
    hV3Dec, hDec, Option.map_some, v3StepAt]
  have hEq := v3StepCore_eq
    { vs with cuRemaining := vs.cuRemaining - 1
              status := .running } insn adv rfl hMem
  have hTo : ({ vs with cuRemaining := vs.cuRemaining - 1
                        status := .running } : V3MachineState).toMachineState =
      vs.toMachineState := by simp [V3MachineState.toMachineState, hRun, V3Status.toStatus]
  rw [hTo] at hEq
  exact congrArg some hEq

def v3CoreStepSafe (bytes : ByteArray) (vs : V3MachineState) : Prop :=
  vs.status = .running → ∃ insn adv, decodeInsnAt bytes vs.pc = some (insn, adv) ∧ memAccessOk vs insn = true

private theorem v3_agrees_inv (bytes rodata : ByteArray) (vs : V3MachineState) :
    ∀ k, k ≤ vs.cuRemaining →
      (∀ j, j < k → v3CoreStepSafe bytes (v3MachineRun bytes j vs)) →
      (v3MachineRun bytes k vs).toMachineState = rawMachineRun bytes rodata k vs.toMachineState ∧
      vs.cuRemaining - k ≤ (v3MachineRun bytes k vs).cuRemaining
  | 0, _, _ => ⟨rfl, Nat.le_refl _⟩
  | k + 1, hCu, hSafe => by
    obtain ⟨ihSt, ihCu⟩ := v3_agrees_inv bytes rodata vs k (Nat.le_of_succ_le hCu)
      (fun j hj => hSafe j (Nat.lt_succ_of_lt hj))
    cases hS : (v3MachineRun bytes k vs).status with
    | halted | fault _ =>
      have hNoneV : v3MachineStep? bytes (v3MachineRun bytes k vs) = none := by simp [v3MachineStep?, hS]
      have hNoneR : rawMachineStep? bytes rodata (rawMachineRun bytes rodata k vs.toMachineState) = none := by
        rw [← ihSt]
        simp [rawMachineStep?, V3MachineState.toMachineState, hS, V3Status.toStatus]
      rw [v3MachineRun, hNoneV, rawMachineRun, hNoneR]
      exact ⟨ihSt, Nat.le_trans (Nat.sub_le_sub_left (Nat.le_succ k) _) ihCu⟩
    | running =>
      obtain ⟨insn, adv, hDec, hMem⟩ := hSafe k (Nat.lt_succ_self k) hS
      have hCuK : (v3MachineRun bytes k vs).cuRemaining > 0 := by omega
      have hStep := v3_agrees_with_raw_step bytes rodata (v3MachineRun bytes k vs) insn adv hS hCuK hDec hMem
      have hNe : ((v3MachineRun bytes k vs).cuRemaining == 0) = false := beq_false_of_ne (Nat.ne_of_gt hCuK)
      have hV3Dec := decodeV3InsnAt_extends_raw bytes (v3MachineRun bytes k vs).pc insn adv hDec
      have hStV : v3MachineStep? bytes (v3MachineRun bytes k vs) =
          some (v3StepCore { v3MachineRun bytes k vs with
            cuRemaining := (v3MachineRun bytes k vs).cuRemaining - 1 } insn adv) := by
        simp [v3MachineStep?, hS, hNe, hV3Dec, v3StepAt]
      have hCuStep := v3StepCore_cu
        { v3MachineRun bytes k vs with cuRemaining := (v3MachineRun bytes k vs).cuRemaining - 1 } insn adv
      refine ⟨?_, ?_⟩
      · rw [hStV, Option.map_some, ihSt] at hStep
        rw [v3MachineRun, hStV, rawMachineRun, ← hStep]
      · simp only [v3MachineRun, hStV, hCuStep]
        omega

/-- **THEOREM (`v3_agrees_with_raw`)**: Multi-step agreement between `v3MachineRun` and
    `rawMachineRun` over any CU-budgeted safe core prefix. -/
theorem v3_agrees_with_raw (bytes rodata : ByteArray) (n : Nat) (vs : V3MachineState)
    (hCu : n ≤ vs.cuRemaining) (hSafe : ∀ k, k < n → v3CoreStepSafe bytes (v3MachineRun bytes k vs)) :
    (v3MachineRun bytes n vs).toMachineState = rawMachineRun bytes rodata n vs.toMachineState :=
  (v3_agrees_inv bytes rodata vs n hCu hSafe).1

/-! ### 4. Kernel-Checked Concrete Witnesses (`decide +kernel`) -/

private def v3ExecProg : ByteArray :=
  rawWordBytes (alu64ImmOpc .mov) 1 0 0 (-5 : Int32).toUInt32 ++ rawWordBytes neg32Opc 1 0 0 0 ++
  rawWordBytes (jmp32ImmOpc .eq) 1 0 2 5 ++ rawWordBytes (alu64ImmOpc .mov) 0 0 0 99 ++
  rawWordBytes 0x95 0 0 0 0 ++ rawWordBytes (alu64ImmOpc .mov) 2 0 0 0x12345678 ++
  rawWordBytes beOpc 2 0 0 32 ++ rawWordBytes (alu64ImmOpc .mov) 3 0 0 0x12340058 ++
  rawWordBytes leOpc 3 0 0 16 ++ rawWordBytes callRegOpc 0 3 0 0 ++ rawWordBytes 0x95 0 0 0 0 ++
  rawWordBytes (alu64RegOpc .mov) 0 2 0 0 ++ rawWordBytes 0x95 0 0 0 0

private def mkTestV3State (cu : Nat) (regs : List MemoryRegion) : V3MachineState :=
  { pc := 0, regs := fun r => if r == Reg.r10 then 0x2000 else 0, mem := fun _ => 0
    host := {}, frames := [], rodataBase := 0x8, textBase := 0x100000000
    regions := regs, cuRemaining := cu, status := .running }

private def verifyOk (b : ByteArray) : Bool :=
  match verifyProgram b with | .ok () => true | .error _ => false

theorem witness_v3_jmp32_be32_neg32_callReg :
    let regs := defaultRegions 0x8 64 0x1000 0x2000 0x300000000 4096 0x400000000 4096
    let sEnd := v3MachineRun v3ExecProg 12 { mkTestV3State 20 regs with textBase := 0 }
    verifyOk v3ExecProg = true ∧ sEnd.status = .halted ∧
    sEnd.regs .r0 = 0x78563412 ∧ sEnd.cuRemaining = 9 := by decide +kernel

theorem witness_v3_access_violation_ro_oob :
    let regs := defaultRegions 0x100 16 0x1000 0x100 0x3000 64 0x4000 64
    let stRo := { mkTestV3State 10 regs with regs := fun r => if r == .r1 then 0x100 else 0 }
    let progRo := rawWordBytes (stImmOpc .b8) 1 0 0 7 ++ rawWordBytes 0x95 0 0 0 0
    let progOob := rawWordBytes (ldxOpc .b4) 0 1 0 0 ++ rawWordBytes 0x95 0 0 0 0
    (v3MachineRun progRo 2 stRo).status = .fault (.accessViolation .store 0x100 8) ∧
    (v3MachineRun progOob 2 (mkTestV3State 10 regs)).status = .fault (.accessViolation .load 0 4) := by
  decide +kernel

theorem witness_v3_cu_exhausted :
    let regs := defaultRegions 0x100 16 0x1000 0x100 0x3000 64 0x4000 64
    let prog := rawWordBytes (alu64ImmOpc .mov) 0 0 0 1 ++
      rawWordBytes (alu64ImmOpc .add) 0 0 0 2 ++ rawWordBytes 0x95 0 0 0 0
    let sEnd := v3MachineRun prog 5 (mkTestV3State 2 regs)
    sEnd.status = .fault .exceededMaxInstructions ∧ sEnd.cuRemaining = 0 := by decide +kernel

theorem witness_v3_elf_verify_and_run :
    let inp : Input := { ptr := 0x100, initMem := fun _ => 0, initStackSp := 0x2000, hostState := {} }
    let regs := defaultRegions 0x8 0 0x1000 0x2000 0x300000000 4096 0x100 64
    (match emitElf elfWitnessProg ByteArray.empty with
    | .ok (elf, asm) =>
      let text := elf.extract 120 (120 + asm.bytes.size)
      let vs0 : V3MachineState :=
        { pc := 0, regs := (initState inp).regs, mem := (initState inp).mem, host := {}, frames := []
          rodataBase := 0, textBase := 0, regions := regs, cuRemaining := 15, status := .running }
      let vEnd := v3MachineRun text 11 vs0
      let rEnd := rawMachineRun text ByteArray.empty 11 (initState inp)
      verifyOk text && vEnd.status == .halted && rEnd.status == .halted &&
      vEnd.regs .r0 == 42 && rEnd.regs .r0 == 42 && vEnd.regs .r1 == 0x100000008 &&
      vEnd.host.logs == rEnd.host.logs && vEnd.cuRemaining == 6
    | .error _ => false) = true := by decide +kernel

end LeanSVM.SBPF.V3Machine

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM
  (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.SBPF.V3Machine.")
