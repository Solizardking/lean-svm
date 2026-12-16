/-
  Runtime/scaling regression for the lean-svm#89 `@[csimp]` fast paths, driven through the
  specification names only (`machineRun`, `rawMachineRun`, `v3MachineRun`, `assemble`, `verifyProgram`):
  1. Runners: a 2-step halting program must return the full fuel-2 state for any spare fuel, and the
     1B-fuel run must stop early (`< 1000 ms`).
  2. Assembler / verifier: `L` labels + `L` jumps must assemble and verify in time linear in `L`
     (32K `< 5000 ms` and `t(32K) < 12 * t(4K) + 200 ms`, a quadratic path costs `64 * t(4K)`).
  3. Register file: `K` steps alternating a write of `r0` with a read of `r1` must run in time linear in
     `K` (`t(32K) < 12 * t(4K) + 200 ms`).
  Run: `lake env lean --run scripts/perf89_scaling.lean` (exit code 1 on any mismatch or budget overrun).
-/
import LeanSVM.SBPF.V3Machine

open LeanSVM.SBPF LeanSVM.SBPF.AssembleSound LeanSVM.SBPF.V3Machine LeanSVM.SBPF.RequisiteVerifier
open LeanSVM.Compiler.ProgramMachine LeanSVM.SBPF.RawBytes LeanSVM.SBPF.V3Decode

private def haltInsns : Array Insn := #[.alu64Imm .mov Reg.r0 42, .exit]

private def v3InitCu : Nat := 10

/-- The V3 machine started from the same registers / memory / host as the `MachineState` `s`. -/
private def v3Init (s : MachineState) : V3MachineState :=
  { pc := s.pc, cuRemaining := v3InitCu, regs := s.regs, mem := s.mem, host := s.host, frames := s.frames
    rodataBase := s.rodataBase, textBase := 0, regions := [], status := .running }

/-- Addresses sampled from the function-valued memory: null, input region, stack frame, heap. -/
private def memProbes : List UInt64 :=
  [0, 0x100000000, 0x100000007, 0x200000ff8, 0x200001000, 0x200001fff, 0x300000000, 0x400000000]

/-- Every non-function field of `MachineState` and `SvmMeta` (plus `mem` sampled at `memProbes`,
    function-valued memory and callback closures cannot be compared extensionally at runtime). -/
private structure Snap where
  pc : Nat
  regs : List UInt64
  status : Status
  frames : List CallFrame
  rodataBase : UInt64
  mem : List UInt8
  logs : List String
  stackSp : UInt64
  slot : UInt64
  epochStartTimestamp : UInt64
  epoch : UInt64
  leaderScheduleEpoch : UInt64
  unixTimestamp : UInt64
  rent : LeanSVM.RentSysvar
  returnData : List UInt8
  returnDataProgramId : List UInt8
  callerProgramId : List UInt8
  txDataAllocated : UInt64
  linkedCalleeProgs : List (List UInt8)
  cpiBaselineMemSome : Bool
  cpiBaselineSlots : List (UInt64 × Bool)
  cpiTrace : List (List UInt64 × List (List UInt64 × Bool × Bool) × List UInt8)
  deriving BEq

private def snapInfo (i : LeanSVM.CpiAccountInfo) : List UInt64 × Bool × Bool :=
  ([i.infoPtr, i.keyPtr, i.lamportsPtr, i.dataLen, i.dataPtr, i.ownerPtr], i.isSigner, i.isWritable)

private def snapCpi (c : LeanSVM.CpiInvocation) :
    List UInt64 × List (List UInt64 × Bool × Bool) × List UInt8 :=
  ([c.progKeyPtr, c.metasPtr, c.metasLen, c.dataPtr, c.dataLen, c.seedsPtr, c.seedsLen,
    c.txDataAllocated], c.infos.map snapInfo, c.callerProgramId)

private def snap (s : MachineState) : Snap :=
  let h := s.host
  { pc := s.pc, regs := (List.range 11).map fun i => s.regs ⟨i.toUInt8⟩, status := s.status
    frames := s.frames, rodataBase := s.rodataBase, mem := memProbes.map s.mem, logs := h.logs
    stackSp := h.stackSp, slot := h.slot, epochStartTimestamp := h.epochStartTimestamp
    epoch := h.epoch, leaderScheduleEpoch := h.leaderScheduleEpoch, unixTimestamp := h.unixTimestamp
    rent := h.rent, returnData := h.returnData, returnDataProgramId := h.returnDataProgramId
    callerProgramId := h.callerProgramId, txDataAllocated := h.txDataAllocated
    linkedCalleeProgs := h.linkedCalleeProgs, cpiBaselineMemSome := h.cpiBaselineMem.isSome
    cpiBaselineSlots := h.cpiBaselineSlots, cpiTrace := h.cpiTrace.map snapCpi }

/-- `Snap` of the projected state plus the V3-only components (compute meter, exact fault, regions). -/
private structure V3Snap where
  base : Snap
  cuRemaining : Nat
  status : V3Status
  textBase : UInt64
  regions : List MemoryRegion
  deriving BEq

private def v3Snap (vs : V3MachineState) : V3Snap :=
  { base := snap vs.toMachineState, cuRemaining := vs.cuRemaining, status := vs.status
    textBase := vs.textBase, regions := vs.regions }

private def jumpInsns (labels : Nat) : Array Insn :=
  (Array.range labels).flatMap (fun i => #[.label s!"L{i}", .ja s!"L{i}"]) |>.push .exit

/-- `neg32 r0`, then `jmp32 r1 != 1` back to slot 0: each step reads a register the other step never writes. -/
private def regLoopText : ByteArray :=
  rawWordBytes neg32Opc 0 0 0 0 ++ rawWordBytes (jmp32ImmOpc .ne) 1 0 (-2) 1

private def timed {α : Type} (f : Unit → α) : IO (α × Nat) := do
  let t0 ← IO.monoMsNow
  let a := f ()
  let t1 ← IO.monoMsNow
  return (a, t1 - t0)

/-- Early-stop budget for the 1B-fuel halted run, and the absolute / relative linear-scaling budgets. -/
private def haltedRunBudgetMs : Nat := 1000
private def scale32kBudgetMs : Nat := 5000
private def linearBudgetMs (t4k : Nat) : Nat := 12 * t4k + 200

private def check (label : String) (cond : Bool) : IO Bool := do
  unless cond do
    IO.eprintln s!"FAIL: {label}"
  return cond

def main : IO UInt32 := do
  let .ok asm := assemble haltInsns | throw (IO.userError "assemble haltInsns failed")
  let s0 := initState witnessInput
  -- Fuel-2 reference states: all three machines agree on the full projected state, anchored absolutely.
  let mRef := snap (machineRun haltInsns ByteArray.empty 2 s0)
  let rRef := snap (rawMachineRun asm.bytes ByteArray.empty 2 s0)
  let vRef := v3Snap (v3MachineRun asm.bytes 2 (v3Init s0))
  let mut ok ← check "fuel-2 reference states disagree or miss the pc=1 / r0=42 / halted / cu anchor"
    (mRef == rRef && rRef == vRef.base && mRef.pc == 1 && mRef.regs.head? == some 42 &&
      mRef.regs.drop 1 == (snap s0).regs.drop 1 && mRef.status == .halted && vRef.status == .halted &&
      vRef.cuRemaining + 2 == v3InitCu)
  for fuel in [2, 1000, 1000000, 1000000000] do
    let (m, tm) ← timed fun _ => snap (machineRun haltInsns ByteArray.empty fuel s0)
    let (r, tr) ← timed fun _ => snap (rawMachineRun asm.bytes ByteArray.empty fuel s0)
    let (v, tv) ← timed fun _ => v3Snap (v3MachineRun asm.bytes fuel (v3Init s0))
    let same := m == mRef && r == rRef && v == vRef
    let fast := tm < haltedRunBudgetMs && tr < haltedRunBudgetMs && tv < haltedRunBudgetMs
    IO.println s!"fuel={fuel} machineRun={tm}ms rawMachineRun={tr}ms v3MachineRun={tv}ms identical={same}"
    ok := (← check s!"fuel={fuel} final state differs from the fuel-2 state" same) && ok
    ok := (← check s!"fuel={fuel} halted run exceeded {haltedRunBudgetMs}ms" fast) && ok
  let sReg := { s0 with regs := fun r => if r == Reg.r0 then 0x100000001 else s0.regs r }
  let mut regTimes : Array Nat := #[]
  for steps in [4000, 32000] do
    let (v, t) ← timed fun _ => v3MachineRun regLoopText steps { v3Init sReg with cuRemaining := steps }
    let good := v.pc == 0 && v.cuRemaining == 0 && v.status == .running &&
      v.regs Reg.r0 == 1 && v.regs Reg.r1 == sReg.regs Reg.r1
    IO.println s!"regLoop steps={steps} v3MachineRun={t}ms ok={good}"
    ok := (← check s!"regLoop steps={steps} wrong final state" good) && ok
    regTimes := regTimes.push t
  ok := (← check s!"v3MachineRun register file not linear: t(32K)={regTimes[1]!}ms >= \
    12*t(4K)+200={linearBudgetMs regTimes[0]!}ms" (regTimes[1]! < linearBudgetMs regTimes[0]!)) && ok
  let mut times : Array (Nat × Nat) := #[]
  for labels in [4000, 8000, 16000, 32000] do
    let insns := jumpInsns labels
    -- Force the input before the assembly timer starts.
    unless insns.size == 2 * labels + 1 do
      throw (IO.userError "jumpInsns has the wrong size")
    let (res, ta) ← timed fun _ => assemble insns
    let .ok text := res | throw (IO.userError "assemble jumpInsns failed")
    let (verdict, tv) ← timed fun _ => (verifyProgram text.bytes).isOk
    let good := text.insnCount == labels + 1 && text.bytes.size == 8 * (labels + 1) && verdict
    IO.println s!"labels=jumps={labels} assemble={ta}ms verifyProgram={tv}ms ok={good}"
    ok := (← check s!"labels={labels} wrong assembly or verifier verdict" good) && ok
    times := times.push (ta, tv)
  let (a4k, v4k) := times[0]!
  let (a32k, v32k) := times[3]!
  IO.println s!"scaling 4K->32K: assemble {a4k}ms->{a32k}ms (budget {linearBudgetMs a4k}ms), \
    verifyProgram {v4k}ms->{v32k}ms (budget {linearBudgetMs v4k}ms)"
  ok := (← check s!"32K assemble {a32k}ms >= {scale32kBudgetMs}ms" (a32k < scale32kBudgetMs)) && ok
  ok := (← check s!"32K verifyProgram {v32k}ms >= {scale32kBudgetMs}ms" (v32k < scale32kBudgetMs)) && ok
  ok := (← check s!"assemble not linear: t(32K)={a32k}ms >= 12*t(4K)+200={linearBudgetMs a4k}ms"
    (a32k < linearBudgetMs a4k)) && ok
  ok := (← check s!"verifyProgram not linear: t(32K)={v32k}ms >= 12*t(4K)+200={linearBudgetMs v4k}ms"
    (v32k < linearBudgetMs v4k)) && ok
  return if ok then 0 else 1
