/-
  LeanSVM.SBPF.PeepholeBisim
  Generic weak-bisimulation halting lifter (`bisim_halts_iff`) for `ProgramMachine`,
  handling big-step / stuttering peephole steps with lexicographic progress when target
  takes `0` steps (`k = 0`).
-/
import LeanSVM.Compiler.ProgramMachine
import LeanSVM.SBPF.AssembleBridge

set_option autoImplicit false

namespace LeanSVM.SBPF.PeepholeBisim

open LeanSVM LeanSVM.SBPF
open LeanSVM.Compiler.ProgramMachine LeanSVM.Compiler.LowerObservation
open LeanSVM.SBPF.AssembleBridge

private theorem run_eq_of_not_running (insns : Array Insn) (rodata : ByteArray) (s0 sN : MachineState)
    (fuel n : Nat) (hFuel : machineRun insns rodata fuel s0 = sN) (hNeN : sN.status ≠ .running)
    (hNe : (machineRun insns rodata n s0).status ≠ .running) :
    machineRun insns rodata n s0 = sN := by
  by_cases hle : n ≤ fuel
  · have hS := machineRun_status_stable insns rodata s0 n (fuel - n) hNe
    rw [Nat.add_sub_of_le hle, hFuel] at hS
    exact hS.symm
  · have hS := machineRun_status_stable insns rodata s0 fuel (n - fuel) (hFuel ▸ hNeN)
    rw [Nat.add_sub_of_le (Nat.le_of_not_le hle), hFuel] at hS
    exact hS

private theorem bisim_fwd_aux (insns1 insns2 : Array Insn) (rodata : ByteArray)
    (R : MachineState → MachineState → Prop)
    (hStep : ∀ s t, R s t → s.status = .running →
      ∃ d k, d ≥ 1 ∧ (k = 0 → s.pc < insns1.size ∧ (machineRun insns1 rodata d s).pc > s.pc) ∧
        R (machineRun insns1 rodata d s) (machineRun insns2 rodata k t))
    (s0 sN t0 : MachineState) (fuel : Nat) (hFuel : machineRun insns1 rodata fuel s0 = sN)
    (hNeN : sN.status ≠ .running) :
    ∀ m n k, fuel - n ≤ m → R (machineRun insns1 rodata n s0) (machineRun insns2 rodata k t0) →
      ∃ k', R sN (machineRun insns2 rodata k' t0)
  | 0, n, k, hm, hR => by
    by_cases hStat : (machineRun insns1 rodata n s0).status = .running
    · have hLt : n < fuel := Nat.lt_of_not_le fun hGe => by
        have hS := machineRun_status_stable insns1 rodata s0 fuel (n - fuel) (hFuel ▸ hNeN)
        rw [Nat.add_sub_of_le hGe, hFuel] at hS
        exact absurd (hS ▸ hStat) hNeN
      omega
    · exact ⟨k, run_eq_of_not_running insns1 rodata s0 sN fuel n hFuel hNeN hStat ▸ hR⟩
  | m + 1, n, k, hm, hR => by
    by_cases hStat : (machineRun insns1 rodata n s0).status = .running
    · have hLt : n < fuel := Nat.lt_of_not_le fun hGe => by
        have hS := machineRun_status_stable insns1 rodata s0 fuel (n - fuel) (hFuel ▸ hNeN)
        rw [Nat.add_sub_of_le hGe, hFuel] at hS
        exact absurd (hS ▸ hStat) hNeN
      obtain ⟨d, k', hd, _, hR'⟩ := hStep _ _ hR hStat
      rw [← machineRun_add, ← machineRun_add] at hR'
      exact bisim_fwd_aux insns1 insns2 rodata R hStep s0 sN t0 fuel hFuel hNeN m (n + d) (k + k')
        (by omega) hR'
    · exact ⟨k, run_eq_of_not_running insns1 rodata s0 sN fuel n hFuel hNeN hStat ▸ hR⟩

private theorem bisim_bwd_aux (insns1 insns2 : Array Insn) (rodata : ByteArray)
    (R : MachineState → MachineState → Prop)
    (hRel : ∀ s t, R s t → t.status = s.status ∧
      (s.status = .halted → t.regs = s.regs ∧ t.mem = s.mem ∧ t.host = s.host))
    (hStep : ∀ s t, R s t → s.status = .running →
      ∃ d k, d ≥ 1 ∧ (k = 0 → s.pc < insns1.size ∧ (machineRun insns1 rodata d s).pc > s.pc) ∧
        R (machineRun insns1 rodata d s) (machineRun insns2 rodata k t))
    (s0 t0 tN : MachineState) (fuel : Nat) (hFuel : machineRun insns2 rodata fuel t0 = tN)
    (hNeN : tN.status ≠ .running) :
    ∀ mk ms n k, fuel - k ≤ mk → insns1.size - (machineRun insns1 rodata n s0).pc ≤ ms →
      R (machineRun insns1 rodata n s0) (machineRun insns2 rodata k t0) →
      ∃ n', R (machineRun insns1 rodata n' s0) tN
  | mk, ms, n, k, hmk, hms, hR => by
    by_cases hStat : (machineRun insns1 rodata n s0).status = .running
    · have hStatT : (machineRun insns2 rodata k t0).status = .running := (hRel _ _ hR).1.trans hStat
      have hLtK : k < fuel := Nat.lt_of_not_le fun hGe => by
        have hS := machineRun_status_stable insns2 rodata t0 fuel (k - fuel) (hFuel ▸ hNeN)
        rw [Nat.add_sub_of_le hGe, hFuel] at hS
        exact absurd (hS ▸ hStatT) hNeN
      obtain ⟨d, k', _, hZero, hR'⟩ := hStep _ _ hR hStat
      rw [← machineRun_add, ← machineRun_add] at hR'
      by_cases hk0 : k' = 0
      · subst hk0
        have hP := hZero rfl
        rw [Nat.add_zero] at hR'
        have hLtPc : (machineRun insns1 rodata n s0).pc < insns1.size := hP.1
        have hGt : (machineRun insns1 rodata (n + d) s0).pc > (machineRun insns1 rodata n s0).pc := by
          rw [machineRun_add]
          exact hP.2
        have hMs' : insns1.size - (machineRun insns1 rodata (n + d) s0).pc < ms := by omega
        exact bisim_bwd_aux insns1 insns2 rodata R hRel hStep s0 t0 tN fuel hFuel hNeN mk
          (insns1.size - (machineRun insns1 rodata (n + d) s0).pc) (n + d) k hmk (Nat.le_refl _) hR'
      · have hMk' : fuel - (k + k') < mk := by omega
        exact bisim_bwd_aux insns1 insns2 rodata R hRel hStep s0 t0 tN fuel hFuel hNeN
          (fuel - (k + k')) (insns1.size - (machineRun insns1 rodata (n + d) s0).pc)
          (n + d) (k + k') (Nat.le_refl _) (Nat.le_refl _) hR'
    · have hStatT : (machineRun insns2 rodata k t0).status ≠ .running := fun h => hStat ((hRel _ _ hR).1.symm.trans h)
      exact ⟨n, (run_eq_of_not_running insns2 rodata t0 tN fuel k hFuel hNeN hStatT) ▸ hR⟩
termination_by mk ms => (mk, ms)

/-- **THEOREM (`bisim_halts_iff`)**: Lift a big-step stuttering bisimulation `R` (with progress
    when `k = 0`) to `MachineHalts insns1 rodata x y ↔ MachineHalts insns2 rodata x y`. -/
theorem bisim_halts_iff (insns1 insns2 : Array Insn) (rodata : ByteArray)
    (R : MachineState → MachineState → Prop) (hInit : ∀ x, R (initState x) (initState x))
    (hRel : ∀ s t, R s t → t.status = s.status ∧
      (s.status = .halted → t.regs = s.regs ∧ t.mem = s.mem ∧ t.host = s.host))
    (hStep : ∀ s t, R s t → s.status = .running →
      ∃ d k, d ≥ 1 ∧ (k = 0 → s.pc < insns1.size ∧ (machineRun insns1 rodata d s).pc > s.pc) ∧
        R (machineRun insns1 rodata d s) (machineRun insns2 rodata k t))
    (x : Input) (y : Output) :
    MachineHalts insns1 rodata x y ↔ MachineHalts insns2 rodata x y := by
  constructor
  · intro ⟨s0, sN, ⟨hs0, hMir⟩, ⟨fuel, hFuel⟩, hSt, hRet, hMem, hHost⟩
    subst hs0
    have hNeN : sN.status ≠ .running := hSt ▸ Status.noConfusion
    obtain ⟨k', hR⟩ := bisim_fwd_aux insns1 insns2 rodata R hStep (initState x) sN (initState x)
      fuel hFuel hNeN fuel 0 0 (Nat.le_refl _) (hInit x)
    obtain ⟨hStT, hEq⟩ := hRel sN _ hR
    obtain ⟨hReg, hMemK, hHostK⟩ := hEq hSt
    exact ⟨initState x, machineRun insns2 rodata k' (initState x), ⟨rfl, hMir⟩, ⟨k', rfl⟩,
      hStT.trans hSt, hRet.trans (congrFun hReg.symm _), hMem.trans hMemK.symm, hHost.trans hHostK.symm⟩
  · intro ⟨t0, tN, ⟨ht0, hMir⟩, ⟨fuel, hFuel⟩, hSt, hRet, hMem, hHost⟩
    subst ht0
    have hNeN : tN.status ≠ .running := hSt ▸ Status.noConfusion
    obtain ⟨n', hR⟩ := bisim_bwd_aux insns1 insns2 rodata R hRel hStep (initState x) (initState x) tN
      fuel hFuel hNeN fuel insns1.size 0 0 (Nat.le_refl _) (Nat.sub_le _ _) (hInit x)
    have hStS : (machineRun insns1 rodata n' (initState x)).status = .halted :=
      ((hRel _ tN hR).1.symm.trans hSt)
    obtain ⟨hReg, hMemN, hHostN⟩ := (hRel _ tN hR).2 hStS
    exact ⟨initState x, machineRun insns1 rodata n' (initState x), ⟨rfl, hMir⟩, ⟨n', rfl⟩,
      hStS, hRet.trans (congrFun hReg _), hMem.trans hMemN, hHost.trans hHostN⟩

end LeanSVM.SBPF.PeepholeBisim

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM
  (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.SBPF.PeepholeBisim.")