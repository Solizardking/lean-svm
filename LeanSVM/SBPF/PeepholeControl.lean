/-
  LeanSVM.SBPF.PeepholeControl
  Label-uniqueness lookup helper (`findLabelList_unique_at`) and verified
  fallthrough jump elimination (`fallthroughPass_sound`) via `bisim_halts_iff`:
  `.ja L` followed immediately by `.label L` -> `.label L`.
-/
import LeanSVM.SBPF.PeepholeBisim

set_option autoImplicit false

namespace LeanSVM.SBPF.PeepholeControl

open LeanSVM LeanSVM.SBPF
open LeanSVM.Compiler.Proofs LeanSVM.Compiler.ProgramMachine LeanSVM.Compiler.LowerObservation
open LeanSVM.SBPF.AssembleBridge LeanSVM.SBPF.PeepholeBisim

/-! ### 1. Label Uniqueness Lookup Lemma -/

private theorem mem_labelNames_of_getElem :
    ∀ (xs : List Insn) (k : Nat) (hk : k < xs.length) (lbl : String),
      xs[k] = .label lbl → lbl ∈ labelNames xs
  | .label n :: _, 0, _, _, h => by
    simp only [List.getElem_cons_zero, Insn.label.injEq] at h
    simp [labelNames, h]
  | i :: rest, k + 1, hk, lbl, h => by
    have hMem := mem_labelNames_of_getElem rest k (by simpa using hk) lbl (by simpa using h)
    cases i with
    | label _ => exact List.mem_cons_of_mem _ hMem
    | _ => exact hMem

theorem findLabelList_unique_at :
    ∀ (xs : List Insn), uniqueLabels (labelNames xs) = true →
      ∀ (k : Nat) (hk : k < xs.length) (lbl : String), xs[k] = .label lbl →
        findLabelList lbl xs = some k
  | [], _, _, hk, _, _ => by cases hk
  | i :: rest, hU, 0, _, lbl, h => by
    simp only [List.getElem_cons_zero] at h
    rw [h]
    simp [findLabelList]
  | i :: rest, hU, k + 1, hk, lbl, h => by
    have hk' : k < rest.length := by simpa using hk
    have hU' : uniqueLabels (labelNames rest) = true := by
      cases i with
      | label n =>
        simp only [labelNames, uniqueLabels, Bool.and_eq_true] at hU
        exact hU.2
      | _ => exact hU
    have hIH := findLabelList_unique_at rest hU' k hk' lbl (by simpa using h)
    cases i with
    | label n =>
      simp only [labelNames, uniqueLabels, Bool.and_eq_true, Bool.not_eq_true',
        List.contains_eq_mem, decide_eq_false_iff_not] at hU
      have hNe : (n == lbl) = false := beq_false_of_ne fun he => by
        subst he
        exact hU.1 (mem_labelNames_of_getElem rest k hk' _ (by simpa using h))
      simp [findLabelList, hNe, hIH]
    | _ => simp [findLabelList, hIH]

theorem findLabelList_some_is_label (lbl : String) :
    ∀ (xs : List Insn) (p : Nat), findLabelList lbl xs = some p →
      ∃ hp : p < xs.length, xs[p]'hp = .label lbl
  | [], _, h => by cases h
  | i :: rest, p, h => by
    cases i with
    | label n =>
      simp only [findLabelList] at h
      split at h
      · cases h
        rename_i hEq
        obtain rfl := beq_iff_eq.mp hEq
        exact ⟨Nat.zero_lt_succ _, rfl⟩
      · cases hR : findLabelList lbl rest with
        | none => simp [hR] at h
        | some q =>
          simp only [hR, Option.map_some, Option.some.injEq] at h
          subst h
          obtain ⟨hq, hLbl⟩ := findLabelList_some_is_label lbl rest q hR
          exact ⟨Nat.succ_lt_succ hq, hLbl⟩
    | _ =>
      simp only [findLabelList] at h
      cases hR : findLabelList lbl rest with
      | none => simp [hR] at h
      | some q =>
        simp only [hR, Option.map_some, Option.some.injEq] at h
        subst h
        obtain ⟨hq, hLbl⟩ := findLabelList_some_is_label lbl rest q hR
        exact ⟨Nat.succ_lt_succ hq, hLbl⟩

theorem findLabelList_cons_nonlabel (lbl : String) (i : Insn) (xs : List Insn)
    (hNL : ∀ s, i ≠ .label s) :
    findLabelList lbl (i :: xs) = (findLabelList lbl xs).map (· + 1) := by
  cases i with
  | label s => exact absurd rfl (hNL s)
  | _ => rfl

theorem labelNames_cons_nonlabel (i : Insn) (xs : List Insn) (hNL : ∀ s, i ≠ .label s) :
    labelNames (i :: xs) = labelNames xs := by
  cases i with
  | label s => exact absurd rfl (hNL s)
  | _ => rfl

def asJcc? : Insn → Option (JmpCond × String × (JmpCond → String → Insn))
  | .jccReg c d s l1 => some (c, l1, fun c' l' => .jccReg c' d s l')
  | .jccImm c d w l1 => some (c, l1, fun c' l' => .jccImm c' d w l')
  | _ => none

theorem asJcc_spec {i : Insn} {c : JmpCond} {l1 : String}
    {mk : JmpCond → String → Insn} (h : asJcc? i = some (c, l1, mk)) :
    (∀ s, i ≠ .label s) ∧ (∀ c' l' s, mk c' l' ≠ .label s) ∧
    (∀ insns p (s t : MachineState), t.regs = s.regs → ∃ lhs rhs,
      stepAt insns s i =
        (if evalJmpCond c lhs rhs then jumpTo insns s l1 else { s with pc := s.pc + 1 }) ∧
      ∀ c' l', stepAt p t (mk c' l') =
        if evalJmpCond c' lhs rhs then jumpTo p t l' else { t with pc := t.pc + 1 }) := by
  cases i with
  | jccReg _ d sr _ =>
    simp only [asJcc?, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, hMk⟩
    subst hMk
    exact ⟨fun _ => Insn.noConfusion, fun _ _ _ => Insn.noConfusion,
      fun _ _ s t hReg => ⟨s.regs d, s.regs sr, rfl, fun _ _ => by simp [stepAt, hReg]⟩⟩
  | jccImm _ d w _ =>
    simp only [asJcc?, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, hMk⟩
    subst hMk
    exact ⟨fun _ => Insn.noConfusion, fun _ _ _ => Insn.noConfusion,
      fun _ _ s t hReg => ⟨s.regs d, signExt32 w, rfl, fun _ _ => by simp [stepAt, hReg]⟩⟩
  | _ => cases h

def isBranchInv (i : Insn) (rest : List Insn) : Option Insn :=
  match asJcc? i with
  | none => none
  | some (c, l1, mk) =>
    match rest with
    | .ja l2 :: .label l1' :: _ => if l1 == l1' then c.invert.map fun inv => mk inv l2 else none
    | _ => none

theorem isBranchInv_elim {i j' : Insn} {rest : List Insn} (h : isBranchInv i rest = some j') :
    ∃ c inv l1 l2 mk tl,
      asJcc? i = some (c, l1, mk) ∧ rest = .ja l2 :: .label l1 :: tl ∧
      c.invert = some inv ∧ j' = mk inv l2 := by
  cases hA : asJcc? i with
  | none => simp [isBranchInv, hA] at h
  | some p =>
    rcases p with ⟨c, l1, mk⟩
    cases rest with
    | nil => simp [isBranchInv, hA] at h
    | cons x1 r1 =>
      cases x1 with
      | ja l2 =>
        cases r1 with
        | nil => simp [isBranchInv, hA] at h
        | cons x2 tl =>
          cases x2 with
          | label l1' =>
            simp only [isBranchInv, hA] at h
            split at h
            · rename_i hEq
              obtain rfl := beq_iff_eq.mp hEq
              cases hInv : c.invert with
              | none => simp [hInv] at h
              | some inv =>
                simp only [hInv, Option.map_some, Option.some.injEq] at h
                exact ⟨c, inv, l1, l2, mk, tl, rfl, rfl, hInv, h.symm⟩
            · cases h
          | _ => simp [isBranchInv, hA] at h
      | _ => simp [isBranchInv, hA] at h

def branchInvPassList : List Insn → List Insn
  | [] => []
  | i :: .ja l2 :: .label l1' :: tl =>
    match isBranchInv i (.ja l2 :: .label l1' :: tl) with
    | some j' => j' :: .label l1' :: branchInvPassList tl
    | none => i :: branchInvPassList (.ja l2 :: .label l1' :: tl)
  | i :: rest => i :: branchInvPassList rest

def branchInvPass (insns : Array Insn) : Array Insn :=
  (branchInvPassList insns.toList).toArray

def branchInvMapIdx : List Insn → Nat → Nat
  | [], _ => 0
  | _ :: _, 0 => 0
  | i :: rest, k + 1 =>
    match isBranchInv i rest with
    | none => 1 + branchInvMapIdx rest k
    | some _ => match k with | 0 => 0 | m + 1 => 1 + branchInvMapIdx rest.tail m

def branchMiddle : List Insn → Nat → Bool
  | [], _ => false
  | _ :: _, 0 => false
  | i :: rest, k + 1 =>
    match isBranchInv i rest with
    | none => branchMiddle rest k
    | some _ => match k with | 0 => true | m + 1 => branchMiddle rest.tail m

/-! ### 2. Verified Fallthrough Jump Elimination (`fallthroughPass_sound`) -/

def isFallthrough (i : Insn) (rest : List Insn) : Bool :=
  match i, rest with
  | .ja tgt, .label lbl :: _ => tgt == lbl
  | _, _ => false

private theorem isFallthrough_elim {i : Insn} {rest : List Insn} (h : isFallthrough i rest = true) :
    ∃ lbl tl, i = .ja lbl ∧ rest = .label lbl :: tl := by
  cases i with
  | ja tgt =>
    cases rest with
    | nil => cases h
    | cons nxt tl =>
      cases nxt with
      | label lbl =>
        simp only [isFallthrough, beq_iff_eq] at h
        subst h
        exact ⟨tgt, tl, rfl, rfl⟩
      | _ => cases h
  | _ => cases h

def fallthroughPassList : List Insn → List Insn
  | [] => []
  | i :: rest =>
    if isFallthrough i rest then fallthroughPassList rest else i :: fallthroughPassList rest

def fallthroughPass (insns : Array Insn) : Array Insn :=
  (fallthroughPassList insns.toList).toArray

def fallMapIdx : List Insn → Nat → Nat
  | [], _ => 0
  | _ :: _, 0 => 0
  | i :: rest, k + 1 =>
    if isFallthrough i rest then fallMapIdx rest k else 1 + fallMapIdx rest k

private theorem fallMapIdx_zero : ∀ xs, fallMapIdx xs 0 = 0
  | [] => rfl
  | _ :: _ => rfl

theorem fallthroughPassList_labelNames : ∀ xs, labelNames (fallthroughPassList xs) = labelNames xs
  | [] => rfl
  | i :: rest => by
    have hIH := fallthroughPassList_labelNames rest
    rw [fallthroughPassList]
    by_cases hF : isFallthrough i rest = true
    · obtain ⟨_, _, rfl, _⟩ := isFallthrough_elim hF
      simp only [hF, ↓reduceIte, labelNames]
      exact hIH
    · have hFf : isFallthrough i rest = false := Bool.eq_false_iff.mpr hF
      simp only [hFf, Bool.false_eq_true, ↓reduceIte]
      cases i with
      | label _ => exact congrArg (_ :: ·) hIH
      | _ => exact hIH

private theorem fallMapIdx_ge : ∀ xs k, xs.length ≤ k → fallMapIdx xs k = (fallthroughPassList xs).length
  | [], _, _ => rfl
  | _ :: _, 0, hk => by cases hk
  | i :: rest, k + 1, hk => by
    have hIH := fallMapIdx_ge rest k (by simpa using hk)
    rw [fallMapIdx, fallthroughPassList]
    by_cases hF : isFallthrough i rest = true
    · simp [hF, hIH]
    · have hFf : isFallthrough i rest = false := Bool.eq_false_iff.mpr hF
      simp [hFf, hIH, Nat.add_comm]

private theorem fallthroughPassList_findLabel (lbl : String) :
    ∀ xs, findLabelList lbl (fallthroughPassList xs) = (findLabelList lbl xs).map (fallMapIdx xs)
  | [] => rfl
  | i :: rest => by
    have hIH := fallthroughPassList_findLabel lbl rest
    rw [fallthroughPassList]
    by_cases hF : isFallthrough i rest = true
    · obtain ⟨tgt, tl, rfl, _⟩ := isFallthrough_elim hF
      simp only [hF, ↓reduceIte, findLabelList, Option.map_map]
      rw [hIH]
      cases findLabelList lbl rest with
      | none => rfl
      | some _ => simp [fallMapIdx, hF]
    · have hFf : isFallthrough i rest = false := Bool.eq_false_iff.mpr hF
      simp only [hFf, Bool.false_eq_true, ↓reduceIte]
      by_cases hLbl : ∃ n, i = .label n
      · obtain ⟨n, rfl⟩ := hLbl
        simp only [findLabelList]
        split
        · simp [fallMapIdx]
        · rw [hIH]
          cases findLabelList lbl rest with
          | none => rfl
          | some _ => simp [fallMapIdx, hFf, Nat.add_comm]
      · have hFR : findLabelList lbl (i :: rest) = (findLabelList lbl rest).map (· + 1) := by
          cases i with
          | label n => exact absurd ⟨n, rfl⟩ hLbl
          | _ => rfl
        have hFL : findLabelList lbl (i :: fallthroughPassList rest) =
            (findLabelList lbl (fallthroughPassList rest)).map (· + 1) := by
          cases i with
          | label n => exact absurd ⟨n, rfl⟩ hLbl
          | _ => rfl
        rw [hFR, hFL, hIH]
        cases findLabelList lbl rest with
        | none => rfl
        | some _ => simp [fallMapIdx, hFf, Nat.add_comm]

private theorem fallthroughPassList_step_spec :
    ∀ (xs : List Insn) (k : Nat) (hk : k < xs.length),
      (∃ (lbl : String) (hLt1 : k + 1 < xs.length),
        xs[k] = .ja lbl ∧ xs[k + 1]'hLt1 = .label lbl ∧ fallMapIdx xs (k + 1) = fallMapIdx xs k) ∨
      (∃ hLt : fallMapIdx xs k < (fallthroughPassList xs).length,
        (fallthroughPassList xs)[fallMapIdx xs k]'hLt = xs[k] ∧
        fallMapIdx xs (k + 1) = fallMapIdx xs k + 1)
  | [], _, hk => by cases hk
  | i :: rest, 0, hk => by
    by_cases hF : isFallthrough i rest = true
    · obtain ⟨lbl, tl, rfl, rfl⟩ := isFallthrough_elim hF
      refine Or.inl ⟨lbl, Nat.succ_lt_succ (Nat.zero_lt_succ _), rfl, rfl, ?_⟩
      simp [fallMapIdx, hF]
    · have hFf : isFallthrough i rest = false := Bool.eq_false_iff.mpr hF
      refine Or.inr ⟨?_, ?_, ?_⟩
      · simp [fallthroughPassList, hFf, fallMapIdx]
      · simp [fallthroughPassList, hFf, fallMapIdx]
      · simp [fallMapIdx, hFf, fallMapIdx_zero]
  | i :: rest, k + 1, hk => by
    have hk' : k < rest.length := by simpa using hk
    rcases fallthroughPassList_step_spec rest k hk' with
      ⟨l, hL1, hJ, hNx, hMap⟩ | ⟨hLt, hEl, hMap⟩
    · refine Or.inl ⟨l, Nat.succ_lt_succ hL1, by simpa using hJ, by simpa using hNx, ?_⟩
      rw [fallMapIdx, fallMapIdx]
      split
      · exact hMap
      · rw [hMap]
    · by_cases hF : isFallthrough i rest = true
      · refine Or.inr ⟨by simpa [fallthroughPassList, hF, fallMapIdx] using hLt,
          by simpa [fallthroughPassList, hF, fallMapIdx] using hEl,
          by simp [fallMapIdx, hF, hMap]⟩
      · have hFf : isFallthrough i rest = false := Bool.eq_false_iff.mpr hF
        have hLtS : fallMapIdx (i :: rest) (k + 1) < (fallthroughPassList (i :: rest)).length := by
          simp [fallthroughPassList, hFf, fallMapIdx]
          omega
        refine Or.inr ⟨hLtS, ?_, by simp [fallMapIdx, hFf, hMap, Nat.add_assoc]⟩
        simp only [fallthroughPassList, hFf, Bool.false_eq_true, ↓reduceIte, fallMapIdx,
          Nat.add_comm 1 _, List.getElem_cons_succ]
        exact hEl

private def SimFall (insns : Array Insn) (s t : MachineState) : Prop :=
  t.regs = s.regs ∧ t.mem = s.mem ∧ t.host = s.host ∧ t.rodataBase = s.rodataBase ∧
  t.status = s.status ∧
  t.frames = s.frames.map (fun fr => { fr with retPc := fallMapIdx insns.toList fr.retPc }) ∧
  (s.status = .running → t.pc = fallMapIdx insns.toList s.pc)

theorem fallthroughPass_sound (insns : Array Insn) (hU : uniqueLabels (labelNames insns.toList) = true)
    (rodata : ByteArray) (x : Input) (y : Output) :
    MachineHalts (fallthroughPass insns) rodata x y ↔ MachineHalts insns rodata x y := by
  symm
  refine bisim_halts_iff insns (fallthroughPass insns) rodata (SimFall insns)
    (fun x => ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => by simp [initState, fallMapIdx_zero]⟩)
    (fun _ _ hR => ⟨hR.2.2.2.2.1, fun _ => ⟨hR.1, hR.2.1, hR.2.2.1⟩⟩) ?_ x y
  intro s t hR hRun
  rcases hR with ⟨hReg, hMem, hHost, hRo, hSt, hFr, hPc⟩
  have hTpc := hPc hRun
  have hRunT : t.status = .running := hSt.trans hRun
  by_cases hLt : s.pc < insns.size
  · have hLtL : s.pc < insns.toList.length := by simpa using hLt
    rcases fallthroughPassList_step_spec insns.toList s.pc hLtL with
      ⟨lbl, hLt1, hJa, hLbl, hMap⟩ | ⟨hMLt, hMEq, hMap⟩
    · have hJa' : insns[s.pc] = .ja lbl := hJa
      have hFind : findLabelIdx insns lbl = some (s.pc + 1) :=
        findLabelList_unique_at insns.toList hU (s.pc + 1) hLt1 lbl hLbl
      have hStep1 : machineStep? insns rodata s = some { s with pc := s.pc + 1 } := by
        simp [machineStep?, hRun, hLt, stepAt, hJa', jumpTo, hFind]
      refine ⟨1, 0, Nat.le_refl _, fun _ => ⟨hLt, by simp [machineRun, hStep1]⟩, ?_⟩
      simp only [machineRun, hStep1]
      exact ⟨hReg, hMem, hHost, hRo, hSt, hFr, fun _ => by rw [hTpc, hMap]⟩
    · have hMLt' : t.pc < (fallthroughPass insns).size := by
        rw [hTpc]
        simpa [fallthroughPass] using hMLt
      have hTEl : (fallthroughPass insns)[t.pc]'hMLt' = insns[s.pc] := by
        have hEq0 : (fallthroughPass insns)[t.pc]'hMLt' =
            (fallthroughPassList insns.toList)[fallMapIdx insns.toList s.pc]'hMLt := by
          simp only [fallthroughPass]
          simp only [hTpc]
          rfl
        rw [hEq0, hMEq]
        rfl
      have hStepS : machineStep? insns rodata s = some (stepAt insns s insns[s.pc]) := by
        simp [machineStep?, hRun, hLt]
      have hStepT : machineStep? (fallthroughPass insns) rodata t =
          some (stepAt (fallthroughPass insns) t insns[s.pc]) := by
        simp [machineStep?, hRunT, hMLt', hTEl]
      refine ⟨1, 1, Nat.le_refl _, fun h => absurd h (by decide), ?_⟩
      simp only [machineRun, hStepS, hStepT]
      have hSuccPc : fallMapIdx insns.toList (s.pc + 1) = t.pc + 1 := by rw [hTpc, hMap]
      cases hI : insns[s.pc] with
      | ja tgt =>
        simp only [stepAt, jumpTo, fallthroughPass, findLabelIdx, fallthroughPassList_findLabel]
        cases findLabelList tgt insns.toList with
        | none => simp [SimFall, hReg, hMem, hHost, hRo, hFr]
        | some _ => simp [SimFall, hReg, hMem, hHost, hRo, hSt, hFr]
      | jccReg c d st tgt | jccImm c d _ tgt =>
        simp only [stepAt, hReg]
        split
        · simp only [jumpTo, fallthroughPass, findLabelIdx, fallthroughPassList_findLabel]
          cases findLabelList tgt insns.toList with
          | none => simp [SimFall, hReg, hMem, hHost, hRo, hFr]
          | some _ => simp [SimFall, hReg, hMem, hHost, hRo, hSt, hFr]
        · simp [SimFall, hMem, hHost, hRo, hSt, hFr, hSuccPc]
      | callLocal tgt =>
        simp only [stepAt, hFr, List.length_map]
        by_cases hDep : s.frames.length + 1 ≥ maxCallDepth
        · simp [hDep, SimFall, hReg, hMem, hHost, hRo]
        · simp only [hDep, ↓reduceIte, fallthroughPass, findLabelIdx, fallthroughPassList_findLabel]
          cases findLabelList tgt insns.toList with
          | none => simp [SimFall, hReg, hMem, hHost, hRo]
          | some _ => simp [pushFrame, SimFall, hReg, hMem, hHost, hRo, hSt, hFr, hSuccPc]
      | callSyscall sym =>
        simp only [stepAt, callSyscall, hReg, hMem, hHost]
        split
        · simp [SimFall, hRo, hFr]
        · simp [SimFall, hRo, hSt, hFr, hSuccPc]
      | exit =>
        simp only [stepAt]
        cases hSFr : s.frames with
        | nil => simp [hSFr, hFr, SimFall, hReg, hMem, hHost, hRo]
        | cons _ _ => simp [hSFr, hFr, popFrame, SimFall, hReg, hMem, hHost, hRo, hSt]
      | label _ | alu64Reg _ _ _ | alu64Imm _ _ _ | alu32Reg _ _ _ | alu32Imm _ _ _ | neg64 _
      | lddw _ _ | lddwRodata _ _ | ldx _ _ _ _ | stx _ _ _ _ | stImm _ _ _ _ =>
        dsimp only [stepAt]
        simp only [applyStraight, hReg, hMem, hRo]
        cases execInsnChecked _ { regs := s.regs, mem := s.mem, rodataBase := s.rodataBase } with
        | error _ => simp [SimFall, hHost, hFr]
        | ok _ => simp [SimFall, hHost, hFr, hSuccPc]
  · have hGe : insns.toList.length ≤ s.pc := by simpa using Nat.le_of_not_lt hLt
    have hTge : ¬ (t.pc < (fallthroughPass insns).size) := by
      rw [hTpc, fallMapIdx_ge _ _ hGe]
      simp [fallthroughPass]
    refine ⟨1, 1, Nat.le_refl _, fun h => absurd h (by decide), ?_⟩
    simp [machineRun, machineStep?, hRun, hRunT, hLt, hTge, SimFall, hReg, hMem, hHost, hRo, hFr]

end LeanSVM.SBPF.PeepholeControl

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM
  (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.SBPF.PeepholeControl.")