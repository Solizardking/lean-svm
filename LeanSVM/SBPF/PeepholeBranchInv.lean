/-
  LeanSVM.SBPF.PeepholeBranchInv — Verified branch-over-jump inversion (`branchInvPass_sound`).
-/
import LeanSVM.SBPF.PeepholeControl

set_option autoImplicit false

namespace LeanSVM.SBPF.PeepholeBranchInv

open LeanSVM LeanSVM.SBPF
open LeanSVM.Compiler.Proofs LeanSVM.Compiler.ProgramMachine LeanSVM.Compiler.LowerObservation
open LeanSVM.SBPF.AssembleBridge LeanSVM.SBPF.PeepholeBisim LeanSVM.SBPF.PeepholeControl

/-! ### 1. Branch-Inversion Unfolding & Label-Preservation Lemmas -/

private theorem branchInvMapIdx_zero : ∀ xs, branchInvMapIdx xs 0 = 0
  | [] => rfl
  | _ :: _ => rfl

private theorem branchMiddle_zero : ∀ xs, branchMiddle xs 0 = false
  | [] => rfl
  | _ :: _ => rfl

private theorem branchInvPassList_cons_none {i : Insn} {rest : List Insn} (h : isBranchInv i rest = none) :
    branchInvPassList (i :: rest) = i :: branchInvPassList rest := by
  cases rest with
  | nil => rfl
  | cons x1 r1 =>
    cases x1 with
    | ja l2 =>
      cases r1 with
      | nil => rfl
      | cons x2 tl =>
        cases x2 with
        | label l1' => simp [branchInvPassList, h]
        | _ => rfl
    | _ => rfl

private theorem branchInv_cons_none_idx (i : Insn) (rest : List Insn) (h : isBranchInv i rest = none) (k : Nat) :
    branchInvMapIdx (i :: rest) (k + 1) = 1 + branchInvMapIdx rest k ∧
    branchMiddle (i :: rest) (k + 1) = branchMiddle rest k := by
  refine ⟨?_, ?_⟩
  · conv =>
      lhs
      unfold branchInvMapIdx
    simp [h]
  · conv =>
      lhs
      unfold branchMiddle
    simp [h]

private theorem branchInv_cons_some {i j' : Insn} {l1 l2 : String} {tl : List Insn}
    (h : isBranchInv i (.ja l2 :: .label l1 :: tl) = some j') :
    branchInvPassList (i :: .ja l2 :: .label l1 :: tl) = j' :: .label l1 :: branchInvPassList tl ∧
    branchInvMapIdx (i :: .ja l2 :: .label l1 :: tl) 1 = 0 ∧
    branchInvMapIdx (i :: .ja l2 :: .label l1 :: tl) 2 = 1 ∧
    (∀ m, branchInvMapIdx (i :: .ja l2 :: .label l1 :: tl) (m + 3) = 2 + branchInvMapIdx tl m) ∧
    branchMiddle (i :: .ja l2 :: .label l1 :: tl) 1 = true ∧
    branchMiddle (i :: .ja l2 :: .label l1 :: tl) 2 = false ∧
    ∀ m, branchMiddle (i :: .ja l2 :: .label l1 :: tl) (m + 3) = branchMiddle tl m := by
  have hL : isBranchInv (.label l1) tl = none := rfl
  refine ⟨by simp [branchInvPassList, h],
    by simp [branchInvMapIdx, h], by simp [branchInvMapIdx, h, branchInvMapIdx_zero], fun m => ?_,
    by simp [branchMiddle, h], by simp [branchMiddle, h, branchMiddle_zero], fun m => ?_⟩
  · rw [show m + 3 = Nat.succ (Nat.succ (Nat.succ m)) from rfl]
    simp only [branchInvMapIdx, h, List.tail_cons]
    rw [(branchInv_cons_none_idx (.label l1) tl hL m).1]
    omega
  · rw [show m + 3 = Nat.succ (Nat.succ (Nat.succ m)) from rfl]
    simp only [branchMiddle, h, List.tail_cons]
    rw [(branchInv_cons_none_idx (.label l1) tl hL m).2]

private theorem branchMiddle_true_is_ja :
    ∀ (xs : List Insn) (k : Nat) (hk : k < xs.length),
      branchMiddle xs k = true → ∃ l2, xs[k] = .ja l2
  | [], _, hk, _ => by cases hk
  | _ :: _, 0, _, h => by cases h
  | i :: rest, k + 1, hk, h => by
    cases hB : isBranchInv i rest with
    | none =>
      rw [(branchInv_cons_none_idx i rest hB k).2] at h
      exact branchMiddle_true_is_ja rest k (by simpa using hk) h
    | some j' =>
      obtain ⟨_, _, l1, l2, _, tl, _, rfl, _, _⟩ := isBranchInv_elim hB
      obtain ⟨_, _, _, _, _, h2, h3⟩ := branchInv_cons_some hB
      cases k with
      | zero => exact ⟨l2, rfl⟩
      | succ m =>
        cases m with
        | zero =>
          rw [h2] at h
          cases h
        | succ n =>
          rw [h3 n] at h
          exact branchMiddle_true_is_ja tl n (by simpa using hk) h

private theorem branchMiddle_false_of_findLabel (xs : List Insn) (tgt : String) (p : Nat)
    (hF : findLabelList tgt xs = some p) : branchMiddle xs p = false := by
  obtain ⟨hp, hLbl⟩ := findLabelList_some_is_label tgt xs p hF
  cases hM : branchMiddle xs p with
  | false => rfl
  | true =>
    obtain ⟨_, hJa⟩ := branchMiddle_true_is_ja xs p hp hM
    rw [hLbl] at hJa
    cases hJa

private theorem len3_le {α : Type _} {a b c : α} {tl : List α} {n : Nat}
    (h : (a :: b :: c :: tl).length ≤ n + 1) : tl.length ≤ n := by
  simp at h
  omega

private theorem branchInvPassList_labelNames_aux :
    ∀ (n : Nat) (xs : List Insn), xs.length ≤ n → labelNames (branchInvPassList xs) = labelNames xs
  | _, [], _ => by
    unfold branchInvPassList
    rfl
  | 0, _ :: _, hn => by cases hn
  | n + 1, i :: rest, hn => by
    cases hB : isBranchInv i rest with
    | none =>
      rw [branchInvPassList_cons_none hB]
      have hIH := branchInvPassList_labelNames_aux n rest (by simpa using hn)
      cases i with | label _ => exact congrArg (_ :: ·) hIH | _ => exact hIH
    | some j' =>
      obtain ⟨_, inv, l1, l2, mk, tl, hA, rfl, _, rfl⟩ := isBranchInv_elim hB
      obtain ⟨hNi, hNj, _⟩ := asJcc_spec hA
      obtain ⟨hP, _⟩ := branchInv_cons_some hB
      rw [hP, labelNames_cons_nonlabel _ _ (hNj inv l2), labelNames_cons_nonlabel _ _ hNi]
      simp [labelNames, branchInvPassList_labelNames_aux n tl (len3_le hn)]

theorem branchInvPassList_labelNames (xs : List Insn) : labelNames (branchInvPassList xs) = labelNames xs :=
  branchInvPassList_labelNames_aux xs.length xs (Nat.le_refl _)

private theorem branchInvMapIdx_ge_aux :
    ∀ (n : Nat) (xs : List Insn) (k : Nat), xs.length ≤ n → xs.length ≤ k →
      branchInvMapIdx xs k = (branchInvPassList xs).length
  | _, [], _, _, _ => by
    unfold branchInvPassList
    simp [branchInvMapIdx]
  | 0, _ :: _, _, hn, _ => by cases hn
  | _, _ :: _, 0, _, hk => by cases hk
  | n + 1, i :: rest, k + 1, hn, hk => by
    cases hB : isBranchInv i rest with
    | none =>
      rw [branchInvPassList_cons_none hB, (branchInv_cons_none_idx i rest hB k).1,
        branchInvMapIdx_ge_aux n rest k (by simpa using hn) (by simpa using hk)]
      simp only [List.length_cons]
      omega
    | some j' =>
      obtain ⟨_, _, l1, l2, _, tl, _, rfl, _, _⟩ := isBranchInv_elim hB
      obtain ⟨hP, _, _, h3, _⟩ := branchInv_cons_some hB
      cases k with
      | zero => simp at hk
      | succ m =>
        cases m with
        | zero => simp at hk
        | succ q =>
          rw [hP, h3 q, branchInvMapIdx_ge_aux n tl q (len3_le hn) (by simpa using hk)]
          simp only [List.length_cons]
          omega

private theorem branchInvPassList_findLabel_aux (lbl : String) :
    ∀ (n : Nat) (xs : List Insn), xs.length ≤ n →
      findLabelList lbl (branchInvPassList xs) = (findLabelList lbl xs).map (branchInvMapIdx xs)
  | _, [], _ => by
    unfold branchInvPassList
    rfl
  | 0, _ :: _, hn => by cases hn
  | n + 1, i :: rest, hn => by
    cases hB : isBranchInv i rest with
    | none =>
      rw [branchInvPassList_cons_none hB]
      have hIH := branchInvPassList_findLabel_aux lbl n rest (by simpa using hn)
      by_cases hLbl : ∃ s, i = .label s
      · obtain ⟨s, rfl⟩ := hLbl
        simp only [findLabelList]
        split
        · simp [branchInvMapIdx]
        · rw [hIH]
          cases findLabelList lbl rest with
          | none => rfl
          | some p => simp [(branchInv_cons_none_idx (.label s) rest hB p).1, Nat.add_comm]
      · have hNL : ∀ s, i ≠ .label s := fun s hs => hLbl ⟨s, hs⟩
        rw [findLabelList_cons_nonlabel lbl _ _ hNL, findLabelList_cons_nonlabel lbl _ _ hNL, hIH]
        cases findLabelList lbl rest with
        | none => rfl
        | some p => simp [(branchInv_cons_none_idx i rest hB p).1, Nat.add_comm]
    | some j' =>
      obtain ⟨_, inv, l1, l2, mk, tl, hA, rfl, _, rfl⟩ := isBranchInv_elim hB
      obtain ⟨hNi, hNj, _⟩ := asJcc_spec hA
      obtain ⟨hP, _, h2, h3, _⟩ := branchInv_cons_some hB
      rw [hP, findLabelList_cons_nonlabel lbl (mk inv l2) _ (hNj inv l2),
        findLabelList_cons_nonlabel lbl i _ hNi]
      simp only [findLabelList, Option.map_map]
      split
      · simp [h2]
      · rw [branchInvPassList_findLabel_aux lbl n tl (len3_le hn)]
        cases findLabelList lbl tl with
        | none => rfl
        | some m =>
          simp only [Option.map_some, Function.comp_apply]
          exact congrArg some (by
            rw [show (m + 1) + 1 + 1 = m + 3 from rfl, h3 m]
            omega)

/-! ### 2. Step Specification & Universal Soundness (`branchInvPass_sound`) -/

private theorem branchInvPassList_step_spec_aux :
    ∀ (n : Nat) (xs : List Insn) (k : Nat), xs.length ≤ n → ∀ (hk : k < xs.length),
      branchMiddle xs k = false →
      (∃ c inv l1 l2 mk, ∃ (hLt1 : k + 1 < xs.length) (hLt2 : k + 2 < xs.length)
          (hMLt : branchInvMapIdx xs k < (branchInvPassList xs).length),
        asJcc? (xs[k]'hk) = some (c, l1, mk) ∧
        xs[k + 1]'hLt1 = .ja l2 ∧ xs[k + 2]'hLt2 = .label l1 ∧ c.invert = some inv ∧
        (branchInvPassList xs)[branchInvMapIdx xs k]'hMLt = mk inv l2 ∧
        branchInvMapIdx xs (k + 2) = branchInvMapIdx xs k + 1 ∧ branchMiddle xs (k + 2) = false) ∨
      (∃ hMLt : branchInvMapIdx xs k < (branchInvPassList xs).length,
        (branchInvPassList xs)[branchInvMapIdx xs k]'hMLt = xs[k]'hk ∧
        branchInvMapIdx xs (k + 1) = branchInvMapIdx xs k + 1 ∧ branchMiddle xs (k + 1) = false)
  | _, [], _, _, hk, _ => by cases hk
  | 0, _ :: _, _, hn, _, _ => by cases hn
  | n + 1, i :: rest, 0, _, _, _ => by
    cases hB : isBranchInv i rest with
    | none =>
      rw [branchInvPassList_cons_none hB]
      exact Or.inr ⟨by simp [branchInvMapIdx], by simp [branchInvMapIdx],
        by simp [(branchInv_cons_none_idx i rest hB 0).1, branchInvMapIdx_zero],
        by simp [(branchInv_cons_none_idx i rest hB 0).2, branchMiddle_zero]⟩
    | some j' =>
      obtain ⟨c, inv, l1, l2, mk, tl, hA, rfl, hInv, rfl⟩ := isBranchInv_elim hB
      obtain ⟨hP, _, hM2, _, _, hMid2, _⟩ := branchInv_cons_some hB
      rw [hP]
      exact Or.inl ⟨c, inv, l1, l2, mk, Nat.succ_lt_succ (Nat.zero_lt_succ _),
        Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _)), by simp [branchInvMapIdx],
        hA, rfl, rfl, hInv, by simp [branchInvMapIdx], by simpa [branchInvMapIdx] using hM2, hMid2⟩
  | n + 1, i :: rest, k + 1, hn, hk, hMid => by
    cases hB : isBranchInv i rest with
    | none =>
      rw [branchInvPassList_cons_none hB]
      have ⟨hN1, hN2⟩ := branchInv_cons_none_idx i rest hB k
      have ⟨hS1, hS2⟩ := branchInv_cons_none_idx i rest hB (k + 1)
      rw [hN2] at hMid
      rcases branchInvPassList_step_spec_aux n rest k (by simpa using hn) (by simpa using hk) hMid with
        ⟨c, inv, l1, l2, mk, hL1, hL2, hMLt, hA, hJ1, hLb2, hInv, hTgt, hM2, hMid2⟩ |
        ⟨hMLt, hEl, hMap, hMid1⟩
      · refine Or.inl ⟨c, inv, l1, l2, mk, Nat.succ_lt_succ hL1, Nat.succ_lt_succ hL2,
          by rw [hN1, List.length_cons]
             omega,
          by simpa using hA, by simpa using hJ1, by simpa using hLb2, hInv,
          by simp only [hN1, Nat.add_comm 1 _, List.getElem_cons_succ]
             exact hTgt,
          by simpa [hN1, (branchInv_cons_none_idx i rest hB (k + 2)).1, Nat.add_assoc] using hM2,
          by simpa [(branchInv_cons_none_idx i rest hB (k + 2)).2] using hMid2⟩
      · refine Or.inr ⟨by rw [hN1, List.length_cons]
                          omega,
          by simp only [hN1, Nat.add_comm 1 _, List.getElem_cons_succ]
             exact hEl,
          by simp [hN1, hS1, hMap, Nat.add_assoc], by simpa [hS2] using hMid1⟩
    | some j' =>
      obtain ⟨_, _, l1, l2, _, tl, _, rfl, _, _⟩ := isBranchInv_elim hB
      obtain ⟨hP, _, hM2, hM3, hMid1, _, hMid3⟩ := branchInv_cons_some hB
      rw [hP]
      match k with
      | 0 =>
        rw [hMid1] at hMid
        cases hMid
      | 1 =>
        refine Or.inr ⟨by simp [hM2], by simp [hM2],
          by simpa [hM2, branchInvMapIdx_zero] using hM3 0, by simpa [branchMiddle_zero] using hMid3 0⟩
      | q + 2 =>
        rw [hMid3 q] at hMid
        rcases branchInvPassList_step_spec_aux n tl q (len3_le hn) (by simpa using hk) hMid with
          ⟨c', inv', l1', l2', mk', hL1, hL2, hMLt, hA, hJ1, hLb2, hInv', hTgt, hMap2, hMid2⟩ |
          ⟨hMLt, hEl, hMap, hMid1'⟩
        · refine Or.inl ⟨c', inv', l1', l2', mk',
            Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ hL1)),
            Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ hL2)),
            by rw [hM3 q, List.length_cons, List.length_cons]
               omega,
            by simpa using hA, by simpa using hJ1, by simpa using hLb2, hInv',
            by simp only [hM3 q, Nat.add_comm 2 _, List.getElem_cons_succ]
               exact hTgt,
            by simpa [hM3 q, hM3 (q + 2), Nat.add_assoc] using hMap2,
            by simpa [hMid3 (q + 2)] using hMid2⟩
        · refine Or.inr ⟨by rw [hM3 q, List.length_cons, List.length_cons]
                            omega,
            by simp only [hM3 q, Nat.add_comm 2 _, List.getElem_cons_succ]
               exact hEl,
            by simp [hM3 q, hM3 (q + 1), hMap, Nat.add_assoc], by simpa [hMid3 (q + 1)] using hMid1'⟩

private def SimBranchInv (insns : Array Insn) (s t : MachineState) : Prop :=
  t.regs = s.regs ∧ t.mem = s.mem ∧ t.host = s.host ∧ t.rodataBase = s.rodataBase ∧
  t.status = s.status ∧ (∀ fr ∈ s.frames, branchMiddle insns.toList fr.retPc = false) ∧
  t.frames = s.frames.map (fun fr => { fr with retPc := branchInvMapIdx insns.toList fr.retPc }) ∧
  (s.status = .running → branchMiddle insns.toList s.pc = false ∧ t.pc = branchInvMapIdx insns.toList s.pc)

private theorem jumpTo_branchInv_sim (insns : Array Insn) (s t : MachineState)
    (hReg : t.regs = s.regs) (hMem : t.mem = s.mem) (hHost : t.host = s.host)
    (hRo : t.rodataBase = s.rodataBase) (hSt : t.status = s.status)
    (hFrM : ∀ fr ∈ s.frames, branchMiddle insns.toList fr.retPc = false)
    (hFr : t.frames = s.frames.map fun fr => { fr with retPc := branchInvMapIdx insns.toList fr.retPc })
    (tgt : String) : SimBranchInv insns (jumpTo insns s tgt) (jumpTo (branchInvPass insns) t tgt) := by
  simp only [jumpTo, branchInvPass, findLabelIdx,
    branchInvPassList_findLabel_aux tgt insns.toList.length insns.toList (Nat.le_refl _)]
  cases hF : findLabelList tgt insns.toList with
  | none =>
    simp only [Option.map_none]
    exact ⟨hReg, hMem, hHost, hRo, rfl, hFrM, hFr, fun h => by cases h⟩
  | some p =>
    have hMidP := branchMiddle_false_of_findLabel insns.toList tgt p hF
    simp only [Option.map_some]
    exact ⟨hReg, hMem, hHost, hRo, hSt, hFrM, hFr, fun _ => ⟨hMidP, rfl⟩⟩

theorem branchInvPass_sound (insns : Array Insn) (hU : uniqueLabels (labelNames insns.toList) = true)
    (rodata : ByteArray) (x : Input) (y : Output) :
    MachineHalts (branchInvPass insns) rodata x y ↔ MachineHalts insns rodata x y := by
  symm
  refine bisim_halts_iff insns (branchInvPass insns) rodata (SimBranchInv insns)
    (fun x => ⟨rfl, rfl, rfl, rfl, rfl, (fun _ h => by cases h), rfl,
      fun _ => ⟨by simp [initState, branchMiddle_zero], by simp [initState, branchInvMapIdx_zero]⟩⟩)
    (fun _ _ hR => ⟨hR.2.2.2.2.1, fun _ => ⟨hR.1, hR.2.1, hR.2.2.1⟩⟩) ?_ x y
  intro s t hR hRun
  rcases hR with ⟨hReg, hMem, hHost, hRo, hSt, hFrM, hFr, hPc⟩
  obtain ⟨hMidS, hTpc⟩ := hPc hRun
  have hRunT : t.status = .running := hSt.trans hRun
  by_cases hLt : s.pc < insns.size
  · have hLtL : s.pc < insns.toList.length := by simpa using hLt
    rcases branchInvPassList_step_spec_aux insns.toList.length insns.toList s.pc (Nat.le_refl _) hLtL hMidS with
      ⟨c, inv, l1, l2, mk, hLt1, hLt2, hMLt, hA, hJa, hLbl, hInv, hTgt, hMap2, hMid2⟩ |
      ⟨hMLt, hMEq, hMap1, hMid1⟩
    · have hMLt' : t.pc < (branchInvPass insns).size := by simpa [branchInvPass, hTpc] using hMLt
      have hTEl : (branchInvPass insns)[t.pc]'hMLt' = mk inv l2 := by simpa [branchInvPass, hTpc] using hTgt
      have hFind1 : findLabelIdx insns l1 = some (s.pc + 2) :=
        findLabelList_unique_at insns.toList hU (s.pc + 2) hLt2 l1 hLbl
      obtain ⟨_, _, hJcc⟩ := asJcc_spec hA
      obtain ⟨lhs, rhs, hStepS, hStepT⟩ := hJcc insns (branchInvPass insns) s t hReg
      have hStepS' : stepAt insns s insns[s.pc] =
          if evalJmpCond c lhs rhs then jumpTo insns s l1 else { s with pc := s.pc + 1 } := hStepS
      have hInvS := JmpCond.invert_sound c inv lhs rhs hInv
      by_cases hC : evalJmpCond c lhs rhs = true
      · have hCf : evalJmpCond inv lhs rhs = false := by simp [hInvS, hC]
        have hS1 : machineStep? insns rodata s = some { s with pc := s.pc + 2 } := by
          simp [machineStep?, hRun, hLt, hStepS', hC, jumpTo, hFind1]
        have hT1 : machineStep? (branchInvPass insns) rodata t = some { t with pc := t.pc + 1 } := by
          simp [machineStep?, hRunT, hMLt', hTEl, hStepT inv l2, hCf]
        refine ⟨1, 1, Nat.le_refl _, fun h => absurd h (by decide), ?_⟩
        simp only [machineRun, hS1, hT1]
        exact ⟨hReg, hMem, hHost, hRo, hSt, hFrM, hFr, fun _ => ⟨hMid2, by rw [hTpc, hMap2]⟩⟩
      · have hCf : evalJmpCond c lhs rhs = false := Bool.eq_false_iff.mpr hC
        have hCt : evalJmpCond inv lhs rhs = true := by simp [hInvS, hCf]
        have hS1 : machineStep? insns rodata s = some { s with pc := s.pc + 1 } := by
          simp [machineStep?, hRun, hLt, hStepS', hCf]
        have hS2 : machineStep? insns rodata { s with pc := s.pc + 1 } =
            some (jumpTo insns { s with pc := s.pc + 1 } l2) := by
          have hLt1' : s.pc + 1 < insns.size := by simpa using hLt1
          have hJa' : insns[s.pc + 1]'hLt1' = .ja l2 := hJa
          simp [machineStep?, hRun, hLt1', stepAt, hJa']
        have hT1 : machineStep? (branchInvPass insns) rodata t =
            some (jumpTo (branchInvPass insns) t l2) := by
          simp [machineStep?, hRunT, hMLt', hTEl, hStepT inv l2, hCt]
        refine ⟨2, 1, by omega, fun h => absurd h (by decide), ?_⟩
        simp only [machineRun, hS1, hS2, hT1]
        exact jumpTo_branchInv_sim insns { s with pc := s.pc + 1 } t hReg hMem hHost hRo hSt hFrM hFr l2
    · have hMLt' : t.pc < (branchInvPass insns).size := by simpa [branchInvPass, hTpc] using hMLt
      have hTEl : (branchInvPass insns)[t.pc]'hMLt' = insns[s.pc] := by simpa [branchInvPass, hTpc] using hMEq
      refine ⟨1, 1, Nat.le_refl _, fun h => absurd h (by decide), ?_⟩
      simp only [machineRun, machineStep?, hRun, hRunT, hLt, hMLt', hTEl, ↓reduceDIte]
      have hSuccPc : t.pc + 1 = branchInvMapIdx insns.toList (s.pc + 1) := by rw [hTpc, hMap1]
      cases hI : insns[s.pc] with
      | ja tgt => exact jumpTo_branchInv_sim insns s t hReg hMem hHost hRo hSt hFrM hFr tgt
      | jccReg c d st tgt | jccImm c d _ tgt =>
        simp only [stepAt, hReg]
        split
        · exact jumpTo_branchInv_sim insns s t hReg hMem hHost hRo hSt hFrM hFr tgt
        · exact ⟨rfl, hMem, hHost, hRo, hSt, hFrM, hFr, fun _ => ⟨hMid1, hSuccPc⟩⟩
      | callLocal tgt =>
        simp only [stepAt, hFr, List.length_map]
        by_cases hDep : s.frames.length + 1 ≥ maxCallDepth
        · simp only [hDep, ↓reduceIte]
          exact ⟨hReg, hMem, hHost, hRo, rfl, hFrM, rfl, fun h => by cases h⟩
        · simp only [hDep, ↓reduceIte, branchInvPass, findLabelIdx,
            branchInvPassList_findLabel_aux tgt insns.toList.length insns.toList (Nat.le_refl _)]
          cases hF : findLabelList tgt insns.toList with
          | none =>
            simp only [Option.map_none]
            exact ⟨hReg, hMem, hHost, hRo, rfl, hFrM, rfl, fun h => by cases h⟩
          | some p =>
            have hMidP := branchMiddle_false_of_findLabel insns.toList tgt p hF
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
          have hFrTl : ∀ fr' ∈ tl, branchMiddle insns.toList fr'.retPc = false :=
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
  · have hTge : ¬ (t.pc < (branchInvPass insns).size) := by
      rw [hTpc, branchInvMapIdx_ge_aux insns.toList.length insns.toList s.pc (Nat.le_refl _)
        (by simpa using Nat.le_of_not_lt hLt)]
      simp [branchInvPass]
    refine ⟨1, 1, Nat.le_refl _, fun h => absurd h (by decide), ?_⟩
    simp only [machineRun, machineStep?, hRun, hRunT, hLt, hTge, ↓reduceDIte]
    exact ⟨hReg, hMem, hHost, hRo, rfl, hFrM, hFr, fun h => by cases h⟩

end LeanSVM.SBPF.PeepholeBranchInv

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM
  (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.SBPF.PeepholeBranchInv.")
