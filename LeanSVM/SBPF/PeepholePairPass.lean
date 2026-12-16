/-
  LeanSVM.SBPF.PeepholePairPass — List pass definitions, label preservation,
  index mapping, and step specification for `straightPairPass`.
-/
import LeanSVM.SBPF.PeepholePair

set_option autoImplicit false

namespace LeanSVM.SBPF.PeepholePairPass

open LeanSVM LeanSVM.SBPF
open LeanSVM.Compiler.Proofs LeanSVM.Compiler.ProgramMachine
open LeanSVM.SBPF.AssembleBridge LeanSVM.SBPF.PeepholeControl LeanSVM.SBPF.PeepholePair

/-! ### 1. List Pass, Index Map & Middle-Instruction Marker -/

def pairHead (i : Insn) : List Insn → Option (List Insn)
  | b :: _ => straightPairRewrite i b
  | [] => none

theorem pairHead_elim {i : Insn} {rest out : List Insn} (h : pairHead i rest = some out) :
    ∃ b tl, rest = b :: tl ∧ straightPairRewrite i b = some out := by
  cases rest with
  | nil => cases h
  | cons b tl => exact ⟨b, tl, rfl, h⟩

def straightPairPassList : List Insn → List Insn
  | [] => []
  | i :: rest =>
    match rest with
    | [] => [i]
    | b :: tl =>
      match straightPairRewrite i b with
      | some out => out ++ straightPairPassList tl
      | none => i :: straightPairPassList (b :: tl)

def straightPairPass (insns : Array Insn) : Array Insn :=
  (straightPairPassList insns.toList).toArray

def pairMapIdx : List Insn → Nat → Nat
  | [], _ => 0
  | _ :: _, 0 => 0
  | i :: rest, k + 1 =>
    match pairHead i rest with
    | none => 1 + pairMapIdx rest k
    | some out => match k with | 0 => 0 | m + 1 => out.length + pairMapIdx rest.tail m

def pairMiddle : List Insn → Nat → Bool
  | [], _ => false
  | _ :: _, 0 => false
  | i :: rest, k + 1 =>
    match pairHead i rest with
    | none => pairMiddle rest k
    | some _ => match k with | 0 => true | m + 1 => pairMiddle rest.tail m

theorem pairMapIdx_zero : ∀ xs, pairMapIdx xs 0 = 0
  | [] => rfl
  | _ :: _ => rfl

theorem pairMiddle_zero : ∀ xs, pairMiddle xs 0 = false
  | [] => rfl
  | _ :: _ => rfl

private theorem pair_cons_none {i : Insn} {rest : List Insn} (h : pairHead i rest = none) (k : Nat) :
    straightPairPassList (i :: rest) = i :: straightPairPassList rest ∧
    pairMapIdx (i :: rest) (k + 1) = 1 + pairMapIdx rest k ∧
    pairMiddle (i :: rest) (k + 1) = pairMiddle rest k := by
  refine ⟨?_, ?_, ?_⟩
  · cases rest with
    | nil => rfl
    | cons b tl =>
      simp only [pairHead] at h
      simp [straightPairPassList, h]
  · conv =>
      lhs
      unfold pairMapIdx
    simp [h]
  · conv =>
      lhs
      unfold pairMiddle
    simp [h]

private theorem pair_cons_some {i b : Insn} {tl out : List Insn}
    (h : pairHead i (b :: tl) = some out) :
    straightPairPassList (i :: b :: tl) = out ++ straightPairPassList tl ∧
    pairMapIdx (i :: b :: tl) 1 = 0 ∧
    (∀ m, pairMapIdx (i :: b :: tl) (m + 2) = out.length + pairMapIdx tl m) ∧
    pairMiddle (i :: b :: tl) 1 = true ∧
    ∀ m, pairMiddle (i :: b :: tl) (m + 2) = pairMiddle tl m := by
  refine ⟨by
      simp only [pairHead] at h
      simp [straightPairPassList, h],
    by simp [pairMapIdx, h], fun m => ?_, by simp [pairMiddle, h], fun m => ?_⟩
  · rw [show m + 2 = (m + 1) + 1 from rfl]
    conv =>
      lhs
      unfold pairMapIdx
    simp [h]
  · rw [show m + 2 = (m + 1) + 1 from rfl]
    conv =>
      lhs
      unfold pairMiddle
    simp [h]

/-! ### 2. Label Preservation & Index Mapping -/

private theorem labelNames_append : ∀ xs ys, labelNames (xs ++ ys) = labelNames xs ++ labelNames ys
  | [], _ => rfl
  | i :: xs, ys => by
    have hIH := labelNames_append xs ys
    cases i with
    | label _ => exact congrArg (_ :: ·) hIH
    | _ => exact hIH

private theorem labelNames_straight : ∀ xs, (∀ i ∈ xs, isStraightNoControl i = true) → labelNames xs = []
  | [], _ => rfl
  | i :: xs, h => by
    have hI := h i (by simp)
    have hRest := labelNames_straight xs (fun x hx => h x (by simp [hx]))
    rw [labelNames_cons_nonlabel i xs (isStraightNoControl_ne_label hI)]
    exact hRest

private theorem findLabelList_append_straight (lbl : String) :
    ∀ xs ys, (∀ i ∈ xs, isStraightNoControl i = true) →
      findLabelList lbl (xs ++ ys) = (findLabelList lbl ys).map (· + xs.length)
  | [], ys, _ => by simp
  | i :: xs, ys, h => by
    have hI := h i (by simp)
    have hRest := findLabelList_append_straight lbl xs ys (fun x hx => h x (by simp [hx]))
    rw [List.cons_append, findLabelList_cons_nonlabel lbl i (xs ++ ys) (isStraightNoControl_ne_label hI), hRest]
    cases findLabelList lbl ys with
    | none => rfl
    | some p =>
      simp only [Option.map_some, List.length_cons]
      exact congrArg some (Nat.add_assoc p xs.length 1).symm

private def dummyMach : MachState :=
  { regs := fun _ => 0, mem := fun _ => 0, rodataBase := 0 }

private theorem pairMiddle_true_is_straight :
    ∀ (xs : List Insn) (k : Nat) (hk : k < xs.length),
      pairMiddle xs k = true → isStraightNoControl (xs[k]'hk) = true
  | [], _, hk, _ => by cases hk
  | _ :: _, 0, _, h => by cases h
  | i :: rest, k + 1, hk, h => by
    cases hP : pairHead i rest with
    | none =>
      rw [(pair_cons_none hP k).2.2] at h
      exact pairMiddle_true_is_straight rest k (by simpa using hk) h
    | some out =>
      obtain ⟨b, tl, rfl, hRw⟩ := pairHead_elim hP
      obtain ⟨_, _, _, _, hM2⟩ := pair_cons_some hP
      have hSpec := straightPairRewrite_spec hRw dummyMach
      cases k with
      | zero => exact hSpec.2.1
      | succ m =>
        rw [hM2 m] at h
        exact pairMiddle_true_is_straight tl m (by simpa using hk) h

theorem pairMiddle_false_of_findLabel (xs : List Insn) (tgt : String) (p : Nat)
    (hF : findLabelList tgt xs = some p) : pairMiddle xs p = false := by
  obtain ⟨hp, hLbl⟩ := findLabelList_some_is_label tgt xs p hF
  cases hM : pairMiddle xs p with
  | false => rfl
  | true =>
    have hSt := pairMiddle_true_is_straight xs p hp hM
    exact absurd hLbl (isStraightNoControl_ne_label hSt tgt)

private theorem len2_le {α : Type _} {a b : α} {tl : List α} {n : Nat}
    (h : (a :: b :: tl).length ≤ n + 1) : tl.length ≤ n := by
  simp at h
  omega

private theorem straightPairPassList_labelNames_aux :
    ∀ (n : Nat) (xs : List Insn), xs.length ≤ n → labelNames (straightPairPassList xs) = labelNames xs
  | _, [], _ => by
    unfold straightPairPassList
    rfl
  | 0, _ :: _, hn => by cases hn
  | n + 1, i :: rest, hn => by
    cases hP : pairHead i rest with
    | none =>
      rw [(pair_cons_none hP 0).1]
      have hIH := straightPairPassList_labelNames_aux n rest (by simpa using hn)
      cases i with | label _ => exact congrArg (_ :: ·) hIH | _ => exact hIH
    | some out =>
      obtain ⟨b, tl, rfl, hRw⟩ := pairHead_elim hP
      obtain ⟨hPass, _⟩ := pair_cons_some hP
      have hSpec := straightPairRewrite_spec hRw dummyMach
      rw [hPass, labelNames_append, labelNames_straight out hSpec.2.2.1, List.nil_append,
        labelNames_cons_nonlabel i _ (isStraightNoControl_ne_label hSpec.1),
        labelNames_cons_nonlabel b _ (isStraightNoControl_ne_label hSpec.2.1)]
      exact straightPairPassList_labelNames_aux n tl (len2_le hn)

theorem straightPairPassList_labelNames (xs : List Insn) :
    labelNames (straightPairPassList xs) = labelNames xs :=
  straightPairPassList_labelNames_aux xs.length xs (Nat.le_refl _)

private theorem pairMapIdx_ge_aux :
    ∀ (n : Nat) (xs : List Insn) (k : Nat), xs.length ≤ n → xs.length ≤ k →
      pairMapIdx xs k = (straightPairPassList xs).length
  | _, [], _, _, _ => by
    unfold straightPairPassList
    simp [pairMapIdx]
  | 0, _ :: _, _, hn, _ => by cases hn
  | _, _ :: _, 0, _, hk => by cases hk
  | n + 1, i :: rest, k + 1, hn, hk => by
    cases hP : pairHead i rest with
    | none =>
      have ⟨hPass, hIdx, _⟩ := pair_cons_none hP k
      rw [hPass, hIdx, pairMapIdx_ge_aux n rest k (by simpa using hn) (by simpa using hk)]
      simp only [List.length_cons]
      omega
    | some out =>
      obtain ⟨b, tl, rfl, _⟩ := pairHead_elim hP
      obtain ⟨hPass, _, hIdx2, _⟩ := pair_cons_some hP
      cases k with
      | zero => simp at hk
      | succ m =>
        rw [hPass, hIdx2 m, pairMapIdx_ge_aux n tl m (len2_le hn) (by simpa using hk)]
        simp [List.length_append]

theorem pairMapIdx_ge (xs : List Insn) (k : Nat) (hk : xs.length ≤ k) :
    pairMapIdx xs k = (straightPairPassList xs).length :=
  pairMapIdx_ge_aux xs.length xs k (Nat.le_refl _) hk

private theorem straightPairPassList_findLabel_aux (lbl : String) :
    ∀ (n : Nat) (xs : List Insn), xs.length ≤ n →
      findLabelList lbl (straightPairPassList xs) = (findLabelList lbl xs).map (pairMapIdx xs)
  | _, [], _ => by
    unfold straightPairPassList
    rfl
  | 0, _ :: _, hn => by cases hn
  | n + 1, i :: rest, hn => by
    cases hP : pairHead i rest with
    | none =>
      rw [(pair_cons_none hP 0).1]
      have hIH := straightPairPassList_findLabel_aux lbl n rest (by simpa using hn)
      by_cases hLbl : ∃ s, i = .label s
      · obtain ⟨s, rfl⟩ := hLbl
        simp only [findLabelList]
        split
        · simp [pairMapIdx]
        · rw [hIH]
          cases findLabelList lbl rest with
          | none => rfl
          | some p =>
            simp only [Option.map_some]
            exact congrArg some (by rw [(pair_cons_none hP p).2.1, Nat.add_comm])
      · have hNL : ∀ s, i ≠ .label s := fun s hs => hLbl ⟨s, hs⟩
        rw [findLabelList_cons_nonlabel lbl _ _ hNL, findLabelList_cons_nonlabel lbl _ _ hNL, hIH]
        cases findLabelList lbl rest with
        | none => rfl
        | some p =>
          simp only [Option.map_some]
          exact congrArg some (by rw [(pair_cons_none hP p).2.1, Nat.add_comm])
    | some out =>
      obtain ⟨b, tl, rfl, hRw⟩ := pairHead_elim hP
      obtain ⟨hPass, _, hIdx2, _⟩ := pair_cons_some hP
      have hSpec := straightPairRewrite_spec hRw dummyMach
      rw [hPass, findLabelList_append_straight lbl out _ hSpec.2.2.1,
        findLabelList_cons_nonlabel lbl i _ (isStraightNoControl_ne_label hSpec.1),
        findLabelList_cons_nonlabel lbl b _ (isStraightNoControl_ne_label hSpec.2.1),
        straightPairPassList_findLabel_aux lbl n tl (len2_le hn)]
      cases findLabelList lbl tl with
      | none => rfl
      | some m =>
        simp only [Option.map_some]
        exact congrArg some (by
          rw [show (m + 1) + 1 = m + 2 from rfl, hIdx2 m]
          omega)

theorem straightPairPassList_findLabel (lbl : String) (xs : List Insn) :
    findLabelList lbl (straightPairPassList xs) = (findLabelList lbl xs).map (pairMapIdx xs) :=
  straightPairPassList_findLabel_aux lbl xs.length xs (Nat.le_refl _)

/-! ### 3. Step Specification -/

private theorem straightPairPassList_step_spec_aux :
    ∀ (n : Nat) (xs : List Insn) (k : Nat), xs.length ≤ n → ∀ (hk : k < xs.length),
      pairMiddle xs k = false →
      (∃ (hLt1 : k + 1 < xs.length) (out : List Insn),
        straightPairRewrite (xs[k]'hk) (xs[k + 1]'hLt1) = some out ∧
        pairMapIdx xs k + out.length ≤ (straightPairPassList xs).length ∧
        (∀ j (hj : j < out.length), ∃ hMLt : pairMapIdx xs k + j < (straightPairPassList xs).length,
          (straightPairPassList xs)[pairMapIdx xs k + j]'hMLt = out[j]'hj) ∧
        pairMapIdx xs (k + 2) = pairMapIdx xs k + out.length ∧ pairMiddle xs (k + 2) = false) ∨
      (∃ hMLt : pairMapIdx xs k < (straightPairPassList xs).length,
        (straightPairPassList xs)[pairMapIdx xs k]'hMLt = xs[k]'hk ∧
        pairMapIdx xs (k + 1) = pairMapIdx xs k + 1 ∧ pairMiddle xs (k + 1) = false)
  | _, [], _, _, hk, _ => by cases hk
  | 0, _ :: _, _, hn, _, _ => by cases hn
  | n + 1, i :: rest, 0, _, _, _ => by
    cases hP : pairHead i rest with
    | none =>
      have ⟨hPass, hIdx1, hMid1⟩ := pair_cons_none hP 0
      rw [hPass]
      exact Or.inr ⟨by simp [pairMapIdx], by simp [pairMapIdx],
        by simp [hIdx1, pairMapIdx_zero], by simp [hMid1, pairMiddle_zero]⟩
    | some out =>
      obtain ⟨b, tl, rfl, hRw⟩ := pairHead_elim hP
      obtain ⟨hPass, _, hIdx2, _, hMid2⟩ := pair_cons_some hP
      rw [hPass]
      refine Or.inl ⟨Nat.succ_lt_succ (Nat.zero_lt_succ _), out, hRw,
        by simp [pairMapIdx_zero, List.length_append], ?_,
        by simpa [pairMapIdx_zero] using hIdx2 0, by simpa [pairMiddle_zero] using hMid2 0⟩
      intro j hj
      have hj' : pairMapIdx (i :: b :: tl) 0 + j < (out ++ straightPairPassList tl).length := by
        rw [pairMapIdx_zero, Nat.zero_add, List.length_append]
        omega
      refine ⟨hj', ?_⟩
      simp only [pairMapIdx_zero, Nat.zero_add]
      exact List.getElem_append_left hj
  | n + 1, i :: rest, k + 1, hn, hk, hMid => by
    cases hP : pairHead i rest with
    | none =>
      have ⟨hPass, hIdx0, hMid0⟩ := pair_cons_none hP k
      have ⟨_, hIdx1, hMid1⟩ := pair_cons_none hP (k + 1)
      have ⟨_, hIdx2, hMid2⟩ := pair_cons_none hP (k + 2)
      rw [hPass]
      rw [hMid0] at hMid
      rcases straightPairPassList_step_spec_aux n rest k (by simpa using hn) (by simpa using hk) hMid with
        ⟨hL1, out, hRw, hLen, hOut, hM2, hMd2⟩ | ⟨hMLt, hEl, hMap, hMd1⟩
      · refine Or.inl ⟨Nat.succ_lt_succ hL1, out, hRw,
          by rw [hIdx0, List.length_cons]
             omega,
          ?_, by simpa [hIdx0, hIdx2, Nat.add_assoc] using hM2, by simpa [hMd2] using hMd2.symm ▸ hMid2⟩
        intro j hj
        obtain ⟨hMLt, hEqJ⟩ := hOut j hj
        have hMLt' : pairMapIdx (i :: rest) (k + 1) + j < (i :: straightPairPassList rest).length := by
          rw [hIdx0, List.length_cons]
          omega
        refine ⟨hMLt', ?_⟩
        simp only [hIdx0, Nat.add_assoc, Nat.add_comm 1 _]
        exact hEqJ
      · refine Or.inr ⟨by rw [hIdx0, List.length_cons]
                          omega,
          by simp only [hIdx0, Nat.add_comm 1 _, List.getElem_cons_succ]
             exact hEl,
          by simp [hIdx0, hIdx1, hMap, Nat.add_assoc], by simpa [hMid1] using hMd1⟩
    | some out =>
      obtain ⟨b, tl, rfl, _⟩ := pairHead_elim hP
      obtain ⟨hPass, _, hIdx2, hMid1, hMid2⟩ := pair_cons_some hP
      rw [hPass]
      cases k with
      | zero =>
        rw [hMid1] at hMid
        cases hMid
      | succ m =>
        rw [hMid2 m] at hMid
        rcases straightPairPassList_step_spec_aux n tl m (len2_le hn) (by simpa using hk) hMid with
          ⟨hL1, out', hRw', hLen, hOut, hM2, hMd2⟩ | ⟨hMLt, hEl, hMap, hMd1⟩
        · refine Or.inl ⟨Nat.succ_lt_succ (Nat.succ_lt_succ hL1), out', hRw',
            by rw [hIdx2 m, List.length_append]
               omega,
            ?_, by simpa [hIdx2 m, hIdx2 (m + 2), Nat.add_assoc] using hM2,
            by simpa [hMid2 (m + 2)] using hMd2⟩
          intro j hj
          obtain ⟨hMLt, hEqJ⟩ := hOut j hj
          have hMLt' : pairMapIdx (i :: b :: tl) (m + 2) + j <
              (out ++ straightPairPassList tl).length := by
            rw [hIdx2 m, List.length_append]
            omega
          refine ⟨hMLt', ?_⟩
          have hGe : out.length ≤ out.length + (pairMapIdx tl m + j) := Nat.le_add_right _ _
          simp only [hIdx2 m, Nat.add_assoc]
          rw [List.getElem_append_right hGe]
          simpa [Nat.add_sub_cancel_left] using hEqJ
        · have hMLt' : pairMapIdx (i :: b :: tl) (m + 2) < (out ++ straightPairPassList tl).length := by
            rw [hIdx2 m, List.length_append]
            omega
          refine Or.inr ⟨hMLt', ?_, by simp [hIdx2 m, hIdx2 (m + 1), hMap, Nat.add_assoc],
            by simpa [hMid2 (m + 1)] using hMd1⟩
          simp only [hIdx2 m]
          rw [List.getElem_append_right (Nat.le_add_right _ _)]
          simpa [Nat.add_sub_cancel_left] using hEl

theorem straightPairPassList_step_spec (xs : List Insn) (k : Nat) (hk : k < xs.length)
    (hMid : pairMiddle xs k = false) :
    (∃ (hLt1 : k + 1 < xs.length) (out : List Insn),
      straightPairRewrite (xs[k]'hk) (xs[k + 1]'hLt1) = some out ∧
      pairMapIdx xs k + out.length ≤ (straightPairPassList xs).length ∧
      (∀ j (hj : j < out.length), ∃ hMLt : pairMapIdx xs k + j < (straightPairPassList xs).length,
        (straightPairPassList xs)[pairMapIdx xs k + j]'hMLt = out[j]'hj) ∧
      pairMapIdx xs (k + 2) = pairMapIdx xs k + out.length ∧ pairMiddle xs (k + 2) = false) ∨
    (∃ hMLt : pairMapIdx xs k < (straightPairPassList xs).length,
      (straightPairPassList xs)[pairMapIdx xs k]'hMLt = xs[k]'hk ∧
      pairMapIdx xs (k + 1) = pairMapIdx xs k + 1 ∧ pairMiddle xs (k + 1) = false) :=
  straightPairPassList_step_spec_aux xs.length xs k (Nat.le_refl _) hk hMid

end LeanSVM.SBPF.PeepholePairPass

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM
  (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.SBPF.PeepholePairPass.")
