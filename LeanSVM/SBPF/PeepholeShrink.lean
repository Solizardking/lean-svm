/-
  LeanSVM.SBPF.PeepholeShrink
  Complete soundness proof for the `shrinkInsn` pass (`shrinkPass_sound`), matching
  `SBPF.Peephole.shrinkInsn` on every instruction (`lddw` shrinking, identity/no-op removal).
-/
import LeanSVM.SBPF.Peephole
import LeanSVM.SBPF.PeepholeBisim

set_option autoImplicit false

namespace LeanSVM.SBPF.PeepholeShrink

open LeanSVM LeanSVM.SBPF
open LeanSVM.Compiler.Proofs LeanSVM.Compiler.ProgramMachine LeanSVM.Compiler.LowerObservation
open LeanSVM.SBPF.AssembleBridge LeanSVM.SBPF.PeepholeBisim

/-! ### Verified `shrinkInsn` Pass (`shrinkPass_sound`) -/

def shrinkPassList (xs : List Insn) : List Insn :=
  xs.flatMap fun i => match shrinkInsn i with | none => [] | some i' => [i']

def shrinkPass (insns : Array Insn) : Array Insn :=
  (shrinkPassList insns.toList).toArray

def shrinkMapIdx : List Insn → Nat → Nat
  | [], _ => 0
  | _, 0 => 0
  | i :: rest, k + 1 => (match shrinkInsn i with | none => 0 | some _ => 1) + shrinkMapIdx rest k

private theorem shrinkPassList_cons (i : Insn) (rest : List Insn) :
    shrinkPassList (i :: rest) =
      (match shrinkInsn i with | none => [] | some i' => [i']) ++ shrinkPassList rest := rfl
private theorem shrinkMapIdx_zero : ∀ xs, shrinkMapIdx xs 0 = 0 | [] => rfl | _ :: _ => rfl
private theorem shrinkInsn_alu64Imm_id (op : AluOp) (d : Reg) (imm : Int32)
    (h0 : imm ≠ ⟨⟨0#32⟩⟩) (h1 : imm ≠ ⟨⟨1#32⟩⟩) :
    shrinkInsn (.alu64Imm op d imm) = some (.alu64Imm op d imm) := by
  unfold shrinkInsn
  split
  all_goals first | rfl | simp_all [Insn.alu64Imm.injEq]

private theorem shrinkInsn_alu64Imm_none (op : AluOp) (d : Reg) (imm : Int32)
    (h : shrinkInsn (.alu64Imm op d imm) = none) :
    imm = ⟨⟨0#32⟩⟩ ∧ (op = .add ∨ op = .or ∨ op = .xor ∨ op = .lsh ∨ op = .rsh ∨ op = .arsh) ∨
    imm = ⟨⟨1#32⟩⟩ ∧ (op = .mul ∨ op = .div) := by
  by_cases h0 : imm = ⟨⟨0#32⟩⟩
  · subst h0
    cases op
    all_goals dsimp only [shrinkInsn] at h
    all_goals try cases h
    all_goals exact Or.inl ⟨rfl, by simp⟩
  · by_cases h1 : imm = ⟨⟨1#32⟩⟩
    · subst h1
      cases op
      all_goals dsimp only [shrinkInsn] at h
      all_goals try cases h
      all_goals exact Or.inr ⟨rfl, by simp⟩
    · rw [shrinkInsn_alu64Imm_id op d imm h0 h1] at h
      cases h

private theorem shrinkInsn_alu64Imm_some (op : AluOp) (d : Reg) (imm : Int32) (i' : Insn)
    (h : shrinkInsn (.alu64Imm op d imm) = some i') :
    i' = .alu64Imm op d imm ∨
    (imm = ⟨⟨0#32⟩⟩ ∧ (op = .mul ∨ op = .and) ∧ i' = .alu64Imm .mov d ⟨⟨0#32⟩⟩) := by
  by_cases h0 : imm = ⟨⟨0#32⟩⟩
  · subst h0
    cases op with
    | mul =>
      dsimp only [shrinkInsn] at h
      exact Or.inr ⟨rfl, Or.inl rfl, (Option.some.inj h).symm⟩
    | and =>
      dsimp only [shrinkInsn] at h
      exact Or.inr ⟨rfl, Or.inr rfl, (Option.some.inj h).symm⟩
    | add | or | xor | lsh | rsh | arsh =>
      dsimp only [shrinkInsn] at h
      cases h
    | sub | div | mod | mov =>
      dsimp only [shrinkInsn] at h
      exact Or.inl (Option.some.inj h).symm
  · by_cases h1 : imm = ⟨⟨1#32⟩⟩
    · subst h1
      cases op
      all_goals dsimp only [shrinkInsn] at h
      all_goals try exact Or.inl (Option.some.inj h).symm
      all_goals cases h
    · rw [shrinkInsn_alu64Imm_id op d imm h0 h1] at h
      exact Or.inl (Option.some.inj h).symm

private theorem shrinkInsn_lddw_ne_none (d : Reg) (imm : UInt64) : shrinkInsn (.lddw d imm) ≠ none := by
  simp only [shrinkInsn]
  cases h1 : fitsInt32 imm
  · cases h2 : fitsUInt32 imm
    all_goals exact fun h => by cases h
  · exact fun h => by cases h

private theorem shrinkInsn_tag (i i' : Insn) (hSh : shrinkInsn i = some i') :
    i = i' ∨
      ((∃ op d imm, i' = .alu64Imm op d imm) ∨ (∃ op d imm, i' = .alu32Imm op d imm)) ∧
        ((∃ d w, i = .alu64Imm .mul d w ∨ i = .alu64Imm .and d w) ∨ ∃ d w, i = .lddw d w) := by
  cases i with
  | alu64Imm op d imm =>
    rcases shrinkInsn_alu64Imm_some op d imm i' hSh with rfl | ⟨_, hOps, rfl⟩
    · exact Or.inl rfl
    · rcases hOps with rfl | rfl
      · exact Or.inr ⟨Or.inl ⟨_, _, _, rfl⟩, Or.inl ⟨d, imm, Or.inl rfl⟩⟩
      · exact Or.inr ⟨Or.inl ⟨_, _, _, rfl⟩, Or.inl ⟨d, imm, Or.inr rfl⟩⟩
  | alu64Reg op d s =>
    cases op
    all_goals simp only [shrinkInsn] at hSh
    all_goals try exact Or.inl (Option.some.inj hSh)
    split at hSh
    · cases hSh
    · exact Or.inl (Option.some.inj hSh)
  | lddw d imm =>
    simp only [shrinkInsn] at hSh
    cases h1 : fitsInt32 imm with
    | some _ =>
      rw [h1] at hSh
      cases hSh
      exact Or.inr ⟨Or.inl ⟨_, _, _, rfl⟩, Or.inr ⟨d, imm, rfl⟩⟩
    | none =>
      rw [h1] at hSh
      cases h2 : fitsUInt32 imm with
      | some _ =>
        rw [h2] at hSh
        cases hSh
        exact Or.inr ⟨Or.inr ⟨_, _, _, rfl⟩, Or.inr ⟨d, imm, rfl⟩⟩
      | none =>
        rw [h2] at hSh
        exact Or.inl (Option.some.inj hSh)
  | _ => exact Or.inl (Option.some.inj hSh)

private theorem shrinkInsn_not_label (i i' : Insn) (hSh : shrinkInsn i = some i') (s : String)
    (hL : i' = .label s) : i = .label s := by
  subst hL
  rcases shrinkInsn_tag i (.label s) hSh with hEq | ⟨hAlu, _⟩
  · exact hEq
  · rcases hAlu with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩
    · cases h
    · cases h

theorem shrinkPassList_labelNames : ∀ xs, labelNames (shrinkPassList xs) = labelNames xs
  | [] => rfl
  | i :: rest => by
    have hIH := shrinkPassList_labelNames rest
    rw [shrinkPassList, List.flatMap_cons]
    cases i with
    | label n =>
      simp only [shrinkInsn, List.singleton_append, labelNames]
      exact congrArg (n :: ·) hIH
    | _ =>
      cases hS : shrinkInsn _ with
      | none =>
        simp only [List.nil_append, labelNames]
        exact hIH
      | some j =>
        have hNL : ∀ s, j ≠ .label s := fun s hs => by
          have := shrinkInsn_not_label _ j hS s hs
          cases this
        cases j with
        | label s => exact absurd rfl (hNL s)
        | _ =>
          simp only [List.singleton_append, labelNames]
          exact hIH

private theorem shrinkMapIdx_ge : ∀ xs k, xs.length ≤ k → shrinkMapIdx xs k = (shrinkPassList xs).length
  | [], _, _ => rfl
  | i :: rest, 0, hk => by cases hk
  | i :: rest, k + 1, hk => by
    rw [shrinkMapIdx, shrinkPassList_cons, shrinkMapIdx_ge rest k (by simpa using hk)]
    cases shrinkInsn i with
    | none => simp
    | some _ => simp [Nat.add_comm]

private theorem shrinkMapIdx_succ :
    ∀ xs k (hk : k < xs.length),
      shrinkMapIdx xs (k + 1) = shrinkMapIdx xs k + (match shrinkInsn xs[k] with | none => 0 | some _ => 1)
  | [], _, hk => by cases hk
  | _ :: rest, 0, _ => by
    simp only [shrinkMapIdx, List.getElem_cons_zero, shrinkMapIdx_zero, Nat.zero_add, Nat.add_zero]
  | _ :: rest, k + 1, hk => by
    have hk' : k < rest.length := by simpa using hk
    rw [shrinkMapIdx, shrinkMapIdx_succ rest k hk']
    simp only [shrinkMapIdx, List.getElem_cons_succ, Nat.add_assoc]

private theorem shrinkPassList_getElem :
    ∀ xs k (hk : k < xs.length) i', shrinkInsn xs[k] = some i' →
      ∃ hM : shrinkMapIdx xs k < (shrinkPassList xs).length, (shrinkPassList xs)[shrinkMapIdx xs k]'hM = i'
  | [], _, hk, _, _ => by cases hk
  | i :: rest, 0, _, i', hSh => by
    simp only [List.getElem_cons_zero] at hSh
    rw [shrinkPassList_cons, hSh]
    simp only [shrinkMapIdx]
    exact ⟨Nat.zero_lt_succ _, rfl⟩
  | i :: rest, k + 1, hk, i', hSh => by
    have hk' : k < rest.length := by simpa using hk
    obtain ⟨hM, hEq⟩ := shrinkPassList_getElem rest k hk' i' hSh
    rw [shrinkPassList_cons]
    cases hS : shrinkInsn i with
    | none =>
      simp only [List.nil_append]
      rw [shrinkMapIdx, hS, Nat.zero_add]
      exact ⟨hM, hEq⟩
    | some j =>
      simp only [List.singleton_append, List.length_cons]
      rw [shrinkMapIdx, hS]
      dsimp only
      refine ⟨by omega, ?_⟩
      simp only [Nat.add_comm 1 _, List.getElem_cons_succ]
      exact hEq

private theorem shrinkPassList_findLabel (lbl : String) :
    ∀ xs, findLabelList lbl (shrinkPassList xs) = (findLabelList lbl xs).map (shrinkMapIdx xs)
  | [] => rfl
  | i :: rest => by
    have hIH := shrinkPassList_findLabel lbl rest
    rw [shrinkPassList_cons]
    by_cases hLbl : ∃ n, i = .label n
    · obtain ⟨n, rfl⟩ := hLbl
      simp only [shrinkInsn, List.singleton_append, findLabelList]
      split
      · rfl
      · rw [hIH]
        cases findLabelList lbl rest with
        | none => rfl
        | some _ => simp [shrinkMapIdx, shrinkInsn, Nat.add_comm]
    · have hFR : findLabelList lbl (i :: rest) = (findLabelList lbl rest).map (· + 1) := by
        cases i with | label n => exact absurd ⟨n, rfl⟩ hLbl | _ => rfl
      rw [hFR]
      cases hS : shrinkInsn i with
      | none =>
        simp only [List.nil_append, hIH]
        cases findLabelList lbl rest with | none => rfl | some _ => simp [shrinkMapIdx, hS]
      | some j =>
        have hNL : ∀ s, j ≠ .label s := fun s hs => hLbl ⟨s, shrinkInsn_not_label _ j hS s hs⟩
        have hFL : findLabelList lbl (j :: shrinkPassList rest) =
            (findLabelList lbl (shrinkPassList rest)).map (· + 1) := by
          cases j with | label s => exact absurd rfl (hNL s) | _ => rfl
        simp only [List.singleton_append, hFL, hIH]
        cases findLabelList lbl rest with | none => rfl | some _ => simp [shrinkMapIdx, hS, Nat.add_comm]

theorem shrinkInsnChecked_sound (insn : Insn) (m : MachState) :
    (match shrinkInsn insn with | none => .ok m | some i' => execInsnChecked i' m) =
      execInsnChecked insn m := by
  have hOk64 : ∀ op d imm, op ≠ .div → op ≠ .mod →
      execInsnChecked (.alu64Imm op d imm) m = .ok (execInsn (.alu64Imm op d imm) m) := by
    intro op d imm hd hm
    cases op
    all_goals first | exact absurd rfl hd | exact absurd rfl hm | rfl
  have hEx := shrinkInsn_sound insn m
  cases hSh : shrinkInsn insn with
  | none =>
    rw [hSh] at hEx
    cases insn with
    | alu64Reg op d s =>
      cases op
      all_goals simp only [shrinkInsn] at hSh
      all_goals try cases hSh
      split at hSh
      · exact congrArg Except.ok hEx
      · cases hSh
    | alu64Imm op d imm =>
      rcases shrinkInsn_alu64Imm_none op d imm hSh with ⟨rfl, hOps⟩ | ⟨rfl, hOps⟩
      · rcases hOps with rfl | rfl | rfl | rfl | rfl | rfl
        all_goals
          rw [hOk64 _ d _ AluOp.noConfusion AluOp.noConfusion]
          exact congrArg Except.ok hEx
      · rcases hOps with rfl | rfl
        · rw [hOk64 _ d _ AluOp.noConfusion AluOp.noConfusion]
          exact congrArg Except.ok hEx
        · have hNe0 : (signExt32 ⟨⟨1#32⟩⟩ == 0) = false := by decide
          simp only [execInsnChecked, evalAlu64Checked, hNe0, Bool.false_eq_true, ↓reduceIte,
            bind, Except.bind, pure, Except.pure]
          exact congrArg Except.ok hEx
    | lddw d imm => exact absurd hSh (shrinkInsn_lddw_ne_none d imm)
    | _ =>
      simp only [shrinkInsn] at hSh
      cases hSh
  | some i' =>
    rw [hSh] at hEx
    rcases shrinkInsn_tag insn i' hSh with rfl | ⟨_, hSrc⟩
    · rfl
    · cases insn with
      | alu64Imm op d imm =>
        rcases shrinkInsn_alu64Imm_some op d imm i' hSh with rfl | ⟨rfl, hOps, rfl⟩
        · rfl
        · dsimp only at hEx ⊢
          rw [hOk64 .mov d ⟨⟨0#32⟩⟩ AluOp.noConfusion AluOp.noConfusion, hEx]
          rcases hOps with rfl | rfl
          all_goals exact (hOk64 _ d _ AluOp.noConfusion AluOp.noConfusion).symm
      | lddw d imm =>
        simp only [shrinkInsn] at hSh
        cases h1 : fitsInt32 imm with
        | some i32 =>
          rw [h1] at hSh
          cases hSh
          dsimp only at hEx ⊢
          rw [hOk64 .mov d i32 AluOp.noConfusion AluOp.noConfusion]
          exact congrArg Except.ok hEx
        | none =>
          rw [h1] at hSh
          cases h2 : fitsUInt32 imm with
          | some _ =>
            rw [h2] at hSh
            cases hSh
            exact congrArg Except.ok hEx
          | none =>
            rw [h2] at hSh
            cases hSh
            rfl
      | _ =>
        rcases hSrc with ⟨_, _, hM | hM⟩ | ⟨_, _, hM⟩
        all_goals cases hM

private def SimShrink (insns : Array Insn) (s t : MachineState) : Prop :=
  t.regs = s.regs ∧ t.mem = s.mem ∧ t.host = s.host ∧ t.rodataBase = s.rodataBase ∧
  t.status = s.status ∧
  t.frames = s.frames.map (fun fr => { fr with retPc := shrinkMapIdx insns.toList fr.retPc }) ∧
  (s.status = .running → t.pc = shrinkMapIdx insns.toList s.pc)

private theorem simShrink_jumpTo (insns : Array Insn) (s t : MachineState)
    (hReg : t.regs = s.regs) (hMem : t.mem = s.mem) (hHost : t.host = s.host)
    (hRo : t.rodataBase = s.rodataBase) (hSt : t.status = s.status)
    (hFr : t.frames = s.frames.map fun fr => { fr with retPc := shrinkMapIdx insns.toList fr.retPc })
    (tgt : String) : SimShrink insns (jumpTo insns s tgt) (jumpTo (shrinkPass insns) t tgt) := by
  simp only [jumpTo, shrinkPass, findLabelIdx, shrinkPassList_findLabel]
  cases findLabelList tgt insns.toList with
  | none => simp [SimShrink, hReg, hMem, hHost, hRo, hFr]
  | some _ => simp [SimShrink, hReg, hMem, hHost, hRo, hSt, hFr]

theorem shrinkPass_sound (insns : Array Insn) (rodata : ByteArray) (x : Input) (y : Output) :
    MachineHalts (shrinkPass insns) rodata x y ↔ MachineHalts insns rodata x y := by
  symm
  refine bisim_halts_iff insns (shrinkPass insns) rodata (SimShrink insns)
    (fun x => ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => by simp [initState, shrinkMapIdx_zero]⟩)
    (fun _ _ hR => ⟨hR.2.2.2.2.1, fun _ => ⟨hR.1, hR.2.1, hR.2.2.1⟩⟩) ?_ x y
  intro s t hR hRun
  rcases hR with ⟨hReg, hMem, hHost, hRo, hSt, hFr, hPc⟩
  have hTpc := hPc hRun
  have hRunT : t.status = .running := hSt.trans hRun
  by_cases hLt : s.pc < insns.size
  · have hLtL : s.pc < insns.toList.length := by simpa using hLt
    have hM1 : shrinkMapIdx insns.toList (s.pc + 1) =
        shrinkMapIdx insns.toList s.pc + (match shrinkInsn insns[s.pc] with | none => 0 | some _ => 1) := by
      simpa using shrinkMapIdx_succ insns.toList s.pc hLtL
    cases hSh : shrinkInsn insns[s.pc] with
    | none =>
      have hStep1 : machineStep? insns rodata s = some { s with pc := s.pc + 1 } := by
        have hCk : execInsnChecked insns[s.pc] { regs := s.regs, mem := s.mem, rodataBase := s.rodataBase } =
            .ok { regs := s.regs, mem := s.mem, rodataBase := s.rodataBase } := by
          rw [← shrinkInsnChecked_sound, hSh]
        have hSt2 : stepAt insns s insns[s.pc] = { s with pc := s.pc + 1 } := by
          cases hI : insns[s.pc] with
          | alu64Reg _ _ _ | alu64Imm _ _ _ =>
            rw [hI] at hCk
            simp [stepAt, applyStraight, hCk, hRun]
          | lddw d imm =>
            rw [hI] at hSh
            exact absurd hSh (shrinkInsn_lddw_ne_none d imm)
          | _ =>
            rw [hI] at hSh
            simp only [shrinkInsn] at hSh
            cases hSh
        simp [machineStep?, hRun, hLt, hSt2]
      refine ⟨1, 0, Nat.le_refl _, fun _ => ⟨hLt, by simp [machineRun, hStep1]⟩, ?_⟩
      simp only [machineRun, hStep1]
      refine ⟨hReg, hMem, hHost, hRo, hSt, hFr, fun _ => ?_⟩
      rw [hTpc, hM1, hSh, Nat.add_zero]
    | some i' =>
      obtain ⟨hMLt, hMEq⟩ := shrinkPassList_getElem insns.toList s.pc hLtL i' (by simpa using hSh)
      have hMLt' : t.pc < (shrinkPass insns).size := by
        rw [hTpc]
        simpa [shrinkPass] using hMLt
      have hTEl : (shrinkPass insns)[t.pc]'hMLt' = i' := by
        simp only [shrinkPass]
        rw [← hMEq]
        simp [hTpc]
      have hStepS : machineStep? insns rodata s = some (stepAt insns s insns[s.pc]) := by
        simp [machineStep?, hRun, hLt]
      have hStepT : machineStep? (shrinkPass insns) rodata t = some (stepAt (shrinkPass insns) t i') := by
        simp [machineStep?, hRunT, hMLt', hTEl]
      refine ⟨1, 1, Nat.le_refl _, fun h => absurd h (by decide), ?_⟩
      simp only [machineRun, hStepS, hStepT]
      have hSuccPc : shrinkMapIdx insns.toList (s.pc + 1) = t.pc + 1 := by
        rw [hTpc, hM1, hSh]
      cases hI : insns[s.pc] with
      | ja tgt =>
        rw [hI] at hSh
        cases Option.some.inj hSh
        exact simShrink_jumpTo insns s t hReg hMem hHost hRo hSt hFr tgt
      | jccReg c d st tgt | jccImm c d _ tgt =>
        rw [hI] at hSh
        cases Option.some.inj hSh
        simp only [stepAt, hReg]
        split
        · exact simShrink_jumpTo insns s t hReg hMem hHost hRo hSt hFr tgt
        · simp [SimShrink, hMem, hHost, hRo, hSt, hFr, hSuccPc]
      | callLocal tgt =>
        rw [hI] at hSh
        cases Option.some.inj hSh
        simp only [stepAt, hFr, List.length_map]
        by_cases hDep : s.frames.length + 1 ≥ maxCallDepth
        · simp [hDep, SimShrink, hReg, hMem, hHost, hRo]
        · simp only [hDep, ↓reduceIte, shrinkPass, findLabelIdx, shrinkPassList_findLabel]
          cases findLabelList tgt insns.toList with
          | none => simp [SimShrink, hReg, hMem, hHost, hRo]
          | some _ => simp [pushFrame, SimShrink, hReg, hMem, hHost, hRo, hSt, hFr, hSuccPc]
      | callSyscall sym =>
        rw [hI] at hSh
        cases Option.some.inj hSh
        simp only [stepAt, callSyscall, hReg, hMem, hHost]
        split
        · simp [SimShrink, hRo, hFr]
        · simp [SimShrink, hRo, hSt, hFr, hSuccPc]
      | exit =>
        rw [hI] at hSh
        cases Option.some.inj hSh
        simp only [stepAt]
        cases hSFr : s.frames with
        | nil => simp [hSFr, hFr, SimShrink, hReg, hMem, hHost, hRo]
        | cons _ _ => simp [hSFr, hFr, popFrame, SimShrink, hReg, hMem, hHost, hRo, hSt]
      | label _ | alu64Reg _ _ _ | alu64Imm _ _ _ | alu32Reg _ _ _ | alu32Imm _ _ _ | neg64 _
      | lddw _ _ | lddwRodata _ _ | ldx _ _ _ _ | stx _ _ _ _ | stImm _ _ _ _ =>
        have hCk := shrinkInsnChecked_sound insns[s.pc] { regs := s.regs, mem := s.mem, rodataBase := s.rodataBase }
        have hStT : stepAt (shrinkPass insns) t i' = applyStraight t i' := by
          rcases shrinkInsn_tag _ i' hSh with rfl | ⟨hAlu, _⟩
          · rw [hI]
            rfl
          · rcases hAlu with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
            all_goals rfl
        rw [hSh, hI] at hCk
        rw [hStT]
        simp only [stepAt, applyStraight, hReg, hMem, hRo, hCk]
        cases execInsnChecked _ { regs := s.regs, mem := s.mem, rodataBase := s.rodataBase } with
        | error _ => simp [SimShrink, hHost, hFr]
        | ok _ => simp [SimShrink, hHost, hFr, hSuccPc]
  · have hGe : insns.toList.length ≤ s.pc := by simpa using Nat.le_of_not_lt hLt
    have hTge : ¬ (t.pc < (shrinkPass insns).size) := by
      rw [hTpc, shrinkMapIdx_ge _ _ hGe]
      simp [shrinkPass]
    refine ⟨1, 1, Nat.le_refl _, fun h => absurd h (by decide), ?_⟩
    simp [machineRun, machineStep?, hRun, hRunT, hLt, hTge, SimShrink, hReg, hMem, hHost, hRo, hFr]

end LeanSVM.SBPF.PeepholeShrink

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM
  (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.SBPF.PeepholeShrink.")