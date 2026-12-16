/-
  LeanSVM.SBPF.PeepholePair — Verified 2-instruction straight-line peephole rewrites
  and pass specification (`straightPairRewrite_spec`, `straightPairPass`).
-/
import LeanSVM.SBPF.PeepholeControl

set_option autoImplicit false

namespace LeanSVM.SBPF.PeepholePair

open LeanSVM LeanSVM.SBPF
open LeanSVM.Compiler.Proofs LeanSVM.Compiler.ProgramMachine LeanSVM.Compiler.LowerObservation
open LeanSVM.SBPF.AssembleBridge LeanSVM.SBPF.PeepholeControl

/-! ### 1. Straight-Line Instruction Predicate & Checked List Execution -/

def isStraightNoControl : Insn → Bool
  | .alu64Reg _ _ _ | .alu64Imm _ _ _ | .alu32Reg _ _ _ | .alu32Imm _ _ _ | .neg64 _
  | .lddw _ _ | .lddwRodata _ _ | .ldx _ _ _ _ | .stx _ _ _ _ | .stImm _ _ _ _ => true
  | _ => false

theorem isStraightNoControl_ne_label {i : Insn} (h : isStraightNoControl i = true) (s : String) :
    i ≠ .label s := by
  cases i with
  | label _ => cases h
  | _ => exact Insn.noConfusion

theorem isStraightNoControl_stepAt (insns : Array Insn) (s : MachineState) {i : Insn}
    (h : isStraightNoControl i = true) : stepAt insns s i = applyStraight s i := by
  cases i with
  | alu64Reg _ _ _ | alu64Imm _ _ _ | alu32Reg _ _ _ | alu32Imm _ _ _ | neg64 _
  | lddw _ _ | lddwRodata _ _ | ldx _ _ _ _ | stx _ _ _ _ | stImm _ _ _ _ => rfl
  | _ => cases h

def execCheckedList : List Insn → MachState → Except MachTrap MachState
  | [], m => .ok m
  | i :: rest, m =>
    match execInsnChecked i m with
    | .error e => .error e
    | .ok m' => execCheckedList rest m'

/-! ### 2. Verified 2-Instruction Straight-Line Peephole Rewrites -/

def straightPairRewrite (a b : Insn) : Option (List Insn) :=
  match a, b with
  | .alu64Reg .mov r1 r2, .ldx sz d s off =>
    if r1 == d && r1 == s then some [.ldx sz d r2 off] else none
  | .alu64Reg .mov r1 r2, .alu64Reg .mov r2' r1' =>
    if r1 == r1' && r2 == r2' then some [.alu64Reg .mov r1 r2] else none
  | .alu64Imm .mov r1 _, .alu64Imm .mov r2 imm2 =>
    if r1 == r2 then some [.alu64Imm .mov r2 imm2] else none
  | .alu64Reg .mov r1 _, .alu64Imm .mov r2 imm2 =>
    if r1 == r2 then some [.alu64Imm .mov r2 imm2] else none
  | .alu64Imm .mov r1 _, .alu64Reg .mov r2 r3 =>
    if r1 == r2 && r1 != r3 then some [.alu64Reg .mov r2 r3] else none
  | .stx .b8 b1 s1 o1, .ldx .b8 d2 b2 o2 =>
    if b1 == b2 && o1 == o2 then
      some (if d2 == s1 then [.stx .b8 b1 s1 o1] else [.stx .b8 b1 s1 o1, .alu64Reg .mov d2 s1])
    else none
  | .ldx sz d base off, .alu32Reg .mov d2 d3 =>
    if sz != .b8 && d == d2 && d2 == d3 then some [.ldx sz d base off] else none
  | .alu32Reg op d s, .alu32Reg .mov d2 d3 =>
    if !op.signExtendsInAlu32 && d == d2 && d2 == d3 then some [.alu32Reg op d s] else none
  | .alu32Imm op d imm, .alu32Reg .mov d2 d3 =>
    if !op.signExtendsInAlu32 && d == d2 && d2 == d3 then some [.alu32Imm op d imm] else none
  | .alu64Imm .add r1 k1, .alu64Imm .add r2 k2 =>
    if r1 == r2 then
      let sum : Int := k1.toInt + k2.toInt
      if sum ≥ -2147483648 && sum ≤ 2147483647 then
        some (if sum == 0 then [] else [.alu64Imm .add r1 (Int32.ofInt sum)])
      else none
    else none
  | _, _ => none

private theorem loadBytes_narrow_lt (mem : UInt64 → UInt8) (addr : UInt64) (sz : MemSize)
    (hSz : sz ≠ .b8) : (loadBytes mem addr sz).toNat < 4294967296 := by
  have hb : ∀ a : UInt64, (mem a).toUInt64.toNat < 256 := fun a => (mem a).toNat_lt
  have hs8 : ∀ a : UInt64, ((mem a).toUInt64 <<< 8).toNat < 65536 := fun a => by
    have h1 := hb a
    rw [UInt64.toNat_shiftLeft, show (8 : UInt64).toNat = 8 from rfl]
    simp only [Nat.mod_eq_of_lt (by omega : 8 < 64), Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega : (mem a).toUInt64.toNat * 2 ^ 8 < 18446744073709551616)]
    omega
  have hs16 : ∀ a : UInt64, ((mem a).toUInt64 <<< 16).toNat < 16777216 := fun a => by
    have h1 := hb a
    rw [UInt64.toNat_shiftLeft, show (16 : UInt64).toNat = 16 from rfl]
    simp only [Nat.mod_eq_of_lt (by omega : 16 < 64), Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega : (mem a).toUInt64.toNat * 2 ^ 16 < 18446744073709551616)]
    omega
  have hs24 : ∀ a : UInt64, ((mem a).toUInt64 <<< 24).toNat < 4294967296 := fun a => by
    have h1 := hb a
    rw [UInt64.toNat_shiftLeft, show (24 : UInt64).toNat = 24 from rfl]
    simp only [Nat.mod_eq_of_lt (by omega : 24 < 64), Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega : (mem a).toUInt64.toNat * 2 ^ 24 < 18446744073709551616)]
    omega
  cases sz with
  | b8 => exact absurd rfl hSz
  | b1 => exact Nat.lt_trans (hb addr) (by omega)
  | b2 =>
    simp only [loadBytes, UInt64.toNat_or]
    exact Nat.or_lt_two_pow (n := 32) (Nat.lt_trans (hb addr) (by omega))
      (Nat.lt_trans (hs8 (addr + 1)) (by omega))
  | b4 =>
    simp only [loadBytes, UInt64.toNat_or]
    exact Nat.or_lt_two_pow (n := 32)
      (Nat.or_lt_two_pow (n := 32)
        (Nat.or_lt_two_pow (n := 32) (Nat.lt_trans (hb addr) (by omega)) (Nat.lt_trans (hs8 (addr + 1)) (by omega)))
        (Nat.lt_trans (hs16 (addr + 2)) (by omega)))
      (hs24 (addr + 3))

private theorem u32_u64_id_of_lt {x : UInt64} (h : x.toNat < 4294967296) : x.toUInt32.toUInt64 = x := by
  apply UInt64.toNat_inj.mp
  rw [UInt32.toNat_toUInt64, UInt64.toNat_toUInt32]
  exact Nat.mod_eq_of_lt h

private theorem exec_mov32_self_id (d : Reg) (m : MachState) (hLt : (m.regs d).toNat < 4294967296) :
    execInsn (.alu32Reg .mov d d) m = m := by
  have hMv : evalAlu32SBPF .mov (m.regs d) (m.regs d) = m.regs d := by
    simp only [evalAlu32SBPF, AluOp.signExtendsInAlu32, Bool.false_eq_true, ↓reduceIte, evalAlu32]
    rw [u32_u64_id_of_lt hLt, u32_u64_id_of_lt hLt]
  cases m with
  | mk regs mem ro =>
    simp only [execInsn, hMv, MachState.setReg]
    congr 1
    funext r
    split
    · next heq => rw [beq_iff_eq.mp heq]
    · rfl

private theorem evalAlu32SBPFChecked_narrow_lt {op : AluOp} {a b v : UInt64}
    (hNSx : op.signExtendsInAlu32 = false) (hOk : evalAlu32SBPFChecked op a b = .ok v) :
    v.toNat < 4294967296 := by
  have hv : v = evalAlu32SBPF op a b := by
    unfold evalAlu32SBPFChecked at hOk
    cases op with
    | div | mod =>
      dsimp only at hOk
      split at hOk
      · cases hOk
      · exact (Except.ok.inj hOk).symm
    | _ => exact (Except.ok.inj hOk).symm
  rw [hv]
  simp only [evalAlu32SBPF, hNSx, Bool.false_eq_true, ↓reduceIte, UInt32.toNat_toUInt64]
  exact UInt32.toNat_lt _

private theorem setReg_overwrite (m : MachState) (r : Reg) (v1 v2 : UInt64) :
    (m.setReg r v1).setReg r v2 = m.setReg r v2 := by
  cases m with
  | mk regs mem ro =>
    simp only [MachState.setReg]
    congr 1
    funext x
    by_cases hx : x == r
    · simp [hx]
    · simp [hx]

theorem straightPairRewrite_spec {a b : Insn} {out : List Insn}
    (h : straightPairRewrite a b = some out) (m : MachState) :
    isStraightNoControl a = true ∧ isStraightNoControl b = true ∧
    (∀ o ∈ out, isStraightNoControl o = true) ∧ out.length ≤ 2 ∧
    (∀ e, execInsnChecked a m = .error e → out = [a]) ∧
    (∀ m1, execInsnChecked a m = .ok m1 →
      execInsnChecked b m1 = .ok (execInsn b m1) ∧ execCheckedList out m = .ok (execInsn b m1)) := by
  cases a with
  | alu64Reg op1 r1 r2 =>
    cases op1 with
    | mov =>
      cases b with
      | ldx sz d s off =>
        simp only [straightPairRewrite] at h
        split at h
        · rename_i hCond
          cases h
          simp only [Bool.and_eq_true, beq_iff_eq] at hCond
          rcases hCond with ⟨rfl, rfl⟩
          refine ⟨rfl, rfl, (fun o ho => List.mem_singleton.mp ho ▸ rfl), by simp,
            (fun _ he => by cases he), fun m1 hm1 => ?_⟩
          cases hm1
          have hS := peephole_mov_ldx_sound sz r1 r2 off m
          simp only [execStraight] at hS
          exact ⟨rfl, by
            simp only [execCheckedList, execInsnChecked]
            exact congrArg Except.ok hS.symm⟩
        · cases h
      | alu64Reg op2 r2' r1' =>
        cases op2 with
        | mov =>
          simp only [straightPairRewrite] at h
          split at h
          · rename_i hCond
            cases h
            simp only [Bool.and_eq_true, beq_iff_eq] at hCond
            rcases hCond with ⟨rfl, rfl⟩
            refine ⟨rfl, rfl, (fun o ho => List.mem_singleton.mp ho ▸ rfl), by simp,
              (fun _ he => by cases he), fun m1 hm1 => ?_⟩
            cases hm1
            have hS := peephole_mov_swap_drop_sound r1 r2 m
            simp only [execStraight] at hS
            exact ⟨rfl, by
              simp only [execCheckedList, execInsnChecked, evalAlu64Checked, bind,
                Except.bind, pure, Except.pure]
              exact congrArg Except.ok hS.symm⟩
          · cases h
        | _ => cases h
      | alu64Imm op2 r2' imm2 =>
        cases op2 with
        | mov =>
          simp only [straightPairRewrite] at h
          split at h
          · rename_i hCond
            cases h
            obtain rfl := beq_iff_eq.mp hCond
            refine ⟨rfl, rfl, (fun o ho => List.mem_singleton.mp ho ▸ rfl), by simp,
              (fun _ he => by cases he), fun m1 hm1 => ?_⟩
            cases hm1
            refine ⟨rfl, ?_⟩
            simp only [execCheckedList, execInsnChecked, evalAlu64Checked, bind, Except.bind,
              pure, Except.pure, execInsn, evalAlu64]
            exact congrArg Except.ok (setReg_overwrite m r1 _ _).symm
          · cases h
        | _ => cases h
      | _ => cases h
    | _ => cases h
  | alu64Imm op1 r1 k1 =>
    cases op1 with
    | mov =>
      cases b with
      | alu64Imm op2 r2 imm2 =>
        cases op2 with
        | mov =>
          simp only [straightPairRewrite] at h
          split at h
          · rename_i hCond
            cases h
            obtain rfl := beq_iff_eq.mp hCond
            refine ⟨rfl, rfl, (fun o ho => List.mem_singleton.mp ho ▸ rfl), by simp,
              (fun _ he => by cases he), fun m1 hm1 => ?_⟩
            cases hm1
            refine ⟨rfl, ?_⟩
            simp only [execCheckedList, execInsnChecked, evalAlu64Checked, bind, Except.bind,
              pure, Except.pure, execInsn, evalAlu64]
            exact congrArg Except.ok (setReg_overwrite m r1 _ _).symm
          · cases h
        | _ => cases h
      | alu64Reg op2 r2 r3 =>
        cases op2 with
        | mov =>
          simp only [straightPairRewrite] at h
          split at h
          · rename_i hCond
            cases h
            simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hCond
            rcases hCond with ⟨rfl, hNe⟩
            refine ⟨rfl, rfl, (fun o ho => List.mem_singleton.mp ho ▸ rfl), by simp,
              (fun _ he => by cases he), fun m1 hm1 => ?_⟩
            cases hm1
            refine ⟨rfl, ?_⟩
            simp only [execCheckedList, execInsnChecked, evalAlu64Checked, bind, Except.bind,
              pure, Except.pure, execInsn, evalAlu64, setReg_ne m r1 r3 _ (fun he => hNe he.symm)]
            exact congrArg Except.ok (setReg_overwrite m r1 _ _).symm
          · cases h
        | _ => cases h
      | _ => cases h
    | add =>
      cases b with
      | alu64Imm op2 r2 k2 =>
        cases op2 with
        | add =>
          simp only [straightPairRewrite] at h
          split at h
          · rename_i hEqR
            obtain rfl := beq_iff_eq.mp hEqR
            split at h
            · rename_i hRng
              cases h
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hRng
              refine ⟨rfl, rfl, ?_, ?_, (fun _ he => by cases he), fun m1 hm1 => ?_⟩
              · intro o ho
                split at ho
                · cases ho
                · rw [List.mem_singleton.mp ho]
                  rfl
              · split
                · simp
                · simp
              · cases hm1
                have hCmb := peephole_add64_combine_sound r1 k1 k2 m hRng.1 hRng.2
                simp only [execStraight] at hCmb
                refine ⟨rfl, ?_⟩
                by_cases hZ : k1.toInt + k2.toInt = 0
                · simp only [hZ, beq_self_eq_true, ↓reduceIte, execCheckedList]
                  have hId : execInsn (.alu64Imm .add r1 (Int32.ofInt 0)) m = m := by
                    have hSe : signExt32 (Int32.ofInt 0) = 0 := by decide
                    cases m
                    simp only [execInsn, evalAlu64, hSe, UInt64.add_zero, MachState.setReg]
                    congr 1
                    funext r
                    split
                    · next heq => rw [beq_iff_eq.mp heq]
                    · rfl
                  rw [hZ] at hCmb
                  exact congrArg Except.ok (hCmb.trans hId).symm
                · have hZb : (k1.toInt + k2.toInt == 0) = false := beq_false_of_ne hZ
                  simp only [hZb, Bool.false_eq_true, ↓reduceIte, execCheckedList, execInsnChecked,
                    evalAlu64Checked, bind, Except.bind, pure, Except.pure]
                  exact congrArg Except.ok hCmb.symm
            · cases h
          · cases h
        | _ => cases h
      | _ => cases h
    | _ => cases h
  | stx sz1 b1 s1 o1 =>
    cases sz1 with
    | b8 =>
      cases b with
      | ldx sz2 d2 b2 o2 =>
        cases sz2 with
        | b8 =>
          simp only [straightPairRewrite] at h
          split at h
          · rename_i hCond
            cases h
            simp only [Bool.and_eq_true, beq_iff_eq] at hCond
            rcases hCond with ⟨rfl, rfl⟩
            refine ⟨rfl, rfl, ?_, ?_, (fun _ he => by cases he), fun m1 hm1 => ?_⟩
            · intro o ho
              split at ho
              · rw [List.mem_singleton.mp ho]
                rfl
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
                rcases ho with rfl | rfl
                · rfl
                · rfl
            · split
              · simp
              · simp
            · cases hm1
              refine ⟨rfl, ?_⟩
              by_cases hD : d2 = s1
              · subst hD
                have hS := peephole_stx_ldx_b8_same_sound b1 d2 o1 m
                simp only [execStraight] at hS
                simp [execCheckedList, execInsnChecked, hS]
              · have hDb : (d2 == s1) = false := beq_false_of_ne hD
                have hS := peephole_stx_ldx_b8_diff_sound b1 s1 d2 o1 m
                simp only [execStraight] at hS
                simp only [hDb, Bool.false_eq_true, ↓reduceIte, execCheckedList, execInsnChecked,
                  evalAlu64Checked, bind, Except.bind, pure, Except.pure]
                exact congrArg Except.ok hS.symm
          · cases h
        | _ => cases h
      | _ => cases h
    | _ => cases h
  | ldx sz d base off =>
    cases b with
    | alu32Reg op2 d2 d3 =>
      cases op2 with
      | mov =>
        simp only [straightPairRewrite] at h
        split at h
        · rename_i hCond
          cases h
          simp only [Bool.and_eq_true, beq_iff_eq] at hCond
          rcases hCond with ⟨⟨hSz, rfl⟩, rfl⟩
          refine ⟨rfl, rfl, (fun o ho => List.mem_singleton.mp ho ▸ rfl), by simp,
            (fun _ he => by cases he), fun m1 hm1 => ?_⟩
          cases hm1
          have hMvOk : execInsnChecked (.alu32Reg .mov d d) (execInsn (.ldx sz d base off) m) =
              .ok (execInsn (.alu32Reg .mov d d) (execInsn (.ldx sz d base off) m)) := rfl
          have hLt : ((execInsn (.ldx sz d base off) m).regs d).toNat < 4294967296 := by
            simp only [execInsn, setReg_same]
            exact loadBytes_narrow_lt m.mem _ sz (fun he => by cases (he ▸ hSz))
          rw [exec_mov32_self_id d _ hLt] at hMvOk ⊢
          exact ⟨hMvOk, rfl⟩
        · cases h
      | _ => cases h
    | _ => cases h
  | alu32Reg op1 d s =>
    cases b with
    | alu32Reg op2 d2 d3 =>
      cases op2 with
      | mov =>
        simp only [straightPairRewrite] at h
        split at h
        · rename_i hCond
          cases h
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hCond
          rcases hCond with ⟨⟨hNSx, rfl⟩, rfl⟩
          refine ⟨rfl, rfl, (fun o ho => List.mem_singleton.mp ho ▸ rfl), by simp,
            (fun _ _ => rfl), fun m1 hm1 => ?_⟩
          have hMvOk : execInsnChecked (.alu32Reg .mov d d) m1 = .ok (execInsn (.alu32Reg .mov d d) m1) := rfl
          have hLt : (m1.regs d).toNat < 4294967296 := by
            simp only [execInsnChecked, bind, Except.bind, pure, Except.pure] at hm1
            cases hE : evalAlu32SBPFChecked op1 (m.regs d) (m.regs s) with
            | error e => simp [hE] at hm1
            | ok v =>
              simp only [hE, Except.ok.injEq] at hm1
              subst hm1
              rw [setReg_same]
              exact evalAlu32SBPFChecked_narrow_lt hNSx hE
          rw [exec_mov32_self_id d m1 hLt] at hMvOk ⊢
          exact ⟨hMvOk, by simp [execCheckedList, hm1]⟩
        · cases h
      | _ => cases h
    | _ => cases h
  | alu32Imm op1 d imm =>
    cases b with
    | alu32Reg op2 d2 d3 =>
      cases op2 with
      | mov =>
        simp only [straightPairRewrite] at h
        split at h
        · rename_i hCond
          cases h
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hCond
          rcases hCond with ⟨⟨hNSx, rfl⟩, rfl⟩
          refine ⟨rfl, rfl, (fun o ho => List.mem_singleton.mp ho ▸ rfl), by simp,
            (fun _ _ => rfl), fun m1 hm1 => ?_⟩
          have hMvOk : execInsnChecked (.alu32Reg .mov d d) m1 = .ok (execInsn (.alu32Reg .mov d d) m1) := rfl
          have hLt : (m1.regs d).toNat < 4294967296 := by
            simp only [execInsnChecked, bind, Except.bind, pure, Except.pure] at hm1
            cases hE : evalAlu32SBPFChecked op1 (m.regs d) (zeroExt32 imm) with
            | error e => simp [hE] at hm1
            | ok v =>
              simp only [hE, Except.ok.injEq] at hm1
              subst hm1
              rw [setReg_same]
              exact evalAlu32SBPFChecked_narrow_lt hNSx hE
          rw [exec_mov32_self_id d m1 hLt] at hMvOk ⊢
          exact ⟨hMvOk, by simp [execCheckedList, hm1]⟩
        · cases h
      | _ => cases h
    | _ => cases h
  | _ => cases h

end LeanSVM.SBPF.PeepholePair

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM
  (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.SBPF.PeepholePair.")
