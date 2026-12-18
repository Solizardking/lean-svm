/- LeanSVM.Compiler.SpillTransfer (M11a, `#169` / `lean-svm#73`): abstract-interpretation transfer,
   join, block-entry, call, and return soundness over `SpillSafe` / `SpillSafeProofs`. -/
import LeanSVM.Compiler.SpillSafeProofs
import LeanSVM.Compiler.LowerProofs
import LeanSVM.Compiler.ProgramRefinement
import LeanSVM.Compiler.ProgramBlockRefinement
import LeanSVM.Verify.Hygiene
namespace LeanSVM.Compiler.SpillTransfer
open LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.SpillSafeProofs
/-! ## 1. Abstract Environment and Lattice Ordering -/
structure SpillEnv where
  entries : List (VReg × SpillVal)
  deriving Repr, BEq, Inhabited
def SpillEnv.getList : List (VReg × SpillVal) → VReg → SpillVal
  | [], _ => .unknown
  | (k, v) :: rest, r => if k == r then v else SpillEnv.getList rest r
def SpillEnv.get (env : SpillEnv) (r : VReg) : SpillVal := SpillEnv.getList env.entries r
def SpillEnv.set (env : SpillEnv) (r : VReg) (v : SpillVal) : SpillEnv := ⟨(r, v) :: env.entries⟩
/-- Concrete `IRState` models abstract `SpillEnv` at stack frame `(sp, frameLo)`. -/
def SpillEnvModels (sp frameLo : Int) (env : SpillEnv) (st : IRState) : Prop :=
  (st.stackPtr.toNat : Int) = sp ∧ ∀ r : VReg, (env.get r).Models sp frameLo (st.vregs r)
/-- Decidable partial order on `SpillVal`. -/
def SpillVal.le (a b : SpillVal) : Bool :=
  if a == .bot || b == .unknown || a == b then true
  else match spillAddr a, spillAddr b with
  | .inputPtr l h, .inputPtr x y => decide (x ≤ l ∧ h ≤ y)
  | .stackPtr bl bh l h, .stackPtr cl ch x y => bl == cl && bh == ch && decide (cl ≤ x ∧ x ≤ l ∧ h ≤ y ∧ y ≤ ch)
  | .purePtrBox m, .purePtrBox n => decide (n ≤ m)
  | .numAccs l h, .numAccs x y => decide (x ≤ l ∧ h ≤ y)
  | .const c, .range x y => decide (x ≤ (c.toNat : Int) ∧ (c.toNat : Int) ≤ y)
  | .range l h, .range x y | .header _ _ l h, .range x y
  | .header _ _ l h, .header _ _ x y | .bits l h _ _, .range x y => decide (x ≤ l ∧ h ≤ y)
  | .bits l h m v, .bits x y n u => decide (x ≤ l ∧ h ≤ y) && m == n && v == u
  | _, _ => false
def SpillEnv.le (a b : SpillEnv) : Bool := b.entries.all (fun p => SpillVal.le (a.get p.1) (b.get p.1))
theorem spillVal_le_sound (sp frameLo : Int) (a b : SpillVal) (w : UInt64)
    (hLe : SpillVal.le a b = true) (hMod : a.Models sp frameLo w) : b.Models sp frameLo w := by
  unfold SpillVal.le at hLe
  split at hLe
  · rename_i hT
    simp only [Bool.or_eq_true, beq_iff_eq] at hT
    rcases hT with (rfl | rfl) | rfl
    · exact False.elim hMod
    · exact trivial
    · exact hMod
  · unfold SpillVal.Models at hMod ⊢
    split at hLe
    all_goals try exact Bool.noConfusion hLe
    all_goals rename_i ha hb
    all_goals rw [ha] at hMod
    all_goals rw [hb]
    all_goals simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hLe
    all_goals try omega
    all_goals try (rcases hMod with rfl
                   omega)
    all_goals try (rcases hMod with ⟨_, _, _, _, _⟩
                   rcases hLe with ⟨⟨rfl, rfl⟩, _⟩
                   omega)
    rcases hMod with ⟨_, _, h3⟩
    rcases hLe with ⟨⟨⟨_, _⟩, rfl⟩, rfl⟩
    exact ⟨by omega, by omega, h3⟩
private theorem getList_none (r : VReg) :
    ∀ xs : List (VReg × SpillVal), (∀ v, (r, v) ∉ xs) → SpillEnv.getList xs r = .unknown
  | [], _ => rfl
  | (k, v) :: rest, hNot => by
    have hbeq : (k == r) = false := beq_false_of_ne (fun hk => hNot v (hk ▸ List.mem_cons_self))
    simp only [SpillEnv.getList, hbeq, Bool.false_eq_true, ↓reduceIte]
    exact getList_none r rest (fun v' hm => hNot v' (List.mem_cons_of_mem _ hm))
theorem spillEnv_le_sound (sp frameLo : Int) (a b : SpillEnv) (st : IRState)
    (hLe : a.le b = true) (hMod : SpillEnvModels sp frameLo a st) : SpillEnvModels sp frameLo b st := by
  refine ⟨hMod.1, fun r => ?_⟩
  by_cases hMem : ∃ v, (r, v) ∈ b.entries
  · rcases hMem with ⟨v, hv⟩
    exact spillVal_le_sound sp frameLo (a.get r) (b.get r) (st.vregs r) (List.all_eq_true.mp hLe (r, v) hv) (hMod.2 r)
  · simp [SpillEnv.get, getList_none r b.entries (fun v hv => hMem ⟨v, hv⟩), SpillVal.Models, spillAddr]
/-! ## 2. Join Soundness (`spillJoin_sound`) -/
def spillValJoin (a b : SpillVal) (widen : Bool := false) : SpillVal :=
  if a == .bot then b else if b == .bot || a == b then a else
  match spillAddr a, spillAddr b with
  | .numAccs l h, .numAccs x y => .numAccs (min l x) (max h y)
  | .inputPtr l h, .inputPtr x y => if !widen || l == h then .inputPtr (min l x) (max h y)
      else if l ≤ x && y ≤ h then .inputPtr l h else .unknown
  | .stackPtr bl bh l h, .stackPtr cl ch x y => if bl == cl && bh == ch && bl ≤ min l x && max h y ≤ bh then
      .stackPtr bl bh (min l x) (max h y) else .unknown
  | .purePtrBox m, .purePtrBox n => .purePtrBox (min m n)
  | .const _, .const _ | .range .., .const _ | .const _, .range .. | .range .., .range .. =>
      .range (if widen && (spillRange b).1 < (spillRange a).1 then 0 else min (spillRange a).1 (spillRange b).1)
        (if widen && (spillRange b).2 > (spillRange a).2 then 2 ^ 64 - 1 else max (spillRange a).2 (spillRange b).2)
  | _, _ => .unknown
def SpillEnv.join (a b : SpillEnv) (widen : Bool := false) : SpillEnv :=
  ⟨a.entries.map (fun p => (p.1, spillValJoin (a.get p.1) (b.get p.1) widen))⟩
theorem spillVal_join_sound (sp frameLo : Int) (a b : SpillVal) (w : UInt64) (widen : Bool := false)
    (hBranch : a.Models sp frameLo w ∨ b.Models sp frameLo w) : (spillValJoin a b widen).Models sp frameLo w := by
  have _ := w.toNat_lt
  unfold spillValJoin
  split
  · rename_i hB
    rw [beq_iff_eq.mp hB] at hBranch
    exact hBranch.elim False.elim id
  · split
    · rename_i hT
      simp only [Bool.or_eq_true, beq_iff_eq] at hT
      rcases hT with rfl | rfl
      · exact hBranch.elim id False.elim
      · exact hBranch.elim id id
    · split
      all_goals try exact trivial
      all_goals rename_i ha hb
      all_goals try (split
                     all_goals try exact trivial
                     all_goals try split
                     all_goals try exact trivial)
      all_goals try (simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at *
                     try rcases ‹(_ ∧ _) ∧ _› with ⟨⟨⟨rfl, rfl⟩, _⟩, _⟩
                     unfold SpillVal.Models at hBranch ⊢
                     rw [ha, hb] at hBranch
                     simp only [spillAddr] at hBranch ⊢
                     omega)
      all_goals (rcases hBranch with hMod | hMod
                 all_goals have _ := spillRange_models sp frameLo _ w hMod
                 all_goals simp only [SpillVal.Models, spillAddr]
                 all_goals try split
                 all_goals try split
                 all_goals omega)
private theorem getList_map_or (f : VReg → SpillVal) (r : VReg) :
    ∀ xs : List (VReg × SpillVal), SpillEnv.getList (xs.map fun p => (p.1, f p.1)) r = f r ∨
      SpillEnv.getList (xs.map fun p => (p.1, f p.1)) r = .unknown
  | [] => Or.inr rfl
  | (k, _) :: rest => by
    simp only [List.map_cons, SpillEnv.getList]
    by_cases hkr : k = r
    · exact Or.inl (by simp [hkr])
    · simp only [beq_false_of_ne hkr, Bool.false_eq_true, ↓reduceIte]
      exact getList_map_or f r rest
/-- Pointwise join soundness lifted to `SpillEnv`: both left and right branches model `a.join b`. -/
theorem spillJoin_sound (sp frameLo : Int) (a b : SpillEnv) (st : IRState) (widen : Bool := false)
    (hBranch : SpillEnvModels sp frameLo a st ∨ SpillEnvModels sp frameLo b st) :
    SpillEnvModels sp frameLo (a.join b widen) st := by
  refine ⟨hBranch.elim And.left And.left, fun r => ?_⟩
  rcases getList_map_or (fun k => spillValJoin (a.get k) (b.get k) widen) r a.entries with hEq | hUnk
  · rw [SpillEnv.get, SpillEnv.join, hEq]
    exact spillVal_join_sound sp frameLo (a.get r) (b.get r) (st.vregs r) widen (hBranch.imp (·.2 r) (·.2 r))
  · rw [SpillEnv.get, SpillEnv.join, hUnk]
    exact trivial
/-! ## 3. Statement Transfer and Write Safety (`checkSpillStmt`, `spillTransfer_sound`) -/
private theorem toNat_add_signExt16 (w : UInt64) (off : Int16)
    (hLo : 0 ≤ (w.toNat : Int) + off.toInt) (hHi : (w.toNat : Int) + off.toInt < 2 ^ 64) :
    ((w + signExt16 off).toNat : Int) = (w.toNat : Int) + off.toInt := by
  have hExt : (signExt16 off).toNat = (off.toInt % (2 ^ 64 : Int)).toNat := by
    simp [signExt16, Int64.ofInt, UInt64.toNat]
  have ⟨_, _⟩ := And.intro off.le_toInt off.toInt_lt
  rw [UInt64.toNat_add, hExt]
  by_cases hN : 0 ≤ off.toInt
  · rw [Int.emod_eq_of_lt hN (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · have hM : off.toInt % (2 ^ 64 : Int) = 2 ^ 64 + off.toInt := by
      rw [← Int.add_emod_right off.toInt (2 ^ 64), Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    have hS : w.toNat + ((2 ^ 64 : Int) + off.toInt).toNat = 2 ^ 64 + ((w.toNat : Int) + off.toInt).toNat := by omega
    rw [hM, hS, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    omega
def spillShiftAddrRange (spLo spHi : Int) (p : SpillVal) (off : Int16) : SpillVal :=
  match spillAddr p with
  | .inputPtr l h => if 0 ≤ 0x400000000 + l + off.toInt && 0x400000000 + h + off.toInt < 2 ^ 64 then
      .inputPtr (l + off.toInt) (h + off.toInt) else .unknown
  | .stackPtr bl bh l h => if bl ≤ l + off.toInt && h + off.toInt ≤ bh && 0 ≤ spLo + l + off.toInt &&
      spHi + h + off.toInt < 2 ^ 64 then .stackPtr bl bh (l + off.toInt) (h + off.toInt) else .unknown
  | _ => .unknown
def spillShiftAddr (sp : Int) (p : SpillVal) (off : Int16) : SpillVal := spillShiftAddrRange sp sp p off
theorem spillShiftAddrRange_sound (sp spLo spHi frameLo : Int) (p : SpillVal) (w : UInt64) (off : Int16)
    (hLo : spLo ≤ sp) (hHi : sp ≤ spHi) (hMod : p.Models sp frameLo w) :
    (spillShiftAddrRange spLo spHi p off).Models sp frameLo (w + signExt16 off) := by
  dsimp only [spillShiftAddrRange]
  unfold SpillVal.Models at hMod
  split
  all_goals try exact trivial
  all_goals rename_i hp
  all_goals rw [hp] at hMod
  all_goals split
  all_goals try exact trivial
  all_goals simp only [Bool.and_eq_true, decide_eq_true_eq] at *
  all_goals have _ := toNat_add_signExt16 w off (by omega) (by omega)
  all_goals simp only [SpillVal.Models, spillAddr]
  all_goals omega
theorem spillShiftAddr_sound (sp frameLo : Int) (p : SpillVal) (w : UInt64) (off : Int16)
    (hMod : p.Models sp frameLo w) : (spillShiftAddr sp p off).Models sp frameLo (w + signExt16 off) :=
  spillShiftAddrRange_sound sp sp sp frameLo p w off (Int.le_refl _) (Int.le_refl _) hMod
def spillBinTransfer (op : BinOp) (a b : SpillVal) : SpillVal :=
  match a, b with
  | .const x, .const y => (op.evalConst x y).map SpillVal.const |>.getD .unknown
  | _, _ => match op, spillAddr a, spillAddr b with
    | .add64, .inputPtr l h, .const c => if 0 ≤ 0x400000000 + l && 0x400000000 + h + c.toNat < 2 ^ 64 then
        .inputPtr (l + c.toNat) (h + c.toNat) else .unknown
    | .add64, .inputPtr l1 h1, .range l2 h2 =>
        if 0 ≤ l2 && 0 ≤ 0x400000000 + l1 && 0x400000000 + h1 + h2 < 2 ^ 64 then
          .inputPtr (l1 + l2) (h1 + h2) else .unknown
    | .add64, .range l h, .const c => if 0 ≤ l && l ≤ h && h + c.toNat < 2 ^ 64 then
        spillBin .add64 (.range l h) (.const c) else .unknown
    | .sub64, .inputPtr l h, .const c => if (c.toNat : Int) ≤ 0x400000000 + l && 0x400000000 + h < 2 ^ 64 then
        .inputPtr (l - c.toNat) (h - c.toNat) else .unknown
    | .sub64, .range l h, .const c => if (c.toNat : Int) ≤ l && h < 2 ^ 64 then
        .range (l - c.toNat) (h - c.toNat) else .unknown
    | .and64, .range _ h, .const _ => .range 0 h
    | _, _, _ => .unknown
theorem spillBinTransfer_sound (sp frameLo : Int) (op : BinOp) (a b : SpillVal) (w z : UInt64)
    (hA : a.Models sp frameLo w) (hB : b.Models sp frameLo z) :
    (spillBinTransfer op a b).Models sp frameLo (evalBinOp op w z) := by
  unfold spillBinTransfer
  split
  · rcases hA, hB with ⟨rfl, rfl⟩
    cases hc : op.evalConst w z with
    | none => exact trivial
    | some r =>
      simp only [Option.map_some, Option.getD_some, SpillVal.Models, spillAddr]
      cases op
      all_goals simp only [BinOp.evalConst, evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64,
        evalAlu32, Bool.false_eq_true, ↓reduceIte] at hc ⊢
      all_goals try split at hc
      all_goals simp_all
  · unfold SpillVal.Models at hA hB
    split
    all_goals try exact trivial
    all_goals rename_i ha hb
    all_goals rw [ha] at hA
    all_goals rw [hb] at hB
    all_goals dsimp only at hA hB
    all_goals try (
      simp only [SpillVal.Models, spillAddr, evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64,
        Bool.false_eq_true, ↓reduceIte, UInt64.toNat_and]
      have hAnd : (w.toNat &&& z.toNat) ≤ w.toNat := Nat.and_le_left
      omega)
    all_goals split
    all_goals try exact trivial
    all_goals rename_i hCond
    all_goals simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
    all_goals try (
      simp only [SpillVal.Models, spillAddr, evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64,
        Bool.false_eq_true, ↓reduceIte]
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
      omega)
    all_goals subst hB
    all_goals try exact spillBin_bounded_sound sp frameLo _ _ z w hCond.1.1 hCond.1.2 hCond.2 hA
    all_goals simp only [SpillVal.Models, spillAddr, evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64,
      Bool.false_eq_true, ↓reduceIte]
    all_goals try (rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
                   omega)
    all_goals rw [UInt64.toNat_sub_of_le w z (UInt64.le_iff_toNat_le.mpr (by omega))]
    all_goals omega
def spillFrameSlotRange (spLo spHi frameLo : Int) (stackAllocBytes : Nat) (off : Int16) : SpillVal :=
  let bl : Int := -(stackAllocBytes : Int)
  if frameLo ≤ spLo + bl && bl ≤ off.toInt && off.toInt ≤ 0 && 0 ≤ spLo + off.toInt &&
      spHi + off.toInt < 2 ^ 64 then .stackPtr bl 0 off.toInt off.toInt else .unknown
def spillFrameSlot (sp frameLo : Int) (stackAllocBytes : Nat) (off : Int16) : SpillVal :=
  spillFrameSlotRange sp sp frameLo stackAllocBytes off
def spillStmtEnvRange (spLo spHi frameLo : Int) (stackAllocBytes : Nat) (env : SpillEnv) : Stmt → SpillEnv
  | .constImm d val => env.set d (.const val)
  | .constRodata d _ => env.set d .rodataPtr
  | .mov d src => env.set d (env.get src)
  | .binOp op d l r => env.set d (spillBinTransfer op (env.get l) (env.get r))
  | .binImm op d l i =>
      env.set d (spillBinTransfer op (env.get l) (.const (if op.is32 then zeroExt32 i else signExt32 i)))
  | .cmp op d l r =>
      env.set d ((spillCmp op (env.get l) (env.get r)).map (fun b => .const (if b then 1 else 0)) |>.getD (.range 0 1))
  | .stackAddr d off => env.set d (spillFrameSlotRange spLo spHi frameLo stackAllocBytes off)
  | .neg64 d _ | .load _ d _ _ | .loadStack _ d _ | .rodataLoad _ d _ _ _
  | .syscall (some d) _ _ => env.set d .unknown
  | .store .. | .storeImm .. | .storeStack .. | .storeStackImm ..
  | .syscall none _ _ | .call .. => env
def spillStmtEnv (sp frameLo : Int) (stackAllocBytes : Nat) (env : SpillEnv) : Stmt → SpillEnv :=
  spillStmtEnvRange sp sp frameLo stackAllocBytes env
/-- Exact `(pointer, byteLen)` output buffers unconditionally overwritten on success by syscall `sym`. -/
def syscallWriteSpans (env : SpillEnv) (sym : String) (args : Array VReg) : List (SpillVal × Nat) :=
  let a (i : Nat) := (args[i]?.map env.get).getD .unknown
  if sym == "sol_memset_" || sym == "sol_memcpy_" then
    match a 2 with
    | .const n => [(a 0, n.toNat)]
    | _ => []
  else if sym == "sol_memcmp_" then [(a 3, 4)]
  else if sym == "sol_sha256" || sym == "sol_keccak256" || sym == "sol_blake3" then [(a 2, 32)]
  else if sym == "sol_get_clock_sysvar" then [(a 0, 40)]
  else if sym == "sol_get_rent_sysvar" then [(a 0, 24)]
  else []

/-- Check that a syscall's memory-writing arguments are verified spill-disjoint (or reject). -/
def checkSpillSyscallWrites (env : SpillEnv) (sym : String) (args : Array VReg) : Bool :=
  let a (i : Nat) := (args[i]?.map env.get).getD .unknown
  if sym == "sol_log_" || sym == "sol_log_64_" ||
      sym == "sol_log_compute_units_" || sym == "sol_set_return_data" then true
  else if sym == "sol_memcpy_" || sym == "sol_memmove_" || sym == "sol_memset_" then
    match a 2 with
    | .const n => spillWritable (a 0) n.toNat
    | .range _ h | .bits _ h _ _ => decide (0 ≤ h) && spillWritable (a 0) h.toNat
    | _ => false
  else if sym == "sol_memcmp_" || sym == "sol_sha256" || sym == "sol_keccak256" || sym == "sol_blake3" ||
      sym == "sol_get_clock_sysvar" || sym == "sol_get_rent_sysvar" then
    (syscallWriteSpans env sym args).all fun pn => spillWritable pn.1 pn.2
  else if sym == "sol_secp256k1_recover" then spillWritable (a 3) 64
  else if sym == "sol_create_program_address" then spillWritable (a 3) 32
  else if sym == "sol_try_find_program_address" then
    spillWritable (a 3) 32 && spillWritable (a 4) 1
  else if sym == "sol_get_return_data" then
    match a 1 with
    | .const n => n == 0 || (spillWritable (a 0) n.toNat && spillWritable (a 2) 32)
    | .range _ h | .bits _ h _ _ =>
        decide (0 ≤ h) && (h == 0 || (spillWritable (a 0) h.toNat && spillWritable (a 2) 32))
    | _ => false
  else false
def checkSpillStmtRange (spLo spHi frameLo : Int) (stackAllocBytes : Nat)
    (preEnv postEnv : SpillEnv) (s : Stmt) : Bool :=
  let writeOk := match s with
    | .store sz b o _ | .storeImm sz b o _ =>
        spillWritable (spillShiftAddrRange spLo spHi (preEnv.get b) o) (rodataStride sz)
    | .storeStack sz o _ | .storeStackImm sz o _ =>
        spillWritable (spillFrameSlotRange spLo spHi frameLo stackAllocBytes o) (rodataStride sz)
    | .syscall _ sym args => checkSpillSyscallWrites preEnv sym args
    | _ => true
  writeOk && (spillStmtEnvRange spLo spHi frameLo stackAllocBytes preEnv s).le postEnv
def checkSpillStmt (sp frameLo : Int) (stackAllocBytes : Nat) (preEnv postEnv : SpillEnv) (s : Stmt) : Bool :=
  checkSpillStmtRange sp sp frameLo stackAllocBytes preEnv postEnv s
private theorem spillEnvModels_set (sp frameLo : Int) (env : SpillEnv) (st : IRState)
    (d : VReg) (av : SpillVal) (cv : UInt64)
    (hMod : SpillEnvModels sp frameLo env st) (hVal : av.Models sp frameLo cv) :
    SpillEnvModels sp frameLo (env.set d av) (st.setVReg d cv) := by
  refine ⟨hMod.1, fun r => ?_⟩
  by_cases hrd : r = d
  · subst hrd
    simpa [SpillEnv.set, SpillEnv.get, SpillEnv.getList] using hVal
  · simp only [SpillEnv.set, SpillEnv.get, SpillEnv.getList, beq_false_of_ne (Ne.symm hrd),
      Bool.false_eq_true, ↓reduceIte, IRState.setVReg_ne st d r cv hrd]
    exact hMod.2 r
/-- Range-parametric statement transfer soundness over all `sp ∈ [spLo, spHi]`. -/
theorem spillTransferRange_sound (sp spLo spHi frameLo : Int) (stackAllocBytes : Nat)
    (preEnv postEnv : SpillEnv) (s : Stmt) (st st' : IRState)
    (hLo : spLo ≤ sp) (hHi : sp ≤ spHi)
    (hPre : SpillEnvModels sp frameLo preEnv st) (hEval : evalIRStmt s st = some st')
    (hCheck : checkSpillStmtRange spLo spHi frameLo stackAllocBytes preEnv postEnv s = true) :
    SpillEnvModels sp frameLo postEnv st' := by
  simp only [checkSpillStmtRange, Bool.and_eq_true] at hCheck
  apply spillEnv_le_sound sp frameLo _ postEnv st' hCheck.2
  cases s
  all_goals simp only [evalIRStmt] at hEval
  all_goals try contradiction
  all_goals try simp only [Option.some.injEq] at hEval
  all_goals try exact hEval ▸ hPre
  all_goals try exact hEval ▸ spillEnvModels_set sp frameLo preEnv st _ _ _ hPre trivial
  all_goals try exact hEval ▸ spillEnvModels_set sp frameLo preEnv st _ _ _ hPre rfl
  all_goals try exact hEval ▸ spillEnvModels_set sp frameLo preEnv st _ _ _ hPre (hPre.2 _)
  · split at hEval
    all_goals try contradiction
    split at hEval
    all_goals try contradiction
    simp only [Option.some.injEq] at hEval
    exact hEval ▸ spillEnvModels_set sp frameLo preEnv st _ _ _ hPre
      (spillBinTransfer_sound sp frameLo _ _ _ _ _ (hPre.2 _) (hPre.2 _))
  · split at hEval
    all_goals try contradiction
    split at hEval
    all_goals try contradiction
    simp only [Option.some.injEq] at hEval
    rename_i op _ l imm _ _
    have hEq : evalBinImm op (st.vregs l) imm =
        evalBinOp op (st.vregs l) (if op.is32 then zeroExt32 imm else signExt32 imm) := by
      unfold evalBinImm evalBinOp
      cases op.is32
      all_goals rfl
    rw [← hEval, hEq]
    exact spillEnvModels_set sp frameLo preEnv st _ _ _ hPre
      (spillBinTransfer_sound sp frameLo op _ _ _ _ (hPre.2 l) rfl)
  · rw [← hEval]
    apply spillEnvModels_set sp frameLo preEnv st _ _ _ hPre
    cases hCmp : spillCmp _ (preEnv.get _) (preEnv.get _) with
    | none =>
      simp only [Option.map_none, Option.getD_none, SpillVal.Models, spillAddr]
      split
      all_goals decide
    | some b => simp [spillCmp_sound sp frameLo _ _ _ _ _ b (hPre.2 _) (hPre.2 _) hCmp, SpillVal.Models, spillAddr]
  · rw [← hEval]
    rename_i _ off
    apply spillEnvModels_set sp frameLo preEnv st _ _ _ hPre
    dsimp only [spillFrameSlotRange]
    have _ := hPre.1
    split
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at *
      have _ := toNat_add_signExt16 st.stackPtr off (by omega) (by omega)
      simp only [SpillVal.Models, spillAddr]
      omega
    · exact trivial
/-- Statement transfer soundness: any non-trapping `evalIRStmt` step preserves `SpillEnvModels`. -/
theorem spillTransfer_sound (sp frameLo : Int) (stackAllocBytes : Nat)
    (preEnv postEnv : SpillEnv) (s : Stmt) (st st' : IRState)
    (hPre : SpillEnvModels sp frameLo preEnv st) (hEval : evalIRStmt s st = some st')
    (hCheck : checkSpillStmt sp frameLo stackAllocBytes preEnv postEnv s = true) :
    SpillEnvModels sp frameLo postEnv st' :=
  spillTransferRange_sound sp sp sp frameLo stackAllocBytes preEnv postEnv s st st'
    (Int.le_refl _) (Int.le_refl _) hPre hEval hCheck
theorem spillFrameSlotRange_sound (sp spLo spHi frameLo : Int) (stackAllocBytes : Nat) (off : Int16)
    (ir : IRState) (hLo : spLo ≤ sp) (hHi : sp ≤ spHi) (hSp : (ir.stackPtr.toNat : Int) = sp) :
    (spillFrameSlotRange spLo spHi frameLo stackAllocBytes off).Models sp frameLo
      (ir.stackPtr + signExt16 off) := by
  let v := spillFrameSlotRange spLo spHi frameLo stackAllocBytes off
  have hChk : checkSpillStmtRange spLo spHi frameLo stackAllocBytes ⟨[]⟩ ⟨[(0, v)]⟩ (.stackAddr 0 off) = true := by
    simp [checkSpillStmtRange, spillStmtEnvRange, SpillEnv.set, SpillEnv.le, SpillEnv.get,
      SpillEnv.getList, SpillVal.le, v]
  simpa [SpillEnv.get, SpillEnv.getList, IRState.setVReg] using
    (spillTransferRange_sound sp spLo spHi frameLo stackAllocBytes ⟨[]⟩ ⟨[(0, v)]⟩ (.stackAddr 0 off)
      ir (ir.setVReg 0 (ir.stackPtr + signExt16 off)) hLo hHi ⟨hSp, fun _ => trivial⟩ rfl hChk).2 0
/-- Checked `.store` statements write strictly outside the caller's spill region. -/
theorem spillStore_disjoint_spills (sp frameLo : Int) (stackAllocBytes : Nat)
    (preEnv postEnv : SpillEnv) (sz : MemSize) (base val : VReg) (off : Int16) (st : IRState)
    (hFrame : frameLo ≤ 0x300000000) (hPre : SpillEnvModels sp frameLo preEnv st)
    (hCheck : checkSpillStmt sp frameLo stackAllocBytes preEnv postEnv (.store sz base off val) = true) :
    spillRegionDisjointFromSpills sp frameLo (st.vregs base + signExt16 off) (rodataStride sz) := by
  simp only [checkSpillStmt, checkSpillStmtRange, Bool.and_eq_true] at hCheck
  exact spillWritable_disjoint_spills sp frameLo _ _ (rodataStride sz) hFrame
    (spillShiftAddr_sound sp frameLo (preEnv.get base) (st.vregs base) off (hPre.2 base)) hCheck.1
/-- Bridge from `spillRegionDisjointFromSpills` to frame-level `¬ inFrameSpill`:
    every byte of a non-wrapping region disjoint from `[STACK_MEM_LO, frameLo)` lies strictly
    outside any stack frame's spill slots when `STACK_MEM_LO + total ≤ sp` and `sp - base ≤ frameLo`. -/
theorem spillRegionDisjointFromSpills_not_inFrameSpill (spInt frameLo : Int)
    (addr : UInt64) (n : Nat) (sp : UInt64) (base total : Nat) (i : Nat)
    (hi : i < n) (hDisj : spillRegionDisjointFromSpills spInt frameLo addr n)
    (hNoWrap : addr.toNat + n ≤ 2 ^ 64)
    (hSpLo : 0x200000000 + total ≤ sp.toNat)
    (hSpHi : (sp.toNat : Int) - (base : Int) ≤ frameLo)
    (hTot : total ≤ 4096) :
    ¬ ProgramRefinement.inFrameSpill sp base total (addr + UInt64.ofNat i) := by
  intro ⟨off, k, hoLo, hoHi, hk, hEq⟩
  have hSpLt : sp.toNat < 2 ^ 64 := sp.toNat_lt
  have hMid := toNat_add_signExt16 sp off (by omega) (by omega)
  have hRhs : ((sp + signExt16 off + UInt64.ofNat k).toNat : Int) =
      (sp.toNat : Int) + off.toInt + k := by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hLhs : ((addr + UInt64.ofNat i).toNat : Int) = (addr.toNat : Int) + i := by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hEqNat := congrArg (fun x : UInt64 => (x.toNat : Int)) hEq
  rw [hLhs, hRhs] at hEqNat
  have hD := hDisj i hi
  omega
/-! ## 3b. Branch Condition Refinement (`spillRefineVal`, `spillRefineBranch`) -/
private def refineLoHi (x y rl rh : Int) : CmpOp → Int × Int
  | .eq  => (max x rl, min y rh)
  | .ult => (x, min y (rh - 1))
  | .ule => (x, min y rh)
  | .ugt => (max x (rl + 1), y)
  | .uge => (max x rl, y)
  | _    => (x, y)
def spillRefineVal (cur rhs : SpillVal) (op : CmpOp) : SpillVal :=
  match cur with
  | .unknown | .range .. | .const .. =>
    let (x, y) := spillRange cur
    let (rl, rh) := spillRange rhs
    let (lo, hi) := refineLoHi x y rl rh op
    if hi < lo then .bot
    else if lo == hi && 0 ≤ lo && hi < 2 ^ 64 then .const (UInt64.ofNat lo.toNat)
    else .range lo hi
  | _ => cur
def spillRefineVar (env : SpillEnv) (op : CmpOp) (lhs : VReg) (rhs : SpillVal) : SpillEnv :=
  env.set lhs (spillRefineVal (env.get lhs) rhs op)
def spillRefineBranch (env : SpillEnv) (t : Term) (taken : Bool) : SpillEnv :=
  match t with
  | .br cond _ _ _ _ => spillRefineVar env (if taken then .ne else .eq) cond (.const 0)
  | .brCmp op l r _ _ _ _ =>
      let op' := if taken then op else op.invert
      let vl := env.get l
      let vr := env.get r
      (env.set l (spillRefineVal vl vr op')).set r (spillRefineVal vr vl op'.flip)
  | .brCmpImm op l imm _ _ _ _ =>
      spillRefineVar env (if taken then op else op.invert) l (.const (signExt32 imm))
  | _ => env
private theorem evalU64_invert (op : CmpOp) (a b : UInt64) : op.invert.evalU64 a b = !(op.evalU64 a b) := by
  cases op
  all_goals simp only [CmpOp.invert, CmpOp.evalU64]
  all_goals try simp [bne, Bool.not_not]
  all_goals (apply Bool.eq_iff_iff.mpr
             simp [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, Int64.lt_iff_toInt_lt, Int64.le_iff_toInt_le]
             try omega)
private theorem evalU64_flip (op : CmpOp) (a b : UInt64) : op.flip.evalU64 b a = op.evalU64 a b := by
  cases op
  all_goals simp only [CmpOp.flip, CmpOp.evalU64]
  all_goals try (apply Bool.eq_iff_iff.mpr
                 simp
                 try omega)
  · simp [eq_comm]
  · simp [ne_comm]
private theorem refineLoHi_sound {x y rl rh : Int} {op : CmpOp} {w z : UInt64}
    (hx : x ≤ (w.toNat : Int) ∧ (w.toNat : Int) ≤ y)
    (hz : rl ≤ (z.toNat : Int) ∧ (z.toNat : Int) ≤ rh)
    (hCmp : op.evalU64 w z = true) :
    (refineLoHi x y rl rh op).1 ≤ (w.toNat : Int) ∧ (w.toNat : Int) ≤ (refineLoHi x y rl rh op).2 := by
  cases op
  all_goals simp only [CmpOp.evalU64] at hCmp
  all_goals simp only [refineLoHi]
  all_goals try simp only [beq_iff_eq, decide_eq_true_eq, gt_iff_lt, ge_iff_le,
    UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le] at hCmp
  all_goals try (have := congrArg UInt64.toNat hCmp
                 omega)
  all_goals omega
theorem spillRefineVal_sound (sp frameLo : Int) (cur rhs : SpillVal) (op : CmpOp) (w z : UInt64)
    (hCur : cur.Models sp frameLo w) (hRhs : rhs.Models sp frameLo z)
    (hCmp : op.evalU64 w z = true) :
    (spillRefineVal cur rhs op).Models sp frameLo w := by
  have ⟨hx, hy⟩ := spillRange_models sp frameLo cur w hCur
  have ⟨hrl, hrh⟩ := spillRange_models sp frameLo rhs z hRhs
  have hwLt : w.toNat < 2 ^ 64 := w.toNat_lt
  have hBd := refineLoHi_sound ⟨hx, hy⟩ ⟨hrl, hrh⟩ hCmp
  unfold spillRefineVal
  split
  all_goals try exact hCur
  all_goals dsimp only
  all_goals split
  all_goals try omega
  all_goals split
  all_goals try (simp only [SpillVal.Models, spillAddr]
                 omega)
  all_goals (
    rename_i hEq
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hEq
    simp only [SpillVal.Models, spillAddr]
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    omega)
private theorem spillEnvModels_update (sp frameLo : Int) (env : SpillEnv) (st : IRState)
    (d : VReg) (av : SpillVal) (hMod : SpillEnvModels sp frameLo env st)
    (hVal : av.Models sp frameLo (st.vregs d)) :
    SpillEnvModels sp frameLo (env.set d av) st := by
  refine ⟨hMod.1, fun r => ?_⟩
  by_cases hrd : r = d
  · subst hrd
    simpa [SpillEnv.set, SpillEnv.get, SpillEnv.getList] using hVal
  · simp only [SpillEnv.set, SpillEnv.get, SpillEnv.getList, beq_false_of_ne (Ne.symm hrd),
      Bool.false_eq_true, ↓reduceIte]
    exact hMod.2 r
theorem spillRefineVar_sound (sp frameLo : Int) (env : SpillEnv) (st : IRState)
    (op : CmpOp) (lhs : VReg) (rhs : SpillVal) (z : UInt64)
    (hMod : SpillEnvModels sp frameLo env st) (hRhs : rhs.Models sp frameLo z)
    (hCmp : op.evalU64 (st.vregs lhs) z = true) :
    SpillEnvModels sp frameLo (spillRefineVar env op lhs rhs) st :=
  spillEnvModels_update sp frameLo env st lhs _ hMod
    (spillRefineVal_sound sp frameLo (env.get lhs) rhs op (st.vregs lhs) z (hMod.2 lhs) hRhs hCmp)
theorem spillRefineBranch_sound (sp frameLo : Int) (env : SpillEnv) (t : Term) (st : IRState)
    (taken : Bool) (hMod : SpillEnvModels sp frameLo env st)
    (hCond : match t with
      | .br cond _ _ _ _ => (st.vregs cond != 0) = taken
      | .brCmp op l r _ _ _ _ => op.evalU64 (st.vregs l) (st.vregs r) = taken
      | .brCmpImm op l imm _ _ _ _ => op.evalU64 (st.vregs l) (signExt32 imm) = taken
      | _ => True) :
    SpillEnvModels sp frameLo (spillRefineBranch env t taken) st := by
  cases t with
  | br cond tB tA eB eA =>
    simp only [spillRefineBranch]
    cases taken
    · have hEq : CmpOp.eq.evalU64 (st.vregs cond) 0 = true := by
        simp only [CmpOp.evalU64, beq_iff_eq]
        simpa using hCond
      exact spillRefineVar_sound sp frameLo env st .eq cond (.const 0) 0 hMod rfl hEq
    · have hNe : CmpOp.ne.evalU64 (st.vregs cond) 0 = true := by
        simp only [CmpOp.evalU64]
        simpa using hCond
      exact spillRefineVar_sound sp frameLo env st .ne cond (.const 0) 0 hMod rfl hNe
  | brCmp op l r tB tA eB eA =>
    simp only [spillRefineBranch]
    have hOp : (if taken then op else op.invert).evalU64 (st.vregs l) (st.vregs r) = true := by
      cases taken
      · simp [evalU64_invert, hCond]
      · simpa using hCond
    have h1 := spillEnvModels_update sp frameLo env st l _ hMod
      (spillRefineVal_sound sp frameLo _ _ _ _ _ (hMod.2 l) (hMod.2 r) hOp)
    exact spillEnvModels_update sp frameLo _ st r _ h1
      (spillRefineVal_sound sp frameLo _ _ _ _ _ (hMod.2 r) (hMod.2 l) (by rwa [evalU64_flip]))
  | brCmpImm op l imm tB tA eB eA =>
    simp only [spillRefineBranch]
    have hOp : (if taken then op else op.invert).evalU64 (st.vregs l) (signExt32 imm) = true := by
      cases taken
      · simp [evalU64_invert, hCond]
      · simpa using hCond
    exact spillRefineVar_sound sp frameLo env st _ l (.const (signExt32 imm)) (signExt32 imm) hMod rfl hOp
  | jmp _ _ | ret _ | unreach => exact hMod
/-! ## 4. Block-Entry / CFG Edge Transfer (`checkSpillEdge`, `spillBlockEntry_sound`) -/
def bindSpillParams (env : SpillEnv) (params args : Array VReg) : SpillEnv :=
  (params.toList.zip (args.toList.map env.get)).foldl (fun acc kv => acc.set kv.1 kv.2) env
def checkSpillEdge (srcEnv dstEnv : SpillEnv) (params args : Array VReg) : Bool :=
  params.size == args.size && (bindSpillParams srcEnv params args).le dstEnv
private theorem bindParallel_models (sp frameLo : Int) (f : VReg → SpillVal) (g : VReg → UInt64)
    (hFG : ∀ r, (f r).Models sp frameLo (g r)) :
    ∀ (ps args : List VReg) (env : SpillEnv) (st : IRState), SpillEnvModels sp frameLo env st →
      SpillEnvModels sp frameLo ((ps.zip (args.map f)).foldl (fun acc kv => acc.set kv.1 kv.2) env)
        (bindParallelVals st (ps.zip (args.map g)))
  | [], _, _, _, hMod => hMod
  | _, [], _, _, hMod => by simp [List.zip_nil_right, bindParallelVals, hMod]
  | p :: ps, a :: args, env, st, hMod =>
      bindParallel_models sp frameLo f g hFG ps args (env.set p (f a)) (st.setVReg p (g a))
        (spillEnvModels_set sp frameLo env st p (f a) (g a) hMod (hFG a))
/-- Jumping across a CFG edge with block parameters preserves `SpillEnvModels`. -/
theorem spillBlockEntry_sound (sp frameLo : Int) (srcEnv dstEnv : SpillEnv)
    (params args : Array VReg) (st : IRState) (hSrc : SpillEnvModels sp frameLo srcEnv st)
    (hCheck : checkSpillEdge srcEnv dstEnv params args = true) :
    SpillEnvModels sp frameLo dstEnv (bindBlockParams params args st) := by
  simp only [checkSpillEdge, Bool.and_eq_true] at hCheck
  exact spillEnv_le_sound sp frameLo _ dstEnv _ hCheck.2
    (bindParallel_models sp frameLo srcEnv.get st.vregs hSrc.2 params.toList args.toList srcEnv st hSrc)
/-! ## 5. Call and Return Frame-Summary Transfer (`spillCall_sound`, `spillReturn_sound`) -/
structure SpillCallSummary where
  calleeParams : Array VReg
  calleeEntry  : SpillEnv
  calleeRetVal : SpillVal
  calleeInit   : List (Int × Int) := []
  calleeWrites : List (Int × Int) := []
  deriving Repr, BEq, Inhabited
def rebaseSpillVal (delta : Int) : SpillVal → SpillVal
  | .stackPtr bl bh l h => .stackPtr (bl + delta) (bh + delta) (l + delta) (h + delta) | v => v
/-- Rebase caller-stack pointers returned from a callee frame (`retDelta = calleeSp - callerSp`). -/
def rebaseReturnVal (retDelta : Int) : SpillVal → SpillVal
  | .stackPtr bl bh l h =>
      if bh ≤ -retDelta then .stackPtr (bl + retDelta) (bh + retDelta) (l + retDelta) (h + retDelta)
      else .unknown
  | .purePtrBox _ => .unknown
  | v => v
/-- Concrete dirty-absence model for `sp`-relative half-open byte spans `[iv.1, iv.2)`. -/
def SpillWrittenModels (D : UInt64 → Prop) (sp : UInt64) (w : List (Int × Int)) : Prop :=
  ∀ iv ∈ w, ∀ a : UInt64,
    (sp.toNat : Int) + iv.1 ≤ (a.toNat : Int) → (a.toNat : Int) < (sp.toNat : Int) + iv.2 → ¬ D a
/-- Insert and coalesce touching/overlapping `sp`-relative clean spans. -/
def writtenInsert (iv : Int × Int) : List (Int × Int) → List (Int × Int)
  | [] => [iv]
  | h :: t =>
    if h.1 ≤ iv.2 && iv.1 ≤ h.2 then writtenInsert (min h.1 iv.1, max h.2 iv.2) t
    else h :: writtenInsert iv t
def ivCoveredBy (x : Int × Int) (ws : List (Int × Int)) : Bool :=
  decide (x.2 ≤ x.1) || ws.any (fun y => decide (y.1 ≤ x.1 ∧ x.2 ≤ y.2))
def writtenLe (a b : List (Int × Int)) : Bool := b.all (fun x => ivCoveredBy x a)
def writtenFilterCall (ws : List (Int × Int)) : List (Int × Int) :=
  ws.filter (fun iv => decide (iv.2 ≤ 0))
def writtenInsertVal (spLo spHi : Int) (pv : SpillVal) (n : Nat) (w : List (Int × Int)) :
    List (Int × Int) :=
  match spillAddr pv with
  | .stackPtr _ _ l h =>
    if l == h && 0 < n && 0 < spLo + l && spHi + l + (n : Int) ≤ 2 ^ 64 then
      writtenInsert (l, l + (n : Int)) w
    else w
  | _ => w
def writtenAfterStmt (spLo spHi frameLo : Int) (stackAllocBytes : Nat) (env : SpillEnv)
    (w : List (Int × Int)) : Stmt → List (Int × Int)
  | .store sz b o _ | .storeImm sz b o _ =>
    writtenInsertVal spLo spHi (spillShiftAddrRange spLo spHi (env.get b) o) (rodataStride sz) w
  | .storeStack sz o _ | .storeStackImm sz o _ =>
    writtenInsertVal spLo spHi (spillFrameSlotRange spLo spHi frameLo stackAllocBytes o) (rodataStride sz) w
  | .syscall _ sym args =>
    (syscallWriteSpans env sym args).foldl (fun acc pn => writtenInsertVal spLo spHi pn.1 pn.2 acc) w
  | _ => w
def writtenAfterCall (calleeWrites w : List (Int × Int)) : List (Int × Int) :=
  calleeWrites.foldl (fun acc iv => writtenInsert (iv.1 + 4096, iv.2 + 4096) acc) (writtenFilterCall w)
def callEntryEnv (callerEnv : SpillEnv) (calleeParams args : Array VReg) (delta : Int) : SpillEnv :=
  (calleeParams.toList.zip (args.toList.map fun r => rebaseSpillVal delta (callerEnv.get r))).foldl
    (fun acc kv => acc.set kv.1 kv.2) ⟨[]⟩
def checkSpillCallSummary (callerSp calleeSp : Int) (callerEnv postEnv : SpillEnv)
    (dst? : Option VReg) (args : Array VReg) (summary : SpillCallSummary)
    (callerWritten : List (Int × Int) := []) : Bool :=
  let afterRet := match dst? with
    | some d => callerEnv.set d (rebaseReturnVal (calleeSp - callerSp) summary.calleeRetVal)
    | none => callerEnv
  let initOk := summary.calleeInit.all fun iv =>
    decide (iv.2 ≤ -(calleeSp - callerSp)) &&
    ivCoveredBy (iv.1 + (calleeSp - callerSp), iv.2 + (calleeSp - callerSp)) callerWritten
  summary.calleeParams.size == args.size &&
  (callEntryEnv callerEnv summary.calleeParams args (callerSp - calleeSp)).le summary.calleeEntry &&
  initOk && afterRet.le postEnv
def enterCallState (callerSt : IRState) (calleeParams args : Array VReg) (calleeSp : UInt64) : IRState :=
  bindParallelVals { callerSt with vregs := fun _ => 0, stackPtr := calleeSp }
    (calleeParams.toList.zip (args.toList.map callerSt.vregs))
def returnToCallerState (callerSt : IRState) (dst? : Option VReg) (retVal : UInt64)
    (retMem : UInt64 → UInt8) : IRState :=
  let st1 := callerSt.setMem retMem
  match dst? with | some d => st1.setVReg d retVal | none => st1
theorem ivCoveredBy_sound {D : UInt64 → Prop} {sp : UInt64} {x : Int × Int} {ws : List (Int × Int)}
    (hMod : SpillWrittenModels D sp ws) (hCov : ivCoveredBy x ws = true) :
    ∀ a : UInt64, (sp.toNat : Int) + x.1 ≤ (a.toNat : Int) →
      (a.toNat : Int) < (sp.toNat : Int) + x.2 → ¬ D a := by
  intro a hLo hHi
  simp only [ivCoveredBy, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hCov
  rcases hCov with hEmpty | ⟨y, hyMem, hyLo, hyHi⟩
  · omega
  · exact hMod y hyMem a (by omega) (by omega)
theorem writtenLe_sound {D : UInt64 → Prop} {sp : UInt64} {a b : List (Int × Int)}
    (hLe : writtenLe a b = true) (hMod : SpillWrittenModels D sp a) : SpillWrittenModels D sp b := by
  intro x hx
  exact ivCoveredBy_sound hMod (List.all_eq_true.mp hLe x hx)
theorem writtenInsert_sound {D : UInt64 → Prop} {sp : UInt64} {iv : Int × Int} {ws : List (Int × Int)}
    (hIv : ∀ a : UInt64, (sp.toNat : Int) + iv.1 ≤ (a.toNat : Int) →
      (a.toNat : Int) < (sp.toNat : Int) + iv.2 → ¬ D a)
    (hWs : SpillWrittenModels D sp ws) : SpillWrittenModels D sp (writtenInsert iv ws) := by
  induction ws generalizing iv with
  | nil =>
    intro x hx
    rw [List.mem_singleton.mp hx]
    exact hIv
  | cons h t ih =>
    simp only [writtenInsert]
    split
    · rename_i hOv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hOv
      apply ih _ (fun x hx => hWs x (List.mem_cons_of_mem h hx))
      intro a hLo hHi hD
      by_cases hInH : (sp.toNat : Int) + h.1 ≤ (a.toNat : Int) ∧ (a.toNat : Int) < (sp.toNat : Int) + h.2
      · exact hWs h (List.mem_cons_self ..) a hInH.1 hInH.2 hD
      · exact hIv a (by omega) (by omega) hD
    · intro x hx
      cases hx with
      | head => exact hWs h (List.mem_cons_self ..)
      | tail _ hMem => exact ih hIv (fun y hy => hWs y (List.mem_cons_of_mem h hy)) x hMem
theorem spillWrittenModels_mono {D D' : UInt64 → Prop} {sp : UInt64} {w : List (Int × Int)}
    (hSub : ∀ a, D' a → D a) (hMod : SpillWrittenModels D sp w) : SpillWrittenModels D' sp w :=
  fun iv hMem a hLo hHi hD => hMod iv hMem a hLo hHi (hSub a hD)
private theorem writtenInsertVal_sound {D D' : UInt64 → Prop} {spLo spHi sp frameLo : Int}
    {addr : UInt64} {n : Nat} {pv : SpillVal} {ir : IRState} {w : List (Int × Int)}
    (hLo : spLo ≤ sp) (hHi : sp ≤ spHi) (hSp : (ir.stackPtr.toNat : Int) = sp)
    (hSub : ∀ a, D' a → D a) (hMod : pv.Models sp frameLo addr)
    (hClean : 0 < addr.toNat → addr.toNat + n ≤ 2 ^ 64 →
      ∀ a : UInt64, addr.toNat ≤ a.toNat → a.toNat < addr.toNat + n → ¬ D' a)
    (hW : SpillWrittenModels D ir.stackPtr w) :
    SpillWrittenModels D' ir.stackPtr (writtenInsertVal spLo spHi pv n w) := by
  have hW' := spillWrittenModels_mono hSub hW
  dsimp only [writtenInsertVal]
  split
  · rename_i bl bh l h hEq
    split
    · rename_i hCond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
      obtain ⟨⟨⟨rfl, hn⟩, hSpLo⟩, hSpHi⟩ := hCond
      unfold SpillVal.Models at hMod
      rw [hEq] at hMod
      apply writtenInsert_sound _ hW'
      intro a hALo hAHi
      exact hClean (by omega) (by omega) a (by omega) (by omega)
    · exact hW'
  · exact hW'
private theorem storeSpan_writtenInsert {D : UInt64 → Prop} {spLo spHi sp frameLo : Int}
    {addr : UInt64} {sz : MemSize} {v : SpillVal} {ir : IRState} {w : List (Int × Int)}
    (hLo : spLo ≤ sp) (hHi : sp ≤ spHi) (hSp : (ir.stackPtr.toNat : Int) = sp)
    (hMod : v.Models sp frameLo addr)
    (hW : SpillWrittenModels D ir.stackPtr w) :
    SpillWrittenModels
      (fun a => D a ∧ ¬ (∃ k < ProgramRefinement.memSizeNat sz, a = addr + UInt64.ofNat k))
      ir.stackPtr (writtenInsertVal spLo spHi v (rodataStride sz) w) := by
  have hSz : ProgramRefinement.memSizeNat sz = rodataStride sz := by
    cases sz
    all_goals rfl
  refine writtenInsertVal_sound hLo hHi hSp (fun _ => And.left) hMod (fun _ hNW a haLo haHi hPair => ?_) hW
  have hK : (a.toNat - (addr.toNat : Int)).toNat < ProgramRefinement.memSizeNat sz := by omega
  apply hPair.2 ⟨_, hK, UInt64.toNat_inj.mp ?_⟩
  rw [UInt64.toNat_add, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (show _ < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega
/-- Statement transfer updates `written` cleanly for stores while preserving prior clean spans. -/
theorem writtenAfterStmt_sound (D : UInt64 → Prop) (sp spLo spHi frameLo : Int) (sa : Nat)
    (env : SpillEnv) (w : List (Int × Int)) (s : Stmt) (ir ir' : IRState)
    (hLo : spLo ≤ sp) (hHi : sp ≤ spHi) (hEnv : SpillEnvModels sp frameLo env ir)
    (hW : SpillWrittenModels D ir.stackPtr w) (hEval : evalIRStmt s ir = some ir') :
    SpillWrittenModels (ProgramRefinement.stmtNextDirty D ir s) ir'.stackPtr
      (writtenAfterStmt spLo spHi frameLo sa env w s) := by
  have hSp := ProgramBlockRefinement.evalIRStmt_sp s ir ir' hEval
  rw [hSp]
  cases s with
  | store sz b o _ | storeImm sz b o _ =>
    exact storeSpan_writtenInsert hLo hHi hEnv.1
      (spillShiftAddrRange_sound sp spLo spHi frameLo (env.get b) (ir.vregs b) o hLo hHi (hEnv.2 b)) hW
  | storeStack sz o _ | storeStackImm sz o _ =>
    exact storeSpan_writtenInsert hLo hHi hEnv.1
      (spillFrameSlotRange_sound sp spLo spHi frameLo sa o ir hLo hHi hEnv.1) hW
  | syscall _ _ _ | call _ _ _ => simp [evalIRStmt] at hEval
  | _ => exact hW
private theorem evalCallArg_idx (ir : IRState) (env : SpillEnv) (sp frameLo : Int)
    (hEnv : SpillEnvModels sp frameLo env ir) (args : Array VReg) (i : Nat) :
    ((args[i]?.map env.get).getD .unknown).Models sp frameLo
      (if h : i < args.size then ir.vregs args[i] else 0) := by
  by_cases hi : i < args.size
  · simp [hi, hEnv.2]
  · simp [hi, SpillVal.Models, spillAddr]
private theorem sysvar_ptr_good {p : UInt64} (hPos : 0 < p.toNat)
    (hNoAbort : p.toNat ≥ ACC_MEM_LO.toNat ∨ p.toNat % 8 ≠ 0 → False) :
    p ≠ 0 ∧ p.toNat < 0x400000000 ∧ p.toNat % 8 = 0 := by
  have hAcc : ACC_MEM_LO.toNat = 0x400000000 := rfl
  refine ⟨fun h0 => ?_, ?_⟩
  · rw [h0, UInt64.toNat_zero] at hPos
    exact absurd hPos (Nat.not_lt_zero _)
  · exact Classical.byContradiction fun hNot => hNoAbort (by
      rw [hAcc]
      omega)
/-- Successful syscalls mark their unconditionally overwritten stack output spans clean. -/
theorem writtenAfterSyscall_sound (D : UInt64 → Prop) (sp spLo spHi frameLo : Int)
    (sa : Nat) (env : SpillEnv) (w : List (Int × Int)) (dst? : Option VReg) (sym : String)
    (args : Array VReg) (ir : IRState) (rv : UInt64) (mem' : UInt64 → UInt8) (md env' : CompileProofs.SvmMeta)
    (hLo : spLo ≤ sp) (hHi : sp ≤ spHi) (hEnv : SpillEnvModels sp frameLo env ir)
    (hW : SpillWrittenModels D ir.stackPtr w)
    (hSys : CompileProofs.solanaSyscallSem.call sym (ProgramRefinement.evalCallArgs ir args) ir.mem md =
      some (rv, mem', env')) :
    SpillWrittenModels (ProgramRefinement.stmtNextDirty D ir (.syscall dst? sym args))
      (match dst? with | some d => (ir.setMem mem').setVReg d rv | none => ir.setMem mem').stackPtr
      (writtenAfterStmt spLo spHi frameLo sa env w (.syscall dst? sym args)) := by
  have hSpRet :
      (match dst? with | some d => (ir.setMem mem').setVReg d rv | none => ir.setMem mem').stackPtr = ir.stackPtr := by
    cases dst?
    all_goals rfl
  rw [hSpRet]
  have hSub : ∀ a, ProgramRefinement.stmtNextDirty D ir (.syscall dst? sym args) a → D a :=
    fun _ => ProgramRefinement.stmtNextDirty_sub D ir _
  dsimp only [writtenAfterStmt, syscallWriteSpans]
  by_cases hMem : sym = "sol_memset_" ∨ sym = "sol_memcpy_"
  · have hCond : (sym == "sol_memset_" || sym == "sol_memcpy_") = true := by
      rcases hMem with rfl | rfl
      all_goals rfl
    simp only [hCond, ↓reduceIte]
    cases hA2 : (args[2]?.map env.get).getD .unknown with
    | const len =>
      simp only [List.foldl_cons, List.foldl_nil]
      refine writtenInsertVal_sound hLo hHi hEnv.1 hSub (evalCallArg_idx ir env sp frameLo hEnv args 0)
        (fun _ hNW a haLo haHi hD => ?_) hW
      have hLenEq : (ProgramRefinement.evalCallArgs ir args).2.2.1 = len := by
        have hM2 := evalCallArg_idx ir env sp frameLo hEnv args 2
        rw [hA2] at hM2
        exact hM2
      have hArg2 : (if h : 2 < args.size then ir.vregs args[2] else 0) = len := by
        simpa only [ProgramRefinement.evalCallArgs] using hLenEq
      have haLt := a.toNat_lt
      rcases hMem with rfl | rfl
      · apply hD.2
        simp only [ProgramRefinement.syscallCleared, ProgramRefinement.evalCallArgs, hArg2]
        refine ⟨a.toNat - (if h : 0 < args.size then ir.vregs args[0] else 0).toNat, by omega,
          UInt64.toNat_inj.mp ?_⟩
        rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      · apply hD.2
        simp only [ProgramRefinement.syscallCleared, hLenEq]
        have hNonOv : (ProgramRefinement.evalCallArgs ir args).1.toNat + len.toNat ≤
            (ProgramRefinement.evalCallArgs ir args).2.1.toNat ∨
            (ProgramRefinement.evalCallArgs ir args).2.1.toNat + len.toNat ≤
            (ProgramRefinement.evalCallArgs ir args).1.toNat :=
          Classical.byContradiction fun hOv => by
            by_cases hLen0 : len = 0
            · subst hLen0
              apply hOv
              simp only [UInt64.toNat_zero, Nat.add_zero]
              exact Nat.le_total _ _
            · have hPQ : (decide ((ProgramRefinement.evalCallArgs ir args).1.toNat + len.toNat ≤
                  (ProgramRefinement.evalCallArgs ir args).2.1.toNat) ||
                  decide ((ProgramRefinement.evalCallArgs ir args).2.1.toNat + len.toNat ≤
                  (ProgramRefinement.evalCallArgs ir args).1.toNat)) = false := by
                simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
                exact ⟨fun h => hOv (Or.inl h), fun h => hOv (Or.inr h)⟩
              simp only [CompileProofs.solanaSyscallSem, sysMemcpy_eq_loop, hLenEq, bne_iff_ne.mpr hLen0,
                hPQ, Bool.not_false, Bool.and_true, ↓reduceIte] at hSys
              cases hSys
        simp only [ProgramRefinement.evalCallArgs] at hNonOv ⊢
        exact ⟨hNonOv, hNW, haLo, haHi⟩
    | _ => exact spillWrittenModels_mono hSub hW
  · have hCond1 : (sym == "sol_memset_" || sym == "sol_memcpy_") = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      exact ⟨fun h => hMem (Or.inl h), fun h => hMem (Or.inr h)⟩
    simp only [hCond1, Bool.false_eq_true, ↓reduceIte]
    by_cases hCmp : sym = "sol_memcmp_"
    · subst hCmp
      simp only [show ("sol_memcmp_" == "sol_memcmp_") = true from rfl, ↓reduceIte,
        List.foldl_cons, List.foldl_nil]
      refine writtenInsertVal_sound hLo hHi hEnv.1 hSub (evalCallArg_idx ir env sp frameLo hEnv args 3)
        (fun _ _ a haLo haHi hD => ?_) hW
      have hMod4 : (ProgramRefinement.evalCallArgs ir args).2.2.2.1.toNat % 4 = 0 :=
        Classical.byContradiction fun hBad => by
          simp only [CompileProofs.solanaSyscallSem, sysMemcmp_unaligned_aborts _ _ _ _ _ hBad] at hSys
          cases hSys
      simp only [ProgramRefinement.evalCallArgs] at hMod4
      exact hD.2 ⟨hMod4, haLo, haHi⟩
    · have hCond2 : (sym == "sol_memcmp_") = false := beq_false_of_ne hCmp
      simp only [hCond2, Bool.false_eq_true, ↓reduceIte]
      by_cases hHash : sym = "sol_sha256" ∨ sym = "sol_keccak256" ∨ sym = "sol_blake3"
      · have hCond3 : (sym == "sol_sha256" || sym == "sol_keccak256" || sym == "sol_blake3") = true := by
          rcases hHash with rfl | rfl | rfl
          all_goals rfl
        simp only [hCond3, ↓reduceIte, List.foldl_cons, List.foldl_nil]
        refine writtenInsertVal_sound hLo hHi hEnv.1 hSub (evalCallArg_idx ir env sp frameLo hEnv args 2)
          (fun _ _ a haLo haHi hD => ?_) hW
        have hSha : ((ProgramRefinement.evalCallArgs ir args).2.2.1 == 0 ||
            ((ProgramRefinement.evalCallArgs ir args).2.1 != 0 &&
              ((ProgramRefinement.evalCallArgs ir args).1 == 0 ||
               (ProgramRefinement.evalCallArgs ir args).1.toNat % 8 != 0)) ||
            (ProgramRefinement.evalCallArgs ir args).2.1 > 20000) = false := by
          by_cases hC : ((ProgramRefinement.evalCallArgs ir args).2.2.1 == 0 ||
              ((ProgramRefinement.evalCallArgs ir args).2.1 != 0 &&
                ((ProgramRefinement.evalCallArgs ir args).1 == 0 ||
                 (ProgramRefinement.evalCallArgs ir args).1.toNat % 8 != 0)) ||
              (ProgramRefinement.evalCallArgs ir args).2.1 > 20000) = true
          · rcases hHash with rfl | rfl | rfl
            all_goals (simp only [CompileProofs.solanaSyscallSem, sysSha256, sysKeccak256, sysBlake3,
                hC, ↓reduceIte] at hSys
                       cases hSys)
          · simp only [Bool.not_eq_true] at hC
            exact hC
        simp only [ProgramRefinement.evalCallArgs] at hSha
        rcases hHash with rfl | rfl | rfl
        all_goals exact hD.2 ⟨hSha, haLo, haHi⟩
      · have hCond3 : (sym == "sol_sha256" || sym == "sol_keccak256" || sym == "sol_blake3") = false := by
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
          exact ⟨⟨fun h => hHash (Or.inl h), fun h => hHash (Or.inr (Or.inl h))⟩,
            fun h => hHash (Or.inr (Or.inr h))⟩
        simp only [hCond3, Bool.false_eq_true, ↓reduceIte]
        by_cases hClk : sym = "sol_get_clock_sysvar"
        · subst hClk
          simp only [show ("sol_get_clock_sysvar" == "sol_get_clock_sysvar") = true from rfl, ↓reduceIte,
            List.foldl_cons, List.foldl_nil]
          refine writtenInsertVal_sound hLo hHi hEnv.1 hSub (evalCallArg_idx ir env sp frameLo hEnv args 0)
            (fun hPos _ a haLo haHi hD => ?_) hW
          have hGood := sysvar_ptr_good hPos fun hBad => by
            have hBad' : (ProgramRefinement.evalCallArgs ir args).1.toNat ≥ ACC_MEM_LO.toNat ∨
                (ProgramRefinement.evalCallArgs ir args).1.toNat % 8 ≠ 0 := hBad
            simp only [CompileProofs.solanaSyscallSem, sysGetClock_abort _ _ hBad'] at hSys
            cases hSys
          exact hD.2 ⟨hGood.1, hGood.2.1, hGood.2.2, haLo, haHi⟩
        · have hCond4 : (sym == "sol_get_clock_sysvar") = false := beq_false_of_ne hClk
          simp only [hCond4, Bool.false_eq_true, ↓reduceIte]
          by_cases hRent : sym = "sol_get_rent_sysvar"
          · subst hRent
            simp only [show ("sol_get_rent_sysvar" == "sol_get_rent_sysvar") = true from rfl, ↓reduceIte,
              List.foldl_cons, List.foldl_nil]
            refine writtenInsertVal_sound hLo hHi hEnv.1 hSub (evalCallArg_idx ir env sp frameLo hEnv args 0)
              (fun hPos _ a haLo haHi hD => ?_) hW
            have hGood := sysvar_ptr_good hPos fun hBad => by
              have hBad' : (ProgramRefinement.evalCallArgs ir args).1.toNat ≥ ACC_MEM_LO.toNat ∨
                  (ProgramRefinement.evalCallArgs ir args).1.toNat % 8 ≠ 0 := hBad
              simp only [CompileProofs.solanaSyscallSem, sysGetRent_abort _ _ hBad'] at hSys
              cases hSys
            exact hD.2 ⟨hGood.1, hGood.2.1, hGood.2.2, haLo, haHi⟩
          · have hCond5 : (sym == "sol_get_rent_sysvar") = false := beq_false_of_ne hRent
            simp only [hCond5, Bool.false_eq_true, ↓reduceIte, List.foldl_nil]
            exact spillWrittenModels_mono hSub hW
/-- Call soundness: entering a callee frame preserves `SpillEnvModels` under `checkSpillCallSummary`. -/
theorem spillCall_sound (callerSp calleeSpInt frameLo : Int) (callerEnv postEnv : SpillEnv)
    (dst? : Option VReg) (args : Array VReg) (summary : SpillCallSummary) (callerSt : IRState)
    (calleeSp : UInt64) (callerWritten : List (Int × Int) := [])
    (hCaller : SpillEnvModels callerSp frameLo callerEnv callerSt) (hCalleeSp : (calleeSp.toNat : Int) = calleeSpInt)
    (hCheck : checkSpillCallSummary callerSp calleeSpInt callerEnv postEnv dst? args summary callerWritten = true) :
    SpillEnvModels calleeSpInt frameLo summary.calleeEntry
      (enterCallState callerSt summary.calleeParams args calleeSp) := by
  simp only [checkSpillCallSummary, Bool.and_eq_true] at hCheck
  have hReb : ∀ r, (rebaseSpillVal (callerSp - calleeSpInt) (callerEnv.get r)).Models calleeSpInt frameLo
      (callerSt.vregs r) := fun r => by
    have hM := hCaller.2 r
    generalize callerEnv.get r = v at hM ⊢
    cases v
    all_goals simp only [rebaseSpillVal, SpillVal.Models, spillAddr] at hM ⊢
    all_goals try exact hM
    omega
  exact spillEnv_le_sound calleeSpInt frameLo _ summary.calleeEntry _ hCheck.1.1.2
    (bindParallel_models calleeSpInt frameLo _ callerSt.vregs hReb
      summary.calleeParams.toList args.toList ⟨[]⟩ _ ⟨hCalleeSp, fun _ => trivial⟩)
/-- Return soundness: binding a modeled callee return value into the caller preserves `SpillEnvModels`. -/
theorem spillReturn_sound (callerSp calleeSpInt calleeFrameLo frameLo : Int)
    (callerEnv postEnv : SpillEnv) (dst? : Option VReg) (args : Array VReg) (summary : SpillCallSummary)
    (callerSt : IRState) (retVal : UInt64) (retMem : UInt64 → UInt8)
    (callerWritten : List (Int × Int) := []) (hFrame : frameLo ≤ calleeFrameLo := by omega)
    (hCaller : SpillEnvModels callerSp frameLo callerEnv callerSt)
    (hRet : summary.calleeRetVal.Models calleeSpInt calleeFrameLo retVal)
    (hCheck : checkSpillCallSummary callerSp calleeSpInt callerEnv postEnv dst? args summary callerWritten = true) :
    SpillEnvModels callerSp frameLo postEnv (returnToCallerState callerSt dst? retVal retMem) := by
  simp only [checkSpillCallSummary, Bool.and_eq_true] at hCheck
  apply spillEnv_le_sound callerSp frameLo _ postEnv _ hCheck.2
  have hSan : (rebaseReturnVal (calleeSpInt - callerSp) summary.calleeRetVal).Models callerSp frameLo retVal := by
    generalize summary.calleeRetVal = v at hRet ⊢
    cases v
    all_goals simp only [SpillVal.Models, spillAddr] at hRet
    case stackPtr bl bh l h =>
      simp only [rebaseReturnVal]
      split
      · simp only [SpillVal.Models, spillAddr]
        omega
      · simp only [SpillVal.Models, spillAddr]
    all_goals simp only [rebaseReturnVal, SpillVal.Models, spillAddr]
    all_goals try exact hRet
  cases dst? with
  | none => exact hCaller
  | some d => exact spillEnvModels_set callerSp frameLo callerEnv (callerSt.setMem retMem) d _ retVal hCaller hSan
/-! ## 6. Concrete Multi-Block IR Witness and Negative Tests -/
private def wE0 : SpillEnv := ⟨[(0, .inputPtr 0 0)]⟩
private def wJ : SpillEnv := ⟨[(4, .inputPtr 0 16), (1, .const 16)]⟩
private def wP : SpillEnv := ⟨[(5, .range 0 100), (4, .inputPtr 0 16), (1, .const 16)]⟩
private def wSum : SpillCallSummary := ⟨#[10], ⟨[(10, .inputPtr 0 16)]⟩, .range 0 100, [], []⟩
/-- Multi-block witness: pointer arithmetic + 2-way branch join + spill-disjoint store + call/return,
    with non-tautological `frameLo = STACK_MEM_HI = 0x300000000`. -/
theorem witness_multiblock_sound (st0 st1 st2 st3 : IRState) (takeLeft : Bool)
    (retVal : UInt64) (retMem : UInt64 → UInt8) (h0 : SpillEnvModels 0x200001000 0x300000000 wE0 st0)
    (hS1 : evalIRStmt (.constImm 1 16) st0 = some st1) (hS2 : evalIRStmt (.binOp .add64 2 0 1) st1 = some st2)
    (hStore : evalIRStmt (.store .b8 4 0 1) (bindBlockParams #[4] (if takeLeft then #[2] else #[0]) st2) = some st3)
    (hRet : wSum.calleeRetVal.Models 0x200002000 0x300000000 retVal) :
    let stJ := bindBlockParams #[4] (if takeLeft then #[2] else #[0]) st2
    SpillEnvModels 0x200001000 0x300000000 wP (returnToCallerState st3 (some 5) retVal retMem) ∧
    spillRegionDisjointFromSpills 0x200001000 0x300000000 (stJ.vregs 4 + signExt16 0) 8 := by
  have hE1 : SpillEnvModels 0x200001000 0x300000000 ⟨[(1, .const 16), (0, .inputPtr 0 0)]⟩ st1 :=
    spillTransfer_sound _ _ 64 wE0 _ _ _ _ h0 hS1 (by decide)
  have h2 : SpillEnvModels 0x200001000 0x300000000 ⟨[(2, .inputPtr 16 16), (1, .const 16), (0, .inputPtr 0 0)]⟩ st2 :=
    spillTransfer_sound _ _ 64 _ _ _ _ _ hE1 hS2 (by decide)
  have hJ : SpillEnvModels 0x200001000 0x300000000 wJ (bindBlockParams #[4] (if takeLeft then #[2] else #[0]) st2) := by
    cases takeLeft
    · exact spillBlockEntry_sound _ _ _ _ #[4] #[0] st2 h2 (by decide)
    · exact spillBlockEntry_sound _ _ _ _ #[4] #[2] st2 h2 (by decide)
  exact ⟨spillReturn_sound 0x200001000 0x200002000 0x300000000 0x300000000 wJ wP (some 5) #[4] wSum st3
      retVal retMem [] (Int.le_refl _) (spillTransfer_sound _ _ 64 wJ wJ _ _ _ hJ hStore (by decide)) hRet (by decide),
    spillStore_disjoint_spills _ _ 64 wJ wJ .b8 4 1 0 _ (by omega) hJ (by decide)⟩
/-- Negative tests: unsound join narrowing, unsafe store, invalid transfer, syscall invalidation/writes,
    and unsound call return. -/
theorem negative_unsound_rejected :
    checkSpillEdge ⟨[(0, .inputPtr 0 16)]⟩ ⟨[(4, .inputPtr 8 16)]⟩ #[4] #[0] = false ∧
    checkSpillStmt 0x200001000 0x300000000 64 ⟨[(0, .unknown)]⟩ ⟨[(0, .unknown)]⟩ (.store .b8 0 0 0) = false ∧
    checkSpillStmt 0x200001000 0x300000000 64 ⟨[]⟩ ⟨[(1, .range 0 3)]⟩ (.constImm 1 5) = false ∧
    checkSpillStmt 0x200001000 0x300000000 64 ⟨[(0, .inputPtr 0 0)]⟩ ⟨[(0, .inputPtr 0 0)]⟩
      (.syscall (some 0) "sol_log_64_" #[]) = false ∧
    checkSpillStmt 0x200001000 0x300000000 64 ⟨[(0, .unknown), (2, .const 8)]⟩ ⟨[]⟩
      (.syscall none "sol_memcpy_" #[0, 1, 2]) = false ∧
    checkSpillStmt 0x200001000 0x300000000 64 ⟨[]⟩ ⟨[]⟩
      (.syscall none "sol_invoke_signed_c" #[]) = false ∧
    checkSpillCallSummary 0x200001000 0x200002000 ⟨[]⟩ ⟨[(5, .range 0 10)]⟩ (some 5) #[]
      ⟨#[], ⟨[]⟩, .unknown, [], []⟩ = false := by decide
open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.SpillTransfer.")
end LeanSVM.Compiler.SpillTransfer
