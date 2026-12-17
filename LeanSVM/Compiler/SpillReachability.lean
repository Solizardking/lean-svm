/- LeanSVM.Compiler.SpillReachability (M11b, `#169` / `lean-svm#73`): whole-program spill-safety
   certificate `SpillProgCert` and computable checkers `checkSpillProg` / `checkSpillProgFrame`,
   discharging `RuntimeAdmissibility.access` universally by induction on `CertifiedAdmissibility.Reach`. -/
import LeanSVM.Compiler.SpillTransfer
import LeanSVM.Compiler.RuntimeFrameSafety
import LeanSVM.Verify.Hygiene
set_option autoImplicit false
namespace LeanSVM.Compiler.SpillReachability
open LeanSVM LeanSVM.SBPF LeanSVM.Verify LeanSVM.Compiler Proofs LowerObservation LowerProofs
open ProgramRefinement ProgramMachine ProgramBlockRefinement ProgramCallRefinement CertifiedAdmissibility
open SpillSafeProofs SpillTransfer RuntimeFrameSafety
/-! ### 1. Whole-Program Spill Certificate & Computable Checker -/
structure SpillFuncCert where
  sp : Int
  blocks : List (BlockId × SpillEnv)
  summary : SpillCallSummary
  deriving Repr, BEq, Inhabited
structure SpillProgCert where
  frameLo : Int
  entry : SpillFuncCert
  helpers : List (String × SpillFuncCert)
  deriving Repr, BEq, Inhabited
def lookupKey {α β : Type} [BEq α] (xs : List (α × β)) (k : α) : Option β := (xs.find? (·.1 == k)).map Prod.snd
def callPostEnv (env : SpillEnv) (dst? : Option VReg) (retVal : SpillVal) : SpillEnv :=
  match dst? with | some d => env.set d (sanitizeReturnVal retVal) | none => env
def spillAccessOk (sp : Int) (p : SpillVal) (n : Nat) : Bool :=
  spillWritable p n && match spillAddr p with | .stackPtr _ bh _ _ => decide (sp + bh ≤ 2 ^ 64) | _ => true
def checkSpillAccess (sp frameLo : Int) (stackAllocBytes : Nat) (env : SpillEnv)
    (s : Stmt) (rodataSize : Nat := 0) : Bool :=
  match s with
  | .load sz _ b o | .store sz b o _ | .storeImm sz b o _ =>
      spillAccessOk sp (spillShiftAddr sp (env.get b) o) (rodataStride sz)
  | .loadStack sz _ o | .storeStack sz o _ | .storeStackImm sz o _ =>
      spillAccessOk sp (spillFrameSlot sp frameLo stackAllocBytes o) (rodataStride sz)
  | .rodataLoad sz _ idx roOff n =>
      decide (0 < n ∧ (spillRange (env.get idx)).2 < (n : Int) ∧
        roOff.toNat + n * rodataStride sz ≤ rodataSize)
  | _ => true
/-- Per-frame spill-interval privacy predicate: union of active `inFrameSpill` slots across depths
    `0..fcert.maxDepth`, strictly excluding each frame's IR stack region `[sp - alloc, sp)`. -/
def frameSpillPrivate (fcert : FrameLayoutCert) (ec : FuncCert) (hs : List FuncCert)
    (initStackSp : UInt64) (a : Ptr) : Prop :=
  inFrameSpill initStackSp (fcBase ec) (fcTotal ec) a ∨
  ∃ d, 1 ≤ d ∧ d ≤ fcert.maxDepth ∧ ∃ hc ∈ hs,
    inFrameSpill (initStackSp + 4096 * UInt64.ofNat d) (fcBase hc) (fcTotal hc) a
/-- Computable half-open `[lo, hi)` byte intervals covering every non-empty `inFrameSpill` slot
    in `frameSpillPrivate fcert ec hs initStackSp`. -/
def spillIntervalsOf (fcert : FrameLayoutCert) (ec : FuncCert) (hs : List FuncCert)
    (initStackSp : Int) : List (Int × Int) :=
  (if fcBase ec < fcTotal ec then [(initStackSp - fcTotal ec, initStackSp - fcBase ec)] else []) ++
  (List.range fcert.maxDepth).flatMap fun i =>
    let sp := initStackSp + 4096 * ((i + 1 : Nat) : Int)
    hs.filterMap fun hc =>
      if fcBase hc < fcTotal hc then some (sp - fcTotal hc, sp - fcBase hc) else none
def spillAccessOkFrame (sp : Int) (spills : List (Int × Int)) (p : SpillVal) (n : Nat) : Bool :=
  spillWritable p n &&
  match spillAddr p with
  | .inputPtr _ _ => true
  | .stackPtr _ bh l h =>
      decide (sp + bh ≤ 2 ^ 64 ∧ 0x200000000 ≤ sp + l) &&
      spills.all fun iv => decide (sp + h + (n : Int) ≤ iv.1 ∨ iv.2 ≤ sp + l)
  | .purePtrBox _ => false
  | _ => decide (n = 0)
def checkSpillAccessFrame (sp frameLo : Int) (stackAllocBytes rodataSize : Nat)
    (spills : List (Int × Int)) (env : SpillEnv) : Stmt → Bool
  | .load sz _ b o | .store sz b o _ | .storeImm sz b o _ =>
      spillAccessOkFrame sp spills (spillShiftAddr sp (env.get b) o) (rodataStride sz)
  | .loadStack sz _ o | .storeStack sz o _ | .storeStackImm sz o _ =>
      spillAccessOkFrame sp spills (spillFrameSlot sp frameLo stackAllocBytes o) (rodataStride sz)
  | .rodataLoad sz _ idx roOff n =>
      decide (0 < n ∧ (spillRange (env.get idx)).2 < (n : Int) ∧
        roOff.toNat + n * rodataStride sz ≤ rodataSize)
  | _ => true
private abbrev AccessFn := Int → Nat → SpillEnv → Stmt → Bool
private def stepSpillStmtWith (acc : AccessFn) (cert : SpillProgCert) (sp : Int)
    (stackAllocBytes : Nat) (env : SpillEnv) : Stmt → Option SpillEnv
  | .syscall dst? _ _ => some (match dst? with | some d => env.set d .unknown | none => env)
  | .call dst? fnLabel args => match lookupKey cert.helpers fnLabel with
      | none => none
      | some hfc => let postEnv := callPostEnv env dst? hfc.summary.calleeRetVal
          if decide (sp + 4096 = hfc.sp ∧ hfc.sp < 2 ^ 64) &&
              checkSpillCallSummary sp hfc.sp env postEnv dst? args hfc.summary then some postEnv else none
  | s => let postEnv := spillStmtEnv sp cert.frameLo stackAllocBytes env s
      if checkSpillStmt sp cert.frameLo stackAllocBytes env postEnv s &&
          acc sp stackAllocBytes env s then some postEnv else none
private def runSpillStmtsWith (acc : AccessFn) (cert : SpillProgCert) (sp : Int)
    (stackAllocBytes : Nat) : SpillEnv → List Stmt → Option SpillEnv
  | env, [] => some env
  | env, s :: rest =>
      (stepSpillStmtWith acc cert sp stackAllocBytes env s).bind
        (runSpillStmtsWith acc cert sp stackAllocBytes · rest)
def stepSpillStmt (cert : SpillProgCert) (sp : Int) (stackAllocBytes : Nat) (env : SpillEnv) :
    Stmt → Option SpillEnv :=
  stepSpillStmtWith (fun sp sa e s => checkSpillAccess sp cert.frameLo sa e s 0) cert sp stackAllocBytes env
def runSpillStmts (cert : SpillProgCert) (sp : Int) (stackAllocBytes : Nat) :
    SpillEnv → List Stmt → Option SpillEnv :=
  runSpillStmtsWith (fun sp sa e s => checkSpillAccess sp cert.frameLo sa e s 0) cert sp stackAllocBytes
def checkEdgeTo (fc : SpillFuncCert) (blocks : Array Block) (srcEnv : SpillEnv) (tgt : BlockId) (args : Array VReg) :
    Bool := match findBlock? blocks.toList tgt, lookupKey fc.blocks tgt with
  | some tb, some tgtEnv => checkSpillEdge srcEnv tgtEnv tb.params args | _, _ => false
def checkSpillTerm (fc : SpillFuncCert) (blocks : Array Block) (exitEnv : SpillEnv) : Term → Bool
  | .jmp tgt args => checkEdgeTo fc blocks exitEnv tgt args
  | .br _ tB tA eB eA | .brCmp _ _ _ tB tA eB eA | .brCmpImm _ _ _ tB tA eB eA =>
      checkEdgeTo fc blocks exitEnv tB tA && checkEdgeTo fc blocks exitEnv eB eA
  | .ret v => SpillVal.le (exitEnv.get v) fc.summary.calleeRetVal | .unreach => true
private def checkSpillBlockWith (acc : AccessFn) (cert : SpillProgCert) (fc : SpillFuncCert)
    (stackAllocBytes : Nat) (blocks : Array Block) (b : Block) : Bool :=
  match (lookupKey fc.blocks b.id).bind (runSpillStmtsWith acc cert fc.sp stackAllocBytes · b.stmts.toList) with
  | none => false | some exitEnv => checkSpillTerm fc blocks exitEnv b.term
private def checkSpillFuncWith (acc : AccessFn) (cert : SpillProgCert) (fc : SpillFuncCert) (f : Func) : Bool :=
  decide (fc.summary.calleeParams = f.params) &&
  (match lookupKey fc.blocks 0 with | some e => fc.summary.calleeEntry.le e | none => false) &&
  f.blocks.toList.all (checkSpillBlockWith acc cert fc f.stackAllocBytes f.blocks)
private def checkSpillProgWith (acc : AccessFn) (cert : SpillProgCert) (p : Program) : Bool :=
  decide (cert.frameLo ≤ 0x300000000) && checkSpillFuncWith acc cert cert.entry p.entry &&
  p.helpers.toList.all fun hf => match lookupKey cert.helpers hf.labelPrefix with
    | some hfc => checkSpillFuncWith acc cert hfc hf | none => false
def checkSpillBlock (cert : SpillProgCert) (fc : SpillFuncCert) (stackAllocBytes : Nat)
    (blocks : Array Block) (b : Block) : Bool :=
  checkSpillBlockWith (fun sp sa e s => checkSpillAccess sp cert.frameLo sa e s 0)
    cert fc stackAllocBytes blocks b
def checkSpillFunc (cert : SpillProgCert) (fc : SpillFuncCert) (f : Func) : Bool :=
  checkSpillFuncWith (fun sp sa e s => checkSpillAccess sp cert.frameLo sa e s 0) cert fc f
/-- Computable whole-program spill-safety checker (reusing `checkSpillStmt`, `checkSpillEdge`,
    and `checkSpillCallSummary` from `SpillTransfer`). -/
def checkSpillProg (cert : SpillProgCert) (p : Program) : Bool :=
  checkSpillProgWith (fun sp sa e s => checkSpillAccess sp cert.frameLo sa e s 0) cert p
/-- Frame-spill-aware whole-program checker supporting IR stack accesses (`.loadStack`/`.storeStack`/
    `.stackAddr`) and `.rodataLoad` while excluding every per-frame `inFrameSpill` slot. -/
def checkSpillProgFrame (fcert : FrameLayoutCert) (ec : FuncCert) (hs : List FuncCert)
    (initStackSp : Int) (cert : SpillProgCert) (p : Program) : Bool :=
  let spills := spillIntervalsOf fcert ec hs initStackSp
  checkSpillProgWith (fun sp sa e s => checkSpillAccessFrame sp cert.frameLo sa p.rodata.size spills e s) cert p
/-! ### 2. Local Transfer, Terminator, and Evaluator Soundness -/
private theorem checkSpillProgWith_parts {acc cert p} (h : checkSpillProgWith acc cert p = true) :
    cert.frameLo ≤ 0x300000000 ∧ checkSpillFuncWith acc cert cert.entry p.entry = true ∧
    ∀ hf ∈ p.helpers.toList, ∃ hfc,
      lookupKey cert.helpers hf.labelPrefix = some hfc ∧ checkSpillFuncWith acc cert hfc hf = true := by
  simp only [checkSpillProgWith, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine ⟨h.1.1, h.1.2, fun hf hMem => ?_⟩
  have hHf := h.2 hf hMem
  split at hHf
  all_goals try contradiction
  exact ⟨_, ‹_›, hHf⟩
private theorem checkSpillFuncWith_parts {acc cert fc f} (h : checkSpillFuncWith acc cert fc f = true) :
    fc.summary.calleeParams = f.params ∧
    (∃ e0, lookupKey fc.blocks 0 = some e0 ∧ fc.summary.calleeEntry.le e0 = true) ∧
    ∀ b ∈ f.blocks.toList, checkSpillBlockWith acc cert fc f.stackAllocBytes f.blocks b = true := by
  simp only [checkSpillFuncWith, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have h0 := h.1.2
  split at h0
  all_goals try contradiction
  exact ⟨h.1.1, ⟨_, ‹_›, h0⟩, h.2⟩
private theorem checkSpillBlockWith_at {acc cert fc f bid b entryEnv}
    (hFunc : checkSpillFuncWith acc cert fc f = true) (hFind : findBlock? f.blocks.toList bid = some b)
    (hEnv : lookupKey fc.blocks bid = some entryEnv) :
    ∃ exitEnv, runSpillStmtsWith acc cert fc.sp f.stackAllocBytes entryEnv b.stmts.toList = some exitEnv ∧
      checkSpillTerm fc f.blocks exitEnv b.term = true := by
  unfold findBlock? at hFind
  have hBlk := (checkSpillFuncWith_parts hFunc).2.2 b (List.mem_of_find?_eq_some hFind)
  have hBeq := List.find?_some hFind
  simp only [checkSpillBlockWith, beq_iff_eq.mp hBeq, hEnv, Option.bind_some] at hBlk
  split at hBlk
  all_goals try contradiction
  exact ⟨_, ‹_›, hBlk⟩
private theorem spillEnvModels_syscall {sp frameLo : Int} {env : SpillEnv} {ir : IRState}
    {dst? : Option VReg} {rv : UInt64} {mem' : UInt64 → UInt8} (hMod : SpillEnvModels sp frameLo env ir) :
    SpillEnvModels sp frameLo (match dst? with | some d => env.set d .unknown | none => env)
      (retState ir dst? rv mem') := by
  cases dst? with
  | none => exact hMod
  | some d =>
    refine ⟨hMod.1, fun r => ?_⟩
    by_cases hrd : r = d
    · subst hrd
      simp [SpillEnv.set, SpillEnv.get, SpillEnv.getList, SpillVal.Models, spillAddr]
    · simp only [SpillEnv.set, SpillEnv.get, SpillEnv.getList, beq_false_of_ne (Ne.symm hrd),
        Bool.false_eq_true, ↓reduceIte, retState, IRState.setVReg_ne _ d r rv hrd]
      exact hMod.2 r
private theorem stepSpillStmtWith_plain_check {acc cert sp stackAllocBytes env s env'}
    (hNS : ∀ d sym a, s ≠ .syscall d sym a) (hNC : ∀ d l a, s ≠ .call d l a)
    (hStep : stepSpillStmtWith acc cert sp stackAllocBytes env s = some env') :
    checkSpillStmt sp cert.frameLo stackAllocBytes env env' s = true ∧
    acc sp stackAllocBytes env s = true := by
  cases s
  all_goals try exact absurd rfl (hNS _ _ _)
  all_goals try exact absurd rfl (hNC _ _ _)
  all_goals simp only [stepSpillStmtWith] at hStep
  all_goals split at hStep
  all_goals try contradiction
  all_goals cases hStep
  all_goals exact Bool.and_eq_true _ _ |>.mp ‹_›
private theorem stepSpillStmtWith_call_sound {acc cert p sp stackAllocBytes preEnv postEnv dst? fnLabel args ir hf}
    (hProg : checkSpillProgWith acc cert p = true) (hMod : SpillEnvModels sp cert.frameLo preEnv ir)
    (hStep : stepSpillStmtWith acc cert sp stackAllocBytes preEnv (.call dst? fnLabel args) = some postEnv)
    (hFind : findHelper? p.helpers.toList fnLabel = some hf) :
    ∃ hfc e0, hf ∈ p.helpers.toList ∧ lookupKey cert.helpers hf.labelPrefix = some hfc ∧
      lookupKey hfc.blocks 0 = some e0 ∧
      SpillEnvModels hfc.sp cert.frameLo e0 (initFuncIRState hf (args.toList.map ir.vregs) ir.mem
          (ir.stackPtr + 4096) ir.rodataBase ir.rodataBytes) ∧
      (∀ rv mem', hfc.summary.calleeRetVal.Models hfc.sp cert.frameLo rv →
        SpillEnvModels sp cert.frameLo postEnv (retState ir dst? rv mem')) := by
  simp only [stepSpillStmtWith] at hStep
  split at hStep
  all_goals try contradiction
  rename_i hfc hLook
  split at hStep
  all_goals try contradiction
  rename_i hCond
  cases hStep
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
  unfold findHelper? at hFind
  have hHfMem := List.mem_of_find?_eq_some hFind
  have hBeq := List.find?_some hFind
  have hLblEq : hf.labelPrefix = fnLabel := beq_iff_eq.mp hBeq
  obtain ⟨_, hLook', hFuncH⟩ := (checkSpillProgWith_parts hProg).2.2 hf hHfMem
  cases (hLblEq ▸ hLook : lookupKey cert.helpers hf.labelPrefix = some hfc).symm.trans hLook'
  obtain ⟨hParamsEq, ⟨e0, hBlk0, hLe0⟩, _⟩ := checkSpillFuncWith_parts hFuncH
  have hSpC : ((ir.stackPtr + 4096).toNat : Int) = hfc.sp := by
    have _ := hMod.1
    rw [UInt64.toNat_add, show (4096 : UInt64).toNat = 4096 from rfl, Nat.mod_eq_of_lt (by omega)]
    omega
  have hC := spillEnv_le_sound _ _ _ e0 _ hLe0
    (spillCall_sound sp hfc.sp cert.frameLo preEnv _ dst? args hfc.summary ir (ir.stackPtr + 4096) hMod hSpC hCond.2)
  exact ⟨hfc, e0, hHfMem, hLblEq ▸ hLook, hBlk0, by simpa only [enterCallState, initFuncIRState, hParamsEq] using hC,
    fun rv mem' hRet => spillReturn_sound sp hfc.sp cert.frameLo cert.frameLo preEnv _ dst? args hfc.summary
      ir rv mem' hMod hRet hCond.2⟩
private theorem checkEdgeTo_sound {sp frameLo : Int} {fc : SpillFuncCert} {blocks : Array Block}
    {exitEnv : SpillEnv} {tgt : BlockId} {args : Array VReg} {tb : Block} {ir : IRState}
    (hEdge : checkEdgeTo fc blocks exitEnv tgt args = true)
    (hFind : findBlock? blocks.toList tgt = some tb) (hMod : SpillEnvModels sp frameLo exitEnv ir) :
    ∃ tgtEnv, lookupKey fc.blocks tgt = some tgtEnv ∧
      SpillEnvModels sp frameLo tgtEnv (bindBlockParams tb.params args ir) := by
  simp only [checkEdgeTo, hFind] at hEdge
  cases hLook : lookupKey fc.blocks tgt with
  | none => simp [hLook] at hEdge
  | some tgtEnv => exact ⟨tgtEnv, rfl, spillBlockEntry_sound _ _ _ _ _ _ _ hMod (by simpa [hLook] using hEdge)⟩
private theorem checkSpillTerm_jump {sp frameLo : Int} {fc : SpillFuncCert} {blocks : Array Block}
    {exitEnv : SpillEnv} {t : Term} {ir : IRState} {tgt : BlockId} {args : Array VReg} {tb : Block}
    (hTerm : checkSpillTerm fc blocks exitEnv t = true) (hMod : SpillEnvModels sp frameLo exitEnv ir)
    (hEval : evalIRTerm t ir = .jump tgt args) (hFind : findBlock? blocks.toList tgt = some tb) :
    ∃ tgtEnv, lookupKey fc.blocks tgt = some tgtEnv ∧
      SpillEnvModels sp frameLo tgtEnv (bindBlockParams tb.params args ir) := by
  cases t
  all_goals simp only [evalIRTerm] at hEval
  all_goals try contradiction
  · obtain ⟨rfl, rfl⟩ := IRTermResult.jump.inj hEval
    exact checkEdgeTo_sound hTerm hFind hMod
  all_goals simp only [checkSpillTerm, Bool.and_eq_true] at hTerm
  all_goals split at hEval
  all_goals obtain ⟨rfl, rfl⟩ := IRTermResult.jump.inj hEval
  all_goals try exact checkEdgeTo_sound hTerm.1 hFind hMod
  all_goals exact checkEdgeTo_sound hTerm.2 hFind hMod
private abbrev BlocksSoundWith {σ : Type} (cert : SpillProgCert) (p : Program) (sys : IRSyscallSem σ) (fuel : Nat) :
    Prop :=
  ∀ hf hfc bid entryEnv ir env rv mem' env',
    hf ∈ p.helpers.toList → lookupKey cert.helpers hf.labelPrefix = some hfc →
    lookupKey hfc.blocks bid = some entryEnv → SpillEnvModels hfc.sp cert.frameLo entryEnv ir →
    evalIRProgBlocks p sys hf fuel bid ir env = .halted rv mem' env' →
    hfc.summary.calleeRetVal.Models hfc.sp cert.frameLo rv
private theorem evalIRProgStmts_spill_step_with {σ : Type} {acc cert p} {sys : IRSyscallSem σ} {fuel : Nat}
    (hProg : checkSpillProgWith acc cert p = true) (hBlocksIH : BlocksSoundWith cert p sys fuel)
    {sp : Int} {stackAllocBytes : Nat} {ss : List Stmt} {preEnv postEnv : SpillEnv}
    {ir ir' : IRState} {env env' : σ} (hRun : runSpillStmtsWith acc cert sp stackAllocBytes preEnv ss = some postEnv)
    (hPre : SpillEnvModels sp cert.frameLo preEnv ir)
    (hEval : evalIRProgBlocks.evalIRProgStmts p sys fuel ss ir env = some (ir', env')) :
    SpillEnvModels sp cert.frameLo postEnv ir' := by
  induction ss generalizing preEnv ir env with
  | nil => rw [evalIRProgStmts_nil] at hEval
           cases hEval
           exact Option.some.inj hRun ▸ hPre
  | cons s rest ih =>
    rw [evalIRProgStmts_cons_eq] at hEval
    obtain ⟨midEnv, hStep, hRest⟩ := Option.bind_eq_some_iff.mp hRun
    cases s with
    | syscall _ _ _ =>
      dsimp only at hEval
      split at hEval
      all_goals try contradiction
      exact ih hRest (Option.some.inj hStep ▸ spillEnvModels_syscall hPre) hEval
    | call _ _ _ =>
      dsimp only at hEval
      split at hEval
      all_goals try contradiction
      rename_i hf hFind
      split at hEval
      all_goals try contradiction
      split at hEval
      all_goals try contradiction
      rename_i rv mem' env1 hCall
      obtain ⟨hfc, e0, hM, hL, hB, hCM, hRF⟩ := stepSpillStmtWith_call_sound hProg hPre hStep hFind
      exact ih hRest (hRF rv mem' (hBlocksIH hf hfc 0 e0 _ env rv mem' env1 hM hL hB hCM hCall)) hEval
    | _ =>
      dsimp only at hEval
      split at hEval
      all_goals try contradiction
      rename_i ir1 hS
      have ⟨hChk, _⟩ := stepSpillStmtWith_plain_check (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h) hStep
      exact ih hRest (spillTransfer_sound sp cert.frameLo stackAllocBytes preEnv midEnv _ ir ir1 hPre hS hChk) hEval
private theorem evalIRProgBlocks_spill_sound_with {σ : Type} {acc cert p} {sys : IRSyscallSem σ}
    (hProg : checkSpillProgWith acc cert p = true) (fuel : Nat) : BlocksSoundWith cert p sys fuel := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ hEval
            unfold evalIRProgBlocks at hEval
            cases hEval
  | succ fuel ih =>
    intro hf hfc bid entryEnv ir env rv mem' env' hMem hLook hBlkEnv hMod hEval
    unfold evalIRProgBlocks at hEval
    split at hEval
    all_goals try contradiction
    rename_i blk hFind
    split at hEval
    all_goals try contradiction
    rename_i ir1 env1 hStmts
    obtain ⟨_, hLook', hFuncH⟩ := (checkSpillProgWith_parts hProg).2.2 hf hMem
    cases hLook.symm.trans hLook'
    obtain ⟨exitEnv, hRun, hTermChk⟩ := checkSpillBlockWith_at hFuncH hFind hBlkEnv
    have hExitMod := evalIRProgStmts_spill_step_with hProg ih hRun hMod hStmts
    split at hEval
    · rename_i _ hTerm
      cases hEval
      cases ht : blk.term
      all_goals rw [ht] at hTerm hTermChk
      all_goals simp only [evalIRTerm] at hTerm
      all_goals try split at hTerm
      all_goals try contradiction
      cases hTerm
      exact spillVal_le_sound _ _ (exitEnv.get _) hfc.summary.calleeRetVal (ir1.vregs _) hTermChk (hExitMod.2 _)
    · cases hEval
    · rename_i tgt args hTerm
      split at hEval
      all_goals try contradiction
      rename_i tb hTgt
      split at hEval
      all_goals try contradiction
      obtain ⟨tgtEnv, hTgtEnv, hTgtMod⟩ := checkSpillTerm_jump hTermChk hExitMod hTerm hTgt
      exact ih hf hfc tgt tgtEnv _ env1 rv mem' env' hMem hLook hTgtEnv hTgtMod hEval
/-! ### 3. Universal `Reach` Soundness & `RuntimeAdmissibility.access` Discharge -/
def FuncHasCert (cert : SpillProgCert) (p : Program) (f : Func) (fcert : SpillFuncCert) : Prop :=
  (f = p.entry ∧ fcert = cert.entry) ∨ (f ∈ p.helpers.toList ∧ lookupKey cert.helpers f.labelPrefix = some fcert)
private def LocModelsWith (acc : AccessFn) (cert : SpillProgCert) (f : Func) (fcert : SpillFuncCert)
    (loc : Location) (ir : IRState) : Prop :=
  match loc with
  | .block bid => ∃ env, lookupKey fcert.blocks bid = some env ∧ SpillEnvModels fcert.sp cert.frameLo env ir
  | .stmts ss => ∃ env exitEnv, SpillEnvModels fcert.sp cert.frameLo env ir ∧
      runSpillStmtsWith acc cert fcert.sp f.stackAllocBytes env ss = some exitEnv
def LocModels (cert : SpillProgCert) (f : Func) (fcert : SpillFuncCert) (loc : Location) (ir : IRState) : Prop :=
  LocModelsWith (fun sp sa e s => checkSpillAccess sp cert.frameLo sa e s 0) cert f fcert loc ir
private theorem funcHasCert_check_with {acc cert p f fcert}
    (hProg : checkSpillProgWith acc cert p = true) (hHas : FuncHasCert cert p f fcert) :
    checkSpillFuncWith acc cert fcert f = true := by
  obtain ⟨_, hEntry, hHelpers⟩ := checkSpillProgWith_parts hProg
  rcases hHas with ⟨rfl, rfl⟩ | ⟨hMem, hLook⟩
  · exact hEntry
  · obtain ⟨_, hLook', hFunc⟩ := hHelpers f hMem
    cases hLook.symm.trans hLook'
    exact hFunc
private theorem reach_spill_models_with {acc cert p ec hs x f fc d saved loc ir env}
    (hProg : checkSpillProgWith acc cert p = true)
    (hInit : SpillEnvModels cert.entry.sp cert.frameLo cert.entry.summary.calleeEntry
      (initFuncIRState p.entry [x.ptr] x.initMem x.initStackSp x.rodataBase p.rodata))
    (hr : Reach p ec hs x f fc d saved loc ir env) :
    ∃ fcert, FuncHasCert cert p f fcert ∧ LocModelsWith acc cert f fcert loc ir := by
  induction hr with
  | entry =>
    obtain ⟨_, ⟨e0, hBlk0, hLe0⟩, _⟩ := checkSpillFuncWith_parts (checkSpillProgWith_parts hProg).2.1
    exact ⟨cert.entry, Or.inl ⟨rfl, rfl⟩, e0, hBlk0, spillEnv_le_sound _ _ _ e0 _ hLe0 hInit⟩
  | body _ hb ih =>
    obtain ⟨fcert, hHas, bEnv, hBlkEnv, hMod⟩ := ih
    obtain ⟨exitEnv, hRun, _⟩ := checkSpillBlockWith_at (funcHasCert_check_with hProg hHas) hb hBlkEnv
    exact ⟨fcert, hHas, bEnv, exitEnv, hMod, hRun⟩
  | plain _ he ih =>
    obtain ⟨fcert, hHas, preEnv, exitEnv, hMod, hRun⟩ := ih
    obtain ⟨midEnv, hStep, hRest⟩ := Option.bind_eq_some_iff.mp hRun
    have ⟨hChk, _⟩ := stepSpillStmtWith_plain_check (fun _ _ _ h => by cases h ▸ he)
      (fun _ _ _ h => by cases h ▸ he) hStep
    exact ⟨fcert, hHas, midEnv, exitEnv, spillTransfer_sound _ _ _ preEnv midEnv _ _ _ hMod he hChk, hRest⟩
  | syscall _ _ ih =>
    obtain ⟨fcert, hHas, _, exitEnv, hMod, hRun⟩ := ih
    simp only [runSpillStmtsWith, stepSpillStmtWith, Option.bind_some] at hRun
    exact ⟨fcert, hHas, _, exitEnv, spillEnvModels_syscall hMod, hRun⟩
  | callee _ hFind _ _ _ ih =>
    obtain ⟨_, _, _, _, hMod, hRun⟩ := ih
    obtain ⟨_, hStep, _⟩ := Option.bind_eq_some_iff.mp hRun
    obtain ⟨hfc, e0, hM, hL, hB, hCM, _⟩ := stepSpillStmtWith_call_sound hProg hMod hStep hFind
    exact ⟨hfc, Or.inr ⟨hM, hL⟩, e0, hB, hCM⟩
  | resume _ hFind _ hCall ih =>
    obtain ⟨fcert, hHas, _, exitEnv, hMod, hRun⟩ := ih
    obtain ⟨postEnv, hStep, hRest⟩ := Option.bind_eq_some_iff.mp hRun
    obtain ⟨hfc, e0, hM, hL, hB, hCM, hRF⟩ := stepSpillStmtWith_call_sound hProg hMod hStep hFind
    exact ⟨fcert, hHas, postEnv, exitEnv,
      hRF _ _ (evalIRProgBlocks_spill_sound_with hProg _ _ hfc 0 e0 _ _ _ _ _ hM hL hB hCM hCall), hRest⟩
  | jump _ hb he hj ht _ ih =>
    obtain ⟨fcert, hHas, bEnv, hBlkEnv, hMod⟩ := ih
    obtain ⟨exitEnv, hRun, hTermChk⟩ := checkSpillBlockWith_at (funcHasCert_check_with hProg hHas) hb hBlkEnv
    have hExitMod := evalIRProgStmts_spill_step_with hProg (evalIRProgBlocks_spill_sound_with hProg _) hRun hMod he
    obtain ⟨tgtEnv, hTgtEnv, hTgtMod⟩ := checkSpillTerm_jump hTermChk hExitMod hj ht
    exact ⟨fcert, hHas, tgtEnv, hTgtEnv, hTgtMod⟩
/-- Every reachable IR state along `CertifiedAdmissibility.Reach` models its certified block
    or statement-suffix abstract `SpillEnv`. -/
theorem reach_spill_models {cert p ec hs x f fc d saved loc ir env} (hProg : checkSpillProg cert p = true)
    (hInit : SpillEnvModels cert.entry.sp cert.frameLo cert.entry.summary.calleeEntry
      (initFuncIRState p.entry [x.ptr] x.initMem x.initStackSp x.rodataBase p.rodata))
    (hr : Reach p ec hs x f fc d saved loc ir env) :
    ∃ fcert, FuncHasCert cert p f fcert ∧ LocModels cert f fcert loc ir :=
  reach_spill_models_with hProg hInit hr
private theorem spillAccessOk_disjoint {sp frameLo : Int} {p : SpillVal} {w : UInt64} {n : Nat} {S : Ptr → Prop}
    (hFrame : frameLo ≤ 0x300000000) (hS : ∀ a, S a → STACK_MEM_LO.toNat ≤ a.toNat ∧ (a.toNat : Int) < frameLo)
    (hMod : p.Models sp frameLo w) (hOk : spillAccessOk sp p n = true) : ∀ k < n, ¬ S (w + UInt64.ofNat k) := by
  obtain ⟨hWr, hNW⟩ := Bool.and_eq_true _ _ |>.mp hOk
  have hDisj := spillWritable_disjoint_spills sp frameLo p w n hFrame hMod hWr
  have hNoWrap : w.toNat + n ≤ 2 ^ 64 := by
    simp only [SpillVal.Models, spillWritable] at hMod hWr
    cases hv : spillAddr p
    all_goals rw [hv] at hMod hWr hNW
    all_goals simp only [spillInput, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hWr hNW
    all_goals have _ := w.toNat_lt
    all_goals omega
  intro k hk hIn
  have hAdd : (w + UInt64.ofNat k).toNat = w.toNat + k := by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have ⟨hLo, _⟩ := hS _ hIn
  have _ := hDisj k hk
  change 0x200000000 ≤ (w + UInt64.ofNat k).toNat at hLo
  omega
private theorem spillFrameSlot_sound (sp frameLo : Int) (stackAllocBytes : Nat) (off : Int16) (ir : IRState)
    (hSp : (ir.stackPtr.toNat : Int) = sp) :
    (spillFrameSlot sp frameLo stackAllocBytes off).Models sp frameLo (ir.stackPtr + signExt16 off) := by
  let v := spillFrameSlot sp frameLo stackAllocBytes off
  have hChk : checkSpillStmt sp frameLo stackAllocBytes ⟨[]⟩ ⟨[(0, v)]⟩ (.stackAddr 0 off) = true := by
    simp [checkSpillStmt, spillStmtEnv, SpillEnv.set, SpillEnv.le, SpillEnv.get, SpillEnv.getList, SpillVal.le, v]
  simpa [SpillEnv.get, SpillEnv.getList, IRState.setVReg] using
    (spillTransfer_sound sp frameLo stackAllocBytes ⟨[]⟩ ⟨[(0, v)]⟩ (.stackAddr 0 off)
      ir (ir.setVReg 0 (ir.stackPtr + signExt16 off)) ⟨hSp, fun _ => trivial⟩ rfl hChk).2 0
/-- The `RuntimeAdmissibility.access` obligation as a standalone reducible predicate. -/
abbrev AccessSafe (p : Program) (ec : FuncCert) (hs : List FuncCert) (x : Input) : Prop :=
  ∀ f fc d saved s ss ir env, Reach p ec hs x f fc d saved (.stmts (s :: ss)) ir env →
    stmtMemDisjointFromSpills x.privateRegion ir s
/-- Universal static discharge of `RuntimeAdmissibility.access` from `checkSpillProg cert p = true`. -/
theorem reach_stmtMemDisjointFromSpills {cert p ec hs x} (hProg : checkSpillProg cert p = true)
    (hPriv : ∀ a, x.privateRegion a → STACK_MEM_LO.toNat ≤ a.toNat ∧ (a.toNat : Int) < cert.frameLo)
    (hInit : SpillEnvModels cert.entry.sp cert.frameLo cert.entry.summary.calleeEntry
      (initFuncIRState p.entry [x.ptr] x.initMem x.initStackSp x.rodataBase p.rodata)) : AccessSafe p ec hs x := by
  intro f fc d saved s ss ir env hr
  obtain ⟨fcert, _, preEnv, _, hMod, hRun⟩ := reach_spill_models hProg hInit hr
  obtain ⟨_, hStep, _⟩ := Option.bind_eq_some_iff.mp hRun
  have hFrame : cert.frameLo ≤ 0x300000000 := (checkSpillProgWith_parts hProg).1
  have hSz : ∀ sz : MemSize, rodataStride sz = memSizeNat sz := fun | .b1 | .b2 | .b4 | .b8 => rfl
  cases s with
  | load sz _ b o | store sz b o _ | storeImm sz b o _ =>
    simpa only [stmtMemDisjointFromSpills, ← hSz sz] using spillAccessOk_disjoint hFrame hPriv
      (spillShiftAddr_sound _ _ _ _ o (hMod.2 b))
      (stepSpillStmtWith_plain_check (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h) hStep).2
  | loadStack sz _ o | storeStack sz o _ | storeStackImm sz o _ =>
    simpa only [stmtMemDisjointFromSpills, ← hSz sz] using spillAccessOk_disjoint hFrame hPriv
      (spillFrameSlot_sound _ _ f.stackAllocBytes o ir hMod.1)
      (stepSpillStmtWith_plain_check (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h) hStep).2
  | rodataLoad sz _ _ roOff n =>
    have hRo := (stepSpillStmtWith_plain_check (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h) hStep).2
    simp only [checkSpillAccess, decide_eq_true_eq] at hRo
    have hSt : 0 < rodataStride sz := by
      cases sz
      all_goals decide
    have hMul : 0 < n * rodataStride sz := Nat.mul_pos hRo.1 hSt
    omega
  | constImm _ _ | constRodata _ _ | mov _ _ | binOp _ _ _ _ | binImm _ _ _ _
  | neg64 _ _ | cmp _ _ _ _ | stackAddr _ _ | syscall _ _ _ | call _ _ _ => trivial
/-- Multi-frame discharge combining `RuntimeFrameSafety` + `SpillReachability`: excludes all active
    caller and callee `inFrameSpill` slots simultaneously under `frameLo = STACK_MEM_HI` (`0x300000000`). -/
theorem reach_access_disjoint_all_frames {fcert scert p ec hs} {x : Input}
    (hLay : checkFrameLayout fcert p = true) (hCert : checkCertFrames fcert ec hs = true)
    (hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hProg : checkSpillProg scert p = true) (hFrameHi : scert.frameLo = 0x300000000)
    (hPrivEq : x.privateRegion = backendPrivate)
    (hInit : SpillEnvModels scert.entry.sp scert.frameLo scert.entry.summary.calleeEntry
      (initFuncIRState p.entry [x.ptr] x.initMem x.initStackSp x.rodataBase p.rodata)) :
    AccessSafe p ec hs x ∧ ∀ f fc d saved loc ir env, Reach p ec hs x f fc d saved loc ir env →
      (∀ a, inFrameSpill ir.stackPtr (fcBase fc) (fcTotal fc) a → x.privateRegion a) ∧
      (∀ fr ∈ saved, ∀ a, inFrameSpill ir.stackPtr (fcBase fc) (fcTotal fc) a → ¬ inFrameSpill fr.1 fr.2.1 fr.2.2 a) :=
  ⟨reach_stmtMemDisjointFromSpills hProg (fun _ h => by rw [hPrivEq] at h
                                                        exact ⟨h.1, hFrameHi ▸ Int.ofNat_lt.mpr h.2⟩) hInit,
   fun _ _ _ _ _ _ _ hr => let ⟨_, _, _, hB, hD⟩ := reach_frame_disjoint hLay hCert hSpLo hSpHi hr
                           ⟨fun a ha => hPrivEq.symm ▸ hB a ha, hD⟩⟩
/-! ### 3b. Per-Frame `frameSpillPrivate` & `.rodataLoad` Preservation -/
/-- Operational IR reachability from `(p, x)`, independent of spill certificates. -/
inductive IRReach (p : Program) (x : Input) :
    Func → Location → IRState → Host → Prop where
  | entry : IRReach p x p.entry (.block 0)
      (initFuncIRState p.entry [x.ptr] x.initMem x.initStackSp x.rodataBase p.rodata) x.hostState
  | body {f bid ir env b} :
      IRReach p x f (.block bid) ir env →
      findBlock? f.blocks.toList bid = some b →
      IRReach p x f (.stmts b.stmts.toList) ir env
  | plain {f s ss ir env ir'} :
      IRReach p x f (.stmts (s :: ss)) ir env →
      evalIRStmt s ir = some ir' →
      IRReach p x f (.stmts ss) ir' env
  | syscall {f dst sym args ss ir env rv mem' env'} :
      IRReach p x f (.stmts (.syscall dst sym args :: ss)) ir env →
      CompileProofs.solanaSyscallSem.call sym (evalCallArgs ir args) ir.mem env = some (rv, mem', env') →
      IRReach p x f (.stmts ss) (retState ir dst rv mem') env'
  | callee {f dst name args ss ir env hf} :
      IRReach p x f (.stmts (.call dst name args :: ss)) ir env →
      findHelper? p.helpers.toList name = some hf → args.size = hf.params.size →
      IRReach p x hf (.block 0)
        (initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
          ir.rodataBase ir.rodataBytes) env
  | resume {f dst name args ss ir env hf fuel rv mem' env'} :
      IRReach p x f (.stmts (.call dst name args :: ss)) ir env →
      findHelper? p.helpers.toList name = some hf → args.size = hf.params.size →
      evalIRProgBlocks p CompileProofs.solanaSyscallSem hf fuel 0
        (initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
          ir.rodataBase ir.rodataBytes) env = .halted rv mem' env' →
      IRReach p x f (.stmts ss) (retState ir dst rv mem') env'
  | jump {f bid ir env b fuel ir' env' tgt args tb} :
      IRReach p x f (.block bid) ir env →
      findBlock? f.blocks.toList bid = some b →
      evalIRProgBlocks.evalIRProgStmts p CompileProofs.solanaSyscallSem fuel b.stmts.toList ir env =
        some (ir', env') →
      evalIRTerm b.term ir' = .jump tgt args →
      findBlock? f.blocks.toList tgt = some tb → args.size = tb.params.size →
      IRReach p x f (.block tgt) (bindBlockParams tb.params args ir') env'
/-- Every certified `Reach` state is operationally reachable in `IRReach`. -/
theorem reach_to_irReach {p ec hs x f fc d saved loc ir env}
    (hr : Reach p ec hs x f fc d saved loc ir env) :
    IRReach p x f loc ir env := by
  induction hr with
  | entry => exact .entry
  | body _ hb ih => exact .body ih hb
  | plain _ hs ih => exact .plain ih hs
  | syscall _ hs ih => exact .syscall ih hs
  | callee _ hFind hSz _ _ ih => exact .callee ih hFind hSz
  | resume _ hFind hSz hCall ih => exact .resume ih hFind hSz hCall
  | jump _ hb he ht htb hSz ih => exact .jump ih hb he ht htb hSz
private def LocInProg (p : Program) (f : Func) : Location → Prop
  | .block _ => f ∈ p.entry :: p.helpers.toList
  | .stmts ss => f ∈ p.entry :: p.helpers.toList ∧ ∃ b ∈ f.blocks.toList, ∀ s ∈ ss, s ∈ b.stmts.toList
theorem IRReach.loc_in_prog {p x f loc ir env} (hr : IRReach p x f loc ir env) :
    LocInProg p f loc := by
  induction hr with
  | entry => exact List.mem_cons_self ..
  | body _ hb ih => exact ⟨ih, _, List.mem_of_find?_eq_some hb, fun _ h => h⟩
  | plain _ _ ih | syscall _ _ ih | resume _ _ _ _ ih =>
    obtain ⟨hf, b, hb, hSub⟩ := ih
    exact ⟨hf, b, hb, fun s h => hSub s (List.mem_cons_of_mem _ h)⟩
  | callee _ hFind _ _ => exact List.mem_cons_of_mem _ (List.mem_of_find?_eq_some hFind)
  | jump _ _ _ _ _ _ ih => exact ih
/-- Syscall rodata-preservation contract scoped to reachable syscall invocations in `(p, x)`. -/
def SyscallPreservesRodata (p : Program) (x : Input) : Prop :=
  ∀ f dst sym args ss ir env rv mem' env',
    IRReach p x f (.stmts (.syscall dst sym args :: ss)) ir env →
    CompileProofs.solanaSyscallSem.call sym (evalCallArgs ir args) ir.mem env = some (rv, mem', env') →
    RodataMirror ir.mem x.rodataBase p.rodata → RodataMirror mem' x.rodataBase p.rodata
/-- Computable check that `p` contains no `.syscall` statements. -/
def hasNoSyscalls (p : Program) : Bool :=
  (p.entry :: p.helpers.toList).all fun f =>
    f.blocks.toList.all fun b =>
      b.stmts.toList.all fun s => match s with | .syscall .. => false | _ => true
theorem noSyscalls_preservesRodata {p : Program} {x : Input} (h : hasNoSyscalls p = true) :
    SyscallPreservesRodata p x := by
  intro f dst sym args ss ir env rv mem' env' hr _ _
  obtain ⟨hfMem, b, hbMem, hSub⟩ := hr.loc_in_prog
  simp only [hasNoSyscalls, List.all_eq_true] at h
  exact Bool.noConfusion (h f hfMem b hbMem (.syscall dst sym args) (hSub _ (List.mem_cons_self ..)))
/-- Writing a byte list disjointly above `STACK_MEM_LO` preserves `RodataMirror` below `STACK_MEM_LO`. -/
theorem rodataMirror_writeBytes_above_stack (s : SvmState) (ptr base : UInt64) (bs : List UInt8)
    (ro : ByteArray) (hMir : RodataMirror s.mem base ro)
    (hRo : base.toNat + ro.size ≤ STACK_MEM_LO.toNat) (hp : STACK_MEM_LO.toNat ≤ ptr.toNat)
    (hpW : ptr.toNat + bs.length ≤ 2 ^ 64) :
    RodataMirror (s.writeBytes ptr bs).mem base ro := by
  intro k hk
  have hStackLoLt : STACK_MEM_LO.toNat < 2 ^ 64 := by decide
  have hAddK : (base + UInt64.ofNat k).toNat = base.toNat + k := by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)]
    exact Nat.mod_eq_of_lt (show base.toNat + k < 2 ^ 64 by omega)
  rw [SvmState.writeBytes_mem_outside s ptr bs (base + UInt64.ofNat k) hpW (Or.inl (by omega))]
  exact hMir k hk
private theorem rodataMirror_writeU64_above_stack (s : SvmState) (ptr base v : UInt64)
    (ro : ByteArray) (hMir : RodataMirror s.mem base ro)
    (hRo : base.toNat + ro.size ≤ STACK_MEM_LO.toNat) (hp : STACK_MEM_LO.toNat ≤ ptr.toNat)
    (hpW : ptr.toNat + 8 < 2 ^ 64) :
    RodataMirror (s.writeU64 ptr v).mem base ro := by
  intro k hk
  have hStackLoLt : STACK_MEM_LO.toNat < 2 ^ 64 := by decide
  have hAddK : (base + UInt64.ofNat k).toNat = base.toNat + k := by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)]
    exact Nat.mod_eq_of_lt (show base.toNat + k < 2 ^ 64 by omega)
  have hP8 : ptr ≤ 0xFFFFFFFFFFFFFFF7 := UInt64.le_iff_toNat_le.mpr (by
    have : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := rfl
    omega)
  rw [SvmState.mem_writeU64_outside s ptr (base + UInt64.ofNat k) v hP8
    (Or.inl (UInt64.lt_iff_toNat_lt.mpr (by omega)))]
  exact hMir k hk
/-- `sol_get_clock_sysvar` with either null or stack output pointer preserves `RodataMirror`
    below `STACK_MEM_LO`. -/
theorem rodataMirror_clock_above_stack {a : UInt64 × UInt64 × UInt64 × UInt64 × UInt64}
    {mem mem' : UInt64 → UInt8} {env env' : Host} {rv base : UInt64} {ro : ByteArray}
    (hCall : CompileProofs.solanaSyscallSem.call "sol_get_clock_sysvar" a mem env = some (rv, mem', env'))
    (hRo : base.toNat + ro.size ≤ STACK_MEM_LO.toNat)
    (hPtr : a.1 = 0 ∨ STACK_MEM_LO.toNat ≤ a.1.toNat)
    (hMir : RodataMirror mem base ro) : RodataMirror mem' base ro := by
  by_cases h0 : a.1 = 0
  · simp only [CompileProofs.solanaSyscallSem, sysGetClock, h0, beq_self_eq_true, ↓reduceIte] at hCall
    cases hCall
    exact hMir
  · have hLo : STACK_MEM_LO.toNat ≤ a.1.toNat := hPtr.elim (fun h => absurd h h0) id
    by_cases hBad : a.1.toNat ≥ ACC_MEM_LO.toNat ∨ a.1.toNat % 8 ≠ 0
    · simp only [CompileProofs.solanaSyscallSem, sysGetClock_abort a.1 _ hBad] at hCall
      cases hCall
    · have hLt : a.1.toNat < ACC_MEM_LO.toNat := Nat.lt_of_not_ge fun h => hBad (Or.inl h)
      have hMod : a.1.toNat % 8 = 0 := Classical.byContradiction fun h => hBad (Or.inr h)
      simp only [CompileProofs.solanaSyscallSem, sysGetClock, beq_false_of_ne h0,
        decide_eq_false (Nat.not_le.mpr hLt), hMod, bne_self_eq_false, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte] at hCall
      cases hCall
      have hAccEq : ACC_MEM_LO.toNat = 0x400000000 := rfl
      have hStackLoLt : STACK_MEM_LO.toNat < 2 ^ 64 := by decide
      have hAdd : ∀ off : Nat, off + 8 ≤ 40 →
          STACK_MEM_LO.toNat ≤ (a.1 + UInt64.ofNat off).toNat ∧
          (a.1 + UInt64.ofNat off).toNat + 8 < 2 ^ 64 := fun off hOff => by
        have hEq : (a.1 + UInt64.ofNat off).toNat = a.1.toNat + off := by
          rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show off < 2 ^ 64 by omega)]
          exact Nat.mod_eq_of_lt (show a.1.toNat + off < 2 ^ 64 by omega)
        omega
      have h0W := rodataMirror_writeU64_above_stack (SvmState.ofMemMeta mem env) a.1 base env.slot ro hMir
        hRo hLo (by omega)
      have h8W := rodataMirror_writeU64_above_stack _ (a.1 + 8) base env.epochStartTimestamp ro h0W
        hRo (hAdd 8 (by decide)).1 (hAdd 8 (by decide)).2
      have h16W := rodataMirror_writeU64_above_stack _ (a.1 + 16) base env.epoch ro h8W
        hRo (hAdd 16 (by decide)).1 (hAdd 16 (by decide)).2
      have h24W := rodataMirror_writeU64_above_stack _ (a.1 + 24) base env.leaderScheduleEpoch ro h16W
        hRo (hAdd 24 (by decide)).1 (hAdd 24 (by decide)).2
      exact rodataMirror_writeU64_above_stack _ (a.1 + 32) base env.unixTimestamp ro h24W
        hRo (hAdd 32 (by decide)).1 (hAdd 32 (by decide)).2
private theorem mul_4096_u64_local (d : Nat) :
    (4096 : UInt64) * UInt64.ofNat d = UInt64.ofNat (d * 4096) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_mul, UInt64.toNat_ofNat', UInt64.toNat_ofNat']
  change (4096 * (d % 2 ^ 64)) % 2 ^ 64 = (d * 4096) % 2 ^ 64
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_comm]
private theorem checkCertFrames_parts {fcert ec hs} (h : checkCertFrames fcert ec hs = true) :
    fcTotal ec ≤ fcert.maxFrameBytes ∧ ∀ hc ∈ hs, fcTotal hc ≤ fcert.maxFrameBytes := by
  simp only [checkCertFrames, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact h
private theorem checkFrameLayout_max {fcert p} (h : checkFrameLayout fcert p = true) :
    fcert.maxDepth < maxCallDepth ∧ fcert.maxFrameBytes ≤ 4096 := by
  simp only [checkFrameLayout, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2⟩
private theorem inFrameSpill_int_bounds {sp : UInt64} {base total : Nat} {a : Ptr}
    (hLo : STACK_MEM_LO.toNat + total ≤ sp.toNat) (hHi : sp.toNat ≤ STACK_MEM_HI.toNat)
    (hTot : total ≤ 4096) (hSpill : inFrameSpill sp base total a) :
    base < total ∧ (sp.toNat : Int) - (total : Int) ≤ (a.toNat : Int) ∧
      (a.toNat : Int) < (sp.toNat : Int) - (base : Int) := by
  obtain ⟨off, k, hoLo, hoHi, hk, rfl⟩ := hSpill
  have hSE : (signExt16 off).toNat = 2 ^ 64 - (-off.toInt).toNat := by
    unfold signExt16
    have hMod : (Int64.ofInt off.toInt).toUInt64.toNat = (off.toInt % (2 ^ 64 : Int)).toNat := by
      change (BitVec.ofInt 64 off.toInt).toNat = (off.toInt % (2 ^ 64 : Int)).toNat
      rw [BitVec.toNat_ofInt]
      rfl
    rw [hMod]
    have hEmod : off.toInt % (2 ^ 64 : Int) = off.toInt + (2 ^ 64 : Int) := by
      rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hEmod]
    omega
  let d := (-off.toInt).toNat
  have hStackHiLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hMid : (sp + signExt16 off).toNat = sp.toNat - d := by
    rw [UInt64.toNat_add, hSE]
    change (sp.toNat + (2 ^ 64 - d)) % 2 ^ 64 = sp.toNat - d
    have hEq : sp.toNat + (2 ^ 64 - d) = (sp.toNat - d) + 2 ^ 64 := by omega
    rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hFin : (sp + signExt16 off + UInt64.ofNat k).toNat = sp.toNat - d + k := by
    rw [UInt64.toNat_add, hMid, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  omega
/-- Every byte in `frameSpillPrivate` lies inside `backendPrivate` (`[STACK_MEM_LO, STACK_MEM_HI)`). -/
theorem frameSpillPrivate_subset_backendPrivate {fcert ec hs initStackSp a}
    (hMaxF : fcert.maxFrameBytes ≤ 4096) (hCert : checkCertFrames fcert ec hs = true)
    (hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ initStackSp.toNat)
    (hSpHi : initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hIn : frameSpillPrivate fcert ec hs initStackSp a) : backendPrivate a := by
  obtain ⟨hEcTot, hHsTot⟩ := checkCertFrames_parts hCert
  have hStackHiLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  rcases hIn with h0 | ⟨d, hd1, hdMax, hc, hMem, hSpill⟩
  · exact inFrameSpill_subset_backendPrivate (by omega) (by omega) (by omega) h0
  · have hHcTot := hHsTot hc hMem
    have hSpNat : (initStackSp + 4096 * UInt64.ofNat d).toNat = initStackSp.toNat + 4096 * d := by
      rw [mul_4096_u64_local, UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
    exact inFrameSpill_subset_backendPrivate (by omega) (by omega) (by omega) hSpill
/-- Account-memory addresses (`≥ ACC_MEM_LO`) are always outside `frameSpillPrivate`. -/
theorem frameSpillPrivate_account_visible {fcert ec hs initStackSp a}
    (hMaxF : fcert.maxFrameBytes ≤ 4096) (hCert : checkCertFrames fcert ec hs = true)
    (hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ initStackSp.toNat)
    (hSpHi : initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hAcc : ACC_MEM_LO.toNat ≤ a.toNat) : ¬ frameSpillPrivate fcert ec hs initStackSp a :=
  fun h => backendPrivate_account_visible a hAcc
    (frameSpillPrivate_subset_backendPrivate hMaxF hCert hSpLo hSpHi h)
private theorem frameSpillPrivate_mem_intervals {fcert ec hs initStackSp a}
    (hMaxF : fcert.maxFrameBytes ≤ 4096) (hCert : checkCertFrames fcert ec hs = true)
    (hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ initStackSp.toNat)
    (hSpHi : initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hIn : frameSpillPrivate fcert ec hs initStackSp a) :
    ∃ iv ∈ spillIntervalsOf fcert ec hs initStackSp.toNat,
      iv.1 ≤ (a.toNat : Int) ∧ (a.toNat : Int) < iv.2 := by
  obtain ⟨hEcTot, hHsTot⟩ := checkCertFrames_parts hCert
  have hStackHiLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  rcases hIn with h0 | ⟨d, hd1, hdMax, hc, hMem, hSpill⟩
  · obtain ⟨hLt, hLo, hHi⟩ := inFrameSpill_int_bounds (by omega) (by omega) (by omega) h0
    refine ⟨((initStackSp.toNat : Int) - fcTotal ec, (initStackSp.toNat : Int) - fcBase ec), ?_, hLo, hHi⟩
    simp only [spillIntervalsOf, hLt, ↓reduceIte, List.mem_append, List.mem_singleton]
    exact Or.inl trivial
  · have hHcTot := hHsTot hc hMem
    have hSpNat : (initStackSp + 4096 * UInt64.ofNat d).toNat = initStackSp.toNat + 4096 * d := by
      rw [mul_4096_u64_local, UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
    obtain ⟨hLt, hLo, hHi⟩ := inFrameSpill_int_bounds (by omega) (by omega) (by omega) hSpill
    have hSpInt : ((initStackSp + 4096 * UInt64.ofNat d).toNat : Int) =
        (initStackSp.toNat : Int) + 4096 * (((d - 1) + 1 : Nat) : Int) := by
      have hdEq : d - 1 + 1 = d := Nat.sub_add_cancel hd1
      rw [hdEq, hSpNat]
      omega
    rw [hSpInt] at hLo hHi
    refine ⟨(((initStackSp.toNat : Int) + 4096 * (((d - 1) + 1 : Nat) : Int)) - fcTotal hc,
             ((initStackSp.toNat : Int) + 4096 * (((d - 1) + 1 : Nat) : Int)) - fcBase hc), ?_, hLo, hHi⟩
    simp only [spillIntervalsOf, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_filterMap]
    exact Or.inr ⟨d - 1, by omega, hc, hMem, by simp [hLt]⟩
private theorem reach_depth_cert {p ec hs x f fc d saved loc ir env}
    (hr : Reach p ec hs x f fc d saved loc ir env) :
    (d = 0 ∧ fc = ec) ∨ (1 ≤ d ∧ fc ∈ hs) := by
  induction hr with
  | entry => exact Or.inl ⟨rfl, rfl⟩
  | body _ _ ih | plain _ _ ih | syscall _ _ ih | resume _ _ _ _ ih | jump _ _ _ _ _ _ ih => exact ih
  | callee _ _ _ hMem _ _ => exact Or.inr ⟨Nat.succ_pos _, hMem⟩
private theorem reach_inFrameSpill_mem_private {fcert p ec hs x f fc d saved loc ir env}
    (hLay : checkFrameLayout fcert p = true) (hr : Reach p ec hs x f fc d saved loc ir env) :
    ∀ a, inFrameSpill ir.stackPtr (fcBase fc) (fcTotal fc) a →
      frameSpillPrivate fcert ec hs x.initStackSp a := by
  intro a ha
  have hSp := reach_stackPtr hr
  have hd := reach_depth_bound hLay hr
  rcases reach_depth_cert hr with ⟨rfl, rfl⟩ | ⟨hd1, hMem⟩
  · exact Or.inl (by simpa [hSp] using ha)
  · exact Or.inr ⟨d, hd1, hd, fc, hMem, hSp ▸ ha⟩
private theorem spillAccessOkFrame_disjoint {fcert ec hs initStackSp}
    {sp frameLo : Int} {p : SpillVal} {w : UInt64} {n : Nat}
    (hMaxF : fcert.maxFrameBytes ≤ 4096) (hCert : checkCertFrames fcert ec hs = true)
    (hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ initStackSp.toNat)
    (hSpHi : initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hMod : p.Models sp frameLo w)
    (hOk : spillAccessOkFrame sp (spillIntervalsOf fcert ec hs initStackSp.toNat) p n = true) :
    ∀ k < n, STACK_MEM_LO.toNat ≤ (w + UInt64.ofNat k).toNat ∧
      ¬ frameSpillPrivate fcert ec hs initStackSp (w + UInt64.ofNat k) := by
  obtain ⟨hWr, hRest⟩ := Bool.and_eq_true _ _ |>.mp hOk
  simp only [SpillVal.Models, spillWritable] at hMod hWr
  cases hv : spillAddr p
  all_goals rw [hv] at hMod hWr hRest
  all_goals simp only [spillInput, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hWr hRest
  all_goals try exact Bool.noConfusion hRest
  all_goals intro k hk
  all_goals try omega
  · have hAdd : (w + UInt64.ofNat k).toNat = w.toNat + k := by
      rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    refine ⟨by change 0x200000000 ≤ (w + UInt64.ofNat k).toNat
               omega, fun hIn => ?_⟩
    have hBP := frameSpillPrivate_subset_backendPrivate hMaxF hCert hSpLo hSpHi hIn
    have hHi := hBP.2
    change (w + UInt64.ofNat k).toNat < 0x300000000 at hHi
    omega
  · have hAdd : (w + UInt64.ofNat k).toNat = w.toNat + k := by
      rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    refine ⟨by change 0x200000000 ≤ (w + UInt64.ofNat k).toNat
               omega, fun hIn => ?_⟩
    obtain ⟨iv, hIvMem, hIvLo, hIvHi⟩ := frameSpillPrivate_mem_intervals hMaxF hCert hSpLo hSpHi hIn
    have hDisj := hRest.2 iv hIvMem
    omega
private theorem storeBytes_outside (mem : UInt64 → UInt8) (addr : UInt64) (sz : MemSize)
    (val a : UInt64) (hNe : ∀ j < memSizeNat sz, addr + UInt64.ofNat j ≠ a) :
    storeBytes mem addr sz val a = mem a := by
  have h0 : addr ≠ a := by simpa using hNe 0 (by cases sz
                                                 all_goals decide)
  cases sz with
  | b1 => simp [storeBytes, writeByte, Ne.symm h0]
  | b2 =>
    have h1 : addr + 1 ≠ a := hNe 1 (by decide)
    simp [storeBytes, writeByte, Ne.symm h0, Ne.symm h1]
  | b4 =>
    have h1 : addr + 1 ≠ a := hNe 1 (by decide)
    have h2 : addr + 2 ≠ a := hNe 2 (by decide)
    have h3 : addr + 3 ≠ a := hNe 3 (by decide)
    simp [storeBytes, writeByte, Ne.symm h0, Ne.symm h1, Ne.symm h2, Ne.symm h3]
  | b8 =>
    have h1 : addr + 1 ≠ a := hNe 1 (by decide)
    have h2 : addr + 2 ≠ a := hNe 2 (by decide)
    have h3 : addr + 3 ≠ a := hNe 3 (by decide)
    have h4 : addr + 4 ≠ a := hNe 4 (by decide)
    have h5 : addr + 5 ≠ a := hNe 5 (by decide)
    have h6 : addr + 6 ≠ a := hNe 6 (by decide)
    have h7 : addr + 7 ≠ a := hNe 7 (by decide)
    simp [storeBytes, writeByte, Ne.symm h0, Ne.symm h1, Ne.symm h2, Ne.symm h3,
      Ne.symm h4, Ne.symm h5, Ne.symm h6, Ne.symm h7]
private theorem rodataMirror_storeBytes {mem : UInt64 → UInt8} {base addr val : UInt64} {ro : ByteArray}
    {sz : MemSize} (hMir : RodataMirror mem base ro)
    (hRoBound : base.toNat + ro.size ≤ STACK_MEM_LO.toNat)
    (hAddrLo : ∀ j < memSizeNat sz, STACK_MEM_LO.toNat ≤ (addr + UInt64.ofNat j).toNat) :
    RodataMirror (storeBytes mem addr sz val) base ro := by
  intro k hk
  have hStackLoLt : STACK_MEM_LO.toNat < 2 ^ 64 := by decide
  have hK : (base + UInt64.ofNat k).toNat = base.toNat + k := by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  rw [storeBytes_outside mem addr sz val (base + UInt64.ofNat k)]
  · exact hMir k hk
  · intro j hj hEq
    have hJ := hAddrLo j hj
    rw [hEq, hK] at hJ
    omega
private theorem evalIRStmt_rodata_pres {fcert ec hs} {initStackSp : UInt64} {sp frameLo : Int}
    {stackAllocBytes : Nat} {preEnv : SpillEnv} {s : Stmt} {ir ir' : IRState}
    {base : UInt64} {ro : ByteArray}
    (hMaxF : fcert.maxFrameBytes ≤ 4096) (hCert : checkCertFrames fcert ec hs = true)
    (hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ initStackSp.toNat)
    (hSpHi : initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hMod : SpillEnvModels sp frameLo preEnv ir)
    (hAcc : checkSpillAccessFrame sp frameLo stackAllocBytes ro.size
      (spillIntervalsOf fcert ec hs initStackSp.toNat) preEnv s = true)
    (hEval : evalIRStmt s ir = some ir')
    (hRoBound : base.toNat + ro.size ≤ STACK_MEM_LO.toNat)
    (hBase : ir.rodataBase = base) (hBytes : ir.rodataBytes = ro)
    (hMir : RodataMirror ir.mem base ro) :
    ir'.rodataBase = base ∧ ir'.rodataBytes = ro ∧ RodataMirror ir'.mem base ro := by
  have hSz : ∀ sz : MemSize, rodataStride sz = memSizeNat sz := fun | .b1 | .b2 | .b4 | .b8 => rfl
  cases s with
  | store sz b o _ | storeImm sz b o _ =>
    simp only [evalIRStmt, Option.some.injEq] at hEval
    subst hEval
    have hD := spillAccessOkFrame_disjoint hMaxF hCert hSpLo hSpHi
      (spillShiftAddr_sound _ _ _ _ o (hMod.2 b)) hAcc
    exact ⟨hBase, hBytes, rodataMirror_storeBytes hMir hRoBound (fun j hj => (hD j (hSz sz ▸ hj)).1)⟩
  | storeStack sz o _ | storeStackImm sz o _ =>
    simp only [evalIRStmt, Option.some.injEq] at hEval
    subst hEval
    have hD := spillAccessOkFrame_disjoint hMaxF hCert hSpLo hSpHi
      (spillFrameSlot_sound _ _ stackAllocBytes o ir hMod.1) hAcc
    exact ⟨hBase, hBytes, rodataMirror_storeBytes hMir hRoBound (fun j hj => (hD j (hSz sz ▸ hj)).1)⟩
  | binOp _ _ _ _ | binImm _ _ _ _ =>
    simp only [evalIRStmt] at hEval
    split at hEval
    · cases hEval
    · split at hEval
      · cases hEval
      · cases hEval
        exact ⟨hBase, hBytes, hMir⟩
  | syscall _ _ _ | call _ _ _ => cases hEval
  | constImm _ _ | constRodata _ _ | mov _ _ | neg64 _ _ | cmp _ _ _ _
  | load _ _ _ _ | loadStack _ _ _ | stackAddr _ _ | rodataLoad _ _ _ _ _ =>
    simp only [evalIRStmt, Option.some.injEq] at hEval
    subst hEval
    exact ⟨hBase, hBytes, hMir⟩
private abbrev BlocksRodataSound (scert : SpillProgCert) (p : Program) (x : Input) (fuel : Nat) : Prop :=
  ∀ hf hfc bid entryEnv ir env rv mem' env',
    hf ∈ p.helpers.toList → lookupKey scert.helpers hf.labelPrefix = some hfc →
    lookupKey hfc.blocks bid = some entryEnv → SpillEnvModels hfc.sp scert.frameLo entryEnv ir →
    IRReach p x hf (.block bid) ir env →
    ir.rodataBase = x.rodataBase → ir.rodataBytes = p.rodata → RodataMirror ir.mem x.rodataBase p.rodata →
    evalIRProgBlocks p CompileProofs.solanaSyscallSem hf fuel bid ir env = .halted rv mem' env' →
    RodataMirror mem' x.rodataBase p.rodata
private theorem evalIRProgStmts_rodata_step {fcert ec hs scert p} {x : Input} {fuel : Nat}
    (hMaxF : fcert.maxFrameBytes ≤ 4096) (hCert : checkCertFrames fcert ec hs = true)
    (hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hProg : checkSpillProgFrame fcert ec hs x.initStackSp.toNat scert p = true)
    (hRoBound : x.rodataBase.toNat + p.rodata.size ≤ STACK_MEM_LO.toNat)
    (hSysRo : SyscallPreservesRodata p x)
    (hBlocksIH : BlocksRodataSound scert p x fuel)
    {sp : Int} {f : Func} {ss : List Stmt} {preEnv postEnv : SpillEnv}
    {ir ir' : IRState} {env env' : Host}
    (hr : IRReach p x f (.stmts ss) ir env)
    (hRun : runSpillStmtsWith
      (fun sp sa e s => checkSpillAccessFrame sp scert.frameLo sa p.rodata.size
        (spillIntervalsOf fcert ec hs x.initStackSp.toNat) e s)
      scert sp f.stackAllocBytes preEnv ss = some postEnv)
    (hPre : SpillEnvModels sp scert.frameLo preEnv ir)
    (hBase : ir.rodataBase = x.rodataBase) (hBytes : ir.rodataBytes = p.rodata)
    (hMir : RodataMirror ir.mem x.rodataBase p.rodata)
    (hEval : evalIRProgBlocks.evalIRProgStmts p CompileProofs.solanaSyscallSem fuel ss ir env = some (ir', env')) :
    ir'.rodataBase = x.rodataBase ∧ ir'.rodataBytes = p.rodata ∧ RodataMirror ir'.mem x.rodataBase p.rodata := by
  induction ss generalizing preEnv ir env with
  | nil =>
    rw [evalIRProgStmts_nil] at hEval
    cases hEval
    exact ⟨hBase, hBytes, hMir⟩
  | cons s rest ih =>
    rw [evalIRProgStmts_cons_eq] at hEval
    obtain ⟨midEnv, hStep, hRest⟩ := Option.bind_eq_some_iff.mp hRun
    cases s with
    | syscall dst sym args =>
      dsimp only at hEval
      split at hEval
      all_goals try contradiction
      rename_i rv mem1 env1 hSys
      have hMir1 := hSysRo f dst sym args rest ir env rv mem1 env1 hr hSys hMir
      have hB1 : (retState ir dst rv mem1).rodataBase = x.rodataBase := by
        cases dst
        all_goals exact hBase
      have hBy1 : (retState ir dst rv mem1).rodataBytes = p.rodata := by
        cases dst
        all_goals exact hBytes
      have hM1 : RodataMirror (retState ir dst rv mem1).mem x.rodataBase p.rodata := by
        cases dst
        all_goals exact hMir1
      exact ih (.syscall hr hSys) hRest (Option.some.inj hStep ▸ spillEnvModels_syscall hPre) hB1 hBy1 hM1 hEval
    | call dst fnLabel args =>
      dsimp only at hEval
      split at hEval
      all_goals try contradiction
      rename_i hf hFind
      split at hEval
      all_goals try contradiction
      rename_i hArgsSz
      have hLen : args.size = hf.params.size := by simpa using hArgsSz
      split at hEval
      all_goals try contradiction
      rename_i rv mem1 env1 hCall
      obtain ⟨hfc, e0, hM, hL, hB, hCM, hRF⟩ := stepSpillStmtWith_call_sound hProg hPre hStep hFind
      have hMir1 := hBlocksIH hf hfc 0 e0 _ env rv mem1 env1 hM hL hB hCM
        (.callee hr hFind hLen)
        (by simp [initFuncIRState, hBase])
        (by simp [initFuncIRState, hBytes])
        (by simpa [initFuncIRState] using hMir) hCall
      have hRetMod := hRF rv mem1
        (evalIRProgBlocks_spill_sound_with hProg _ _ hfc 0 e0 _ _ _ _ _ hM hL hB hCM hCall)
      have hB1 : (retState ir dst rv mem1).rodataBase = x.rodataBase := by
        cases dst
        all_goals exact hBase
      have hBy1 : (retState ir dst rv mem1).rodataBytes = p.rodata := by
        cases dst
        all_goals exact hBytes
      have hM1 : RodataMirror (retState ir dst rv mem1).mem x.rodataBase p.rodata := by
        cases dst
        all_goals exact hMir1
      exact ih (.resume hr hFind hLen hCall) hRest hRetMod hB1 hBy1 hM1 hEval
    | _ =>
      dsimp only at hEval
      split at hEval
      all_goals try contradiction
      rename_i ir1 hS
      have ⟨hChk, hAcc⟩ := stepSpillStmtWith_plain_check (fun _ _ _ h => by cases h)
        (fun _ _ _ h => by cases h) hStep
      have ⟨hB1, hBy1, hM1⟩ := evalIRStmt_rodata_pres hMaxF hCert hSpLo hSpHi hPre hAcc hS hRoBound hBase hBytes hMir
      have hM' := spillTransfer_sound sp scert.frameLo f.stackAllocBytes preEnv midEnv _ ir ir1 hPre hS hChk
      exact ih (.plain hr hS) hRest hM' hB1 hBy1 hM1 hEval
private theorem bindParallelVals_rodata (st : IRState) (ps : List (VReg × UInt64)) :
    (bindParallelVals st ps).rodataBase = st.rodataBase ∧
    (bindParallelVals st ps).rodataBytes = st.rodataBytes ∧
    (bindParallelVals st ps).mem = st.mem := by
  induction ps generalizing st with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons kv rest ih => exact ih (st.setVReg kv.1 kv.2)
private theorem evalIRProgBlocks_rodata_sound {fcert ec hs scert p} {x : Input}
    (hMaxF : fcert.maxFrameBytes ≤ 4096) (hCert : checkCertFrames fcert ec hs = true)
    (hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hProg : checkSpillProgFrame fcert ec hs x.initStackSp.toNat scert p = true)
    (hRoBound : x.rodataBase.toNat + p.rodata.size ≤ STACK_MEM_LO.toNat)
    (hSysRo : SyscallPreservesRodata p x) (fuel : Nat) :
    BlocksRodataSound scert p x fuel := by
  induction fuel with
  | zero =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hEval
    unfold evalIRProgBlocks at hEval
    cases hEval
  | succ fuel ih =>
    intro hf hfc bid entryEnv ir env rv mem' env' hMem hLook hBlkEnv hMod hReach hBase hBytes hMir hEval
    unfold evalIRProgBlocks at hEval
    split at hEval
    all_goals try contradiction
    rename_i blk hFind
    split at hEval
    all_goals try contradiction
    rename_i ir1 env1 hStmts
    obtain ⟨_, hLook', hFuncH⟩ := (checkSpillProgWith_parts hProg).2.2 hf hMem
    cases hLook.symm.trans hLook'
    obtain ⟨exitEnv, hRun, hTermChk⟩ := checkSpillBlockWith_at hFuncH hFind hBlkEnv
    have hExitMod := evalIRProgStmts_spill_step_with hProg (evalIRProgBlocks_spill_sound_with hProg _) hRun hMod hStmts
    have ⟨hB1, hBy1, hM1⟩ := evalIRProgStmts_rodata_step hMaxF hCert hSpLo hSpHi hProg hRoBound hSysRo ih
      (.body hReach hFind) hRun hMod hBase hBytes hMir hStmts
    split at hEval
    · cases hEval
      exact hM1
    · cases hEval
    · rename_i tgt args hTerm
      split at hEval
      all_goals try contradiction
      rename_i tb hTgt
      split at hEval
      all_goals try contradiction
      rename_i hTgtSz
      have hLen : args.size = tb.params.size := by simpa using hTgtSz
      obtain ⟨tgtEnv, hTgtEnv, hTgtMod⟩ := checkSpillTerm_jump hTermChk hExitMod hTerm hTgt
      have ⟨hB2, hBy2, hM2⟩ := bindParallelVals_rodata ir1 (tb.params.toList.zip (args.toList.map ir1.vregs))
      exact ih hf hfc tgt tgtEnv _ env1 rv mem' env' hMem hLook hTgtEnv hTgtMod
        (.jump hReach hFind hStmts hTerm hTgt hLen)
        (hB2.trans hB1) (hBy2.trans hBy1) (hM2 ▸ hM1) hEval
private theorem initFuncIRState_rodata (f : Func) (args : List UInt64) (mem : UInt64 → UInt8)
    (sp roBase : UInt64) (roBytes : ByteArray) :
    (initFuncIRState f args mem sp roBase roBytes).rodataBase = roBase ∧
    (initFuncIRState f args mem sp roBase roBytes).rodataBytes = roBytes ∧
    (initFuncIRState f args mem sp roBase roBytes).mem = mem :=
  bindParallelVals_rodata
    { vregs := fun _ => 0, mem := mem, stackPtr := sp, rodataBase := roBase, rodataBytes := roBytes }
    (f.params.toList.zip args)
private theorem reach_rodata_mirror {fcert scert p ec hs x f fc d saved loc ir env}
    (hMaxF : fcert.maxFrameBytes ≤ 4096) (hCert : checkCertFrames fcert ec hs = true)
    (hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hProg : checkSpillProgFrame fcert ec hs x.initStackSp.toNat scert p = true)
    (hInit : SpillEnvModels scert.entry.sp scert.frameLo scert.entry.summary.calleeEntry
      (initFuncIRState p.entry [x.ptr] x.initMem x.initStackSp x.rodataBase p.rodata))
    (hMir : RodataMirror x.initMem x.rodataBase p.rodata)
    (hRoBound : x.rodataBase.toNat + p.rodata.size ≤ STACK_MEM_LO.toNat)
    (hSysRo : SyscallPreservesRodata p x)
    (hr : Reach p ec hs x f fc d saved loc ir env) :
    ir.rodataBase = x.rodataBase ∧ ir.rodataBytes = p.rodata ∧ RodataMirror ir.mem x.rodataBase p.rodata := by
  induction hr with
  | entry =>
    have hP := initFuncIRState_rodata p.entry [x.ptr] x.initMem x.initStackSp x.rodataBase p.rodata
    exact ⟨hP.1, hP.2.1, hP.2.2.symm ▸ hMir⟩
  | body _ _ ih => exact ih
  | plain hrPre he ih =>
    obtain ⟨hB, hBy, hM⟩ := ih
    obtain ⟨_, _, preEnv, _, hMod, hRun⟩ := reach_spill_models_with hProg hInit hrPre
    obtain ⟨_, hStep, _⟩ := Option.bind_eq_some_iff.mp hRun
    have ⟨_, hAcc⟩ := stepSpillStmtWith_plain_check (fun _ _ _ h => by cases h ▸ he)
      (fun _ _ _ h => by cases h ▸ he) hStep
    exact evalIRStmt_rodata_pres hMaxF hCert hSpLo hSpHi hMod hAcc he hRoBound hB hBy hM
  | syscall hrPre hSys ih =>
    obtain ⟨hB, hBy, hM⟩ := ih
    have hM' := hSysRo _ _ _ _ _ _ _ _ _ _ (reach_to_irReach hrPre) hSys hM
    cases ‹Option VReg›
    all_goals exact ⟨hB, hBy, hM'⟩
  | @callee _ _ _ _ _ _ args _ ir _ hf _ _ _ _ _ _ ih =>
    have hP := initFuncIRState_rodata hf (args.toList.map ir.vregs) ir.mem
      (ir.stackPtr + 4096) ir.rodataBase ir.rodataBytes
    exact ⟨hP.1.trans ih.1, hP.2.1.trans ih.2.1, hP.2.2.symm ▸ ih.2.2⟩
  | @resume _ _ _ _ dst _ args _ ir _ hf _ _ _ _ hrPre hFind hArgsSz hCall ih =>
    obtain ⟨hB, hBy, hM⟩ := ih
    obtain ⟨_, _, preEnv, _, hMod, hRun⟩ := reach_spill_models_with hProg hInit hrPre
    obtain ⟨_, hStep, _⟩ := Option.bind_eq_some_iff.mp hRun
    obtain ⟨hfc, e0, hMemH, hLookH, hBlk0, hCM, _⟩ := stepSpillStmtWith_call_sound hProg hMod hStep hFind
    have hP := initFuncIRState_rodata hf (args.toList.map ir.vregs) ir.mem
      (ir.stackPtr + 4096) ir.rodataBase ir.rodataBytes
    have hM' := evalIRProgBlocks_rodata_sound hMaxF hCert hSpLo hSpHi hProg hRoBound hSysRo _
      _ hfc 0 e0 _ _ _ _ _ hMemH hLookH hBlk0 hCM (.callee (reach_to_irReach hrPre) hFind hArgsSz)
      (hP.1.trans hB) (hP.2.1.trans hBy) (hP.2.2.symm ▸ hM) hCall
    refine ⟨?_, ?_, ?_⟩
    · cases dst
      all_goals exact hB
    · cases dst
      all_goals exact hBy
    · cases dst
      all_goals exact hM'
  | @jump _ _ _ _ _ _ _ _ _ ir1 _ _ args tb hrPre hb he _ hTgt hArgsSz ih =>
    obtain ⟨hB, hBy, hM⟩ := ih
    obtain ⟨fcert, hHas, bEnv, hBlkEnv, hMod⟩ := reach_spill_models_with hProg hInit hrPre
    obtain ⟨exitEnv, hRun, _⟩ := checkSpillBlockWith_at (funcHasCert_check_with hProg hHas) hb hBlkEnv
    have ⟨hB1, hBy1, hM1⟩ := evalIRProgStmts_rodata_step hMaxF hCert hSpLo hSpHi hProg hRoBound hSysRo
      (evalIRProgBlocks_rodata_sound hMaxF hCert hSpLo hSpHi hProg hRoBound hSysRo _)
      (.body (reach_to_irReach hrPre) hb) hRun hMod hB hBy hM he
    have hP := bindParallelVals_rodata ir1 (tb.params.toList.zip (args.toList.map ir1.vregs))
    exact ⟨hP.1.trans hB1, hP.2.1.trans hBy1, hP.2.2.symm ▸ hM1⟩
/-- Per-frame spill-interval + `.rodataLoad` discharge combining `RuntimeFrameSafety` +
    `SpillReachability`: simultaneously discharges `AccessSafe` and `FrameSafe` for stack-using
    (`.loadStack`/`.storeStack`/`.stackAddr`), helper-calling, and `.rodataLoad`-using programs. -/
theorem reach_access_disjoint_frameSpills {fcert scert p ec hs} {x : Input}
    (hLay : checkFrameLayout fcert p = true) (hCert : checkCertFrames fcert ec hs = true)
    (hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hProg : checkSpillProgFrame fcert ec hs x.initStackSp.toNat scert p = true)
    (hPrivEq : x.privateRegion = frameSpillPrivate fcert ec hs x.initStackSp)
    (hInit : SpillEnvModels scert.entry.sp scert.frameLo scert.entry.summary.calleeEntry
      (initFuncIRState p.entry [x.ptr] x.initMem x.initStackSp x.rodataBase p.rodata))
    (hMir : RodataMirror x.initMem x.rodataBase p.rodata)
    (hRoBound : x.rodataBase.toNat + p.rodata.size ≤ STACK_MEM_LO.toNat)
    (hSysRo : SyscallPreservesRodata p x) :
    AccessSafe p ec hs x ∧ FrameSafe p ec hs x := by
  obtain ⟨hMaxD, hMaxF⟩ := checkFrameLayout_max hLay
  refine ⟨?_, ?_⟩
  · intro f fc d saved s ss ir env hr
    obtain ⟨fcert', _, preEnv, _, hMod, hRun⟩ := reach_spill_models_with hProg hInit hr
    obtain ⟨_, hStep, _⟩ := Option.bind_eq_some_iff.mp hRun
    have hSz : ∀ sz : MemSize, rodataStride sz = memSizeNat sz := fun | .b1 | .b2 | .b4 | .b8 => rfl
    rw [hPrivEq]
    cases s with
    | load sz _ b o | store sz b o _ | storeImm sz b o _ =>
      have hD := spillAccessOkFrame_disjoint hMaxF hCert hSpLo hSpHi
        (spillShiftAddr_sound _ _ _ _ o (hMod.2 b))
        (stepSpillStmtWith_plain_check (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h) hStep).2
      exact fun k hk => (hD k (hSz sz ▸ hk)).2
    | loadStack sz _ o | storeStack sz o _ | storeStackImm sz o _ =>
      have hD := spillAccessOkFrame_disjoint hMaxF hCert hSpLo hSpHi
        (spillFrameSlot_sound _ _ f.stackAllocBytes o ir hMod.1)
        (stepSpillStmtWith_plain_check (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h) hStep).2
      exact fun k hk => (hD k (hSz sz ▸ hk)).2
    | rodataLoad sz _ idx roOff n =>
      have hAcc := (stepSpillStmtWith_plain_check (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h) hStep).2
      simp only [checkSpillAccessFrame, decide_eq_true_eq] at hAcc
      obtain ⟨_, hIdxHi, hFit⟩ := hAcc
      have hRange := spillRange_models _ _ _ _ (hMod.2 idx)
      have hIdxLt : (ir.vregs idx).toNat < n := by omega
      obtain ⟨hBase, hBytes, hMirCur⟩ :=
        reach_rodata_mirror hMaxF hCert hSpLo hSpHi hProg hInit hMir hRoBound hSysRo hr
      unfold stmtMemDisjointFromSpills
      rw [hBase, hBytes]
      refine ⟨fun k hk hIn => ?_, rodataLoad_mem_eq_of_mirror ir.mem x.rodataBase p.rodata sz roOff n
        (ir.vregs idx) hMirCur hIdxLt hFit⟩
      have hBP := frameSpillPrivate_subset_backendPrivate hMaxF hCert hSpLo hSpHi hIn
      have hStackLoLt : STACK_MEM_LO.toNat < 2 ^ 64 := by decide
      have hkS : k < rodataStride sz := hSz sz ▸ hk
      have hMul : (ir.vregs idx).toNat * rodataStride sz + k < n * rodataStride sz := by
        have h1 : ((ir.vregs idx).toNat + 1) * rodataStride sz ≤ n * rodataStride sz :=
          Nat.mul_le_mul_right _ hIdxLt
        rw [Nat.add_mul, Nat.one_mul] at h1
        omega
      have hScaled : rodataScaled sz (ir.vregs idx) = (ir.vregs idx) * UInt64.ofNat (rodataStride sz) := by
        cases sz with
        | b1 => simp [rodataScaled, rodataStride]
        | b2 =>
          show ir.vregs idx <<< 1 = ir.vregs idx * 2
          apply UInt64.toNat_inj.mp
          rw [UInt64.toNat_shiftLeft, UInt64.toNat_mul, Nat.shiftLeft_eq]
          rfl
        | b4 =>
          show ir.vregs idx <<< 2 = ir.vregs idx * 4
          apply UInt64.toNat_inj.mp
          rw [UInt64.toNat_shiftLeft, UInt64.toNat_mul, Nat.shiftLeft_eq]
          rfl
        | b8 =>
          show ir.vregs idx <<< 3 = ir.vregs idx * 8
          apply UInt64.toNat_inj.mp
          rw [UInt64.toNat_shiftLeft, UInt64.toNat_mul, Nat.shiftLeft_eq]
          rfl
      have hRo : UInt64.ofNat roOff.toNat = roOff.toUInt64 := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_ofNat', UInt32.toNat_toUInt64]
        exact Nat.mod_eq_of_lt (Nat.lt_trans roOff.toNat_lt (by decide))
      have hAddrEq : rodataAddr x.rodataBase sz roOff (ir.vregs idx) + UInt64.ofNat k =
          x.rodataBase + UInt64.ofNat (roOff.toNat + (ir.vregs idx).toNat * rodataStride sz + k) := by
        rw [rodataAddr, hScaled, UInt64.ofNat_add, UInt64.ofNat_add, UInt64.ofNat_mul, UInt64.ofNat_toNat, hRo]
        ac_rfl
      have hAddrNat : (rodataAddr x.rodataBase sz roOff (ir.vregs idx) + UInt64.ofNat k).toNat =
          x.rodataBase.toNat + (roOff.toNat + (ir.vregs idx).toNat * rodataStride sz + k) := by
        rw [hAddrEq, UInt64.toNat_add, UInt64.toNat_ofNat',
          Nat.mod_eq_of_lt (show roOff.toNat + (ir.vregs idx).toNat * rodataStride sz + k < 2 ^ 64 by omega)]
        exact Nat.mod_eq_of_lt (by omega)
      have hLo := hBP.1
      omega
    | constImm _ _ | constRodata _ _ | mov _ _ | binOp _ _ _ _ | binImm _ _ _ _
    | neg64 _ _ | cmp _ _ _ _ | stackAddr _ _ | syscall _ _ _ | call _ _ _ => trivial
  · intro f fc d saved loc ir env hr
    have hd := reach_depth_bound hLay hr
    obtain ⟨hNW, hLo, hHi, _, hDisj⟩ := reach_frame_disjoint hLay hCert hSpLo hSpHi hr
    exact ⟨reach_stackPtr hr, Nat.lt_of_le_of_lt hd hMaxD, hNW, hLo, hHi,
      fun a ha => hPrivEq.symm ▸ reach_inFrameSpill_mem_private hLay hr a ha, hDisj⟩
theorem initEntry_models {p : Program} {x : Input} {sp frameLo : Int} {r0 : VReg} {v : SpillVal}
    (hParams : p.entry.params = #[r0]) (hSp : (x.initStackSp.toNat : Int) = sp) (hPtr : v.Models sp frameLo x.ptr) :
    SpillEnvModels sp frameLo ⟨[(r0, v)]⟩
      (initFuncIRState p.entry [x.ptr] x.initMem x.initStackSp x.rodataBase p.rodata) := by
  refine ⟨by simp [initFuncIRState, bindParallelVals_stackPtr, hSp], fun r => ?_⟩
  by_cases hr : r = r0
  · subst hr
    simpa [initFuncIRState, hParams, bindParallelVals, IRState.setVReg, SpillEnv.get, SpillEnv.getList] using hPtr
  · simp [SpillEnv.get, SpillEnv.getList, beq_false_of_ne (Ne.symm hr), SpillVal.Models, spillAddr]
/-! ### 4. Multi-Block, Multi-Function Witness & Negative Rejection -/
def spillWitnessProg : Program :=
  { entry := { name := "entry", params := #[0], stackAllocBytes := 32, nextVReg := 6,
               blocks := #[{ id := 0, stmts := #[.constImm 1 16, .binOp .add64 2 0 1, .load .b8 3 0 0],
                             term := .br 3 1 #[2] 1 #[0] },
                           { id := 1, params := #[4], stmts := #[.store .b8 4 0 1, .call (some 5) "helper" #[4]],
                             term := .ret 5 }] },
    helpers := #[{ name := "helper", labelPrefix := "helper", isEntry := false, params := #[10], stackAllocBytes := 16,
                   nextVReg := 16, blocks := #[
                     { id := 0, stmts := #[.load .b8 11 10 0, .storeImm .b8 10 8 7], term := .br 11 1 #[10] 2 #[10] },
                     { id := 1, params := #[12], stmts := #[.store .b8 12 0 11, .constImm 13 1], term := .ret 13 },
                     { id := 2, params := #[14], stmts := #[.constImm 15 0], term := .ret 15 }] }], rodata := .empty }
def spillWitnessCert : SpillProgCert :=
  ⟨0x300000000, ⟨0x200001000, [(0, ⟨[(0, .inputPtr 0 0)]⟩), (1, ⟨[(4, .inputPtr 0 16), (1, .const 16)]⟩)],
    ⟨#[0], ⟨[(0, .inputPtr 0 0)]⟩, .range 0 1⟩⟩,
   [("helper", ⟨0x200002000, [(0, ⟨[(10, .inputPtr 0 16)]⟩), (1, ⟨[(12, .inputPtr 0 16)]⟩),
      (2, ⟨[(14, .inputPtr 0 16)]⟩)], ⟨#[10], ⟨[(10, .inputPtr 0 16)]⟩, .range 0 1⟩⟩)]⟩
/-- 1-line static discharge of `RuntimeAdmissibility.access` for `spillWitnessProg` via `decide`. -/
theorem spillWitness_access (ec : FuncCert) (hs : List FuncCert) (mem : UInt64 → UInt8) (host : Host) :
    AccessSafe spillWitnessProg ec hs (witnessInput mem host) :=
  reach_stmtMemDisjointFromSpills (cert := spillWitnessCert) (by decide) (fun _ h => ⟨h.1, Int.ofNat_lt.mpr h.2⟩)
    (initEntry_models rfl (show ((STACK_MEM_LO + 4096).toNat : Int) = 0x200001000 from by decide)
      ⟨show 0x400000000 + 0 ≤ (ACC_MEM_LO.toNat : Int) from by decide,
       show (ACC_MEM_LO.toNat : Int) ≤ 0x400000000 + 0 from by decide⟩)
/-- Concrete stack-using + `.rodataLoad` + helper-calling program witness exercising
    `.rodataLoad`, `.storeStack`, `.loadStack`, `.stackAddr`, and rebased caller-stack reads
    under per-frame `frameSpillPrivate` with non-empty compiler spill slots in both frames. -/
def stackRodataHelper : Func :=
  { name := "stackHelper", labelPrefix := "stackHelper", isEntry := false, params := #[10],
    stackAllocBytes := 16, nextVReg := 13,
    blocks := #[{ id := 0, stmts := #[.load .b8 11 10 0, .storeStack .b8 (-8) 11, .loadStack .b8 12 (-8)],
                  term := .ret 12 }] }
def stackRodataEntry : Func :=
  { name := "entry", params := #[0], stackAllocBytes := 32, nextVReg := 6,
    blocks := #[{ id := 0,
                  stmts := #[.constImm 1 1, .rodataLoad .b8 2 1 0 2, .storeStack .b8 (-8) 2,
                    .loadStack .b8 3 (-8), .stackAddr 4 (-16), .store .b8 4 0 3,
                    .call (some 5) "stackHelper" #[4]],
                  term := .ret 5 }] }
def stackRodataWitnessProg : Program :=
  { entry := stackRodataEntry, helpers := #[stackRodataHelper],
    rodata := ByteArray.mk #[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] }
private def mkSpillFuncCert (f : Func) (totalBytes : Nat) : FuncCert :=
  { func := f,
    alloc := { locs := ∅, orderedBlocks := f.blocks, totalStackBytes := totalBytes,
               spillCount := 2, usesScratch := false },
    inCert := [], outCert := [] }
def stackRodataEntryCert : FuncCert := mkSpillFuncCert stackRodataEntry 48
def stackRodataHelperCert : FuncCert := mkSpillFuncCert stackRodataHelper 32
def stackRodataFrameCert : FrameLayoutCert :=
  { maxDepth := 1, maxFrameBytes := 64, entryRank := 1, helperRanks := [("stackHelper", 0)] }
def stackRodataSpillCert : SpillProgCert :=
  ⟨0x200000000,
   ⟨0x200001000, [(0, ⟨[(0, .inputPtr 0 0)]⟩)], ⟨#[0], ⟨[(0, .inputPtr 0 0)]⟩, .unknown⟩⟩,
   [("stackHelper", ⟨0x200002000, [(0, ⟨[(10, .stackPtr (-4128) (-4096) (-4112) (-4112))]⟩)],
     ⟨#[10], ⟨[(10, .stackPtr (-4128) (-4096) (-4112) (-4112))]⟩, .unknown⟩⟩)]⟩
def stackRodataWitnessInput (mem : UInt64 → UInt8) (host : Host) : Input :=
  { ptr := ACC_MEM_LO, initMem := mem, initStackSp := STACK_MEM_LO + 4096,
    hostState := host, rodataBase := 0x100000000,
    privateRegion := frameSpillPrivate stackRodataFrameCert stackRodataEntryCert
      [stackRodataHelperCert] (STACK_MEM_LO + 4096) }
/-- End-to-end static discharge of BOTH `AccessSafe` and `FrameSafe` for `stackRodataWitnessProg`
    (combining `.rodataLoad`, `.storeStack`, `.loadStack`, `.stackAddr`, and rebased helper call). -/
theorem stackRodataWitness_access_and_frame (mem : UInt64 → UInt8) (host : Host)
    (hMir : RodataMirror mem 0x100000000 stackRodataWitnessProg.rodata) :
    AccessSafe stackRodataWitnessProg stackRodataEntryCert [stackRodataHelperCert]
      (stackRodataWitnessInput mem host) ∧
    FrameSafe stackRodataWitnessProg stackRodataEntryCert [stackRodataHelperCert]
      (stackRodataWitnessInput mem host) :=
  reach_access_disjoint_frameSpills (fcert := stackRodataFrameCert) (scert := stackRodataSpillCert)
    (by decide) (by decide)
    (show STACK_MEM_LO.toNat + 64 ≤ (STACK_MEM_LO + 4096).toNat from by decide)
    (show (STACK_MEM_LO + 4096).toNat + 4096 * 1 ≤ STACK_MEM_HI.toNat from by decide)
    (show checkSpillProgFrame stackRodataFrameCert stackRodataEntryCert [stackRodataHelperCert]
        ((STACK_MEM_LO + 4096).toNat : Int) stackRodataSpillCert stackRodataWitnessProg = true from by decide) rfl
    (initEntry_models rfl (show ((STACK_MEM_LO + 4096).toNat : Int) = 0x200001000 from by decide)
      ⟨show 0x400000000 + 0 ≤ (ACC_MEM_LO.toNat : Int) from by decide,
       show (ACC_MEM_LO.toNat : Int) ≤ 0x400000000 + 0 from by decide⟩)
    hMir
    (show (0x100000000 : UInt64).toNat + stackRodataWitnessProg.rodata.size ≤ STACK_MEM_LO.toNat from by decide)
    (noSyscalls_preservesRodata (by decide))
/-- Negative checks: unsafe store to unknown pointer, mismatched callee stack pointer,
    out-of-bounds `.rodataLoad`, and stack access overlapping a spill slot are all rejected. -/
theorem negative_uncertified_rejected :
    checkSpillProg ⟨0x300000000, ⟨0x200001000, [(0, ⟨[(0, .inputPtr 0 0)]⟩)],
      ⟨#[0], ⟨[(0, .inputPtr 0 0)]⟩, .unknown⟩⟩, []⟩
      { entry := { name := "entry", params := #[0],
                   blocks := #[{ id := 0, stmts := #[.load .b8 1 0 0, .store .b8 1 0 0], term := .ret 1 }] },
        helpers := #[], rodata := .empty } = false ∧
    checkSpillProg { spillWitnessCert with
      helpers := [("helper", { spillWitnessCert.helpers[0]!.2 with sp := 0x200003000 })] }
      spillWitnessProg = false ∧
    checkSpillProgFrame stackRodataFrameCert stackRodataEntryCert [stackRodataHelperCert]
      0x200001000 stackRodataSpillCert
      { stackRodataWitnessProg with
        entry := { stackRodataEntry with
          blocks := #[{ id := 0, stmts := #[.constImm 1 2, .rodataLoad .b8 2 1 0 2], term := .ret 2 }] } } = false ∧
    checkSpillProgFrame stackRodataFrameCert stackRodataEntryCert [stackRodataHelperCert]
      0x200001000 stackRodataSpillCert
      { stackRodataWitnessProg with
        entry := { stackRodataEntry with
          blocks := #[{ id := 0, stmts := #[.storeStack .b8 (-40) 0], term := .ret 0 }] } } = false := by decide
/-- Non-empty `.rodata` + reachable `sol_get_clock_sysvar` program for Fix #6 non-vacuity. -/
def rodataClockEntry : Func :=
  { name := "entry", params := #[0], stackAllocBytes := 40, nextVReg := 5,
    blocks := #[{ id := 0,
                  stmts := #[.stackAddr 1 (-40), .syscall (some 2) "sol_get_clock_sysvar" #[1],
                    .constImm 3 0, .rodataLoad .b8 4 3 0 1],
                  term := .ret 4 }] }
def rodataClockProg : Program :=
  { entry := rodataClockEntry, helpers := #[], rodata := ByteArray.mk #[1, 2, 3, 4, 5, 6, 7, 8] }
def rodataClockCert : FuncCert := mkSpillFuncCert rodataClockEntry 56
def rodataClockFrameCert : FrameLayoutCert :=
  { maxDepth := 0, maxFrameBytes := 64, entryRank := 0, helperRanks := [] }
def rodataClockSpillCert : SpillProgCert :=
  ⟨0x200000000,
   ⟨0x200001000, [(0, ⟨[(0, .inputPtr 0 0)]⟩)], ⟨#[0], ⟨[(0, .inputPtr 0 0)]⟩, .unknown⟩⟩, []⟩
private def RcLoc (x : Input) (ir : IRState) : Location → Prop
  | .block bid => bid = 0 ∧ ir.stackPtr = x.initStackSp
  | .stmts ss =>
    (ss = rodataClockEntry.blocks[0]!.stmts.toList ∧ ir.stackPtr = x.initStackSp) ∨
    (ss = [.syscall (some 2) "sol_get_clock_sysvar" #[1], .constImm 3 0, .rodataLoad .b8 4 3 0 1] ∧
      ir.stackPtr = x.initStackSp ∧ ir.vregs 1 = x.initStackSp + signExt16 (-40)) ∨
    ss = [.constImm 3 0, .rodataLoad .b8 4 3 0 1] ∨ ss = [.rodataLoad .b8 4 3 0 1] ∨ ss = []
private theorem rodataClock_irReach_inv {x : Input} {f : Func} {loc : Location} {ir : IRState} {env : Host}
    (hr : IRReach rodataClockProg x f loc ir env) : f = rodataClockEntry ∧ RcLoc x ir loc := by
  induction hr with
  | entry => exact ⟨rfl, rfl, rfl⟩
  | body _ hb ih =>
    rcases ih with ⟨rfl, rfl, hSp⟩
    simp [rodataClockEntry, findBlock?] at hb
    exact ⟨rfl, Or.inl ⟨hb ▸ rfl, hSp⟩⟩
  | plain _ hs ih =>
    rcases ih with ⟨rfl, hLoc⟩
    rcases hLoc with ⟨hEq, hSp⟩ | ⟨hEq, _, _⟩ | hEq | hEq | hEq
    · dsimp only [rodataClockEntry] at hEq
      cases hEq
      simp only [evalIRStmt, Option.some.injEq] at hs
      subst hs
      exact ⟨rfl, Or.inr (Or.inl ⟨rfl, hSp, by simp [IRState.setVReg, hSp]⟩)⟩
    · cases hEq
      cases hs
    · cases hEq
      simp only [evalIRStmt, Option.some.injEq] at hs
      subst hs
      exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
    · cases hEq
      simp only [evalIRStmt, Option.some.injEq] at hs
      subst hs
      exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩
    · cases hEq
  | syscall _ _ ih =>
    rcases ih with ⟨rfl, hLoc⟩
    rcases hLoc with ⟨hEq, _⟩ | ⟨hEq, _⟩ | hEq | hEq | hEq
    · dsimp only [rodataClockEntry] at hEq
      cases hEq
    · cases hEq
      exact ⟨rfl, Or.inr (Or.inr (Or.inl rfl))⟩
    · cases hEq
    · cases hEq
    · cases hEq
  | callee _ hFind _ ih | resume _ hFind _ _ ih =>
    rcases ih with ⟨rfl, _⟩
    simp [rodataClockProg, findHelper?] at hFind
  | jump _ hb _ ht _ _ ih =>
    rcases ih with ⟨rfl, rfl, _⟩
    simp [rodataClockEntry, findBlock?] at hb
    subst hb
    simp [evalIRTerm] at ht
/-- Fix #6 non-vacuity witness: a program with non-empty `.rodata` (`size = 8`) AND a reachable
    `sol_get_clock_sysvar` (disjoint stack output buffer) satisfies `SyscallPreservesRodata`,
    `AccessSafe`, and `FrameSafe`. -/
theorem rodataClockWitness_preservesRodata (x : Input)
    (hSp : x.initStackSp = STACK_MEM_LO + 4096)
    (hRo : x.rodataBase.toNat + rodataClockProg.rodata.size ≤ STACK_MEM_LO.toNat) :
    SyscallPreservesRodata rodataClockProg x := by
  intro f dst sym args ss ir env rv mem' env' hr hCall hMir
  obtain ⟨rfl, hLoc⟩ := rodataClock_irReach_inv hr
  rcases hLoc with ⟨hEq, _⟩ | ⟨hEq, _, hV1⟩ | hEq | hEq | hEq
  all_goals try cases hEq
  rw [hSp] at hV1
  have hArgs : evalCallArgs ir #[1] = ((STACK_MEM_LO + 4096) + signExt16 (-40), 0, 0, 0, 0) := by
    simp [evalCallArgs, hV1]
  rw [hArgs] at hCall
  exact rodataMirror_clock_above_stack hCall hRo (Or.inr (by decide)) hMir
theorem rodataClockWitness_access_and_frame (mem : UInt64 → UInt8) (host : Host)
    (hMir : RodataMirror mem 0x100000000 rodataClockProg.rodata) :
    AccessSafe rodataClockProg rodataClockCert []
      { ptr := ACC_MEM_LO, initMem := mem, initStackSp := STACK_MEM_LO + 4096,
        hostState := host, rodataBase := 0x100000000,
        privateRegion := frameSpillPrivate rodataClockFrameCert rodataClockCert [] (STACK_MEM_LO + 4096) } ∧
    FrameSafe rodataClockProg rodataClockCert []
      { ptr := ACC_MEM_LO, initMem := mem, initStackSp := STACK_MEM_LO + 4096,
        hostState := host, rodataBase := 0x100000000,
        privateRegion := frameSpillPrivate rodataClockFrameCert rodataClockCert [] (STACK_MEM_LO + 4096) } :=
  reach_access_disjoint_frameSpills (fcert := rodataClockFrameCert) (scert := rodataClockSpillCert)
    (by decide) (by decide)
    (show STACK_MEM_LO.toNat + 64 ≤ (STACK_MEM_LO + 4096).toNat from by decide)
    (show (STACK_MEM_LO + 4096).toNat + 4096 * 0 ≤ STACK_MEM_HI.toNat from by decide)
    (show checkSpillProgFrame rodataClockFrameCert rodataClockCert []
      ((STACK_MEM_LO + 4096).toNat : Int) rodataClockSpillCert rodataClockProg = true from by decide) rfl
    (initEntry_models rfl (show ((STACK_MEM_LO + 4096).toNat : Int) = 0x200001000 from by decide)
      ⟨show 0x400000000 + 0 ≤ (ACC_MEM_LO.toNat : Int) from by decide,
       show (ACC_MEM_LO.toNat : Int) ≤ 0x400000000 + 0 from by decide⟩)
    hMir
    (show (0x100000000 : UInt64).toNat + rodataClockProg.rodata.size ≤ STACK_MEM_LO.toNat from by decide)
    (rodataClockWitness_preservesRodata _ rfl
      (show (0x100000000 : UInt64).toNat + rodataClockProg.rodata.size ≤ STACK_MEM_LO.toNat from by decide))
end LeanSVM.Compiler.SpillReachability
open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.SpillReachability.")
