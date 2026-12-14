/- LeanSVM.Compiler.SpillReachability (M11b, `#169` / `lean-svm#73`): whole-program spill-safety
   certificate `SpillProgCert` and computable checker `checkSpillProg`, discharging
   `RuntimeAdmissibility.access` universally by induction on `CertifiedAdmissibility.Reach`. -/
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
def checkSpillAccess (sp frameLo : Int) (stackAllocBytes : Nat) (env : SpillEnv) : Stmt → Bool
  | .load sz _ b o | .store sz b o _ | .storeImm sz b o _ =>
      spillAccessOk sp (spillShiftAddr sp (env.get b) o) (rodataStride sz)
  | .loadStack sz _ o | .storeStack sz o _ | .storeStackImm sz o _ =>
      spillAccessOk sp (spillFrameSlot sp frameLo stackAllocBytes o) (rodataStride sz)
  | .rodataLoad .. => false | _ => true
def stepSpillStmt (cert : SpillProgCert) (sp : Int) (stackAllocBytes : Nat) (env : SpillEnv) : Stmt → Option SpillEnv
  | .syscall dst? _ _ => some (match dst? with | some d => env.set d .unknown | none => env)
  | .call dst? fnLabel args => match lookupKey cert.helpers fnLabel with
      | none => none
      | some hfc => let postEnv := callPostEnv env dst? hfc.summary.calleeRetVal
          if decide (sp + 4096 = hfc.sp ∧ hfc.sp < 2 ^ 64) &&
              checkSpillCallSummary sp hfc.sp env postEnv dst? args hfc.summary then some postEnv else none
  | s => let postEnv := spillStmtEnv sp cert.frameLo stackAllocBytes env s
      if checkSpillStmt sp cert.frameLo stackAllocBytes env postEnv s &&
          checkSpillAccess sp cert.frameLo stackAllocBytes env s then some postEnv else none
def runSpillStmts (cert : SpillProgCert) (sp : Int) (stackAllocBytes : Nat) : SpillEnv → List Stmt → Option SpillEnv
  | env, [] => some env
  | env, s :: rest => (stepSpillStmt cert sp stackAllocBytes env s).bind (runSpillStmts cert sp stackAllocBytes · rest)
def checkEdgeTo (fc : SpillFuncCert) (blocks : Array Block) (srcEnv : SpillEnv) (tgt : BlockId) (args : Array VReg) :
    Bool := match findBlock? blocks.toList tgt, lookupKey fc.blocks tgt with
  | some tb, some tgtEnv => checkSpillEdge srcEnv tgtEnv tb.params args | _, _ => false
def checkSpillTerm (fc : SpillFuncCert) (blocks : Array Block) (exitEnv : SpillEnv) : Term → Bool
  | .jmp tgt args => checkEdgeTo fc blocks exitEnv tgt args
  | .br _ tB tA eB eA | .brCmp _ _ _ tB tA eB eA | .brCmpImm _ _ _ tB tA eB eA =>
      checkEdgeTo fc blocks exitEnv tB tA && checkEdgeTo fc blocks exitEnv eB eA
  | .ret v => SpillVal.le (exitEnv.get v) fc.summary.calleeRetVal | .unreach => true
def checkSpillBlock (cert : SpillProgCert) (fc : SpillFuncCert) (stackAllocBytes : Nat)
    (blocks : Array Block) (b : Block) : Bool :=
  match (lookupKey fc.blocks b.id).bind (runSpillStmts cert fc.sp stackAllocBytes · b.stmts.toList) with
  | none => false | some exitEnv => checkSpillTerm fc blocks exitEnv b.term
def checkSpillFunc (cert : SpillProgCert) (fc : SpillFuncCert) (f : Func) : Bool :=
  decide (fc.summary.calleeParams = f.params) &&
  (match lookupKey fc.blocks 0 with | some e => fc.summary.calleeEntry.le e | none => false) &&
  f.blocks.toList.all (checkSpillBlock cert fc f.stackAllocBytes f.blocks)
/-- Computable whole-program spill-safety checker (reusing `checkSpillStmt`, `checkSpillEdge`,
    and `checkSpillCallSummary` from `SpillTransfer`). -/
def checkSpillProg (cert : SpillProgCert) (p : Program) : Bool :=
  decide (cert.frameLo ≤ 0x300000000) && checkSpillFunc cert cert.entry p.entry &&
  p.helpers.toList.all fun hf => match lookupKey cert.helpers hf.labelPrefix with
    | some hfc => checkSpillFunc cert hfc hf | none => false
/-! ### 2. Local Transfer, Terminator, and Evaluator Soundness -/
private theorem checkSpillProg_parts {cert p} (h : checkSpillProg cert p = true) :
    cert.frameLo ≤ 0x300000000 ∧ checkSpillFunc cert cert.entry p.entry = true ∧
    ∀ hf ∈ p.helpers.toList, ∃ hfc,
      lookupKey cert.helpers hf.labelPrefix = some hfc ∧ checkSpillFunc cert hfc hf = true := by
  simp only [checkSpillProg, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine ⟨h.1.1, h.1.2, fun hf hMem => ?_⟩
  have hHf := h.2 hf hMem
  split at hHf
  all_goals try contradiction
  exact ⟨_, ‹_›, hHf⟩
private theorem checkSpillFunc_parts {cert fc f} (h : checkSpillFunc cert fc f = true) :
    fc.summary.calleeParams = f.params ∧
    (∃ e0, lookupKey fc.blocks 0 = some e0 ∧ fc.summary.calleeEntry.le e0 = true) ∧
    ∀ b ∈ f.blocks.toList, checkSpillBlock cert fc f.stackAllocBytes f.blocks b = true := by
  simp only [checkSpillFunc, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have h0 := h.1.2
  split at h0
  all_goals try contradiction
  exact ⟨h.1.1, ⟨_, ‹_›, h0⟩, h.2⟩
private theorem checkSpillBlock_at {cert fc f bid b entryEnv}
    (hFunc : checkSpillFunc cert fc f = true) (hFind : findBlock? f.blocks.toList bid = some b)
    (hEnv : lookupKey fc.blocks bid = some entryEnv) :
    ∃ exitEnv, runSpillStmts cert fc.sp f.stackAllocBytes entryEnv b.stmts.toList = some exitEnv ∧
      checkSpillTerm fc f.blocks exitEnv b.term = true := by
  unfold findBlock? at hFind
  have hBlk := (checkSpillFunc_parts hFunc).2.2 b (List.mem_of_find?_eq_some hFind)
  have hBeq := List.find?_some hFind
  simp only [checkSpillBlock, beq_iff_eq.mp hBeq, hEnv, Option.bind_some] at hBlk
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
private theorem stepSpillStmt_plain_check {cert sp stackAllocBytes env s env'}
    (hNS : ∀ d sym a, s ≠ .syscall d sym a) (hNC : ∀ d l a, s ≠ .call d l a)
    (hStep : stepSpillStmt cert sp stackAllocBytes env s = some env') :
    checkSpillStmt sp cert.frameLo stackAllocBytes env env' s = true ∧
    checkSpillAccess sp cert.frameLo stackAllocBytes env s = true := by
  cases s
  all_goals try exact absurd rfl (hNS _ _ _)
  all_goals try exact absurd rfl (hNC _ _ _)
  all_goals simp only [stepSpillStmt] at hStep
  all_goals split at hStep
  all_goals try contradiction
  all_goals cases hStep
  all_goals exact Bool.and_eq_true _ _ |>.mp ‹_›
private theorem stepSpillStmt_call_sound {cert p sp stackAllocBytes preEnv postEnv dst? fnLabel args ir hf}
    (hProg : checkSpillProg cert p = true) (hMod : SpillEnvModels sp cert.frameLo preEnv ir)
    (hStep : stepSpillStmt cert sp stackAllocBytes preEnv (.call dst? fnLabel args) = some postEnv)
    (hFind : findHelper? p.helpers.toList fnLabel = some hf) :
    ∃ hfc e0, hf ∈ p.helpers.toList ∧ lookupKey cert.helpers hf.labelPrefix = some hfc ∧
      lookupKey hfc.blocks 0 = some e0 ∧
      SpillEnvModels hfc.sp cert.frameLo e0 (initFuncIRState hf (args.toList.map ir.vregs) ir.mem
          (ir.stackPtr + 4096) ir.rodataBase ir.rodataBytes) ∧
      (∀ rv mem', hfc.summary.calleeRetVal.Models hfc.sp cert.frameLo rv →
        SpillEnvModels sp cert.frameLo postEnv (retState ir dst? rv mem')) := by
  simp only [stepSpillStmt] at hStep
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
  obtain ⟨_, hLook', hFuncH⟩ := (checkSpillProg_parts hProg).2.2 hf hHfMem
  cases (hLblEq ▸ hLook : lookupKey cert.helpers hf.labelPrefix = some hfc).symm.trans hLook'
  obtain ⟨hParamsEq, ⟨e0, hBlk0, hLe0⟩, _⟩ := checkSpillFunc_parts hFuncH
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
private abbrev BlocksSound {σ : Type} (cert : SpillProgCert) (p : Program) (sys : IRSyscallSem σ) (fuel : Nat) : Prop :=
  ∀ hf hfc bid entryEnv ir env rv mem' env',
    hf ∈ p.helpers.toList → lookupKey cert.helpers hf.labelPrefix = some hfc →
    lookupKey hfc.blocks bid = some entryEnv → SpillEnvModels hfc.sp cert.frameLo entryEnv ir →
    evalIRProgBlocks p sys hf fuel bid ir env = .halted rv mem' env' →
    hfc.summary.calleeRetVal.Models hfc.sp cert.frameLo rv
private theorem evalIRProgStmts_spill_step {σ : Type} {cert p} {sys : IRSyscallSem σ} {fuel : Nat}
    (hProg : checkSpillProg cert p = true) (hBlocksIH : BlocksSound cert p sys fuel)
    {sp : Int} {stackAllocBytes : Nat} {ss : List Stmt} {preEnv postEnv : SpillEnv}
    {ir ir' : IRState} {env env' : σ} (hRun : runSpillStmts cert sp stackAllocBytes preEnv ss = some postEnv)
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
      obtain ⟨hfc, e0, hM, hL, hB, hCM, hRF⟩ := stepSpillStmt_call_sound hProg hPre hStep hFind
      exact ih hRest (hRF rv mem' (hBlocksIH hf hfc 0 e0 _ env rv mem' env1 hM hL hB hCM hCall)) hEval
    | _ =>
      dsimp only at hEval
      split at hEval
      all_goals try contradiction
      rename_i ir1 hS
      have ⟨hChk, _⟩ := stepSpillStmt_plain_check (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h) hStep
      exact ih hRest (spillTransfer_sound sp cert.frameLo stackAllocBytes preEnv midEnv _ ir ir1 hPre hS hChk) hEval
private theorem evalIRProgBlocks_spill_sound {σ : Type} {cert p} {sys : IRSyscallSem σ}
    (hProg : checkSpillProg cert p = true) (fuel : Nat) : BlocksSound cert p sys fuel := by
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
    obtain ⟨_, hLook', hFuncH⟩ := (checkSpillProg_parts hProg).2.2 hf hMem
    cases hLook.symm.trans hLook'
    obtain ⟨exitEnv, hRun, hTermChk⟩ := checkSpillBlock_at hFuncH hFind hBlkEnv
    have hExitMod := evalIRProgStmts_spill_step hProg ih hRun hMod hStmts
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
def LocModels (cert : SpillProgCert) (f : Func) (fcert : SpillFuncCert) (loc : Location) (ir : IRState) : Prop :=
  match loc with
  | .block bid => ∃ env, lookupKey fcert.blocks bid = some env ∧ SpillEnvModels fcert.sp cert.frameLo env ir
  | .stmts ss => ∃ env exitEnv, SpillEnvModels fcert.sp cert.frameLo env ir ∧
      runSpillStmts cert fcert.sp f.stackAllocBytes env ss = some exitEnv
private theorem funcHasCert_check {cert p f fcert}
    (hProg : checkSpillProg cert p = true) (hHas : FuncHasCert cert p f fcert) :
    checkSpillFunc cert fcert f = true := by
  obtain ⟨_, hEntry, hHelpers⟩ := checkSpillProg_parts hProg
  rcases hHas with ⟨rfl, rfl⟩ | ⟨hMem, hLook⟩
  · exact hEntry
  · obtain ⟨_, hLook', hFunc⟩ := hHelpers f hMem
    cases hLook.symm.trans hLook'
    exact hFunc
/-- Every reachable IR state along `CertifiedAdmissibility.Reach` models its certified block
    or statement-suffix abstract `SpillEnv`. -/
theorem reach_spill_models {cert p ec hs x f fc d saved loc ir env} (hProg : checkSpillProg cert p = true)
    (hInit : SpillEnvModels cert.entry.sp cert.frameLo cert.entry.summary.calleeEntry
      (initFuncIRState p.entry [x.ptr] x.initMem x.initStackSp x.rodataBase p.rodata))
    (hr : Reach p ec hs x f fc d saved loc ir env) :
    ∃ fcert, FuncHasCert cert p f fcert ∧ LocModels cert f fcert loc ir := by
  induction hr with
  | entry =>
    obtain ⟨_, ⟨e0, hBlk0, hLe0⟩, _⟩ := checkSpillFunc_parts (checkSpillProg_parts hProg).2.1
    exact ⟨cert.entry, Or.inl ⟨rfl, rfl⟩, e0, hBlk0, spillEnv_le_sound _ _ _ e0 _ hLe0 hInit⟩
  | body _ hb ih =>
    obtain ⟨fcert, hHas, bEnv, hBlkEnv, hMod⟩ := ih
    obtain ⟨exitEnv, hRun, _⟩ := checkSpillBlock_at (funcHasCert_check hProg hHas) hb hBlkEnv
    exact ⟨fcert, hHas, bEnv, exitEnv, hMod, hRun⟩
  | plain _ he ih =>
    obtain ⟨fcert, hHas, preEnv, exitEnv, hMod, hRun⟩ := ih
    obtain ⟨midEnv, hStep, hRest⟩ := Option.bind_eq_some_iff.mp hRun
    have ⟨hChk, _⟩ := stepSpillStmt_plain_check (fun _ _ _ h => by cases h ▸ he) (fun _ _ _ h => by cases h ▸ he) hStep
    exact ⟨fcert, hHas, midEnv, exitEnv, spillTransfer_sound _ _ _ preEnv midEnv _ _ _ hMod he hChk, hRest⟩
  | syscall _ _ ih =>
    obtain ⟨fcert, hHas, _, exitEnv, hMod, hRun⟩ := ih
    simp only [runSpillStmts, stepSpillStmt, Option.bind_some] at hRun
    exact ⟨fcert, hHas, _, exitEnv, spillEnvModels_syscall hMod, hRun⟩
  | callee _ hFind _ _ _ ih =>
    obtain ⟨_, _, _, _, hMod, hRun⟩ := ih
    obtain ⟨_, hStep, _⟩ := Option.bind_eq_some_iff.mp hRun
    obtain ⟨hfc, e0, hM, hL, hB, hCM, _⟩ := stepSpillStmt_call_sound hProg hMod hStep hFind
    exact ⟨hfc, Or.inr ⟨hM, hL⟩, e0, hB, hCM⟩
  | resume _ hFind _ hCall ih =>
    obtain ⟨fcert, hHas, _, exitEnv, hMod, hRun⟩ := ih
    obtain ⟨postEnv, hStep, hRest⟩ := Option.bind_eq_some_iff.mp hRun
    obtain ⟨hfc, e0, hM, hL, hB, hCM, hRF⟩ := stepSpillStmt_call_sound hProg hMod hStep hFind
    exact ⟨fcert, hHas, postEnv, exitEnv,
      hRF _ _ (evalIRProgBlocks_spill_sound hProg _ _ hfc 0 e0 _ _ _ _ _ hM hL hB hCM hCall), hRest⟩
  | jump _ hb he hj ht _ ih =>
    obtain ⟨fcert, hHas, bEnv, hBlkEnv, hMod⟩ := ih
    obtain ⟨exitEnv, hRun, hTermChk⟩ := checkSpillBlock_at (funcHasCert_check hProg hHas) hb hBlkEnv
    have hExitMod := evalIRProgStmts_spill_step hProg (evalIRProgBlocks_spill_sound hProg _) hRun hMod he
    obtain ⟨tgtEnv, hTgtEnv, hTgtMod⟩ := checkSpillTerm_jump hTermChk hExitMod hj ht
    exact ⟨fcert, hHas, tgtEnv, hTgtEnv, hTgtMod⟩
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
  have hFrame : cert.frameLo ≤ 0x300000000 := (checkSpillProg_parts hProg).1
  have hSz : ∀ sz : MemSize, rodataStride sz = memSizeNat sz := fun | .b1 | .b2 | .b4 | .b8 => rfl
  cases s with
  | load sz _ b o | store sz b o _ | storeImm sz b o _ =>
    simpa only [stmtMemDisjointFromSpills, ← hSz sz] using spillAccessOk_disjoint hFrame hPriv
      (spillShiftAddr_sound _ _ _ _ o (hMod.2 b))
      (stepSpillStmt_plain_check (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h) hStep).2
  | loadStack sz _ o | storeStack sz o _ | storeStackImm sz o _ =>
    simpa only [stmtMemDisjointFromSpills, ← hSz sz] using spillAccessOk_disjoint hFrame hPriv
      (spillFrameSlot_sound _ _ f.stackAllocBytes o ir hMod.1)
      (stepSpillStmt_plain_check (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h) hStep).2
  | rodataLoad _ _ _ _ _ =>
    exact Bool.noConfusion (stepSpillStmt_plain_check (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h) hStep).2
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
/-- Negative checks: unsafe store to unknown pointer and mismatched callee stack pointer rejected. -/
theorem negative_uncertified_rejected :
    checkSpillProg ⟨0x300000000, ⟨0x200001000, [(0, ⟨[(0, .inputPtr 0 0)]⟩)],
      ⟨#[0], ⟨[(0, .inputPtr 0 0)]⟩, .unknown⟩⟩, []⟩
      { entry := { name := "entry", params := #[0],
                   blocks := #[{ id := 0, stmts := #[.load .b8 1 0 0, .store .b8 1 0 0], term := .ret 1 }] },
        helpers := #[], rodata := .empty } = false ∧
    checkSpillProg { spillWitnessCert with
      helpers := [("helper", { spillWitnessCert.helpers[0]!.2 with sp := 0x200003000 })] }
      spillWitnessProg = false := by decide
end LeanSVM.Compiler.SpillReachability
open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.SpillReachability.")
