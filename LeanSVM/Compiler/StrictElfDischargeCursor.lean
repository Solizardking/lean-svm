/- LeanSVM.Compiler.StrictElfDischargeCursor (M15-cursor, `#169` / `lean-svm#73`):
   Capstone strict ELF discharge for `.cursorScratch` lowering + per-frame `frameSpillPrivate`
   (`stackAllocBytes > 0`, `.rodataLoad`, M10 `FrameLayoutCert`, M11b `checkSpillProgFrame`,
   M12 `SyscallArgsSafe` / `HostMemoryContract`, M13a-d `CursorReplayBundle`, and
   `LowerReachEndToEnd.checkedCursorRuntimeObligations_of_replay`). Zero `Lean.Environment`. -/
import LeanSVM.Compiler.StrictElfDischarge
import LeanSVM.Compiler.LowerReachEndToEnd
import LeanSVM.Verify.CheckedProgramAuto
import LeanSVM.Verify.Hygiene
set_option autoImplicit false
namespace LeanSVM.Compiler.StrictElfDischargeCursor
open LeanSVM SBPF Verify Compiler LowerObservation LowerSource LowerSemantics EntrypointSemantics LowerProofs
open LowerCertificate LowerScratchObs LowerABIEndToEnd LowerCursorDisplaced LowerStackAlloc
open ProgramRefinement ProgramMachine ProgramEndToEnd ProgramBlockRefinement ProgramCallRefinement
open CertifiedElf CertifiedEmission CertifiedAdmissibility CertificateSHA256 CertificateSHA256Chunks
open ExecutionContract RuntimeFrameSafety SpillReachability RuntimeHostSafety RuntimeHostHandlers
open LowerSyscallFraming LowerProgramReplay LowerFactsReplay OptimizeReplay MachineReplay ElfReplay
open LowerReachSafety LowerReachAlloc LowerReachClock LowerReachEndToEnd StrictElfDischarge CheckedProgramAuto

/-! ## 1. Per-Frame Privacy, Host Noninterference & Source Cursor Obligations -/
/-- Per-frame backend spill-private region induced by `FrameLayoutCert` and `MachineReplay`. -/
abbrev cursorSpillPriv (fcert : FrameLayoutCert) (mr : MachineReplay) (initStackSp : UInt64) : Ptr → Prop :=
  frameSpillPrivate fcert mr.entryReplay.fc (mr.helperReplays.map (·.fc)) initStackSp
/-- Syscall-argument safety predicate over `Reach` parameterized by any privacy predicate `priv`. -/
abbrev HostSafePriv (p : Program) (ec : FuncCert) (hs : List FuncCert) (priv : Ptr → Prop) (x : Input) : Prop :=
  ∀ f fc d saved dst sym args ss ir env,
    Reach p ec hs x f fc d saved (.stmts (.syscall dst sym args :: ss)) ir env →
    ∀ machMem, MemAgreeOutside priv ir.mem machMem → HostRespectsPrivate priv env.cpiHandler →
      SyscallArgsSafe priv sym (evalCallArgs ir args) env ir.mem machMem
/-- Polymorphic M12 `HostSafe` discharge over any privacy predicate `priv` (e.g. `frameSpillPrivate`). -/
theorem reach_host_spillFrame_priv {p : Program} {ec : FuncCert} {hs : List FuncCert} {x : Input}
    {priv : Ptr → Prop} (hPriv : x.privateRegion = priv)
    (hResp : HostRespectsPrivate priv x.hostState.cpiHandler) (hSafe : HostSafePriv p ec hs priv x) :
    HostSafe p ec hs x := by
  intro f fc d saved dst sym args ss ir env hr mem rv mem' env' hAg
  rw [hPriv] at hAg ⊢
  have hs := hSafe f fc d saved dst sym args ss ir env hr mem hAg ((reach_host_handlers hr).1 ▸ hResp)
  unfold SyscallArgsSafe at hs
  split at hs
  · exact log64_spillFrame _ _ _ _ _ _ _ _ _ _ _ _ _ hAg
  · exact memset_spillFrame _ _ _ _ _ _ _ _ _ _ _ _ _ hAg hs
  · exact clock_spillFrame _ _ _ _ _ _ _ _ _ hAg hs
  · exact sha256_spillFrame _ _ _ _ _ _ _ _ _ hAg hs
  · exact pda_spillFrame _ _ _ _ _ _ _ _ _ hAg hs
  · exact (returnData_spillFrame _ _ _ _ _ _ _ _ _ hAg).1 hs
  · exact (returnData_spillFrame _ _ _ _ _ _ _ _ _ hAg).2 hs
  · exact invokeSigned_spillFrame _ _ _ _ _ _ _ _ hAg hs
  · exact False.elim hs
private def NoSysLoc (f : Func) : Location → Prop
  | .block _ => True
  | .stmts ss => ∀ s ∈ ss, ∃ b ∈ f.blocks.toList, s ∈ b.stmts.toList
private theorem reach_noSyscalls_inv {p ec hs x f fc d saved loc ir env}
    (hNoSys : noSyscallsProg p = true) (hr : Reach p ec hs x f fc d saved loc ir env) :
    noSyscallsFunc f = true ∧ NoSysLoc f loc := by
  have hP : noSyscallsFunc p.entry = true ∧ ∀ hf ∈ p.helpers.toList, noSyscallsFunc hf = true := by
    simpa only [noSyscallsProg, Bool.and_eq_true, List.all_eq_true] using hNoSys
  induction hr with
  | entry => exact ⟨hP.1, trivial⟩
  | body _ hb ih => exact ⟨ih.1, fun _ hs => ⟨_, List.mem_of_find?_eq_some hb, hs⟩⟩
  | plain _ _ ih | syscall _ _ ih | resume _ _ _ _ ih =>
    exact ⟨ih.1, fun s hs => ih.2 s (List.mem_cons_of_mem _ hs)⟩
  | callee _ hFind _ _ _ _ => exact ⟨hP.2 _ (List.mem_of_find?_eq_some hFind), trivial⟩
  | jump _ _ _ _ _ _ ih => exact ⟨ih.1, trivial⟩
/-- Any syscall-free program vacuously discharges M12 `SyscallArgsSafe` for any privacy region. -/
theorem noSyscalls_hostContract_priv {p : Program} {ec : FuncCert} {hs : List FuncCert}
    (priv : Ptr → Prop) (hNoSys : noSyscallsProg p = true) (x : Input) : HostSafePriv p ec hs priv x := by
  intro f fc d saved dst sym args ss ir env hr
  obtain ⟨hFunc, hLoc⟩ := reach_noSyscalls_inv hNoSys hr
  obtain ⟨b, hb, hsMem⟩ := hLoc _ (List.mem_cons_self ..)
  cases List.all_eq_true.mp (List.all_eq_true.mp hFunc b hb) (.syscall dst sym args) hsMem
/-- Per-input source-level cursor obligations required by `cursorConditions_of_replay`. -/
structure CursorSourceObligations (b : CursorReplayBundle) (ctx : LowerCtx) (x : Input) : Prop where
  track : MonoTrackable ctx x
  bump : ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s → SrcBumpReady b.clock x s
  acc : ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s → BoundaryAddrsInAccountMem ctx s
  extra : ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s →
    ExtraSyscallSafe b.loads (lowerPrivate b.frame x) s

/-! ## 2. Bundled `FullCursorReplayCertificate` -/
/-- Complete cursor-scratch replay certificate bundling M7c (`LowerProgramReplay .cursorScratch`),
    M7a (`OptProgramReplay`), M6 (`MachineReplay`), M8 (`ElfReplay` + `SHA256Trace`), M10 (`FrameLayoutCert`),
    M11b (`SpillProgCert` + `checkSpillProgFrame`), M12 (`HostSafePriv`), and M13a-d (`CursorReplayBundle`). -/
structure FullCursorReplayCertificate where
  lowerReplay : LowerProgramReplay .cursorScratch
  hRegFacts : lowerReplay.regFacts.cert = LowerRegFacts.computeRegFacts lowerReplay.target
  hNarrowFacts : lowerReplay.narrowFacts.cert = LowerNarrowMask.computeNarrowFacts lowerReplay.target
  optReplay : OptProgramReplay
  hOptLink : optReplay.rawProg = lowerReplay.target
  machineReplay : MachineReplay
  hMachLink : machineReplay.prog = optReplay.optProg
  elfBytes : ByteArray
  elfReplay : ElfReplay machineReplay.whole optReplay.optProg.rodata elfBytes
  hReadback : verifyCertifiedElfBytes elfBytes elfReplay.textChunk.bytes optReplay.optProg.rodata = .ok ()
  elfSha256 : ByteArray
  shaTrace : SHA256Trace elfBytes elfSha256
  expectedSize : Nat
  expectedSha256Hex : String
  hSize : elfBytes.size = expectedSize
  hHex : CertificateSHA256.toHex elfSha256 = expectedSha256Hex
  cursorBundle : CursorReplayBundle
  hCursorBundle : checkCursorReplayBundle cursorBundle lowerReplay.ctx = true
  hFrameLayout : checkFrameLayout cursorBundle.frame optReplay.optProg = true
  hCertFrames : checkCertFrames cursorBundle.frame machineReplay.entryReplay.fc
    (machineReplay.helperReplays.map (·.fc)) = true
  spillCert : SpillProgCert
  hSpillProgFrame : checkSpillProgFrame cursorBundle.frame machineReplay.entryReplay.fc
    (machineReplay.helperReplays.map (·.fc)) (sbpfInitStackSp.toNat : Int) spillCert optReplay.optProg = true
  hSpillEntrySp : spillCert.entry.sp = (sbpfInitStackSp.toNat : Int)
  entryParam : VReg
  hSpillEntryParams : optReplay.optProg.entry.params = #[entryParam]
  hSpillEntryEnv : spillCert.entry.summary.calleeEntry = ⟨[(entryParam, .inputPtr 0 0)]⟩
  syscallPreservesRodata : ∀ roBase : UInt64,
    roBase.toNat + optReplay.optProg.rodata.size ≤ STACK_MEM_LO.toNat →
    SyscallPreservesRodata optReplay.optProg roBase
  hostSafe : ∀ (x : Input),
    x.privateRegion = cursorSpillPriv cursorBundle.frame machineReplay x.initStackSp →
    HostRespectsPrivate (cursorSpillPriv cursorBundle.frame machineReplay x.initStackSp) x.hostState.cpiHandler →
    HostSafePriv optReplay.optProg machineReplay.entryReplay.fc (machineReplay.helperReplays.map (·.fc))
      (cursorSpillPriv cursorBundle.frame machineReplay x.initStackSp) x

/-- Per-input runtime preconditions for per-frame `frameSpillPrivate` admissibility. -/
structure CursorRuntimeInput (c : FullCursorReplayCertificate) (x : Input) (s : SvmState) : Prop where
  contract : RuntimeInputContract x s
  spEq : x.initStackSp = sbpfInitStackSp
  privEq : x.privateRegion = cursorSpillPriv c.cursorBundle.frame c.machineReplay x.initStackSp
  rodata : RodataMirror x.initMem x.rodataBase c.optReplay.optProg.rodata
  roBound : x.rodataBase.toNat + c.optReplay.optProg.rodata.size ≤ STACK_MEM_LO.toNat
  cpiPriv : HostRespectsPrivate (cursorSpillPriv c.cursorBundle.frame c.machineReplay x.initStackSp)
    x.hostState.cpiHandler

namespace FullCursorReplayCertificate
def toLowerEvidence (c : FullCursorReplayCertificate) : LowerEvidence :=
  ⟨c.lowerReplay.monoProg, c.lowerReplay.rodata, c.lowerReplay.cert, true⟩
def toCompileResult (c : FullCursorReplayCertificate) : CertifiedCompileResult :=
  ⟨⟨c.optReplay.optProg.entry.name, c.elfBytes, c.machineReplay.whole, c.elfReplay.textChunk.endPc,
    c.elfReplay.textChunk.bytes.size, c.optReplay.optProg.rodata.size,
    c.machineReplay.entryReplay.fc.alloc.totalStackBytes, c.machineReplay.entryReplay.fc.alloc.spillCount,
    c.machineReplay.helperReplays.length, 0, c.elfBytes.size, "", "", ""⟩,
   c.lowerReplay.target, c.optReplay.optProg, c.optReplay.cert, c.machineReplay.entryReplay.fc,
   c.machineReplay.helperReplays.map (·.fc), c.machineReplay.whole, c.elfBytes, true, true,
   c.optReplay.cert.entryTrace.length, true, some c.toLowerEvidence, true⟩
/-- Environment-independent `.cursorScratch` `CheckedArtifact` (0 `Lean.Environment`). -/
def toCheckedArtifact (c : FullCursorReplayCertificate) : CheckedArtifact c.expectedSize c.expectedSha256Hex :=
  ⟨c.toCompileResult, c.toLowerEvidence, c.elfSha256,
   c.lowerReplay.cursor_validate_abi c.hRegFacts c.hNarrowFacts,
   by simpa only [toCompileResult, ← c.hOptLink] using c.optReplay.validate,
   by simpa only [toCompileResult, ← c.hMachLink] using c.machineReplay.validateMachineProgram,
   by simpa only [toCompileResult, ← c.hMachLink] using c.machineReplay.hWhole,
   checkElfImage_of_replay c.elfReplay c.hReadback, c.shaTrace.sound, c.hSize, c.hHex⟩
/-- Exact ELF + SHA-256 `ArtifactBinding` from `FullCursorReplayCertificate`. -/
theorem toArtifactBinding (c : FullCursorReplayCertificate) :
    ArtifactBinding ⟨c.elfBytes, c.expectedSha256Hex, c.elfReplay.textChunk.bytes⟩
      c.machineReplay.whole c.optReplay.optProg.rodata :=
  c.elfReplay.artifactBinding c.hReadback c.shaTrace c.hHex
/-- Compose M10, M11b (`reach_access_disjoint_frameSpills`), and M12 (`reach_host_spillFrame_priv`)
    into `RuntimeAdmissibility` under per-frame `frameSpillPrivate`. -/
theorem toRuntimeAdmissibility (c : FullCursorReplayCertificate) {x : Input} {s : SvmState}
    (hIn : CursorRuntimeInput c x s) :
    RuntimeAdmissibility c.optReplay.optProg c.machineReplay.entryReplay.fc
      (c.machineReplay.helperReplays.map (·.fc)) x := by
  have hL := c.hFrameLayout
  have hC := c.hCertFrames
  simp only [checkFrameLayout, checkCertFrames, Bool.and_eq_true, decide_eq_true_eq] at hL hC
  have hB := sbpfInitStackSp_frame_bounds hL.1.1.2 hL.1.1.1
  have hInitSpill : SpillTransfer.SpillEnvModels c.spillCert.entry.sp c.spillCert.frameLo
      c.spillCert.entry.summary.calleeEntry
      (initFuncIRState c.optReplay.optProg.entry [x.ptr] x.initMem x.initStackSp
        x.rodataBase c.optReplay.optProg.rodata) :=
    c.hSpillEntryEnv ▸ initEntry_models c.hSpillEntryParams (hIn.spEq ▸ c.hSpillEntrySp.symm)
      (hIn.contract.ptrEq ▸ ⟨by decide, by decide⟩)
  obtain ⟨hAccess, hFrame⟩ := reach_access_disjoint_frameSpills c.hFrameLayout c.hCertFrames
    (hIn.spEq ▸ hB.1) (hIn.spEq ▸ hB.2) (hIn.spEq ▸ c.hSpillProgFrame) hIn.privEq
    hInitSpill hIn.rodata hIn.roBound (c.syscallPreservesRodata x.rodataBase hIn.roBound)
  exact
    { aligned := hIn.spEq ▸ sbpfInitStackSp_geometry.2.2,
      stack_lo := by have hLo := hIn.spEq ▸ hB.1
                     have hEF := hC.1
                     omega,
      stack_hi := hIn.spEq ▸ sbpfInitStackSp_geometry.2.1,
      stack_min := hIn.spEq ▸ (show 4096 ≤ sbpfInitStackSp.toNat from by decide),
      account_lo := hIn.contract.ptrEq ▸ Nat.le_refl _,
      account_visible := fun a ha => hIn.privEq ▸ frameSpillPrivate_account_visible hL.1.1.2
        c.hCertFrames (hIn.spEq ▸ hB.1) (hIn.spEq ▸ hB.2) ha,
      rodata := hIn.rodata, frame := hFrame, access := hAccess,
      host := reach_host_spillFrame_priv hIn.privEq hIn.cpiPriv (c.hostSafe x hIn.privEq hIn.cpiPriv) }
/-- Discharge all five M13a-d `CursorObligations` via `LowerReachEndToEnd.cursorConditions_of_replay`. -/
theorem toCursorObligations (c : FullCursorReplayCertificate) {x : Input}
    (hSp : x.initStackSp = sbpfInitStackSp) (hSrc : CursorSourceObligations c.cursorBundle c.lowerReplay.ctx x) :
    CursorObligations (lowerPrivate c.cursorBundle.frame) c.lowerReplay.ctx x := by
  have hL := c.hFrameLayout
  simp only [checkFrameLayout, Bool.and_eq_true, decide_eq_true_eq] at hL
  have hB := sbpfInitStackSp_frame_bounds hL.1.1.2 hL.1.1.1
  exact cursorConditions_of_replay c.hCursorBundle (hSp ▸ hB.1) (hSp ▸ hB.2)
    (hSp ▸ sbpfInitStackSp_geometry.2.2) hSrc.track hSrc.bump hSrc.acc hSrc.extra
/-- Discharge `CheckedCursorRuntimeObligations` via `checkedCursorRuntimeObligations_of_replay`. -/
theorem toCheckedCursorRuntimeObligations (c : FullCursorReplayCertificate) (dispatch : Entrypoint)
    (hCorr : SourceCorrespondence dispatch c.lowerReplay.monoProg c.lowerReplay.rodata)
    {x : Input} {s : SvmState} (hIn : CursorRuntimeInput c x s)
    (hSrc : CursorSourceObligations c.cursorBundle c.lowerReplay.ctx (abiObservationInput x)) :
    CheckedCursorRuntimeObligations c.toCheckedArtifact dispatch (lowerPrivate c.cursorBundle.frame) x s :=
  checkedCursorRuntimeObligations_of_replay rfl hCorr
    (c.toCursorObligations (x := abiObservationInput x) hIn.spEq hSrc)
    (c.toRuntimeAdmissibility hIn) hIn.contract.inputRep
end FullCursorReplayCertificate

/-! ## 3. Master Capstone Theorem (`fullCursorReplay_to_checkedArtifact`) -/
/-- End-to-end cursor-scratch specification discharged by `fullCursorReplay_to_checkedArtifact`. -/
def StrictCursorDischargeSpec (c : FullCursorReplayCertificate) (progId : Pubkey) (dispatch : Entrypoint) : Prop :=
  ∃ (art : CheckedArtifact c.expectedSize c.expectedSha256Hex) (a : LoadedArtifact),
    art = c.toCheckedArtifact ∧ a.elfBytes = c.elfBytes ∧ a.elfBytes.size = c.expectedSize ∧
    a.sha256Hex = c.expectedSha256Hex ∧ ArtifactBinding a c.machineReplay.whole c.optReplay.optProg.rodata ∧
    SourceCorrespondenceOn RuntimeInputContract dispatch c.lowerReplay.monoProg c.lowerReplay.rodata ∧
    TransactionRefinement progId dispatch c.lowerReplay.monoProg c.lowerReplay.rodata ∧
    ∀ (x : Input) (s post : SvmState) (rc : UInt64),
      CursorRuntimeInput c x s → CursorSourceObligations c.cursorBundle c.lowerReplay.ctx (abiObservationInput x) →
      SolanaM.runEntry (dispatch x.ptr) s = (rc, post) →
      RuntimeAdmissibility c.optReplay.optProg c.machineReplay.entryReplay.fc
        (c.machineReplay.helperReplays.map (·.fc)) x ∧
      CursorObligations (lowerPrivate c.cursorBundle.frame) c.lowerReplay.ctx (abiObservationInput x) ∧
      (SourceCorrespondence dispatch c.lowerReplay.monoProg c.lowerReplay.rodata →
        CheckedCursorRuntimeObligations art dispatch (lowerPrivate c.cursorBundle.frame) x s) ∧
      ∃ z, MachineHalts c.machineReplay.whole c.optReplay.optProg.rodata x z ∧
        z.retCode = rc ∧ observeHost z.finalHost = observeHost post.toMeta ∧
        (∀ addr, ACC_MEM_LO.toNat ≤ addr.toNat → z.finalMem addr = post.mem addr) ∧
        (∀ n, (machineRun c.machineReplay.whole c.optReplay.optProg.rodata n (initState x)).status ≠ .trapped) ∧
        (∀ other, MachineHalts c.machineReplay.whole c.optReplay.optProg.rodata x other → other = z)
/-- **MASTER CURSOR CAPSTONE (`fullCursorReplay_to_checkedArtifact`)**: composes `FullCursorReplayCertificate`
    + `SourceCorrespondenceOn RuntimeInputContract` into `CheckedArtifact`, `ArtifactBinding`,
    `RuntimeAdmissibility`, `CursorObligations`, `CheckedCursorRuntimeObligations`, and `MachineHalts`. -/
theorem fullCursorReplay_to_checkedArtifact (c : FullCursorReplayCertificate) (progId : Pubkey)
    (dispatch : Entrypoint)
    (hSource : SourceCorrespondenceOn RuntimeInputContract dispatch c.lowerReplay.monoProg c.lowerReplay.rodata) :
    StrictCursorDischargeSpec c progId dispatch := by
  refine ⟨c.toCheckedArtifact, ⟨c.elfBytes, c.expectedSha256Hex, c.elfReplay.textChunk.bytes⟩,
    rfl, rfl, c.hSize, rfl, c.toArtifactBinding, hSource,
    transactionRefinement_of_sourceCorrespondenceOn hSource, ?_⟩
  intro x s post rc hIn hSrc hr
  have ha := c.toRuntimeAdmissibility hIn
  have hObs := c.toCursorObligations (x := abiObservationInput x) hIn.spEq hSrc
  refine ⟨ha, hObs, fun hCorr => c.toCheckedCursorRuntimeObligations dispatch hCorr hIn hSrc, ?_⟩
  let xa := abiObservationInput x
  have hContractAbi := runtimeInputContract_abiObservation hIn.contract
  obtain ⟨y, hy, hrep⟩ := hSource xa s hContractAbi.inputRep hContractAbi rc post hr
  have hl := c.lowerReplay.cursor_sound_checked (lowerPrivate c.cursorBundle.frame) xa
    hObs.scratch hObs.access (fun st hst => c.hRegFacts ▸ hObs.frontier st hst) hObs.clock
  obtain ⟨z, hz, hobs⟩ := compose_validated_lower_and_machine_cursor_obs (spillPriv := fun _ => x.privateRegion) hl
    (c.hOptLink ▸ c.optReplay.validate) (c.hMachLink ▸ c.machineReplay.validateMachineProgram)
    (machineAdmissible_of_runtime ha) hy
  have hz' : MachineHalts c.machineReplay.whole c.optReplay.optProg.rodata x z := by
    rwa [show c.machineReplay.whole = certifiedInsns c.optReplay.optProg c.machineReplay.entryReplay.fc
      (c.machineReplay.helperReplays.map (·.fc)) from c.hMachLink ▸ c.machineReplay.hWhole]
  have hsep : ∀ addr, ¬ xa.privateRegion addr →
      ¬ CombinedPrivate (lowerPrivate c.cursorBundle.frame) (fun _ => x.privateRegion) xa addr :=
    fun addr hv hp => hp.elim (fun h => hv (Or.inl (hObs.privSub addr h).1.2)) (fun h => hv (Or.inr h))
  have hout : CursorObsEq xa ⟨rc, post.mem, post.toMeta⟩ z :=
    (ObsEq.cursor ⟨hrep.1.symm, hrep.2.1.symm, MemAgreeOutside.symm hrep.2.2⟩).trans
      ⟨hobs.1, hobs.2.1, fun addr hv => hobs.2.2 addr (hsep addr hv)⟩
  exact ⟨z, hz', hout.1.symm, hout.2.1.symm,
    fun addr had => (hout.2.2 addr (abiObservationInput_account_visible ha addr had)).symm,
    machineHalts_fault_free hz', fun other ho => machineHalts_deterministic _ _ _ _ _ ho hz'⟩

/-! ## 4. Concrete Zero-Premise Non-Vacuous `.cursorScratch` Witness -/
/-- Concrete entrypoint performing `rawStackAlloc 8` followed by `pure ()`. -/
def allocOkEntry : Entrypoint := fun _ => do
  let _ ← rawStackAlloc 8
  pure ()
def cursorWitnessCode0 : MonoCode :=
  .letBind 1 (.app `LeanSVM.rawStackAlloc [.lit (.uint64 8), .erased])
    (.letBind 2 (.ctor 0 [.erased, .erased]) (.ret 2))
def cursorWitnessMono : MonoProgram := ⟨`entry, [⟨`entry, [0], cursorWitnessCode0⟩]⟩
theorem cursorWitness_sourceCorr : SourceCorrespondence allocOkEntry cursorWitnessMono [] := by
  intro x s hi rc post hr
  dsimp only [SolanaM.runEntry, allocOkEntry, rawStackAlloc, Bind.bind, Pure.pure] at hr
  cases hr
  refine ⟨⟨0, x.initMem, { x.hostState with stackSp := x.initStackSp - sourceAlign8 8 }⟩,
    .step (.letVal rfl) (.step (.letVal rfl) (.step (.retTop rfl) (.refl _))),
    OutputRep.of_exact rfl (by rw [hi.2.2, hi.2.1]
                               rfl) hi.1⟩
def cursorWitnessBlock : Block := ⟨0, #[], #[.stackAddr 1 (-8), .constImm 2 0], .ret 2⟩
def cursorWitnessFunc : Func :=
  { name := "entry", labelPrefix := "entry", isEntry := true, params := #[0],
    nextVReg := 3, stackAllocBytes := 16, blocks := #[cursorWitnessBlock] }
def cursorWitnessProg : Program := { entry := cursorWitnessFunc, helpers := #[], rodata := ByteArray.empty }
def cursorWitnessLowerCert : LowerCertificate.LowerCert :=
  ⟨#[⟨0, cursorWitnessCode0, ⟨none, 0, 0⟩, [(0, .reg 0)], [], some 0, .mem, [1], .direct none⟩,
     ⟨1, .letBind 2 (.ctor 0 [.erased, .erased]) (.ret 2), ⟨none, 0, 1⟩,
      [(1, .ctorTag 0 [.reg 1, .erased])], [], some 0, .layout, [2], .direct none⟩,
     ⟨2, .ret 2, ⟨none, 0, 1⟩, [(2, .ctorTag 0 [.erased, .erased])], [], some 0, .ret, [], .direct none⟩], 0, #[]⟩
def cursorWitnessLowerReplay : LowerProgramReplay .cursorScratch :=
  ⟨cursorWitnessMono, [], cursorWitnessProg, cursorWitnessLowerCert,
   CheckedRegFacts.ofParts cursorWitnessProg (LowerRegFacts.computeRegFacts cursorWitnessProg)
     (by decide) (by decide) [] rfl,
   CheckedNarrowFacts.ofParts cursorWitnessProg (LowerNarrowMask.computeNarrowFacts cursorWitnessProg)
     (by decide) (by decide) [] rfl,
   by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   ⟨none, by decide⟩, [], rfl, by decide⟩
def cursorWitnessOptReplay : OptProgramReplay :=
  ⟨cursorWitnessProg, cursorWitnessProg, ⟨[], #[], []⟩, FunctionOptReplay.refl cursorWitnessFunc, [],
   rfl, rfl, rfl, rfl, rfl, rfl, checkPrunedHelpers_of_eq rfl, rfl⟩
def cursorWitnessFuncCert : FuncCert :=
  ⟨cursorWitnessFunc, ⟨((({} : Std.HashMap VReg Loc).insert 0 (.reg .r1)).insert 1 (.reg .r2)).insert 2 (.imm 0),
    #[cursorWitnessBlock], 16, 0, false⟩, [(0, [])], [(0, [])]⟩
def cursorWitnessInsns : Array Insn :=
  #[.label "entrypoint", .alu64Reg .mov .r2 .r10, .alu64Imm .add .r2 (-8), .alu64Imm .mov .r0 0, .exit]
def cursorWitnessMachReplay : MachineReplay :=
  let br : BlockReplay := ⟨cursorWitnessProg, ⟨cursorWitnessInsns, cursorWitnessFuncCert, 0, cursorWitnessBlock, 0,
    Nat.zero_le _, by cbv, by cbv, by cbv⟩, by cbv, by cbv⟩
  ⟨cursorWitnessProg, cursorWitnessInsns,
   ⟨cursorWitnessProg, cursorWitnessInsns, cursorWitnessFunc, cursorWitnessFuncCert, 0, rfl, rfl, rfl,
    by cbv, rfl, by cbv, by cbv, by cbv, by cbv, by cbv, by cbv, [br],
    fun _ hbr => by cases List.mem_singleton.mp hbr
                    exact ⟨rfl, rfl, rfl, rfl⟩,
    fun b hb => by change b ∈ [cursorWitnessBlock] ++ [cursorWitnessBlock] at hb
                   simp only [List.mem_append, or_self, List.mem_singleton] at hb
                   exact ⟨br, List.mem_cons_self .., hb.symm⟩⟩,
   [], by cbv, rfl, rfl, rfl, rfl, rfl, rfl, trivial, by cbv⟩
def cursorWitnessLabels : LabelTableWitness := ⟨cursorWitnessInsns.toList, [], 0, [("entrypoint", 0)], 4, rfl⟩
def cursorWitnessText : TextChunkWitness cursorWitnessLabels.finalLabels 0 0 :=
  ⟨cursorWitnessInsns.toList, 0, 4,
    match encodeSegment [("entrypoint", 0)] 0 0 0 cursorWitnessInsns.toList with
    | .ok (b, _) => b | .error _ => ByteArray.empty, rfl⟩
def cursorWitnessElf : ByteArray :=
  elfHeaderPrefix ByteArray.empty cursorWitnessText.bytes.size ++ cursorWitnessText.bytes ++
    elfSectionSuffix ByteArray.empty cursorWitnessText.bytes.size
private theorem cursorWitness_readback :
    verifyCertifiedElfBytes cursorWitnessElf cursorWitnessText.bytes ByteArray.empty = .ok () := by
  have h : (verifyCertifiedElfBytes cursorWitnessElf cursorWitnessText.bytes ByteArray.empty).isOk = true := by
    decide +kernel
  cases hr : verifyCertifiedElfBytes cursorWitnessElf cursorWitnessText.bytes ByteArray.empty with
  | ok u => cases u
            rfl
  | error _ => exact Bool.noConfusion (hr ▸ h)
def cursorWitnessShaChunk : SHA256Chunk :=
  ⟨Verify.sha256Pad cursorWitnessElf.data.toList, (cursorWitnessElf.data.toList.length + 72) / 64,
    Verify.sha256InitState,
    Verify.sha256CompressBlocks _ (Verify.sha256Pad cursorWitnessElf.data.toList) Verify.sha256InitState,
    sha256Pad_length _, rfl⟩
def cursorWitnessBundle : CursorReplayBundle :=
  ⟨⟨0, 128, 0, []⟩, ⟨#[⟨0, none⟩, ⟨-8, none⟩, ⟨-8, none⟩]⟩, ⟨-56, -96, 40, 112⟩, ⟨[], [], []⟩⟩
/-- Complete kernel-checked `FullCursorReplayCertificate` for `allocOkEntry` (`stackAllocBytes = 16`). -/
def witnessFullCursorCert : FullCursorReplayCertificate :=
  let dig := ByteArray.mk (Verify.sha256StateToBytes cursorWitnessShaChunk.finalState).toArray
  ⟨cursorWitnessLowerReplay, rfl, rfl, cursorWitnessOptReplay, rfl, cursorWitnessMachReplay, rfl,
   cursorWitnessElf, ⟨cursorWitnessLabels, cursorWitnessText, rfl, rfl, rfl, rfl, rfl, rfl⟩,
   cursorWitness_readback, dig, ⟨cursorWitnessShaChunk, rfl, rfl, rfl⟩, cursorWitnessElf.size,
   CertificateSHA256.toHex dig, rfl, rfl, cursorWitnessBundle, by decide +kernel, by decide, by decide,
   ⟨0x200000000, ⟨0x200001000, [(0, ⟨[(0, .inputPtr 0 0)]⟩)], ⟨#[0], ⟨[(0, .inputPtr 0 0)]⟩, .const 0⟩⟩, []⟩,
   by decide, by decide, 0, rfl, rfl, fun _ _ => noSyscalls_preservesRodata (by decide),
   fun x _ _ => noSyscalls_hostContract_priv _ (by decide) x⟩
/-- Non-vacuous master discharge of `fullCursorReplay_to_checkedArtifact` (zero premises). -/
theorem witness_cursor_strict_discharge (progId : Pubkey) :
    StrictCursorDischargeSpec witnessFullCursorCert progId allocOkEntry :=
  fullCursorReplay_to_checkedArtifact witnessFullCursorCert progId allocOkEntry
    (fun x s hi _ rc post hr => cursorWitness_sourceCorr x s hi rc post hr)
private theorem step_star_eq {m ro s₀ s₁ st} (hd : MonoStep m ro s₀ s₁) (h : MonoStepStar m ro s₀ st) :
    st = s₀ ∨ MonoStepStar m ro s₁ st := by
  cases h with
  | refl => exact Or.inl rfl
  | step h1 hr => exact Or.inr (monoStep_deterministic h1 hd ▸ hr)
private theorem witness_cursor_srcObs (x : Input) (hSp : x.initStackSp = sbpfInitStackSp) :
    CursorSourceObligations cursorWitnessBundle cursorWitnessLowerReplay.ctx x := by
  let sp1 : UInt64 := sbpfInitStackSp - sourceAlign8 8
  let e1 := (MonoEnv.empty.bind 0 (.scalar x.ptr)).bind 1 (okVal (.scalar sp1))
  let mc1 : MonoMach := ⟨x.initMem, { x.hostState with stackSp := sp1 }, sp1⟩
  let s0 : MonoState := .running cursorWitnessCode0 (MonoEnv.empty.bind 0 (.scalar x.ptr)) []
    ⟨x.initMem, x.hostState, sbpfInitStackSp⟩
  let s1 : MonoState := .running (.letBind 2 (.ctor 0 [.erased, .erased]) (.ret 2)) e1 [] mc1
  let s2 : MonoState := .running (.ret 2) (e1.bind 2 (.ctor 0 [.erased, .erased])) [] mc1
  let sh : MonoState := .halted ⟨0, x.initMem, { x.hostState with stackSp := sp1 }⟩
  have h01 : MonoStep cursorWitnessMono [] s0 s1 := .letVal rfl
  have h12 : MonoStep cursorWitnessMono [] s1 s2 := .letVal rfl
  have h2h : MonoStep cursorWitnessMono [] s2 sh := .retTop rfl
  have hInit : MonoState.init cursorWitnessMono x = s0 := by
    unfold MonoState.init cursorWitnessMono
    rw [hSp]
    rfl
  have hReach : ∀ st, MonoStepStar cursorWitnessMono [] (MonoState.init cursorWitnessMono x) st →
      st = s0 ∨ st = s1 ∨ st = s2 ∨ st = sh := fun st hst =>
    (step_star_eq h01 (hInit ▸ hst)).imp id fun h => (step_star_eq h12 h).imp id fun h =>
      (step_star_eq h2h h).imp id fun h => by
        cases h with
        | refl => rfl
        | step h4 _ => dsimp only [sh] at h4
                       cases h4
  have hr0 : ReachableAllocNode cursorWitnessLowerReplay.ctx x 0 [] s0 := .init hInit rfl rfl
  have hr1 : ReachableAllocNode cursorWitnessLowerReplay.ctx x 1 [] s1 :=
    .stepLocal hr0 h01 rfl List.mem_cons_self rfl rfl
  refine ⟨fun _ _ _ _ hs => ?_, fun st hst _ _ _ _ hm => ?_, fun st hst => ?_,
    fun _ _ => extraSyscallSafe_nil rfl _ _⟩
  · rcases hReach _ hs with h | h | h | h
    · exact ⟨0, [], h ▸ hr0⟩
    · exact ⟨1, [], h ▸ hr1⟩
    · exact ⟨2, [], h ▸ .stepLocal hr1 h12 rfl List.mem_cons_self rfl rfl⟩
    · exact absurd h (by simp [sh])
  · rcases hReach st hst with rfl | rfl | rfl | rfl
    · obtain ⟨_, _, _, rfl⟩ := MonoState.running.inj hm
      rw [hSp]
      exact (show sbpfInitStackSp.toNat - 40 ≤ sbpfInitStackSp.toNat ∧
        sbpfInitStackSp.toNat ≤ sbpfInitStackSp.toNat ∧ sbpfInitStackSp.toNat % 8 = 0 from by decide)
    all_goals try (obtain ⟨_, _, _, rfl⟩ := MonoState.running.inj hm
                   rw [hSp]
                   exact (show sbpfInitStackSp.toNat - 40 ≤ sp1.toNat ∧
                     sp1.toNat ≤ sbpfInitStackSp.toNat ∧ sp1.toNat % 8 = 0 from by decide))
    exact absurd hm (by simp [sh])
  · refine ⟨fun _ _ _ _ _ _ _ _ _ _ _ hm hC hLk _ => ?_, fun _ _ _ _ _ _ _ _ _ _ _ hm hC _ => ?_⟩
    · rcases hReach st hst with rfl | rfl | rfl | rfl
      · cases ((MonoState.running.inj hm).1.trans hC)
        rw [show loadOps.lookup `LeanSVM.rawStackAlloc = none from by decide] at hLk
        cases hLk
      all_goals try cases ((MonoState.running.inj hm).1.trans hC)
      exact absurd hm (by simp [sh])
    · rcases hReach st hst with rfl | rfl | rfl | rfl
      all_goals try cases ((MonoState.running.inj hm).1.trans hC)
      exact absurd hm (by simp [sh])
/-- Concrete end-to-end `.cursorScratch` execution witness on an Agave-serialized transaction:
    discharges EVERY hypothesis, yields `CheckedCursorRuntimeObligations`, and proves `MachineHalts`. -/
theorem witness_cursor_concrete_tx_halts (progId : Pubkey) :
    let emptyChain : Chain := { accts := fun _ => none }
    let s := serializeTxWithCpiSp emptyChain [] [] ByteArray.empty progId defaultCpiHandler sbpfInitStackSp
    let priv := cursorSpillPriv cursorWitnessBundle.frame cursorWitnessMachReplay sbpfInitStackSp
    let x := Input.ofSvmState ACC_MEM_LO s s.stackSp 0 priv
    let post := { s with stackSp := s.stackSp - sourceAlign8 8 }
    ∃ (a : LoadedArtifact) (z : Output),
      CheckedCursorRuntimeObligations witnessFullCursorCert.toCheckedArtifact allocOkEntry
        (lowerPrivate cursorWitnessBundle.frame) x s ∧
      a.elfBytes = cursorWitnessElf ∧ ArtifactBinding a cursorWitnessInsns ByteArray.empty ∧
      MachineHalts cursorWitnessInsns ByteArray.empty x z ∧ z.retCode = 0 ∧
      observeHost z.finalHost = observeHost post.toMeta ∧
      (∀ addr, ACC_MEM_LO.toNat ≤ addr.toNat → z.finalMem addr = post.mem addr) ∧
      (∀ n, (machineRun cursorWitnessInsns ByteArray.empty n (initState x)).status ≠ .trapped) := by
  intro emptyChain s priv x post
  obtain ⟨art, a, hArtEq, hBytes, _, _, hBind, _, _, hRef⟩ := witness_cursor_strict_discharge progId
  subst hArtEq
  have hPrivAcc : ∀ addr : UInt64, priv addr → addr.toNat < ACC_MEM_LO.toNat := fun addr hP =>
    Nat.lt_trans (frameSpillPrivate_subset_backendPrivate (by decide) (by decide)
      (by decide) (by decide) hP).2 (by decide)
  have hContract := RuntimeInputContract.of_serializeTxWithCpiSp emptyChain [] [] ByteArray.empty
    progId defaultCpiHandler sbpfInitStackSp 0 priv sbpfInitStackSp_geometry
    (by decide) (fun _ hm => nomatch hm) (by decide) hPrivAcc
  obtain ⟨_, _, hCurObs, z, hHalts, hRc, hHost, hMem, hNoTrap, _⟩ :=
    hRef x s post 0 ⟨hContract, rfl, rfl, rodataMirror_empty _ _,
      show (0 : UInt64).toNat + 0 ≤ STACK_MEM_LO.toNat from by decide,
      defaultCpiHandler_respects_private _⟩ (witness_cursor_srcObs (abiObservationInput x) rfl) rfl
  exact ⟨a, z, hCurObs cursorWitness_sourceCorr, hBytes, hBind, hHalts, hRc, hHost, hMem, hNoTrap⟩
end LeanSVM.Compiler.StrictElfDischargeCursor
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.StrictElfDischargeCursor."
