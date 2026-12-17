/-
  LeanSVM.Compiler.StrictElfDischarge (Milestone M15, `#169` / `lean-svm#73`):
  Capstone end-to-end strict ELF discharge composing M3–M14c (`CheckedArtifact`, `MachineReplay`,
  `OptimizeReplay`, `LowerProgramReplay`, `ElfReplay`, `SHA256Trace`, `ExecutionContract`,
  `RuntimeFrameSafety`, `SpillReachability`, `RuntimeHostSafety`, `SourceSimulationGen`)
  into `fullReplay_to_checkedArtifact`. Zero `Lean.Environment`, strictly standard axioms.
-/
import LeanSVM.Compiler.CheckedArtifact
import LeanSVM.Compiler.MachineReplay
import LeanSVM.Compiler.OptimizeReplay
import LeanSVM.Compiler.LowerProgramReplay
import LeanSVM.Compiler.ElfReplay
import LeanSVM.Compiler.ExecutionContract
import LeanSVM.Compiler.RuntimeFrameSafety
import LeanSVM.Compiler.SpillReachability
import LeanSVM.Compiler.RuntimeHostSafety
import LeanSVM.Compiler.SourceSimulationGen
import LeanSVM.Verify.Hygiene

set_option autoImplicit false
namespace LeanSVM.Compiler.StrictElfDischarge

open LeanSVM LeanSVM.SBPF LeanSVM.Verify LeanSVM.Compiler
open LowerObservation LowerSource LowerSemantics EntrypointSemantics LowerProofs
open ProgramRefinement ProgramMachine ProgramEndToEnd ProgramBlockRefinement
open CertifiedElf CertifiedEmission CertifiedAdmissibility CertificateSHA256 CertificateSHA256Chunks
open ExecutionContract RuntimeFrameSafety SpillReachability RuntimeHostSafety LowerSyscallFraming
open LowerProgramReplay LowerFactsReplay OptimizeReplay MachineReplay ElfReplay SourceSimulationGen

/-! ## 1. Algebraic Bridges & Static Host Contract -/

/-- Algebraic bridge from an `ElfReplay` + readback witness to `checkElfImage = true`. -/
theorem checkElfImage_of_replay {insns : Array Insn} {rodata elfBytes : ByteArray}
    (r : ElfReplay insns rodata elfBytes)
    (hReadback : verifyCertifiedElfBytes elfBytes r.textChunk.bytes rodata = .ok ()) :
    checkElfImage elfBytes insns rodata = true := by
  simp only [checkElfImage, assemble_of_replay r, hReadback, emitElf_of_replay r, beq_self_eq_true]

/-- Widening `privateRegion` with `abiObservationInput` preserves `RuntimeInputContract`. -/
theorem runtimeInputContract_abiObservation {x : Input} {s : SvmState}
    (h : RuntimeInputContract x s) : RuntimeInputContract (abiObservationInput x) s :=
  ⟨h.inputRep, h.ptrEq, h.serializedValid, h.stackGeometry, fun addr hPriv => by
    rcases hPriv with hLo | hOld
    · have hGap : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
      omega
    · exact h.observableAccounts addr hOld,
    h.cleanReturnData, h.supportedHostOps, h.cpiBaselineNone, h.callerOrigLensValid⟩

/-- Computable check that a function or program contains no `.syscall` statements. -/
def noSyscallsFunc (f : Func) : Bool :=
  f.blocks.toList.all fun b => b.stmts.toList.all fun | .syscall .. => false | _ => true
def noSyscallsProg (p : Program) : Bool :=
  noSyscallsFunc p.entry && p.helpers.toList.all noSyscallsFunc

private def NoSysLoc (f : Func) : Location → Prop
  | .block _ => True
  | .stmts ss => ∀ s ∈ ss, ∃ b ∈ f.blocks.toList, s ∈ b.stmts.toList

private theorem reach_noSyscalls_inv {p ec hs x f fc d saved loc ir env}
    (hNoSys : noSyscallsProg p = true) (hr : Reach p ec hs x f fc d saved loc ir env) :
    noSyscallsFunc f = true ∧ NoSysLoc f loc := by
  have hParts : noSyscallsFunc p.entry = true ∧
      ∀ hf ∈ p.helpers.toList, noSyscallsFunc hf = true := by
    unfold noSyscallsProg at hNoSys
    simpa only [Bool.and_eq_true, List.all_eq_true] using hNoSys
  induction hr with
  | entry => exact ⟨hParts.1, trivial⟩
  | body _ hb ih => exact ⟨ih.1, fun _ hs => ⟨_, List.mem_of_find?_eq_some hb, hs⟩⟩
  | plain _ _ ih | syscall _ _ ih | resume _ _ _ _ ih =>
    exact ⟨ih.1, fun s hs => ih.2 s (List.mem_cons_of_mem _ hs)⟩
  | callee _ hFind _ _ _ _ => exact ⟨hParts.2 _ (List.mem_of_find?_eq_some hFind), trivial⟩
  | jump _ _ _ _ _ _ ih => exact ⟨ih.1, trivial⟩

/-- Any syscall-free program vacuously discharges M12 `HostSafePriv` for any privacy region. -/
theorem noSyscalls_hostContract_priv {p : Program} {ec : FuncCert} {hs : List FuncCert}
    (priv : Ptr → Prop) (hNoSys : noSyscallsProg p = true) (x : Input) :
    HostSafePriv p ec hs priv x := by
  intro f fc d saved dst sym args ss ir env hr
  obtain ⟨hFunc, hLoc⟩ := reach_noSyscalls_inv hNoSys hr
  obtain ⟨b, hb, hsMem⟩ := hLoc _ (List.mem_cons_self ..)
  cases List.all_eq_true.mp (List.all_eq_true.mp hFunc b hb) (.syscall dst sym args) hsMem

/-- Any syscall-free program vacuously discharges M12 `SyscallArgsSafe` / `HostMemoryContract`. -/
theorem noSyscalls_hostContract {p : Program} {ec : FuncCert} {hs : List FuncCert}
    (hNoSys : noSyscallsProg p = true) (x : Input) :
    HostSafePriv p ec hs backendPrivate x :=
  noSyscalls_hostContract_priv backendPrivate hNoSys x

/-- Explicit M12 `HostMemoryContract` specialization for CPI (`sol_invoke_signed_c`). -/
theorem cpi_syscallArgsSafe_of_contract (priv : Ptr → Prop)
    {a : UInt64 × UInt64 × UInt64 × UInt64 × UInt64}
    {env : Host} {irMem machMem : UInt64 → UInt8}
    (hc : HostMemoryContract priv env a irMem machMem) :
    SyscallArgsSafe priv "sol_invoke_signed_c" a env irMem machMem :=
  hc

/-! ## 2. Bundled `FullReplayCertificate` -/

/-- Per-frame backend spill-private region for direct-ABI replay. -/
abbrev directSpillPriv (p : Program) (fcert : FrameLayoutCert) (mr : MachineReplay)
    (initStackSp : UInt64) : Ptr → Prop :=
  frameSpillPrivate p fcert mr.entryReplay.fc (mr.helperReplays.map (·.fc)) initStackSp

/-- Shared M10 (`FrameSafe`), M11b (`AccessSafe` via `reach_access_disjoint_frameSpills`),
    and M12 (`HostSafe`) discharge into `RuntimeAdmissibility`. -/
theorem runtimeAdmissibility_of_frameSpill {p : Program} {ec : FuncCert} {hs : List FuncCert}
    {fcert : FrameLayoutCert} {scert : SpillProgCert} {entryParam : VReg}
    {x : Input} {s : SvmState}
    (hLay : checkFrameLayout fcert p = true) (hCert : checkCertFrames fcert ec hs = true)
    (hProg : checkSpillProgFrame fcert ec hs (sbpfInitStackSp.toNat : Int) scert p = true)
    (hParams : p.entry.params = #[entryParam])
    (hEnv : scert.entry.summary.calleeEntry = ⟨[(entryParam, .inputPtr 0 0)]⟩)
    (hContract : RuntimeInputContract x s) (hSp : x.initStackSp = sbpfInitStackSp)
    (hPriv : x.privateRegion = frameSpillPrivate p fcert ec hs x.initStackSp)
    (hRodata : RodataMirror x.initMem x.rodataBase p.rodata)
    (hRoBound : x.rodataBase.toNat + p.rodata.size ≤ STACK_MEM_LO.toNat)
    (hCpiPriv : HostRespectsPrivate (frameSpillPrivate p fcert ec hs x.initStackSp)
      x.hostState.cpiHandler x.hostState.cpiReturnDataHandler)
    (hSysRo : SyscallPreservesRodata p x)
    (hHost : HostSafePriv p ec hs (frameSpillPrivate p fcert ec hs x.initStackSp) x) :
    RuntimeAdmissibility p ec hs x := by
  have hL := hLay
  have hC := hCert
  simp only [checkFrameLayout, checkCertFrames, Bool.and_eq_true, decide_eq_true_eq] at hL hC
  have hBounds := sbpfInitStackSp_frame_bounds hL.1.1.2 hL.1.1.1
  have hInitSpill : SpillTransfer.SpillEnvModels (x.initStackSp.toNat : Int) scert.frameLo
      scert.entry.summary.calleeEntry
      (initFuncIRState p.entry [x.ptr] x.initMem x.initStackSp x.rodataBase p.rodata) :=
    hEnv ▸ initEntry_models hParams rfl (hContract.ptrEq ▸ ⟨by decide, by decide⟩)
  obtain ⟨hAccess, hFrame⟩ := reach_access_disjoint_frameSpills hLay hCert
    (hSp ▸ hBounds.1) (hSp ▸ hBounds.2) (hSp ▸ hProg) hPriv
    hInitSpill hRodata hRoBound hSysRo
  exact
    { aligned := hSp ▸ sbpfInitStackSp_geometry.2.2,
      stack_lo := by
        have hLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ x.initStackSp.toNat := hSp ▸ hBounds.1
        have hEF := hC.1
        omega,
      stack_hi := hSp ▸ sbpfInitStackSp_geometry.2.1,
      stack_min := hSp ▸ (show 4096 ≤ sbpfInitStackSp.toNat from by decide),
      account_lo := hContract.ptrEq ▸ Nat.le_refl _,
      account_visible := fun a ha => hPriv ▸ frameSpillPrivate_account_visible hL.1.1.2
        hCert (hSp ▸ hBounds.1) (hSp ▸ hBounds.2) ha,
      rodata := hRodata,
      frame := hFrame,
      access := hAccess,
      host := reach_host_spillFrame_priv hPriv hCpiPriv hHost }

/-- Static/computable replay certificate bundling M7c (`LowerProgramReplay`), M7a (`OptProgramReplay`),
    M6 (`MachineReplay`), M8 (`ElfReplay` + `SHA256Trace`), M10 (`FrameLayoutCert`),
    M11b (`SpillProgCert` + `checkSpillProgFrame`), and M12 (`HostSafePriv`). -/
structure FullReplayCertificate where
  lowerReplay : LowerProgramReplay .direct
  hNoAlloc : LowerABIEndToEnd.certHasStackAlloc lowerReplay.cert = false
  hRegFacts : lowerReplay.regFacts.cert = LowerRegFacts.computeRegFacts lowerReplay.target
  hNarrowFacts : lowerReplay.narrowFacts.cert = [] ∨
    lowerReplay.narrowFacts.cert = LowerNarrowMask.computeNarrowFacts lowerReplay.target
  optReplay : OptProgramReplay
  hOptLink : optReplay.rawProg = lowerReplay.target
  machineReplay : MachineReplay
  hMachLink : machineReplay.prog = optReplay.optProg
  elfBytes : ByteArray
  elfReplay : ElfReplay machineReplay.whole optReplay.optProg.rodata elfBytes
  hReadback : verifyCertifiedElfBytes elfBytes elfReplay.textChunk.bytes
    optReplay.optProg.rodata = .ok ()
  elfSha256 : ByteArray
  shaTrace : SHA256Trace elfBytes elfSha256
  expectedSize : Nat
  expectedSha256Hex : String
  hSize : elfBytes.size = expectedSize
  hHex : CertificateSHA256.toHex elfSha256 = expectedSha256Hex
  frameCert : FrameLayoutCert
  hFrameLayout : checkFrameLayout frameCert optReplay.optProg = true
  hCertFrames : checkCertFrames frameCert machineReplay.entryReplay.fc
    (machineReplay.helperReplays.map (·.fc)) = true
  spillCert : SpillProgCert
  hSpillProgFrame : checkSpillProgFrame frameCert machineReplay.entryReplay.fc
    (machineReplay.helperReplays.map (·.fc)) (sbpfInitStackSp.toNat : Int)
    spillCert optReplay.optProg = true
  entryParam : VReg
  hSpillEntryParams : optReplay.optProg.entry.params = #[entryParam]
  hSpillEntryEnv : spillCert.entry.summary.calleeEntry = ⟨[(entryParam, .inputPtr 0 0)]⟩
  syscallPreservesRodata : ∀ (x : Input) (s : SvmState),
    RuntimeInputContract x s → x.initStackSp = sbpfInitStackSp →
    x.rodataBase.toNat + optReplay.optProg.rodata.size ≤ STACK_MEM_LO.toNat →
    SyscallPreservesRodata optReplay.optProg x
  hostSafe : ∀ (x : Input) (s : SvmState),
    RuntimeInputContract x s → x.initStackSp = sbpfInitStackSp →
    x.privateRegion = directSpillPriv optReplay.optProg frameCert machineReplay x.initStackSp →
    HostRespectsPrivate (directSpillPriv optReplay.optProg frameCert machineReplay x.initStackSp)
      x.hostState.cpiHandler x.hostState.cpiReturnDataHandler →
    HostSafePriv optReplay.optProg machineReplay.entryReplay.fc
      (machineReplay.helperReplays.map (·.fc))
      (directSpillPriv optReplay.optProg frameCert machineReplay x.initStackSp) x

namespace FullReplayCertificate

def toLowerEvidence (c : FullReplayCertificate) : LowerEvidence :=
  ⟨c.lowerReplay.monoProg, c.lowerReplay.rodata, c.lowerReplay.cert, false⟩

def toCompileResult (c : FullReplayCertificate) : CertifiedCompileResult :=
  { entryName := c.optReplay.optProg.entry.name, elfBytes := c.elfBytes,
    insns := c.machineReplay.whole, insnCount := c.elfReplay.textChunk.endPc,
    textBytes := c.elfReplay.textChunk.bytes.size, rodataBytes := c.optReplay.optProg.rodata.size,
    stackBytes := c.machineReplay.entryReplay.fc.alloc.totalStackBytes,
    spillCount := c.machineReplay.entryReplay.fc.alloc.spillCount,
    helperCount := c.machineReplay.helperReplays.length, heapBytes := 0,
    elfSize := c.elfBytes.size, rawIrDump := "", optIrDump := "", asmDump := "",
    rawProg := c.lowerReplay.target, optProg := c.optReplay.optProg, optCert := c.optReplay.cert,
    entryCert := c.machineReplay.entryReplay.fc,
    helperCerts := c.machineReplay.helperReplays.map (·.fc),
    prePeepholeInsns := c.machineReplay.whole, prePeepholeElf := c.elfBytes,
    lowerValid := true, optValid := true, optStepsCount := c.optReplay.cert.entryTrace.length,
    refinementValid := true, lowerEvidence? := some c.toLowerEvidence, translationValid := true }

/-- Environment-independent `CheckedArtifact` (0 `Lean.Environment`, 0 `compileEntrypointCertifiedStrict`). -/
def toCheckedArtifact (c : FullReplayCertificate) :
    CheckedArtifact c.expectedSize c.expectedSha256Hex where
  result := c.toCompileResult
  evidence := c.toLowerEvidence
  elfSha256 := c.elfSha256
  lowerAccepted := c.lowerReplay.direct_validate_abi c.hNoAlloc c.hRegFacts c.hNarrowFacts
  optAccepted := by simpa only [toCompileResult, ← c.hOptLink] using c.optReplay.validate
  machineAccepted := by simpa only [toCompileResult, ← c.hMachLink] using c.machineReplay.validateMachineProgram
  insnsEq := by simpa only [toCompileResult, ← c.hMachLink] using c.machineReplay.hWhole
  imageAccepted := checkElfImage_of_replay c.elfReplay c.hReadback
  sha256_eq := c.shaTrace.sound
  size_eq := c.hSize
  digest_eq := c.hHex

/-- Exact ELF + SHA-256 `ArtifactBinding` from `FullReplayCertificate`. -/
theorem toArtifactBinding (c : FullReplayCertificate) :
    ArtifactBinding ⟨c.elfBytes, c.expectedSha256Hex, c.elfReplay.textChunk.bytes⟩
      c.machineReplay.whole c.optReplay.optProg.rodata :=
  c.elfReplay.artifactBinding c.hReadback c.shaTrace c.hHex

/-- Compose M10 (`FrameSafe`), M11b (`AccessSafe` via `reach_access_disjoint_frameSpills`),
    and M12 (`HostSafe` via `reach_host_spillFrame_priv`) into `RuntimeAdmissibility`. -/
theorem toRuntimeAdmissibility (c : FullReplayCertificate) {x : Input} {s : SvmState}
    (hContract : RuntimeInputContract x s) (hSp : x.initStackSp = sbpfInitStackSp)
    (hPriv : x.privateRegion = directSpillPriv c.optReplay.optProg c.frameCert c.machineReplay
      x.initStackSp)
    (hRodata : RodataMirror x.initMem x.rodataBase c.optReplay.optProg.rodata)
    (hRoBound : x.rodataBase.toNat + c.optReplay.optProg.rodata.size ≤ STACK_MEM_LO.toNat)
    (hCpiPriv : HostRespectsPrivate (directSpillPriv c.optReplay.optProg c.frameCert
      c.machineReplay x.initStackSp) x.hostState.cpiHandler x.hostState.cpiReturnDataHandler) :
    RuntimeAdmissibility c.optReplay.optProg c.machineReplay.entryReplay.fc
      (c.machineReplay.helperReplays.map (·.fc)) x :=
  runtimeAdmissibility_of_frameSpill c.hFrameLayout c.hCertFrames c.hSpillProgFrame
    c.hSpillEntryParams c.hSpillEntryEnv hContract hSp hPriv hRodata hRoBound hCpiPriv
    (c.syscallPreservesRodata x s hContract hSp hRoBound)
    (c.hostSafe x s hContract hSp hPriv hCpiPriv)

end FullReplayCertificate

/-! ## 3. Master Capstone Theorem (`fullReplay_to_checkedArtifact`) -/

/-- End-to-end specification discharged by `fullReplay_to_checkedArtifact`. -/
def StrictDischargeSpec (c : FullReplayCertificate) (progId : Pubkey) (dispatch : Entrypoint) :
    Prop :=
  ∃ (art : CheckedArtifact c.expectedSize c.expectedSha256Hex) (a : LoadedArtifact),
    art = c.toCheckedArtifact ∧ a.elfBytes = c.elfBytes ∧ a.elfBytes.size = c.expectedSize ∧
    a.sha256Hex = c.expectedSha256Hex ∧
    ArtifactBinding a c.machineReplay.whole c.optReplay.optProg.rodata ∧
    SourceCorrespondenceOn RuntimeInputContract dispatch
      c.lowerReplay.monoProg c.lowerReplay.rodata ∧
    TransactionRefinement progId dispatch c.lowerReplay.monoProg c.lowerReplay.rodata ∧
    ∀ (x : Input) (s post : SvmState) (rc : UInt64),
      RuntimeInputContract x s → x.initStackSp = sbpfInitStackSp →
      x.privateRegion = directSpillPriv c.optReplay.optProg c.frameCert c.machineReplay
        x.initStackSp →
      RodataMirror x.initMem x.rodataBase c.optReplay.optProg.rodata →
      x.rodataBase.toNat + c.optReplay.optProg.rodata.size ≤ STACK_MEM_LO.toNat →
      HostRespectsPrivate (directSpillPriv c.optReplay.optProg c.frameCert c.machineReplay
        x.initStackSp) x.hostState.cpiHandler x.hostState.cpiReturnDataHandler →
      CertifiedEndToEnd.LowerEvidence.RefinementConditions
        c.toLowerEvidence c.lowerReplay.target (abiObservationInput x) →
      SolanaM.runEntry (dispatch x.ptr) s = (rc, post) →
      RuntimeAdmissibility c.optReplay.optProg c.machineReplay.entryReplay.fc
        (c.machineReplay.helperReplays.map (·.fc)) x ∧
      ∃ z, MachineHalts c.machineReplay.whole c.optReplay.optProg.rodata x z ∧
        z.retCode = rc ∧ z.finalHost = post.toMeta ∧
        (∀ addr, ACC_MEM_LO.toNat ≤ addr.toNat → z.finalMem addr = post.mem addr) ∧
        (∀ n, (machineRun c.machineReplay.whole c.optReplay.optProg.rodata n (initState x)).status ≠
          .trapped) ∧
        (∀ other, MachineHalts c.machineReplay.whole c.optReplay.optProg.rodata x other →
          other = z)

/-- **MASTER CAPSTONE THEOREM (`fullReplay_to_checkedArtifact`)**:
    Composes `FullReplayCertificate` + `SourceCorrespondenceOn RuntimeInputContract` (from
    `svm_source_sim`) into `CheckedArtifact`, `ArtifactBinding`, `RuntimeAdmissibility`
    (`FrameSafe` + `AccessSafe` + `HostSafe`), `TransactionRefinement`, and `MachineHalts`. -/
theorem fullReplay_to_checkedArtifact (c : FullReplayCertificate)
    (progId : Pubkey) (dispatch : Entrypoint)
    (hSource : SourceCorrespondenceOn RuntimeInputContract dispatch
      c.lowerReplay.monoProg c.lowerReplay.rodata) :
    StrictDischargeSpec c progId dispatch := by
  refine ⟨c.toCheckedArtifact, ⟨c.elfBytes, c.expectedSha256Hex, c.elfReplay.textChunk.bytes⟩,
    rfl, rfl, c.hSize, rfl, c.toArtifactBinding, hSource,
    transactionRefinement_of_sourceCorrespondenceOn hSource, ?_⟩
  intro x s post rc hContract hSp hPriv hRodata hRoBound hCpiPriv hLower hr
  have ha := c.toRuntimeAdmissibility hContract hSp hPriv hRodata hRoBound hCpiPriv
  refine ⟨ha, ?_⟩
  let xa := abiObservationInput x
  have hContractAbi := runtimeInputContract_abiObservation hContract
  obtain ⟨y, hy, hrep⟩ := hSource xa s hContractAbi.inputRep hContractAbi rc post hr
  obtain ⟨priv, hl, hprivate⟩ : ∃ priv : Input → Ptr → Prop,
      LowerScratchObs.LowerRefinesOutsideAt priv c.lowerReplay.monoProg c.lowerReplay.rodata
        c.lowerReplay.target xa ∧ (∀ addr, priv xa addr → xa.privateRegion addr) := by
    rcases hLower with hlegacy | ⟨_, priv, hscratch, haccess, hprivate⟩
    · exact ⟨LowerScratchObs.EmptyPrivate,
        LowerScratchObs.lowerRefines_weaken
          (LowerEndToEnd.validateLowerProgram_sound _ _ _ _ hlegacy) _ xa, fun _ h => False.elim h⟩
    · exact ⟨priv, c.lowerReplay.direct_sound_checked priv xa hscratch haccess, hprivate⟩
  have hsep : ∀ addr, ¬ xa.privateRegion addr →
      ¬ LowerScratchObs.CombinedPrivate priv (fun _ => x.privateRegion) xa addr := fun _ hv hp =>
    hp.elim (fun h => hv (hprivate _ h)) (fun h => hv (Or.inr h))
  obtain ⟨z, hz, hobs, _, _⟩ := LowerScratchObs.compose_validated_lower_and_machine_obs
    (visible := fun _ addr => ¬ xa.privateRegion addr) hsep hl
    (c.hOptLink ▸ c.optReplay.validate) (c.hMachLink ▸ c.machineReplay.validateMachineProgram)
    (machineAdmissible_of_runtime ha) hy
  have hInsns : c.machineReplay.whole = certifiedInsns c.optReplay.optProg
      c.machineReplay.entryReplay.fc (c.machineReplay.helperReplays.map (·.fc)) :=
    c.hMachLink ▸ c.machineReplay.hWhole
  have hz' : MachineHalts c.machineReplay.whole c.optReplay.optProg.rodata x z := by rwa [hInsns]
  have hout := hrep.transport ⟨hobs.1, hobs.2.1, fun addr hv => hobs.2.2 addr (hsep addr hv)⟩
  exact ⟨z, hz', hout.1, hout.2.1,
    fun addr had => hout.mem_eq addr (abiObservationInput_account_visible ha addr had),
    machineHalts_fault_free hz', fun other ho => machineHalts_deterministic _ _ _ _ _ ho hz'⟩

/-! ## 4. Concrete Non-Vacuous End-to-End Witness (Zero Uninstantiated Premises) -/

def witnessMono : MonoProgram :=
  ⟨`entry, [⟨`entry, [0], .letBind 1 (.ctor 0 [.erased, .erased]) (.ret 1)⟩]⟩
/-- 1-line automated source correspondence via `svm_source_sim`. -/
theorem witness_sourceSim :
    SourceCorrespondenceOn RuntimeInputContract constOkEntry witnessMono [] := by svm_source_sim

def witnessBlock : Block := { id := 0, params := #[], stmts := #[.constImm 1 0], term := .ret 1 }
def witnessFunc : Func :=
  { name := "entry", labelPrefix := "entry", isEntry := true, params := #[0],
    nextVReg := 2, stackAllocBytes := 0, blocks := #[witnessBlock] }
def witnessProg : Program := { entry := witnessFunc, helpers := #[], rodata := ByteArray.empty }
def witnessLowerCert : LowerCertificate.LowerCert :=
  ⟨#[⟨0, .letBind 1 (.ctor 0 [.erased, .erased]) (.ret 1), ⟨none, 0, 0⟩, [(0, .reg 0)], [],
      some 0, .layout, [1], .direct none⟩,
     ⟨1, .ret 1, ⟨none, 0, 0⟩, [(1, .ctorTag 0 [.erased, .erased])], [],
      some 0, .ret, [], .direct none⟩], 0, #[]⟩
def witnessLowerReplay : LowerProgramReplay .direct :=
  { monoProg := witnessMono, rodata := [], target := witnessProg, cert := witnessLowerCert,
    regFacts := CheckedRegFacts.ofParts witnessProg (LowerRegFacts.computeRegFacts witnessProg)
      (by decide) (by decide) [] rfl,
    narrowFacts := CheckedNarrowFacts.ofParts witnessProg
      (LowerNarrowMask.computeNarrowFacts witnessProg) (by decide) (by decide) [] rfl,
    hMono := by decide, hCFG := by decide, hCertProg := by decide, hRodata := by decide,
    hKinds := by decide, hRoot := by decide, hLinks := by decide,
    entryReplay := ⟨none, by decide⟩, helperReplays := [], hEntryLabel := rfl, hCoverage := by decide }
def witnessOptReplay : OptProgramReplay :=
  { rawProg := witnessProg, optProg := witnessProg,
    cert := { entryTrace := [], optHelpers := #[], helperTraces := [] },
    entryReplay := FunctionOptReplay.refl witnessFunc, helperReplays := [],
    hEntryRaw := rfl, hEntryOpt := rfl, hEntryTrace := rfl, hHelpersRaw := rfl,
    hHelpersOpt := rfl, hHelperTraces := rfl, hPruned := checkPrunedHelpers_of_eq rfl, hRodata := rfl }
def witnessFuncCert : FuncCert :=
  { func := witnessFunc, inCert := [(0, [])], outCert := [(0, [])],
    alloc := { locs := (({} : Std.HashMap VReg Loc).insert 0 (.reg .r1)).insert 1 (.imm 0),
               orderedBlocks := #[witnessBlock], totalStackBytes := 0,
               spillCount := 0, usesScratch := false } }
def witnessInsns : Array Insn := #[.label "entrypoint", .alu64Imm .mov .r0 0, .exit]
private def witnessBlockReplay : BlockReplay :=
  ⟨witnessProg, ⟨witnessInsns, witnessFuncCert, 0, witnessBlock, 0, Nat.zero_le _, by cbv, by cbv, by cbv⟩,
    by cbv, by cbv⟩
def witnessMachReplay : MachineReplay :=
  { prog := witnessProg, whole := witnessInsns, helperReplays := [],
    hProgramCFG := by cbv, hEntryIsEntry := rfl, hEntryProg := rfl, hEntryWhole := rfl,
    hEntryFunc := rfl, hEntryOffset := rfl, hHelpersFunc := rfl, hHelpersChain := trivial,
    hWhole := by cbv,
    entryReplay :=
      { prog := witnessProg, whole := witnessInsns, func := witnessFunc, fc := witnessFuncCert,
        offset := 0, hName := rfl, hLabelPrefix := rfl, hParamsEq := rfl,
        hBlocksEquiv := by cbv, hStack := rfl, hRefinement := by cbv, hEmission := by cbv,
        hPrologue := by cbv, hParameters := by cbv, hPlaced := by cbv, hLabels := by cbv,
        blockReplays := [witnessBlockReplay],
        hBlocksWellFormed := fun _ hbr => by
          cases List.mem_singleton.mp hbr
          exact ⟨rfl, rfl, rfl, rfl⟩,
        hBlocksCover := fun b hb => by
          change b ∈ [witnessBlock] ++ [witnessBlock] at hb
          simp only [List.mem_append, or_self, List.mem_singleton] at hb
          exact ⟨witnessBlockReplay, List.mem_cons_self .., hb.symm⟩ } }
def witnessLabels : LabelTableWitness := ⟨witnessInsns.toList, [], 0, [("entrypoint", 0)], 2, rfl⟩
private def witnessEncBytes : ByteArray :=
  match encodeSegment [("entrypoint", 0)] 0 0 0 witnessInsns.toList with
  | .ok (b, _) => b | .error _ => ByteArray.empty
def witnessText : TextChunkWitness witnessLabels.finalLabels 0 0 :=
  ⟨witnessInsns.toList, 0, 2, witnessEncBytes, rfl⟩
def witnessElf : ByteArray :=
  elfHeaderPrefix ByteArray.empty witnessText.bytes.size ++ witnessText.bytes ++
    elfSectionSuffix ByteArray.empty witnessText.bytes.size
private theorem witness_readback :
    verifyCertifiedElfBytes witnessElf witnessText.bytes ByteArray.empty = .ok () := by
  have h : (verifyCertifiedElfBytes witnessElf witnessText.bytes ByteArray.empty).isOk = true := by
    decide +kernel
  cases hr : verifyCertifiedElfBytes witnessElf witnessText.bytes ByteArray.empty with
  | ok u => cases u
            rfl
  | error _ => rw [hr] at h
               cases h
def witnessShaChunk : SHA256Chunk :=
  ⟨Verify.sha256Pad witnessElf.data.toList, (witnessElf.data.toList.length + 72) / 64,
    Verify.sha256InitState,
    Verify.sha256CompressBlocks _ (Verify.sha256Pad witnessElf.data.toList) Verify.sha256InitState,
    sha256Pad_length _, rfl⟩
def witnessShaDigest : ByteArray :=
  ByteArray.mk (Verify.sha256StateToBytes witnessShaChunk.finalState).toArray

/-- Complete kernel-checked `FullReplayCertificate` for `constOkEntry`. -/
def witnessFullCert : FullReplayCertificate :=
  { lowerReplay := witnessLowerReplay, hNoAlloc := by decide,
    hRegFacts := rfl, hNarrowFacts := Or.inr rfl, optReplay := witnessOptReplay, hOptLink := rfl,
    machineReplay := witnessMachReplay, hMachLink := rfl, elfBytes := witnessElf,
    elfReplay := ⟨witnessLabels, witnessText, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    hReadback := witness_readback, elfSha256 := witnessShaDigest,
    shaTrace := ⟨witnessShaChunk, rfl, rfl, rfl⟩, expectedSize := witnessElf.size,
    expectedSha256Hex := CertificateSHA256.toHex witnessShaDigest, hSize := rfl, hHex := rfl,
    frameCert := { maxDepth := 0, maxFrameBytes := 64, entryRank := 0, helperRanks := [] },
    hFrameLayout := by decide, hCertFrames := by decide,
    spillCert := ⟨0x200000000,
      ⟨[(0, ⟨[(0, .inputPtr 0 0)]⟩)], ⟨#[0], ⟨[(0, .inputPtr 0 0)]⟩, .const 0, []⟩, []⟩, []⟩,
    hSpillProgFrame := by decide,
    entryParam := 0, hSpillEntryParams := rfl, hSpillEntryEnv := rfl,
    syscallPreservesRodata := fun _ _ _ _ _ => noSyscalls_preservesRodata (by decide),
    hostSafe := fun x _ _ _ _ _ => noSyscalls_hostContract_priv _ (by decide) x }

/-- Non-vacuous master discharge of `fullReplay_to_checkedArtifact` (zero uninstantiated premises). -/
theorem witness_strict_discharge (progId : Pubkey) :
    StrictDischargeSpec witnessFullCert progId constOkEntry :=
  fullReplay_to_checkedArtifact witnessFullCert progId constOkEntry witness_sourceSim

/-- Concrete end-to-end execution witness on an Agave-serialized transaction: discharges EVERY
    hypothesis and proves the emitted sBPF ELF halts with return code `0`, exact host state,
    exact account bytes, and fault freedom. -/
theorem witness_concrete_tx_halts (progId : Pubkey) :
    let emptyChain : Chain := { accts := fun _ => none }
    let s := serializeTxWithCpiSp emptyChain [] [] ByteArray.empty progId defaultCpiHandler
      sbpfInitStackSp
    let priv := directSpillPriv witnessFullCert.optReplay.optProg witnessFullCert.frameCert
      witnessFullCert.machineReplay sbpfInitStackSp
    let x := Input.ofSvmState ACC_MEM_LO s s.stackSp 0 priv
    ∃ (a : LoadedArtifact) (z : Output),
      a.elfBytes = witnessElf ∧ ArtifactBinding a witnessInsns ByteArray.empty ∧
      MachineHalts witnessInsns ByteArray.empty x z ∧ z.retCode = 0 ∧ z.finalHost = s.toMeta ∧
      (∀ addr, ACC_MEM_LO.toNat ≤ addr.toNat → z.finalMem addr = s.mem addr) ∧
      (∀ n, (machineRun witnessInsns ByteArray.empty n (initState x)).status ≠ .trapped) := by
  intro emptyChain s priv x
  obtain ⟨_, a, _, hBytes, _, _, hBind, _, _, hRef⟩ := witness_strict_discharge progId
  have hPrivAcc : ∀ addr : UInt64, priv addr → addr.toNat < ACC_MEM_LO.toNat := fun addr hP =>
    Nat.lt_trans (frameSpillPrivate_subset_backendPrivate (p := witnessProg) (by decide) (by decide)
      (by decide) (by decide) hP).2 (by decide)
  have hContract := RuntimeInputContract.of_serializeTxWithCpiSp emptyChain [] [] ByteArray.empty
    progId defaultCpiHandler sbpfInitStackSp 0 priv sbpfInitStackSp_geometry
    (by decide) (fun _ hm => nomatch hm) (by decide) hPrivAcc
  obtain ⟨_, z, hHalts, hRc, hHost, hMem, hNoTrap, _⟩ :=
    hRef x s s 0 hContract rfl rfl (rodataMirror_empty _ _)
      (show (0 : UInt64).toNat + 0 ≤ STACK_MEM_LO.toNat from by decide)
      (defaultCpiHandler_respects_private _) (Or.inl (by decide)) rfl
  exact ⟨a, z, hBytes, hBind, hHalts, hRc, hHost, hMem, hNoTrap⟩

/-! ## 5. Non-Vacuity Witnesses for `#110` Fixes #1 and #4 -/

/-- Fix #1 non-vacuity witness: a program with a genuine backend spill slot (`spillCount = 1`,
    non-empty `frameSpillPrivate`) and a reachable `sol_invoke_signed_c` satisfies
    `RuntimeInputContract`-guarded `HostSafePriv` across arbitrary serialized inputs and
    any private-respecting `(cpiHandler, cpiReturnDataHandler)` pair. -/
def cpiHostWitnessBlock : Block :=
  { id := 0, params := #[],
    stmts := #[
      .storeStackImm .b8 (-40) 0,
      .storeStackImm .b8 (-32) 0,
      .storeStackImm .b8 (-24) 0,
      .storeStackImm .b8 (-16) 0,
      .storeStackImm .b8 (-8) 0,
      .stackAddr 3 (-40),
      .constImm 1 0,
      .syscall (some 2) "sol_invoke_signed_c" #[3, 1, 1, 1, 1] ],
    term := .ret 2 }
def cpiHostWitnessFunc : Func :=
  { name := "entry", labelPrefix := "entry", isEntry := true, params := #[0],
    nextVReg := 4, stackAllocBytes := 40, blocks := #[cpiHostWitnessBlock] }
def cpiHostWitnessProg : Program :=
  { entry := cpiHostWitnessFunc, helpers := #[], rodata := ByteArray.empty }
def cpiHostWitnessFrameCert : FrameLayoutCert :=
  { maxDepth := 0, maxFrameBytes := 64, entryRank := 0, helperRanks := [] }
def cpiHostWitnessFuncCert : FuncCert :=
  { func := cpiHostWitnessFunc, inCert := [(0, [])], outCert := [(0, [])],
    alloc := { locs := {}, orderedBlocks := #[cpiHostWitnessBlock],
               totalStackBytes := 48, spillCount := 1, usesScratch := false } }

private theorem singleBlockSpill_bounds {p : Program} {fcert : FrameLayoutCert} {fc : FuncCert}
    (hDepth : fcert.maxDepth = 0) (hTot : fcTotal fc ≤ 4096)
    {a : Ptr} (ha : frameSpillPrivate p fcert fc [] sbpfInitStackSp a) :
    sbpfInitStackSp.toNat - fcTotal fc ≤ a.toNat ∧ a.toNat < sbpfInitStackSp.toNat - fcBase fc := by
  obtain ⟨d, hc, u, ⟨hd, hu, hMem⟩, hSpill⟩ := ha
  have hD0 : d = 0 := Nat.eq_zero_of_le_zero (hDepth ▸ hd)
  subst hD0
  simp only [reachNodesAtDepth, List.mem_singleton] at hu
  subst hu
  simp only [nodeCerts, List.mem_singleton] at hMem
  subst hMem
  have hSp0 : sbpfInitStackSp + 4096 * UInt64.ofNat 0 = sbpfInitStackSp := rfl
  rw [hSp0] at hSpill
  obtain ⟨off, k, hLo, hHi, hk, rfl⟩ := hSpill
  have hSp : sbpfInitStackSp.toNat = 0x200001000 := by decide
  have hSE : (Proofs.signExt16 off).toNat = 2 ^ 64 - (-off.toInt).toNat := by
    unfold Proofs.signExt16
    have hMod : (Int64.ofInt off.toInt).toUInt64.toNat = (off.toInt % (2 ^ 64 : Int)).toNat := rfl
    rw [hMod, show off.toInt % (2 ^ 64 : Int) = off.toInt + 2 ^ 64 from by
      rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]]
    omega
  have hMid : (sbpfInitStackSp + Proofs.signExt16 off).toNat =
      sbpfInitStackSp.toNat - (-off.toInt).toNat := by
    rw [UInt64.toNat_add, hSE]
    change (sbpfInitStackSp.toNat + (2 ^ 64 - (-off.toInt).toNat)) % 2 ^ 64 = _
    rw [show sbpfInitStackSp.toNat + (2 ^ 64 - (-off.toInt).toNat) =
      (sbpfInitStackSp.toNat - (-off.toInt).toNat) + 2 ^ 64 from by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hkM : (UInt64.ofNat k).toNat = k := by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  rw [UInt64.toNat_add, hMid, hkM, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Non-vacuity check: `cpiHostWitnessFuncCert` has `spillCount = 1` and a genuinely non-empty
    spill-private region (`sbpfInitStackSp - 48 ∈ frameSpillPrivate ...`). -/
theorem cpiHostWitness_priv_nonempty :
    cpiHostWitnessFuncCert.alloc.spillCount = 1 ∧
    ∃ a, frameSpillPrivate cpiHostWitnessProg cpiHostWitnessFrameCert cpiHostWitnessFuncCert []
      sbpfInitStackSp a :=
  ⟨rfl, sbpfInitStackSp - 48, 0, cpiHostWitnessFuncCert, 0,
    ⟨Nat.le_refl _, List.mem_cons_self .., List.mem_cons_self ..⟩,
    (-48 : Int16), 0, by decide, by decide, by decide, by decide⟩

/-- Concrete serialized zero-account transaction DOES reach `sol_invoke_signed_c` in `cpiHostWitnessProg`. -/
theorem cpiHostWitness_reachable (progId : Pubkey) :
    let emptyChain : Chain := { accts := fun _ => none }
    let s := serializeTxWithCpiSp emptyChain [] [] ByteArray.empty progId defaultCpiHandler
      sbpfInitStackSp
    let x := Input.ofSvmState ACC_MEM_LO s s.stackSp 0
      (frameSpillPrivate cpiHostWitnessProg cpiHostWitnessFrameCert cpiHostWitnessFuncCert []
        s.stackSp)
    ∃ ir env, Reach cpiHostWitnessProg cpiHostWitnessFuncCert [] x cpiHostWitnessFunc
      cpiHostWitnessFuncCert 0 []
      (.stmts [.syscall (some 2) "sol_invoke_signed_c" #[3, 1, 1, 1, 1]]) ir env := by
  intro emptyChain s x
  have hb0 : Reach cpiHostWitnessProg cpiHostWitnessFuncCert [] x cpiHostWitnessFunc
      cpiHostWitnessFuncCert 0 [] (.block 0)
      (initFuncIRState cpiHostWitnessProg.entry [x.ptr] x.initMem x.initStackSp
        x.rodataBase cpiHostWitnessProg.rodata) x.hostState := .entry
  have bs0 := Reach.body (b := cpiHostWitnessBlock) hb0 rfl
  have bs1 := Reach.plain bs0 rfl
  have bs2 := Reach.plain bs1 rfl
  have bs3 := Reach.plain bs2 rfl
  have bs4 := Reach.plain bs3 rfl
  have bs5 := Reach.plain bs4 rfl
  have bs6 := Reach.plain bs5 rfl
  exact ⟨_, _, Reach.plain bs6 rfl⟩

private theorem storeBytes_b8_zero_in (mem : Memory) (p : Ptr) (k : Nat) (hk : k < 8) :
    Proofs.storeBytes mem p .b8 0 (p + UInt64.ofNat k) = 0 := by
  simp only [Proofs.storeBytes, Proofs.writeByte, show (0 : UInt64).toUInt8 = 0 from rfl,
    show ((0 : UInt64) >>> 8).toUInt8 = 0 from rfl, show ((0 : UInt64) >>> 16).toUInt8 = 0 from rfl,
    show ((0 : UInt64) >>> 24).toUInt8 = 0 from rfl, show ((0 : UInt64) >>> 32).toUInt8 = 0 from rfl,
    show ((0 : UInt64) >>> 40).toUInt8 = 0 from rfl, show ((0 : UInt64) >>> 48).toUInt8 = 0 from rfl,
    show ((0 : UInt64) >>> 56).toUInt8 = 0 from rfl]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp

private theorem storeZero8_step {m0 mem : Memory} {k : Nat} (hk : k < 5)
    (hAcc : ∀ addr : Ptr, ACC_MEM_LO.toNat ≤ addr.toNat → mem addr = m0 addr)
    (hZeros : ∀ off < 8 * k, mem (sbpfInitStackSp - 40 + UInt64.ofNat off) = 0)
    {off16 : Int16}
    (hOff : sbpfInitStackSp + Proofs.signExt16 off16 = sbpfInitStackSp - 40 + UInt64.ofNat (8 * k)) :
    let mem' := Proofs.storeBytes mem (sbpfInitStackSp + Proofs.signExt16 off16) .b8 0
    (∀ addr : Ptr, ACC_MEM_LO.toNat ≤ addr.toNat → mem' addr = m0 addr) ∧
    (∀ off < 8 * (k + 1), mem' (sbpfInitStackSp - 40 + UInt64.ofNat off) = 0) := by
  have hSp : sbpfInitStackSp.toNat = 0x200001000 := by decide
  have hBase : (sbpfInitStackSp - 40).toNat = 0x200001000 - 40 := by decide
  have hAL : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hOf : ∀ n : Nat, (UInt64.ofNat n).toNat = n % 2 ^ 64 := fun _ => rfl
  have hk5 : k ≤ 4 := Nat.le_of_lt_succ hk
  have hkM : (8 * k) % 2 ^ 64 = 8 * k := Nat.mod_eq_of_lt (by omega)
  have hAddK : (sbpfInitStackSp - 40 + UInt64.ofNat (8 * k)).toNat =
      (sbpfInitStackSp - 40).toNat + 8 * k := by
    rw [UInt64.toNat_add, hOf, hkM]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨fun addr hA => ?_, fun off hoff => ?_⟩
  · rw [storeBytes_eq_outside _ _ .b8 0 addr fun j hj heq => by
      have hj8 : j < 8 := hj
      have hjM : j % 2 ^ 64 = j := Nat.mod_eq_of_lt (by omega)
      rw [hOff] at heq
      have hB := congrArg UInt64.toNat heq
      rw [UInt64.toNat_add, hAddK, hOf, hjM, Nat.mod_eq_of_lt (by omega)] at hB
      omega]
    exact hAcc addr hA
  · by_cases hOld : off < 8 * k
    · rw [storeBytes_eq_outside _ _ .b8 0 _ fun j hj heq => by
        have hj8 : j < 8 := hj
        have hjM : j % 2 ^ 64 = j := Nat.mod_eq_of_lt (by omega)
        have hoM : off % 2 ^ 64 = off := Nat.mod_eq_of_lt (by omega)
        rw [hOff] at heq
        have hB := congrArg UInt64.toNat heq
        rw [UInt64.toNat_add, UInt64.toNat_add, hAddK, hOf, hOf, hoM, hjM,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hB
        omega]
      exact hZeros off hOld
    · have hj : off - 8 * k < 8 := by omega
      have hPt : sbpfInitStackSp - 40 + UInt64.ofNat off =
          sbpfInitStackSp + Proofs.signExt16 off16 + UInt64.ofNat (off - 8 * k) := by
        rw [hOff]
        apply UInt64.toNat_inj.mp
        have hoM : off % 2 ^ 64 = off := Nat.mod_eq_of_lt (by omega)
        have hdM : (off - 8 * k) % 2 ^ 64 = off - 8 * k := Nat.mod_eq_of_lt (by omega)
        rw [UInt64.toNat_add, UInt64.toNat_add, hAddK, hOf, hOf, hoM, hdM]
        omega
      rw [hPt]
      exact storeBytes_b8_zero_in mem (sbpfInitStackSp + Proofs.signExt16 off16) (off - 8 * k) hj

private def CpiWitnessInv (x : Input) (ir : IRState) (env : Host) : Location → Prop
  | .block _ =>
      ir.stackPtr = sbpfInitStackSp ∧ env = x.hostState ∧
      ∀ addr : Ptr, ACC_MEM_LO.toNat ≤ addr.toNat → ir.mem addr = x.initMem addr
  | .stmts [] => True
  | .stmts ss =>
      ir.stackPtr = sbpfInitStackSp ∧
      (∀ addr : Ptr, ACC_MEM_LO.toNat ≤ addr.toNat → ir.mem addr = x.initMem addr) ∧
      ((ss = cpiHostWitnessBlock.stmts.toList ∧ env = x.hostState) ∨
       (ss = cpiHostWitnessBlock.stmts.toList.drop 1 ∧ env = x.hostState ∧
         ∀ off < 8, ir.mem (sbpfInitStackSp - 40 + UInt64.ofNat off) = 0) ∨
       (ss = cpiHostWitnessBlock.stmts.toList.drop 2 ∧ env = x.hostState ∧
         ∀ off < 16, ir.mem (sbpfInitStackSp - 40 + UInt64.ofNat off) = 0) ∨
       (ss = cpiHostWitnessBlock.stmts.toList.drop 3 ∧ env = x.hostState ∧
         ∀ off < 24, ir.mem (sbpfInitStackSp - 40 + UInt64.ofNat off) = 0) ∨
       (ss = cpiHostWitnessBlock.stmts.toList.drop 4 ∧ env = x.hostState ∧
         ∀ off < 32, ir.mem (sbpfInitStackSp - 40 + UInt64.ofNat off) = 0) ∨
       (ss = cpiHostWitnessBlock.stmts.toList.drop 5 ∧ env = x.hostState ∧
         ∀ off < 40, ir.mem (sbpfInitStackSp - 40 + UInt64.ofNat off) = 0) ∨
       (ss = cpiHostWitnessBlock.stmts.toList.drop 6 ∧ env = x.hostState ∧ ir.vregs 3 = sbpfInitStackSp - 40 ∧
         ∀ off < 40, ir.mem (sbpfInitStackSp - 40 + UInt64.ofNat off) = 0) ∨
       (ss = cpiHostWitnessBlock.stmts.toList.drop 7 ∧ env = x.hostState ∧ ir.vregs 3 = sbpfInitStackSp - 40 ∧
         ir.vregs 1 = 0 ∧ ∀ off < 40, ir.mem (sbpfInitStackSp - 40 + UInt64.ofNat off) = 0))

private theorem cpiHostWitness_reach {x : Input} (hSp : x.initStackSp = sbpfInitStackSp)
    {f fc d saved loc ir env}
    (hr : Reach cpiHostWitnessProg cpiHostWitnessFuncCert [] x f fc d saved loc ir env) :
    f = cpiHostWitnessFunc ∧ CpiWitnessInv x ir env loc := by
  induction hr with
  | entry => exact ⟨rfl, hSp, rfl, fun _ _ => rfl⟩
  | callee _ hh _ _ _ ih | resume _ hh _ _ ih =>
    rcases ih with ⟨rfl, _⟩
    simp [cpiHostWitnessProg, findHelper?] at hh
  | body _ hb ih =>
    rcases ih with ⟨rfl, hI⟩
    have hbMem := List.mem_of_find?_eq_some hb
    simp only [cpiHostWitnessFunc, List.mem_singleton] at hbMem
    subst hbMem
    exact ⟨rfl, hI.1, hI.2.2, Or.inl ⟨rfl, hI.2.1⟩⟩
  | plain _ hStep ih =>
    rcases ih with ⟨rfl, hIRsp, hAcc, hCase⟩
    rcases hCase with ⟨hEq, hEnv⟩ | ⟨hEq, hEnv, hZ⟩ | ⟨hEq, hEnv, hZ⟩ | ⟨hEq, hEnv, hZ⟩ |
        ⟨hEq, hEnv, hZ⟩ | ⟨hEq, hEnv, hZ⟩ | ⟨hEq, hEnv, hV3, hZ⟩ | ⟨hEq, hEnv, hV3, hV1, hZ⟩
    · injection hEq with hS hR
      subst hS hR
      have hSt := storeZero8_step (k := 0) (off16 := -40) (by decide) hAcc
        (fun _ ho => absurd ho (Nat.not_lt_zero _)) (by decide)
      dsimp only [evalIRStmt, Proofs.signExt32] at hStep
      rw [hIRsp] at hStep
      cases hStep
      exact ⟨rfl, hIRsp, hSt.1, Or.inr (Or.inl ⟨rfl, hEnv, hSt.2⟩)⟩
    · injection hEq with hS hR
      subst hS hR
      have hSt := storeZero8_step (k := 1) (off16 := -32) (by decide) hAcc hZ (by decide)
      dsimp only [evalIRStmt, Proofs.signExt32] at hStep
      rw [hIRsp] at hStep
      cases hStep
      exact ⟨rfl, hIRsp, hSt.1, Or.inr (Or.inr (Or.inl ⟨rfl, hEnv, hSt.2⟩))⟩
    · injection hEq with hS hR
      subst hS hR
      have hSt := storeZero8_step (k := 2) (off16 := -24) (by decide) hAcc hZ (by decide)
      dsimp only [evalIRStmt, Proofs.signExt32] at hStep
      rw [hIRsp] at hStep
      cases hStep
      exact ⟨rfl, hIRsp, hSt.1, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hEnv, hSt.2⟩)))⟩
    · injection hEq with hS hR
      subst hS hR
      have hSt := storeZero8_step (k := 3) (off16 := -16) (by decide) hAcc hZ (by decide)
      dsimp only [evalIRStmt, Proofs.signExt32] at hStep
      rw [hIRsp] at hStep
      cases hStep
      exact ⟨rfl, hIRsp, hSt.1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hEnv, hSt.2⟩))))⟩
    · injection hEq with hS hR
      subst hS hR
      have hSt := storeZero8_step (k := 4) (off16 := -8) (by decide) hAcc hZ (by decide)
      dsimp only [evalIRStmt, Proofs.signExt32] at hStep
      rw [hIRsp] at hStep
      cases hStep
      exact ⟨rfl, hIRsp, hSt.1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hEnv, hSt.2⟩)))))⟩
    · injection hEq with hS hR
      subst hS hR
      dsimp only [evalIRStmt] at hStep
      rw [hIRsp] at hStep
      cases hStep
      have hA : sbpfInitStackSp + Proofs.signExt16 (-40) = sbpfInitStackSp - 40 := by decide
      exact ⟨rfl, hIRsp, hAcc, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hEnv, by
        simp [IRState.setVReg, hA], hZ⟩))))))⟩
    · injection hEq with hS hR
      subst hS hR
      dsimp only [evalIRStmt] at hStep
      cases hStep
      exact ⟨rfl, hIRsp, hAcc, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨rfl, hEnv, by simp [IRState.setVReg, hV3], by simp [IRState.setVReg], hZ⟩))))))⟩
    · injection hEq with hS hR
      subst hS
      cases hStep
  | syscall _ _ ih =>
    rcases ih with ⟨rfl, _, _, hCase⟩
    rcases hCase with ⟨hEq, _⟩ | ⟨hEq, _⟩ | ⟨hEq, _⟩ | ⟨hEq, _⟩ | ⟨hEq, _⟩ | ⟨hEq, _⟩ | ⟨hEq, _⟩ | ⟨hEq, _⟩
    all_goals injection hEq with hS hR
    all_goals cases hS
    subst hR
    exact ⟨rfl, trivial⟩
  | jump _ hb _ ht _ _ ih =>
    rcases ih with ⟨rfl, _⟩
    have hbMem := List.mem_of_find?_eq_some hb
    simp only [cpiHostWitnessFunc, List.mem_singleton] at hbMem
    subst hbMem
    simp [cpiHostWitnessBlock, evalIRTerm] at ht

private theorem callerSlots_of_valid {s : SvmState} {accs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s ACC_MEM_LO accs ixLen)
    (hOrig : ∀ (k : Nat) (hk : k < accs.length), (accs[k]'hk).isDup = false →
      (s.callerSlotOrigDataLens (accPtr ACC_MEM_LO accs k)).getD (accs[k]'hk).dataLen =
        (accs[k]'hk).dataLen)
    {irMem machMem : Memory}
    (hIrS : ∀ addr : Ptr, ACC_MEM_LO.toNat ≤ addr.toNat → irMem addr = s.mem addr)
    (hAgAcc : ∀ addr : Ptr, ACC_MEM_LO.toNat ≤ addr.toNat → irMem addr = machMem addr) :
    decodeCpiCallerSlots irMem s.callerSlotOrigDataLens =
      decodeCpiCallerSlots machMem s.callerSlotOrigDataLens ∧
    ∀ cs ∈ decodeCpiCallerSlots irMem s.callerSlotOrigDataLens,
      ACC_MEM_LO.toNat ≤ cs.info.keyPtr.toNat ∧ cs.info.keyPtr.toNat + 32 < 2 ^ 64 ∧
      ACC_MEM_LO.toNat ≤ cs.info.ownerPtr.toNat ∧ cs.info.ownerPtr.toNat + 32 < 2 ^ 64 ∧
      ACC_MEM_LO.toNat ≤ cs.info.lamportsPtr.toNat ∧ cs.info.lamportsPtr.toNat + 8 < 2 ^ 64 ∧
      ACC_MEM_LO.toNat ≤ cs.info.dataPtr.toNat ∧ cs.info.dataPtr.toNat + cs.info.dataLen.toNat < 2 ^ 64 := by
  have hOf : ∀ n : Nat, (UInt64.ofNat n).toNat = n % 2 ^ 64 := fun _ => rfl
  have hRdU64 : ∀ (m₁ m₂ : Memory) (p : Ptr), ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 8 ≤ 2 ^ 64 →
      (∀ addr : Ptr, ACC_MEM_LO.toNat ≤ addr.toNat → m₁ addr = m₂ addr) →
      memReadU64 m₁ p = memReadU64 m₂ p := fun m₁ m₂ p hLo hHi hEq => by
    have hB : ∀ i : UInt64, i.toNat < 8 → m₁ (p + i) = m₂ (p + i) := fun i hi =>
      hEq _ (by
        rw [UInt64.toNat_add]
        omega)
    have h0 : m₁ p = m₂ p := by simpa only [UInt64.add_zero] using hB 0 (by decide)
    have h5 : m₁ (p + 4 + 1) = m₂ (p + 4 + 1) := by
      rw [UInt64.add_assoc]
      exact hB (4 + 1) (by decide)
    have h6 : m₁ (p + 4 + 2) = m₂ (p + 4 + 2) := by
      rw [UInt64.add_assoc]
      exact hB (4 + 2) (by decide)
    have h7 : m₁ (p + 4 + 3) = m₂ (p + 4 + 3) := by
      rw [UInt64.add_assoc]
      exact hB (4 + 3) (by decide)
    simp only [memReadU64, memReadU32, h0, hB 1 (by decide), hB 2 (by decide), hB 3 (by decide),
      hB 4 (by decide), h5, h6, h7]
  have hAccLo : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hNumIr : memReadU64 irMem ACC_MEM_LO = UInt64.ofNat accs.length :=
    (hRdU64 irMem s.mem ACC_MEM_LO (Nat.le_refl _) (by decide) hIrS).trans hv.numAccsEq
  have hNumMach : memReadU64 machMem ACC_MEM_LO = memReadU64 irMem ACC_MEM_LO :=
    (hRdU64 machMem irMem ACC_MEM_LO (Nat.le_refl _) (by decide) fun a ha => (hAgAcc a ha).symm)
  unfold decodeCpiCallerSlots
  rw [hNumMach, hNumIr]
  by_cases hSkip : (UInt64.ofNat accs.length == 0 || UInt64.ofNat accs.length > 255) = true
  · simp [hSkip]
  · have hLe255 : accs.length ≤ 255 := by
      have hGt := (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hSkip)).2
      have hLt := hv.lenLt64
      rw [decide_eq_false_iff_not] at hGt
      change ¬ ((255 : UInt64).toNat < (UInt64.ofNat accs.length).toNat) at hGt
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt] at hGt
      exact Nat.le_of_not_lt hGt
    have hLoop : ∀ rem k, k + rem = accs.length →
        decodeCpiCallerSlotsLoop irMem (accPtr ACC_MEM_LO accs k) rem s.callerSlotOrigDataLens =
          decodeCpiCallerSlotsLoop machMem (accPtr ACC_MEM_LO accs k) rem s.callerSlotOrigDataLens ∧
        ∀ cs ∈ decodeCpiCallerSlotsLoop irMem (accPtr ACC_MEM_LO accs k) rem s.callerSlotOrigDataLens,
          ACC_MEM_LO.toNat ≤ cs.info.keyPtr.toNat ∧ cs.info.keyPtr.toNat + 32 < 2 ^ 64 ∧
          ACC_MEM_LO.toNat ≤ cs.info.ownerPtr.toNat ∧ cs.info.ownerPtr.toNat + 32 < 2 ^ 64 ∧
          ACC_MEM_LO.toNat ≤ cs.info.lamportsPtr.toNat ∧ cs.info.lamportsPtr.toNat + 8 < 2 ^ 64 ∧
          ACC_MEM_LO.toNat ≤ cs.info.dataPtr.toNat ∧ cs.info.dataPtr.toNat + cs.info.dataLen.toNat < 2 ^ 64 := by
      intro rem
      induction rem with
      | zero =>
        intro k _
        exact ⟨rfl, fun _ h => by cases h⟩
      | succ r ih =>
        intro k hkSum
        have hk : k < accs.length := by omega
        have hNoWrap := hv.noWrap
        have hTot := accOffsetNat_add_stride_le_total hk
        have hPk := hv.accPtr_toNat (Nat.le_of_lt hk)
        have hPk1 := hv.accPtr_toNat (Nat.succ_le_of_lt hk)
        have hAbv := hv.aboveAccLo
        have hPkLo : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO accs k).toNat := by omega
        have hSlot := hv.slotsValid k hk
        unfold ValidAccSlot at hSlot
        cases hDup : (accs[k]'hk).isDup with
        | true =>
          simp only [hDup, ↓reduceIte] at hSlot
          have hP0Ir : irMem (accPtr ACC_MEM_LO accs k) = s.mem (accPtr ACC_MEM_LO accs k) := hIrS _ hPkLo
          have hP0M : machMem (accPtr ACC_MEM_LO accs k) = irMem (accPtr ACC_MEM_LO accs k) :=
            (hAgAcc _ hPkLo).symm
          have hNe : (irMem (accPtr ACC_MEM_LO accs k) == ABI.nonDupMarker) = false := by
            rw [hP0Ir]
            exact beq_false_of_ne (by
              change s.readU8 _ ≠ _
              rw [hSlot.1]
              exact hSlot.2)
          have hStride : (accs[k]'hk).stride = 8 := by simp [SerializedAccSpec.stride, hDup]
          have hNext : accPtr ACC_MEM_LO accs k + 8 = accPtr ACC_MEM_LO accs (k + 1) := by
            apply UInt64.toNat_inj.mp
            rw [UInt64.toNat_add, hPk, hPk1, accOffsetNat_succ hk]
            change (ACC_MEM_LO.toNat + 8 + accOffsetNat accs k + 8) % 2 ^ 64 = _
            have hStr8 : (accs[k]'hk).stride.toNat = 8 := by simp [hStride]
            rw [hStr8] at hTot
            rw [Nat.mod_eq_of_lt (by omega)]
            omega
          obtain ⟨hEqR, hBdR⟩ := ih (k + 1) (by omega)
          unfold decodeCpiCallerSlotsLoop
          simp only [hP0M, hNe, Bool.false_eq_true, ↓reduceIte, hNext]
          exact ⟨hEqR, hBdR⟩
        | false =>
          simp only [hDup, Bool.false_eq_true, ↓reduceIte] at hSlot
          rcases hSlot with ⟨hRd, _, _, _, _, _, _, hDlen, hSmall⟩
          obtain ⟨hB1, hB2⟩ := accStride_bounds (accs[k]'hk).dataLen hSmall
          have hMaxInc : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
          have hStrideEq : (accs[k]'hk).stride =
              ((accs[k]'hk).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
            simp [SerializedAccSpec.stride, hDup]
          have hStrideNat : (accs[k]'hk).stride.toNat =
              (((accs[k]'hk).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask).toNat := by
            rw [hStrideEq]
          have hPk88 : (accPtr ACC_MEM_LO accs k).toNat + 88 < 2 ^ 64 := by omega
          have hP0Ir : irMem (accPtr ACC_MEM_LO accs k) = ABI.nonDupMarker := (hIrS _ hPkLo).trans hRd
          have hP0M : machMem (accPtr ACC_MEM_LO accs k) = ABI.nonDupMarker :=
            (hAgAcc _ hPkLo).symm.trans hP0Ir
          have hDlIr : memReadU64 irMem (accPtr ACC_MEM_LO accs k + ABI.accDataLenOffset) =
              (accs[k]'hk).dataLen := by
            have h80 : (accPtr ACC_MEM_LO accs k + ABI.accDataLenOffset).toNat =
                (accPtr ACC_MEM_LO accs k).toNat + 80 := by
              rw [UInt64.toNat_add, show ABI.accDataLenOffset.toNat = 80 from rfl, Nat.mod_eq_of_lt (by omega)]
            exact (hRdU64 irMem s.mem _ (by omega) (by omega) hIrS).trans hDlen
          have hDlM : memReadU64 machMem (accPtr ACC_MEM_LO accs k + ABI.accDataLenOffset) =
              (accs[k]'hk).dataLen := by
            have h80 : (accPtr ACC_MEM_LO accs k + ABI.accDataLenOffset).toNat =
                (accPtr ACC_MEM_LO accs k).toNat + 80 := by
              rw [UInt64.toNat_add, show ABI.accDataLenOffset.toNat = 80 from rfl, Nat.mod_eq_of_lt (by omega)]
            exact (hRdU64 machMem irMem _ (by omega) (by omega) fun a ha => (hAgAcc a ha).symm).trans hDlIr
          have hByte : ∀ (off : UInt64), off.toNat < 88 →
              irMem (accPtr ACC_MEM_LO accs k + off) = machMem (accPtr ACC_MEM_LO accs k + off) :=
            fun off ho => hAgAcc _ (by
              rw [UInt64.toNat_add]
              omega)
          have hOrigIr : (s.callerSlotOrigDataLens (accPtr ACC_MEM_LO accs k)).getD (accs[k]'hk).dataLen =
              (accs[k]'hk).dataLen := hOrig k hk hDup
          have hNext : accPtr ACC_MEM_LO accs k +
              (((accs[k]'hk).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask) =
              accPtr ACC_MEM_LO accs (k + 1) := by
            apply UInt64.toNat_inj.mp
            rw [UInt64.toNat_add, hPk, hPk1, accOffsetNat_succ hk, ← hStrideEq]
            rw [Nat.mod_eq_of_lt (by omega)]
            omega
          obtain ⟨hEqR, hBdR⟩ := ih (k + 1) (by omega)
          unfold decodeCpiCallerSlotsLoop
          simp only [hP0Ir, hP0M, beq_self_eq_true, ↓reduceIte, hDlIr, hDlM, hOrigIr, hNext,
            hByte ABI.accIsSignerOffset (by decide), hByte ABI.accIsWritableOffset (by decide),
            hByte ABI.accIsExecutableOffset (by decide)]
          refine ⟨congrArg _ hEqR, fun cs hcs => ?_⟩
          rcases List.mem_cons.mp hcs with rfl | hTail
          · dsimp only
            have hKey : (accPtr ACC_MEM_LO accs k + ABI.accKeyOffset).toNat =
                (accPtr ACC_MEM_LO accs k).toNat + 8 := by
              rw [UInt64.toNat_add, show ABI.accKeyOffset.toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
            have hOwn : (accPtr ACC_MEM_LO accs k + ABI.accOwnerOffset).toNat =
                (accPtr ACC_MEM_LO accs k).toNat + 40 := by
              rw [UInt64.toNat_add, show ABI.accOwnerOffset.toNat = 40 from rfl, Nat.mod_eq_of_lt (by omega)]
            have hLam : (accPtr ACC_MEM_LO accs k + ABI.accLamportsOffset).toNat =
                (accPtr ACC_MEM_LO accs k).toNat + 72 := by
              rw [UInt64.toNat_add, show ABI.accLamportsOffset.toNat = 72 from rfl, Nat.mod_eq_of_lt (by omega)]
            have hDat : (accPtr ACC_MEM_LO accs k + ABI.accDataOffset).toNat =
                (accPtr ACC_MEM_LO accs k).toNat + 88 := by
              rw [UInt64.toNat_add, show ABI.accDataOffset.toNat = 88 from rfl, Nat.mod_eq_of_lt (by omega)]
            exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
          · exact hBdR cs hTail
    simp only [Bool.not_eq_true] at hSkip
    simp only [hSkip, Bool.false_eq_true, ↓reduceIte, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hv.lenLt64]
    have hOff0 : accOffsetNat accs 0 = 0 := by
      cases accs
      · rfl
      · rfl
    simpa only [accPtr, hOff0, show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] using
      hLoop accs.length 0 (Nat.zero_add _)

/-- Under Fix #1 (`RuntimeInputContract.cpiBaselineNone`) and extended `HostRespectsPrivate`,
    `cpiHostWitnessProg` satisfies `HostSafePriv` with NON-EMPTY `spillCount = 1`
    `frameSpillPrivate` across arbitrary `RuntimeInputContract x s` inputs. -/
theorem cpiHostWitness_hostSafe :
    ∀ (x : Input) (s : SvmState),
      RuntimeInputContract x s → x.initStackSp = sbpfInitStackSp →
      x.privateRegion =
        frameSpillPrivate cpiHostWitnessProg cpiHostWitnessFrameCert cpiHostWitnessFuncCert []
          x.initStackSp →
      HostRespectsPrivate
        (frameSpillPrivate cpiHostWitnessProg cpiHostWitnessFrameCert cpiHostWitnessFuncCert []
          x.initStackSp)
        x.hostState.cpiHandler x.hostState.cpiReturnDataHandler →
      HostSafePriv cpiHostWitnessProg cpiHostWitnessFuncCert []
        (frameSpillPrivate cpiHostWitnessProg cpiHostWitnessFrameCert cpiHostWitnessFuncCert []
          x.initStackSp) x := by
  intro x s hContract hSp hPriv _ f fc d saved dst sym args ss ir env hr machMem hAgree hResp
  obtain ⟨rfl, hInv⟩ := cpiHostWitness_reach hSp hr
  rcases hInv with ⟨hIRsp, hAcc, hCase⟩
  rcases hCase with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩ | ⟨h4, _⟩ | ⟨h5, _⟩ | ⟨h6, _⟩ |
      ⟨hSs, hEnvEq, hV3, hV1, hZeros⟩
  all_goals try cases h0
  all_goals try cases h1
  all_goals try cases h2
  all_goals try cases h3
  all_goals try cases h4
  all_goals try cases h5
  all_goals try cases h6
  injection hSs with hSy _
  cases hSy
  rw [show evalCallArgs ir #[3, 1, 1, 1, 1] = (sbpfInitStackSp - 40, 0, 0, 0, 0) by
    simp [evalCallArgs, hV3, hV1]]
  let priv := frameSpillPrivate cpiHostWitnessProg cpiHostWitnessFrameCert cpiHostWitnessFuncCert []
    x.initStackSp
  have hPrivB : ∀ {a : Ptr}, priv a →
      sbpfInitStackSp.toNat - 48 ≤ a.toNat ∧ a.toNat < sbpfInitStackSp.toNat - 40 := fun {a} ha =>
    singleBlockSpill_bounds (p := cpiHostWitnessProg) (fcert := cpiHostWitnessFrameCert)
      (fc := cpiHostWitnessFuncCert) rfl (by decide)
      (by
        dsimp only [priv] at ha
        rwa [hSp] at ha)
  have hSpNat : sbpfInitStackSp.toNat = 0x200001000 := by decide
  have hBaseNat : (sbpfInitStackSp - 40).toNat = 0x200001000 - 40 := by decide
  have hAL : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hOf : ∀ n : Nat, (UInt64.ofNat n).toNat = n % 2 ^ 64 := fun _ => rfl
  have hAccVis : ∀ {p : Ptr} {n : Nat}, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + n < 2 ^ 64 →
      RuntimeCpiPrivacy.SpanVis priv p n := fun hLo hHi off ho ha => by
    have hB := hPrivB ha
    rw [UInt64.toNat_add, hOf, Nat.mod_eq_of_lt (by omega)] at hB
    omega
  have hLowVis : RuntimeCpiPrivacy.SpanVis priv 0 32 := fun off ho ha => by
    have hB := hPrivB ha
    rw [UInt64.toNat_add, show (0 : UInt64).toNat = 0 from rfl, hOf] at hB
    omega
  have hIxVis : RuntimeCpiPrivacy.SpanVis priv (sbpfInitStackSp - 40) 40 := fun off ho ha => by
    have hB := hPrivB ha
    rw [UInt64.toNat_add, hBaseNat, hOf, Nat.mod_eq_of_lt (by omega)] at hB
    omega
  obtain ⟨specs, ixLen, hv, hOrig⟩ := hContract.callerOrigLensValid
  rw [hContract.ptrEq] at hv hOrig
  have hIrS : ∀ addr : Ptr, ACC_MEM_LO.toNat ≤ addr.toNat → ir.mem addr = s.mem addr := fun addr ha =>
    (hAcc addr ha).trans (congrFun hContract.inputRep.1 addr)
  have hAgAcc : ∀ addr : Ptr, ACC_MEM_LO.toNat ≤ addr.toNat → ir.mem addr = machMem addr := fun addr ha =>
    hAgree addr fun hp => by
      have hB := hPrivB hp
      omega
  have hOrigEnv : env.callerSlotOrigDataLens = s.callerSlotOrigDataLens := by
    rw [hEnvEq, hContract.inputRep.2.2]
    rfl
  have hOrigS : ∀ (k : Nat) (hk : k < specs.length), (specs[k]'hk).isDup = false →
      (s.callerSlotOrigDataLens (accPtr ACC_MEM_LO specs k)).getD (specs[k]'hk).dataLen =
        (specs[k]'hk).dataLen := by
    rw [hContract.inputRep.2.2] at hOrig
    exact hOrig
  obtain ⟨hSlotsEq, hSlotsBd⟩ := callerSlots_of_valid hv hOrigS hIrS hAgAcc
  rw [← hOrigEnv] at hSlotsEq hSlotsBd
  exact zeroIxCpiContract hAgree
    ((RuntimeHostHandlers.reach_host_handlers hr).2.2 hContract.cpiBaselineNone)
    hResp hLowVis hIxVis hZeros hSlotsEq fun cs hcs => by
      obtain ⟨hK0, hK1, hO0, hO1, hL0, hL1, hD0, hD1⟩ := hSlotsBd cs hcs
      exact ⟨hAccVis hK0 hK1, fun _ => ⟨hAccVis hO0 hO1, hAccVis hL0 hL1, hAccVis hD0 hD1⟩⟩

/-- Concrete `HostSafe` end-to-end discharge for `cpiHostWitnessProg` (`spillCount = 1`,
    non-empty `frameSpillPrivate`) on a serialized transaction with a real non-`none`
    `cpiReturnDataHandler`. -/
theorem cpiHostWitness_concrete_hostSafe (progId : Pubkey) (payload : List UInt8) :
    let emptyChain : Chain := { accts := fun _ => none }
    let retH : CpiReturnDataHandler := fun mem inv => some (memReadBytes mem inv.progKeyPtr 32, payload)
    let s0 := serializeTxWithCpiSp emptyChain [] [] ByteArray.empty progId defaultCpiHandler
      sbpfInitStackSp
    let s := { s0 with cpiReturnDataHandler := retH }
    let priv := frameSpillPrivate cpiHostWitnessProg cpiHostWitnessFrameCert cpiHostWitnessFuncCert []
      s0.stackSp
    let x := Input.ofSvmState ACC_MEM_LO s s.stackSp 0 priv
    checkFrameLayout cpiHostWitnessFrameCert cpiHostWitnessProg = true ∧
    checkCertFrames cpiHostWitnessFrameCert cpiHostWitnessFuncCert [] = true ∧
    (∃ a, priv a) ∧
    HostSafe cpiHostWitnessProg cpiHostWitnessFuncCert [] x := by
  intro emptyChain retH s0 s priv x
  have hPrivAcc : ∀ addr : UInt64, priv addr → addr.toNat < ACC_MEM_LO.toNat := fun addr hP => by
    have hSp0 : s0.stackSp = sbpfInitStackSp := rfl
    dsimp only [priv] at hP
    rw [hSp0] at hP
    exact Nat.lt_trans (frameSpillPrivate_subset_backendPrivate (p := cpiHostWitnessProg) (by decide)
      (by decide) (by decide) (by decide) hP).2 (by decide)
  have hC0 := RuntimeInputContract.of_serializeTxWithCpiSp emptyChain [] [] ByteArray.empty
    progId defaultCpiHandler sbpfInitStackSp 0 priv sbpfInitStackSp_geometry
    (by decide) (fun _ hm => nomatch hm) (by decide) hPrivAcc
  have hContract : RuntimeInputContract x s := hC0.with_cpiReturnDataHandler retH
  have hResp : HostRespectsPrivate priv x.hostState.cpiHandler x.hostState.cpiReturnDataHandler :=
    ⟨(defaultCpiHandler_respects_private priv).cpi,
     RuntimeCpiPrivacy.progKeyReturnData_respects_private priv payload⟩
  refine ⟨by decide, by decide, cpiHostWitness_priv_nonempty.2,
    reach_host_spillFrame_priv rfl hResp
      (cpiHostWitness_hostSafe x s hContract rfl rfl hResp)⟩

/-- Fix #4 non-vacuity witness (`EvilMatcher` ABI stack shape): direct ABI `stackAddr r10-16`,
    `storeStackImm [r10-8] := 42`, and `loadStack [r10-8]` with active backend spill slot (`spillCount = 1`).
    Rejected by legacy `checkSpillProg` at `frameLo = 0x300000000`, accepted by `checkSpillProgFrame`
    under per-frame `frameSpillPrivate`. -/
def evilMatcherBlock : Block :=
  { id := 0, params := #[],
    stmts := #[.storeStackImm .b8 (-8) 42, .stackAddr 1 (-16),
      .loadStack .b8 2 (-8), .load .b8 3 1 0],
    term := .ret 2 }
def evilMatcherFunc : Func :=
  { name := "entry", labelPrefix := "entry", isEntry := true, params := #[0],
    nextVReg := 4, stackAllocBytes := 16, blocks := #[evilMatcherBlock] }
def evilMatcherProg : Program :=
  { entry := evilMatcherFunc, helpers := #[], rodata := ByteArray.empty }
def evilMatcherFrameCert : FrameLayoutCert :=
  { maxDepth := 0, maxFrameBytes := 64, entryRank := 0, helperRanks := [] }
def evilMatcherFuncCert : FuncCert :=
  { func := evilMatcherFunc, inCert := [(0, [])], outCert := [(0, [])],
    alloc := { locs := {}, orderedBlocks := #[evilMatcherBlock],
               totalStackBytes := 24, spillCount := 1, usesScratch := false } }
def evilMatcherSpillCert : SpillProgCert :=
  ⟨0x200000000,
    ⟨[(0, ⟨[(0, .inputPtr 0 0)]⟩)], ⟨#[0], ⟨[(0, .inputPtr 0 0)]⟩, .unknown, []⟩, []⟩, []⟩

theorem evilMatcher_rejected_legacy :
    checkSpillProg { evilMatcherSpillCert with frameLo := 0x300000000 } evilMatcherProg = false := by
  decide

theorem evilMatcher_accepted_frame :
    checkSpillProgFrame evilMatcherFrameCert evilMatcherFuncCert [] (sbpfInitStackSp.toNat : Int)
      evilMatcherSpillCert evilMatcherProg = true := by
  decide

theorem evilMatcher_access_and_frame {x : Input} {s : SvmState}
    (hContract : RuntimeInputContract x s) (hSp : x.initStackSp = sbpfInitStackSp)
    (hPriv : x.privateRegion =
      frameSpillPrivate evilMatcherProg evilMatcherFrameCert evilMatcherFuncCert [] x.initStackSp)
    (hMir : RodataMirror x.initMem x.rodataBase evilMatcherProg.rodata)
    (hRo : x.rodataBase.toNat + evilMatcherProg.rodata.size ≤ STACK_MEM_LO.toNat) :
    AccessSafe evilMatcherProg evilMatcherFuncCert [] x ∧
    FrameSafe evilMatcherProg evilMatcherFuncCert [] x := by
  have hB : STACK_MEM_LO.toNat + evilMatcherFrameCert.maxFrameBytes ≤ x.initStackSp.toNat ∧
      x.initStackSp.toNat + 4096 * evilMatcherFrameCert.maxDepth ≤ STACK_MEM_HI.toNat := by
    rw [hSp]
    decide
  have hInit : SpillTransfer.SpillEnvModels (x.initStackSp.toNat : Int)
      evilMatcherSpillCert.frameLo evilMatcherSpillCert.entry.summary.calleeEntry
      (initFuncIRState evilMatcherProg.entry [x.ptr] x.initMem x.initStackSp
        x.rodataBase evilMatcherProg.rodata) :=
    initEntry_models rfl rfl (hContract.ptrEq ▸ ⟨by decide, by decide⟩)
  exact reach_access_disjoint_frameSpills (by decide) (by decide) hB.1 hB.2
    (hSp ▸ evilMatcher_accepted_frame) hPriv hInit hMir hRo
    (noSyscalls_preservesRodata (by decide))

private theorem evilMatcher_slot_outside_priv {m : Nat} (hm : m ≤ 16) :
    ¬ frameSpillPrivate evilMatcherProg evilMatcherFrameCert evilMatcherFuncCert [] sbpfInitStackSp
      (sbpfInitStackSp - UInt64.ofNat m) := by
  intro h
  obtain ⟨_, hHi⟩ := singleBlockSpill_bounds rfl (by decide) h
  have hSp : sbpfInitStackSp.toNat = 0x200001000 := by decide
  have hBase : (fcBase evilMatcherFuncCert : Nat) = 16 := rfl
  have hmLt : UInt64.ofNat m ≤ sbpfInitStackSp := UInt64.le_iff_toNat_le.mpr (by
    rw [UInt64.toNat_ofNat']
    omega)
  rw [UInt64.toNat_sub_of_le _ _ hmLt, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hHi
  omega

theorem evilMatcher_abi_slot_reachable (progId : Pubkey) :
    let emptyChain : Chain := { accts := fun _ => none }
    let s := serializeTxWithCpiSp emptyChain [] [] ByteArray.empty progId defaultCpiHandler
      sbpfInitStackSp
    let priv := frameSpillPrivate evilMatcherProg evilMatcherFrameCert evilMatcherFuncCert []
      sbpfInitStackSp
    let x := Input.ofSvmState ACC_MEM_LO s s.stackSp 0 priv
    ¬ priv (sbpfInitStackSp - 8) ∧ ¬ priv (sbpfInitStackSp - 16) ∧
    priv (sbpfInitStackSp - 24) ∧
    ∃ ir env, Reach evilMatcherProg evilMatcherFuncCert [] x evilMatcherFunc
      evilMatcherFuncCert 0 [] (.stmts [.loadStack .b8 2 (-8), .load .b8 3 1 0]) ir env := by
  intro emptyChain s priv x
  have h24 : priv (sbpfInitStackSp - 24) :=
    ⟨0, evilMatcherFuncCert, 0, ⟨Nat.le_refl _, List.mem_cons_self .., List.mem_cons_self ..⟩,
      (-24 : Int16), 0, by decide, by decide, by decide, by decide⟩
  have hb0 : Reach evilMatcherProg evilMatcherFuncCert [] x evilMatcherFunc
      evilMatcherFuncCert 0 [] (.block 0)
      (initFuncIRState evilMatcherProg.entry [x.ptr] x.initMem x.initStackSp
        x.rodataBase evilMatcherProg.rodata) x.hostState := .entry
  have bs0 := Reach.body (b := evilMatcherBlock) hb0 rfl
  have bs1 := Reach.plain bs0 rfl
  exact ⟨evilMatcher_slot_outside_priv (by decide), evilMatcher_slot_outside_priv (by decide),
    h24, _, _, Reach.plain bs1 rfl⟩

end LeanSVM.Compiler.StrictElfDischarge
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.StrictElfDischarge."
