/- LeanSVM.Compiler.LowerReachEndToEnd — M13d (`#169` / `lean-svm#76`): boundary load & SHA-slice
   certificate (`BoundaryLoadCert`, `checkBoundaryLoads`, `reachable_boundaryLoadsOutsidePrivate`)
   and unified cursor replay discharge (`CursorReplayBundle`, `cursorConditions_of_replay`). -/
import LeanSVM.Compiler.LowerReachSafety
import LeanSVM.Compiler.LowerReachAlloc
import LeanSVM.Compiler.LowerReachClock
import LeanSVM.Compiler.LowerProgramReplay
import LeanSVM.Verify.CheckedProgramAuto
import LeanSVM.Verify.Hygiene
set_option autoImplicit false
namespace LeanSVM.Compiler.LowerReachEndToEnd
open LeanSVM Verify Compiler CompileProofs Proofs LowerObservation LowerProofs LowerSource LowerSemantics
open LowerCertificate LowerHelperABI LowerScratchObs LowerStackAlloc LowerABIEndToEnd LowerCursorDisplaced
open ProgramRefinement ProgramMachine CertifiedAdmissibility RuntimeFrameSafety LowerReachSafety
open LowerReachAlloc LowerReachClock LowerProgramReplay CertifiedProgramAuto CheckedProgramAuto
attribute [local instance] LowerValue.instDecidableEqMonoCode

/-! ### 1. Boundary Load & SHA-Slice Certificate (`BoundaryLoadCert`) -/
/-- Permitted boundary raw-load nodes, `sol_sha256` nodes, and optional extra syscall symbols. -/
structure BoundaryLoadCert where
  allowedLoadNodes : List Nat
  allowedShaNodes : List Nat
  extraSyscallSyms : List String := []
  deriving DecidableEq, Repr
def isAutoSafeSyscall (sym : String) : Bool :=
  sym == "sol_log_64_" || sym == "sol_memset_" || sym == "sol_get_clock_sysvar"
def checkBoundaryNode (bcert : BoundaryLoadCert) (n : LowerNode) : Bool :=
  match n.srcCode with
  | .letBind _ (.app fn args) _ => match loadOps.lookup fn with
    | none => true
    | some w => bcert.allowedLoadNodes.contains n.id && match args.head? with
      | some (.lit (.uint64 addr)) => decide (ACC_MEM_LO.toNat ≤ addr.toNat ∧ addr.toNat + memSizeNat w ≤ 2 ^ 64)
      | some _ => true | none => false
  | .letBind _ (.externCall sym args) _ =>
    if isAutoSafeSyscall sym then true
    else if sym == "sol_sha256" then bcert.allowedShaNodes.contains n.id && (args.length == 3)
    else bcert.extraSyscallSyms.contains sym
  | _ => true
def checkBoundaryLoads (fcert : FrameLayoutCert) (bcert : BoundaryLoadCert) (ctx : LowerCtx) : Bool :=
  decide (fcert.maxFrameBytes ≤ 4096) && ctx.cert.nodes.toList.all (checkBoundaryNode bcert)
/-- Half-open byte span `[p, p + n)` lying strictly in observable account/input memory without wrap. -/
def BytesInAccountMem (p : Ptr) (n : Nat) : Prop := ACC_MEM_LO.toNat ≤ p.toNat ∧ p.toNat + n ≤ 2 ^ 64
/-- Every descriptor word and referenced slice byte of a `sol_sha256` slice vector lies in account memory. -/
def SlicesInAccountMem (s : SvmState) (p : Ptr) : Nat → Prop
  | 0 => True
  | n + 1 => BytesInAccountMem p 8 ∧ BytesInAccountMem (p + 8) 8 ∧
      BytesInAccountMem (s.readU64 p) (s.readU64 (p + 8)).toNat ∧ SlicesInAccountMem s (p + 16) n
/-- Source-level account-memory confinement for dynamic boundary raw loads and `sol_sha256` slices. -/
def BoundaryAddrsInAccountMem (ctx : LowerCtx) (ms : MonoState) : Prop :=
  (∀ n ∈ ctx.cert.nodes.toList, ∀ dst fn args body env k mc w addr,
    ms = .running n.srcCode env k mc → n.srcCode = .letBind dst (.app fn args) body →
    loadOps.lookup fn = some w → args.head?.bind (evalAtom env) = some (.scalar addr) →
    BytesInAccountMem addr (memSizeNat w)) ∧
  (∀ n ∈ ctx.cert.nodes.toList, ∀ dst args body env k mc p cnt out,
    ms = .running n.srcCode env k mc → n.srcCode = .letBind dst (.externCall "sol_sha256" args) body →
    evalAtoms env args = some [.scalar p, .scalar cnt, .scalar out] →
    SlicesInAccountMem (SvmState.ofMemMeta mc.mem mc.host) p cnt.toNat)
/-- Optional syscall framing obligation for symbols in `bcert.extraSyscallSyms`. -/
def ExtraSyscallSafe (bcert : BoundaryLoadCert) (region : Ptr → Prop) (ms : MonoState) : Prop :=
  ∀ dst sym args body env k mc xs callArgs rv mem host mem2,
    ms = .running (.letBind dst (.externCall sym args) body) env k mc → sym ∈ bcert.extraSyscallSyms →
    evalAtoms env args = some xs → sysArgs xs = some callArgs → MemAgreeOutside region mc.mem mem2 →
    solanaSyscallSem.call sym callArgs mc.mem mc.host = some (rv, mem, host) →
    ∃ mem', solanaSyscallSem.call sym callArgs mem2 mc.host = some (rv, mem', host) ∧
      MemAgreeOutside region mem mem'
theorem extraSyscallSafe_nil {bcert : BoundaryLoadCert} (hNil : bcert.extraSyscallSyms = [])
    (region : Ptr → Prop) (ms : MonoState) : ExtraSyscallSafe bcert region ms :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hMem => nomatch (hNil ▸ hMem)
private theorem addr_add_toNat {p : Ptr} {i n : Nat} (hB : BytesInAccountMem p n) (hi : i < n) :
    (p + UInt64.ofNat i).toNat = p.toNat + i := by
  obtain ⟨_, hHi⟩ := hB
  have hiMod : i % 2 ^ 64 = i := Nat.mod_eq_of_lt (by omega)
  rw [UInt64.toNat_add, UInt64.toNat_ofNat']
  change (p.toNat + i % 2 ^ 64) % 2 ^ 64 = p.toNat + i
  rw [hiMod]
  exact Nat.mod_eq_of_lt (by omega)
theorem bytesVisible_of_accountMem {R : Ptr → Prop}
    (hVis : ∀ a, ACC_MEM_LO.toNat ≤ a.toNat → ¬ R a) :
    ∀ {n : Nat} {p : Ptr}, BytesInAccountMem p n → LowerSyscallFraming.BytesVisible R p n
  | 0, _, _ => trivial
  | 1, p, ⟨hLo, _⟩ => ⟨hVis p hLo, trivial⟩
  | n + 2, p, ⟨hLo, hHi⟩ => by
    have h1 : (p + 1).toNat = p.toNat + 1 := addr_add_toNat (i := 1) ⟨hLo, hHi⟩ (by omega)
    exact ⟨hVis p hLo, bytesVisible_of_accountMem hVis ⟨by omega, by omega⟩⟩
theorem wordVisible_of_accountMem {R : Ptr → Prop} {p : Ptr}
    (hVis : ∀ a, ACC_MEM_LO.toNat ≤ a.toNat → ¬ R a) (hB : BytesInAccountMem p 8) :
    LowerSyscallFraming.WordVisible R p := by
  obtain ⟨hLo, hHi⟩ := hB
  have h1 : (p + 1).toNat = p.toNat + 1 := addr_add_toNat (i := 1) ⟨hLo, hHi⟩ (by decide)
  have h2 : (p + 2).toNat = p.toNat + 2 := addr_add_toNat (i := 2) ⟨hLo, hHi⟩ (by decide)
  have h3 : (p + 3).toNat = p.toNat + 3 := addr_add_toNat (i := 3) ⟨hLo, hHi⟩ (by decide)
  have h4 : (p + 4).toNat = p.toNat + 4 := addr_add_toNat (i := 4) ⟨hLo, hHi⟩ (by decide)
  have h4B : BytesInAccountMem (p + 4) 4 := ⟨by omega, by omega⟩
  have h5 : ((p + 4) + 1).toNat = (p + 4).toNat + 1 := addr_add_toNat (i := 1) h4B (by decide)
  have h6 : ((p + 4) + 2).toNat = (p + 4).toNat + 2 := addr_add_toNat (i := 2) h4B (by decide)
  have h7 : ((p + 4) + 3).toNat = (p + 4).toNat + 3 := addr_add_toNat (i := 3) h4B (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact hVis _ (by omega)
theorem slicesVisible_of_accountMem {R : Ptr → Prop} {s : SvmState}
    (hVis : ∀ a, ACC_MEM_LO.toNat ≤ a.toNat → ¬ R a) :
    ∀ {n : Nat} {p : Ptr}, SlicesInAccountMem s p n → LowerSyscallFraming.SlicesVisible R s p n
  | 0, _, _ => trivial
  | _ + 1, _, ⟨hw1, hw2, hdat, hrest⟩ =>
    ⟨wordVisible_of_accountMem hVis hw1, wordVisible_of_accountMem hVis hw2,
     bytesVisible_of_accountMem hVis hdat, slicesVisible_of_accountMem hVis hrest⟩
private theorem evalAtoms_length {e : MonoEnv} :
    ∀ {args : List MonoAtom} {xs : List MonoVal}, evalAtoms e args = some xs → xs.length = args.length
  | [], _, h => by cases Option.some.inj (by simpa [evalAtoms] using h)
                   rfl
  | a :: as, _, h => by
    simp only [evalAtoms, Bind.bind, Option.bind] at h
    cases ha : evalAtom e a with
    | none => simp [ha] at h
    | some _ =>
      cases hr : evalAtoms e as with
      | none => simp [ha, hr] at h
      | some _ =>
        cases Option.some.inj (by simpa [ha, hr] using h)
        exact congrArg Nat.succ (evalAtoms_length hr)
private theorem sysArgs_len3 {xs : List MonoVal} {ca} (hLen : xs.length = 3)
    (hSys : sysArgs xs = some ca) : ∃ p n out, xs = [.scalar p, .scalar n, .scalar out] ∧ ca = (p, n, out, 0, 0) := by
  rcases xs with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩
  all_goals try simp at hLen
  unfold sysArgs at hSys
  rcases v1 with _ | _ | _ | _
  all_goals try cases hSys
  rcases v2 with _ | _ | _ | _
  all_goals try cases hSys
  rcases v3 with _ | _ | _ | _
  all_goals try cases hSys
  exact ⟨_, _, _, rfl, rfl⟩
/-- M13d core theorem 1 (`reachable_boundaryLoadsOutsidePrivate`): discharges
    `BoundaryLoadsOutsidePrivate` from computable `checkBoundaryLoads` + `FrameLayoutCert`. -/
theorem reachable_boundaryLoadsOutsidePrivate {fcert : FrameLayoutCert} {bcert : BoundaryLoadCert}
    {ctx : LowerCtx} {x : Input} (hBnd : checkBoundaryLoads fcert bcert ctx = true)
    (hSpLo : STACK_MEM_LO.toNat + fcert.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * fcert.maxDepth ≤ STACK_MEM_HI.toNat)
    (hAcc : ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s →
      BoundaryAddrsInAccountMem ctx s)
    (hExtra : ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s →
      ExtraSyscallSafe bcert (lowerPrivate fcert x) s) :
    ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s →
      BoundaryLoadsOutsidePrivate ctx { x with privateRegion := lowerPrivate fcert x } s := by
  obtain ⟨hMaxF, hAllNodes⟩ := (Bool.and_eq_true _ _).mp hBnd
  have hVis := (lowerPrivate_sub_observation (of_decide_eq_true hMaxF) hSpLo hSpHi).2.2.1
  intro s hs ⟨n, hn, env0, k0, mc0, hms⟩
  have hNode := List.all_eq_true.mp hAllNodes n hn
  obtain ⟨hLoadAcc, hShaAcc⟩ := hAcc s hs
  have hSha : Sha256ReadsOutsidePrivate { x with privateRegion := lowerPrivate fcert x } s := by
    intro dst args body env k mc p cnt out hEq hEv
    obtain ⟨hCode, rfl, rfl, rfl⟩ := MonoState.running.inj (hEq.symm.trans hms)
    exact slicesVisible_of_accountMem hVis (hShaAcc n hn dst args body env k mc p cnt out hms hCode.symm hEv)
  refine ⟨?_, hSha, ?_⟩
  · intro dst fn args body env k mc w addr hEq hLk hHead i hi
    obtain ⟨hCode, rfl, rfl, rfl⟩ := MonoState.running.inj (hEq.symm.trans hms)
    have hB := hLoadAcc n hn dst fn args body env k mc w addr hms hCode.symm hLk hHead
    have hGe := addr_add_toNat hB hi
    exact hVis _ (by have := hB.1
                     omega)
  · intro dst sym args body env k mc xs callArgs rv mem host mem2 hEq hEv hSys hAgree hCall
    obtain ⟨hCode, rfl, rfl, rfl⟩ := MonoState.running.inj (hEq.symm.trans hms)
    simp only [checkBoundaryNode, hCode.symm] at hNode
    by_cases hLog : sym = "sol_log_64_"
    · subst hLog
      exact LowerEffects.respects_log64 (lowerPrivate fcert x) callArgs mc.mem mem2 mc.host rv mem host hAgree hCall
    · by_cases hMem : sym = "sol_memset_"
      · subst hMem
        exact LowerEffects.respects_memset (lowerPrivate fcert x) callArgs mc.mem mem2 mc.host rv mem host hAgree hCall
      · by_cases hClk : sym = "sol_get_clock_sysvar"
        · subst hClk
          exact LowerCursorDisplaced.respects_clock (lowerPrivate fcert x) callArgs mc.mem mem2 mc.host
            rv mem host hAgree hCall
        · have hAutoF : isAutoSafeSyscall sym = false := by
            simp [isAutoSafeSyscall, beq_false_of_ne hLog, beq_false_of_ne hMem, beq_false_of_ne hClk]
          simp only [hAutoF, Bool.false_eq_true, ↓reduceIte] at hNode
          by_cases hS256 : sym = "sol_sha256"
          · subst hS256
            simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hNode
            obtain ⟨p, cnt, out, rfl, rfl⟩ := sysArgs_len3 ((evalAtoms_length hEv).trans hNode.2) hSys
            exact sha256_respects_of_slices hAgree (hSha dst args body env k mc p cnt out hEq hEv) hCall
          · simp only [beq_false_of_ne hS256, Bool.false_eq_true, ↓reduceIte, List.contains_eq_mem,
              decide_eq_true_eq] at hNode
            exact (hExtra s hs) dst sym args body env k mc xs callArgs rv mem host mem2
              hEq hNode hEv hSys hAgree hCall

/-! ### 2. Unified `CursorReplayBundle` & `cursorConditions_of_replay` -/
/-- Unified static certificate bundle covering all M13a-d cursor-scratch obligations. -/
structure CursorReplayBundle where
  frame : FrameLayoutCert
  alloc : AllocFrontierCert
  clock : ClockLayoutCert
  loads : BoundaryLoadCert
  deriving DecidableEq, Repr
def checkSiteNodeConsistency (ctx : LowerCtx) : Bool :=
  let rf := LowerRegFacts.computeRegFacts ctx.target
  ctx.cert.nodes.toList.all fun n1 => ctx.cert.nodes.toList.all fun n2 =>
    n1.srcCode != n2.srcCode ||
    !((nodeSiteWithFacts? (LowerRegFacts.atLoc ctx.target rf n2.irLoc) ctx n2).isSome &&
      n2.callDepth?.isSome && checkStackAllocNodeCert rf ctx n2) ||
    ((nodeSiteWithFacts? (LowerRegFacts.atLoc ctx.target rf n1.irLoc) ctx n1).isSome &&
      n1.callDepth?.isSome && checkStackAllocNodeCert rf ctx n1)
def checkCursorReplayBundle (b : CursorReplayBundle) (ctx : LowerCtx) : Bool :=
  checkFrameLayout b.frame ctx.target && checkCertCallDepths b.frame ctx &&
  checkAllocFrontier b.frame b.alloc ctx && checkNoCodeAlias ctx &&
  checkSiteNodeConsistency ctx && checkClockLayout b.frame b.clock ctx &&
  checkBoundaryLoads b.frame b.loads ctx
/-- All five cursor-side runtime obligations bundled for `LowerABIEndToEnd` and consumer kits. -/
structure CursorObligations (priv : Input → Ptr → Prop) (ctx : LowerCtx) (x : Input) : Prop where
  scratch : ReachableScratchAt priv ctx x
  access : ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s →
    BoundaryLoadsOutsidePrivate ctx { x with privateRegion := priv x } s
  frontier : Cursor.ReachableFrontierAt ctx x
  clock : ReachableDisplacedClockAt priv ctx x
  privSub : ∀ a, priv x a → backendPrivate a ∧ a.toNat < ACC_MEM_LO.toNat
private theorem siteNodeConsistency_sound {ctx : LowerCtx} (h : checkSiteNodeConsistency ctx = true) :
    ∀ (nid : Nat) n, ctx.cert.nodes[nid]? = some n → ∀ n2 ∈ ctx.cert.nodes.toList, n2.srcCode = n.srcCode →
      (∃ s2 d2, nodeSite? ctx n2 = some s2 ∧ n2.callDepth? = some d2 ∧ checkStackAllocNode ctx n2 = true) →
      ∃ s1 d1, nodeSite? ctx n = some s1 ∧ n.callDepth? = some d1 ∧ checkStackAllocNode ctx n = true := by
  intro nid n hn n2 hn2 hCode ⟨s2, d2, hS2, hD2, hC2⟩
  have hMem1 := (Array.getElem?_eq_some_iff.mp hn).2 ▸ Array.getElem_mem_toList (Array.getElem?_eq_some_iff.mp hn).1
  have hPair := List.all_eq_true.mp (List.all_eq_true.mp h n hMem1) n2 hn2
  unfold nodeSite? at hS2 ⊢
  unfold checkStackAllocNode at hC2 ⊢
  simp only [hCode.symm, bne_self_eq_false, hS2, hD2, hC2, Option.isSome_some, Bool.and_true,
    Bool.not_true, Bool.false_or, Bool.and_eq_true] at hPair
  obtain ⟨⟨hS1, hD1⟩, hC1⟩ := hPair
  exact ⟨_, _, (Option.isSome_iff_exists.mp hS1).choose_spec, (Option.isSome_iff_exists.mp hD1).choose_spec, hC1⟩
/-- M13d core theorem 2 (`cursorConditions_of_replay`): discharges ALL five cursor-side runtime
    obligations from a single `checkCursorReplayBundle` check. -/
theorem cursorConditions_of_replay {b : CursorReplayBundle} {ctx : LowerCtx} {x : Input}
    (hBundle : checkCursorReplayBundle b ctx = true)
    (hSpLo : STACK_MEM_LO.toNat + b.frame.maxFrameBytes ≤ x.initStackSp.toNat)
    (hSpHi : x.initStackSp.toNat + 4096 * b.frame.maxDepth ≤ STACK_MEM_HI.toNat)
    (hSpAlign : x.initStackSp.toNat % 8 = 0) (hTrack : MonoTrackable ctx x)
    (hBump : ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s → SrcBumpReady b.clock x s)
    (hAcc : ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s →
      BoundaryAddrsInAccountMem ctx s)
    (hExtra : ∀ s, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) s →
      ExtraSyscallSafe b.loads (lowerPrivate b.frame x) s) :
    CursorObligations (lowerPrivate b.frame) ctx x := by
  simp only [checkCursorReplayBundle, Bool.and_eq_true] at hBundle
  obtain ⟨⟨⟨⟨⟨⟨hLay, hDepths⟩, hAlloc⟩, hNoAlias⟩, hSiteC⟩, hClock⟩, hBnd⟩ := hBundle
  have hObs := lowerPrivate_sub_observation (of_decide_eq_true ((Bool.and_eq_true _ _).mp hBnd).1) hSpLo hSpHi
  exact ⟨reachableScratchAt_of_layout hLay hDepths x,
    reachable_boundaryLoadsOutsidePrivate hBnd hSpLo hSpHi hAcc hExtra,
    reachableFrontierAt_of_nodeFrontier hAlloc hNoAlias hTrack (siteNodeConsistency_sound hSiteC),
    reachable_clock hClock hSpLo hSpHi hSpAlign hBump, fun a ha => ⟨hObs.1 a ha, hObs.2.1 a ha⟩⟩
/-- Lift `CursorObligations` directly into `LowerProgramReplay.cursor_sound`. -/
theorem lowerRefinesCursorAt_of_replay (r : LowerProgramReplay .cursorScratch)
    (hRf : r.regFacts.cert = LowerRegFacts.computeRegFacts r.target)
    (hNf : r.narrowFacts.cert = LowerNarrowMask.computeNarrowFacts r.target)
    {b : CursorReplayBundle} {x : Input} (hObs : CursorObligations (lowerPrivate b.frame) r.ctx x) :
    LowerRefinesCursorAt (lowerPrivate b.frame) r.monoProg r.rodata r.target x :=
  r.cursor_sound hRf hNf (lowerPrivate b.frame) x hObs.scratch hObs.access hObs.frontier hObs.clock
/-- Discharge `CertifiedProgramAuto.CursorScratchRuntimeObligations` from `CursorObligations`. -/
theorem cursorScratchRuntimeObligations_of_replay {env entry opts sz hex}
    {art : StrictElfArtifact env entry opts sz hex} {dispatch : Ptr → SolanaM Unit}
    {fcert : FrameLayoutCert} {x : Input} {s : SvmState} (hCS : art.evidence.cursorScratch = true)
    (hCorr : EntrypointSemantics.SourceCorrespondence dispatch art.evidence.monoProg art.evidence.rodata)
    (hObs : CursorObligations (lowerPrivate fcert)
      ⟨art.evidence.monoProg, art.evidence.rodata, art.result.rawProg, art.evidence.lowerCert⟩ (abiObservationInput x))
    (hAdm : RuntimeAdmissibility art.result.optProg art.result.entryCert art.result.helperCerts x)
    (hRep : EntrypointSemantics.InputRep x s) :
    CursorScratchRuntimeObligations art dispatch (lowerPrivate fcert) x s :=
  ⟨hCS, hCorr, hObs.scratch, hObs.access, hObs.frontier, hObs.clock,
    fun a ha => Or.inl (hObs.privSub a ha).1.2, hAdm, hRep⟩
/-- Discharge `CheckedProgramAuto.CheckedCursorRuntimeObligations` from `CursorObligations`. -/
theorem checkedCursorRuntimeObligations_of_replay {sz hex} {art : CheckedArtifact sz hex}
    {dispatch : Ptr → SolanaM Unit} {fcert : FrameLayoutCert} {x : Input} {s : SvmState}
    (hCS : art.evidence.cursorScratch = true)
    (hCorr : EntrypointSemantics.SourceCorrespondence dispatch art.evidence.monoProg art.evidence.rodata)
    (hObs : CursorObligations (lowerPrivate fcert)
      ⟨art.evidence.monoProg, art.evidence.rodata, art.result.rawProg, art.evidence.lowerCert⟩ (abiObservationInput x))
    (hAdm : RuntimeAdmissibility art.result.optProg art.result.entryCert art.result.helperCerts x)
    (hRep : EntrypointSemantics.InputRep x s) :
    CheckedCursorRuntimeObligations art dispatch (lowerPrivate fcert) x s :=
  ⟨hCS, hCorr, hObs.scratch, hObs.access, hObs.frontier, hObs.clock,
    fun a ha => Or.inl (hObs.privSub a ha).1.2, hAdm, hRep⟩

/-! ### 3. Concrete Non-Vacuous End-to-End Witness & Negative Rejection Checks -/
def e2eClockCode : MonoCode :=
  .letBind 20 (.app `LeanSVM.rawStackAlloc [.lit (.uint64 40), .erased])
    (.letBind 21 (.proj 0 20) (.letBind 22 (.externCall "sol_get_clock_sysvar" [.var 21])
      (.letBind 23 (.app `LeanSVM.rawLoadU64 [.var 21, .erased]) (.letBind 24 (.proj 0 23) (.ret 24)))))
def e2eAllocCode : MonoCode := .letBind 4 (.app `LeanSVM.rawStackAlloc [.lit (.uint64 16), .erased]) (.ret 3)
def e2eCallCode : MonoCode := .letBind 3 (.app `e2eHelper [.var 0]) e2eAllocCode
def e2eLoadCode : MonoCode := .letBind 2 (.app `LeanSVM.rawLoadU64 [.var 0, .erased]) e2eCallCode
def e2eBranchCode : MonoCode := .cases 1 [(0, [], e2eLoadCode), (1, [], e2eClockCode)] none
def e2eEntryBody : MonoCode := .letBind 1 (.atom (.lit (.uint64 0))) e2eBranchCode
def e2eHelperBody : MonoCode := .letBind 10 (.atom (.lit (.uint64 7))) (.ret 10)
def e2eSource : MonoProgram :=
  ⟨`e2eEntry, [⟨`e2eEntry, [0], e2eEntryBody⟩, ⟨`e2eHelper, [0], e2eHelperBody⟩]⟩
def e2eHelperIR : Func :=
  { name := "e2eHelper", labelPrefix := "e2eHelper", isEntry := false, params := #[0], stackAllocBytes := 16,
    nextVReg := 2, blocks := #[⟨0, #[], #[.storeStackImm .b8 (-8) 0, .constImm 1 7], .ret 1⟩] }
def e2eEntryIR : Func :=
  { name := "e2eEntry", labelPrefix := "", isEntry := true, params := #[0], stackAllocBytes := 112, nextVReg := 9,
    blocks := #[⟨0, #[], #[.constImm 1 0], .brCmpImm .eq 1 0 1 #[] 2 #[]⟩,
      ⟨1, #[], #[.load .b8 2 0 0, .stackAddr 3 (-16), .storeStack .b8 (-16) 0,
        .call (some 4) "e2eHelper" #[3], .stackAddr 5 (-16)], .ret 4⟩,
      ⟨2, #[], #[.stackAddr 6 (-56), .syscall (some 7) "sol_get_clock_sysvar" #[6], .load .b8 8 6 0], .ret 8⟩] }
def e2eProg : Program := { entry := e2eEntryIR, helpers := #[e2eHelperIR], rodata := ByteArray.empty }
def e2eNodes : Array LowerNode := #[
  ⟨0, e2eEntryBody, ⟨none, 0, 0⟩, [], [], some 0, .val, [1], .direct none⟩,
  ⟨1, e2eBranchCode, ⟨none, 0, 1⟩, [], [], some 0, .control, [2, 8], .direct none⟩,
  ⟨2, e2eLoadCode, ⟨none, 1, 0⟩, [], [], some 0, .mem, [3], .direct none⟩,
  ⟨3, e2eCallCode, ⟨none, 1, 1⟩, [], [], some 0, .argPack, [4, 6], .direct none⟩,
  ⟨4, e2eHelperBody, ⟨some "e2eHelper", 0, 0⟩, [], [], some 1, .val, [5], .direct none⟩,
  ⟨5, .ret 10, ⟨some "e2eHelper", 0, 1⟩, [], [], some 1, .helperRet, [], .direct none⟩,
  ⟨6, e2eAllocCode, ⟨none, 1, 4⟩, [], [], some 0, .mem, [7], .direct none⟩,
  ⟨7, .ret 3, ⟨none, 1, 5⟩, [(4, .ctorTag 0 [.reg 5, .erased])], [], some 0, .ret, [], .direct none⟩,
  ⟨8, e2eClockCode, ⟨none, 2, 0⟩, [], [], some 0, .mem, [9], .direct none⟩,
  ⟨9, .ret 24, ⟨none, 2, 3⟩, [], [], some 0, .ret, [], .direct none⟩ ]
def e2eCtx : LowerCtx := ⟨e2eSource, [], e2eProg, ⟨e2eNodes, 0, #[]⟩⟩
def e2eBundle : CursorReplayBundle :=
  ⟨⟨1, 128, 1, [("e2eHelper", 0)]⟩, ⟨#[⟨0, none⟩, ⟨0, none⟩, ⟨0, none⟩, ⟨0, none⟩, ⟨0, some 0⟩,
    ⟨0, some 0⟩, ⟨0, none⟩, ⟨-16, none⟩, ⟨0, none⟩, ⟨-40, none⟩]⟩, ⟨-56, -96, 40, 112⟩, ⟨[2], [], []⟩⟩
private inductive DetTrace (m : MonoProgram) (ro : MonoRodata) : MonoState → List MonoState → Prop where
  | nil (s : MonoState) : (∀ s', ¬ MonoStep m ro s s') → DetTrace m ro s []
  | cons {s s' rest} : MonoStep m ro s s' → DetTrace m ro s' rest → DetTrace m ro s (s' :: rest)
private theorem star_mem_detTrace {m ro} : ∀ {s₀ s : MonoState} {ts : List MonoState},
    DetTrace m ro s₀ ts → MonoStepStar m ro s₀ s → s = s₀ ∨ s ∈ ts
  | _, _, _, _, .refl _ => Or.inl rfl | _, _, _, .nil _ hNo, .step h1 _ => absurd h1 (hNo _)
  | _, _, _, .cons hStep hRest, .step h1 hStar => by
    have hEq := monoStep_deterministic h1 hStep
    subst hEq
    exact (star_mem_detTrace hRest hStar).elim (fun h => Or.inr (h ▸ List.mem_cons_self))
      (fun h => Or.inr (List.mem_cons_of_mem _ h))
private theorem noLoad_noSha {ctx : LowerCtx} {code : MonoCode} {env k mc}
    (hNL : ∀ dst fn args body w, code = .letBind dst (.app fn args) body → loadOps.lookup fn = some w → False)
    (hNS : ∀ dst args body, code = .letBind dst (.externCall "sol_sha256" args) body → False) :
    BoundaryAddrsInAccountMem ctx (.running code env k mc) :=
  ⟨fun _ _ dst fn args body _ _ _ w _ h hC hLk _ =>
      False.elim (hNL dst fn args body w ((MonoState.running.inj h).1.trans hC) hLk),
   fun _ _ dst args body _ _ _ _ _ _ h hC _ =>
      False.elim (hNS dst args body ((MonoState.running.inj h).1.trans hC))⟩
/-- Non-vacuous M13d witness exercising `cursorConditions_of_replay` with ABI scratch (`-16`/`4088`),
    `rawStackAlloc` (`-16`), displaced clock (`-56`/`-96`), and boundary account load (`ACC_MEM_LO`). -/
theorem witness_m13d_endToEnd (mem : UInt64 → UInt8) (host : Host) :
    let x := LowerReachSafety.witnessInput mem host
    checkCursorReplayBundle e2eBundle e2eCtx = true ∧
    displacedClockOff? e2eCtx e2eNodes[8] = some (-56 : Int16) ∧
    CursorObligations (lowerPrivate e2eBundle.frame) e2eCtx x := by
  let x := LowerReachSafety.witnessInput mem host
  let mc0 : MonoMach := ⟨mem, host, STACK_MEM_LO + 4096⟩
  let sp1 : UInt64 := (STACK_MEM_LO + 4096) - sourceAlign8 16
  let mc1 : MonoMach := ⟨mem, { host with stackSp := sp1 }, sp1⟩
  let eh0 := MonoEnv.empty.bind 0 (.scalar ACC_MEM_LO)
  let e1 := eh0.bind 1 (.scalar 0)
  let e2 := e1.bind 2 (okVal (.scalar (loadBytes mem ACC_MEM_LO .b8)))
  let e3 := e2.bind 3 (.scalar 7)
  let s0 : MonoState := .running e2eEntryBody eh0 [] mc0
  let s1 : MonoState := .running e2eBranchCode e1 [] mc0
  let s2 : MonoState := .running e2eLoadCode e1 [] mc0
  let s3 : MonoState := .running e2eCallCode e2 [] mc0
  let s4 : MonoState := .running e2eHelperBody eh0 [.call 3 e2eAllocCode e2] mc0
  let s5 : MonoState := .running (.ret 10) (eh0.bind 10 (.scalar 7)) [.call 3 e2eAllocCode e2] mc0
  let s6 : MonoState := .running e2eAllocCode e3 [] mc0
  let s7 : MonoState := .running (.ret 3) (e3.bind 4 (okVal (.scalar sp1))) [] mc1
  let sh : MonoState := .halted ⟨7, mem, { host with stackSp := sp1 }⟩
  have hTr : DetTrace e2eSource [] s0 [s1, s2, s3, s4, s5, s6, s7, sh] :=
    .cons (.letVal rfl) (.cons (.casesTake rfl) (.cons (.letVal rfl) (.cons (.letCall rfl)
      (.cons (.letVal rfl) (.cons (.retFrame rfl) (.cons (.letVal rfl) (.cons (.retTop rfl)
        (.nil _ (fun _ h => by dsimp only [sh] at h
                               cases h)))))))))
  have hReach : ∀ s, MonoStepStar e2eSource [] (MonoState.init e2eSource x) s →
      s = s0 ∨ s = s1 ∨ s = s2 ∨ s = s3 ∨ s = s4 ∨ s = s5 ∨ s = s6 ∨ s = s7 ∨ s = sh := fun s hs => by
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using
      star_mem_detTrace hTr (show MonoStepStar e2eSource [] s0 s from hs)
  have hr0 : ReachableAllocNode e2eCtx x 0 [] s0 := .init rfl rfl rfl
  have hr1 : ReachableAllocNode e2eCtx x 1 [] s1 := .stepLocal hr0 (.letVal rfl) rfl List.mem_cons_self rfl rfl
  have hr2 : ReachableAllocNode e2eCtx x 2 [] s2 := .stepLocal hr1 (.casesTake rfl) rfl List.mem_cons_self rfl rfl
  have hr3 : ReachableAllocNode e2eCtx x 3 [] s3 := .stepLocal hr2 (.letVal rfl) rfl List.mem_cons_self rfl rfl
  have hr4 : ReachableAllocNode e2eCtx x 4 [6] s4 :=
    .stepCall hr3 rfl rfl List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) rfl rfl rfl rfl
  have hr5 : ReachableAllocNode e2eCtx x 5 [6] s5 := .stepLocal hr4 (.letVal rfl) rfl List.mem_cons_self rfl rfl
  have hr6 : ReachableAllocNode e2eCtx x 6 [] s6 := .stepRet hr5 rfl rfl rfl
  have hr7 : ReachableAllocNode e2eCtx x 7 [] s7 := .stepLocal hr6 (.letVal rfl) rfl List.mem_cons_self rfl rfl
  have hBundle : checkCursorReplayBundle e2eBundle e2eCtx = true := by decide +kernel
  have hTrack : MonoTrackable e2eCtx x := fun _ _ _ _ hs => match hReach _ hs with
    | .inl h => ⟨0, [], h ▸ hr0⟩ | .inr (.inl h) => ⟨1, [], h ▸ hr1⟩ | .inr (.inr (.inl h)) => ⟨2, [], h ▸ hr2⟩
    | .inr (.inr (.inr (.inl h))) => ⟨3, [], h ▸ hr3⟩ | .inr (.inr (.inr (.inr (.inl h)))) => ⟨4, [6], h ▸ hr4⟩
    | .inr (.inr (.inr (.inr (.inr (.inl h))))) => ⟨5, [6], h ▸ hr5⟩
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))) => ⟨6, [], h ▸ hr6⟩
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))) => ⟨7, [], h ▸ hr7⟩
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr h))))))) => absurd h (by simp [sh])
  have hSp0 : (STACK_MEM_LO + 4096).toNat - 40 ≤ (STACK_MEM_LO + 4096).toNat ∧
      (STACK_MEM_LO + 4096).toNat ≤ (STACK_MEM_LO + 4096).toNat ∧ (STACK_MEM_LO + 4096).toNat % 8 = 0 := by decide
  have hSp1 : (STACK_MEM_LO + 4096).toNat - 40 ≤ ((STACK_MEM_LO + 4096) - sourceAlign8 16).toNat ∧
      ((STACK_MEM_LO + 4096) - sourceAlign8 16).toNat ≤ (STACK_MEM_LO + 4096).toNat ∧
      ((STACK_MEM_LO + 4096) - sourceAlign8 16).toNat % 8 = 0 := by decide
  have hBump : ∀ s, MonoStepStar e2eSource [] (MonoState.init e2eSource x) s →
      SrcBumpReady e2eBundle.clock x s := fun s hs _ _ _ _ hms => by
    rcases hReach s hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (obtain ⟨_, _, _, rfl⟩ := MonoState.running.inj hms
                   exact hSp0)
    · obtain ⟨_, _, _, rfl⟩ := MonoState.running.inj hms
      exact hSp1
    · exact absurd hms (by simp [sh])
  have hAcc : ∀ s, MonoStepStar e2eSource [] (MonoState.init e2eSource x) s →
      BoundaryAddrsInAccountMem e2eCtx s := fun s hs => by
    rcases hReach s hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact noLoad_noSha (fun _ _ _ _ _ h _ => nomatch h) (fun _ _ _ h => nomatch h)
    · exact noLoad_noSha (fun _ _ _ _ _ h _ => nomatch h) (fun _ _ _ h => nomatch h)
    · refine ⟨fun _ _ _ _ _ _ _ _ _ _ _ h hC hLk hHd => ?_,
              fun _ _ _ _ _ _ _ _ _ _ _ h hC _ => nomatch ((MonoState.running.inj h).1.trans hC)⟩
      obtain ⟨hEqC, rfl, rfl, rfl⟩ := MonoState.running.inj h
      cases hEqC.trans hC
      simp only [loadOps, List.lookup, beq_self_eq_true] at hLk
      cases hLk
      simp only [List.head?_cons, Option.bind_some, evalAtom, e1, eh0, MonoEnv.bind] at hHd
      cases hHd
      exact ⟨by decide, by decide⟩
    · exact noLoad_noSha (fun _ _ _ _ _ h hLk => by
        cases h
        rw [show loadOps.lookup `e2eHelper = none from by decide] at hLk
        cases hLk) (fun _ _ _ h => nomatch h)
    · exact noLoad_noSha (fun _ _ _ _ _ h _ => nomatch h) (fun _ _ _ h => nomatch h)
    · exact noLoad_noSha (fun _ _ _ _ _ h _ => nomatch h) (fun _ _ _ h => nomatch h)
    · exact noLoad_noSha (fun _ _ _ _ _ h hLk => by
        cases h
        rw [show loadOps.lookup `LeanSVM.rawStackAlloc = none from by decide] at hLk
        cases hLk) (fun _ _ _ h => nomatch h)
    · exact noLoad_noSha (fun _ _ _ _ _ h _ => nomatch h) (fun _ _ _ h => nomatch h)
    · exact ⟨fun _ _ _ _ _ _ _ _ _ _ _ h _ _ _ => absurd h (by simp [sh]),
             fun _ _ _ _ _ _ _ _ _ _ _ h _ _ => absurd h (by simp [sh])⟩
  obtain ⟨hLo, hHi, hAl⟩ : STACK_MEM_LO.toNat + 128 ≤ (STACK_MEM_LO + 4096).toNat ∧
      (STACK_MEM_LO + 4096).toNat + 4096 * 1 ≤ STACK_MEM_HI.toNat ∧ (STACK_MEM_LO + 4096).toNat % 8 = 0 := by decide
  exact ⟨hBundle, by decide +kernel, cursorConditions_of_replay hBundle hLo hHi hAl
    hTrack hBump hAcc (fun _ _ => extraSyscallSafe_nil rfl _ _)⟩
/-- Negative rejection checks: undeclared loads, stack-region literal loads, unapproved syscalls, SHA-256. -/
theorem boundaryLoads_rejects_invalid :
    let mkBad (c : MonoCode) (r : LowerRule) : LowerCtx :=
      { e2eCtx with cert := ⟨#[⟨0, c, ⟨none, 0, 0⟩, [], [], some 0, r, [], .direct none⟩], 0, #[]⟩ }
    checkBoundaryLoads e2eBundle.frame ⟨[], [], []⟩ e2eCtx = false ∧
    checkBoundaryLoads e2eBundle.frame ⟨[0], [], []⟩
      (mkBad (.letBind 1 (.app `LeanSVM.rawLoadU64 [.lit (.uint64 STACK_MEM_LO), .erased]) (.ret 1)) .mem) = false ∧
    checkBoundaryLoads e2eBundle.frame ⟨[], [], []⟩
      (mkBad (.letBind 1 (.externCall "sol_invoke_signed_c" [.var 0]) (.ret 1)) .syscall) = false ∧
    checkBoundaryLoads e2eBundle.frame ⟨[], [], []⟩
      (mkBad (.letBind 1 (.externCall "sol_sha256" [.var 0, .var 1, .var 2]) (.ret 1)) .syscall) = false :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerReachEndToEnd."
end LeanSVM.Compiler.LowerReachEndToEnd
