import LeanSVM.Compiler.LowerTrace
import LeanSVM.Verify.Hygiene

/-!
Kernel-verified regressions for Option A (Ref #69, #70):
1. Sequential `rawStackAlloc` sites stacked from `r10` downward (`-104`, `-248`) with a
   packed ABI return slot below them (`-264`), accepted by `LowerStackAlloc.checkStackAllocNode`
   and `LowerABIEndToEnd.validateLowerProgramABICursorScratch`.
2. Negative tests rejecting forged displaced offsets and overlapping sibling allocations.
3. `LowerRegFacts.known` canonical mask propagation across join block parameters for `UInt32.decEq`.
-/

namespace LeanSVM.Compiler.LowerTraceMultiAllocRegression

open LeanSVM LeanSVM.SBPF LeanSVM.Compiler
open LeanSVM.Compiler.LowerSource LeanSVM.Compiler.LowerSemantics
open LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerCertificate
open LeanSVM.Compiler.LowerStackAlloc LeanSVM.Compiler.LowerABIEndToEnd
open LeanSVM.Compiler.LowerTrace

/-! ## Fixture 1: Sequential `rawStackAlloc`s (`-104`, `-248`) with ABI pack below (`-264`) -/

private def okHelperSource : MonoDecl :=
  ⟨`okHelper, [0, 1], .letBind 2 (.ctor 0 [.erased, .erased]) (.ret 2)⟩

private def seqAllocSite2Code : MonoCode :=
  .letBind 7 (.app `LeanSVM.rawStackAlloc [.var 6, .var 5])
    (.cases 7
      [(0, [8, 9],
        .letBind 10 (.app `okHelper [.var 0, .var 9])
          (.cases 10
            [(0, [11, 12], .ret 8),
             (1, [13, 14], .ret 13)]
            none))]
      none)

private def seqAllocSite1Code : MonoCode :=
  .letBind 3 (.app `LeanSVM.rawStackAlloc [.var 2, .var 1])
    (.cases 3
      [(0, [4, 5],
        .letBind 6 (.atom (.lit (.uint64 144))) seqAllocSite2Code)]
      none)

private def seqAllocBody : MonoCode :=
  .letBind 1 (.atom .erased)
    (.letBind 2 (.atom (.lit (.uint64 104))) seqAllocSite1Code)

private def seqAllocSource : MonoProgram :=
  ⟨`seqAllocEntry, [okHelperSource, ⟨`seqAllocEntry, [0], seqAllocBody⟩]⟩

private def okHelperFunc : Func :=
  { name := "okHelper"
    labelPrefix := "fn_0_"
    isEntry := false
    params := #[0, 1]
    blocks := #[
      { id := 0
        params := #[]
        stmts := #[.constImm 2 0, .store .b8 1 0 2, .constImm 3 0]
        term := .ret 3 }
    ]
    stackAllocBytes := 0
    nextVReg := 4 }

private def seqAllocTarget (off1 off2 packOff : Int16) (frameBytes : Nat) : Program :=
  { entry := {
      name := "seqAllocEntry"
      params := #[0]
      blocks := #[
        { id := 0
          params := #[]
          stmts := #[
            .constImm 1 104,
            .stackAddr 2 off1,
            .constImm 3 144,
            .stackAddr 4 off2,
            .stackAddr 5 packOff,
            .call (some 6) "fn_0_" #[0, 5]
          ]
          term := .brCmpImm .eq 6 0 1 #[] 2 #[] },
        { id := 1
          params := #[]
          stmts := #[]
          term := .ret 4 },
        { id := 2
          params := #[]
          stmts := #[.loadStack .b8 7 (Int16.ofInt (packOff.toInt + 8))]
          term := .ret 7 }
      ]
      stackAllocBytes := frameBytes
      nextVReg := 8 }
    helpers := #[okHelperFunc]
    rodata := ByteArray.empty }

private def seqAllocTargetOk : Program := seqAllocTarget (-104) (-248) (-264) 264

private def seqAllocEmit : Except String LowerEvidence :=
  emitRaw `seqAllocEntry seqAllocTargetOk seqAllocSource []

private def seqAllocCert : LowerCert :=
  match seqAllocEmit with
  | .ok e => e.lowerCert
  | .error _ => ⟨#[], 0, #[]⟩

private def seqAllocCtx : LowerCtx := ⟨seqAllocSource, [], seqAllocTargetOk, seqAllocCert⟩

private def allocNodesOf (cert : LowerCert) : List LowerNode :=
  cert.nodes.toList.filter fun n =>
    match n.srcCode with
    | .letBind _ (.app `LeanSVM.rawStackAlloc _) _ => true
    | _ => false

theorem seqAlloc_replay_ok : seqAllocEmit.isOk = true := by
  decide +kernel

theorem seqAlloc_both_sites_checked :
    (allocNodesOf seqAllocCert).length = 2 ∧
    (allocNodesOf seqAllocCert).all (checkStackAllocNode seqAllocCtx) = true := by
  decide +kernel

theorem seqAlloc_cursorScratch_validated :
    validateLowerProgramABICursorScratch seqAllocSource [] seqAllocTargetOk seqAllocCert = true := by
  decide +kernel

theorem seqAlloc_forged_displaced_rejected :
    let badProg := seqAllocTarget (-120) (-264) (-16) 264
    let badCtx : LowerCtx := ⟨seqAllocSource, [], badProg, seqAllocCert⟩
    (allocNodesOf seqAllocCert).all (checkStackAllocNode badCtx) = false ∧
    validateLowerProgramABICursorScratch seqAllocSource [] badProg seqAllocCert = false := by
  decide +kernel

theorem seqAlloc_overlapping_sibling_rejected :
    let badProg := seqAllocTarget (-104) (-200) (-264) 264
    let badCtx : LowerCtx := ⟨seqAllocSource, [], badProg, seqAllocCert⟩
    (allocNodesOf seqAllocCert).all (checkStackAllocNode badCtx) = false ∧
    validateLowerProgramABICursorScratch seqAllocSource [] badProg seqAllocCert = false := by
  decide +kernel

theorem seqAlloc_reversed_order_rejected :
    let badProg := seqAllocTarget (-248) (-144) (-264) 264
    let badCtx : LowerCtx := ⟨seqAllocSource, [], badProg, seqAllocCert⟩
    (allocNodesOf seqAllocCert).all (checkStackAllocNode badCtx) = false ∧
    validateLowerProgramABICursorScratch seqAllocSource [] badProg seqAllocCert = false := by
  decide +kernel

/-- Isolated overlapping-sibling negative test: both allocation sites satisfy `stackOffsetValid`
    (frame-top offsets `-104` and `-144`), so rejection is strictly due to reservation-overlap. -/
theorem seqAlloc_overlap_isolated_rejected :
    let badProg := seqAllocTarget (-104) (-144) (-264) 264
    let badCtx : LowerCtx := ⟨seqAllocSource, [], badProg, seqAllocCert⟩
    let rf := LowerRegFacts.computeRegFacts badProg
    (allocNodesOf seqAllocCert).all (fun n =>
      match nodeSiteWithFacts? (LowerRegFacts.atLoc badProg rf n.irLoc) badCtx n,
          n.irLoc.func? badProg with
      | some site, some f => stackOffsetValid (prevAllocSites rf badCtx f n) site
      | _, _ => false) = true ∧
    (allocNodesOf seqAllocCert).all (checkStackAllocNode badCtx) = false ∧
    validateLowerProgramABICursorScratch seqAllocSource [] badProg seqAllocCert = false := by
  decide +kernel

private theorem seqAlloc_nodeSites_spec :
    seqAllocCtx.cert.nodes.toList.all (fun n =>
      match nodeSite? seqAllocCtx n with
      | none => true
      | some site =>
        n.callDepth? == some 0 &&
          ((n.srcCode == seqAllocSite1Code && site.off == (-104 : Int16) && site.bytes == 104) ||
           (n.srcCode == seqAllocSite2Code && site.off == (-248 : Int16) && site.bytes == 144))) =
      true := by
  decide +kernel

private theorem stepStar_det_cons {m ro s a b} (hs : MonoStep m ro s a)
    (hstar : MonoStepStar m ro s b) : b = s ∨ MonoStepStar m ro a b := by
  cases hstar with
  | refl => exact Or.inl rfl
  | step hs' hrest =>
    cases monoStep_deterministic hs hs'
    exact Or.inr hrest

private theorem seqAlloc_reachable_sp (x : Input) :
    ∀ s, MonoStepStar seqAllocSource [] (MonoState.init seqAllocSource x) s →
      ∀ code env k mc, s = .running code env k mc →
        (code = seqAllocSite1Code → mc.sp = x.initStackSp) ∧
        (code = seqAllocSite2Code → mc.sp = x.initStackSp - 104) := by
  let mc0 : MonoMach := ⟨x.initMem, x.hostState, x.initStackSp⟩
  let sp1 : UInt64 := x.initStackSp - 104
  let mc1 : MonoMach := { mc0 with sp := sp1, host := { mc0.host with stackSp := sp1 } }
  let sp2 : UInt64 := sp1 - 144
  let mc2 : MonoMach := { mc1 with sp := sp2, host := { mc1.host with stackSp := sp2 } }
  let e0 : MonoEnv := MonoEnv.empty.bind 0 (.scalar x.ptr)
  let e1 : MonoEnv := e0.bind 1 .erased
  let e2 : MonoEnv := e1.bind 2 (.scalar 104)
  let e3 : MonoEnv := e2.bind 3 (okVal (.scalar sp1))
  let e4 : MonoEnv := (e3.bind 4 (.scalar sp1)).bind 5 .erased
  let e5 : MonoEnv := e4.bind 6 (.scalar 144)
  let e6 : MonoEnv := e5.bind 7 (okVal (.scalar sp2))
  let e7 : MonoEnv := (e6.bind 8 (.scalar sp2)).bind 9 .erased
  let eh0 : MonoEnv := (MonoEnv.empty.bind 0 (.scalar x.ptr)).bind 1 .erased
  let eh1 : MonoEnv := eh0.bind 2 (.ctor 0 [.erased, .erased])
  let e8 : MonoEnv := e7.bind 10 (.ctor 0 [.erased, .erased])
  let e9 : MonoEnv := (e8.bind 11 .erased).bind 12 .erased
  let c10 : MonoCode := .cases 10 [(0, [11, 12], .ret 8), (1, [13, 14], .ret 13)] none
  let k0 : List MonoFrame := [⟨10, c10, e7⟩]
  have hinit : MonoState.init seqAllocSource x = .running seqAllocBody e0 [] mc0 := rfl
  have h01 : MonoStep seqAllocSource []
      (.running seqAllocBody e0 [] mc0)
      (.running (.letBind 2 (.atom (.lit (.uint64 104))) seqAllocSite1Code) e1 [] mc0) :=
    .letVal rfl
  have h12 : MonoStep seqAllocSource []
      (.running (.letBind 2 (.atom (.lit (.uint64 104))) seqAllocSite1Code) e1 [] mc0)
      (.running seqAllocSite1Code e2 [] mc0) :=
    .letVal rfl
  have h23 : MonoStep seqAllocSource []
      (.running seqAllocSite1Code e2 [] mc0)
      (.running (.cases 3 [(0, [4, 5],
        .letBind 6 (.atom (.lit (.uint64 144))) seqAllocSite2Code)] none) e3 [] mc1) :=
    .letVal rfl
  have h34 : MonoStep seqAllocSource []
      (.running (.cases 3 [(0, [4, 5],
        .letBind 6 (.atom (.lit (.uint64 144))) seqAllocSite2Code)] none) e3 [] mc1)
      (.running (.letBind 6 (.atom (.lit (.uint64 144))) seqAllocSite2Code) e4 [] mc1) :=
    .casesTake (by simp [casesTarget, e3, MonoEnv.bind, okVal, selectAlt, bindAll, e4])
  have h45 : MonoStep seqAllocSource []
      (.running (.letBind 6 (.atom (.lit (.uint64 144))) seqAllocSite2Code) e4 [] mc1)
      (.running seqAllocSite2Code e5 [] mc1) :=
    .letVal rfl
  have h56 : MonoStep seqAllocSource []
      (.running seqAllocSite2Code e5 [] mc1)
      (.running (.cases 7 [(0, [8, 9],
        .letBind 10 (.app `okHelper [.var 0, .var 9]) c10)] none) e6 [] mc2) :=
    .letVal rfl
  have h67 : MonoStep seqAllocSource []
      (.running (.cases 7 [(0, [8, 9],
        .letBind 10 (.app `okHelper [.var 0, .var 9]) c10)] none) e6 [] mc2)
      (.running (.letBind 10 (.app `okHelper [.var 0, .var 9]) c10) e7 [] mc2) :=
    .casesTake (by simp [casesTarget, e6, MonoEnv.bind, okVal, selectAlt, bindAll, e7])
  have h78 : MonoStep seqAllocSource []
      (.running (.letBind 10 (.app `okHelper [.var 0, .var 9]) c10) e7 [] mc2)
      (.running (.letBind 2 (.ctor 0 [.erased, .erased]) (.ret 2)) eh0 k0 mc2) :=
    .letCall (by
      simp [evalRhs, evalAtoms, evalAtom, e7, e6, e5, e4, e3, e2, e1, e0, MonoEnv.bind,
        findDecl, seqAllocSource, okHelperSource, bindAll, eh0])
  have h89 : MonoStep seqAllocSource []
      (.running (.letBind 2 (.ctor 0 [.erased, .erased]) (.ret 2)) eh0 k0 mc2)
      (.running (.ret 2) eh1 k0 mc2) :=
    .letVal rfl
  have h9a : MonoStep seqAllocSource []
      (.running (.ret 2) eh1 k0 mc2)
      (.running c10 e8 [] mc2) :=
    .retFrame (by simp [eh1, MonoEnv.bind])
  have hab : MonoStep seqAllocSource []
      (.running c10 e8 [] mc2)
      (.running (.ret 8) e9 [] mc2) :=
    .casesTake (by simp [casesTarget, e8, MonoEnv.bind, selectAlt, bindAll, e9])
  have hbc : MonoStep seqAllocSource []
      (.running (.ret 8) e9 [] mc2)
      (.halted ⟨sp2, mc2.mem, mc2.host⟩) :=
    .retTop (by simp [e9, e8, e7, MonoEnv.bind, entryCode])
  intro s hr code env k mc hs
  rw [hinit] at hr
  rcases stepStar_det_cons h01 hr with rfl | hr
  · cases hs
    exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
  rcases stepStar_det_cons h12 hr with rfl | hr
  · cases hs
    exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
  rcases stepStar_det_cons h23 hr with rfl | hr
  · cases hs
    exact ⟨fun _ => rfl, fun h => (by cases h)⟩
  rcases stepStar_det_cons h34 hr with rfl | hr
  · cases hs
    exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
  rcases stepStar_det_cons h45 hr with rfl | hr
  · cases hs
    exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
  rcases stepStar_det_cons h56 hr with rfl | hr
  · cases hs
    exact ⟨fun h => (by cases h), fun _ => rfl⟩
  rcases stepStar_det_cons h67 hr with rfl | hr
  · cases hs
    exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
  rcases stepStar_det_cons h78 hr with rfl | hr
  · cases hs
    exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
  rcases stepStar_det_cons h89 hr with rfl | hr
  · cases hs
    exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
  rcases stepStar_det_cons h9a hr with rfl | hr
  · cases hs
    exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
  rcases stepStar_det_cons hab hr with rfl | hr
  · cases hs
    constructor
    · intro h
      dsimp [c10, seqAllocSite1Code] at h
      cases h
    · intro h
      dsimp [c10, seqAllocSite2Code] at h
      cases h
  rcases stepStar_det_cons hbc hr with rfl | hr
  · cases hs
    exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
  cases hr with
  | refl => cases hs
  | step hbad _ => cases hbad

/-- Positive multi-site `ReachableFrontierAt` witness proving both sequential `rawStackAlloc`
    sites (`-104`, `-248`) meet the dynamic stack frontier from `MonoState.init`. -/
theorem seqAlloc_reachableFrontier (x : Input) :
    Cursor.ReachableFrontierAt seqAllocCtx x := by
  intro s hr code env k mc hs n hn hc site hsite d hd _
  have hspec := List.all_eq_true.mp seqAlloc_nodeSites_spec n hn
  rw [hsite] at hspec
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hspec
  obtain ⟨hd0, hcases⟩ := hspec
  have hdEq : d = 0 := Option.some.inj (hd.symm.trans hd0)
  subst d
  have hsp := seqAlloc_reachable_sp x s hr code env k mc hs
  rcases hcases with ⟨⟨hcode, hoff⟩, hbytes⟩ | ⟨⟨hcode, hoff⟩, hbytes⟩
  · have hsp1 := hsp.1 (hc.symm.trans hcode)
    rw [hsp1, hoff, hbytes, UInt64.add_assoc, UInt64.add_assoc]
    have hzero :
        (UInt64.ofNat (4096 * 0) + (Proofs.signExt16 (-104) + UInt64.ofNat (align8 104))) = 0 := by
      decide
    rw [hzero, UInt64.add_zero]
  · have hsp2 := hsp.2 (hc.symm.trans hcode)
    rw [hsp2, hoff, hbytes, UInt64.add_assoc, UInt64.add_assoc]
    have hdelta :
        (UInt64.ofNat (4096 * 0) + (Proofs.signExt16 (-248) + UInt64.ofNat (align8 144))) =
          (-104 : UInt64) := by
      decide
    rw [hdelta]
    exact UInt64.sub_eq_add_neg x.initStackSp 104

/-! ## Fixture 2: `UInt32` constant mask propagation across join block parameters -/

private def joinMaskProg : Program :=
  { entry := {
      name := "joinMaskEntry"
      params := #[0]
      blocks := #[
        { id := 0
          params := #[]
          stmts := #[.load .b4 1 0 0]
          term := .brCmpImm .eq 0 0 1 #[] 2 #[] },
        { id := 1
          params := #[]
          stmts := #[.constImm 2 0x52534e49]
          term := .jmp 3 #[2] },
        { id := 2
          params := #[]
          stmts := #[.constImm 3 0x524c5650]
          term := .jmp 3 #[3] },
        { id := 3
          params := #[4]
          stmts := #[.cmp .eq 5 1 4]
          term := .ret 5 }
      ]
      stackAllocBytes := 0
      nextVReg := 6 }
    helpers := #[]
    rodata := ByteArray.empty }

theorem joinMask_u32_propagated :
    let rf := LowerRegFacts.computeRegFacts joinMaskProg
    let fs := LowerRegFacts.atLoc joinMaskProg rf ⟨none, 3, 0⟩
    LowerRegFacts.hasMask fs 1 0xffffffff = true ∧
    LowerRegFacts.hasMask fs 4 0xffffffff = true := by
  decide +kernel

end LeanSVM.Compiler.LowerTraceMultiAllocRegression

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerTraceMultiAllocRegression."

#print axioms LeanSVM.Compiler.LowerTraceMultiAllocRegression.seqAlloc_cursorScratch_validated
#print axioms LeanSVM.Compiler.LowerTraceMultiAllocRegression.seqAlloc_forged_displaced_rejected
#print axioms LeanSVM.Compiler.LowerTraceMultiAllocRegression.seqAlloc_overlapping_sibling_rejected
#print axioms LeanSVM.Compiler.LowerTraceMultiAllocRegression.seqAlloc_reversed_order_rejected
#print axioms LeanSVM.Compiler.LowerTraceMultiAllocRegression.seqAlloc_overlap_isolated_rejected
#print axioms LeanSVM.Compiler.LowerTraceMultiAllocRegression.seqAlloc_reachableFrontier
#print axioms LeanSVM.Compiler.LowerTraceMultiAllocRegression.joinMask_u32_propagated
