import LeanSVM.Compiler.LowerCursorDisplaced
import LeanSVM.Compiler.LowerABIInline
import LeanSVM.Compiler.LowerScalarJoin

/-!
Additive cursor-scratch rule for recursive loop preheaders whose first header binding
is a scalar comparison or arithmetic operation (`LowerRule.scalar`), rather than a pure
value binding (`LowerRule.val`). Keeps `.exactHost` (`LowerInline`/`LowerABIInline`)
100% untouched while lifting cleanly into `ScratchNodeSim`.
-/

namespace LeanSVM.Compiler.LowerCursorHeader

open LeanSVM LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.LowerIRBridge LeanSVM.Compiler.LowerCertificate
open LeanSVM.Compiler.LowerInline LeanSVM.Compiler.LowerHelperABI
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.LowerRegFacts
open LeanSVM.Compiler.LowerStackAlloc.Cursor
open LeanSVM.Compiler.LowerABIEndToEnd
open LeanSVM.Compiler.LowerCursorDisplaced

/-- View of the first scalar binding after an outlined recursive preheader jump. -/
def scalarHeaderView (n s : LowerNode) (dst : MonoVar) : LowerNode :=
  { headerView n s dst with rule := .scalar }

/-- Recursive preheader whose first loop-header instruction is a scalar operation
    checked by `ScalarLift.check` or `ScalarLift.checkFactsCert rf`. -/
def checkRecursiveScalarHeaderCert (rf : RegFactsCert) (ctx : LowerCtx) (n : LowerNode) : Bool :=
  pendingNotAt ctx n.kont.site n.irLoc &&
    OrdinaryLift.checkJumpSafe ctx n &&
    decide (SafeCode n.srcCode) &&
    (n.rule == .inline) &&
    match n.srcCode, n.succs with
    | .letBind dst _ _, [j] =>
      match ctx.cert.nodes[j]?, n.irLoc.func? ctx.target with
      | some s, some f =>
        match findBlock? f.blocks.toList n.irLoc.blockId,
              findBlock? f.blocks.toList s.irLoc.blockId with
        | some blk, some hdr =>
          match blk.term with
          | .jmp tgt irs =>
            let v := scalarHeaderView n s dst
            decide (n.jpMap = [] ∧ n.kont = .direct n.kont.site ∧ s.kont.site = n.kont.site ∧
              s.irLoc.helperLabel? = n.irLoc.helperLabel? ∧ n.irLoc.stmtIdx = blk.stmts.size ∧
              tgt = s.irLoc.blockId ∧ listNoDup hdr.params.toList = true ∧
              (n.varMap.map Prod.fst).Nodup ∧
              (∀ q ∈ v.varMap, q.1 ∈ n.varMap.map Prod.fst)) &&
              checkLoopParams n.varMap v.varMap (n.varMap.map Prod.fst)
                (n.varMap.map (fun q => MonoAtom.var q.1)) hdr.params.toList irs.toList &&
              (ScalarLift.check ctx v || ScalarLift.checkFactsCert rf ctx v)
          | _ => false
        | _, _ => false
      | _, _ => false
    | _, _ => false

def checkRecursiveScalarHeader (ctx : LowerCtx) (n : LowerNode) : Bool :=
  checkRecursiveScalarHeaderCert (computeRegFacts ctx.target) ctx n

private theorem checkRecursiveScalarHeader_sim_abi {ctx n}
    (h : checkRecursiveScalarHeader ctx n = true) :
    NodeSimulationWith (withFacts LowerABIEndToEnd.abiK) (ABIInvariant ctx) ctx n := by
  simp only [checkRecursiveScalarHeader, checkRecursiveScalarHeaderCert, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hguard, hsafe⟩, _⟩, _⟩, h⟩ := h
  split at h
  next dst rhs body j hcode hsucc =>
    split at h
    · rename_i s f hs hf
      split at h
      · rename_i blk hdr hb hh
        split at h
        · rename_i tgt irs ht
          obtain ⟨hpre, hsc⟩ := Bool.and_eq_true_iff.mp h
          obtain ⟨hshape, hparams⟩ := Bool.and_eq_true_iff.mp hpre
          obtain ⟨hjp, hmode, hsite, hlabel, hidx, htarget, hn, hp, hkeys⟩ :=
            of_decide_eq_true hshape
          intro ks x ms ic cs hr hinv
          obtain ⟨code, env, k, mc, he, hc, hk, hd, hfunc, hbid,
            ⟨blk0, hb0, hstmts⟩, hm, hen, hsp, hro, hv, hj⟩ := hr
          have hff : ic.func = f := Option.some.inj (hfunc.symm.trans hf)
          have hbb : blk0 = blk := by
            apply Option.some.inj
            rw [hff, hbid] at hb0
            exact hb0.symm.trans hb
          subst blk0
          have hempty : ic.stmts = [] := by simp [hstmts, hidx]
          have hh' : findBlock? ic.func.blocks.toList tgt = some hdr := by
            rw [hff, htarget]
            exact hh
          have hlen := checkLoopParams_length hparams
          have hsize : hdr.params.size = irs.size := by simpa using hlen
          let out : IRCursor := { ic with
            bid := tgt
            stmts := hdr.stmts.toList
            st := LowerProofs.bindBlockParams hdr.params irs ic.st }
          have hstep : IRStep ctx.target ic out :=
            .jump hempty hb0 (by simp [ht, evalIRTerm]) hh' (by simpa using hsize.symm)
          have hjump := IRSegs.single hstep
          have hv' := header_values hv hparams hn hp hkeys
          have hstable : stable (modeOf ctx n.irLoc.helperLabel?) ic.st out.st := by
            intro sg hsg
            have hh2 := hsafe
            simp only [OrdinaryLift.checkJumpSafe, hsg, hfunc] at hh2
            have hn2 := of_decide_eq_true
              (List.all_eq_true.mp hh2 hdr (List.mem_of_find?_eq_some hh'))
            apply Eq.symm
            apply bindParallelVals_vregs_not_mem
            intro r v hr he2
            exact hn2 (he2 ▸ (List.of_mem_zip hr).1)
          have hkAbi : LowerABIEndToEnd.abiK ctx (scalarHeaderView n s dst) x out k ks cs := by
            change ABIFramesScoped ctx x (modeOf ctx s.irLoc.helperLabel?) out
              s.irLoc.helperLabel? s.kont k ks cs
            rw [hlabel]
            have hk' := ABIFramesScoped.transport hk.1
              (.single_checked hguard ⟨hfunc, hbid, blk, hb0, hstmts⟩ hstep) hstable
            rw [hmode] at hk'
            cases hsk : s.kont with
            | direct site =>
              have heq : site = n.kont.site := by simpa [hsk, KontMode.site] using hsite
              simpa [heq] using hk'
            | loop site ds =>
              have heq : site = n.kont.site := by simpa [hsk, KontMode.site] using hsite
              apply ABIFramesScoped.lift
              simpa [heq] using hk'
          have hkFacts : StackFactsOk ctx.target (computeRegFacts ctx.target) (out :: cs) :=
            StackSegs_preserves_facts (compute_checked ctx.target)
              (StackSegs.of_segs hjump cs) hk.2
          have hr' : StateRelWith (withFacts LowerABIEndToEnd.abiK) ctx
              (scalarHeaderView n s dst) ks x ms out cs := by
            refine ⟨code, env, k, mc, he, hc, ⟨hkAbi, hkFacts⟩, hd, ?_, ?_, ⟨hdr, hh', ?_⟩,
              ?_, hen, ?_, ?_, hv', ?_⟩
            · simpa [scalarHeaderView, headerView, IRLoc.func?, hlabel] using hfunc
            · exact htarget
            · simp [scalarHeaderView, headerView, out]
            · simpa [out, LowerProofs.bindBlockParams] using hm
            · simpa [out, LowerProofs.bindBlockParams] using hsp
            · simpa [out, LowerProofs.bindBlockParams] using hro
            · rw [show (scalarHeaderView n s dst).jpMap = [] from hjp]
              exact JpEnvRel.nil _ _ _
          have hsimV : NodeSimulationWith (withFacts LowerABIEndToEnd.abiK) (ABIInvariant ctx) ctx
              (scalarHeaderView n s dst) := by
            obtain hs1 | hs2 := Bool.or_eq_true_iff.mp hsc
            · exact lift_simulation (compute_checked ctx.target) (ScalarLift.check_sound ctx _ hs1)
            · exact ScalarLift.checkFacts_sound ctx _ hs2
          obtain ⟨ha, hb2⟩ := hsimV ks x ms out cs hr' hinv
          constructor
          · intro y hy
            obtain ⟨ic', z, hz, hret, hobs⟩ := ha y hy
            exact ⟨ic', z, hjump.trans hz, hret, hobs⟩
          · intro c e k' m hm'
            obtain ⟨j', hj', n', ks', ic', cs', hn', hseg, hrel⟩ := hb2 c e k' m hm'
            exact ⟨j', hj', n', ks', ic', cs', hn', (StackSegs.of_segs hjump cs).trans hseg, hrel⟩
        · contradiction
      · contradiction
    · contradiction
  next => contradiction

/-- Soundness lift of `checkRecursiveScalarHeader` directly into `ScratchNodeSim`. -/
theorem recursiveScalarHeader_sim {priv : Input → Ptr → Prop} {ctx n}
    (hn : n ∈ ctx.cert.nodes.toList) (h : checkRecursiveScalarHeader ctx n = true) :
    ScratchNodeSim priv ctx n := by
  have hsafe : SafeCode n.srcCode := by
    simp only [checkRecursiveScalarHeader, checkRecursiveScalarHeaderCert,
      Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.2
  exact scratch_ordinary (checkRecursiveScalarHeader_sim_abi h) hn hsafe

/-- Loop-exit single-register scalar return join: unwinds tail-recursive loop frames and then
    dispatches through `LowerScalarJoin.checkScalarJoinReturn`. -/
def checkLoopScalarJoinReturn (ctx : LowerCtx) (n : LowerNode) : Bool :=
  decide (SafeCode n.srcCode) && (n.rule == .inline) &&
    match n.kont with
    | .loop (some (j, dst)) ds =>
      LowerInline.checkUnwind ctx n ds &&
        LowerScalarJoin.checkScalarJoinReturn ctx { n with kont := .direct (some (j, dst)) }
    | _ => false

/-- Soundness lift of `checkLoopScalarJoinReturn` into `ScratchNodeSim`. -/
theorem loopScalarJoinReturn_sim {priv : Input → Ptr → Prop} {ctx n}
    (hn : n ∈ ctx.cert.nodes.toList) (h : checkLoopScalarJoinReturn ctx n = true) :
    ScratchNodeSim priv ctx n := by
  simp only [checkLoopScalarJoinReturn, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hsafe, _⟩, hbody⟩ := h
  cases hkont : n.kont with
  | direct _ => simp [hkont] at hbody
  | loop site ds =>
    cases site with
    | none => simp [hkont] at hbody
    | some p =>
      obtain ⟨j, dst⟩ := p
      simp only [hkont, Bool.and_eq_true] at hbody
      obtain ⟨hu, hbase⟩ := hbody
      have hsimAbi : NodeSimulationABI ctx n :=
        InlineLift.unwind_sound hkont hu
          (LowerScalarJoin.checkScalarJoinReturn_sound ctx
            { n with kont := .direct (some (j, dst)) } hbase)
      exact scratch_ordinary (lift_simulation (compute_checked ctx.target) hsimAbi) hn hsafe

end LeanSVM.Compiler.LowerCursorHeader

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerCursorHeader."

#print axioms LeanSVM.Compiler.LowerCursorHeader.recursiveScalarHeader_sim
#print axioms LeanSVM.Compiler.LowerCursorHeader.loopScalarJoinReturn_sim
