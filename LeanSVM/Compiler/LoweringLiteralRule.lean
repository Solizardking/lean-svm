import LeanSVM.Compiler.LoweringReturnRule

/-! A reusable UInt64 literal-binding rule with a return successor. The
checker verifies the source syntax, actual IR suffix, and successor state
relation. It intentionally does not cover general live-variable maps. -/
namespace LeanSVM.Compiler.LoweringLiteralRule

open LeanSVM LeanSVM.SBPF
open LowerSource LowerSemantics LowerObservation LowerIRBridge LowerCertificate
open LowerProofs ProgramRefinement CompileProofs LoweringReturnRule

structure LiteralShape (ctx : LowerCtx) (n : LowerNode) where
  v : MonoVar
  value : UInt64
  r : VReg
  fn : Func
  blk : Block
  j : Nat
  next : LowerNode
  source : n.srcCode = .letBind v (.atom (.lit (.uint64 value))) (.ret v)
  depth : n.callDepth? = some 0
  function : n.irLoc.func? ctx.target = some fn
  blockFound : findBlock? fn.blocks.toList n.irLoc.blockId = some blk
  suffix : blk.stmts.toList.drop n.irLoc.stmtIdx = [.constImm r value]
  successor : j ∈ n.succs
  nextFound : ctx.cert.nodes[j]? = some next
  nextCode : next.srcCode = .ret v
  nextMap : next.varMap = [(v, .reg r)]
  nextJp : next.jpMap = []
  nextDepth : next.callDepth? = some 0
  nextFunc : next.irLoc.func? ctx.target = some fn
  nextBlock : next.irLoc.blockId = n.irLoc.blockId
  nextEnd : blk.stmts.toList.drop next.irLoc.stmtIdx = []

def recognize (ctx : LowerCtx) (n : LowerNode) : Option (LiteralShape ctx n) :=
  match hs : n.srcCode with
  | .letBind v (.atom (.lit (.uint64 value))) (.ret w) =>
    if hv : w = v ∧ n.callDepth? = some 0 ∧ n.rule = .val then
      match hf : n.irLoc.func? ctx.target with
      | some fn =>
        match hb : findBlock? fn.blocks.toList n.irLoc.blockId with
        | some blk =>
          match hi : blk.stmts.toList.drop n.irLoc.stmtIdx with
          | [.constImm r imm] =>
            match hj : n.succs with
            | [j] =>
              match hn : ctx.cert.nodes[j]? with
              | some next =>
                match hc : next.srcCode with
                | .ret u =>
                  match hm : next.varMap with
                  | [(z, .reg dst)] =>
                    if he : imm = value ∧ u = v ∧ z = v ∧ dst = r ∧
                        next.jpMap = [] ∧ next.callDepth? = some 0 ∧
                        next.irLoc.helperLabel? = n.irLoc.helperLabel? ∧
                        next.irLoc.blockId = n.irLoc.blockId ∧
                        blk.stmts.toList.drop next.irLoc.stmtIdx = [] then
                      some {
                        v, value, r, fn, blk, j, next
                        source := by simpa only [hv.1] using hs
                        depth := hv.2.1
                        function := hf
                        blockFound := hb
                        suffix := by simpa only [he.1] using hi
                        successor := by rw [hj]; simp
                        nextFound := hn
                        nextCode := by simpa only [he.2.1] using hc
                        nextMap := by simpa only [he.2.2.1, he.2.2.2.1] using hm
                        nextJp := he.2.2.2.2.1
                        nextDepth := he.2.2.2.2.2.1
                        nextFunc := by
                          unfold IRLoc.func? at hf ⊢
                          rw [he.2.2.2.2.2.2.1]
                          exact hf
                        nextBlock := he.2.2.2.2.2.2.2.1
                        nextEnd := he.2.2.2.2.2.2.2.2 }
                    else none
                  | _ => none
                | _ => none
              | none => none
            | _ => none
          | _ => none
        | none => none
      | none => none
    else none
  | _ => none

def checkLiteral (ctx : LowerCtx) (n : LowerNode) : Bool :=
  (recognize ctx n).isSome

theorem shape_simulates {ctx : LowerCtx} {n : LowerNode}
    (w : LiteralShape ctx n) : NodeSimulation ctx n := by
  intro ks x ms ic cs hRel
  obtain ⟨code, env, k, mc, hms, hcode, hK, hD, hF, hB, ⟨blk, hBlk, hSt⟩,
    hMem, hEnv, hSp, hRo, hVars, hJp⟩ := hRel
  subst hms
  rw [w.source] at hcode
  subst code
  have hf : ic.func = w.fn := Option.some.inj (hF.symm.trans w.function)
  have hBlk' := hBlk
  rw [hf, hB] at hBlk'
  have hb : blk = w.blk := Option.some.inj (hBlk'.symm.trans w.blockFound)
  subst blk
  have hs : ic.stmts = [.constImm w.r w.value] := hSt.trans w.suffix
  have hE' : evalRhs ctx.source ctx.rodata env mc
      (.atom (.lit (.uint64 w.value))) = .val (.scalar w.value) mc := rfl
  refine ⟨?_, ?_⟩
  · intro y hy
    cases hy
  · intro code' env' k' mc' hStep
    cases hStep with
    | letVal hE =>
      rw [hE'] at hE
      cases hE
      let after : IRCursor := { ic with stmts := [], st := ic.st.setVReg w.r w.value }
      refine ⟨w.j, w.successor, w.next, ks, after, cs, w.nextFound, ?_, ?_⟩
      · exact .step (.local (IRStep.plain (s := .constImm w.r w.value) (rest := []) hs rfl rfl))
          (.refl _)
      · refine ⟨_, _, _, _, rfl, w.nextCode.symm, hK, ?_, ?_, ?_, ⟨w.blk, hBlk, ?_⟩,
          hMem, hEnv, hSp, hRo, ?_, ?_⟩
        · intro d hd
          have hd0 : d = 0 := Option.some.inj (hd.symm.trans w.nextDepth)
          subst d
          exact hD 0 w.depth
        · exact w.nextFunc.trans (congrArg some hf.symm)
        · exact hB.trans w.nextBlock.symm
        · exact w.nextEnd.symm
        · intro p hp
          rw [w.nextMap] at hp
          have hp1 := List.mem_singleton.mp hp
          subst p
          exact ⟨.scalar w.value, by simp [MonoEnv.bind],
            by simp [VarRep.Matches, after, IRState.setVReg]⟩
        · rw [w.nextJp]
          exact JpEnvRel.nil _ _ _
    | letCall hE =>
      rw [hE'] at hE
      cases hE

theorem checkLiteral_sound : RuleSound checkLiteral := by
  intro ctx n h
  cases hw : recognize ctx n with
  | none => simp [checkLiteral, hw] at h
  | some w => exact shape_simulates w

theorem witness_accepted :
    checkLiteral witnessCtx witnessNode0 = true := by decide

theorem wrong_constant_rejected :
    checkLiteral witnessCtx { witnessNode0 with
      srcCode := .letBind 1 (.atom (.lit (.uint64 43))) (.ret 1) } = false := by decide

theorem wrong_successor_rejected :
    checkLiteral witnessCtx { witnessNode0 with succs := [0] } = false := by decide

/-- Both concrete nodes are discharged by reusable checkers; graph links
    and initial-state correspondence use upstream's existing witness. -/
theorem checked_witness_refines : LowerRefines witnessSource [] witnessTarget := by
  apply simulation_compose witnessCtx witness_links_ok witness_entry
  intro n hn
  have h : n = witnessNode0 ∨ n = witnessNode1 := by
    simpa [witnessCtx, witnessCert] using hn
  rcases h with rfl | rfl
  · exact checkLiteral_sound witnessCtx witnessNode0 witness_accepted
  · exact checkReturn_sound witnessCtx witnessNode1 LoweringReturnRule.witness_accepted

end LeanSVM.Compiler.LoweringLiteralRule

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LoweringLiteralRule.")
