import LeanSVM.Compiler.LowerCertificate

/-! First rule of the experimental CLAWD lowering rule library: a scalar
top-level return. This uses the actual upstream StateRel and NodeSimulation,
not a second certificate framework. The recognizer is deliberately narrow. -/
namespace LeanSVM.Compiler.LoweringReturnRule

open LeanSVM LeanSVM.SBPF
open LowerSource LowerSemantics LowerObservation LowerIRBridge LowerCertificate
open LowerProofs ProgramRefinement CompileProofs

/-- Structural evidence for a top-level return from a mapped scalar register.
    No execution or refinement premise is included. -/
structure ReturnShape (ctx : LowerCtx) (n : LowerNode) where
  v : MonoVar
  r : VReg
  fn : Func
  blk : Block
  source : n.srcCode = .ret v
  vars : n.varMap = [(v, .reg r)]
  depth : n.callDepth? = some 0
  function : n.irLoc.func? ctx.target = some fn
  blockFound : findBlock? fn.blocks.toList n.irLoc.blockId = some blk
  atEnd : blk.stmts.toList.length = n.irLoc.stmtIdx
  term : blk.term = .ret r

/-- A conservative executable recognizer with a proof of every accepted fact. -/
def recognize (ctx : LowerCtx) (n : LowerNode) : Option (ReturnShape ctx n) :=
  match hs : n.srcCode with
  | .ret v =>
    match hm : n.varMap with
    | [(w, .reg r)] =>
      if h : w = v ∧ n.callDepth? = some 0 ∧ n.rule = .ret then
        match hf : n.irLoc.func? ctx.target with
        | some fn =>
          match hb : findBlock? fn.blocks.toList n.irLoc.blockId with
          | some blk =>
            match ht : blk.term with
            | .ret r' =>
              if he : r' = r ∧ blk.stmts.toList.length = n.irLoc.stmtIdx then
                some { v, r, fn, blk, source := hs,
                       vars := by simpa only [h.1] using hm,
                       depth := h.2.1, function := hf, blockFound := hb,
                       atEnd := he.2, term := by simpa only [he.1] using ht }
              else none
            | _ => none
          | none => none
        | none => none
      else none
    | _ => none
  | _ => none

def checkReturn (ctx : LowerCtx) (n : LowerNode) : Bool :=
  (recognize ctx n).isSome

theorem shape_simulates {ctx : LowerCtx} {n : LowerNode}
    (w : ReturnShape ctx n) : NodeSimulation ctx n := by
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
  have hs : ic.stmts = [] := by
    rw [hSt, ← w.atEnd]
    exact List.drop_length
  refine ⟨?_, ?_⟩
  · intro y hy
    cases hy with
    | retTop hr =>
      have hm : (w.v, VarRep.reg w.r) ∈ n.varMap := by rw [w.vars]; simp
      obtain ⟨val, hv, hmatch⟩ := hVars (w.v, .reg w.r) hm
      rw [hv] at hr
      cases val with
      | scalar v =>
        have hv1 : ic.st.vregs w.r = v := hmatch
        have hvr : v = _ := Option.some.inj hr
        refine ⟨ic, ⟨_, ic.st.mem, ic.env⟩, .refl _,
          ⟨hs, w.blk, hBlk, ?_, rfl, rfl⟩, rfl, hEnv.symm, hMem⟩
        rw [w.term]
        show IRTermResult.ret (ic.st.vregs w.r) = IRTermResult.ret _
        rw [hv1, hvr]
      | nat _ => exact absurd hmatch (by simp [VarRep.Matches])
      | ctor _ _ => exact absurd hmatch (by simp [VarRep.Matches])
      | erased => exact absurd hmatch (by simp [VarRep.Matches])
  · intro code' env' k' mc' hStep
    cases hStep with
    | retFrame hx =>
      have hks : ks = [] := List.length_eq_zero_iff.mp (hD 0 w.depth)
      subst hks
      cases hK

/-- Accepted nodes discharge upstream's actual RuleSound obligation. -/
theorem checkReturn_sound : RuleSound checkReturn := by
  intro ctx n h
  cases hw : recognize ctx n with
  | none => simp [checkReturn, hw] at h
  | some w => exact shape_simulates w

theorem witness_accepted :
    checkReturn witnessCtx witnessNode1 = true := by decide

theorem wrong_register_rejected :
    checkReturn witnessCtx { witnessNode1 with varMap := [(1, .reg 2)] } = false := by decide

theorem wrong_depth_rejected :
    checkReturn witnessCtx { witnessNode1 with callDepth? := some 1 } = false := by decide

theorem wrong_position_rejected :
    checkReturn witnessCtx { witnessNode1 with irLoc := ⟨none, 0, 0⟩ } = false := by decide

theorem witness_simulated : NodeSimulation witnessCtx witnessNode1 :=
  checkReturn_sound witnessCtx witnessNode1 witness_accepted

end LeanSVM.Compiler.LoweringReturnRule

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LoweringReturnRule.")
