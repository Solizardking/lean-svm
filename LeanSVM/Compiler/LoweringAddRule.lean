import LeanSVM.Compiler.LowerCertificate

/-! A conservative UInt64 addition rule for upstream lowering certificates.
Both operands must be mapped scalar registers, and the successor must be
a top-level return of the result. Reject shadowed primitive names. -/
namespace LeanSVM.Compiler.LoweringAddRule

open LeanSVM LeanSVM.SBPF
open LowerSource LowerSemantics LowerObservation LowerIRBridge LowerCertificate
open LowerProofs ProgramRefinement CompileProofs Proofs

structure AddShape (ctx : LowerCtx) (n : LowerNode) where
  v : MonoVar
  a : MonoVar
  b : MonoVar
  dst : VReg
  ra : VReg
  rb : VReg
  fn : Func
  blk : Block
  j : Nat
  next : LowerNode
  source : n.srcCode = .letBind v (.app `UInt64.add [.var a, .var b]) (.ret v)
  noShadow : findDecl ctx.source `UInt64.add = none
  leftMapped : (a, VarRep.reg ra) ∈ n.varMap
  rightMapped : (b, VarRep.reg rb) ∈ n.varMap
  depth : n.callDepth? = some 0
  function : n.irLoc.func? ctx.target = some fn
  blockFound : findBlock? fn.blocks.toList n.irLoc.blockId = some blk
  suffix : blk.stmts.toList.drop n.irLoc.stmtIdx = [.binOp .add64 dst ra rb]
  successor : j ∈ n.succs
  nextFound : ctx.cert.nodes[j]? = some next
  nextCode : next.srcCode = .ret v
  nextMap : next.varMap = [(v, .reg dst)]
  nextJp : next.jpMap = []
  nextDepth : next.callDepth? = some 0
  nextFunc : next.irLoc.func? ctx.target = some fn
  nextBlock : next.irLoc.blockId = n.irLoc.blockId
  nextEnd : blk.stmts.toList.drop next.irLoc.stmtIdx = []

def recognize (ctx : LowerCtx) (n : LowerNode) : Option (AddShape ctx n) :=
  match hs : n.srcCode with
  | .letBind v (.app prim [.var a, .var b]) (.ret w) =>
    if hv : w = v ∧ prim = `UInt64.add ∧ n.callDepth? = some 0 ∧ n.rule = .arith then
      match hd : findDecl ctx.source `UInt64.add with
      | some _ => none
      | none =>
        match hm : n.varMap with
        | [(aa, .reg ra), (bb, .reg rb)] =>
          if ha : aa = a ∧ bb = b then
            match hf : n.irLoc.func? ctx.target with
            | none => none
            | some fn =>
              match hb : findBlock? fn.blocks.toList n.irLoc.blockId with
              | none => none
              | some blk =>
                match hi : blk.stmts.toList.drop n.irLoc.stmtIdx with
                | [.binOp op dst l r] =>
                  if hop : op = .add64 ∧ l = ra ∧ r = rb then
                    match hj : n.succs with
                    | [j] =>
                      match hn : ctx.cert.nodes[j]? with
                      | none => none
                      | some next =>
                        match hc : next.srcCode with
                        | .ret u =>
                          match hmap : next.varMap with
                          | [(z, .reg d)] =>
                            if he : u = v ∧ z = v ∧ d = dst ∧ next.jpMap = [] ∧
                                next.callDepth? = some 0 ∧
                                next.irLoc.helperLabel? = n.irLoc.helperLabel? ∧
                                next.irLoc.blockId = n.irLoc.blockId ∧
                                blk.stmts.toList.drop next.irLoc.stmtIdx = [] then
                              some (by
                                rcases hv with ⟨hw, hp, hdepth, _⟩
                                rcases ha with ⟨haa, hbb⟩
                                rcases hop with ⟨hop', hl, hr⟩
                                rcases he with ⟨hu, hz, hdst, hjp, hnextdepth, hlabel, hblock, hend⟩
                                exact {
                                  v, a, b, dst, ra, rb, fn, blk, j, next
                                  source := by simpa only [hw, hp] using hs
                                  noShadow := hd
                                  leftMapped := by rw [hm, haa, hbb]; simp
                                  rightMapped := by rw [hm, haa, hbb]; simp
                                  depth := hdepth
                                  function := hf
                                  blockFound := hb
                                  suffix := by simpa only [hop', hl, hr] using hi
                                  successor := by rw [hj]; simp
                                  nextFound := hn
                                  nextCode := by simpa only [hu] using hc
                                  nextMap := by simpa only [hz, hdst] using hmap
                                  nextJp := hjp
                                  nextDepth := hnextdepth
                                  nextFunc := by
                                    unfold IRLoc.func? at hf ⊢
                                    rw [hlabel]
                                    exact hf
                                  nextBlock := hblock
                                  nextEnd := hend })
                            else none
                          | _ => none
                        | _ => none
                    | _ => none
                  else none
                | _ => none
          else none
        | _ => none
    else none
  | _ => none

def checkAdd (ctx : LowerCtx) (n : LowerNode) : Bool :=
  (recognize ctx n).isSome

private theorem reg_scalar {st : IRState} {r : VReg} {v : MonoVal}
    (h : (VarRep.reg r).Matches st v) : v = .scalar (st.vregs r) := by
  cases v with
  | scalar w =>
    have he : st.vregs r = w := h
    rw [he]
  | nat _ => exact absurd h (by simp [VarRep.Matches])
  | ctor _ _ => exact absurd h (by simp [VarRep.Matches])
  | erased => exact absurd h (by simp [VarRep.Matches])

private theorem add_mask (a b : UInt64) :
    (a + b) &&& (0xFFFFFFFFFFFFFFFF : UInt64) = a + b := by
  apply UInt64.toBitVec_inj.mp
  change (a + b).toBitVec &&& BitVec.allOnes 64 = (a + b).toBitVec
  exact BitVec.and_allOnes

private theorem source_add (ctx : LowerCtx) (env : MonoEnv) (mc : MonoMach)
    (a b : MonoVar) (l r : UInt64)
    (hl : env.vars a = some (.scalar l)) (hr : env.vars b = some (.scalar r))
    (hn : findDecl ctx.source `UInt64.add = none) :
    evalRhs ctx.source ctx.rodata env mc (.app `UInt64.add [.var a, .var b]) =
      .val (.scalar (l + r)) mc := by
  have hArgs : evalAtoms env [.var a, .var b] = some [.scalar l, .scalar r] := by
    simp [evalAtoms, evalAtom, hl, hr]
  have hp : evalPrim ctx.rodata `UInt64.add [.scalar l, .scalar r] mc =
      .val (.scalar ((l + r) &&& 0xFFFFFFFFFFFFFFFF)) mc := rfl
  simp only [evalRhs, hArgs, hn]
  rw [hp, add_mask]

private theorem ir_add (st : IRState) (d l r : VReg) :
    evalIRStmt (.binOp .add64 d l r) st =
      some (st.setVReg d (st.vregs l + st.vregs r)) := by
  have hd64 : (BinOp.add64 == BinOp.div64) = false := rfl
  have hm64 : (BinOp.add64 == BinOp.mod64) = false := rfl
  have hd32 : (BinOp.add64 == BinOp.div32) = false := rfl
  have hm32 : (BinOp.add64 == BinOp.mod32) = false := rfl
  simp [evalIRStmt, hd64, hm64, hd32, hm32, Proofs.evalBinOp,
    BinOp.is32, BinOp.toAluOp, evalAlu64]

theorem shape_simulates {ctx : LowerCtx} {n : LowerNode}
    (w : AddShape ctx n) : NodeSimulation ctx n := by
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
  have hs : ic.stmts = [.binOp .add64 w.dst w.ra w.rb] := hSt.trans w.suffix
  obtain ⟨lv, hl, hml⟩ := hVars (w.a, .reg w.ra) w.leftMapped
  obtain ⟨rv, hr, hmr⟩ := hVars (w.b, .reg w.rb) w.rightMapped
  have hl' : env.vars w.a = some (.scalar (ic.st.vregs w.ra)) := by
    simpa only [reg_scalar hml] using hl
  have hr' : env.vars w.b = some (.scalar (ic.st.vregs w.rb)) := by
    simpa only [reg_scalar hmr] using hr
  have hE' := source_add ctx env mc w.a w.b (ic.st.vregs w.ra) (ic.st.vregs w.rb)
    hl' hr' w.noShadow
  refine ⟨?_, ?_⟩
  · intro y hy
    cases hy
  · intro code' env' k' mc' hStep
    cases hStep with
    | letVal hE =>
      rw [hE'] at hE
      cases hE
      let value := ic.st.vregs w.ra + ic.st.vregs w.rb
      let after : IRCursor := { ic with stmts := [], st := ic.st.setVReg w.dst value }
      refine ⟨w.j, w.successor, w.next, ks, after, cs, w.nextFound, ?_, ?_⟩
      · exact .step (.local (IRStep.plain (s := .binOp .add64 w.dst w.ra w.rb)
          (rest := []) hs rfl (ir_add _ _ _ _))) (.refl _)
      · refine ⟨_, _, _, _, rfl, w.nextCode.symm, hK, ?_, ?_, ?_,
          ⟨w.blk, hBlk, ?_⟩, hMem, hEnv, hSp, hRo, ?_, ?_⟩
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
          exact ⟨.scalar value, by simp [MonoEnv.bind, value],
            by simp [VarRep.Matches, after, IRState.setVReg]⟩
        · rw [w.nextJp]
          exact JpEnvRel.nil _ _ _
    | letCall hE =>
      rw [hE'] at hE
      cases hE

theorem checkAdd_sound : RuleSound checkAdd := by
  intro ctx n h
  cases hw : recognize ctx n with
  | none => simp [checkAdd, hw] at h
  | some w => exact shape_simulates w

-- Concrete certificate node for x + x with symbolic input, not two constants.
def addNode : LowerNode :=
  { id := 0, srcCode := .letBind 1 (.app `UInt64.add [.var 0, .var 0]) (.ret 1)
    irLoc := ⟨none, 0, 0⟩, varMap := [(0, .reg 0), (0, .reg 0)], jpMap := [],
    callDepth? := some 0, rule := .arith, succs := [1] }

def addBlock : Block :=
  { id := 0, stmts := #[.binOp .add64 1 0 0], term := .ret 1 }

def addCtx : LowerCtx :=
  { source := mkProg addNode.srcCode, rodata := [],
    target := { entry := { name := "add", params := #[0], blocks := #[addBlock] },
                rodata := ByteArray.empty },
    cert := { nodes := #[addNode, witnessNode1], entry := 0, helpers := #[] } }

theorem add_accepted : checkAdd addCtx addNode = true := by decide

theorem wrong_operand_rejected :
    checkAdd addCtx { addNode with varMap := [(0, .reg 0), (0, .reg 2)] } = false := by decide

theorem wrong_opcode_rejected :
    checkAdd { addCtx with target := { addCtx.target with entry :=
      { addCtx.target.entry with blocks := #[{ addBlock with
        stmts := #[.binOp .sub64 1 0 0] }] } } } addNode = false := by decide

theorem shadowed_primitive_rejected :
    checkAdd { addCtx with source := { addCtx.source with decls :=
      addCtx.source.decls ++ [{ name := `UInt64.add, params := [0, 1], body := .ret 0 }] } }
      addNode = false := by decide

theorem add_node_simulated : NodeSimulation addCtx addNode :=
  checkAdd_sound addCtx addNode add_accepted

end LeanSVM.Compiler.LoweringAddRule

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LoweringAddRule.")
