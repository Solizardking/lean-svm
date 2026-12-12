import LeanSVM.Compiler.LowerCertificate

/-! Three unsigned UInt64 comparisons producing canonical scalar booleans. A restricted tail comparison and return successor. -/
namespace LeanSVM.Compiler.LoweringCompareRule

open LeanSVM LeanSVM.SBPF
open LowerSource LowerSemantics LowerObservation LowerIRBridge LowerCertificate
open LowerProofs ProgramRefinement CompileProofs Proofs

inductive CompareKind where
  | eq | lt | le
  deriving DecidableEq, Repr

def CompareKind.primitive : CompareKind → Lean.Name
  | .eq => `UInt64.decEq
  | .lt => `UInt64.decLt
  | .le => `UInt64.decLe

def CompareKind.opcode : CompareKind → CmpOp
  | .eq => .eq
  | .lt => .ult
  | .le => .ule

def CompareKind.eval (kind : CompareKind) (a b : UInt64) : UInt64 :=
  if kind.opcode.evalU64 a b then 1 else 0

structure CompareShape (kind : CompareKind) (ctx : LowerCtx) (n : LowerNode) where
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
  source : n.srcCode = .letBind v (.app kind.primitive [.var a, .var b]) (.ret v)
  noShadow : findDecl ctx.source kind.primitive = none
  leftMapped : (a, VarRep.reg ra) ∈ n.varMap
  rightMapped : (b, VarRep.reg rb) ∈ n.varMap
  depth : n.callDepth? = some 0
  function : n.irLoc.func? ctx.target = some fn
  blockFound : findBlock? fn.blocks.toList n.irLoc.blockId = some blk
  suffix : blk.stmts.toList.drop n.irLoc.stmtIdx = [.cmp kind.opcode dst ra rb]
  successor : j ∈ n.succs
  nextFound : ctx.cert.nodes[j]? = some next
  nextCode : next.srcCode = .ret v
  nextMap : next.varMap = [(v, .reg dst)]
  nextJp : next.jpMap = []
  nextDepth : next.callDepth? = some 0
  nextFunc : next.irLoc.func? ctx.target = some fn
  nextBlock : next.irLoc.blockId = n.irLoc.blockId
  nextEnd : blk.stmts.toList.drop next.irLoc.stmtIdx = []

def recognize (kind : CompareKind) (ctx : LowerCtx) (n : LowerNode) : Option (CompareShape kind ctx n) :=
  match hs : n.srcCode with
  | .letBind v (.app prim [.var a, .var b]) (.ret w) =>
    if hv : w = v ∧ prim = kind.primitive ∧ n.callDepth? = some 0 ∧ n.rule = .scalar then
      match hd : findDecl ctx.source kind.primitive with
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
                | [.cmp op dst l r] =>
                  if hop : op = kind.opcode ∧ l = ra ∧ r = rb then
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

def checkCompare (kind : CompareKind) (ctx : LowerCtx) (n : LowerNode) : Bool :=
  (recognize kind ctx n).isSome

private theorem reg_scalar {st : IRState} {r : VReg} {v : MonoVal}
    (h : (VarRep.reg r).Matches st v) : v = .scalar (st.vregs r) := by
  cases v with
  | scalar w =>
    have he : st.vregs r = w := h
    rw [he]
  | nat _ => exact absurd h (by simp [VarRep.Matches])
  | ctor _ _ => exact absurd h (by simp [VarRep.Matches])
  | erased => exact absurd h (by simp [VarRep.Matches])

private theorem full_mask (v : UInt64) :
    v &&& (0xFFFFFFFFFFFFFFFF : UInt64) = v := by
  apply UInt64.toBitVec_inj.mp
  change v.toBitVec &&& BitVec.allOnes 64 = v.toBitVec
  exact BitVec.and_allOnes

private theorem primitive_eval (kind : CompareKind) (ro : MonoRodata)
    (l r : UInt64) (mc : MonoMach) :
    evalPrim ro kind.primitive [.scalar l, .scalar r] mc =
      .val (.scalar (kind.eval l r)) mc := by
  have masked : evalPrim ro kind.primitive [.scalar l, .scalar r] mc =
      .val (.scalar (kind.eval (l &&& 0xFFFFFFFFFFFFFFFF)
        (r &&& 0xFFFFFFFFFFFFFFFF))) mc := by
    cases kind <;> rfl
  rw [masked, full_mask, full_mask]

private theorem source_compare (kind : CompareKind) (ctx : LowerCtx) (env : MonoEnv) (mc : MonoMach)
    (a b : MonoVar) (l r : UInt64)
    (hl : env.vars a = some (.scalar l)) (hr : env.vars b = some (.scalar r))
    (hn : findDecl ctx.source kind.primitive = none) :
    evalRhs ctx.source ctx.rodata env mc (.app kind.primitive [.var a, .var b]) =
      .val (.scalar (kind.eval l r)) mc := by
  have hArgs : evalAtoms env [.var a, .var b] = some [.scalar l, .scalar r] := by
    simp [evalAtoms, evalAtom, hl, hr]
  simp only [evalRhs, hArgs, hn]
  exact primitive_eval kind _ _ _ _

private theorem ir_compare (kind : CompareKind) (st : IRState) (d l r : VReg) :
    evalIRStmt (.cmp kind.opcode d l r) st =
      some (st.setVReg d (kind.eval (st.vregs l) (st.vregs r))) := rfl

theorem shape_simulates {kind : CompareKind} {ctx : LowerCtx} {n : LowerNode}
    (w : CompareShape kind ctx n) : NodeSimulation ctx n := by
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
  have hs : ic.stmts = [.cmp kind.opcode w.dst w.ra w.rb] := hSt.trans w.suffix
  obtain ⟨lv, hl, hml⟩ := hVars (w.a, .reg w.ra) w.leftMapped
  obtain ⟨rv, hr, hmr⟩ := hVars (w.b, .reg w.rb) w.rightMapped
  have hl' : env.vars w.a = some (.scalar (ic.st.vregs w.ra)) := by
    simpa only [reg_scalar hml] using hl
  have hr' : env.vars w.b = some (.scalar (ic.st.vregs w.rb)) := by
    simpa only [reg_scalar hmr] using hr
  have hE' := source_compare kind ctx env mc w.a w.b (ic.st.vregs w.ra) (ic.st.vregs w.rb)
    hl' hr' w.noShadow
  refine ⟨?_, ?_⟩
  · intro y hy
    cases hy
  · intro code' env' k' mc' hStep
    cases hStep with
    | letVal hE =>
      rw [hE'] at hE
      cases hE
      let value := kind.eval (ic.st.vregs w.ra) (ic.st.vregs w.rb)
      let after : IRCursor := { ic with stmts := [], st := ic.st.setVReg w.dst value }
      refine ⟨w.j, w.successor, w.next, ks, after, cs, w.nextFound, ?_, ?_⟩
      · exact .step (.local (IRStep.plain (s := .cmp kind.opcode w.dst w.ra w.rb)
          (rest := []) hs (by cases kind <;> rfl) (ir_compare _ _ _ _ _))) (.refl _)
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

theorem checkCompare_sound (kind : CompareKind) : RuleSound (checkCompare kind) := by
  intro ctx n h
  cases hw : recognize kind ctx n with
  | none => simp [checkCompare, hw] at h
  | some w => exact shape_simulates w

-- Symbolic input repeated as both operands; no constant-folded source fixture.
def compareNode (kind : CompareKind) : LowerNode :=
  { id := 0, srcCode := .letBind 1 (.app kind.primitive [.var 0, .var 0]) (.ret 1)
    irLoc := ⟨none, 0, 0⟩, varMap := [(0, .reg 0), (0, .reg 0)], jpMap := [],
    callDepth? := some 0, rule := .scalar, succs := [1] }

def compareBlock (kind : CompareKind) : Block :=
  { id := 0, stmts := #[.cmp kind.opcode 1 0 0], term := .ret 1 }

def compareCtx (kind : CompareKind) : LowerCtx :=
  { source := mkProg (compareNode kind).srcCode, rodata := [],
    target := { entry := { name := "compare", params := #[0], blocks := #[compareBlock kind] },
                rodata := ByteArray.empty },
    cert := { nodes := #[compareNode kind, witnessNode1], entry := 0, helpers := #[] } }

theorem each_accepted (kind : CompareKind) :
    checkCompare kind (compareCtx kind) (compareNode kind) = true := by
  cases kind <;> decide

theorem wrong_instruction_rejected (kind : CompareKind) :
    checkCompare kind { (compareCtx kind) with target :=
      { (compareCtx kind).target with entry := { (compareCtx kind).target.entry with blocks :=
        #[{ (compareBlock kind) with stmts := #[.binOp .div64 1 0 0] }] } } }
      (compareNode kind) = false := by
  cases kind <;> decide

theorem each_simulated (kind : CompareKind) : NodeSimulation (compareCtx kind) (compareNode kind) :=
  checkCompare_sound kind _ _ (each_accepted kind)

theorem equal_result (x : UInt64) : CompareKind.eq.eval x x = 1 := by
  simp [CompareKind.eval, CompareKind.opcode, CmpOp.evalU64]

theorem strict_result (x : UInt64) : CompareKind.lt.eval x x = 0 := by
  simp [CompareKind.eval, CompareKind.opcode, CmpOp.evalU64]

end LeanSVM.Compiler.LoweringCompareRule

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LoweringCompareRule.")
