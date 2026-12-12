import LeanSVM.Compiler.LowerCertificate

/-! Narrowing UInt64 to UInt8, UInt16, or UInt32. The actual IR mask and two-step sequence are checked. -/
namespace LeanSVM.Compiler.LoweringNarrowRule

open LeanSVM LeanSVM.SBPF
open LowerSource LowerSemantics LowerObservation LowerIRBridge LowerCertificate
open LowerProofs ProgramRefinement CompileProofs Proofs

inductive NarrowKind where
  | u8 | u16 | u32
  deriving DecidableEq, Repr

def NarrowKind.primitive : NarrowKind → Lean.Name
  | .u8 => `UInt64.toUInt8
  | .u16 => `UInt64.toUInt16
  | .u32 => `UInt64.toUInt32

def NarrowKind.mask : NarrowKind → UInt64
  | .u8 => 0xFF
  | .u16 => 0xFFFF
  | .u32 => 0xFFFFFFFF

structure NarrowShape (kind : NarrowKind) (ctx : LowerCtx) (n : LowerNode) where
  v : MonoVar
  a : MonoVar
  dst : VReg
  ra : VReg
  tmp : VReg
  fn : Func
  blk : Block
  j : Nat
  next : LowerNode
  source : n.srcCode = .letBind v (.app kind.primitive [.var a]) (.ret v)
  noShadow : findDecl ctx.source kind.primitive = none
  leftMapped : (a, VarRep.reg ra) ∈ n.varMap
  depth : n.callDepth? = some 0
  function : n.irLoc.func? ctx.target = some fn
  blockFound : findBlock? fn.blocks.toList n.irLoc.blockId = some blk
  suffix : blk.stmts.toList.drop n.irLoc.stmtIdx = [.constImm tmp kind.mask, .binOp .and64 dst ra tmp]
  distinct : tmp ≠ ra
  successor : j ∈ n.succs
  nextFound : ctx.cert.nodes[j]? = some next
  nextCode : next.srcCode = .ret v
  nextMap : next.varMap = [(v, .reg dst)]
  nextJp : next.jpMap = []
  nextDepth : next.callDepth? = some 0
  nextFunc : next.irLoc.func? ctx.target = some fn
  nextBlock : next.irLoc.blockId = n.irLoc.blockId
  nextEnd : blk.stmts.toList.drop next.irLoc.stmtIdx = []

def recognize (kind : NarrowKind) (ctx : LowerCtx) (n : LowerNode) : Option (NarrowShape kind ctx n) :=
  match hs : n.srcCode with
  | .letBind v (.app prim [.var a]) (.ret w) =>
    if hv : w = v ∧ prim = kind.primitive ∧ n.callDepth? = some 0 ∧ n.rule = .arith then
      match hd : findDecl ctx.source kind.primitive with
      | some _ => none
      | none =>
        match hm : n.varMap with
        | [(aa, .reg ra)] =>
          if ha : aa = a then
            match hf : n.irLoc.func? ctx.target with
            | none => none
            | some fn =>
              match hb : findBlock? fn.blocks.toList n.irLoc.blockId with
              | none => none
              | some blk =>
                match hi : blk.stmts.toList.drop n.irLoc.stmtIdx with
                | [.constImm tmp mask, .binOp op dst l r] =>
                  if hop : op = .and64 ∧ l = ra ∧ r = tmp ∧ mask = kind.mask ∧ tmp ≠ ra then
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
                                have haa := ha
                                rcases hop with ⟨hop', hl, hr, hmask, hdistinct⟩
                                rcases he with ⟨hu, hz, hdst, hjp, hnextdepth, hlabel, hblock, hend⟩
                                exact {
                                  v, a, dst, ra, tmp, fn, blk, j, next
                                  source := by simpa only [hw, hp] using hs
                                  noShadow := hd
                                  leftMapped := by rw [hm, haa]; simp
                                  depth := hdepth
                                  function := hf
                                  blockFound := hb
                                  suffix := by simpa only [hop', hl, hr, hmask] using hi
                                  distinct := hdistinct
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

def checkNarrow (kind : NarrowKind) (ctx : LowerCtx) (n : LowerNode) : Bool :=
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

private theorem source_narrow (kind : NarrowKind) (ctx : LowerCtx) (env : MonoEnv)
    (mc : MonoMach) (a : MonoVar) (v : UInt64)
    (ha : env.vars a = some (.scalar v))
    (hn : findDecl ctx.source kind.primitive = none) :
    evalRhs ctx.source ctx.rodata env mc (.app kind.primitive [.var a]) =
      .val (.scalar (v &&& kind.mask)) mc := by
  have hArgs : evalAtoms env [.var a] = some [.scalar v] := by
    simp [evalAtoms, evalAtom, ha]
  simp only [evalRhs, hArgs, hn]
  have h : evalPrim ctx.rodata kind.primitive [.scalar v] mc =
      .val (.scalar ((v &&& 0xFFFFFFFFFFFFFFFF) &&& kind.mask)) mc := by
    cases kind <;> rfl
  rw [h, full_mask]

private theorem ir_and (st : IRState) (d l r : VReg) :
    evalIRStmt (.binOp .and64 d l r) st =
      some (st.setVReg d (st.vregs l &&& st.vregs r)) := by
  have h1 : (BinOp.and64 == BinOp.div64) = false := rfl
  have h2 : (BinOp.and64 == BinOp.mod64) = false := rfl
  have h3 : (BinOp.and64 == BinOp.div32) = false := rfl
  have h4 : (BinOp.and64 == BinOp.mod32) = false := rfl
  simp [evalIRStmt, h1, h2, h3, h4, Proofs.evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64]

theorem shape_simulates {kind : NarrowKind} {ctx : LowerCtx} {n : LowerNode}
    (w : NarrowShape kind ctx n) : NodeSimulation ctx n := by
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
  have hs : ic.stmts = [.constImm w.tmp kind.mask, .binOp .and64 w.dst w.ra w.tmp] := hSt.trans w.suffix
  obtain ⟨lv, hl, hml⟩ := hVars (w.a, .reg w.ra) w.leftMapped
  have hl' : env.vars w.a = some (.scalar (ic.st.vregs w.ra)) := by
    simpa only [reg_scalar hml] using hl
  have hE' := source_narrow kind ctx env mc w.a (ic.st.vregs w.ra) hl' w.noShadow
  refine ⟨?_, ?_⟩
  · intro y hy
    cases hy
  · intro code' env' k' mc' hStep
    cases hStep with
    | letVal hE =>
      rw [hE'] at hE
      cases hE
      let value := ic.st.vregs w.ra &&& kind.mask
      let mid : IRCursor := { ic with stmts := [.binOp .and64 w.dst w.ra w.tmp], st := ic.st.setVReg w.tmp kind.mask }
      let after : IRCursor := { mid with stmts := [], st := mid.st.setVReg w.dst value }
      refine ⟨w.j, w.successor, w.next, ks, after, cs, w.nextFound, ?_, ?_⟩
      · have hfirst : IRStep ctx.target ic mid :=
          IRStep.plain hs rfl rfl
        have hval : mid.st.vregs w.ra &&& mid.st.vregs w.tmp = value := by
          simp [mid, value, IRState.setVReg, Ne.symm w.distinct]
        have hsecond : IRStep ctx.target mid after := by
          apply IRStep.plain (s := .binOp .and64 w.dst w.ra w.tmp) (rest := []) rfl rfl
          rw [ir_and, hval]
        exact .step (.local hfirst) (.step (.local hsecond) (.refl _))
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

theorem checkNarrow_sound (kind : NarrowKind) : RuleSound (checkNarrow kind) := by
  intro ctx n h
  cases hw : recognize kind ctx n with
  | none => simp [checkNarrow, hw] at h
  | some w => exact shape_simulates w

def narrowNode (kind : NarrowKind) : LowerNode :=
  { id := 0, srcCode := .letBind 1 (.app kind.primitive [.var 0]) (.ret 1)
    irLoc := ⟨none, 0, 0⟩, varMap := [(0, .reg 0)], jpMap := [],
    callDepth? := some 0, rule := .arith, succs := [1] }

def narrowBlock (kind : NarrowKind) : Block :=
  { id := 0, stmts := #[.constImm 1 kind.mask, .binOp .and64 2 0 1], term := .ret 2 }

def narrowCtx (kind : NarrowKind) : LowerCtx :=
  { source := mkProg (narrowNode kind).srcCode, rodata := [],
    target := { entry := { name := "narrow", params := #[0], blocks := #[narrowBlock kind] },
                rodata := ByteArray.empty },
    cert := { nodes := #[narrowNode kind, { witnessNode1 with
      irLoc := ⟨none, 0, 2⟩, varMap := [(1, .reg 2)] }], entry := 0, helpers := #[] } }

theorem each_accepted (kind : NarrowKind) :
    checkNarrow kind (narrowCtx kind) (narrowNode kind) = true := by
  cases kind <;> decide

theorem wrong_mask_rejected (kind : NarrowKind) :
    checkNarrow kind { (narrowCtx kind) with target :=
      { (narrowCtx kind).target with entry := { (narrowCtx kind).target.entry with blocks :=
        #[{ (narrowBlock kind) with stmts := #[.constImm 1 0, .binOp .and64 2 0 1] }] } } }
      (narrowNode kind) = false := by
  cases kind <;> decide

theorem each_simulated (kind : NarrowKind) : NodeSimulation (narrowCtx kind) (narrowNode kind) :=
  checkNarrow_sound kind _ _ (each_accepted kind)

end LeanSVM.Compiler.LoweringNarrowRule

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LoweringNarrowRule.")
