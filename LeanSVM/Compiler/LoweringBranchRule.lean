import LeanSVM.Compiler.LowerCertificate

/-! Restricted zero/default branch simulation. The IR branch uses nonzero
truthiness; the source has an explicit zero alternative and default for
every other UInt64. No assumption that the scalar is already Boolean. -/
namespace LeanSVM.Compiler.LoweringBranchRule

open LeanSVM LeanSVM.SBPF
open LowerSource LowerSemantics LowerObservation LowerIRBridge LowerCertificate
open LowerProofs ProgramRefinement CompileProofs Proofs

structure EdgeShape (ctx : LowerCtx) (n : LowerNode) (fn : Func)
    (j : Nat) (bid : BlockId) (v : MonoVar) (r : VReg) where
  next : LowerNode
  blk : Block
  found : ctx.cert.nodes[j]? = some next
  member : j ∈ n.succs
  code : next.srcCode = .ret v
  vars : next.varMap = [(v, .reg r)]
  jp : next.jpMap = []
  depth : next.callDepth? = some 0
  loc : next.irLoc = ⟨n.irLoc.helperLabel?, bid, 0⟩
  blockFound : findBlock? fn.blocks.toList bid = some blk
  params : blk.params = #[]

def recognizeEdge (ctx : LowerCtx) (n : LowerNode) (fn : Func)
    (j : Nat) (bid : BlockId) (v : MonoVar) (r : VReg) :
    Option (EdgeShape ctx n fn j bid v r) :=
  if hm : j ∈ n.succs then
    match hn : ctx.cert.nodes[j]? with
    | none => none
    | some next =>
      match hc : next.srcCode, hv : next.varMap with
      | .ret a, [(b, .reg rr)] =>
        if h : a = v ∧ b = v ∧ rr = r ∧ next.jpMap = [] ∧
            next.callDepth? = some 0 ∧ next.irLoc = ⟨n.irLoc.helperLabel?, bid, 0⟩ then
          match hb : findBlock? fn.blocks.toList bid with
          | none => none
          | some blk =>
            if hp : blk.params = #[] then
              some (by
                rcases h with ⟨ha, hb', hr, hjp, hd, hl⟩
                exact {
                  next, blk, found := hn, member := hm
                  code := by simpa only [ha] using hc
                  vars := by simpa only [hb', hr] using hv
                  jp := hjp, depth := hd, loc := hl, blockFound := hb, params := hp })
            else none
        else none
      | _, _ => none
  else none

structure BranchShape (ctx : LowerCtx) (n : LowerNode) where
  s : MonoVar
  z : MonoVar
  nz : MonoVar
  cond : VReg
  rz : VReg
  rn : VReg
  fn : Func
  blk : Block
  jz : Nat
  jn : Nat
  bz : BlockId
  bn : BlockId
  source : n.srcCode = .cases s [(0, [], .ret z)] (some (.ret nz))
  condMapped : (s, VarRep.reg cond) ∈ n.varMap
  zeroMapped : (z, VarRep.reg rz) ∈ n.varMap
  nonzeroMapped : (nz, VarRep.reg rn) ∈ n.varMap
  depth : n.callDepth? = some 0
  function : n.irLoc.func? ctx.target = some fn
  blockFound : findBlock? fn.blocks.toList n.irLoc.blockId = some blk
  atEnd : blk.stmts.toList.drop n.irLoc.stmtIdx = []
  term : blk.term = .br cond bn #[] bz #[]
  zeroEdge : EdgeShape ctx n fn jz bz z rz
  nonzeroEdge : EdgeShape ctx n fn jn bn nz rn

def recognize (ctx : LowerCtx) (n : LowerNode) : Option (BranchShape ctx n) :=
  match hs : n.srcCode, hm : n.varMap with
  | .cases s [(0, [], .ret z)] (some (.ret nz)),
      [(ss, .reg cond), (zz, .reg rz), (nn, .reg rn)] =>
    if h : ss = s ∧ zz = z ∧ nn = nz ∧ n.callDepth? = some 0 ∧ n.rule = .control then
      match hf : n.irLoc.func? ctx.target with
      | none => none
      | some fn =>
        match hb : findBlock? fn.blocks.toList n.irLoc.blockId with
        | none => none
        | some blk =>
          match ht : blk.term with
          | .br c bn ta bz ea =>
            if he : c = cond ∧ ta = #[] ∧ ea = #[] ∧
                blk.stmts.toList.drop n.irLoc.stmtIdx = [] then
              match hj : n.succs with
              | [jz, jn] =>
                match recognizeEdge ctx n fn jz bz z rz,
                    recognizeEdge ctx n fn jn bn nz rn with
                | some ze, some ne =>
                  some (by
                    rcases h with ⟨hss, hzz, hnn, hd, _⟩
                    rcases he with ⟨hc, hta, hea, hend⟩
                    exact {
                      s, z, nz, cond, rz, rn, fn, blk, jz, jn, bz, bn
                      source := hs
                      condMapped := by rw [hm, hss, hzz, hnn]; simp
                      zeroMapped := by rw [hm, hss, hzz, hnn]; simp
                      nonzeroMapped := by rw [hm, hss, hzz, hnn]; simp
                      depth := hd, function := hf, blockFound := hb, atEnd := hend
                      term := by simpa only [hc, hta, hea] using ht
                      zeroEdge := ze, nonzeroEdge := ne })
                | _, _ => none
              | _ => none
            else none
          | _ => none
    else none
  | _, _ => none

def checkBranch (ctx : LowerCtx) (n : LowerNode) : Bool :=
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

private theorem source_cases (e : MonoEnv) (s z nz : MonoVar) (v : UInt64)
    (h : e.vars s = some (.scalar v)) :
    casesTarget e s [(0, [], .ret z)] (some (.ret nz)) =
      some (e, if v = 0 then .ret z else .ret nz) := by
  have hn : v.toNat = 0 ↔ v = 0 := by
    rw [← UInt64.toNat_zero, UInt64.toNat_inj]
  by_cases hz : v = 0
  · subst v
    simp [casesTarget, h, selectAlt, bindAll]
  · have hn' : v.toNat ≠ 0 := fun h0 => hz (hn.mp h0)
    simp [casesTarget, h, selectAlt, bindAll, hz, hn']

private theorem take_edge {ctx : LowerCtx} {n : LowerNode} {fn : Func}
    {j : Nat} {bid : BlockId} {v : MonoVar} {r : VReg}
    (edge : EdgeShape ctx n fn j bid v r)
    (ks : List CallFrameRel) (x : Input) (ic : IRCursor) (cs : List IRCursor)
    (env : MonoEnv) (k : List MonoFrame) (mc : MonoMach)
    (current : Block)
    (hK : KontRel ctx x k ks cs) (hdepth : ks.length = 0)
    (hf : ic.func = fn) (hfunc : n.irLoc.func? ctx.target = some ic.func)
    (hBlk : findBlock? ic.func.blocks.toList ic.bid = some current)
    (hEmpty : ic.stmts = [])
    (hJump : evalIRTerm current.term ic.st = .jump bid #[])
    (hMem : MemAgreeOutside x.privateRegion mc.mem ic.st.mem)
    (hEnv : ic.env = mc.host)
    (hSp : ic.st.stackPtr = x.initStackSp + UInt64.ofNat (4096 * ks.length))
    (hRo : ic.st.rodataBytes = ctx.target.rodata)
    (hVar : ∃ val, env.vars v = some val ∧ (VarRep.reg r).Matches ic.st val) :
    ∃ j ∈ n.succs, ∃ n' ks' ic' cs', ctx.cert.nodes[j]? = some n' ∧
      StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧
      StateRel ctx n' ks' x (.running (.ret v) env k mc) ic' cs' := by
  let after : IRCursor := { ic with bid := bid, stmts := edge.blk.stmts.toList }
  have hTarget : findBlock? ic.func.blocks.toList bid = some edge.blk := by
    rw [hf]
    exact edge.blockFound
  have hStep : IRStep ctx.target ic after := by
    have hArity : ((#[] : Array VReg).size == edge.blk.params.size) = true := by
      rw [edge.params]
      rfl
    have h := IRStep.jump (p := ctx.target) (c := ic) (blk := current)
      (tb := edge.blk) (tgt := bid) (args := #[]) hEmpty hBlk hJump hTarget hArity
    simpa [after, edge.params, LowerProofs.bindBlockParams, bindParallelVals] using h
  refine ⟨j, edge.member, edge.next, ks, after, cs, edge.found,
    .step (.local hStep) (.refl _), ?_⟩
  refine ⟨_, _, _, _, rfl, edge.code.symm, hK, ?_, ?_, ?_, ⟨edge.blk, hTarget, ?_⟩,
    hMem, hEnv, hSp, hRo, ?_, ?_⟩
  · intro d hd
    have hd0 : d = 0 := Option.some.inj (hd.symm.trans edge.depth)
    subst d
    exact hdepth
  · rw [edge.loc]
    exact hfunc
  · rw [edge.loc]
  · rw [edge.loc]
    rfl
  · intro p hp
    rw [edge.vars] at hp
    have he := List.mem_singleton.mp hp
    subst p
    exact hVar
  · rw [edge.jp]
    exact JpEnvRel.nil _ _ _

theorem shape_simulates {ctx : LowerCtx} {n : LowerNode}
    (w : BranchShape ctx n) : NodeSimulation ctx n := by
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
  have hEmpty : ic.stmts = [] := hSt.trans w.atEnd
  obtain ⟨val, hv, hm⟩ := hVars (w.s, .reg w.cond) w.condMapped
  have hval : env.vars w.s = some (.scalar (ic.st.vregs w.cond)) := by
    simpa only [reg_scalar hm] using hv
  have hCase := source_cases env w.s w.z w.nz (ic.st.vregs w.cond) hval
  refine ⟨?_, ?_⟩
  · intro y hy
    cases hy
  · intro code' env' k' mc' hStep
    cases hStep with
    | casesTake ht =>
      rw [hCase] at ht
      by_cases hzero : ic.st.vregs w.cond = 0
      · rw [if_pos hzero] at ht
        cases ht
        have hJump : evalIRTerm w.blk.term ic.st = .jump w.bz #[] := by
          simp [w.term, evalIRTerm, hzero]
        exact take_edge w.zeroEdge ks x ic cs env k mc w.blk hK
          (hD 0 w.depth) hf hF hBlk hEmpty hJump hMem hEnv hSp hRo
          (hVars (w.z, .reg w.rz) w.zeroMapped)
      · rw [if_neg hzero] at ht
        cases ht
        have hJump : evalIRTerm w.blk.term ic.st = .jump w.bn #[] := by
          simp [w.term, evalIRTerm, hzero]
        exact take_edge w.nonzeroEdge ks x ic cs env k mc w.blk hK
          (hD 0 w.depth) hf hF hBlk hEmpty hJump hMem hEnv hSp hRo
          (hVars (w.nz, .reg w.rn) w.nonzeroMapped)

theorem checkBranch_sound : RuleSound checkBranch := by
  intro ctx n h
  cases hw : recognize ctx n with
  | none => simp [checkBranch, hw] at h
  | some w => exact shape_simulates w

def branchNode : LowerNode :=
  { id := 0, srcCode := .cases 0 [(0, [], .ret 1)] (some (.ret 2)),
    irLoc := ⟨none, 0, 0⟩, varMap := [(0, .reg 0), (1, .reg 1), (2, .reg 2)],
    jpMap := [], callDepth? := some 0, rule := .control, succs := [1, 2] }

def branchBlock : Block :=
  { id := 0, term := .br 0 2 #[] 1 #[] }

def zeroNode : LowerNode :=
  { witnessNode1 with irLoc := ⟨none, 1, 0⟩ }

def nonzeroNode : LowerNode :=
  { witnessNode1 with
    id := 2, srcCode := .ret 2, irLoc := ⟨none, 2, 0⟩
    varMap := [(2, .reg 2)] }

def branchCtx : LowerCtx :=
  { source := mkProg branchNode.srcCode, rodata := [],
    target := {
      entry := { name := "branch", params := #[0], blocks := #[branchBlock, { id := 1, term := .ret 1 }, { id := 2, term := .ret 2 }] }
      rodata := ByteArray.empty },
    cert := { nodes := #[branchNode, zeroNode, nonzeroNode], entry := 0, helpers := #[] } }

theorem branch_accepted : checkBranch branchCtx branchNode = true := by decide

theorem swapped_successors_rejected :
    checkBranch branchCtx { branchNode with succs := [2, 1] } = false := by decide

theorem wrong_condition_rejected :
    checkBranch { branchCtx with target := { branchCtx.target with entry :=
      { branchCtx.target.entry with blocks :=
        #[{ branchBlock with term := .br 1 2 #[] 1 #[] },
          { id := 1, term := .ret 1 }, { id := 2, term := .ret 2 }] } } } branchNode = false := by decide

theorem branch_simulated : NodeSimulation branchCtx branchNode :=
  checkBranch_sound branchCtx branchNode branch_accepted

end LeanSVM.Compiler.LoweringBranchRule

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LoweringBranchRule.")
