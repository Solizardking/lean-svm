import LeanSVM.Compiler.LowerSemantics
import LeanSVM.Compiler.LowerExtract
import LeanSVM.Compiler.Lower

/-! Guarded UInt64 division and modulo. This reference family matches the
production diamond for a constant numerator and a runtime divisor.
Both zero and nonzero divisors are included in the semantic theorem.
The strict checker rejects any different raw program. -/
namespace LeanSVM.Compiler.LoweringDivModRule

open LeanSVM LeanSVM.SBPF
open LowerSource LowerSemantics LowerObservation
open LowerProofs ProgramRefinement CompileProofs Proofs

inductive Kind where
  | div | mod
  deriving DecidableEq, Repr

def Kind.primitive : Kind → Lean.Name
  | .div => `UInt64.div
  | .mod => `UInt64.mod

def Kind.opcode : Kind → BinOp
  | .div => .div64
  | .mod => .mod64

def Kind.eval : Kind → UInt64 → UInt64 → UInt64
  | .div, a, b => a / b
  | .mod, a, b => a % b

def source (kind : Kind) (a : UInt64) : MonoProgram :=
  mkProg (.letBind 1 (.atom (.lit (.uint64 a)))
    (.letBind 2 (.app kind.primitive [.var 1, .var 0]) (.ret 2)))

def zeroBlock : Kind → Block
  | .div => { id := 2, stmts := #[.constImm 4 0], term := .jmp 3 #[4] }
  | .mod => { id := 2, term := .jmp 3 #[1] }

def target (kind : Kind) (a : UInt64) : Program :=
  { entry := {
      name := "entry", params := #[0]
      blocks := #[
        { id := 0, stmts := #[.constImm 1 a], term := .brCmpImm .ne 0 0 1 #[] 2 #[] },
        { id := 1, stmts := #[.binOp kind.opcode 3 1 0], term := .jmp 3 #[3] },
        zeroBlock kind,
        { id := 3, params := #[2], term := .ret 2 }]
      nextVReg := match kind with | .div => 5 | .mod => 4 },
    rodata := ByteArray.empty }

def output (kind : Kind) (a : UInt64) (x : Input) : Output :=
  ⟨kind.eval a x.ptr, x.initMem, x.hostState⟩

private theorem full_mask (v : UInt64) :
    v &&& (0xFFFFFFFFFFFFFFFF : UInt64) = v := by
  apply UInt64.toBitVec_inj.mp
  change v.toBitVec &&& BitVec.allOnes 64 = v.toBitVec
  exact BitVec.and_allOnes

private theorem div_zero (a : UInt64) : a / 0 = 0 := by
  apply UInt64.toNat_inj.mp
  simp

private theorem mod_zero (a : UInt64) : a % 0 = a := by
  apply UInt64.toNat_inj.mp
  simp

theorem source_halts (kind : Kind) (a : UInt64) (x : Input) :
    MonoHalts (source kind a) [] x (output kind a x) := by
  cases kind with
  | div =>
    refine .step (.letVal rfl) ?_
    refine .step (.letVal rfl) ?_
    refine .step (.retTop rfl) ?_
    change MonoStepStar _ _ (.halted ⟨(a &&& 0xFFFFFFFFFFFFFFFF) /
      (x.ptr &&& 0xFFFFFFFFFFFFFFFF), x.initMem, x.hostState⟩)
      (.halted ⟨a / x.ptr, x.initMem, x.hostState⟩)
    rw [full_mask, full_mask]
    exact .refl _
  | mod =>
    refine .step (.letVal rfl) ?_
    refine .step (.letVal rfl) ?_
    refine .step (.retTop rfl) ?_
    change MonoStepStar _ _ (.halted ⟨(a &&& 0xFFFFFFFFFFFFFFFF) %
      (x.ptr &&& 0xFFFFFFFFFFFFFFFF), x.initMem, x.hostState⟩)
      (.halted ⟨a % x.ptr, x.initMem, x.hostState⟩)
    rw [full_mask, full_mask]
    exact .refl _

theorem target_halts (kind : Kind) (a : UInt64) (x : Input) :
    IRHalts (target kind a) x (output kind a x) := by
  have hdd : (BinOp.div64 == BinOp.div64) = true := rfl
  have hdm : (BinOp.div64 == BinOp.mod64) = false := rfl
  have hd3 : (BinOp.div64 == BinOp.div32) = false := rfl
  have hd4 : (BinOp.div64 == BinOp.mod32) = false := rfl
  have hmd : (BinOp.mod64 == BinOp.div64) = false := rfl
  have hmm : (BinOp.mod64 == BinOp.mod64) = true := rfl
  have hm3 : (BinOp.mod64 == BinOp.div32) = false := rfl
  have hm4 : (BinOp.mod64 == BinOp.mod32) = false := rfl
  have hz : signExt32 0 = 0 := rfl
  refine ⟨3, ?_⟩
  cases kind <;> by_cases h : x.ptr = 0 <;>
    unfold IRHaltsWithFuel evalIRProg <;>
    simp [target, zeroBlock, output, Kind.eval, Kind.opcode, evalIRProgBlocks,
      evalIRProgBlocks.evalIRProgStmts, evalIRStmt, evalIRTerm, initFuncIRState,
      findBlock?, LowerProofs.bindBlockParams, bindParallelVals, IRState.setVReg,
      CmpOp.evalU64, Proofs.evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64,
      hz, h, div_zero, mod_zero, hdd, hdm, hd3, hd4, hmd, hmm, hm3, hm4]

theorem lower_refines (kind : Kind) (a : UInt64) :
    LowerRefines (source kind a) [] (target kind a) := by
  intro x y hy
  have he := monoHalts_deterministic hy (source_halts kind a x)
  subst y
  exact ⟨output kind a x, target_halts kind a x, ObsEq.refl x _⟩

theorem exact_outputs (kind : Kind) (a : UInt64) (x : Input) (y z : Output)
    (hy : MonoHalts (source kind a) [] x y)
    (hz : IRHalts (target kind a) x z) : y = z :=
  (monoHalts_deterministic hy (source_halts kind a x)).trans
    (IRHalts_deterministic hz (target_halts kind a x)).symm

deriving instance DecidableEq for Stmt, Term, Block, Func, Program

def recognize (kind : Kind) (m : MonoProgram) : Option { a : UInt64 // m = source kind a } :=
  match m with
  | ⟨n, [⟨dn, [0], .letBind 1 (.atom (.lit (.uint64 a)))
      (.letBind 2 (.app fn [.var 1, .var 0]) (.ret 2))⟩]⟩ =>
    if h : n = `entry ∧ dn = `entry ∧ fn = kind.primitive then
      some ⟨a, by rcases h with ⟨rfl, rfl, rfl⟩; rfl⟩
    else none
  | _ => none

def check (kind : Kind) (m : MonoProgram) (p : Program) : Bool :=
  match recognize kind m with
  | none => false
  | some w => decide (p = target kind w.val)

theorem check_sound (kind : Kind) (m : MonoProgram) (p : Program)
    (h : check kind m p = true) : LowerRefines m [] p := by
  cases hr : recognize kind m with
  | none => simp [check, hr] at h
  | some w =>
    have hp : p = target kind w.val := by simpa [check, hr] using h
    rw [w.property, hp]
    exact lower_refines kind w.val

def checkedLower (kind : Kind) (env : Lean.Environment) (entry : Lean.Name) :
    Except String (MonoProgram × Program) := do
  let m ← LowerExtract.extractMono env entry
  let p ← lowerEntrypoint env entry
  if check kind m p then pure (m, p)
  else throw "guarded div/mod validator: unsupported or mismatched production output"

theorem reference_accepts (kind : Kind) :
    check kind (source kind 42) (target kind 42) = true := by cases kind <;> decide

theorem unguarded_rejected (kind : Kind) :
    check kind (source kind 42) { (target kind 42) with entry :=
      { (target kind 42).entry with blocks :=
        #[{ id := 0, stmts := #[.constImm 1 42, .binOp kind.opcode 3 1 0], term := .ret 3 }] } } =
    false := by cases kind <;> decide

end LeanSVM.Compiler.LoweringDivModRule

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LoweringDivModRule.")
