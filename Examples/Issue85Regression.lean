/-
Examples.Issue85Regression

Regression suite for lean-svm#85:
1. Narrow compares (`UInt32.decEq`, `UInt16.decEq`, `UInt8.decEq`), zero-instruction widenings
   (`UInt8.toUInt64`, `UInt16.toUInt64`, `UInt32.toUInt64`), and `UInt64.decEq` after a `SolanaM Unit`
   helper calling `pubkeyEq` (which leaves an unreachable dead branch jumping into the join block
   and an empty error-exit jump hop to `ensureNonZeroErrReg`).
2. Kernel-checked witnesses for `LowerRegFacts` and `LowerNarrowMask` reachability filtering,
   `LowerNarrowMask.crossBlockRegsNarrow` preserving narrow masks used by `add64`, and
   `LowerReturn.checkError` across empty `.jmp` hops.
-/
import LeanSVM
import LeanSVM.Compiler.CertifyBase
import LeanSVM.Verify.Hygiene

open LeanSVM
open LeanSVM.Compiler

namespace Examples.Issue85Regression

/-! ## 1. Entrypoints for strict `--certify` (M2, M10, M14, M15, plus dynamic/outlined variants) -/

namespace M2
def reqEq (a b : Ptr) (err : UInt64) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq a b) err

def chk (p q : Ptr) (m : UInt32) : SolanaM Unit := do
  reqEq p q 11
  SolanaM.require ((← loadU32 p 0) == m) 12

def entrypoint (input : Ptr) : SolanaM Unit := do
  chk input (input + 64) 0x58454450
end M2

namespace M10
def reqEq (a b : Ptr) (err : UInt64) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq a b) err

def chk (p q : Ptr) (m8 : UInt8) : SolanaM Unit := do
  reqEq p q 11
  SolanaM.require ((← loadU8 p 0) == m8) 12

def entrypoint (input : Ptr) : SolanaM Unit := do
  chk input (input + 64) 7
end M10

namespace M14
def reqEq (a b : Ptr) (err : UInt64) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq a b) err

def chk (p q : Ptr) (b k : UInt8) : SolanaM Unit := do
  reqEq p q 11
  SolanaM.require (b.toUInt64 + k.toUInt64 == 9) 12

def entrypoint (input : Ptr) : SolanaM Unit := do
  let b ← loadU8 input 0
  let k ← loadU8 input 1
  chk input (input + 64) b k
end M14

namespace M15
def reqEq (a b : Ptr) (err : UInt64) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq a b) err

def chk (p q : Ptr) (m64 : UInt64) : SolanaM Unit := do
  reqEq p q 11
  SolanaM.require ((← loadU64 p 0) == m64) 12

def entrypoint (input : Ptr) : SolanaM Unit := do
  chk input (input + 64) 0x12345678
end M15

namespace M16
def reqEq (a b : Ptr) (err : UInt64) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq a b) err

def chk (p q : Ptr) (m16 : UInt16) (w32 : UInt32) : SolanaM Unit := do
  reqEq p q 11
  SolanaM.require ((← loadU16 p 0) == m16) 12
  SolanaM.require (m16.toUInt64 + w32.toUInt64 == 99) 13

def entrypoint (input : Ptr) : SolanaM Unit := do
  let m16 ← loadU16 input 0
  let w32 ← loadU32 input 4
  chk input (input + 64) m16 w32
end M16

namespace M17
@[noinline] def reqEq (a b : Ptr) (err : UInt64) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq a b) err

def chk (p q : Ptr) (m32 : UInt32) : SolanaM Unit := do
  reqEq p q 11
  SolanaM.require ((← loadU32 p 0) == m32) 12

def entrypoint (input : Ptr) : SolanaM Unit := do
  let m32 ← loadU32 input 4
  chk input (input + 64) m32
end M17

open Lean Elab Command in
run_elab do
  let env ← getEnv
  for name in [``M2.entrypoint, ``M10.entrypoint, ``M14.entrypoint, ``M15.entrypoint,
      ``M16.entrypoint, ``M17.entrypoint] do
    match diagnoseStrict env name {} with
    | .error err => throwError "issue85 diagnoseStrict failed for {name}: {repr err}"
    | .ok _ => pure ()
    match compileEntrypointCertifiedStrict env name {} with
    | .error msg => throwError "issue85 strict compilation failed for {name}: {msg}"
    | .ok _ => pure ()

/-! ## 2. Kernel-checked witnesses for dead-block filtering and error-hop returns -/

open SBPF LowerRegFacts LowerNarrowMask LowerReturn LowerCertificate LowerSource LowerIRBridge

/-- Minimal CFG with an unreachable dead block (`bb3`) jumping into the live join block (`bb2`),
    plus a `binOp .add64` consumer of a narrow-loaded register (`r1`). -/
def deadJoinProg : Program :=
  { entry :=
      { name := "dead_join", labelPrefix := "dead_join", params := #[0], nextVReg := 8,
        blocks := #[
          ⟨0, #[], #[.load .b1 1 0 0, .constImm 2 0x58454450], .br 0 1 #[] 4 #[]⟩,
          ⟨1, #[], #[], .jmp 2 #[]⟩,
          ⟨4, #[], #[], .jmp 2 #[]⟩,
          ⟨3, #[], #[.constImm 7 1], .jmp 2 #[]⟩,
          ⟨2, #[], #[.binOp .add64 6 1 1], .ret 6⟩] }
    helpers := #[]
    rodata := ByteArray.empty }

theorem deadJoin_regFacts_preserved :
    let rf := computeRegFacts deadJoinProg
    hasMask (atLoc deadJoinProg rf ⟨none, 2, 0⟩) 1 0xff = true ∧
    (RegFact.eqImm 2 0x58454450 ∈ atLoc deadJoinProg rf ⟨none, 2, 0⟩) := by
  decide

theorem deadJoin_narrowFacts_preserved :
    let nf := computeNarrowFacts deadJoinProg
    hasMask (regFactsAtLocNarrow deadJoinProg nf ⟨none, 2, 0⟩) 1 0xff = true := by
  decide

/-- Positive & negative witness for `LowerReturn.checkError` across an empty `.jmp` hop. -/
def hopErrBlocks : Array Block := #[
  { id := 0, term := .jmp 1 #[] },
  { id := 1, term := .brCmpImm .ne 1 0 2 #[] 3 #[] },
  { id := 2, term := .jmp 4 #[1] },
  { id := 3, stmts := #[.constImm 3 Err.customBase], term := .jmp 4 #[3] },
  { id := 4, params := #[2], term := .ret 2 }]

def hopErrFunc : Func :=
  { name := "hop_err", params := #[0], blocks := hopErrBlocks }

def hopErrNode : LowerNode :=
  { id := 0, srcCode := .ret 1, irLoc := ⟨none, 0, 0⟩,
    varMap := [(1, .ctorTag 1 [.reg 1, .erased])],
    jpMap := [], callDepth? := some 0, rule := .ret, succs := [] }

def hopErrCtx (blocks : Array Block) : LowerCtx :=
  { source := { entry := `main, decls := [{ name := `main, params := [0], body := canonicalErrCode 0 }] }
    rodata := []
    target := { entry := { hopErrFunc with blocks := blocks }, rodata := ByteArray.empty }
    cert := { nodes := #[hopErrNode], entry := 0, helpers := #[] } }

theorem hopErr_accepted :
    checkReturn (hopErrCtx hopErrBlocks) hopErrNode = true := by
  decide

theorem hopErr_simulation :
    NodeSimulation (hopErrCtx hopErrBlocks) hopErrNode :=
  checkReturn_sound _ _ hopErr_accepted

theorem hopErr_nonEmptyHop_rejected :
    checkReturn (hopErrCtx (hopErrBlocks.set! 1
      { id := 1, stmts := #[.constImm 1 0], term := .brCmpImm .ne 1 0 2 #[] 3 #[] }))
      hopErrNode = false := by
  decide

theorem hopErr_paramHop_rejected :
    checkReturn (hopErrCtx (hopErrBlocks.set! 1
      { id := 1, params := #[9], term := .brCmpImm .ne 1 0 2 #[] 3 #[] }))
      hopErrNode = false := by
  decide

run_cmd Lean.Elab.Command.liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Examples.Issue85Regression."

#print axioms Examples.Issue85Regression.deadJoin_regFacts_preserved
#print axioms Examples.Issue85Regression.deadJoin_narrowFacts_preserved
#print axioms Examples.Issue85Regression.hopErr_accepted
#print axioms Examples.Issue85Regression.hopErr_simulation
#print axioms Examples.Issue85Regression.hopErr_nonEmptyHop_rejected
#print axioms Examples.Issue85Regression.hopErr_paramHop_rejected

end Examples.Issue85Regression
