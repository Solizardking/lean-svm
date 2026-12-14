import LeanSVM.Compiler.LowerTraceToExpr
import LeanSVM.Verify.Hygiene

/-!
Kernel-verified regressions for observation-based join pruning, lexical join scoping,
and targeted `.boolReg` slot downgrade:
1. `deadArmBoolSlot`: a statically unreachable arm passing `.ctor 0 []` to a join must not
   poison a live `.reg` parameter slot via `mergeSlot`.
2. `wideMixedBoolSlot`: with 4+ inferred `.boolReg` slots, targeted `failedBoolSlots`
   downgrades only the mismatched `.reg` slot in a single retry, accepting mixed layouts
   such as `[.reg, .boolReg, .boolReg, .boolReg]`.
3. `deadNestedJp`: a `.jmp outer` inside a dead inner `.jp`'s body must not pin `outer` in
   `matchedJps` and abort outer backtracking.
4. `inlineCalleeSameJpId`: an inline callee reusing a dead inner join's ID must not leak
   `matchedJps` into the caller's scope and falsely mark the caller's dead join live.
5. `zeroFoldRollback`: a failed `attemptReplay` (zero-fold speculation) must preserve
   `lookedUpJps` so `chooseBlock` still tries subsequent candidate blocks when the fallback
   fails on a non-atom binding (`UInt64.add`) before reaching `.jmp`.
-/

namespace LeanSVM.Compiler.LowerTraceJoinPruningRegression

open LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerCertificate LeanSVM.Compiler.LowerABIEndToEnd

open Lean Meta Elab Tactic in
elab "kernel_refl_pruning" : tactic => do
  let goal ← getMainGoal
  let type ← instantiateMVars (← goal.getType)
  let some (_, _, rhs) := type.eq? | throwError "expected equality"
  goal.assign (← mkEqRefl rhs)
  replaceMainGoal []

/-- Dead arm 0 passes `.ctor 0 []` (bool candidate) to join 10 while live arm 1 passes `.reg 0`. -/
def deadArmBoolSlotCode : MonoCode :=
  .letBind 1 (.ctor 1 [])
    (.jp 10 [2] (.letBind 3 (.app ``UInt64.add [.var 2, .var 0]) (.ret 3))
      (.cases 1
        [(0, [], .letBind 4 (.ctor 0 []) (.jmp 10 [.var 4])),
         (1, [], .jmp 10 [.var 0])]
        none))

def deadArmBoolSlotSource : MonoProgram :=
  ⟨`deadArmBoolSlot, [⟨`deadArmBoolSlot, [0], deadArmBoolSlotCode⟩]⟩

def deadArmBoolSlotTarget : Program :=
  { entry := { name := "deadArmBoolSlot", params := #[0], isEntry := true, blocks := #[
      { id := 0, term := .jmp 1 #[0] },
      { id := 1, params := #[2], stmts := #[.binOp .add64 3 2 0], term := .ret 3 }] }
    rodata := ByteArray.empty }

/-- 4 inferred `.boolReg` slots inside an inline callee where live arm passes
    `[.reg, .boolReg, .boolReg, .boolReg]`. -/
def wideMixedBoolSlotCallee : MonoCode :=
  .letBind 1 (.ctor 1 [])
    (.jp 10 [2, 3, 4, 5] (.letBind 9 (.app ``UInt64.add [.var 2, .var 0]) (.ret 9))
      (.cases 1
        [(0, [], .letBind 7 (.ctor 0 []) (.jmp 10 [.var 7, .var 7, .var 7, .var 7])),
         (1, [], .letBind 8 (.ctor 1 []) (.jmp 10 [.var 0, .var 8, .var 8, .var 8]))]
        none))

def wideMixedBoolSlotSource : MonoProgram :=
  ⟨`wideMixedBoolSlot,
    [⟨`wideMixedBoolSlot, [0], .letBind 20 (.app `wideCallee [.var 0]) (.ret 20)⟩,
     ⟨`wideCallee, [0], wideMixedBoolSlotCallee⟩]⟩

def wideMixedBoolSlotTarget : Program :=
  { entry := { name := "wideMixedBoolSlot", params := #[0], isEntry := true, blocks := #[
      { id := 0, stmts := #[.constImm 8 1], term := .jmp 1 #[0, 8, 8, 8] },
      { id := 1, params := #[2, 3, 4, 5], stmts := #[.binOp .add64 9 2 0], term := .ret 9 }] }
    rodata := ByteArray.empty }

/-- Same 4-slot mixed layout preceded by an empty zero-fold jump (`bb0 -> bb2 -> bb1`),
    verifying failed static speculation does not record `.ctorTag` args as bool mismatches. -/
def foldedWideBoolTarget : Program :=
  { entry := { name := "wideMixedBoolSlot", params := #[0], isEntry := true, blocks := #[
      { id := 0, term := .jmp 2 #[] },
      { id := 1, params := #[2, 3, 4, 5], stmts := #[.binOp .add64 9 2 0], term := .ret 9 },
      { id := 2, stmts := #[.constImm 8 1], term := .jmp 1 #[0, 8, 8, 8] }] }
    rodata := ByteArray.empty }

/-- Lexical shadowing: inner `.jp 10` jumps in its body to outer `.jp 10`. Distinct scope IDs
    ensure outer `10` keeps its lookup observation across inner `chooseBlock`. -/
def shadowSameJpCode : MonoCode :=
  .jp 10 [2] (.letBind 4 (.app ``UInt64.add [.var 2, .var 0]) (.ret 4))
    (.jp 10 [3] (.jmp 10 [.var 3]) (.jmp 10 [.var 0]))

def shadowSameJpSource : MonoProgram :=
  ⟨`shadowSameJp, [⟨`shadowSameJp, [0], shadowSameJpCode⟩]⟩

def shadowSameJpTarget : Program :=
  { entry := { name := "shadowSameJp", params := #[0], isEntry := true, blocks := #[
      { id := 0, term := .jmp 1 #[0] },
      { id := 1, params := #[3], term := .jmp 2 #[3] },
      { id := 2, params := #[2], stmts := #[.binOp .add64 4 2 0], term := .ret 4 }] }
    rodata := ByteArray.empty }

/-- Three nested shadowed `.jp 10` binders: innermost jumps to middle, middle jumps to outermost.
    Transitive `jpClosure` ensures outermost `10` stays marked looked-up across nested scopes. -/
def tripleShadowSameJpCode : MonoCode :=
  .jp 10 [2] (.letBind 4 (.app ``UInt64.add [.var 2, .var 0]) (.ret 4))
    (.jp 10 [3] (.jmp 10 [.var 3])
      (.jp 10 [5] (.jmp 10 [.var 5]) (.jmp 10 [.var 0])))

def tripleShadowSameJpSource : MonoProgram :=
  ⟨`tripleShadowSameJp, [⟨`tripleShadowSameJp, [0], tripleShadowSameJpCode⟩]⟩

def tripleShadowSameJpTarget : Program :=
  { entry := { name := "tripleShadowSameJp", params := #[0], isEntry := true, blocks := #[
      { id := 0, term := .jmp 1 #[0] },
      { id := 1, params := #[5], term := .jmp 2 #[5] },
      { id := 2, params := #[3], term := .jmp 3 #[3] },
      { id := 3, params := #[2], stmts := #[.binOp .add64 4 2 0], term := .ret 4 }] }
    rodata := ByteArray.empty }

/-- Void `SolanaM Unit` helper call (`Stmt.call none`) returning `.ctorTag 0 [.erased, .erased]`
    with a dummy `constImm r 0` + `ret r` (matching `LeanSVM.CPI.zeroWords`). -/
def erasedUnitHelperCode : MonoCode :=
  .letBind 2 (.ctor 0 [.erased, .erased]) (.ret 2)

def erasedUnitCallerCode : MonoCode :=
  .letBind 1 (.app `unitHelper [.var 0, .erased])
    (.cases 1 [(0, [3, 4], .ret 0)] none)

def erasedUnitHelperSource : MonoProgram :=
  ⟨`erasedUnitCaller,
    [⟨`erasedUnitCaller, [0], erasedUnitCallerCode⟩,
     ⟨`unitHelper, [5, 6], erasedUnitHelperCode⟩]⟩

def erasedUnitHelperTarget : Program :=
  { entry := { name := "erasedUnitCaller", params := #[0], isEntry := true, blocks := #[
      { id := 0, stmts := #[.call none "fn_unit_" #[0]], term := .ret 0 }] },
    helpers := #[{
      name := "unitHelper", labelPrefix := "fn_unit_", params := #[5], isEntry := false,
      blocks := #[{ id := 0, stmts := #[.constImm 7 0], term := .ret 7 }] }],
    rodata := ByteArray.empty }

/-- Depth-10 chain of pure atom bindings over 10 empty-arg jumps ending in `.unreach`.
    Without `jumpValueRetriesLeft`, speculation explores `C(20, 10) = 184,756` terminal paths. -/
def jumpValueChainCode : Nat → MonoCode
  | 0 => .unreach
  | k + 1 => .letBind (k + 1) (.atom (.lit (.uint64 0))) (jumpValueChainCode k)

def jumpValueChainSource : MonoProgram :=
  ⟨`jumpValueChain, [⟨`jumpValueChain, [0], jumpValueChainCode 10⟩]⟩

def jumpValueChainTarget : Program :=
  let blks := (List.range 10).map (fun i => ({ id := i, term := .jmp (i + 1) #[] } : Block)) ++
    [({ id := 10, term := .ret 0 } : Block)]
  { entry := { name := "jumpValueChain", params := #[0], isEntry := true, blocks := blks.toArray },
    rodata := ByteArray.empty }

/-- Outer join 10 has wrong candidate `bb2` (`sub64`) and right candidate `bb3` (`add64`).
    Dead inner join 11 has `bb1` jumping to `bb2` and `bb4` jumping to `bb3`. -/
def deadNestedJpCode : MonoCode :=
  .jp 10 [2] (.letBind 4 (.app ``UInt64.add [.var 2, .var 0]) (.ret 4))
    (.jp 11 [3] (.jmp 10 [.var 3]) (.ret 0))

def deadNestedJpSource : MonoProgram :=
  ⟨`deadNestedJp, [⟨`deadNestedJp, [0], deadNestedJpCode⟩]⟩

def deadNestedJpTarget : Program :=
  { entry := { name := "deadNestedJp", params := #[0], isEntry := true, blocks := #[
      { id := 0, term := .ret 0 },
      { id := 1, params := #[3], term := .jmp 2 #[3] },
      { id := 2, params := #[2], stmts := #[.binOp .sub64 4 2 0], term := .ret 4 },
      { id := 3, params := #[5], stmts := #[.binOp .add64 6 5 0], term := .ret 6 },
      { id := 4, params := #[7], term := .jmp 3 #[7] }] }
    rodata := ByteArray.empty }

/-- Inline callee matches its own join 11 before returning. Caller's dead join 11 must remain
    dead so `.jmp 10` inside caller's dead join 11 does not pin outer join 10. -/
def inlineCalleeCode : MonoCode :=
  .jp 11 [8] (.ret 8) (.jmp 11 [.var 0])

def inlineCalleeSameJpCode : MonoCode :=
  .jp 10 [2] (.letBind 4 (.app ``UInt64.add [.var 2, .var 0]) (.ret 4))
    (.jp 11 [3] (.jmp 10 [.var 3])
      (.letBind 9 (.app `inlineCallee [.var 0]) (.ret 9)))

def inlineCalleeSameJpSource : MonoProgram :=
  ⟨`inlineCalleeSameJp,
    [⟨`inlineCalleeSameJp, [0], inlineCalleeSameJpCode⟩,
     ⟨`inlineCallee, [0], inlineCalleeCode⟩]⟩

def inlineCalleeSameJpTarget : Program :=
  { entry := { name := "inlineCalleeSameJp", params := #[0], isEntry := true, blocks := #[
      { id := 0, term := .jmp 5 #[0] },
      { id := 1, params := #[3], term := .jmp 2 #[3] },
      { id := 2, params := #[2], stmts := #[.binOp .sub64 4 2 0], term := .ret 4 },
      { id := 3, params := #[5], stmts := #[.binOp .add64 6 5 0], term := .ret 6 },
      { id := 4, params := #[7], term := .jmp 3 #[7] },
      { id := 5, params := #[8], term := .ret 8 }] }
    rodata := ByteArray.empty }

/-- Zero-fold speculates on `UInt64.add` then `jmp 10` at `bb1` inside `attemptReplay`. With
    `prune = false`, wrong candidate `bb2` is tried first, looks up `10` inside `attemptReplay`
    and rolls back. Then `replayStatic` at `bb0` fails immediately on `UInt64.add` before
    reaching `.jmp 10`. Preserving `lookedUpJps` across rollback lets `chooseBlock` try `bb3`. -/
def zeroFoldRollbackCode : MonoCode :=
  .letBind 1 (.ctor 0 [])
    (.jp 10 [2] (.letBind 4 (.atom (.lit (.uint64 42))) (.ret 4))
      (.cases 1
        [(0, [], .letBind 7 (.app ``UInt64.add [.var 0, .var 0]) (.jmp 10 [.var 7])),
         (1, [], .ret 0)]
        none))

def zeroFoldRollbackSource : MonoProgram :=
  ⟨`zeroFoldRollback, [⟨`zeroFoldRollback, [0], zeroFoldRollbackCode⟩]⟩

def zeroFoldRollbackTarget : Program :=
  { entry := { name := "zeroFoldRollback", params := #[0], isEntry := true, blocks := #[
      { id := 0, term := .jmp 1 #[] },
      { id := 1, stmts := #[.binOp .add64 7 0 0], term := .jmp 3 #[7] },
      { id := 2, params := #[2], stmts := #[.constImm 4 42], term := .ret 4 },
      { id := 3, params := #[5], stmts := #[.constImm 6 42], term := .ret 6 }] }
    rodata := ByteArray.empty }

open Lean Elab Term in
elab "dead_arm_bool_slot_ev" : term => do
  match LowerTrace.emitRaw deadArmBoolSlotSource.entry deadArmBoolSlotTarget
      deadArmBoolSlotSource [] with
  | .error msg => throwError "deadArmBoolSlot: {msg}"
  | .ok ev => return toExpr ev

open Lean Elab Term in
elab "wide_mixed_bool_slot_ev" : term => do
  match LowerTrace.emitRaw wideMixedBoolSlotSource.entry wideMixedBoolSlotTarget
      wideMixedBoolSlotSource [] with
  | .error msg => throwError "wideMixedBoolSlot: {msg}"
  | .ok ev => return toExpr ev

open Lean Elab Term in
elab "dead_nested_jp_ev" : term => do
  match LowerTrace.emitRaw deadNestedJpSource.entry deadNestedJpTarget
      deadNestedJpSource [] with
  | .error msg => throwError "deadNestedJp: {msg}"
  | .ok ev => return toExpr ev

open Lean Elab Term in
elab "inline_callee_same_jp_ev" : term => do
  match LowerTrace.emitRaw inlineCalleeSameJpSource.entry inlineCalleeSameJpTarget
      inlineCalleeSameJpSource [] with
  | .error msg => throwError "inlineCalleeSameJp: {msg}"
  | .ok ev => return toExpr ev

open Lean Elab Term in
elab "zero_fold_rollback_ev" : term => do
  match LowerTrace.emitRaw zeroFoldRollbackSource.entry zeroFoldRollbackTarget
      zeroFoldRollbackSource [] false with
  | .error msg => throwError "zeroFoldRollback: {msg}"
  | .ok ev => return toExpr ev

open Lean Elab Term in
elab "folded_wide_bool_ev" : term => do
  match LowerTrace.emitRaw wideMixedBoolSlotSource.entry foldedWideBoolTarget
      wideMixedBoolSlotSource [] with
  | .error msg => throwError "foldedWideBool: {msg}"
  | .ok ev => return toExpr ev

open Lean Elab Term in
elab "shadow_same_jp_ev" : term => do
  match LowerTrace.emitRaw shadowSameJpSource.entry shadowSameJpTarget
      shadowSameJpSource [] with
  | .error msg => throwError "shadowSameJp: {msg}"
  | .ok ev => return toExpr ev

open Lean Elab Term in
elab "triple_shadow_same_jp_ev" : term => do
  match LowerTrace.emitRaw tripleShadowSameJpSource.entry tripleShadowSameJpTarget
      tripleShadowSameJpSource [] with
  | .error msg => throwError "tripleShadowSameJp: {msg}"
  | .ok ev => return toExpr ev

open Lean Elab Term in
elab "erased_unit_helper_ev" : term => do
  match LowerTrace.emitRaw erasedUnitHelperSource.entry erasedUnitHelperTarget
      erasedUnitHelperSource [] with
  | .error msg => throwError "erasedUnitHelper: {msg}"
  | .ok ev => return toExpr ev

def deadArmBoolSlotEv : LowerEvidence := dead_arm_bool_slot_ev
def wideMixedBoolSlotEv : LowerEvidence := wide_mixed_bool_slot_ev
def foldedWideBoolEv : LowerEvidence := folded_wide_bool_ev
def shadowSameJpEv : LowerEvidence := shadow_same_jp_ev
def tripleShadowSameJpEv : LowerEvidence := triple_shadow_same_jp_ev
def erasedUnitHelperEv : LowerEvidence := erased_unit_helper_ev
def deadNestedJpEv : LowerEvidence := dead_nested_jp_ev
def inlineCalleeSameJpEv : LowerEvidence := inline_callee_same_jp_ev
def zeroFoldRollbackEv : LowerEvidence := zero_fold_rollback_ev

theorem deadArmBoolSlot_emitRaw :
    LowerTrace.emitRaw deadArmBoolSlotSource.entry deadArmBoolSlotTarget
      deadArmBoolSlotSource [] = .ok deadArmBoolSlotEv := by
  kernel_refl_pruning

theorem deadArmBoolSlot_validated :
    validateLowerProgramABI deadArmBoolSlotSource [] deadArmBoolSlotTarget
      deadArmBoolSlotEv.lowerCert = true := by
  decide +kernel

theorem wideMixedBoolSlot_emitRaw :
    LowerTrace.emitRaw wideMixedBoolSlotSource.entry wideMixedBoolSlotTarget
      wideMixedBoolSlotSource [] = .ok wideMixedBoolSlotEv := by
  kernel_refl_pruning

theorem wideMixedBoolSlot_validated :
    validateLowerProgramABI wideMixedBoolSlotSource [] wideMixedBoolSlotTarget
      wideMixedBoolSlotEv.lowerCert = true := by
  decide +kernel

theorem deadNestedJp_emitRaw :
    LowerTrace.emitRaw deadNestedJpSource.entry deadNestedJpTarget
      deadNestedJpSource [] = .ok deadNestedJpEv := by
  kernel_refl_pruning

theorem deadNestedJp_validated :
    validateLowerProgramABI deadNestedJpSource [] deadNestedJpTarget
      deadNestedJpEv.lowerCert = true := by
  decide +kernel

theorem inlineCalleeSameJp_emitRaw :
    LowerTrace.emitRaw inlineCalleeSameJpSource.entry inlineCalleeSameJpTarget
      inlineCalleeSameJpSource [] = .ok inlineCalleeSameJpEv := by
  kernel_refl_pruning

theorem inlineCalleeSameJp_validated :
    validateLowerProgramABI inlineCalleeSameJpSource [] inlineCalleeSameJpTarget
      inlineCalleeSameJpEv.lowerCert = true := by
  decide +kernel

theorem zeroFoldRollback_emitRaw :
    LowerTrace.emitRaw zeroFoldRollbackSource.entry zeroFoldRollbackTarget
      zeroFoldRollbackSource [] false = .ok zeroFoldRollbackEv := by
  kernel_refl_pruning

theorem zeroFoldRollback_validated :
    validateLowerProgramABI zeroFoldRollbackSource [] zeroFoldRollbackTarget
      zeroFoldRollbackEv.lowerCert = true := by
  decide +kernel

theorem foldedWideBool_emitRaw :
    LowerTrace.emitRaw wideMixedBoolSlotSource.entry foldedWideBoolTarget
      wideMixedBoolSlotSource [] = .ok foldedWideBoolEv := by
  kernel_refl_pruning

theorem foldedWideBool_validated :
    validateLowerProgramABI wideMixedBoolSlotSource [] foldedWideBoolTarget
      foldedWideBoolEv.lowerCert = true := by
  decide +kernel

theorem shadowSameJp_emitRaw :
    LowerTrace.emitRaw shadowSameJpSource.entry shadowSameJpTarget
      shadowSameJpSource [] = .ok shadowSameJpEv := by
  kernel_refl_pruning

theorem shadowSameJp_validated :
    validateLowerProgramABI shadowSameJpSource [] shadowSameJpTarget
      shadowSameJpEv.lowerCert = true := by
  decide +kernel

theorem tripleShadowSameJp_emitRaw :
    LowerTrace.emitRaw tripleShadowSameJpSource.entry tripleShadowSameJpTarget
      tripleShadowSameJpSource [] = .ok tripleShadowSameJpEv := by
  kernel_refl_pruning

theorem tripleShadowSameJp_validated :
    validateLowerProgramABI tripleShadowSameJpSource [] tripleShadowSameJpTarget
      tripleShadowSameJpEv.lowerCert = true := by
  decide +kernel

theorem erasedUnitHelper_emitRaw :
    LowerTrace.emitRaw erasedUnitHelperSource.entry erasedUnitHelperTarget
      erasedUnitHelperSource [] = .ok erasedUnitHelperEv := by
  kernel_refl_pruning

theorem erasedUnitHelper_validated :
    validateLowerProgramABI erasedUnitHelperSource [] erasedUnitHelperTarget
      erasedUnitHelperEv.lowerCert = true := by
  decide +kernel

/-- Depth-10 nested empty-arg joins over two mutually jumping empty-arg blocks (`bb0 ↔ bb1`),
    terminating in `.unreach`. Without `zeroJoinRetriesLeft` and `anyMatchedJps`, both live
    and dead chains explore `2^10 = 1024`+ exponential paths. -/
def nestedZeroJoinChainCode : Nat → MonoCode
  | 0 => .unreach
  | k + 1 => .jp (100 + k) [] (nestedZeroJoinChainCode k) (.jmp (100 + k) [])

def nestedZeroJoinChainSource : MonoProgram :=
  ⟨`nestedZeroJoinChain, [⟨`nestedZeroJoinChain, [0], nestedZeroJoinChainCode 10⟩]⟩

def nestedZeroJoinChainTarget : Program :=
  { entry := { name := "nestedZeroJoinChain", params := #[0], isEntry := true, blocks := #[
      { id := 0, term := .jmp 1 #[] },
      { id := 1, term := .jmp 0 #[] }] }
    rodata := ByteArray.empty }

/-- Unused outer join wrapping `nestedZeroJoinChainCode 10` over `bb1 ↔ bb2` (`inDeadJp = true`).
    Separating `anyMatchedJps` from live-edge `matchedJps` keeps dead-join search bounded. -/
def deadNestedZeroJoinChainSource : MonoProgram :=
  ⟨`deadNestedZeroJoinChain,
    [⟨`deadNestedZeroJoinChain, [0], .jp 99 [] (nestedZeroJoinChainCode 10) (.ret 0)⟩]⟩

def deadNestedZeroJoinChainTarget : Program :=
  { entry := { name := "deadNestedZeroJoinChain", params := #[0], isEntry := true, blocks := #[
      { id := 0, term := .ret 0 },
      { id := 1, term := .jmp 2 #[] },
      { id := 2, term := .jmp 1 #[] }] }
    rodata := ByteArray.empty }

/-- Shared empty-arg inner join (`jp 11`) reached via `bb2` (which also jumps to `bb1`) on
    arm 0 and `bb3 → bb2` on arm 1. Because `bb2` can match via `checkJmpZero`, matching
    `bb2 → bb1` via `checkJmp` must NOT pin `bb1` and prune `bb2`. -/
def mixedZeroRealSharedJoinCode : MonoCode :=
  .jp 10 []
    (.jp 11 [] (.jp 12 [] (.ret 0) (.jmp 12 []))
      (.letBind 1 (.atom (.lit (.uint64 0)))
        (.letBind 2 (.app ``UInt64.decEq [.var 0, .var 1])
          (.cases 2 [(0, [], .jmp 11 []), (1, [], .jmp 11 [])] none))))
    (.jmp 10 [])

def mixedZeroRealSharedJoinSource : MonoProgram :=
  ⟨`mixedZeroRealSharedJoin, [⟨`mixedZeroRealSharedJoin, [0], mixedZeroRealSharedJoinCode⟩]⟩

def mixedZeroRealSharedJoinTarget : Program :=
  { entry := { name := "mixedZeroRealSharedJoin", params := #[0], isEntry := true, blocks := #[
      { id := 0, stmts := #[.constImm 1 0, .cmp .eq 2 0 1],
        term := .brCmpImm .eq 2 0 2 #[] 3 #[] },
      { id := 1, term := .ret 0 },
      { id := 2, term := .jmp 1 #[] },
      { id := 3, term := .jmp 2 #[] }] }
    rodata := ByteArray.empty }

/-- 19 independent `cases` arms all branching to `bb100` (which appears first in candidate
    order before `bb101`), where `bb100` jumps to `bb101` (`add64 + ret`). Every arm first
    matches `bb100` via `checkJmpZero`, fails on `add64`, spends 1 zero-step retry, and
    succeeds on `bb101`. Succeeds even with `zeroJoinRetriesLeft = 1` (and fails with `0`),
    proving `chooseBlock` restores the retry budget on success across independent arms. -/
def independentZeroArm (k : Nat) : MonoCode :=
  .jp (200 + k) []
    (.letBind (300 + k) (.app ``UInt64.add [.var 0, .var 0]) (.ret (300 + k)))
    (.jmp (200 + k) [])

def manyIndependentZeroRetriesCode : Nat → MonoCode
  | 0 => independentZeroArm 0
  | k + 1 =>
    .letBind (500 + k) (.atom (.lit (.uint64 (UInt64.ofNat (k + 1)))))
      (.letBind (400 + k) (.app ``UInt64.decEq [.var 0, .var (500 + k)])
        (.cases (400 + k)
          [(0, [], manyIndependentZeroRetriesCode k), (1, [], independentZeroArm (k + 1))] none))

def manyIndependentZeroRetriesSource : MonoProgram :=
  ⟨`manyIndependentZeroRetries,
    [⟨`manyIndependentZeroRetries, [0], manyIndependentZeroRetriesCode 18⟩]⟩

def manyIndependentZeroRetriesTarget : Program :=
  let mkArm (i : Nat) : Block :=
    let base := 10 * i + 1
    { id := i, stmts := #[.constImm base (UInt64.ofNat (18 - i)), .cmp .eq (base + 1) 0 base],
      term := .brCmpImm .eq (base + 1) 0 (i + 1) #[] 100 #[] }
  let blks :=
    [ { id := 0, stmts := #[.constImm 1 18, .cmp .eq 2 0 1],
        term := .brCmpImm .eq 2 0 1 #[] 100 #[] },
      { id := 100, term := .jmp 101 #[] },
      { id := 101, stmts := #[.binOp .add64 999 0 0], term := .ret 999 } ] ++
    ((List.range 17).map fun j => mkArm (j + 1)) ++
    [ { id := 18, term := .jmp 101 #[] } ]
  { entry := { name := "manyIndependentZeroRetries", params := #[0], isEntry := true,
               blocks := blks.toArray }
    rodata := ByteArray.empty }

/-- Single-candidate zero-step failure must not charge `zeroJoinRetriesLeft` when `bs = []`. -/
def singleCandidateZeroFailSource : MonoProgram :=
  ⟨`singleCandidateZeroFail, [⟨`singleCandidateZeroFail, [0], .jp 10 [] .unreach (.jmp 10 [])⟩]⟩

def singleCandidateZeroFailTarget : Program :=
  { entry := { name := "singleCandidateZeroFail", params := #[0], isEntry := true,
               blocks := #[{ id := 0, term := .ret 0 }] }
    rodata := ByteArray.empty }

/-- Dead inner join targeting an enclosing join across 18 candidate blocks (17 `sub64` decoys
    before the real `add64` target). Scoped `deadStartSid` keeps dead-edge matches out of
    the enclosing join's `anyMatchedJps` so the retry budget is never charged. -/
def deadNested18Target : Program :=
  let decoys := (List.range 17).map fun i =>
    ({ id := i + 2, params := #[2 * i + 20],
       stmts := #[.binOp .sub64 (2 * i + 21) (2 * i + 20) 0], term := .ret (2 * i + 21) } : Block)
  let blks :=
    [ ({ id := 0, term := .ret 0 } : Block),
      ({ id := 1, params := #[3], term := .jmp 2 #[3] } : Block) ] ++
    decoys ++
    [ ({ id := 19, params := #[90], stmts := #[.binOp .add64 91 90 0], term := .ret 91 } : Block),
      ({ id := 20, params := #[92], term := .jmp 19 #[92] } : Block) ]
  { entry := { name := "deadNestedJp", params := #[0], isEntry := true, blocks := blks.toArray }
    rodata := ByteArray.empty }

/-- Unused outer join wrapping 6 nested acyclic empty-arg joins jumping to `.ret 0` at `bb1`.
    Recording zero-step block hints keeps search linear (~28 attempts vs 17,424). -/
def acyclicDeadInnerCode : Nat → MonoCode
  | 0 => .ret 0
  | n + 1 =>
    .jp (200 + n) [] (.ret 0)
      (.letBind (500 + n) (.atom (.lit (.uint64 (UInt64.ofNat (n + 1)))))
        (.letBind (400 + n) (.app ``UInt64.decEq [.var 0, .var (500 + n)])
          (.cases (400 + n) [(0, [], acyclicDeadInnerCode n), (1, [], .jmp (200 + n) [])] none)))

def acyclicDeadNestedSource : MonoProgram :=
  ⟨`acyclicDeadNested, [⟨`acyclicDeadNested, [0], .jp 99 [1000] (acyclicDeadInnerCode 6) (.ret 0)⟩]⟩

def acyclicDeadNestedTarget : Program :=
  let mkArm (i : Nat) : Block :=
    let base := 10 * i + 1
    { id := if i == 0 then 2 else 3 * i, params := if i == 0 then #[999] else #[],
      stmts := #[.constImm base (UInt64.ofNat (6 - i)), .cmp .eq (base + 1) 0 base],
      term := .brCmpImm .eq (base + 1) 0 (3 * i + 3) #[] 1 #[] }
  let stmts := (List.range 6).map mkArm
  let blks :=
    [{ id := 0, term := .ret 0 }] ++ stmts.take 2 ++ [{ id := 1, term := .ret 0 }] ++
    stmts.drop 2 ++ [{ id := 18, term := .ret 0 }]
  { entry := { name := "acyclicDeadNested", params := #[0], isEntry := true,
               blocks := blks.toArray }
    rodata := ByteArray.empty }

/-- Depth-10 chain of entirely unused joins ending in `.unreach`. Bounding retries inside
    `inDeadJp = true` cuts attempts from 2,046 to linear (< 80). -/
def unusedJoinChainCode : Nat → MonoCode
  | 0 => .unreach
  | n + 1 => .jp (300 + n) [] (unusedJoinChainCode n) (.ret 0)

def unusedJoinChainSource : MonoProgram :=
  ⟨`unusedJoinChain, [⟨`unusedJoinChain, [0], unusedJoinChainCode 10⟩]⟩

def unusedJoinChainTarget : Program :=
  { entry := { name := "unusedJoinChain", params := #[0], isEntry := true, blocks := #[
      { id := 0, term := .ret 0 },
      { id := 1, term := .ret 0 }] }
    rodata := ByteArray.empty }

/-- Live zero-step outer join whose body contains a real inner join (`bb1`). Because the
    zero-step outer join records `matchedJps`, `isDead` stays `false` when replaying its body,
    so a failing continuation after the inner pinned real jump stops after 1 inner attempt
    instead of retrying decoy `bb2`. -/
def nestedZeroJoinInnerCode : MonoCode :=
  .jp 10 [] (.jp 11 [2] (.letBind 4 (.app ``UInt64.add [.var 2, .var 0]) (.ret 4))
    (.jmp 11 [.var 0])) (.jmp 10 [])

def nestedZeroJoinInnerSource : MonoProgram :=
  ⟨`nestedZeroJoinInner, [⟨`nestedZeroJoinInner, [0], nestedZeroJoinInnerCode⟩]⟩

def nestedZeroJoinInnerTarget : Program :=
  { entry := { name := "nestedZeroJoinInner", params := #[0], isEntry := true, blocks := #[
      { id := 0, term := .jmp 1 #[0] },
      { id := 1, params := #[2], stmts := #[.binOp .add64 4 2 0], term := .ret 4 },
      { id := 2, params := #[3], stmts := #[.binOp .sub64 5 3 0], term := .ret 5 }] }
    rodata := ByteArray.empty }

def nestedZeroJoinInnerFailCode : MonoCode :=
  .jp 10 []
    (.jp 11 [2] (.letBind 4 (.app ``UInt64.add [.var 2, .var 0]) .unreach)
      (.letBind 3 (.app ``UInt64.add [.var 0, .var 0]) (.jmp 11 [.var 3])))
    (.jmp 10 [])

def nestedZeroJoinInnerFailSource : MonoProgram :=
  ⟨`nestedZeroJoinInnerFail, [⟨`nestedZeroJoinInnerFail, [0], nestedZeroJoinInnerFailCode⟩]⟩

def nestedZeroJoinInnerFailTarget : Program :=
  { entry := { name := "nestedZeroJoinInnerFail", params := #[0], isEntry := true, blocks := #[
      { id := 0, stmts := #[.binOp .add64 3 0 0], term := .jmp 1 #[3] },
      { id := 1, params := #[2], stmts := #[.binOp .add64 4 2 0], term := .ret 4 },
      { id := 2, params := #[5], stmts := #[.binOp .sub64 6 5 0], term := .ret 6 }] }
    rodata := ByteArray.empty }

open Lean Elab Term in
elab "mixed_zero_real_shared_join_ev" : term => do
  match LowerTrace.emitRaw mixedZeroRealSharedJoinSource.entry mixedZeroRealSharedJoinTarget
      mixedZeroRealSharedJoinSource [] with
  | .error msg => throwError "mixedZeroRealSharedJoin: {msg}"
  | .ok ev => return toExpr ev

open Lean Elab Term in
elab "many_independent_zero_retries_ev" : term => do
  match LowerTrace.emitRaw manyIndependentZeroRetriesSource.entry manyIndependentZeroRetriesTarget
      manyIndependentZeroRetriesSource [] with
  | .error msg => throwError "manyIndependentZeroRetries: {msg}"
  | .ok ev => return toExpr ev

open Lean Elab Term in
elab "nested_zero_join_inner_ev" : term => do
  match LowerTrace.emitRaw nestedZeroJoinInnerSource.entry nestedZeroJoinInnerTarget
      nestedZeroJoinInnerSource [] with
  | .error msg => throwError "nestedZeroJoinInner: {msg}"
  | .ok ev => return toExpr ev

open Lean Elab Term in
elab "dead_nested_18_ev" : term => do
  match LowerTrace.emitRaw deadNestedJpSource.entry deadNested18Target
      deadNestedJpSource [] with
  | .error msg => throwError "deadNested18: {msg}"
  | .ok ev => return toExpr ev

open Lean Elab Term in
elab "acyclic_dead_nested_ev" : term => do
  match LowerTrace.emitRaw acyclicDeadNestedSource.entry acyclicDeadNestedTarget
      acyclicDeadNestedSource [] with
  | .error msg => throwError "acyclicDeadNested: {msg}"
  | .ok ev => return toExpr ev

def mixedZeroRealSharedJoinEv : LowerEvidence := mixed_zero_real_shared_join_ev
def manyIndependentZeroRetriesEv : LowerEvidence := many_independent_zero_retries_ev
def nestedZeroJoinInnerEv : LowerEvidence := nested_zero_join_inner_ev
def deadNested18Ev : LowerEvidence := dead_nested_18_ev
def acyclicDeadNestedEv : LowerEvidence := acyclic_dead_nested_ev

theorem jumpValueChain_depth10_fast :
    (LowerTrace.emitRaw jumpValueChainSource.entry jumpValueChainTarget
      jumpValueChainSource []).isOk = false := by
  decide +kernel

theorem nestedZeroJoinChain_depth10_bounded :
    (LowerTrace.emitRaw nestedZeroJoinChainSource.entry nestedZeroJoinChainTarget
      nestedZeroJoinChainSource []).isOk = false ∧
    (match EStateM.run (LowerTrace.replay nestedZeroJoinChainSource nestedZeroJoinChainTarget 512
        (nestedZeroJoinChainCode 10) ⟨none, 0, 0⟩ [(0, .reg 0)] [] (.direct none) (some 0) none)
        { regFacts := LowerTrace.replayRegFacts nestedZeroJoinChainTarget } with
    | .error _ st => 10 < st.joinAttempts && st.joinAttempts < 64
    | .ok _ _ => false) = true := by
  decide +kernel

theorem deadNestedZeroJoinChain_depth10_bounded :
    (LowerTrace.emitRaw deadNestedZeroJoinChainSource.entry deadNestedZeroJoinChainTarget
      deadNestedZeroJoinChainSource []).isOk = false ∧
    (match EStateM.run (LowerTrace.replay deadNestedZeroJoinChainSource
        deadNestedZeroJoinChainTarget 512
        (.jp 99 [] (nestedZeroJoinChainCode 10) (.ret 0))
        ⟨none, 0, 0⟩ [(0, .reg 0)] [] (.direct none) (some 0) none)
        { regFacts := LowerTrace.replayRegFacts deadNestedZeroJoinChainTarget } with
    | .error _ st => 10 < st.joinAttempts && st.joinAttempts < 100
    | .ok _ _ => false) = true := by
  decide +kernel

theorem mixedZeroRealSharedJoin_emitRaw :
    LowerTrace.emitRaw mixedZeroRealSharedJoinSource.entry mixedZeroRealSharedJoinTarget
      mixedZeroRealSharedJoinSource [] = .ok mixedZeroRealSharedJoinEv := by
  kernel_refl_pruning

theorem mixedZeroRealSharedJoin_validated :
    validateLowerProgramABI mixedZeroRealSharedJoinSource [] mixedZeroRealSharedJoinTarget
      mixedZeroRealSharedJoinEv.lowerCert = true := by
  decide +kernel

theorem manyIndependentZeroRetries_emitRaw :
    LowerTrace.emitRaw manyIndependentZeroRetriesSource.entry manyIndependentZeroRetriesTarget
      manyIndependentZeroRetriesSource [] = .ok manyIndependentZeroRetriesEv := by
  kernel_refl_pruning

theorem manyIndependentZeroRetries_validated :
    validateLowerProgramABI manyIndependentZeroRetriesSource [] manyIndependentZeroRetriesTarget
      manyIndependentZeroRetriesEv.lowerCert = true := by
  decide +kernel

theorem manyIndependentZeroRetries_restores_budget :
    (match EStateM.run (LowerTrace.replay manyIndependentZeroRetriesSource
        manyIndependentZeroRetriesTarget 512 (manyIndependentZeroRetriesCode 18)
        ⟨none, 0, 0⟩ [(0, .reg 0)] [] (.direct none) (some 0) none)
        { regFacts := LowerTrace.replayRegFacts manyIndependentZeroRetriesTarget,
          zeroJoinRetriesLeft := 1 } with
    | .ok _ st => st.zeroJoinRetriesLeft == 1
    | .error _ _ => false) = true ∧
    (match EStateM.run (LowerTrace.replay manyIndependentZeroRetriesSource
        manyIndependentZeroRetriesTarget 512 (manyIndependentZeroRetriesCode 18)
        ⟨none, 0, 0⟩ [(0, .reg 0)] [] (.direct none) (some 0) none)
        { regFacts := LowerTrace.replayRegFacts manyIndependentZeroRetriesTarget,
          zeroJoinRetriesLeft := 0 } with
    | .error _ _ => true
    | .ok _ _ => false) = true := by
  decide +kernel

theorem singleCandidateZeroFail_preserves_budget :
    (match EStateM.run (LowerTrace.replay singleCandidateZeroFailSource
        singleCandidateZeroFailTarget 512 (.jp 10 [] .unreach (.jmp 10 []))
        ⟨none, 0, 0⟩ [(0, .reg 0)] [] (.direct none) (some 0) none)
        { regFacts := LowerTrace.replayRegFacts singleCandidateZeroFailTarget } with
    | .error _ st => st.zeroJoinRetriesLeft == 16
    | .ok _ _ => false) = true := by
  decide +kernel

theorem deadNested18_emitRaw :
    LowerTrace.emitRaw deadNestedJpSource.entry deadNested18Target
      deadNestedJpSource [] = .ok deadNested18Ev := by
  kernel_refl_pruning

theorem deadNested18_validated :
    validateLowerProgramABI deadNestedJpSource [] deadNested18Target
      deadNested18Ev.lowerCert = true := by
  decide +kernel

theorem acyclicDeadNested_emitRaw :
    LowerTrace.emitRaw acyclicDeadNestedSource.entry acyclicDeadNestedTarget
      acyclicDeadNestedSource [] = .ok acyclicDeadNestedEv := by
  kernel_refl_pruning

theorem acyclicDeadNested_validated :
    validateLowerProgramABI acyclicDeadNestedSource [] acyclicDeadNestedTarget
      acyclicDeadNestedEv.lowerCert = true ∧
    (match EStateM.run (LowerTrace.replay acyclicDeadNestedSource acyclicDeadNestedTarget 512
        (.jp 99 [1000] (acyclicDeadInnerCode 6) (.ret 0))
        ⟨none, 0, 0⟩ [(0, .reg 0)] [] (.direct none) (some 0) none)
        { regFacts := LowerTrace.replayRegFacts acyclicDeadNestedTarget } with
    | .ok _ st => st.joinAttempts < 40
    | .error _ _ => false) = true := by
  decide +kernel

theorem unusedJoinChain_depth10_bounded :
    (LowerTrace.emitRaw unusedJoinChainSource.entry unusedJoinChainTarget
      unusedJoinChainSource []).isOk = false ∧
    (match EStateM.run (LowerTrace.replay unusedJoinChainSource unusedJoinChainTarget 512
        (unusedJoinChainCode 10) ⟨none, 0, 0⟩ [(0, .reg 0)] [] (.direct none) (some 0) none)
        { regFacts := LowerTrace.replayRegFacts unusedJoinChainTarget } with
    | .error _ st => st.joinAttempts < 80
    | .ok _ _ => false) = true := by
  decide +kernel

theorem nestedZeroJoinInner_emitRaw :
    LowerTrace.emitRaw nestedZeroJoinInnerSource.entry nestedZeroJoinInnerTarget
      nestedZeroJoinInnerSource [] = .ok nestedZeroJoinInnerEv := by
  kernel_refl_pruning

theorem nestedZeroJoinInner_validated :
    validateLowerProgramABI nestedZeroJoinInnerSource [] nestedZeroJoinInnerTarget
      nestedZeroJoinInnerEv.lowerCert = true := by
  decide +kernel

theorem nestedZeroJoinInnerFail_pruned :
    (match EStateM.run (LowerTrace.replay nestedZeroJoinInnerFailSource
        nestedZeroJoinInnerFailTarget 512 nestedZeroJoinInnerFailCode
        ⟨none, 0, 0⟩ [(0, .reg 0)] [] (.direct none) (some 0) none)
        { regFacts := LowerTrace.replayRegFacts nestedZeroJoinInnerFailTarget } with
    | .error _ st => st.joinAttempts == 2
    | .ok _ _ => false) = true := by
  decide +kernel

end LeanSVM.Compiler.LowerTraceJoinPruningRegression

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerTraceJoinPruningRegression."

#print axioms LeanSVM.Compiler.LowerTraceJoinPruningRegression.deadArmBoolSlot_emitRaw
#print axioms LeanSVM.Compiler.LowerTraceJoinPruningRegression.deadArmBoolSlot_validated
#print axioms LeanSVM.Compiler.LowerTraceJoinPruningRegression.wideMixedBoolSlot_emitRaw
#print axioms LeanSVM.Compiler.LowerTraceJoinPruningRegression.wideMixedBoolSlot_validated
#print axioms LeanSVM.Compiler.LowerTraceJoinPruningRegression.foldedWideBool_emitRaw
#print axioms LeanSVM.Compiler.LowerTraceJoinPruningRegression.foldedWideBool_validated
#print axioms LeanSVM.Compiler.LowerTraceJoinPruningRegression.shadowSameJp_emitRaw
#print axioms LeanSVM.Compiler.LowerTraceJoinPruningRegression.shadowSameJp_validated
#print axioms LeanSVM.Compiler.LowerTraceJoinPruningRegression.tripleShadowSameJp_emitRaw
#print axioms LeanSVM.Compiler.LowerTraceJoinPruningRegression.tripleShadowSameJp_validated
#print axioms LeanSVM.Compiler.LowerTraceJoinPruningRegression.erasedUnitHelper_emitRaw
#print axioms LeanSVM.Compiler.LowerTraceJoinPruningRegression.erasedUnitHelper_validated
#print axioms LeanSVM.Compiler.LowerTraceJoinPruningRegression.jumpValueChain_depth10_fast
#print axioms LeanSVM.Compiler.LowerTraceJoinPruningRegression.nestedZeroJoinChain_depth10_bounded
#print axioms LeanSVM.Compiler.LowerTraceJoinPruningRegression.deadNestedZeroJoinChain_depth10_bounded
#print axioms LeanSVM.Compiler.LowerTraceJoinPruningRegression.mixedZeroRealSharedJoin_emitRaw
#print axioms LeanSVM.Compiler.LowerTraceJoinPruningRegression.mixedZeroRealSharedJoin_validated
#print axioms LeanSVM.Compiler.LowerTraceJoinPruningRegression.manyIndependentZeroRetries_emitRaw
#print axioms LeanSVM.Compiler.LowerTraceJoinPruningRegression.manyIndependentZeroRetries_validated
#print axioms LeanSVM.Compiler.LowerTraceJoinPruningRegression.manyIndependentZeroRetries_restores_budget
#print axioms LeanSVM.Compiler.LowerTraceJoinPruningRegression.singleCandidateZeroFail_preserves_budget
#print axioms LeanSVM.Compiler.LowerTraceJoinPruningRegression.deadNested18_emitRaw
#print axioms LeanSVM.Compiler.LowerTraceJoinPruningRegression.deadNested18_validated
#print axioms LeanSVM.Compiler.LowerTraceJoinPruningRegression.acyclicDeadNested_emitRaw
#print axioms LeanSVM.Compiler.LowerTraceJoinPruningRegression.acyclicDeadNested_validated
#print axioms LeanSVM.Compiler.LowerTraceJoinPruningRegression.unusedJoinChain_depth10_bounded
#print axioms LeanSVM.Compiler.LowerTraceJoinPruningRegression.nestedZeroJoinInner_emitRaw
#print axioms LeanSVM.Compiler.LowerTraceJoinPruningRegression.nestedZeroJoinInner_validated
#print axioms LeanSVM.Compiler.LowerTraceJoinPruningRegression.nestedZeroJoinInnerFail_pruned
#print axioms LeanSVM.Compiler.LowerTraceJoinPruningRegression.deadNestedJp_emitRaw
#print axioms LeanSVM.Compiler.LowerTraceJoinPruningRegression.deadNestedJp_validated
#print axioms LeanSVM.Compiler.LowerTraceJoinPruningRegression.inlineCalleeSameJp_emitRaw
#print axioms LeanSVM.Compiler.LowerTraceJoinPruningRegression.inlineCalleeSameJp_validated
#print axioms LeanSVM.Compiler.LowerTraceJoinPruningRegression.zeroFoldRollback_emitRaw
#print axioms LeanSVM.Compiler.LowerTraceJoinPruningRegression.zeroFoldRollback_validated
