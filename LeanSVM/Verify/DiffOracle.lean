/-
  LeanSVM.Verify.DiffOracle
  Deterministic, executable JSON/hex-vector differential oracle over:
  1. `LeanSVM.SBPF.RequisiteVerifier` + `LeanSVM.SBPF.V3Machine` (raw 8-byte sBPF bytecode
     verification, register/memory/CU deltas, `AccessViolation`/`ExceededMaxInstructions`/`Halted`).
  2. `LeanSVM.Runtime` + `LeanSVM.Verify.World` (`rentStateTransitionValid`, `cpiPrivilegesValid`
     privilege-escalation checks on serialized `CpiInvocation` memory, and `executeChainTxn`).
  Includes 32 kernel-checked self-test branch/error vectors (`decide +kernel`).
-/
import Lean.Data.Json
import LeanSVM.SBPF.V3Machine
import LeanSVM.Verify.World

set_option autoImplicit false

namespace LeanSVM.Verify.DiffOracle

open Lean
open LeanSVM LeanSVM.SBPF LeanSVM.SBPF.RawBytes LeanSVM.SBPF.V3Decode
open LeanSVM.SBPF.RequisiteVerifier LeanSVM.SBPF.V3Machine LeanSVM.Verify

/-! ### 1. Hex & Error-Tag Codecs -/

def hexNibble? (c : Char) : Option UInt8 :=
  if '0' ≤ c && c ≤ '9' then some (UInt8.ofNat (c.toNat - '0'.toNat))
  else if 'a' ≤ c && c ≤ 'f' then some (UInt8.ofNat (10 + c.toNat - 'a'.toNat))
  else if 'A' ≤ c && c ≤ 'F' then some (UInt8.ofNat (10 + c.toNat - 'A'.toNat))
  else none

def hexToByteArray? (s : String) : Option ByteArray :=
  let cs := s.toList.filter (fun c => !c.isWhitespace)
  if cs.length % 2 != 0 then none
  else
    let rec go : List Char → ByteArray → Option ByteArray
      | [], acc => some acc
      | a :: b :: rest, acc =>
        match hexNibble? a, hexNibble? b with
        | some hi, some lo => go rest (acc.push ((hi <<< 4) ||| lo))
        | _, _ => none
      | _, _ => none
    go cs ByteArray.empty

def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n) else Char.ofNat ('a'.toNat + (n - 10))

def byteArrayToHex (ba : ByteArray) : String :=
  Id.run do
    let mut chars : List Char := []
    for i in List.range ba.size do
      let b := ba[i]!.toNat
      chars := chars ++ [hexDigit (b / 16), hexDigit (b % 16)]
    return String.ofList chars

def pubkeyOfNatSeed (n : Nat) : Pubkey :=
  ⟨UInt64.ofNat n, UInt64.ofNat (n * 3 + 1), UInt64.ofNat (n * 7 + 2), UInt64.ofNat (n * 11 + 3)⟩

def verifyErrTag : VerifyError → String
  | .emptyProgram => "EmptyProgram"
  | .unalignedProgramLength _ => "UnalignedProgramLength"
  | .truncatedInstruction _ => "TruncatedInstruction"
  | .truncatedLddw _ => "TruncatedLddw"
  | .invalidLddwSecondSlot _ => "InvalidLddwSecondSlot"
  | .unknownOpcode _ _ => "UnknownOpcode"
  | .invalidEndianSize _ _ => "InvalidEndianSize"
  | .invalidRegister _ _ => "InvalidRegister"
  | .cannotWriteR10 _ => "CannotWriteR10"
  | .divisionByZero _ => "DivisionByZero"
  | .invalidShiftImmediate _ _ => "InvalidShiftImmediate"
  | .jumpOutOfBounds _ _ => "JumpOutOfBounds"
  | .jumpToMiddleOfLddw _ _ => "JumpToMiddleOfLddw"
  | .cannotFallOffEnd => "CannotFallOffEnd"

def accessDirTag : AccessDir → String
  | .load => "load"
  | .store => "store"

def faultTag : V3Fault → String
  | .accessViolation dir addr sz => s!"AccessViolation({accessDirTag dir},{addr.toNat},{sz})"
  | .exceededMaxInstructions => "ExceededMaxInstructions"
  | .computationalBudgetExceeded => "ComputationalBudgetExceeded"
  | .divideByZero => "DivideByZero" | .callDepthExceeded => "CallDepthExceeded"
  | .callOutsideTextSegment va => s!"CallOutsideTextSegment({va.toNat})"
  | .invalidJumpTarget => "InvalidJumpTarget"
  | .unknownSyscall sym => s!"UnknownSyscall({sym})"
  | .decodeError err => s!"DecodeError({verifyErrTag err})"

def statusTag : V3Status → String
  | .running => "running"
  | .halted => "halted"
  | .fault f => s!"fault:{faultTag f}"

/-! ### 2. sBPF V3 + RequisiteVerifier Differential Oracle -/

abbrev MemFn := UInt64 → UInt8

structure SbpfReq where
  (bytes : ByteArray) (rodata : ByteArray := ByteArray.empty)
  (roBase : UInt64 := 0x8) (textBase : UInt64 := 0)
  (cuBudget : Nat := 200) (maxSteps? : Option Nat := none) (initRegs : List (Nat × UInt64) := [(10, 0x2000)])
  (watchRegs : List Nat := [0]) (watchAddrs : List UInt64 := []) (runOnVerify : Bool := true)

structure SbpfRes where
  (verifyTag vmTag : String) (pc cuUsed : Nat) (r0 : UInt64)
  (regs : List (Nat × UInt64)) (memWords : List (UInt64 × UInt64)) (logs : List String)
  deriving Repr, BEq

def writeRoMemGo (ro : ByteArray) (base : UInt64) (idx : Nat) (m : MemFn) : MemFn :=
  if h : idx < ro.size then
    let b := ro[idx]
    let p := base + UInt64.ofNat idx
    writeRoMemGo ro base (idx + 1) (fun a => if a == p then b else m a)
  else m
  termination_by ro.size - idx

def writeRoMem (mem : MemFn) (base : UInt64) (ro : ByteArray) : MemFn :=
  writeRoMemGo ro base 0 mem

def evalSbpf (req : SbpfReq) : SbpfRes :=
  let vTag := match verifyProgram req.bytes with
    | .ok () => "ok"
    | .error e => s!"err:{verifyErrTag e}"
  if vTag != "ok" && !req.runOnVerify then
    { verifyTag := vTag, vmTag := "skipped", pc := 0, cuUsed := 0, r0 := 0, regs := [], memWords := [], logs := [] }
  else
    let roLen := if req.rodata.size == 0 then 64 else req.rodata.size
    let regions := defaultRegions req.roBase roLen 0x1000 0x2000 0x300000000 4096 0x400000000 4096
    let regFn : Reg → UInt64 := fun r =>
      match req.initRegs.find? (fun p => p.1 == r.idx.toNat) with
      | some (_, v) => v
      | none => if r == .r10 then 0x2000 else 0
    let vs0 : V3MachineState :=
      { pc := 0, cuRemaining := req.cuBudget, regs := regFn, mem := writeRoMem (fun _ => 0) req.roBase req.rodata
        host := {}, frames := [], rodataBase := req.roBase, textBase := req.textBase,
        regions := regions, status := .running }
    let maxSteps := req.maxSteps?.getD (req.cuBudget + 1)
    let vsEnd := v3MachineRun req.bytes maxSteps vs0
    let cuUsed := if req.cuBudget ≥ vsEnd.cuRemaining then req.cuBudget - vsEnd.cuRemaining else 0
    { verifyTag := vTag, vmTag := statusTag vsEnd.status, pc := vsEnd.pc, cuUsed := cuUsed, r0 := vsEnd.regs .r0
      regs := req.watchRegs.map (fun i => (i, vsEnd.regs ⟨UInt8.ofNat i⟩))
      memWords := req.watchAddrs.map (fun a => (a, memReadU64 vsEnd.mem a)), logs := vsEnd.host.logs }

/-! ### 3. Runtime / World Differential Oracle (Rent, CPI Privileges, Atomic Txn) -/

structure RentReq where
  (lamportsPerByteYear : UInt64 := 3480) (preLamports : UInt64) (preDataLen : Nat) (preOwnerSeed : Nat := 1)
  (postLamports : UInt64) (postDataLen : Nat) (postOwnerSeed : Nat := 1)
structure PrivSlotSpec where
  (keySeed : Nat) (isSigner isWritable : Bool) (isExecutable : Bool := false)
structure PrivReq where
  (callerProgSeed : Nat := 99) (calleeProgSeed : Nat := 77)
  (callerSlots : List PrivSlotSpec) (calleeMetas : List (Nat × Bool × Bool))
inductive TxnAction where | noop | fail | creditSlot0 (delta : UInt64)
structure TxnReq where
  (acct0Seed : Nat := 10) (acct0Lam : UInt64) (acct0Writable acct0Signer : Bool) (action : TxnAction)
inductive OracleReq where
  | sbpf (r : SbpfReq) | rent (r : RentReq) | priv (r : PrivReq) | txn (r : TxnReq)
structure OracleRes where
  (kind : String) (ok : Bool) (verdict : String) (sbpf? : Option SbpfRes := none) (numVal : Nat := 0)
  deriving Repr, BEq

def writePubkeyMemGo (pk : Pubkey) (p : Ptr) (rem : Nat) (m : MemFn) : MemFn :=
  match rem with
  | 0 => m
  | r' + 1 =>
    let i := 31 - r'
    let b := pubkeyByte pk i
    let q := p + UInt64.ofNat i
    writePubkeyMemGo pk p r' (fun a => if a == q then b else m a)

def writePubkeyMem (mem : MemFn) (p : Ptr) (pk : Pubkey) : MemFn :=
  writePubkeyMemGo pk p 32 mem

def evalRent (r : RentReq) : OracleRes :=
  let sys : RentSysvar := { lamportsPerByteYear := r.lamportsPerByteYear }
  let pre : ChainAcct :=
    { key := pubkeyOfNatSeed 1, owner := pubkeyOfNatSeed r.preOwnerSeed
      lamports := r.preLamports, data := ByteArray.mk (Array.replicate r.preDataLen 0) }
  let post : ChainAcct :=
    { key := pubkeyOfNatSeed 1, owner := pubkeyOfNatSeed r.postOwnerSeed
      lamports := r.postLamports, data := ByteArray.mk (Array.replicate r.postDataLen 0) }
  let minBal := rentExemptMinBalance sys r.postDataLen
  let valid := rentStateTransitionValid sys pre post
  { kind := "rent", ok := valid, verdict := if valid then "ok" else "err:InsufficientFundsForRent", numVal := minBal }

def buildPrivInv (r : PrivReq) : MemFn × CpiInvocation :=
  Id.run do
    let mut mem : MemFn := fun _ => 0
    let progPtr : Ptr := 0x10000
    mem := writePubkeyMem mem progPtr (pubkeyOfNatSeed r.calleeProgSeed)
    let mut infos : List CpiAccountInfo := []
    let mut privList : List (Ptr × Bool × Bool) := []
    let mut idx := 0
    for sl in r.callerSlots do
      let kp : Ptr := 0x20000 + UInt64.ofNat (idx * 256)
      let op : Ptr := kp + 32
      let lp : Ptr := kp + 64
      let dp : Ptr := kp + 80
      let ip : Ptr := kp + 200
      mem := writePubkeyMem mem kp (pubkeyOfNatSeed sl.keySeed)
      let info : CpiAccountInfo :=
        { infoPtr := ip, keyPtr := kp, lamportsPtr := lp, dataLen := 0,
          dataPtr := dp, ownerPtr := op, isSigner := sl.isSigner, isWritable := sl.isWritable }
      infos := infos ++ [info]
      privList := privList ++ [(lp, sl.isSigner, sl.isWritable)]
      idx := idx + 1
    let metasPtr : Ptr := 0x40000
    let mut mIdx := 0
    for (kSeed, isSig, isWrt) in r.calleeMetas do
      let mkp : Ptr := 0x50000 + UInt64.ofNat (mIdx * 64)
      let mp : Ptr := metasPtr + UInt64.ofNat (mIdx * 16)
      mem := writePubkeyMem mem mkp (pubkeyOfNatSeed kSeed)
      mem := memWriteU64 mem mp mkp
      mem := fun a =>
        if a == mp + 8 then (if isWrt then 1 else 0)
        else if a == mp + 9 then (if isSig then 1 else 0)
        else mem a
      mIdx := mIdx + 1
    let privFn : UInt64 → Option (Bool × Bool) := fun lp =>
      (privList.find? (fun p => p.1 == lp)).map (fun p => (p.2.1, p.2.2))
    let inv : CpiInvocation :=
      { progKeyPtr := progPtr, metasPtr := metasPtr, metasLen := UInt64.ofNat r.calleeMetas.length
        dataPtr := 0, dataLen := 0, infos := infos, seedsPtr := 0, seedsLen := 0
        callerProgramId := pubkeyToBytes (pubkeyOfNatSeed r.callerProgSeed), txDataAllocated := 0
        callerSlotPrivileges := privFn, callerSlots := [] }
    return (mem, inv)

def evalPriv (r : PrivReq) : OracleRes :=
  let (mem, inv) := buildPrivInv r
  let ok := cpiPrivilegesValid mem inv
  { kind := "priv", ok := ok, verdict := if ok then "ok" else "err:PrivilegeEscalation" }

def txnProgram (act : TxnAction) : Ptr → SolanaM Unit := fun base s =>
  match act with
  | .noop => .ok () s
  | .fail => .err Err.invalidArgument s
  | .creditSlot0 delta =>
    let lamPtr := base + 8 + ABI.accLamportsOffset
    .ok () (s.writeU64 lamPtr (s.readU64 lamPtr + delta))

def evalTxn (r : TxnReq) : OracleRes :=
  let k := pubkeyOfNatSeed r.acct0Seed
  let acct : ChainAcct := { key := k, owner := pubkeyOfNatSeed 99, lamports := r.acct0Lam, data := ByteArray.empty }
  let c0 : Chain := { accts := fun pk => if pk == k then some acct else none
                      keysConsistent := fun pk a h => by
                        by_cases he : (pk == k) = true
                        · simp only [he, ↓reduceIte, Option.some.injEq] at h
                          subst h
                          exact (beq_iff_eq.mp he).symm
                        · simp only [he, Bool.false_eq_true, ↓reduceIte] at h
                          cases h }
  let metas : List TxAccMeta := [{ key := k, isWritable := r.acct0Writable }]
  let signers := if r.acct0Signer then [k] else []
  let prog := pubkeyOfNatSeed 99
  let entry := txnProgram r.action
  let sPre := serializeTx c0 metas signers ByteArray.empty prog
  let committed : Bool := match entry ACC_MEM_LO sPre with | SvmStep.ok _ _ => true | SvmStep.err _ _ => false
  let c1 := executeChainTxn c0 prog entry metas signers ByteArray.empty
  let postLam := (c1.acctOrEmpty k).lamports.toNat
  { kind := "txn", ok := committed, verdict := if committed then "committed" else "reverted", numVal := postLam }

def evalOracle : OracleReq → OracleRes
  | .sbpf r =>
    let sr := evalSbpf r
    { kind := "sbpf", ok := (sr.verifyTag == "ok" && sr.vmTag == "halted"),
      verdict := s!"{sr.verifyTag}/{sr.vmTag}", sbpf? := some sr, numVal := sr.r0.toNat }
  | .rent r => evalRent r
  | .priv r => evalPriv r
  | .txn r => evalTxn r

/-! ### 4. JSON / JSONL Serialization & Parsing -/

def parseSbpfJson (j : Json) : Except String SbpfReq := do
  let bytesHex ← j.getObjValAs? String "bytesHex"
  let some bytes := hexToByteArray? bytesHex | throw "invalid bytesHex"
  let roHex := (j.getObjValAs? String "rodataHex").toOption.getD ""
  let some rodata := hexToByteArray? roHex | throw "invalid rodataHex"
  let cuBudget := (j.getObjValAs? Nat "cuBudget").toOption.getD 200
  let maxSteps? := (j.getObjValAs? Nat "maxSteps").toOption
  let roBase := UInt64.ofNat ((j.getObjValAs? Nat "roBase").toOption.getD 8)
  let textBase := UInt64.ofNat ((j.getObjValAs? Nat "textBase").toOption.getD 0)
  let runOnVerify := (j.getObjValAs? Bool "runOnVerifyErr").toOption.getD true
  let initRegs : List (Nat × UInt64) :=
    match j.getObjVal? "initRegs" with
    | .ok (.arr xs) => xs.toList.filterMap fun item =>
      match item.getObjValAs? Nat "reg", item.getObjValAs? Nat "val" with
      | .ok r, .ok v => some (r, UInt64.ofNat v)
      | _, _ => none
    | _ => [(10, 0x2000)]
  let watchRegs := (j.getObjValAs? (List Nat) "watchRegs").toOption.getD [0]
  let watchAddrs := ((j.getObjValAs? (List Nat) "watchAddrs").toOption.getD []).map UInt64.ofNat
  return { bytes, rodata, roBase, textBase, cuBudget, maxSteps?, initRegs, watchRegs, watchAddrs, runOnVerify }

def parseOracleJson (j : Json) : Except String OracleReq := do
  let kind := (j.getObjValAs? String "kind").toOption.getD "sbpf"
  match kind with
  | "sbpf" => return .sbpf (← parseSbpfJson j)
  | "rent" =>
    return .rent {
      lamportsPerByteYear := UInt64.ofNat ((j.getObjValAs? Nat "lamportsPerByteYear").toOption.getD 3480)
      preLamports := UInt64.ofNat (← j.getObjValAs? Nat "preLamports")
      preDataLen := ← j.getObjValAs? Nat "preDataLen"
      preOwnerSeed := (j.getObjValAs? Nat "preOwnerSeed").toOption.getD 1
      postLamports := UInt64.ofNat (← j.getObjValAs? Nat "postLamports")
      postDataLen := ← j.getObjValAs? Nat "postDataLen"
      postOwnerSeed := (j.getObjValAs? Nat "postOwnerSeed").toOption.getD 1 }
  | "priv" =>
    let slotsArr ← match j.getObjVal? "callerSlots" with | .ok (.arr a) => pure a.toList | _ => throw "callerSlots"
    let metasArr ← match j.getObjVal? "calleeMetas" with | .ok (.arr a) => pure a.toList | _ => throw "calleeMetas"
    let callerSlots ← slotsArr.mapM fun x => do
      pure { keySeed := ← x.getObjValAs? Nat "keySeed",
             isSigner := ← x.getObjValAs? Bool "isSigner",
             isWritable := ← x.getObjValAs? Bool "isWritable" : PrivSlotSpec }
    let calleeMetas ← metasArr.mapM fun x => do
      pure (← x.getObjValAs? Nat "keySeed", ← x.getObjValAs? Bool "isSigner", ← x.getObjValAs? Bool "isWritable")
    return .priv { callerSlots, calleeMetas }
  | "txn" =>
    let actStr := (j.getObjValAs? String "action").toOption.getD "noop"
    let delta := UInt64.ofNat ((j.getObjValAs? Nat "delta").toOption.getD 10)
    let act := if actStr == "fail" then TxnAction.fail else if actStr == "credit" then .creditSlot0 delta else .noop
    return .txn {
      acct0Lam := UInt64.ofNat (← j.getObjValAs? Nat "lamports")
      acct0Writable := (j.getObjValAs? Bool "isWritable").toOption.getD true
      acct0Signer := (j.getObjValAs? Bool "isSigner").toOption.getD true
      action := act }
  | other => throw s!"unknown oracle kind: {other}"

def resToJson (res : OracleRes) : Json :=
  let base : List (String × Json) :=
    [("kind", Json.str res.kind), ("ok", Json.bool res.ok), ("verdict", Json.str res.verdict),
     ("numVal", Json.num res.numVal)]
  match res.sbpf? with
  | none => Json.mkObj base
  | some s =>
    Json.mkObj (base ++ [
      ("verify", Json.str s.verifyTag), ("status", Json.str s.vmTag), ("pc", Json.num s.pc),
      ("cuUsed", Json.num s.cuUsed), ("r0", Json.num s.r0.toNat),
      ("regs", Json.arr (s.regs.map (fun p =>
        Json.mkObj [("reg", Json.num p.1), ("val", Json.num p.2.toNat)])).toArray),
      ("memWords", Json.arr (s.memWords.map (fun p =>
        Json.mkObj [("addr", Json.num p.1.toNat), ("val", Json.num p.2.toNat)])).toArray),
      ("logs", Json.arr (s.logs.map Json.str).toArray) ])

def runOracleJsonLine (line : String) : String :=
  match Json.parse line >>= parseOracleJson with
  | .error e => Json.compress (Json.mkObj [("ok", Json.bool false), ("error", Json.str e)])
  | .ok req => Json.compress (resToJson (evalOracle req))

/-! ### 5. Kernel-Checked Self-Test Suite (32 Concrete Branch/Error Vectors) -/

private def sbpfExit : ByteArray := rawWordBytes 0x95 0 0 0 0
private def w (o d s : UInt8) (off : Int16) (imm : UInt32) : ByteArray := rawWordBytes o d s off imm

private def sbpfExact (v vm : String) (pc cu r0 : Nat) (r : OracleRes) : Bool :=
  match r.sbpf? with
  | none => false
  | some s =>
    r.kind == "sbpf" && r.ok == (v == "ok" && vm == "halted") && r.verdict == s!"{v}/{vm}" &&
      r.numVal == r0 && s.verifyTag == v && s.vmTag == vm && s.pc == pc && s.cuUsed == cu && s.r0.toNat == r0

private def worldExact (k : String) (ok : Bool) (v : String) (n : Nat) (r : OracleRes) : Bool :=
  r.kind == k && r.ok == ok && r.verdict == v && r.numVal == n && r.sbpf?.isNone

private def verr (nm : String) (b : ByteArray) (tag : String) : String × OracleReq × (OracleRes → Bool) :=
  (nm, .sbpf { bytes := b, runOnVerify := false }, sbpfExact s!"err:{tag}" "skipped" 0 0 0)

def selfTestVectors : List (String × OracleReq × (OracleRes → Bool)) := [
  ("s1_alu64_exit", .sbpf { bytes := w (alu64ImmOpc .mov) 0 0 0 42 ++ sbpfExit }, sbpfExact "ok" "halted" 1 2 42),
  ("s2_alu32_zext", .sbpf { bytes := (w (alu64ImmOpc .mov) 1 0 0 (-1 : Int32).toUInt32 ++
    w (alu32ImmOpc .and) 1 0 0 (-1 : Int32).toUInt32 ++ w (alu64RegOpc .mov) 0 1 0 0 ++ sbpfExit) },
    sbpfExact "ok" "halted" 3 4 0xffffffff),
  ("s3_lddw_imm64", .sbpf { bytes := pushRawInsn (w 0x18 0 0 0 0x55667788) 0 0 0 0 0x11223344 ++ sbpfExit },
    sbpfExact "ok" "halted" 2 2 0x1122334455667788),
  ("s4_jmp32_taken", .sbpf { bytes := (w (alu64ImmOpc .mov) 1 0 0 (-5 : Int32).toUInt32 ++
    w (jmp32ImmOpc .slt) 1 0 2 0 ++ w (alu64ImmOpc .mov) 0 0 0 99 ++ sbpfExit ++
    w (alu64ImmOpc .mov) 0 0 0 7 ++ sbpfExit) }, sbpfExact "ok" "halted" 5 4 7),
  ("s5_jmp32_fallthrough", .sbpf { bytes := (w (alu64ImmOpc .mov) 1 0 0 5 ++
    w (jmp32ImmOpc .lt) 1 0 1 5 ++ w (alu64ImmOpc .mov) 0 0 0 11 ++
    w (alu64ImmOpc .add) 0 0 0 1 ++ sbpfExit) }, sbpfExact "ok" "halted" 4 5 12),
  ("s6_endian_be32_le16", .sbpf { bytes := (w (alu64ImmOpc .mov) 1 0 0 0x12345678 ++
    w beOpc 1 0 0 32 ++ w leOpc 1 0 0 16 ++ w (alu64RegOpc .mov) 0 1 0 0 ++ sbpfExit) },
    sbpfExact "ok" "halted" 4 5 0x3412),
  ("s7_neg32_zext", .sbpf { bytes := (pushRawInsn (w 0x18 1 0 0 9) 0 0 0 0 1 ++
    w neg32Opc 1 0 0 0 ++ w (alu64RegOpc .mov) 0 1 0 0 ++ sbpfExit) },
    sbpfExact "ok" "halted" 4 4 0xfffffff7),
  ("s8_call_reg_ret", .sbpf { bytes := (w (alu64ImmOpc .mov) 3 0 0 24 ++ w callRegOpc 3 0 0 0 ++ sbpfExit ++
    w (alu64ImmOpc .mov) 0 0 0 55 ++ sbpfExit) }, sbpfExact "ok" "halted" 2 5 55),
  ("s9_stack_stx_ldx", .sbpf { bytes := (w (alu64ImmOpc .mov) 1 0 0 0x1234 ++ w (stxOpc .b8) 10 1 (-8) 0 ++
    w (ldxOpc .b8) 0 10 (-8) 0 ++ sbpfExit) }, sbpfExact "ok" "halted" 3 4 0x1234),
  verr "v1_empty" ByteArray.empty "EmptyProgram",
  verr "v2_unaligned" (ByteArray.mk #[1, 2, 3]) "UnalignedProgramLength",
  verr "v3_invalid_reg" (w (alu64RegOpc .add) 1 11 0 0 ++ sbpfExit) "InvalidRegister",
  verr "v4_write_r10_alu" (w (alu64ImmOpc .mov) 10 0 0 5 ++ sbpfExit) "CannotWriteR10",
  verr "v5_write_r10_exit" (w 0x95 10 0 0 0) "CannotWriteR10",
  verr "v6_div_zero_static" (w (alu64ImmOpc .div) 1 0 0 0 ++ sbpfExit) "DivisionByZero",
  verr "v7_shift_oob" (w (alu32ImmOpc .lsh) 1 0 0 32 ++ sbpfExit) "InvalidShiftImmediate",
  verr "v8_jump_oob" (w 0x05 0 0 4 0 ++ sbpfExit) "JumpOutOfBounds",
  verr "v9_jump_mid_lddw" (pushRawInsn (w 0x18 1 0 0 1) 0 0 0 0 2 ++ w (jmp32ImmOpc .eq) 1 0 (-2) 0 ++ sbpfExit)
    "JumpToMiddleOfLddw",
  verr "v10_trunc_lddw" (w 0x18 1 0 0 42) "TruncatedLddw",
  verr "v11_bad_lddw2" (pushRawInsn (w 0x18 1 0 0 42) 0x95 0 0 0 0 ++ sbpfExit) "InvalidLddwSecondSlot",
  verr "v12_unknown_opc_falloff" (w 0xFF 0 0 0 0 ++ sbpfExit) "UnknownOpcode",
  verr "v13_falloff" (w (alu64ImmOpc .mov) 0 0 0 1) "CannotFallOffEnd",
  ("f1_ro_store_fault", .sbpf { bytes := w (stImmOpc .b8) 1 0 0 7 ++ sbpfExit, initRegs := [(1, 8), (10, 0x2000)] },
    sbpfExact "ok" "fault:AccessViolation(store,8,8)" 0 1 0),
  ("f2_oob_load_fault", .sbpf { bytes := w (ldxOpc .b4) 0 1 0 0 ++ sbpfExit, initRegs := [(1, 0), (10, 0x2000)] },
    sbpfExact "ok" "fault:AccessViolation(load,0,4)" 0 1 0),
  ("f3_cu_exhausted", .sbpf {
      cuBudget := 2, bytes := w (alu64ImmOpc .mov) 0 0 0 1 ++ w (alu64ImmOpc .add) 0 0 0 2 ++ sbpfExit },
    sbpfExact "ok" "fault:ExceededMaxInstructions" 2 2 3),
  ("r1_rent_transitions", .rent { preLamports := 500000, preDataLen := 0, postLamports := 400000, postDataLen := 0 },
    worldExact "rent" false "err:InsufficientFundsForRent" 890880),
  ("r2_rent_exempt_ok", .rent { preLamports := 500000, preDataLen := 0, postLamports := 890880, postDataLen := 0 },
    worldExact "rent" true "ok" 890880),
  ("r3_priv_escalation",
    .priv { callerSlots := [{ keySeed := 1, isSigner := true, isWritable := false }],
            calleeMetas := [(1, true, true)] }, worldExact "priv" false "err:PrivilegeEscalation" 0),
  ("r4_priv_valid",
    .priv { callerSlots := [{ keySeed := 1, isSigner := true, isWritable := true }], calleeMetas := [(1, true, true)] },
    worldExact "priv" true "ok" 0),
  ("r5_txn_commit_revert",
    .txn { acct0Lam := 100, acct0Writable := true, acct0Signer := false, action := .creditSlot0 25 },
    worldExact "txn" true "committed" 125),
  ("r6_txn_fail_reverts", .txn { acct0Lam := 100, acct0Writable := true, acct0Signer := false, action := .fail },
    worldExact "txn" false "reverted" 100),
  ("r7_txn_readonly_no_write",
    .txn { acct0Lam := 100, acct0Writable := false, acct0Signer := false, action := .creditSlot0 25 },
    worldExact "txn" true "committed" 100) ]

def oracleSelfTestB : Bool :=
  selfTestVectors.all (fun p => p.2.2 (evalOracle p.2.1))

def runSelfTestReport : Bool × List (String × Bool) :=
  let results := selfTestVectors.map (fun p => (p.1, p.2.2 (evalOracle p.2.1)))
  (results.all (·.2), results)

theorem oracle_self_test_count : selfTestVectors.length ≥ 32 := by decide +kernel
theorem oracle_self_test_decide : oracleSelfTestB = true := by decide +kernel
theorem oracle_default_maxSteps_triggers_cu_exhaustion :
    (match parseSbpfJson (Json.mkObj [
        ("bytesHex", Json.str "b70000000100000007000000020000009500000000000000"),
        ("cuBudget", Json.num 2)]) with
      | .ok r => sbpfExact "ok" "fault:ExceededMaxInstructions" 2 2 3 (evalOracle (.sbpf r))
      | .error _ => false) = true := by decide +kernel

end LeanSVM.Verify.DiffOracle

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM
  (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.DiffOracle.")
