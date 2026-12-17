/- LeanSVM.Verify.AgaveRefinementPilot: Tier-2 mechanized refinement pilot (`AgaveLLBC ⊑ LeanSVM`) for
   Agave `verify_rent_state`, `translate_accounts` privilege guard, and `solana-sbpf` `Interpreter::step` subset. -/
import LeanSVM.SBPF.V3Machine
import LeanSVM.Verify.World

set_option autoImplicit false

namespace LeanSVM.Verify.AgaveRefinementPilot

open LeanSVM LeanSVM.SBPF LeanSVM.SBPF.RawDecoder LeanSVM.SBPF.V3Decode LeanSVM.SBPF.V3Machine
open LeanSVM.Verify LeanSVM.Compiler.Proofs

/-! ### 1. Agave `verify_rent_state` LLBC Core ⊑ `rentStateTransitionValid` -/

inductive RentErr where | insufficientFundsForRent deriving DecidableEq, Repr

inductive RentStateLlbc where | uninitialized | rentExempt | rentPaying (size lamports : Nat) deriving DecidableEq, Repr

def RentStateLlbc.fromAccount (minBal : Nat → Nat) (a : ChainAcct) : RentStateLlbc :=
  if a.lamports == 0 then .uninitialized
  else if minBal a.data.size ≤ a.lamports.toNat then .rentExempt
  else .rentPaying a.data.size a.lamports.toNat

def RentStateLlbc.transitionAllowedFrom (pre post : RentStateLlbc) (preOwner postOwner : Pubkey) :
    Except RentErr Unit :=
  match post with
  | .uninitialized | .rentExempt => .ok ()
  | .rentPaying postSz postLam =>
    match pre with
    | .uninitialized | .rentExempt => .error .insufficientFundsForRent
    | .rentPaying preSz preLam =>
      if postSz > preSz || postOwner != preOwner || postLam < preLam then .error .insufficientFundsForRent else .ok ()

def agaveVerifyRentState (r : RentSysvar) (pre post : ChainAcct) : Except RentErr Unit :=
  RentStateLlbc.transitionAllowedFrom (RentStateLlbc.fromAccount (rentExemptMinBalance r) pre)
    (RentStateLlbc.fromAccount (rentExemptMinBalance r) post) pre.owner post.owner

private theorem rentExemptMinBalance_mono (r : RentSysvar) {a b : Nat} (h : a ≤ b) :
    rentExemptMinBalance r a ≤ rentExemptMinBalance r b := by
  unfold rentExemptMinBalance
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.add_le_add_left h 128))

private theorem rent_bool_equiv :
    ∀ (post0 postEx pre0 preEx szOk ownOk lamOk : Bool),
      (preEx = true → szOk = true → lamOk = true → postEx = true) →
      (if post0 then true else if postEx then true else if pre0 then false else if preEx then false
       else !(!szOk || !ownOk || !lamOk)) =
        (post0 || postEx || (!pre0 && szOk && ownOk && lamOk)) := by
  decide +kernel

private theorem transitionFromAccount_isOk (r : RentSysvar) (pre post : ChainAcct) :
    (agaveVerifyRentState r pre post).isOk =
      (if post.lamports == 0 then true
       else if decide (rentExemptMinBalance r post.data.size ≤ post.lamports.toNat) then true
       else if pre.lamports == 0 then false
       else if decide (rentExemptMinBalance r pre.data.size ≤ pre.lamports.toNat) then false
       else !(decide (post.data.size > pre.data.size) || post.owner != pre.owner ||
              decide (post.lamports.toNat < pre.lamports.toNat))) := by
  unfold agaveVerifyRentState RentStateLlbc.fromAccount RentStateLlbc.transitionAllowedFrom
  by_cases h1 : (post.lamports == 0) = true
  · simp [h1, Except.isOk, Except.toBool]
  · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : rentExemptMinBalance r post.data.size ≤ post.lamports.toNat
    · simp [h2, Except.isOk, Except.toBool]
    · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : (pre.lamports == 0) = true
      · simp [h3, Except.isOk, Except.toBool]
      · simp only [Bool.eq_false_iff.mpr h3, Bool.false_eq_true, ↓reduceIte]
        by_cases h4 : rentExemptMinBalance r pre.data.size ≤ pre.lamports.toNat
        · simp [h4, Except.isOk, Except.toBool]
        · simp only [h4, decide_false, Bool.false_eq_true, ↓reduceIte]
          cases (decide (post.data.size > pre.data.size) || post.owner != pre.owner ||
              decide (post.lamports.toNat < pre.lamports.toNat)) with | false => rfl | true => rfl

theorem agave_verify_rent_state_refines (r : RentSysvar) (pre post : ChainAcct) :
    (agaveVerifyRentState r pre post).isOk = rentStateTransitionValid r pre post := by
  rw [transitionFromAccount_isOk]
  unfold rentStateTransitionValid
  have hMono : decide (rentExemptMinBalance r pre.data.size ≤ pre.lamports.toNat) = true →
      decide (post.data.size ≤ pre.data.size) = true → decide (pre.lamports ≤ post.lamports) = true →
      decide (rentExemptMinBalance r post.data.size ≤ post.lamports.toNat) = true := fun h1 h2 h3 =>
    decide_eq_true (Nat.le_trans (rentExemptMinBalance_mono r (of_decide_eq_true h2))
      (Nat.le_trans (of_decide_eq_true h1) (UInt64.le_iff_toNat_le.mp (of_decide_eq_true h3))))
  have hPreGt : (decide (pre.lamports > 0) : Bool) = !(pre.lamports == 0) := by
    cases h0 : (pre.lamports == 0) with
    | true => simp [beq_iff_eq.mp h0]
    | false =>
      have hNe : pre.lamports ≠ 0 := fun h => by simp [h] at h0
      have hNz : pre.lamports.toNat ≠ 0 := fun hn => hNe (UInt64.toNat_inj.mp hn)
      simp [UInt64.lt_iff_toNat_lt, Nat.pos_of_ne_zero hNz]
  have hSzNot : decide (post.data.size > pre.data.size) = !decide (post.data.size ≤ pre.data.size) := by
    cases h : decide (post.data.size ≤ pre.data.size)
    · simp [show post.data.size > pre.data.size by exact Nat.lt_of_not_le (decide_eq_false_iff_not.mp h)]
    · simp [show ¬(post.data.size > pre.data.size) by exact Nat.not_lt_of_le (of_decide_eq_true h)]
  have hLamNot : decide (post.lamports.toNat < pre.lamports.toNat) = !decide (pre.lamports ≤ post.lamports) := by
    cases h : decide (pre.lamports ≤ post.lamports)
    · have hN : ¬pre.lamports.toNat ≤ post.lamports.toNat :=
        fun hL => decide_eq_false_iff_not.mp h (UInt64.le_iff_toNat_le.mpr hL)
      simp [show post.lamports.toNat < pre.lamports.toNat by omega]
    · have := UInt64.le_iff_toNat_le.mp (of_decide_eq_true h)
      simp [show ¬(post.lamports.toNat < pre.lamports.toNat) by omega]
  simp only [hSzNot, show (post.owner != pre.owner) = !(post.owner == pre.owner) from rfl, hLamNot, hPreGt,
    show (decide (post.lamports ≥ pre.lamports) : Bool) = decide (pre.lamports ≤ post.lamports) from rfl]
  exact rent_bool_equiv _ _ _ _ _ _ _ hMono

/-! ### 2. Agave `translate_accounts` Privilege Guard LLBC Core ⊑ `cpiPrivilegesValid` -/

inductive CpiTranslateErr where | invalidSeeds | invalidInstruction | missingAccount | privilegeEscalation
  deriving DecidableEq, Repr

def translateSignersLlbc (mem : UInt64 → UInt8) (inv : CpiInvocation) : Except CpiTranslateErr Unit :=
  if cpiSignerSeedsValid mem inv then .ok () else .error .invalidSeeds

def translateInstructionLlbc (mem : UInt64 → UInt8) (inv : CpiInvocation) :
    Except CpiTranslateErr (List CpiAccountMeta) :=
  if inv.metasLen > 255 || (inv.metasLen != 0 && inv.metasPtr == 0) then .error .invalidInstruction
  else if inv.metasLen == 0 then .ok []
  else if !cpiMetaFlagsValid mem inv.metasPtr inv.metasLen.toNat then .error .invalidInstruction
  else .ok (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat)

def translateAccountMetaLlbc (mem : UInt64 → UInt8) (inv : CpiInvocation) (m : CpiAccountMeta) :
    Except CpiTranslateErr Unit :=
  if inv.callerSlots.isEmpty then
    match inv.infos.find? (fun info => memEq32 mem info.keyPtr m.pubkeyPtr) with
    | none => .error .missingAccount
    | some info =>
      let (origSig, origWrt) := cpiCallerPrivileges inv.callerSlotPrivileges mem info
      if m.isWritable && !origWrt then .error .privilegeEscalation
      else if m.isSigner && !origSig &&
          !cpiSignedBySeeds mem inv.callerProgramId info.keyPtr inv.seedsPtr inv.seedsLen then
        .error .privilegeEscalation
      else .ok ()
  else
    match cpiCallerSlotLookup mem inv m.pubkeyPtr with
    | none => .error .missingAccount
    | some cs =>
      let hasInfo := cs.isExecutable ||
        (inv.infos.find? (fun info => memEq32 mem info.keyPtr m.pubkeyPtr)).isSome
      if !hasInfo then .error .missingAccount
      else
        let (origSig, origWrt) := cpiCallerPrivileges inv.callerSlotPrivileges mem cs.info
        if m.isWritable && (!origWrt || cs.isExecutable) then .error .privilegeEscalation
        else if m.isSigner && !origSig &&
            !cpiSignedBySeeds mem inv.callerProgramId cs.info.keyPtr inv.seedsPtr inv.seedsLen then
          .error .privilegeEscalation
        else .ok ()

def translateAccountsLoopLlbc (mem : UInt64 → UInt8) (inv : CpiInvocation) :
    List CpiAccountMeta → Except CpiTranslateErr Unit
  | [] => .ok ()
  | m :: ms => do
    translateAccountMetaLlbc mem inv m
    translateAccountsLoopLlbc mem inv ms

def agaveTranslateAccounts (mem : UInt64 → UInt8) (inv : CpiInvocation) : Except CpiTranslateErr Unit := do
  translateSignersLlbc mem inv
  let metas ← translateInstructionLlbc mem inv
  translateAccountsLoopLlbc mem inv metas

private theorem metaCheck_bool_equiv : ∀ (w ow s os p : Bool),
    (if w && !ow then false else if s && !os && !p then false else true) = ((!w || ow) && (!s || os || p)) := by
  decide +kernel

private theorem slotMetaCheck_bool_equiv : ∀ (exe hi w ow s os p : Bool),
    (if !(exe || hi) then false else if w && (!ow || exe) then false else if s && !os && !p then false else true) =
      ((exe || hi) && (!w || (ow && !exe)) && (!s || os || p)) := by
  decide +kernel

private theorem if_err2_isOk (a b : Bool) (e1 e2 : CpiTranslateErr) :
    (if a then Except.error e1 else if b then Except.error e2 else Except.ok ()).isOk =
      (if a then false else if b then false else true) := by
  cases a with | true => rfl | false => cases b with | true => rfl | false => rfl

private theorem if_err3_isOk (a b c : Bool) (e1 e2 e3 : CpiTranslateErr) :
    (if a then Except.error e1 else if b then Except.error e2 else if c then Except.error e3 else Except.ok ()).isOk =
      (if a then false else if b then false else if c then false else true) := by
  cases a with | true => rfl | false => exact if_err2_isOk b c e2 e3

private theorem translateMeta_isOk (mem : UInt64 → UInt8) (inv : CpiInvocation) (m : CpiAccountMeta) :
    (translateAccountMetaLlbc mem inv m).isOk =
      (if inv.callerSlots.isEmpty then
        match inv.infos.find? (fun info => memEq32 mem info.keyPtr m.pubkeyPtr) with
        | none => false
        | some info =>
          let (origSig, origWrt) := cpiCallerPrivileges inv.callerSlotPrivileges mem info
          (!m.isWritable || origWrt) &&
          (!m.isSigner || origSig || cpiSignedBySeeds mem inv.callerProgramId info.keyPtr inv.seedsPtr inv.seedsLen)
      else
        match cpiCallerSlotLookup mem inv m.pubkeyPtr with
        | none => false
        | some cs =>
          let hasInfo := cs.isExecutable ||
            (inv.infos.find? (fun info => memEq32 mem info.keyPtr m.pubkeyPtr)).isSome
          let (origSig, origWrt) := cpiCallerPrivileges inv.callerSlotPrivileges mem cs.info
          hasInfo && (!m.isWritable || (origWrt && !cs.isExecutable)) &&
          (!m.isSigner || origSig ||
            cpiSignedBySeeds mem inv.callerProgramId cs.info.keyPtr inv.seedsPtr inv.seedsLen)) := by
  unfold translateAccountMetaLlbc
  cases hEmp : inv.callerSlots.isEmpty
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases cpiCallerSlotLookup mem inv m.pubkeyPtr with
    | none => rfl
    | some cs =>
      dsimp only
      rw [if_err3_isOk, slotMetaCheck_bool_equiv]
  · simp only [↓reduceIte]
    cases inv.infos.find? (fun info => memEq32 mem info.keyPtr m.pubkeyPtr) with
    | none => rfl
    | some info =>
      dsimp only
      rw [if_err2_isOk, metaCheck_bool_equiv]

private theorem translateLoop_isOk (mem : UInt64 → UInt8) (inv : CpiInvocation) (ms : List CpiAccountMeta) :
    (translateAccountsLoopLlbc mem inv ms).isOk = ms.all (fun m => (translateAccountMetaLlbc mem inv m).isOk) := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    dsimp only [translateAccountsLoopLlbc, List.all]
    cases translateAccountMetaLlbc mem inv m with
    | error _ => rfl
    | ok _ =>
      dsimp only [bind, Except.bind]
      exact ih

theorem agave_translate_accounts_refines (mem : UInt64 → UInt8) (inv : CpiInvocation) :
    (agaveTranslateAccounts mem inv).isOk = cpiPrivilegesValid mem inv := by
  unfold agaveTranslateAccounts translateSignersLlbc translateInstructionLlbc cpiPrivilegesValid
  cases cpiSignerSeedsValid mem inv
  · simp [bind, Except.bind, Except.isOk, Except.toBool]
  · simp only [↓reduceIte, bind, Except.bind]
    by_cases hLen : (inv.metasLen > 255 || (inv.metasLen != 0 && inv.metasPtr == 0)) = true
    · simp [hLen, Except.isOk, Except.toBool]
    · have hLenF := Bool.eq_false_iff.mpr hLen
      simp only [hLenF, Bool.false_eq_true, ↓reduceIte]
      by_cases hZero : (inv.metasLen == 0) = true
      · simp [hZero, translateAccountsLoopLlbc, Except.isOk, Except.toBool]
      · have hZeroF := Bool.eq_false_iff.mpr hZero
        simp only [hZeroF, Bool.false_eq_true, ↓reduceIte]
        cases cpiMetaFlagsValid mem inv.metasPtr inv.metasLen.toNat
        · simp [Except.isOk, Except.toBool]
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, translateLoop_isOk]
          congr 1
          funext m
          exact translateMeta_isOk mem inv m

/-! ### 3. `solana-sbpf` `Interpreter::step` ALU64/ALU32/NEG32/JMP32 LLBC Core ⊑ `v3StepAt` -/

inductive SbpfStepFaultLlbc where | divideByZero deriving DecidableEq, Repr

def rustSbpfAlu64 (op : AluOp) (dst src : UInt64) : Except SbpfStepFaultLlbc UInt64 :=
  match op with
  | .add => .ok (dst + src) | .sub => .ok (dst - src) | .mul => .ok (dst * src)
  | .div => if src == 0 then .error .divideByZero else .ok (dst / src)
  | .or => .ok (dst ||| src) | .and => .ok (dst &&& src) | .xor => .ok (dst ^^^ src)
  | .lsh => .ok (dst <<< (src &&& 63)) | .rsh => .ok (dst >>> (src &&& 63))
  | .mod => if src == 0 then .error .divideByZero else .ok (dst % src)
  | .mov => .ok src | .arsh => .ok (dst.toInt64 >>> (src &&& 63).toInt64).toUInt64

def rustSbpfAlu32 (op : AluOp) (dst src : UInt64) : Except SbpfStepFaultLlbc UInt64 :=
  let a := dst.toUInt32
  let b := src.toUInt32
  let lift : UInt32 → UInt64 := fun w => if op.signExtendsInAlu32 then w.toInt32.toInt64.toUInt64 else w.toUInt64
  match op with
  | .add => .ok (lift (a + b)) | .sub => .ok (lift (a - b)) | .mul => .ok (lift (a * b))
  | .div => if b == 0 then .error .divideByZero else .ok (lift (a / b))
  | .or => .ok (lift (a ||| b)) | .and => .ok (lift (a &&& b)) | .xor => .ok (lift (a ^^^ b))
  | .lsh => .ok (lift (a <<< (b &&& 31))) | .rsh => .ok (lift (a >>> (b &&& 31)))
  | .mod => if b == 0 then .error .divideByZero else .ok (lift (a % b))
  | .mov => .ok (lift b) | .arsh => .ok (lift (a.toInt32 >>> (b &&& 31).toInt32).toUInt32)

def rustSbpfJmpCond32 (c : JmpCond) (dst src : UInt64) : Bool :=
  let a := dst.toUInt32
  let b := src.toUInt32
  match c with
  | .eq => a == b | .ne => a != b | .gt => a > b | .ge => a >= b | .lt => a < b | .le => a <= b
  | .sgt => a.toInt32 > b.toInt32 | .sge => a.toInt32 >= b.toInt32
  | .slt => a.toInt32 < b.toInt32 | .sle => a.toInt32 <= b.toInt32 | .set => (a &&& b) != 0

/-- Extract byte `i` of `v` as `UInt8` (little-endian lane `(v >> 8*i) as u8`). -/
def rustByte (v : UInt64) (i : Nat) : UInt8 := (v >>> UInt64.ofNat (8 * i)).toUInt8

/-- Extract `w`'s little-endian bytes from `v` (models Rust `u16`/`u32`/`u64::to_le_bytes` after width cast). -/
def rustToLeBytes (w : EndianWidth) (v : UInt64) : List UInt8 :=
  match w with
  | .w16 => [rustByte v 0, rustByte v 1]
  | .w32 => [rustByte v 0, rustByte v 1, rustByte v 2, rustByte v 3]
  | .w64 => [rustByte v 0, rustByte v 1, rustByte v 2, rustByte v 3,
             rustByte v 4, rustByte v 5, rustByte v 6, rustByte v 7]

/-- Pack bytes in little-endian order into `UInt64` (`from_le_bytes`, zero-extended). -/
def rustFromLeBytes (bs : List UInt8) : UInt64 :=
  bs.foldr (fun b acc => (acc <<< 8) ||| b.toUInt64) 0

/-- Pack little-endian bytes in reverse order (`from_le_bytes(to_be_bytes())` = `swap_bytes`, zero-extended). -/
def rustFromBeBytes (bs : List UInt8) : UInt64 :=
  bs.foldl (fun acc b => (acc <<< 8) ||| b.toUInt64) 0

/-- Independent Rust `solana-sbpf` endian instruction semantics (`to_le`/`to_be` via byte-slice codecs). -/
def rustSbpfEndian (isBe : Bool) (w : EndianWidth) (v : UInt64) : UInt64 :=
  let bytes := rustToLeBytes w v
  if isBe then rustFromBeBytes bytes else rustFromLeBytes bytes

def agaveFinishAlu (vs : V3MachineState) (adv : Nat) (d : Reg) : Except SbpfStepFaultLlbc UInt64 → V3MachineState
  | .error .divideByZero => { vs with status := .fault .divideByZero }
  | .ok v => v3SetReg vs adv d v

def agaveSbpfStepSubset (vs : V3MachineState) (insn : V3Insn) (adv : Nat) : Option V3MachineState :=
  match insn with
  | .core (.alu64Reg op d s) => some (agaveFinishAlu vs adv d (rustSbpfAlu64 op (vs.regs d) (vs.regs s)))
  | .core (.alu64Imm op d imm) => some (agaveFinishAlu vs adv d (rustSbpfAlu64 op (vs.regs d) (signExt32 imm)))
  | .core (.alu32Reg op d s) => some (agaveFinishAlu vs adv d (rustSbpfAlu32 op (vs.regs d) (vs.regs s)))
  | .core (.alu32Imm op d imm) => some (agaveFinishAlu vs adv d (rustSbpfAlu32 op (vs.regs d) (zeroExt32 imm)))
  | .core (.neg64 d) => some (v3SetReg vs adv d (0 - vs.regs d))
  | .neg32 d => some (v3SetReg vs adv d (0 - (vs.regs d).toUInt32).toUInt64)
  | .endian isBe w d => some (v3SetReg vs adv d (rustSbpfEndian isBe w (vs.regs d)))
  | .jmp32Reg c d s tgt =>
    some (if rustSbpfJmpCond32 c (vs.regs d) (vs.regs s) then v3Jump vs adv tgt else { vs with pc := vs.pc + adv })
  | .jmp32Imm c d imm tgt =>
    some (if rustSbpfJmpCond32 c (vs.regs d) imm.toUInt32.toUInt64 then v3Jump vs adv tgt
          else { vs with pc := vs.pc + adv })
  | _ => none

private theorem rustAlu64_refines_checked (op : AluOp) (a b : UInt64) :
    (match rustSbpfAlu64 op a b with | .error .divideByZero => none | .ok v => some v) =
    (match evalAlu64Checked op a b with | .error .divideByZero => none | .ok v => some v) := by
  cases op with
  | div | mod =>
    unfold rustSbpfAlu64 evalAlu64Checked evalAlu64
    cases (b == 0) with | false => simp | true => simp
  | add | sub | mul | or | and | lsh | rsh | xor | mov | arsh => rfl

private theorem u32_rt (w : UInt32) : w.toUInt64.toUInt32 = w :=
  UInt32.toNat_inj.mp (by rw [UInt64.toNat_toUInt32, UInt32.toNat_toUInt64, Nat.mod_eq_of_lt w.toNat_lt])

private theorem rustAlu32_refines_checked (op : AluOp) (a b : UInt64) :
    (match rustSbpfAlu32 op a b with | .error .divideByZero => none | .ok v => some v) =
    (match evalAlu32SBPFChecked op a b with | .error .divideByZero => none | .ok v => some v) := by
  cases op with
  | div | mod =>
    by_cases hZ : (b.toUInt32 == 0) = true
    · simp only [rustSbpfAlu32, evalAlu32SBPFChecked, hZ, ↓reduceIte]
    · have hZF := Bool.eq_false_iff.mpr hZ
      simp only [rustSbpfAlu32, evalAlu32SBPFChecked, evalAlu32SBPF, evalAlu32,
        AluOp.signExtendsInAlu32, hZF, Bool.false_eq_true, ↓reduceIte, u32_rt]
  | add | sub | mul | or | and | lsh | rsh | xor | mov | arsh =>
    unfold rustSbpfAlu32 evalAlu32SBPFChecked evalAlu32SBPF evalAlu32 signExt32U32
    dsimp only [AluOp.signExtendsInAlu32]
    rw [u32_rt]

private theorem rustJmp32_refines (c : JmpCond) (a b : UInt64) :
    rustSbpfJmpCond32 c a b = evalJmpCond32 c a.toUInt32 b.toUInt32 := by
  cases c with | eq | ne | gt | ge | lt | le | sgt | sge | slt | sle | set => rfl

private theorem testBit_255 (m : Nat) : Nat.testBit 255 m = decide (m < 8) := by
  by_cases h : m < 8
  · have h8 : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
    rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide
  · have hGe : 255 < 2 ^ m := Nat.lt_of_lt_of_le (by decide : 255 < 2 ^ 8)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
    rw [Nat.testBit_lt_two_pow hGe, decide_eq_false h]

private theorem u16_255_getLsbD (m : Nat) : (UInt16.toBitVec 255).getLsbD m = decide (m < 8) := by
  change (BitVec.ofNat 16 255).getLsbD m = decide (m < 8)
  rw [BitVec.getLsbD_ofNat, testBit_255]
  cases hm : decide (m < 8)
  · simp
  · have : m < 16 := Nat.lt_trans (of_decide_eq_true hm) (by decide)
    simp [this]

private theorem u32_255_getLsbD (m : Nat) : (UInt32.toBitVec 255).getLsbD m = decide (m < 8) := by
  change (BitVec.ofNat 32 255).getLsbD m = decide (m < 8)
  rw [BitVec.getLsbD_ofNat, testBit_255]
  cases hm : decide (m < 8)
  · simp
  · have : m < 32 := Nat.lt_trans (of_decide_eq_true hm) (by decide)
    simp [this]

private theorem u64_byte_getLsbD (v : UInt64) (s : Nat) (i : Nat) (hi : i < 64) :
    ((v >>> UInt64.ofNat s).toUInt8.toUInt64).toBitVec.getLsbD i =
      (decide (i < 8) && v.toBitVec.getLsbD (s % 64 + i)) := by
  simp only [UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.ushiftRight_eq',
    BitVec.toNat_umod]
  have hMod64 : BitVec.toNat (64 : BitVec 64) = 64 := rfl
  have hS : (UInt64.ofNat s).toBitVec.toNat % 64 = s % 64 := by
    change s % 2 ^ 64 % 64 = s % 64
    exact Nat.mod_mod_of_dvd s (by decide : 64 ∣ 2 ^ 64)
  rw [hMod64, hS]
  simp only [hi, decide_true, Bool.true_and]

private theorem u64_eq_of_lanes (x y : UInt64)
    (h : ∀ j : Nat, j < 8 → ∀ k : Nat, k < 8 →
      x.toBitVec.getLsbD (8 * j + k) = y.toBitVec.getLsbD (8 * j + k)) :
    x = y := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hL := h (i / 8) (by omega) (i % 8) (by omega)
  have hEq : 8 * (i / 8) + i % 8 = i := by omega
  simpa only [hEq] using hL

private theorem rustEndian_refines (isBe : Bool) (w : EndianWidth) (v : UInt64) :
    rustSbpfEndian isBe w v = evalEndian isBe w v := by
  apply u64_eq_of_lanes
  intro j hj k hk
  have h8_64 : (UInt64.toBitVec 8 % 64).toNat = 8 := rfl
  have h32_64 : (UInt64.toBitVec 32 % 64).toNat = 32 := rfl
  have h8_32 : (UInt32.toBitVec 8 % 32).toNat = 8 := rfl
  have h16_32 : (UInt32.toBitVec 16 % 32).toNat = 16 := rfl
  have h24_32 : (UInt32.toBitVec 24 % 32).toNat = 24 := rfl
  have h8_16 : (UInt16.toBitVec 8 % 16).toNat = 8 := rfl
  have hCases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  cases isBe
  all_goals cases w
  all_goals
    simp only [rustSbpfEndian, rustToLeBytes, rustByte, rustFromBeBytes, rustFromLeBytes,
      List.foldl_cons, List.foldl_nil, List.foldr_cons, List.foldr_nil,
      evalEndian, bswap16, bswap32, bswap64, ite_true, ite_false, Bool.false_eq_true,
      UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_zero,
      UInt64.toBitVec_toUInt32, UInt64.toBitVec_toUInt16, UInt64.toBitVec_shiftRight,
      UInt32.toBitVec_toUInt64, UInt32.toBitVec_or, UInt32.toBitVec_and,
      UInt32.toBitVec_shiftLeft, UInt32.toBitVec_shiftRight,
      UInt16.toBitVec_toUInt64, UInt16.toBitVec_or, UInt16.toBitVec_and,
      UInt16.toBitVec_shiftLeft, UInt16.toBitVec_shiftRight,
      BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_zero,
      BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
      h8_64, h32_64, h8_32, h16_32, h24_32, h8_16, u16_255_getLsbD, u32_255_getLsbD]
  all_goals
    rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [Nat.mul_zero, Nat.mul_one, Nat.zero_add,
      show 8 * 2 = 16 from rfl, show 8 * 3 = 24 from rfl, show 8 * 4 = 32 from rfl,
      show 8 * 5 = 40 from rfl, show 8 * 6 = 48 from rfl, show 8 * 7 = 56 from rfl]
  all_goals
    try simp only [u64_byte_getLsbD, show k < 64 by omega,
      show 8 + k < 64 by omega, show 16 + k < 64 by omega, show 24 + k < 64 by omega,
      show 32 + k < 64 by omega, show 40 + k < 64 by omega, show 48 + k < 64 by omega,
      show 56 + k < 64 by omega, show 8 + k - 8 = k by omega, show 16 + k - 8 = 8 + k by omega,
      show 24 + k - 8 = 16 + k by omega, show 32 + k - 8 = 24 + k by omega,
      show 40 + k - 8 = 32 + k by omega, show 48 + k - 8 = 40 + k by omega,
      show 56 + k - 8 = 48 + k by omega]
  all_goals
    grind

private theorem v3Apply_divZero_or_ok (vs : V3MachineState) (adv : Nat) (d : Reg) (hRun : vs.status = .running)
    (r : Except SbpfStepFaultLlbc UInt64) (c : Except MachTrap UInt64)
    (hEq : (match r with | .error .divideByZero => none | .ok v => some v) =
           (match c with | .error .divideByZero => none | .ok v => some v)) :
    (c = .error .divideByZero ∧ agaveFinishAlu vs adv d r = { vs with status := .fault .divideByZero }) ∨
    (∃ v, c = .ok v ∧ agaveFinishAlu vs adv d r =
      { vs with regs := ({ regs := vs.regs, mem := vs.mem, rodataBase := vs.rodataBase : MachState }.setReg d v).regs,
                pc := vs.pc + adv, status := .running }) := by
  cases c with
  | error e =>
    cases e
    cases r with
    | error re =>
      cases re
      exact Or.inl ⟨rfl, rfl⟩
    | ok _ => simp at hEq
  | ok v =>
    cases r with
    | error _ => simp at hEq
    | ok rv =>
      injection hEq with hV
      subst hV
      cases vs with | mk _ _ _ _ _ _ _ _ _ _ =>
        simp only at hRun
        subst hRun
        exact Or.inr ⟨rv, rfl, rfl⟩

theorem agave_sbpf_step_refines_v3 (bytes : ByteArray) (vs : V3MachineState) (insn : V3Insn) (adv : Nat)
    (hRun : vs.status = .running) (vs' : V3MachineState) (hStep : agaveSbpfStepSubset vs insn adv = some vs') :
    v3StepAt bytes vs insn adv = vs' := by
  cases insn with
  | core c =>
    cases c with
    | alu64Reg op d s =>
      simp only [agaveSbpfStepSubset, Option.some.injEq] at hStep
      subst hStep
      rcases v3Apply_divZero_or_ok vs adv d hRun _ _ (rustAlu64_refines_checked op (vs.regs d) (vs.regs s)) with
        ⟨hC, hA⟩ | ⟨v, hC, hA⟩
      · simp [v3StepAt, v3StepCore, v3ApplyCoreStraight, execInsnChecked, Functor.map, Except.map, hC, hA]
      · simp [v3StepAt, v3StepCore, v3ApplyCoreStraight, execInsnChecked, Functor.map, Except.map, hC, hA,
          MachState.setReg]
    | alu64Imm op d imm =>
      simp only [agaveSbpfStepSubset, Option.some.injEq] at hStep
      subst hStep
      rcases v3Apply_divZero_or_ok vs adv d hRun _ _ (rustAlu64_refines_checked op (vs.regs d) (signExt32 imm)) with
        ⟨hC, hA⟩ | ⟨v, hC, hA⟩
      · simp [v3StepAt, v3StepCore, v3ApplyCoreStraight, execInsnChecked, Functor.map, Except.map, hC, hA]
      · simp [v3StepAt, v3StepCore, v3ApplyCoreStraight, execInsnChecked, Functor.map, Except.map, hC, hA,
          MachState.setReg]
    | alu32Reg op d s =>
      simp only [agaveSbpfStepSubset, Option.some.injEq] at hStep
      subst hStep
      rcases v3Apply_divZero_or_ok vs adv d hRun _ _ (rustAlu32_refines_checked op (vs.regs d) (vs.regs s)) with
        ⟨hC, hA⟩ | ⟨v, hC, hA⟩
      · simp [v3StepAt, v3StepCore, v3ApplyCoreStraight, execInsnChecked, Functor.map, Except.map, hC, hA]
      · simp [v3StepAt, v3StepCore, v3ApplyCoreStraight, execInsnChecked, Functor.map, Except.map, hC, hA,
          MachState.setReg]
    | alu32Imm op d imm =>
      simp only [agaveSbpfStepSubset, Option.some.injEq] at hStep
      subst hStep
      rcases v3Apply_divZero_or_ok vs adv d hRun _ _ (rustAlu32_refines_checked op (vs.regs d) (zeroExt32 imm)) with
        ⟨hC, hA⟩ | ⟨v, hC, hA⟩
      · simp [v3StepAt, v3StepCore, v3ApplyCoreStraight, execInsnChecked, Functor.map, Except.map, hC, hA]
      · simp [v3StepAt, v3StepCore, v3ApplyCoreStraight, execInsnChecked, Functor.map, Except.map, hC, hA,
          MachState.setReg]
    | neg64 d =>
      simp only [agaveSbpfStepSubset, Option.some.injEq] at hStep
      subst hStep
      cases vs with | mk _ _ _ _ _ _ _ _ _ _ =>
        simp only at hRun
        subst hRun
        rfl
    | _ => simp [agaveSbpfStepSubset] at hStep
  | neg32 d => exact (Option.some.injEq _ _).mp hStep ▸ rfl
  | jmp32Reg c d s tgt =>
    simp only [agaveSbpfStepSubset, Option.some.injEq] at hStep
    exact hStep ▸ by simp only [v3StepAt, rustJmp32_refines]
  | jmp32Imm c d imm tgt =>
    simp only [agaveSbpfStepSubset, Option.some.injEq] at hStep
    subst hStep
    simp only [v3StepAt, rustJmp32_refines, u32_rt]
  | endian isBe w d =>
    simp only [agaveSbpfStepSubset, Option.some.injEq] at hStep
    subst hStep
    simp only [v3StepAt, rustEndian_refines]
  | callReg _ => simp [agaveSbpfStepSubset] at hStep

/-! ### 4. Kernel-Checked Differential Refinement Witnesses (`decide +kernel`) -/

theorem witness_pilot_rent_and_cpi_parity :
    let sys : RentSysvar := { lamportsPerByteYear := 3480 }
    let mk (l : UInt64) : ChainAcct := { key := ⟨1, 2, 3, 4⟩, owner := ⟨1, 2, 3, 4⟩, lamports := l, data := .empty }
    let mem : UInt64 → UInt8 := fun a => if a == 0x301 then 2 else if a == 0x308 then 1
      else if (0x100 ≤ a && a < 0x120) || (0x200 ≤ a && a < 0x220) then 7 else 0
    let invRo : CpiInvocation :=
      { progKeyPtr := 0x900, metasPtr := 0x300, metasLen := 1, dataPtr := 0, dataLen := 0,
        infos := [⟨0x400, 0x100, 0x500, 0, 0x600, 0x700, false, true⟩], seedsPtr := 0, seedsLen := 0,
        callerProgramId := List.replicate 32 7, txDataAllocated := 0,
        callerSlotPrivileges := fun _ => some (false, false), callerSlots := [] }
    let invRw : CpiInvocation := { invRo with callerSlotPrivileges := fun _ => some (false, true) }
    agaveVerifyRentState sys (mk 0) (mk 600000) = .error .insufficientFundsForRent ∧
    agaveVerifyRentState sys (mk 890880) (mk 600000) = .error .insufficientFundsForRent ∧
    agaveVerifyRentState sys (mk 500000) (mk 600000) = .ok () ∧ agaveVerifyRentState sys (mk 500000) (mk 0) = .ok () ∧
    agaveTranslateAccounts mem invRo = .error .privilegeEscalation ∧ agaveTranslateAccounts mem invRw = .ok () := by
  decide +kernel

theorem witness_pilot_sbpf_subset_parity :
    let vs0 : V3MachineState :=
      { pc := 0, cuRemaining := 10, regs := fun r => if r == .r1 then 0x100000009 else 0, mem := fun _ => 0,
        host := {}, frames := [], rodataBase := 0, textBase := 0, regions := [], status := .running }
    (match agaveSbpfStepSubset vs0 (.neg32 .r1) 1 with
      | some s => s.regs .r1 == 0xfffffff7 && s.pc == 1 &&
          (v3StepAt ByteArray.empty vs0 (.neg32 .r1) 1).regs .r1 == 0xfffffff7
      | none => false) = true ∧
    (v3StepAt ByteArray.empty vs0 (.core (.alu32Imm .add .r1 (-10))) 1).regs .r1 = 0xffffffffffffffff ∧
    (v3StepAt ByteArray.empty vs0 (.core (.alu32Imm .div .r1 0)) 1).status = .fault .divideByZero ∧
    (v3StepAt ByteArray.empty vs0 (.jmp32Imm .sgt .r1 (-5) (encodeDelta16 3)) 1).pc = 4 ∧
    rustSbpfEndian true .w32 0x12345678 = 0x78563412 ∧
    rustSbpfEndian false .w16 0x12345678 = 0x5678 := by
  decide +kernel

end LeanSVM.Verify.AgaveRefinementPilot

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM
  (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.AgaveRefinementPilot.")
