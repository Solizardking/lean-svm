/-
  LeanSVM.Compiler.RuntimeHostSafety — Milestone M12 (`#169` / `lean-svm#73`):
  Host noninterference & spill preservation for all syscalls and `defaultCpiHandler`, lifting
  `HostRespectsPrivate` + `FrameLayoutCert` to `RuntimeAdmissibility.host` over `Reach`.
-/
import LeanSVM.Compiler.RuntimeCpiPrivacy
import LeanSVM.Compiler.RuntimeHostHandlers
import LeanSVM.Compiler.RuntimeFrameSafety
import LeanSVM.Compiler.LowerSyscallFraming
import LeanSVM.Verify.Hygiene
set_option autoImplicit false
namespace LeanSVM.Compiler.RuntimeHostSafety
open LeanSVM LeanSVM.Verify LeanSVM.Compiler Proofs CompileProofs LowerObservation LowerProofs
open ProgramRefinement ProgramMachine ProgramBlockRefinement ProgramCallRefinement
open CertifiedAdmissibility LowerSyscallFraming RuntimeFrameSafety RuntimeCpiPrivacy RuntimeHostHandlers
/-! ### 1. Host Noninterference & Memory Contracts -/
abbrev CpiHandler := RuntimeCpiPrivacy.CpiHandler
abbrev CpiReturnDataHandler := RuntimeCpiPrivacy.CpiReturnDataHandler
abbrev HostRespectsPrivate := RuntimeCpiPrivacy.HostRespectsPrivate
abbrev cpiProp (env : Host) (m : Memory) (inv : CpiInvocation) : Memory := (env.cpiHandler m inv).2
private abbrev pOf (env : Host) (m₁ m₂ : Memory) (a : Args) : Memory := cpiProp env m₂ (invocation m₁ env a)
structure HostMemoryContract (priv : Ptr → Prop) (env : Host) (a : Args) (m₁ m₂ : Memory) : Prop where
  handler : HostRespectsPrivate priv env.cpiHandler
  baselineNone : env.cpiBaselineMem = none
  invEq : invocation m₁ env a = invocation m₂ env a
  inputsVisible : CpiInputsVisible priv m₁ m₂ (invocation m₁ env a)
  privValidEq : cpiPrivilegesValid m₁ (invocation m₁ env a) = cpiPrivilegesValid m₂ (invocation m₁ env a)
  infosValidEq : cpiAccountInfosValid m₁ (invocation m₁ env a) = cpiAccountInfosValid m₂ (invocation m₁ env a)
  retDataEq : env.cpiReturnDataHandler m₁ (invocation m₁ env a) = env.cpiReturnDataHandler m₂ (invocation m₁ env a)
  committedEq : cpiCommittedWritebackOk m₁ (pOf env m₁ m₁ a) (invocation m₁ env a) =
    cpiCommittedWritebackOk m₂ (pOf env m₁ m₂ a) (invocation m₁ env a)
  dataLensEq : cpiDataLensValid m₁ (pOf env m₁ m₁ a) (invocation m₁ env a) (cpiActiveInfos m₁ (invocation m₁ env a)) =
    cpiDataLensValid m₂ (pOf env m₁ m₂ a) (invocation m₁ env a) (cpiActiveInfos m₂ (invocation m₁ env a))
  dataIncEq : cpiTotalDataIncrease m₁ (pOf env m₁ m₁ a) (invocation m₁ env a)
      (cpiActiveInfos m₁ (invocation m₁ env a)) =
    cpiTotalDataIncrease m₂ (pOf env m₁ m₂ a) (invocation m₁ env a) (cpiActiveInfos m₂ (invocation m₁ env a))
  windowsEq : cpiWindows m₁ (pOf env m₁ m₁ a) env (invocation m₁ env a) =
    cpiWindows m₂ (pOf env m₁ m₂ a) env (invocation m₁ env a)
  windowsDisjoint : ∀ w ∈ cpiWindows m₂ (pOf env m₁ m₂ a) env (invocation m₁ env a),
    ∀ addr, priv addr → w.contains addr = false
abbrev HostSafe (p : Program) (ec : FuncCert) (hs : List FuncCert) (x : Input) : Prop :=
  ∀ f fc d saved dst sym args ss ir env,
    Reach p ec hs x f fc d saved (.stmts (.syscall dst sym args :: ss)) ir env →
    ∀ mem rv mem' env', MemAgreeOutside x.privateRegion ir.mem mem → SpillFrame x.privateRegion x.privateRegion
      (fun m => solanaSyscallSem.call sym (evalCallArgs ir args) m env) ir.mem mem rv mem' env'
/-! ### 2. Syscall `SpillFrame` Theorems -/
theorem clock_spillFrame (S F : Ptr → Prop) (a : Args) (md : SvmMeta) (irMem machMem : Memory)
    (rv : UInt64) (mem' : Memory) (env' : Host) (hAgree : MemAgreeOutside S irMem machMem)
    (hOut : a.1 ≠ 0 → a.1.toNat < ACC_MEM_LO.toNat → a.1.toNat % 8 = 0 →
      a.1.toNat + 40 ≤ 2 ^ 64 ∧ BufferSeparated a.1 40 F) :
    SpillFrame S F (fun m => solanaSyscallSem.call "sol_get_clock_sysvar" a m md) irMem machMem rv mem' env' :=
  sfOf fun hCall => by
  by_cases h0 : a.1 = 0
  · simp only [solanaSyscallSem, sysGetClock, h0, beq_self_eq_true, ↓reduceIte, SvmState.toMeta_ofMemMeta] at hCall ⊢
    cases hCall
    exact ⟨machMem, rfl, hAgree, fun _ _ => rfl⟩
  · by_cases hBad : a.1.toNat ≥ ACC_MEM_LO.toNat ∨ a.1.toNat % 8 ≠ 0
    · simp only [solanaSyscallSem, sysGetClock_abort a.1 _ hBad] at hCall
      cases hCall
    · have hLt : a.1.toNat < ACC_MEM_LO.toNat := Nat.lt_of_not_ge fun h => hBad (Or.inl h)
      have hMod : a.1.toNat % 8 = 0 := Classical.byContradiction fun h => hBad (Or.inr h)
      obtain ⟨hWrap, hSep⟩ := hOut h0 hLt hMod
      have hEval : ∀ m, solanaSyscallSem.call "sol_get_clock_sysvar" a m md =
          some (0, (((((SvmState.ofMemMeta m md).writeU64 a.1 md.slot).writeU64 (a.1 + 8)
            md.epochStartTimestamp).writeU64 (a.1 + 16) md.epoch).writeU64 (a.1 + 24)
            md.leaderScheduleEpoch).writeU64 (a.1 + 32) md.unixTimestamp |>.mem, md) := fun m => by
        simp only [solanaSyscallSem, sysGetClock, beq_false_of_ne h0, decide_eq_false (Nat.not_le.mpr hLt), hMod,
          bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        rfl
      rw [hEval irMem] at hCall
      cases hCall
      refine ⟨_, hEval machMem, svmWr64 _ _ (svmWr64 _ _ (svmWr64 _ _ (svmWr64 _ _ (svmWr64 _ _ hAgree)))),
        fun addr hF => ?_⟩
      have hOut8 : ∀ (k v : UInt64) (s : SvmState), k.toNat + 8 ≤ 40 →
          (s.writeU64 (a.1 + k) v).mem addr = s.mem addr := fun k v s hk => by
        have hAcc : ACC_MEM_LO.toNat = 0x400000000 := rfl
        have hAK : (a.1 + k).toNat = a.1.toNat + k.toNat := by rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
        refine SvmState.mem_writeU64_outside s (a.1 + k) addr v (UInt64.le_iff_toNat_le.mpr (by
          have : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := rfl
          omega)) (if hlo : addr.toNat < (a.1 + k).toNat then Or.inl (UInt64.lt_iff_toNat_lt.mpr hlo) else Or.inr (by
          have hAK8 : (a.1 + k + 8).toNat = a.1.toNat + k.toNat + 8 := by
            rw [UInt64.toNat_add, hAK, show (8 : UInt64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
          have hGe : a.1.toNat + 40 ≤ addr.toNat :=
            Classical.byContradiction fun hlt => hSep addr ⟨by omega, by omega⟩ hF
          exact UInt64.le_iff_toNat_le.mpr (by omega)))
      rw [hOut8 32 _ _ (by decide), hOut8 24 _ _ (by decide), hOut8 16 _ _ (by decide), hOut8 8 _ _ (by decide)]
      simpa only [UInt64.add_zero, SvmState.ofMemMeta] using hOut8 0 _ _ (by decide)
theorem sha256_spillFrame (S F : Ptr → Prop) (a : Args) (md : SvmMeta) (irMem machMem : Memory)
    (rv : UInt64) (mem' : Memory) (env' : Host) (hAgree : MemAgreeOutside S irMem machMem)
    (hSafe : ShaValid a.1 a.2.1 a.2.2.1 → SlicesVisible S (SvmState.ofMemMeta irMem md) a.1 a.2.1.toNat ∧
      a.2.2.1.toNat + 32 ≤ 2 ^ 64 ∧ BufferSeparated a.2.2.1 32 F) :
    SpillFrame S F (fun m => solanaSyscallSem.call "sol_sha256" a m md) irMem machMem rv mem' env' :=
  sfOf fun hCall => by
  have hDrop : ∀ m, solanaSyscallSem.call "sol_sha256" a m md =
      solanaSyscallSem.call "sol_sha256" (a.1, a.2.1, a.2.2.1, 0, 0) m md := fun _ => by simp only [solanaSyscallSem]
  rw [hDrop irMem] at hCall
  rw [hDrop machMem]
  have hC := hCall
  simp only [solanaSyscallSem] at hC
  unfold sysSha256 at hC
  obtain ⟨hVis, hWrap, hSep⟩ := hSafe (step_ite hC).1
  have ⟨h1, h2, hObs⟩ := sha256_calls_agree (fun _ => S) (dummyIn S irMem md) irMem machMem md a.1 a.2.1 a.2.2.1
    (step_ite hC).1 hAgree hVis
  dsimp only at h1 h2 hObs
  rw [h1] at hCall
  cases hCall
  exact ⟨_, h2, hObs.2.2, fun addr hF =>
    sha256_protected (SvmState.ofMemMeta machMem md) a.1 a.2.1 a.2.2.1 F hWrap hSep addr hF⟩
theorem pda_spillFrame (S F : Ptr → Prop) (a : Args) (md : SvmMeta) (irMem machMem : Memory)
    (rv : UInt64) (mem' : Memory) (env' : Host) (hAgree : MemAgreeOutside S irMem machMem)
    (hSafe : (a.2.2.1 == 0 || a.2.1 > MAX_PDA_SEEDS || (a.2.1 != 0 && (a.1 == 0 || a.1.toNat % 8 != 0))) = false →
      decodeSignerSeedGroup irMem a.1 a.2.1.toNat = decodeSignerSeedGroup machMem a.1 a.2.1.toNat ∧
      BytesVisible S a.2.2.1 32 ∧ a.2.2.2.1.toNat + 32 ≤ 2 ^ 64 ∧ BufferSeparated a.2.2.2.1 32 F ∧ ¬ F a.2.2.2.2) :
    SpillFrame S F (fun m => solanaSyscallSem.call "sol_try_find_program_address" a m md) irMem machMem rv mem' env' :=
  sfOf fun hCall => by
  rcases a with ⟨a1, a2, a3, a4, a5⟩
  have hC : (match sysTryFindProgramAddress a1 a2 a3 a4 a5 (SvmState.ofMemMeta irMem md) with
    | .ok rc s => some (rc, s.mem, s.toMeta) | .err _ _ => none) = some (rv, mem', env') := hCall
  cases hV1 : (a3 == 0 || decide (a2 > MAX_PDA_SEEDS) || (a2 != 0 && (a1 == 0 || a1.toNat % 8 != 0)))
  case true => unfold sysTryFindProgramAddress at hC
               simp only [hV1, ite_true] at hC
               cases hC
  case false =>
    obtain ⟨hDec, hProg, hWrap, hSep, hBump⟩ := hSafe hV1
    cases hd : decodeSignerSeedGroup irMem a1 a2.toNat with
    | none => unfold sysTryFindProgramAddress at hC
              simp only [hV1, Bool.false_eq_true, ite_false, SvmState.mem_ofMemMeta, hd] at hC
              cases hC
    | some seeds =>
      by_cases hMax : a2 = MAX_PDA_SEEDS
      · have hE : ∀ m, decodeSignerSeedGroup m a1 a2.toNat = some seeds →
            solanaSyscallSem.call "sol_try_find_program_address" (a1, a2, a3, a4, a5) m md = some (1, m, md) :=
          fun m hdm => by
          change (match sysTryFindProgramAddress a1 a2 a3 a4 a5 (SvmState.ofMemMeta m md) with
            | .ok rc s => some (rc, s.mem, s.toMeta) | .err _ _ => none) = some (1, m, md)
          unfold sysTryFindProgramAddress
          simp only [hV1, Bool.false_eq_true, ite_false, SvmState.mem_ofMemMeta]
          rw [hdm, hMax]
          simp only [beq_self_eq_true, ite_true]
          rfl
        rw [hE irMem hd] at hCall
        cases hCall
        exact ⟨machMem, hE machMem (hDec ▸ hd), hAgree, fun _ _ => rfl⟩
      · cases hf : tryFindPda seeds ((SvmState.ofMemMeta irMem md).readBytes a3 32) with
        | none =>
          have he := readBytes_agree S (SvmState.ofMemMeta irMem md) (SvmState.ofMemMeta machMem md) a3 32 hAgree hProg
          have hE : ∀ m, decodeSignerSeedGroup m a1 a2.toNat = some seeds →
              tryFindPda seeds ((SvmState.ofMemMeta m md).readBytes a3 32) = none →
              solanaSyscallSem.call "sol_try_find_program_address" (a1, a2, a3, a4, a5) m md = some (1, m, md) :=
            fun m hdm hfm => by
              change (match sysTryFindProgramAddress a1 a2 a3 a4 a5 (SvmState.ofMemMeta m md) with
                | .ok rc s => some (rc, s.mem, s.toMeta) | .err _ _ => none) = some (1, m, md)
              unfold sysTryFindProgramAddress
              simp only [hV1, Bool.false_eq_true, ite_false, SvmState.mem_ofMemMeta, hdm, beq_false_of_ne hMax,
                tryFindPdaDecoded]
              rw [hfm]
              rfl
          rw [hE irMem hd hf] at hCall
          cases hCall
          exact ⟨machMem, hE machMem (hDec ▸ hd) (he ▸ hf), hAgree, fun _ _ => rfl⟩
        | some res =>
          rcases res with ⟨digest, bump⟩
          cases hV3 : (a4 == 0 || a5 == 0 || (decide (a4.toNat ≤ a5.toNat) && decide (a5.toNat < a4.toNat + 32)))
          case true =>
            unfold sysTryFindProgramAddress at hC
            simp only [hV1, Bool.false_eq_true, ite_false, SvmState.mem_ofMemMeta, hd, beq_false_of_ne hMax,
              tryFindPdaDecoded] at hC
            rw [hf] at hC
            unfold applyPdaResult at hC
            simp only [hV3, ite_true] at hC
            cases hC
          case false =>
            have ⟨h1, h2, hObs⟩ := pda_calls_agree (fun _ => S) (dummyIn S irMem md) irMem machMem md
              a1 a2 a3 a4 a5 seeds digest bump ⟨hV1, hMax, hV3⟩ hAgree hd (hDec ▸ hd) hProg hf
            dsimp only at h1 h2 hObs
            rw [h1] at hCall
            cases hCall
            have hNoOv : ¬ Buffer a4 32 a5 := fun ⟨hlo, hhi⟩ => by
              have hOv := (Bool.or_eq_false_iff.mp hV3).2
              simp [decide_eq_true hlo, decide_eq_true hhi] at hOv
            exact ⟨_, h2, hObs.2.2, fun addr hF => (pda_buffer_frame (SvmState.ofMemMeta machMem md) a4 a5 digest bump
              ((tryFindPda_some_spec seeds _ hf).2.2.1 ▸ Sha256.hash_length _) hWrap hNoOv).2.2.2 addr
              (fun hb => hb.elim (fun h => hSep addr h hF) (fun heq => hBump (heq ▸ hF)))⟩
theorem returnData_spillFrame (S F : Ptr → Prop) (a : Args) (md : SvmMeta) (irMem machMem : Memory)
    (rv : UInt64) (mem' : Memory) (env' : Host) (hAgree : MemAgreeOutside S irMem machMem) :
    ((a.2.1 ≤ MAX_RETURN_DATA → (a.2.1 = 0 ∨ a.1 ≠ 0) → BytesVisible S a.1 a.2.1.toNat) →
      SpillFrame S F (fun m => solanaSyscallSem.call "sol_set_return_data" a m md) irMem machMem rv mem' env') ∧
    ((0 < min a.2.1.toNat md.returnData.length → a.1.toNat + min a.2.1.toNat md.returnData.length ≤ 2 ^ 64 ∧
        BufferSeparated a.1 (min a.2.1.toNat md.returnData.length) F ∧ a.2.2.1.toNat + 32 ≤ 2 ^ 64 ∧
        BufferSeparated a.2.2.1 32 F) →
      SpillFrame S F (fun m => solanaSyscallSem.call "sol_get_return_data" a m md) irMem machMem rv mem' env') := by
  refine ⟨fun hSetIn => sfOf fun hCall => ?_, fun hGetOut => sfOf fun hCall => ?_⟩
  · simp only [solanaSyscallSem, sysSetReturnData] at hCall ⊢
    obtain ⟨hC, hCall'⟩ := step_ite_u hCall
    simp only [hC, Bool.false_eq_true, ↓reduceIte]
    cases hCall'
    have hLe : a.2.1 ≤ MAX_RETURN_DATA := UInt64.not_lt.mp (of_decide_eq_false (Bool.or_eq_false_iff.mp hC).1)
    have hPtr : a.2.1 = 0 ∨ a.1 ≠ 0 := if h0 : a.2.1 = 0 then Or.inl h0 else Or.inr fun h1 => by
      have h2 := (Bool.or_eq_false_iff.mp hC).2
      simp [bne_iff_ne.mpr h0, h1] at h2
    have hRd := readBytes_agree S (SvmState.ofMemMeta irMem md) (SvmState.ofMemMeta machMem md)
      a.1 a.2.1.toNat hAgree (hSetIn hLe hPtr)
    exact ⟨machMem, by rw [hRd]
                       simp only [SvmState.toMeta, SvmState.ofMemMeta], hAgree, fun _ _ => rfl⟩
  · let cl := min a.2.1.toNat md.returnData.length
    simp only [solanaSyscallSem, sysGetReturnData] at hCall ⊢
    dsimp only [SvmState.ofMemMeta] at hCall ⊢
    by_cases hZ : cl = 0
    · simp only [cl] at hZ
      simp only [beq_iff_eq.mpr hZ, ↓reduceIte, SvmState.toMeta] at hCall ⊢
      cases hCall
      exact ⟨machMem, rfl, hAgree, fun _ _ => rfl⟩
    · have hBZ : (min a.2.1.toNat md.returnData.length == 0) = false := beq_false_of_ne hZ
      simp only [hBZ, Bool.false_eq_true, ↓reduceIte] at hCall ⊢
      obtain ⟨hBad, hCall'⟩ := step_ite hCall
      obtain ⟨hW1, hS1, hW2, hS2⟩ := hGetOut (Nat.pos_of_ne_zero hZ)
      cases hCall'
      refine ⟨_, ?_, writeBytes_agree S _ _ _ _ (writeBytes_agree S _ (SvmState.ofMemMeta machMem md) _ _ hAgree),
        fun addr hF => (wb_out _ _ addr _ 32 (pad32_length _) hW2 hS2 hF).trans
          (wb_out _ _ addr _ cl (List.length_take_of_le (Nat.min_le_right _ _)) hW1 hS1 hF)⟩
      split
      · rename_i _ _ hT
        split at hT
        · cases hT
        · cases hT
          simp only [writeBytes_meta]
          rfl
      · rename_i _ _ hT
        split at hT
        · rename_i hC
          exact absurd (hBad.symm.trans hC) Bool.false_ne_true
        · cases hT
theorem invokeSigned_spillFrame (priv : Ptr → Prop) (a : Args) (env : Host) (irMem machMem : Memory)
    (rv : UInt64) (mem' : Memory) (env' : Host) (hAgree : MemAgreeOutside priv irMem machMem)
    (hc : HostMemoryContract priv env a irMem machMem) :
    SpillFrame priv priv (fun m => solanaSyscallSem.call "sol_invoke_signed_c" a m env) irMem machMem rv mem' env' :=
  sfOf fun hCall => by
  let inv := invocation irMem env a
  let p1 := cpiProp env irMem inv
  let p2 := cpiProp env machMem inv
  obtain ⟨hRc, hProp⟩ := hc.handler irMem machMem inv hAgree hc.inputsVisible
  have hR1 : CpiReady irMem p1 env a := by
    have hC := hCall
    simp only [solanaSyscallSem] at hC
    unfold sysInvokeSignedC at hC
    obtain ⟨hPtr, hC⟩ := step_ite hC
    simp only [SvmState.ofMemMeta, hc.baselineNone, Option.isSome_none, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte] at hC
    obtain ⟨hPv, hC⟩ := step_ite hC
    obtain ⟨hRc0, hC⟩ := step_ite hC
    obtain ⟨hCom, hC⟩ := step_ite hC
    obtain ⟨hLen, hC⟩ := step_ite hC
    obtain ⟨hBud, _⟩ := step_ite hC
    have hPv' := Bool.or_eq_false_iff.mp hPv
    exact ⟨hPtr, by simpa [inv, invocation] using hPv'.1, by simpa [inv, invocation] using hPv'.2, hc.baselineNone,
      Prod.ext (by simpa [inv, invocation, bne] using hRc0) rfl,
      by simpa [inv, invocation, p1, cpiProp, SvmState.ofMemMeta, hc.baselineNone] using hCom,
      by simpa [inv, invocation, p1, cpiProp] using hLen, by simpa [inv, invocation, p1, cpiProp] using hBud⟩
  have hR2 : CpiReady machMem p2 env a :=
    { pointers := hR1.pointers, privileges := hc.invEq ▸ hc.privValidEq ▸ hR1.privileges,
      infos := hc.invEq ▸ hc.infosValidEq ▸ hR1.infos, baseline := hc.baselineNone,
      callee := hc.invEq ▸ Prod.ext (hRc.symm.trans (by simpa [inv] using congrArg Prod.fst hR1.callee)) rfl,
      committed := by rw [← hc.invEq]
                      have hPK : memReadBytes machMem inv.progKeyPtr 32 = memReadBytes irMem inv.progKeyPtr 32 :=
                        (eqReadBytes hAgree hc.inputsVisible.1).symm
                      have hM : cpiModeOf (SvmState.ofMemMeta machMem env) inv =
                          cpiModeOf (SvmState.ofMemMeta irMem env) inv := by
                        simp only [cpiModeOf, SvmState.ofMemMeta, hPK]
                        rfl
                      change (cpiModeOf (SvmState.ofMemMeta machMem env) inv == .committed &&
                        !cpiCommittedWritebackOk machMem p2 inv) = false
                      rw [hM, ← hc.committedEq]
                      exact hR1.committed
      lengths := hc.invEq ▸ hc.dataLensEq ▸ hR1.lengths, budget := hc.invEq ▸ hc.dataIncEq ▸ hR1.budget }
  have hInvEq := hc.invEq
  have ⟨h1, h2, hObs⟩ := invoke_calls_agree (fun _ => priv) (dummyIn priv irMem env) irMem machMem p1 p2 env a
    hR1 hR2 hAgree hProp hInvEq (hInvEq ▸ hc.windowsEq) (hInvEq ▸ hc.dataIncEq)
    (by simp only [cpiReturn, ← hInvEq, hc.retDataEq])
  dsimp only at h1 h2 hObs
  rw [h1] at hCall
  cases hCall
  refine ⟨_, by rw [show cpiHost irMem p1 env (invocation irMem env a) =
                      cpiHost machMem p2 env (invocation machMem env a) from hObs.2.1]
                exact h2, hObs.2.2, fun addr hP => ?_⟩
  have hAny : ((cpiWindows machMem p2 env (invocation machMem env a)).any (·.contains addr)) = false :=
    Bool.eq_false_iff.mpr fun h => by
      obtain ⟨w, hw, hcW⟩ := List.any_eq_true.mp h
      rw [← hInvEq] at hw
      rw [hc.windowsDisjoint w hw addr hP] at hcW
      cases hcW
  simp only [cpiMemory, hAny, Bool.false_eq_true, ↓reduceIte]
/-! ### 4. `defaultCpiHandler_respects_private`, Negative Privacy & `reach_host_spillFrame` -/
theorem defaultCpiHandler_respects_private (priv : Ptr → Prop) : HostRespectsPrivate priv defaultCpiHandler :=
  RuntimeCpiPrivacy.defaultCpiHandler_respects_private priv
theorem arbitrary_cpi_not_private :
    ¬ LowerEffects.Respects (fun a => a = 99) "sol_invoke_signed_c" ∧
    ¬ HostRespectsPrivate (fun a => a = 99) inspectingHost.cpiHandler := by
  refine ⟨invoke_does_not_respect_arbitrary_privacy, fun hResp => ?_⟩
  have hVis : CpiInputsVisible (fun a => a = 99) zeroMemory privateByteMemory
      (invocation zeroMemory inspectingHost emptyCpiArgs) := by
    refine ⟨fun off ho h => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have : (0 + UInt64.ofNat off).toNat = 99 := congrArg UInt64.toNat h
      simp at this
      omega
    · intro _ ho _
      simp [invocation, decodeCpiInvocation, emptyCpiArgs, zeroMemory, memReadU64, memReadU32] at ho
    · intro _ ho _
      simp [invocation, decodeCpiInvocation, emptyCpiArgs, zeroMemory, memReadU64, memReadU32] at ho
    · intro _ hm
      simp [invocation, decodeCpiInvocation, emptyCpiArgs, zeroMemory, memReadU64, memReadU32, decodeCpiMetas] at hm
    · intro _ _ hi
      cases hi
    · intro _ hcs
      simp [invocation, decodeCpiInvocation, emptyCpiArgs, decodeCpiCallerSlots,
        zeroMemory, memReadU64, memReadU32] at hcs
  have hEq := (hResp zeroMemory privateByteMemory _ cpi_private_inputs_agree.1 hVis).1
  simp [inspectingHost, zeroMemory, privateByteMemory] at hEq
def SyscallArgsSafe (priv : Ptr → Prop) (sym : String) (a : Args) (env : Host) (irMem machMem : Memory) : Prop :=
  match sym with
  | "sol_log_64_" => True
  | "sol_memset_" => ∀ addr, priv addr → ¬ MemsetWrites a.1 a.2.2.1 addr
  | "sol_get_clock_sysvar" => a.1 ≠ 0 → a.1.toNat < ACC_MEM_LO.toNat → a.1.toNat % 8 = 0 →
      a.1.toNat + 40 ≤ 2 ^ 64 ∧ BufferSeparated a.1 40 priv
  | "sol_sha256" => ShaValid a.1 a.2.1 a.2.2.1 → SlicesVisible priv (SvmState.ofMemMeta irMem env) a.1 a.2.1.toNat ∧
      a.2.2.1.toNat + 32 ≤ 2 ^ 64 ∧ BufferSeparated a.2.2.1 32 priv
  | "sol_try_find_program_address" =>
      (a.2.2.1 == 0 || a.2.1 > MAX_PDA_SEEDS || (a.2.1 != 0 && (a.1 == 0 || a.1.toNat % 8 != 0))) = false →
      decodeSignerSeedGroup irMem a.1 a.2.1.toNat = decodeSignerSeedGroup machMem a.1 a.2.1.toNat ∧
      BytesVisible priv a.2.2.1 32 ∧ a.2.2.2.1.toNat + 32 ≤ 2 ^ 64 ∧ BufferSeparated a.2.2.2.1 32 priv ∧
      ¬ priv a.2.2.2.2
  | "sol_set_return_data" => a.2.1 ≤ MAX_RETURN_DATA → (a.2.1 = 0 ∨ a.1 ≠ 0) → BytesVisible priv a.1 a.2.1.toNat
  | "sol_get_return_data" => 0 < min a.2.1.toNat env.returnData.length →
      a.1.toNat + min a.2.1.toNat env.returnData.length ≤ 2 ^ 64 ∧
      BufferSeparated a.1 (min a.2.1.toNat env.returnData.length) priv ∧
      a.2.2.1.toNat + 32 ≤ 2 ^ 64 ∧ BufferSeparated a.2.2.1 32 priv
  | "sol_invoke_signed_c" => HostMemoryContract priv env a irMem machMem
  | _ => False
theorem reach_host_spillFrame {cert : FrameLayoutCert} {p : Program} {ec : FuncCert} {hs : List FuncCert} {x : Input}
    (_hLay : checkFrameLayout cert p = true) (_hCert : checkCertFrames cert ec hs = true)
    (hPriv : x.privateRegion = backendPrivate) (hResp : HostRespectsPrivate backendPrivate x.hostState.cpiHandler)
    (hSafe : ∀ f fc d saved dst sym args ss ir env,
      Reach p ec hs x f fc d saved (.stmts (.syscall dst sym args :: ss)) ir env →
      ∀ machMem, MemAgreeOutside backendPrivate ir.mem machMem → HostRespectsPrivate backendPrivate env.cpiHandler →
        SyscallArgsSafe backendPrivate sym (evalCallArgs ir args) env ir.mem machMem) : HostSafe p ec hs x := by
  intro f fc d saved dst sym args ss ir env hr mem rv mem' env' hAg
  rw [hPriv] at hAg ⊢
  have hs := hSafe f fc d saved dst sym args ss ir env hr mem hAg ((reach_host_handlers hr).1 ▸ hResp)
  unfold SyscallArgsSafe at hs
  split at hs
  · exact log64_spillFrame _ _ _ _ _ _ _ _ _ _ _ _ _ hAg
  · exact memset_spillFrame _ _ _ _ _ _ _ _ _ _ _ _ _ hAg hs
  · exact clock_spillFrame _ _ _ _ _ _ _ _ _ hAg hs
  · exact sha256_spillFrame _ _ _ _ _ _ _ _ _ hAg hs
  · exact pda_spillFrame _ _ _ _ _ _ _ _ _ hAg hs
  · exact (returnData_spillFrame _ _ _ _ _ _ _ _ _ hAg).1 hs
  · exact (returnData_spillFrame _ _ _ _ _ _ _ _ _ hAg).2 hs
  · exact invokeSigned_spillFrame _ _ _ _ _ _ _ _ hAg hs
  · exact False.elim hs
/-! ### 5. Concrete Kernel-Checked Witness for `defaultCpiHandler` -/
def hostWitnessEntry : Func :=
  { name := "entry", labelPrefix := "", isEntry := true, params := #[0], stackAllocBytes := 16, nextVReg := 2,
    blocks := #[{ id := 0, stmts := #[.syscall (some 1) "sol_invoke_signed_c" #[0]], term := .ret 1 }] }
def hostWitnessProg : Program := { entry := hostWitnessEntry, helpers := #[], rodata := ByteArray.empty }
def hostWitnessCert : FuncCert :=
  let alloc : AllocResult :=
    { locs := ∅, orderedBlocks := hostWitnessEntry.blocks, totalStackBytes := 16, spillCount := 0,
      usesScratch := false }
  { func := hostWitnessEntry, alloc := alloc, inCert := [], outCert := [] }
def hostWitnessLayout : FrameLayoutCert := { maxDepth := 0, maxFrameBytes := 64, entryRank := 0, helperRanks := [] }
def hostWitnessInput : Input :=
  { ptr := ACC_MEM_LO, initMem := fun _ => 0, initStackSp := STACK_MEM_LO + 4096,
    rodataBase := 0, hostState := SvmState.empty.toMeta, privateRegion := backendPrivate }
private def WitnessLoc (ir : IRState) (loc : Location) : Prop :=
  (loc = .block 0 ∧ ir.vregs 0 = ACC_MEM_LO ∧ ir.mem = fun _ => 0) ∨
  (loc = .stmts [.syscall (some 1) "sol_invoke_signed_c" #[0]] ∧ ir.vregs 0 = ACC_MEM_LO ∧ ir.mem = fun _ => 0) ∨
  loc = .stmts []
private theorem hostWitness_reach {f fc d saved loc ir env}
    (hr : Reach hostWitnessProg hostWitnessCert [] hostWitnessInput f fc d saved loc ir env) :
    f = hostWitnessEntry ∧ WitnessLoc ir loc := by
  induction hr with
  | entry => exact ⟨rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
  | callee _ hh _ _ _ ih | resume _ hh _ _ ih =>
    rcases ih with ⟨rfl, _⟩
    simp [hostWitnessProg, findHelper?] at hh
  | body _ hb ih =>
    rcases ih with ⟨rfl, ⟨h0, hv, hm⟩ | ⟨h1, _⟩ | h2⟩
    all_goals try cases h1
    all_goals try cases h2
    cases h0
    simp [hostWitnessEntry, findBlock?] at hb
    exact ⟨rfl, Or.inr (Or.inl ⟨hb ▸ rfl, hv, hm⟩)⟩
  | plain _ hs ih =>
    rcases ih with ⟨rfl, ⟨h0, _⟩ | ⟨h1, _⟩ | h2⟩
    all_goals try cases h0
    all_goals try cases h2
    cases h1
    cases hs
  | syscall _ _ ih =>
    rcases ih with ⟨rfl, ⟨h0, _⟩ | ⟨h1, _⟩ | h2⟩
    all_goals try cases h0
    all_goals try cases h2
    cases h1
    exact ⟨rfl, Or.inr (Or.inr rfl)⟩
  | jump _ hb _ ht _ _ ih =>
    rcases ih with ⟨rfl, ⟨h0, _⟩ | ⟨h1, _⟩ | h2⟩
    all_goals try cases h1
    all_goals try cases h2
    cases h0
    simp [hostWitnessEntry, findBlock?] at hb
    subst hb
    simp [evalIRTerm] at ht
theorem hostWitness_hostSafe : HostSafe hostWitnessProg hostWitnessCert [] hostWitnessInput := by
  refine reach_host_spillFrame (cert := hostWitnessLayout) (by decide) (by decide) rfl
    (defaultCpiHandler_respects_private _) (fun f fc d saved dst sym args ss ir env hr machMem hAg hEnv => ?_)
  obtain ⟨rfl, ⟨h0, _⟩ | ⟨h1, hV0, hMem0⟩ | h2⟩ := hostWitness_reach hr
  all_goals try cases h0
  all_goals try cases h2
  cases h1
  have hOf : ∀ n : Nat, (UInt64.ofNat n).toNat = n % 2 ^ 64 := fun _ => rfl
  have hAcc : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hZ : (0 : UInt64).toNat = 0 := rfl
  have hAccVis : SpanVis backendPrivate ACC_MEM_LO 40 := fun off ho =>
    backendPrivate_account_visible _ (by rw [UInt64.toNat_add, hAcc, hOf]
                                         omega)
  have hLowVis : SpanVis backendPrivate 0 32 := fun off ho ⟨hLo, _⟩ => by
    rw [UInt64.toNat_add, hZ, hOf] at hLo
    have hStk : STACK_MEM_LO.toNat = 0x200000000 := rfl
    omega
  rw [show evalCallArgs ir #[0] = (ACC_MEM_LO, 0, 0, 0, 0) by simp [evalCallArgs, hV0]]
  rw [hMem0] at hAg ⊢
  have hAcc0 : memReadU64 machMem ACC_MEM_LO = 0 :=
    (eqU64 hAg (vsh0 8 hAccVis)).symm.trans rfl
  have hSlots0 : decodeCpiCallerSlots (fun _ => 0) env.callerSlotOrigDataLens = [] := rfl
  have hSlotsM : decodeCpiCallerSlots machMem env.callerSlotOrigDataLens = [] := by
    simp [decodeCpiCallerSlots, hAcc0]
  exact
    { handler := hEnv, baselineNone := (reach_host_handlers hr).2.2 rfl,
      invEq := by simp only [invocation, decodeCpiInvocation, eqU64 hAg (vsh0 8 hAccVis),
        eqU64 hAg (vsh 8 8 hAccVis), eqU64 hAg (vsh 16 8 hAccVis), eqU64 hAg (vsh 24 8 hAccVis),
        eqU64 hAg (vsh 32 8 hAccVis), hZ, decodeCpiInfos, hSlots0, hSlotsM],
      inputsVisible := ⟨hLowVis, fun _ ho => by simp [invocation, decodeCpiInvocation, memReadU64, memReadU32] at ho,
        fun _ ho => by simp [invocation, decodeCpiInvocation, memReadU64, memReadU32] at ho,
        fun _ hm => by simp [invocation, decodeCpiInvocation, memReadU64, memReadU32, hZ, decodeCpiMetas] at hm,
        fun _ _ hi => by simp [invocation, decodeCpiInvocation, hZ, decodeCpiInfos] at hi,
        fun _ hcs => by simp [invocation, decodeCpiInvocation, hSlots0] at hcs⟩,
      privValidEq := by
        simp [invocation, decodeCpiInvocation, cpiPrivilegesValid, cpiSignerSeedsValid,
          memReadU64, memReadU32, hZ, decodeCpiInfos, hSlots0],
      infosValidEq := by
        simp [invocation, decodeCpiInvocation, cpiAccountInfosValid, cpiActiveInfos, hZ, decodeCpiInfos],
      retDataEq := by rw [← (reach_host_handlers hr).2.1]
                      rfl,
      committedEq := by
        simp [invocation, decodeCpiInvocation, cpiCommittedWritebackOk, cpiLamportsSumDedup,
          cpiActiveInfos, hZ, decodeCpiInfos],
      dataLensEq := by
        simp [invocation, decodeCpiInvocation, cpiDataLensValid, cpiActiveInfos, hZ, decodeCpiInfos],
      dataIncEq := by
        simp [invocation, decodeCpiInvocation, cpiTotalDataIncrease, cpiActiveInfos, hZ, decodeCpiInfos],
      windowsEq := by
        simp [invocation, decodeCpiInvocation, cpiWindows, cpiActiveInfos, hZ, decodeCpiInfos],
      windowsDisjoint := fun w hw => by
        simp [invocation, decodeCpiInvocation, cpiWindows, cpiActiveInfos, hZ, decodeCpiInfos] at hw }
end LeanSVM.Compiler.RuntimeHostSafety
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.RuntimeHostSafety."
