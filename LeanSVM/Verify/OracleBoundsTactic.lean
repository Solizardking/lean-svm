/-
  LeanSVM.Verify.OracleBoundsTactic
  Tier-2 reusable basis-point (`bpsFloor` / `bpsCeil`), clamped-move (`clampMove64`),
  oracle staleness/confidence, worst-of-two spread, and K-slot margin-threshold lemmas
  and tactics (`svm_bps_bound`, `svm_oracle_bound`) over `UInt64` / `Nat`.
  Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only).
-/
import LeanSVM.Verify.TypedMath
import LeanSVM.Verify.UInt64ArithAuto
import LeanSVM.Verify.MathAuto
import LeanSVM.Verify.SharePoolTactic
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace LeanSVM.Verify.OracleBoundsTactic

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.MathAuto LeanSVM.Verify.UInt64ArithAuto LeanSVM.Verify.SharePoolTactic

/-! ### 1. Generic BPS, Clamp, Staleness, Confidence & K-Slot Margin Lemmas -/

section BpsNat

/-- Floor basis-point scaling `⌊amt * bps / 10000⌋`. -/
abbrev bpsFloor (amt bps : Nat) : Nat := amt * bps / 10000
/-- Ceiling basis-point scaling `⌈amt * bps / 10000⌉`. -/
abbrev bpsCeil (amt bps : Nat) : Nat := (amt * bps + 9999) / 10000

theorem nat_add_bps_sub_one (x : Nat) : x + 10000 - 1 = x + 9999 := by omega
theorem bpsFloor_zero_left (b : Nat) : bpsFloor 0 b = 0 := by simp [bpsFloor]
theorem bpsFloor_zero_right (x : Nat) : bpsFloor x 0 = 0 := by simp [bpsFloor]
theorem bpsCeil_zero_left (b : Nat) : bpsCeil 0 b = 0 := by simp [bpsCeil]
theorem bpsCeil_zero_right (x : Nat) : bpsCeil x 0 = 0 := by simp [bpsCeil]
theorem bpsFloor_full (x : Nat) : bpsFloor x 10000 = x := Nat.mul_div_cancel x (by decide)
theorem bpsCeil_full (x : Nat) : bpsCeil x 10000 = x := by
  have h : x * 10000 + 9999 = 10000 * x + 9999 := by omega
  rw [bpsCeil, h, Nat.mul_add_div (by decide), Nat.div_eq_of_lt (by decide), Nat.add_zero]

theorem bpsFloor_le_self {x b : Nat} (hb : b ≤ 10000) : bpsFloor x b ≤ x :=
  floor_mulDiv_le_left hb
theorem bpsCeil_le_self {x b : Nat} (hb : b ≤ 10000) : bpsCeil x b ≤ x := by
  have h := mulDivCeil_le_left (a := x) (b := b) (d := 10000) hb
  simpa [mulDivCeil, ceilMulDiv, ceilDiv, bpsCeil, nat_add_bps_sub_one] using h
theorem bpsFloor_le_bpsCeil (x b : Nat) : bpsFloor x b ≤ bpsCeil x b :=
  (bpsFloor_le_bpsCeil_le_succ x b).1
theorem bpsCeil_le_bpsFloor_add_one (x b : Nat) : bpsCeil x b ≤ bpsFloor x b + 1 :=
  (bpsFloor_le_bpsCeil_le_succ x b).2
theorem bpsFloor_mono {x1 x2 b1 b2 : Nat} (hx : x1 ≤ x2) (hb : b1 ≤ b2) :
    bpsFloor x1 b1 ≤ bpsFloor x2 b2 := LeanSVM.Verify.bpsFloor_mono hx hb
theorem bpsCeil_mono {x1 x2 b1 b2 : Nat} (hx : x1 ≤ x2) (hb : b1 ≤ b2) :
    bpsCeil x1 b1 ≤ bpsCeil x2 b2 := LeanSVM.Verify.bpsCeil_mono hx hb
theorem bpsFloor_mul_le (x b : Nat) : bpsFloor x b * 10000 ≤ x * b :=
  Nat.div_mul_le_self (x * b) 10000
theorem bpsFloor_mul_le_comm (x b : Nat) : 10000 * bpsFloor x b ≤ x * b :=
  Nat.mul_div_le (x * b) 10000
theorem le_bpsCeil_mul (x b : Nat) : x * b ≤ bpsCeil x b * 10000 := by
  have h := le_ceil_mulDiv_mul_right x b 10000 (by decide)
  rwa [nat_add_bps_sub_one] at h

theorem bpsFloor_add_le (x b1 b2 : Nat) :
    bpsFloor x b1 + bpsFloor x b2 ≤ bpsFloor x (b1 + b2) := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 10000)).mpr
  rw [Nat.add_mul, Nat.mul_add]
  exact Nat.add_le_add (bpsFloor_mul_le x b1) (bpsFloor_mul_le x b2)
theorem bpsFloor_add_amt_le (x1 x2 b : Nat) :
    bpsFloor x1 b + bpsFloor x2 b ≤ bpsFloor (x1 + x2) b := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 10000)).mpr
  rw [Nat.add_mul, Nat.add_mul]
  exact Nat.add_le_add (bpsFloor_mul_le x1 b) (bpsFloor_mul_le x2 b)
theorem bps_complement_sum {x b : Nat} (hb : b ≤ 10000) :
    bpsFloor x b + bpsFloor x (10000 - b) ≤ x := (bps_conservation_bounds x b hb).1
theorem bps_complement_ceil_ge {x b : Nat} (hb : b ≤ 10000) :
    x ≤ bpsCeil x b + bpsCeil x (10000 - b) := (bps_conservation_bounds x b hb).2
theorem im_covers_mm_plus_move {n mmBps maxMoveBps imBps : Nat} (h : mmBps + maxMoveBps ≤ imBps) :
    bpsFloor n mmBps + bpsFloor n maxMoveBps ≤ bpsFloor n imBps :=
  Nat.le_trans (bpsFloor_add_le n mmBps maxMoveBps) (bpsFloor_mono (Nat.le_refl n) h)
theorem im_covers_mm_plus_move_ceil {n mmBps maxMoveBps imBps : Nat} (h : mmBps + maxMoveBps ≤ imBps) :
    bpsFloor n mmBps + bpsFloor n maxMoveBps ≤ bpsCeil n imBps :=
  Nat.le_trans (im_covers_mm_plus_move h) (bpsFloor_le_bpsCeil n imBps)
theorem im_ceil_covers_mm_plus_move_slack {n mmBps maxMoveBps imBps : Nat}
    (h : mmBps + maxMoveBps ≤ imBps) :
    bpsCeil n mmBps + bpsCeil n maxMoveBps ≤ bpsCeil n imBps + 2 := by
  have h1 := bpsCeil_le_bpsFloor_add_one n mmBps
  have h2 := bpsCeil_le_bpsFloor_add_one n maxMoveBps
  have h3 := im_covers_mm_plus_move_ceil (n := n) h
  omega

end BpsNat

section OracleClampNat

private theorem step_mul_upper_of_le {prev nxt maxBps : Nat}
    (h : nxt ≤ prev + bpsFloor prev maxBps) : nxt * 10000 ≤ prev * (10000 + maxBps) := by
  calc nxt * 10000
      ≤ (prev + bpsFloor prev maxBps) * 10000 := Nat.mul_le_mul_right 10000 h
    _ = prev * 10000 + bpsFloor prev maxBps * 10000 := Nat.add_mul _ _ _
    _ ≤ prev * 10000 + prev * maxBps := Nat.add_le_add_left (bpsFloor_mul_le prev maxBps) _
    _ = prev * (10000 + maxBps) := (Nat.mul_add prev 10000 maxBps).symm

theorem clampMove_band (prev raw maxMoveBps : Nat) :
    let d := bpsFloor prev maxMoveBps
    prev - d ≤ clampMoveNat prev raw maxMoveBps ∧
    clampMoveNat prev raw maxMoveBps ≤ prev + d ∧
    natAbsDiff (clampMoveNat prev raw maxMoveBps) prev ≤ d := by
  dsimp only [bpsFloor]
  have hAbs := clampMoveNat_absDiff_le prev raw maxMoveBps
  unfold clampMoveNat
  dsimp only
  exact ⟨by omega, by omega, hAbs⟩
theorem clampMove_idempotent_in_band {prev raw maxMoveBps : Nat}
    (hLo : prev - bpsFloor prev maxMoveBps ≤ raw)
    (hHi : raw ≤ prev + bpsFloor prev maxMoveBps) :
    clampMoveNat prev raw maxMoveBps = raw := by
  unfold clampMoveNat
  dsimp only [bpsFloor] at hLo hHi ⊢
  omega
theorem clampMove_lower (prev raw maxMoveBps : Nat) :
    prev - bpsFloor prev maxMoveBps ≤ clampMoveNat prev raw maxMoveBps :=
  (clampMove_band prev raw maxMoveBps).1
theorem clampMove_upper (prev raw maxMoveBps : Nat) :
    clampMoveNat prev raw maxMoveBps ≤ prev + bpsFloor prev maxMoveBps :=
  (clampMove_band prev raw maxMoveBps).2.1
theorem clampMove_diff_le (prev raw maxMoveBps : Nat) :
    natAbsDiff (clampMoveNat prev raw maxMoveBps) prev ≤ bpsFloor prev maxMoveBps :=
  (clampMove_band prev raw maxMoveBps).2.2
theorem clampMove_zero_steps_mul_lower (p : Nat → Nat) (maxMoveBps : Nat) :
    p 0 * (10000 - maxMoveBps) ^ 0 ≤ p 0 * 10000 ^ 0 := by simp
theorem clampMove_step_mul_upper (prev raw maxMoveBps : Nat) :
    clampMoveNat prev raw maxMoveBps * 10000 ≤ prev * (10000 + maxMoveBps) :=
  step_mul_upper_of_le (clampMove_band prev raw maxMoveBps).2.1

theorem clampMove_k_steps_mul_upper (p : Nat → Nat) (maxMoveBps : Nat) :
    ∀ k : Nat, (∀ i, i < k → p (i + 1) ≤ p i + bpsFloor (p i) maxMoveBps) →
      p k * 10000 ^ k ≤ p 0 * (10000 + maxMoveBps) ^ k
  | 0, _ => by simp
  | k + 1, hStep => by
    have hIH := clampMove_k_steps_mul_upper p maxMoveBps k
      (fun i hi => hStep i (Nat.lt_succ_of_lt hi))
    have hLast := step_mul_upper_of_le (hStep k (Nat.lt_succ_self k))
    calc p (k + 1) * 10000 ^ (k + 1)
        = (p (k + 1) * 10000) * 10000 ^ k := by rw [Nat.pow_succ, Nat.mul_comm _ 10000, ← Nat.mul_assoc]
      _ ≤ (p k * (10000 + maxMoveBps)) * 10000 ^ k := Nat.mul_le_mul_right _ hLast
      _ = (p k * 10000 ^ k) * (10000 + maxMoveBps) := by ac_rfl
      _ ≤ (p 0 * (10000 + maxMoveBps) ^ k) * (10000 + maxMoveBps) := Nat.mul_le_mul_right _ hIH
      _ = p 0 * (10000 + maxMoveBps) ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_assoc]

theorem clampMove_k_steps_upper (p : Nat → Nat) (maxMoveBps k : Nat)
    (hStep : ∀ i, i < k → p (i + 1) ≤ p i + bpsFloor (p i) maxMoveBps) :
    p k ≤ p 0 * (10000 + maxMoveBps) ^ k / 10000 ^ k :=
  (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < 10000))).mpr
    (clampMove_k_steps_mul_upper p maxMoveBps k hStep)

theorem clampMove_k_steps_mul_lower (p : Nat → Nat) (maxMoveBps : Nat) (hBps : maxMoveBps ≤ 10000) :
    ∀ k : Nat, (∀ i, i < k → p i - bpsFloor (p i) maxMoveBps ≤ p (i + 1)) →
      p 0 * (10000 - maxMoveBps) ^ k ≤ p k * 10000 ^ k
  | 0, _ => by simp
  | k + 1, hStep => by
    have hIH := clampMove_k_steps_mul_lower p maxMoveBps hBps k
      (fun i hi => hStep i (Nat.lt_succ_of_lt hi))
    have hLast : p k * (10000 - maxMoveBps) ≤ p (k + 1) * 10000 := by
      have h1 := Nat.mul_le_mul_right 10000 (hStep k (Nat.lt_succ_self k))
      have h2 := bpsFloor_mul_le (p k) maxMoveBps
      have hSub := Nat.mul_sub_left_distrib (p k) 10000 maxMoveBps
      have hSub2 := Nat.mul_sub_right_distrib (p k) (bpsFloor (p k) maxMoveBps) 10000
      omega
    calc p 0 * (10000 - maxMoveBps) ^ (k + 1)
        = (p 0 * (10000 - maxMoveBps) ^ k) * (10000 - maxMoveBps) := by rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ (p k * 10000 ^ k) * (10000 - maxMoveBps) := Nat.mul_le_mul_right _ hIH
      _ = (p k * (10000 - maxMoveBps)) * 10000 ^ k := by ac_rfl
      _ ≤ (p (k + 1) * 10000) * 10000 ^ k := Nat.mul_le_mul_right _ hLast
      _ = p (k + 1) * 10000 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_right_comm, Nat.mul_assoc]

theorem staleness_window_mono {nowSlot pubSlot maxAge1 maxAge2 : Nat}
    (hFresh : nowSlot - pubSlot ≤ maxAge1) (hAge : maxAge1 ≤ maxAge2) :
    nowSlot - pubSlot ≤ maxAge2 := Nat.le_trans hFresh hAge
theorem staleness_slot_mono {nowSlot pub1 pub2 maxAge : Nat}
    (hPub : pub1 ≤ pub2) (hFresh : nowSlot - pub1 ≤ maxAge) :
    nowSlot - pub2 ≤ maxAge := by omega
theorem confidence_ratio_le_band {price conf maxConfBps : Nat}
    (hConf : conf * 10000 ≤ price * maxConfBps) : conf ≤ bpsFloor price maxConfBps :=
  (Nat.le_div_iff_mul_le (by decide : 0 < 10000)).mpr hConf
theorem confidence_band_le_ratio {price conf maxConfBps : Nat}
    (hConf : conf ≤ bpsFloor price maxConfBps) : conf * 10000 ≤ price * maxConfBps :=
  Nat.le_trans (Nat.mul_le_mul_right 10000 hConf) (bpsFloor_mul_le price maxConfBps)
theorem confidence_band_mono {price1 price2 conf1 conf2 b1 b2 : Nat}
    (hConf : conf1 ≤ bpsFloor price1 b1) (hc : conf2 ≤ conf1)
    (hp : price1 ≤ price2) (hb : b1 ≤ b2) : conf2 ≤ bpsFloor price2 b2 :=
  Nat.le_trans hc (Nat.le_trans hConf (bpsFloor_mono hp hb))
theorem worstOfTwo_bounds (a b pad : Nat) :
    min a b - pad ≤ a ∧ min a b - pad ≤ b ∧
    a ≤ max a b + pad ∧ b ≤ max a b + pad ∧ min a b - pad ≤ max a b + pad := by omega
theorem worstOfTwo_spread_le {a b spread : Nat} (hDiff : natAbsDiff a b ≤ spread) :
    max a b - min a b ≤ spread := by
  rw [natAbsDiff_eq] at hDiff
  omega

end OracleClampNat

/-! ### 2. `UInt64` ↔ `Nat` Oracle & BPS Bridges -/

section BridgesU64

theorem clampMove64_nat {oldP newP maxBps q : UInt64} {s s' : SvmState}
    (hSp : 8 ≤ s.stackSp.toNat) (h : clampMove64 oldP newP maxBps s = .ok q s') :
    natAbsDiff q.toNat oldP.toNat ≤ bpsFloor oldP.toNat maxBps.toNat ∧
    oldP.toNat - bpsFloor oldP.toNat maxBps.toNat ≤ q.toNat ∧
    q.toNat ≤ oldP.toNat + bpsFloor oldP.toNat maxBps.toNat ∧
    q.toNat * 10000 ≤ oldP.toNat * (10000 + maxBps.toNat) := by
  unfold clampMove64 at h
  rcases (bind_ok_iff ..).mp h with ⟨d, s1, hmd, hret⟩
  rcases (pure_ok_iff ..).mp hret with ⟨rfl, rfl⟩
  obtain ⟨hd, _⟩ := mulDiv64_nat hSp hmd
  rw [show BPS_SCALE.toNat = 10000 by decide] at hd
  have hq : (minU64 (satAdd64 oldP d) (maxU64 (satSub64 oldP d) newP)).toNat =
      min (min (2 ^ 64 - 1) (oldP.toNat + d.toNat)) (max (oldP.toNat - d.toNat) newP.toNat) := by
    rw [minU64_toNat, satAdd64_toNat, maxU64_toNat, satSub64_toNat]
  have hOldLt : oldP.toNat ≤ 2 ^ 64 - 1 := Nat.le_pred_of_lt oldP.toNat_lt
  have hLo : oldP.toNat - bpsFloor oldP.toNat maxBps.toNat ≤
      (minU64 (satAdd64 oldP d) (maxU64 (satSub64 oldP d) newP)).toNat := by
    rw [hq, bpsFloor, ← hd]
    omega
  have hHi : (minU64 (satAdd64 oldP d) (maxU64 (satSub64 oldP d) newP)).toNat ≤
      oldP.toNat + bpsFloor oldP.toNat maxBps.toNat := by
    rw [hq, bpsFloor, ← hd]
    omega
  refine ⟨?_, hLo, hHi, step_mul_upper_of_le hHi⟩
  rw [natAbsDiff_eq]
  omega

theorem bpsFloor64_nat {amt bps q : UInt64} {s s' : SvmState}
    (hSp : 8 ≤ s.stackSp.toNat) (h : bpsFloor64 amt bps s = .ok q s') :
    q.toNat = bpsFloor amt.toNat bps.toNat ∧ q.toNat * 10000 ≤ amt.toNat * bps.toNat := by
  obtain ⟨hEq, _⟩ := mulDiv64_nat hSp h
  rw [show BPS_SCALE.toNat = 10000 by decide] at hEq
  exact ⟨hEq, hEq ▸ bpsFloor_mul_le amt.toNat bps.toNat⟩

theorem bpsCeil64_nat {amt bps q : UInt64} {s s' : SvmState}
    (hSp : 8 ≤ s.stackSp.toNat) (h : bpsCeil64 amt bps s = .ok q s') :
    q.toNat = bpsCeil amt.toNat bps.toNat ∧ amt.toNat * bps.toNat ≤ q.toNat * 10000 := by
  obtain ⟨hEq, _⟩ := mulDiv64Ceil_nat hSp h
  rw [show BPS_SCALE.toNat = 10000 by decide, nat_add_bps_sub_one] at hEq
  exact ⟨hEq, hEq ▸ le_bpsCeil_mul amt.toNat bps.toNat⟩

theorem worstOfTwo_u64_bounds (a b pad : UInt64) :
    (satSub64 (minU64 a b) pad).toNat ≤ a.toNat ∧
    (satSub64 (minU64 a b) pad).toNat ≤ b.toNat ∧
    a.toNat ≤ max a.toNat b.toNat + pad.toNat ∧
    b.toNat ≤ max a.toNat b.toNat + pad.toNat ∧
    (satSub64 (minU64 a b) pad).toNat ≤ max a.toNat b.toNat + pad.toNat := by
  rw [satSub64_toNat, minU64_toNat]
  omega

end BridgesU64

/-! ### 3. Pure `TacticM` Exported Tactics `svm_bps_bound` and `svm_oracle_bound` -/

section Tactics
open Lean Elab Tactic Meta

private def isArithType (ty : Expr) : Bool :=
  ty.isConstOf ``Nat || ty.isConstOf ``UInt64 || ty.isConstOf ``Int

private partial def stripMetaLets : Expr → Expr
  | .mdata _ e => stripMetaLets e
  | .letE _ _ v b _ => stripMetaLets (b.instantiate1 v)
  | e => e

private partial def isOracleArithTarget (e : Expr) : Bool :=
  let e := stripMetaLets e
  match e.getAppFn.constName? with
  | some ``LE.le | some ``LT.lt | some ``GE.ge | some ``GT.gt => true
  | some ``And =>
    e.getAppArgs.size == 2 &&
      isOracleArithTarget e.getAppArgs[0]! && isOracleArithTarget e.getAppArgs[1]!
  | some ``Eq => e.getAppArgs.size == 3 && isArithType e.getAppArgs[0]!
  | _ => false

private def closeSideGoal (g : MVarId) : TacticM Bool := do
  if ← withTransparency .reducible g.assumptionCore then return true
  let origGoals ← getGoals
  let saved ← saveState
  try
    setGoals [g]
    evalTactic (← `(tactic| first | rfl | omega | ac_rfl))
    if (← getGoals).isEmpty then setGoals origGoals
    else
      restoreState saved
      return false
    return true
  catch _ =>
    restoreState saved
    return false

private def tryApplyOracleLemma (nm : Name) : TacticM Bool := do
  let saved ← saveState
  try
    let subgoals ← withTransparency .reducible <|
      (← getMainGoal).apply (← mkConstWithFreshMVarLevels nm)
    for g in subgoals do
      if !(← g.isAssigned) && (← g.withContext (isProp (← g.getType))) then
        unless ← closeSideGoal g do
          restoreState saved
          return false
    for g in subgoals do
      if !(← g.isAssigned) then
        restoreState saved
        return false
    replaceMainGoal []
    return true
  catch _ =>
    restoreState saved
    return false

private def bpsLemmas : Array Name := #[
  ``bpsFloor_le_self, ``bpsCeil_le_self, ``bpsFloor_le_bpsCeil, ``bpsCeil_le_bpsFloor_add_one,
  ``bpsFloor_mono, ``bpsCeil_mono, ``bpsFloor_mul_le, ``bpsFloor_mul_le_comm, ``le_bpsCeil_mul,
  ``bpsFloor_add_le, ``bpsFloor_add_amt_le, ``bps_complement_sum, ``bps_complement_ceil_ge,
  ``im_covers_mm_plus_move, ``im_covers_mm_plus_move_ceil, ``im_ceil_covers_mm_plus_move_slack,
  ``clampMove_lower, ``clampMove_upper, ``clampMove_diff_le,
  ``clampMove_idempotent_in_band, ``clampMove_step_mul_upper, ``staleness_window_mono,
  ``staleness_slot_mono, ``confidence_ratio_le_band, ``confidence_band_le_ratio,
  ``confidence_band_mono, ``worstOfTwo_spread_le, ``bpsFloor_zero_left, ``bpsFloor_zero_right,
  ``bpsCeil_zero_left, ``bpsCeil_zero_right, ``bpsFloor_full, ``bpsCeil_full
]

private def powLemmas : Array Name := #[
  ``clampMove_zero_steps_mul_lower,
  ``clampMove_k_steps_upper, ``clampMove_k_steps_mul_upper, ``clampMove_k_steps_mul_lower
]

private def hasOracleDivLike (e : Expr) : Bool :=
  (e.find? fun t =>
    t.isAppOf ``HDiv.hDiv || t.isAppOf ``bpsFloor || t.isAppOf ``bpsCeil ||
    t.isAppOf ``clampMoveNat || t.isAppOf ``natAbsDiff).isSome

private def rewriteBpsEqsInTarget : TacticM Unit := withMainContext do
  let mut eqs : Array Expr := #[]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let some (_, lhs, rhs) := (← instantiateMVars decl.type).eq? | continue
    let isAtom := lhs.isFVar || lhs.isAppOfArity ``UInt64.toNat 1
    if isAtom && hasOracleDivLike rhs && (rhs.find? (· == lhs)).isNone then
      eqs := eqs.push decl.toExpr
  for _ in [0:2] do
    for eqPf in eqs do
      let saved ← saveState
      try
        let r ← (← getMainGoal).rewrite (← getMainTarget) eqPf
        replaceMainGoal [← (← getMainGoal).replaceTargetEq r.eNew r.eqProof]
      catch _ => restoreState saved

private def runBpsAtom : TacticM Bool := withMainContext do
  if (← getGoals).isEmpty then return true
  unless isOracleArithTarget (← instantiateMVars (← getMainTarget)) do return false
  if ← (← getMainGoal).assumptionCore then
    replaceMainGoal []
    return true
  evalTactic (← `(tactic| simp -failIfUnchanged only [ge_iff_le, gt_iff_lt, nat_add_bps_sub_one]))
  if (← getGoals).isEmpty then return true
  rewriteBpsEqsInTarget
  if ((← instantiateMVars (← getMainTarget)).find? fun t => t.isAppOf ``HPow.hPow).isSome then
    for nm in powLemmas do
      if ← tryApplyOracleLemma nm then return true
  for nm in bpsLemmas do
    if ← tryApplyOracleLemma nm then return true
  return false

private partial def runBpsAll : TacticM Bool := do
  if (← getGoals).isEmpty then return true
  let saved ← saveState
  try
    let tgt := stripMetaLets (← instantiateMVars (← getMainTarget))
    unless isOracleArithTarget tgt do
      restoreState saved
      return false
    if tgt.isAppOfArity ``And 2 then
      evalTactic (← `(tactic| constructor))
      for g in ← getGoals do
        setGoals [g]
        unless ← runBpsAll do
          restoreState saved
          return false
      setGoals []
      return true
    if ← runBpsAtom then return true
    restoreState saved
    return false
  catch _ =>
    restoreState saved
    return false

/-- Close basis-point floor/ceil, complement, monotonicity, `im ≥ mm + move`, confidence-band,
    and K-slot clamp-move inequalities in one line. -/
elab "svm_bps_bound" : tactic => focus do
  if (← getGoals).isEmpty then return
  let saved ← saveState
  unless isOracleArithTarget (← instantiateMVars (← getMainTarget)) do
    restoreState saved
    throwError "svm_bps_bound: goal is not a BPS or arithmetic inequality/equality"
  unless ← runBpsAll do
    restoreState saved
    throwError "svm_bps_bound: goal does not match a BPS or oracle bound rule"

private def proveNatBound? (prop : Expr) : TacticM (Option Expr) := do
  if let some id ← findLocalDeclWithType? prop then return some (mkFVar id)
  let saved ← saveState
  let goal ← mkFreshExprSyntheticOpaqueMVar prop
  try
    let rest ← Tactic.run goal.mvarId! do
      evalTactic (← `(tactic| simp -failIfUnchanged only
        [MathSpecs.StackRoom, UInt64.le_iff_toNat_le, UInt64.reduceToNat] at *))
      if !(← getGoals).isEmpty then evalTactic (← `(tactic| omega))
    if rest.isEmpty then
      let pf ← instantiateMVars goal
      if !pf.hasSorry && !pf.hasMVar then return some pf
    restoreState saved
    return none
  catch _ =>
    restoreState saved
    return none
private partial def projAnd (pf ty : Expr) : Array Expr :=
  if ty.isAppOfArity ``And 2 then
    #[mkProj ``And 0 pf] ++ projAnd (mkProj ``And 1 pf) ty.appArg!
  else #[pf]
private def addFactIfNew (seen : Std.HashSet Expr) (hs : Array Hypothesis) (pf : Expr) :
    TacticM (Std.HashSet Expr × Array Hypothesis) := do
  let ty ← inferType pf
  if seen.contains ty then return (seen, hs)
  return (seen.insert ty, hs.push { userName := ← mkFreshUserName `horc, type := ty, value := pf })
private def extractOracleFacts : TacticM Unit := withMainContext do
  let mut seen : Std.HashSet Expr := {}
  for decl in ← getLCtx do seen := seen.insert decl.type
  let mut hs : Array Hypothesis := #[]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let some (_, lhs, rhs) := decl.type.eq? | continue
    unless rhs.isAppOf ``SvmStep.ok do continue
    let .const op _ := lhs.getAppFn | continue
    let lemma? : Option Name := match op with
      | ``LeanSVM.Verify.clampMove64 => some ``clampMove64_nat
      | ``LeanSVM.Verify.bpsFloor64 => some ``bpsFloor64_nat
      | ``LeanSVM.Verify.bpsCeil64 => some ``bpsCeil64_nat
      | _ => none
    let some nm := lemma? | continue
    let roomTy := mkNatLE (mkNatLit 8)
      (mkApp (mkConst ``UInt64.toNat) (mkApp (mkConst ``SvmState.stackSp) lhs.appArg!))
    let some room ← proveNatBound? roomTy | continue
    let pf ← withTransparency .default <| mkAppM nm #[room, decl.toExpr]
    for f in projAnd pf (← inferType pf) do (seen, hs) ← addFactIfNew seen hs f
  unless hs.isEmpty do replaceMainGoal [(← (← getMainGoal).assertHypotheses hs).2]
private partial def closeNormOracleGoals : TacticM Bool := do
  let gs ← getGoals
  if gs.isEmpty then return true
  for g in gs do
    setGoals [g]
    if (← instantiateMVars (← getMainTarget)).isAppOfArity ``And 2 then
      evalTactic (← `(tactic| constructor))
      unless ← closeNormOracleGoals do return false
    else if ← runBpsAll then continue
    else
      let closed ← try
        evalTactic (← `(tactic| omega))
        pure (← getGoals).isEmpty
      catch _ => pure false
      unless closed do return false
  setGoals []
  return true

/-- Normalize `UInt64` oracle staleness, confidence, `clampMove64`, `bpsFloor64`/`bpsCeil64`,
    and worst-of-two goals via `svm_u64_norm` + `svm_bps_bound` + `omega`. -/
elab "svm_oracle_bound" : tactic => focus do
  if (← getGoals).isEmpty then return
  let saved ← saveState
  try
    unless isOracleArithTarget (← instantiateMVars (← getMainTarget)) do
      restoreState saved
      throwError "svm_oracle_bound: goal is not an oracle or arithmetic inequality/equality"
    if ← runBpsAll then return
    extractOracleFacts
    evalTactic (← `(tactic| simp -failIfUnchanged only
      [MathAuto.le_iff_toNat, MathAuto.lt_iff_toNat, minU64_toNat, maxU64_toNat,
       satSub64_toNat, satAdd64_toNat, nat_add_bps_sub_one] at *))
    if (← getGoals).isEmpty then return
    evalTactic (← `(tactic| svm_u64_norm))
    if (← getGoals).isEmpty then return
    evalTactic (← `(tactic| simp -failIfUnchanged (discharger := first | assumption | omega) only
      [minU64_toNat, maxU64_toNat, satSub64_toNat, satAdd64_toNat,
       Nat.mod_eq_of_lt, nat_add_bps_sub_one, ge_iff_le, gt_iff_lt] at *))
    if (← getGoals).isEmpty then return
    if ← closeNormOracleGoals then return
    restoreState saved
    throwError "svm_oracle_bound: could not close oracle/BPS bound goal"
  catch e =>
    restoreState saved
    throw e

end Tactics

/-! ### 4. Self-Contained Synthetic Benchmarks (`< 20k` Heartbeats) & Negative Regression -/

namespace SelfTest

open Lean Elab Tactic in
local elab "check_oracle_budget " name:str tac:tacticSeq : tactic => do
  let start ← IO.getNumHeartbeats
  evalTactic tac
  let used := (← IO.getNumHeartbeats) - start
  if used ≥ 20000 * 1000 then
    throwError "{name.getString} used {used / 1000} heartbeats (limit: 20000)"
  logInfo m!"{name.getString}: {used / 1000} heartbeats"

private theorem bench_kslot_clamp_margin_and_confidence
    (p : Nat → Nat) (k notional mmBps maxMoveBps imBps nowSlot pubSlot maxAge1 maxAge2 : Nat)
    (oldP rawP maxMove64 clampedP conf64 maxConf64 : UInt64) (s s1 : SvmState)
    (hSp : 8 ≤ s.stackSp.toNat)
    (hClamp : clampMove64 oldP rawP maxMove64 s = .ok clampedP s1)
    (hStep : ∀ i, i < k → p (i + 1) ≤ p i + bpsFloor (p i) maxMoveBps)
    (hMargin : mmBps + maxMoveBps ≤ imBps)
    (hFresh : nowSlot - pubSlot ≤ maxAge1) (hAge : maxAge1 ≤ maxAge2)
    (hConfRatio : conf64.toNat * 10000 ≤ clampedP.toNat * maxConf64.toNat) :
    p k ≤ p 0 * (10000 + maxMoveBps) ^ k / 10000 ^ k ∧
    bpsFloor notional mmBps + bpsFloor notional maxMoveBps ≤ bpsFloor notional imBps ∧
    nowSlot - pubSlot ≤ maxAge2 ∧
    clampedP.toNat ≤ oldP.toNat + bpsFloor oldP.toNat maxMove64.toNat ∧
    conf64.toNat ≤ bpsFloor clampedP.toNat maxConf64.toNat := by
  check_oracle_budget "Benchmark 1: K-slot clamp + margin + confidence (svm_oracle_bound)" svm_oracle_bound
private theorem bench_worstOfTwo_amm_ref_and_bps_fee
    (oracleP ammP pad feeBps feeOut : UInt64) (s s1 : SvmState)
    (hSp : 8 ≤ s.stackSp.toNat) (hBps : feeBps.toNat ≤ 10000)
    (hFee : bpsFloor64 (maxU64 oracleP ammP) feeBps s = .ok feeOut s1)
    (hNoOv : max oracleP.toNat ammP.toNat + pad.toNat < 2 ^ 64) :
    (satSub64 (minU64 oracleP ammP) pad).toNat ≤ oracleP.toNat ∧
    oracleP.toNat ≤ (maxU64 oracleP ammP + pad).toNat ∧
    (satSub64 (minU64 oracleP ammP) pad).toNat ≤ (maxU64 oracleP ammP + pad).toNat ∧
    feeOut.toNat ≤ (maxU64 oracleP ammP).toNat ∧
    bpsFloor (maxU64 oracleP ammP).toNat feeBps.toNat +
      bpsFloor (maxU64 oracleP ammP).toNat (10000 - feeBps.toNat) ≤
      (maxU64 oracleP ammP).toNat := by
  check_oracle_budget "Benchmark 2: Worst-of-two AMM ref + BPS fee (svm_oracle_bound)" svm_oracle_bound
private theorem bench_bps_margin_one_liner (notional mmBps maxMoveBps imBps : Nat)
    (h : mmBps + maxMoveBps ≤ imBps) :
    bpsFloor notional mmBps + bpsFloor notional maxMoveBps ≤ bpsCeil notional imBps := by
  check_oracle_budget "Benchmark 3: IM >= MM + move one-liner (svm_bps_bound)" svm_bps_bound

/-- Negative regression: reject `True`, `String` equality, and unprovable goals, and preserve
    sibling goals when called inside `constructor`. -/
example (_a _b : Nat) (_s1 _s2 : String) (hEq : _s1 = _s2) (x : Nat) :
    bpsFloor x 250 ≤ x ∧ _s1 = _s2 := by
  fail_if_success (have _ : True := by svm_bps_bound)
  fail_if_success (have _ : True := by svm_oracle_bound)
  fail_if_success (have _ : _s1 = _s2 := by svm_bps_bound)
  fail_if_success (have _ : _s1 = _s2 := by svm_oracle_bound)
  fail_if_success (have _ : _a ≤ _b := by svm_bps_bound)
  fail_if_success (have _ : _a ≤ _b := by svm_oracle_bound)
  constructor
  · svm_bps_bound
  · guard_target = _s1 = _s2
    exact hEq

end SelfTest

end LeanSVM.Verify.OracleBoundsTactic

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.OracleBoundsTactic."
