/-
  LeanSVM.Verify.SharePoolTactic
  Tier-2 reusable share-pool, ERC-4626 virtual-offset, directed-rounding (`mulDiv64` /
  `mulDiv64Ceil`), non-dilution, donation-immunity, and delayed-exit receipt cap arithmetic
  lemmas and tactics (`svm_share_round`, `svm_share_math`) over `UInt64` / `Nat`.
  Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only).
-/
import LeanSVM.Verify.SharePoolMath
import LeanSVM.Verify.SharePoolAuto
import LeanSVM.Verify.QueueDrainAuto
import LeanSVM.Verify.UInt64ArithAuto
import LeanSVM.Verify.MathAuto
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace LeanSVM.Verify.SharePoolTactic

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.MathAuto LeanSVM.Verify.UInt64ArithAuto
open LeanSVM.Verify.SharePoolMath LeanSVM.Verify.SharePoolAuto LeanSVM.Verify.QueueDrainAuto

/-! ### 1. Directed-Rounding, Non-Dilution & Delayed-Exit `Nat` Lemmas -/

section RoundingNat

theorem floor_mulDiv_mul_le_left (a b c : Nat) : c * (a * b / c) ≤ a * b :=
  Nat.mul_div_le (a * b) c
theorem floor_mulDiv_mul_le_right (a b c : Nat) : (a * b / c) * c ≤ a * b :=
  Nat.div_mul_le_self (a * b) c
theorem le_ceil_mulDiv_mul_left (a b c : Nat) (hc : 0 < c) :
    a * b ≤ c * ((a * b + c - 1) / c) := by
  rw [Nat.mul_comm c]
  exact ceilMulDiv_mul_ge a b c hc
theorem le_ceil_mulDiv_mul_right (a b c : Nat) (hc : 0 < c) :
    a * b ≤ ((a * b + c - 1) / c) * c := ceilMulDiv_mul_ge a b c hc
theorem le_mul_ceilDiv (n c : Nat) (hc : 0 < c) : n ≤ c * ceilDiv n c := by
  rw [Nat.mul_comm c]
  exact le_ceilDiv_mul n c hc
theorem floor_mulDiv_le_of_le_mul {a b c k : Nat} (h : a * b ≤ k * c) : a * b / c ≤ k := by
  apply Nat.div_le_of_le_mul
  rw [Nat.mul_comm c k]
  exact h
theorem floor_mulDiv_le_of_le_mul_comm {a b c k : Nat} (h : a * b ≤ c * k) : a * b / c ≤ k :=
  Nat.div_le_of_le_mul h
theorem le_floor_mulDiv_of_mul_le {a b c k : Nat} (hc : 0 < c) (h : k * c ≤ a * b) :
    k ≤ a * b / c := (Nat.le_div_iff_mul_le hc).mpr h
theorem le_floor_mulDiv_of_mul_le_comm {a b c k : Nat} (hc : 0 < c) (h : c * k ≤ a * b) :
    k ≤ a * b / c := by
  apply (Nat.le_div_iff_mul_le hc).mpr
  rw [Nat.mul_comm k c]
  exact h
theorem floor_mulDiv_le_left {a b c : Nat} (hb : b ≤ c) : a * b / c ≤ a :=
  floor_mulDiv_le_of_le_mul (Nat.mul_le_mul_left a hb)
theorem floor_mulDiv_le_right {a b c : Nat} (ha : a ≤ c) : a * b / c ≤ b := by
  apply floor_mulDiv_le_of_le_mul
  rw [Nat.mul_comm b c]
  exact Nat.mul_le_mul_right b ha
theorem floor_mulDiv_le_ceil (a b c : Nat) (hc : 0 < c) : a * b / c ≤ (a * b + c - 1) / c :=
  floorMulDiv_le_ceilMulDiv a b c hc
theorem ceil_mulDiv_le_floor_add_one (a b c : Nat) (hc : 0 < c) :
    (a * b + c - 1) / c ≤ a * b / c + 1 := (ceilMulDiv_sub_floorMulDiv_le_one a b c hc).2
theorem floor_mulDiv_mono {a1 a2 b1 b2 c : Nat} (ha : a1 ≤ a2) (hb : b1 ≤ b2) :
    a1 * b1 / c ≤ a2 * b2 / c := Nat.div_le_div_right (Nat.mul_le_mul ha hb)
theorem floor_mulDiv_ratio_mono {b a1 c1 a2 c2 : Nat}
    (hc1 : 0 < c1) (hc2 : 0 < c2) (hRat : a1 * c2 ≤ a2 * c1) :
    b * a1 / c1 ≤ b * a2 / c2 := by
  rw [Nat.le_div_iff_mul_le hc2]
  apply Nat.le_of_mul_le_mul_right _ hc1
  calc b * a1 / c1 * c2 * c1
      = (b * a1 / c1 * c1) * c2 := by ac_rfl
    _ ≤ (b * a1) * c2 := Nat.mul_le_mul_right c2 (Nat.div_mul_le_self _ _)
    _ = b * (a1 * c2) := by ac_rfl
    _ ≤ b * (a2 * c1) := Nat.mul_le_mul_left b hRat
    _ = b * a2 * c1 := by ac_rfl

theorem deposit_ratio_non_dilutive (a S nav : Nat) :
    nav * (S + a * S / nav) ≤ (nav + a) * S := (deposit_floor_nonDilutive (Nat.le_refl nav) rfl).2
theorem withdraw_ratio_non_dilutive {sh S nav : Nat} (hSh : sh ≤ S) :
    nav * (S - sh) ≤ (nav - sh * nav / S) * S := withdraw_floor_nonDilutive hSh rfl
theorem withdraw_capped_ratio_non_dilutive {sh S nav out : Nat}
    (hSh : sh ≤ S) (hOut : out ≤ sh * nav / S) :
    nav * (S - sh) ≤ (nav - out) * S := withdraw_capped_nonDilutive hSh hOut
theorem ceil_burn_ratio_non_dilutive {out S nav : Nat} (hNav : 0 < nav) :
    nav * (S - (out * S + nav - 1) / nav) ≤ (nav - out) * S := withdraw_ceilBurn_nonDilutive hNav rfl
theorem roundtrip_floor_le {a S nav : Nat} (hS : 0 < S) :
    (a * S / nav) * (nav + a) / (S + a * S / nav) ≤ a := by
  by_cases hN : nav = 0
  · subst hN
    simp only [Nat.div_zero, Nat.zero_mul, Nat.zero_div, Nat.zero_le]
  · exact floor_mint_postDeposit_redeem_le hS (Nat.pos_of_ne_zero hN)
theorem roundtrip_fixed_le {a S nav : Nat} (hS : 0 < S) : (a * S / nav) * nav / S ≤ a := by
  by_cases hN : nav = 0
  · subst hN
    simp only [Nat.div_zero, Nat.zero_mul, Nat.zero_div, Nat.zero_le]
  · exact floor_mint_redeem_roundtrip_le hS (Nat.pos_of_ne_zero hN)
theorem min_live_cap_mono {burn nav0 S0 nav1 S1 cap0 cap1 : Nat}
    (hS0 : 0 < S0) (hS1 : 0 < S1) (hRat : nav0 * S1 ≤ nav1 * S0) (hCap : cap0 ≤ cap1) :
    min (burn * nav0 / S0) cap0 ≤ min (burn * nav1 / S1) cap1 := by
  have hLive := floor_mulDiv_ratio_mono (b := burn) hS0 hS1 hRat
  omega
theorem min_live_cap_le_nav {burn S nav cap : Nat} (hBurn : burn ≤ S) :
    min (burn * nav / S) cap ≤ nav := by
  have hLive : burn * nav / S ≤ nav := floor_mulDiv_le_right hBurn
  omega
theorem min_live_cap_non_dilutive {burn S nav cap : Nat} (hBurn : burn ≤ S) :
    nav * (S - burn) ≤ (nav - min (burn * nav / S) cap) * S :=
  withdraw_capped_nonDilutive hBurn (Nat.min_le_left _ _)

end RoundingNat

/-! ### 2. Unified `UInt64` ↔ `Nat` Share-Pool, Donation & Delayed-Exit Bridges -/

section BridgesU64

theorem toNat_sub_minU64_eq {a b c : UInt64} (h : b.toNat ≤ a.toNat) :
    (a - minU64 b c).toNat = a.toNat - min b.toNat c.toNat := by
  rw [toNat_sub_eq (Nat.le_trans (minU64_le_left_toNat b c) h), minU64_toNat]
theorem mintShares64_nat {vS vA a S A m : UInt64} {s s' : SvmState}
    (hSp : 8 ≤ s.stackSp.toNat) (h : mintShares64 vS vA a S A s = .ok m s') :
    m.toNat = mintShares ⟨vS.toNat, vA.toNat⟩ a.toNat S.toNat A.toNat ∧
    S.toNat + vS.toNat < 2 ^ 64 ∧ A.toNat + vA.toNat < 2 ^ 64 ∧ 0 < A.toNat + vA.toNat := by
  have hOk := (mintShares64_no_overflow_iff vS vA a S A m s hSp).mp ⟨s', h⟩
  exact ⟨hOk.2.2.2.2, hOk.1, hOk.2.1, hOk.2.2.1⟩
theorem redeemAssets64_nat {vS vA sh S A out : UInt64} {s s' : SvmState}
    (hSp : 8 ≤ s.stackSp.toNat) (h : redeemAssets64 vS vA sh S A s = .ok out s') :
    out.toNat = redeemAssets ⟨vS.toNat, vA.toNat⟩ sh.toNat S.toNat A.toNat ∧
    S.toNat + vS.toNat < 2 ^ 64 ∧ A.toNat + vA.toNat < 2 ^ 64 ∧ 0 < S.toNat + vS.toNat := by
  have hOk := (redeemAssets64_no_overflow_iff vS vA sh S A out s hSp).mp ⟨s', h⟩
  exact ⟨hOk.2.2.2.2, hOk.1, hOk.2.1, hOk.2.2.1⟩
theorem burnSharesForAssets64_nat {vS vA a S A burn : UInt64} {s s' : SvmState}
    (hSp : 8 ≤ s.stackSp.toNat) (h : burnSharesForAssets64 vS vA a S A s = .ok burn s') :
    burn.toNat = burnSharesForAssets ⟨vS.toNat, vA.toNat⟩ a.toNat S.toNat A.toNat ∧
    S.toNat + vS.toNat < 2 ^ 64 ∧ A.toNat + vA.toNat < 2 ^ 64 ∧ 0 < A.toNat + vA.toNat := by
  have hOk := (burnSharesForAssets64_no_overflow_iff vS vA a S A burn s hSp).mp ⟨s', h⟩
  exact ⟨hOk.2.2.2.2, hOk.1, hOk.2.1, hOk.2.2.1⟩

theorem mintShares_le_exact {deposit S nav m : UInt64} {s s' : SvmState}
    (hSp : 8 ≤ s.stackSp.toNat) (h : Math.mulDiv64 deposit S nav s = .ok m s') :
    m.toNat * nav.toNat ≤ deposit.toNat * S.toNat ∧
    m.toNat = deposit.toNat * S.toNat / nav.toNat ∧ 0 < nav.toNat := by
  obtain ⟨hEq, _, hPos, hMul, _⟩ := mulDiv64_nat hSp h
  exact ⟨hMul, hEq, hPos⟩
theorem mintShares64_le_exact {vS vA deposit S nav m : UInt64} {s s' : SvmState}
    (hSp : 8 ≤ s.stackSp.toNat) (h : mintShares64 vS vA deposit S nav s = .ok m s') :
    m.toNat * (nav.toNat + vA.toNat) ≤ deposit.toNat * (S.toNat + vS.toNat) := by
  have ⟨hEq, _⟩ := mintShares64_nat hSp h
  rw [hEq]
  exact mintShares_mul_le ⟨vS.toNat, vA.toNat⟩ deposit.toNat S.toNat nav.toNat
theorem mintShares_non_dilutive {deposit S nav m : UInt64} {s s' : SvmState}
    (hSp : 8 ≤ s.stackSp.toNat) (h : Math.mulDiv64 deposit S nav s = .ok m s')
    (hSAdd : S.toNat + m.toNat < 2 ^ 64) (hAAdd : nav.toNat + deposit.toNat < 2 ^ 64) :
    nav.toNat * (S + m).toNat ≤ (nav + deposit).toNat * S.toNat := by
  obtain ⟨hEq, _⟩ := mulDiv64_nat hSp h
  rw [toNat_add_eq hSAdd, toNat_add_eq hAAdd, hEq]
  exact deposit_ratio_non_dilutive deposit.toNat S.toNat nav.toNat
theorem mintShares64_non_dilutive {vS vA deposit S nav m : UInt64} {s s' : SvmState}
    (hSp : 8 ≤ s.stackSp.toNat) (h : mintShares64 vS vA deposit S nav s = .ok m s') :
    (nav.toNat + vA.toNat) * (S.toNat + m.toNat + vS.toNat) ≤
      (nav.toNat + deposit.toNat + vA.toNat) * (S.toNat + vS.toNat) := by
  have ⟨hEq, _⟩ := mintShares64_nat hSp h
  rw [hEq]
  exact deposit_preserves_ratio_ge ⟨vS.toNat, vA.toNat⟩ deposit.toNat S.toNat nav.toNat
theorem mintShares_round_trip_no_profit {deposit S nav m out : UInt64} {s s1 s2 : SvmState}
    (hS : 0 < S.toNat) (hSp1 : 8 ≤ s.stackSp.toNat) (hSp2 : 8 ≤ s1.stackSp.toNat)
    (hMint : Math.mulDiv64 deposit S nav s = .ok m s1)
    (hSAdd : S.toNat + m.toNat < 2 ^ 64) (hAAdd : nav.toNat + deposit.toNat < 2 ^ 64)
    (hRed : Math.mulDiv64 m (nav + deposit) (S + m) s1 = .ok out s2) : out ≤ deposit := by
  obtain ⟨hm, _⟩ := mulDiv64_nat hSp1 hMint
  obtain ⟨ho, _⟩ := mulDiv64_nat hSp2 hRed
  rw [toNat_add_eq hAAdd, toNat_add_eq hSAdd, hm] at ho
  exact UInt64.le_iff_toNat_le.mpr (ho ▸ roundtrip_floor_le hS)
theorem mintShares64_round_trip_no_profit {vS vA deposit S nav m out : UInt64} {s s1 s2 : SvmState}
    (hSp1 : 8 ≤ s.stackSp.toNat) (hSp2 : 8 ≤ s1.stackSp.toNat)
    (hMint : mintShares64 vS vA deposit S nav s = .ok m s1)
    (hSAdd : S.toNat + m.toNat < 2 ^ 64) (hAAdd : nav.toNat + deposit.toNat < 2 ^ 64)
    (hRed : redeemAssets64 vS vA m (S + m) (nav + deposit) s1 = .ok out s2) : out ≤ deposit :=
  UInt64.le_iff_toNat_le.mpr
    (mintShares64_roundtrip_redeemAssets64_le vS vA deposit S nav m out s s1 s2
      hSp1 hSp2 hMint hSAdd hAAdd hRed)

theorem redeemAssets_le_exact {sh nav S out : UInt64} {s s' : SvmState}
    (hSp : 8 ≤ s.stackSp.toNat) (h : Math.mulDiv64 sh nav S s = .ok out s') :
    out.toNat * S.toNat ≤ sh.toNat * nav.toNat ∧
    out.toNat = sh.toNat * nav.toNat / S.toNat ∧ 0 < S.toNat := by
  obtain ⟨hEq, _, hPos, hMul, _⟩ := mulDiv64_nat hSp h
  exact ⟨hMul, hEq, hPos⟩
theorem redeemAssets_preserves_backing {sh nav S out : UInt64} {s s' : SvmState}
    (hSp : 8 ≤ s.stackSp.toNat) (hSh : sh ≤ S)
    (h : Math.mulDiv64 sh nav S s = .ok out s') : out ≤ nav := by
  obtain ⟨hEq, _⟩ := mulDiv64_nat hSp h
  exact UInt64.le_iff_toNat_le.mpr
    (hEq ▸ floor_mulDiv_le_right (UInt64.le_iff_toNat_le.mp hSh))
theorem redeemAssets64_preserves_backing {vS vA sh S nav out : UInt64} {s s' : SvmState}
    (hSp : 8 ≤ s.stackSp.toNat) (hSh : sh ≤ S)
    (hBack : S.toNat * vA.toNat ≤ nav.toNat * vS.toNat)
    (h : redeemAssets64 vS vA sh S nav s = .ok out s') : out ≤ nav := by
  have ⟨hEq, _⟩ := redeemAssets64_nat hSp h
  exact UInt64.le_iff_toNat_le.mpr
    (hEq ▸ redeemAssets_le_assets ⟨vS.toNat, vA.toNat⟩ sh.toNat S.toNat nav.toNat
      (UInt64.le_iff_toNat_le.mp hSh) hBack)
theorem redeemAssets_non_dilutive {sh nav S out : UInt64} {s s' : SvmState}
    (hSp : 8 ≤ s.stackSp.toNat) (hSh : sh ≤ S)
    (h : Math.mulDiv64 sh nav S s = .ok out s') :
    nav.toNat * (S - sh).toNat ≤ (nav - out).toNat * S.toNat := by
  have hOutLe : out ≤ nav := redeemAssets_preserves_backing hSp hSh h
  obtain ⟨hEq, _⟩ := mulDiv64_nat hSp h
  rw [toNat_sub_eq (UInt64.le_iff_toNat_le.mp hSh),
      toNat_sub_eq (UInt64.le_iff_toNat_le.mp hOutLe)]
  exact withdraw_floor_nonDilutive (UInt64.le_iff_toNat_le.mp hSh) hEq
theorem burnShares_non_dilutive {out S nav burn : UInt64} {s s' : SvmState}
    (hSp : 8 ≤ s.stackSp.toNat) (hBurn : burn ≤ S) (hOut : out ≤ nav)
    (h : Math.mulDiv64Ceil out S nav s = .ok burn s') :
    out.toNat * S.toNat ≤ burn.toNat * nav.toNat ∧
    nav.toNat * (S - burn).toNat ≤ (nav - out).toNat * S.toNat := by
  obtain ⟨hEq, _, hPos, _, _, hCeil, _⟩ := mulDiv64Ceil_nat hSp h
  refine ⟨hCeil, ?_⟩
  rw [toNat_sub_eq (UInt64.le_iff_toNat_le.mp hBurn),
      toNat_sub_eq (UInt64.le_iff_toNat_le.mp hOut), hEq]
  exact ceil_burn_ratio_non_dilutive hPos
theorem donation_non_dilutive_u64 {nav don S : UInt64} (hAdd : nav.toNat + don.toNat < 2 ^ 64) :
    nav.toNat * S.toNat ≤ (nav + don).toNat * S.toNat := by
  rw [toNat_add_eq hAdd]
  exact Nat.mul_le_mul_right S.toNat (Nat.le_add_right nav.toNat don.toNat)
theorem donation_lock_first_deposit_u64 (vS vA don dep : UInt64)
    (hVs : 0 < vS.toNat) (hVa : 0 < vA.toNat) :
    let cfg : PoolConfig := ⟨vS.toNat, vA.toNat⟩
    let m := mintShares cfg dep.toNat 0 don.toNat
    redeemAssets cfg m m (don.toNat + dep.toNat) ≤ dep.toNat :=
  (first_deposit_donation_bound ⟨vS.toNat, vA.toNat⟩ don.toNat dep.toNat hVs hVa).1

theorem delayedExit_payout_u64 (live cap : UInt64) :
    (minU64 live cap).toNat = min live.toNat cap.toNat ∧
    minU64 live cap ≤ live ∧ minU64 live cap ≤ cap :=
  ⟨minU64_toNat live cap,
   UInt64.le_iff_toNat_le.mpr (minU64_le_left_toNat live cap),
   UInt64.le_iff_toNat_le.mpr (minU64_le_right_toNat live cap)⟩
theorem delayedExit_preserves_backing_u64 {burn nav S live cap : UInt64} {s s' : SvmState}
    (hSp : 8 ≤ s.stackSp.toNat) (hBurn : burn ≤ S)
    (hLive : Math.mulDiv64 burn nav S s = .ok live s') :
    minU64 live cap ≤ nav ∧
    nav.toNat * (S - burn).toNat ≤ (nav - minU64 live cap).toNat * S.toNat := by
  obtain ⟨hEq, _⟩ := mulDiv64_nat hSp hLive
  have hMin : (minU64 live cap).toNat = min (burn.toNat * nav.toNat / S.toNat) cap.toNat := by
    rw [minU64_toNat, hEq]
  have hPayLe : (minU64 live cap).toNat ≤ nav.toNat :=
    hMin ▸ min_live_cap_le_nav (UInt64.le_iff_toNat_le.mp hBurn)
  refine ⟨UInt64.le_iff_toNat_le.mpr hPayLe, ?_⟩
  rw [toNat_sub_eq (UInt64.le_iff_toNat_le.mp hBurn), toNat_sub_eq hPayLe, hMin]
  exact min_live_cap_non_dilutive (UInt64.le_iff_toNat_le.mp hBurn)
theorem delayedExit_mono_ratio_u64 {burn nav0 S0 nav1 S1 live0 live1 cap0 cap1 : UInt64}
    {s0 s0' s1 s1' : SvmState}
    (hSp0 : 8 ≤ s0.stackSp.toNat) (hSp1 : 8 ≤ s1.stackSp.toNat)
    (hL0 : Math.mulDiv64 burn nav0 S0 s0 = .ok live0 s0')
    (hL1 : Math.mulDiv64 burn nav1 S1 s1 = .ok live1 s1')
    (hRat : nav0.toNat * S1.toNat ≤ nav1.toNat * S0.toNat) (hCap : cap0 ≤ cap1) :
    minU64 live0 cap0 ≤ minU64 live1 cap1 := by
  obtain ⟨hEq0, _, hS0, _⟩ := mulDiv64_nat hSp0 hL0
  obtain ⟨hEq1, _, hS1, _⟩ := mulDiv64_nat hSp1 hL1
  apply UInt64.le_iff_toNat_le.mpr
  rw [minU64_toNat, minU64_toNat, hEq0, hEq1]
  exact min_live_cap_mono hS0 hS1 hRat (UInt64.le_iff_toNat_le.mp hCap)
theorem delayedExit_prorated_cap_conserved_u64 {b1 b2 cap pending : UInt64}
    (hP : 0 < pending.toNat) (hSum : b1.toNat + b2.toNat ≤ pending.toNat) :
    b1.toNat * cap.toNat / pending.toNat + b2.toNat * cap.toNat / pending.toNat ≤ cap.toNat :=
  prorated_cap_sum_le hP hSum

end BridgesU64

/-! ### 3. Exported Tactics `svm_share_round` and `svm_share_math` -/

section Tactics
open Lean Elab Tactic Meta

private def closeSideGoal (g : MVarId) : TacticM Bool := do
  if ← g.assumptionCore then return true
  let origGoals ← getGoals
  let saved ← saveState
  try
    setGoals [g]
    evalTactic (← `(tactic| first | rfl | omega | ac_rfl))
    if (← getGoals).isEmpty then
      setGoals origGoals
      return true
    restoreState saved
    return false
  catch _ =>
    restoreState saved
    return false

private def tryApplyRoundLemma (nm : Name) : TacticM Bool := do
  let saved ← saveState
  try
    let subgoals ← (← getMainGoal).apply (← mkConstWithFreshMVarLevels nm)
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

private def roundLemmas : Array Name := #[
  ``floor_mulDiv_mul_le_left, ``floor_mulDiv_mul_le_right, ``le_ceil_mulDiv_mul_left,
  ``le_ceil_mulDiv_mul_right, ``le_ceilDiv_mul, ``le_mul_ceilDiv,
  ``floor_mulDiv_le_of_le_mul, ``floor_mulDiv_le_of_le_mul_comm, ``le_floor_mulDiv_of_mul_le,
  ``le_floor_mulDiv_of_mul_le_comm, ``floor_mulDiv_le_left, ``floor_mulDiv_le_right,
  ``floor_mulDiv_le_ceil, ``ceil_mulDiv_le_floor_add_one, ``floor_mulDiv_mono,
  ``floor_mulDiv_ratio_mono, ``deposit_ratio_non_dilutive, ``withdraw_ratio_non_dilutive,
  ``withdraw_capped_ratio_non_dilutive, ``ceil_burn_ratio_non_dilutive, ``roundtrip_floor_le,
  ``roundtrip_fixed_le, ``min_live_cap_mono, ``min_live_cap_le_nav, ``min_live_cap_non_dilutive,
  ``SharePoolMath.mintShares_mul_le, ``SharePoolMath.redeemAssets_mul_le,
  ``SharePoolMath.burnSharesForAssets_mul_ge, ``SharePoolMath.roundtrip_deposit_withdraw_le,
  ``SharePoolMath.deposit_preserves_ratio_ge, ``SharePoolMath.withdraw_preserves_ratio_ge,
  ``SharePoolMath.withdraw_capped_preserves_ratio_ge, ``SharePoolMath.ceil_burn_preserves_ratio_ge,
  ``SharePoolMath.redeemAssets_le_assets, ``SharePoolMath.redeemAssets_le_effAssets,
  ``SharePoolMath.cappedExitPayout_le_live, ``SharePoolMath.cappedExitPayout_le_cap,
  ``SharePoolAuto.claimPayout_mono_of_ratio, ``SharePoolAuto.proratedClaimPayout_mono_of_ratio,
  ``SharePoolAuto.proratedClaimPayout_mono_exitCap, ``QueueDrainAuto.prorated_cap_sum_le,
  ``QueueDrainAuto.queued_vs_liquid_solvency, ``mintShares64_non_dilutive,
  ``donation_non_dilutive_u64, ``donation_lock_first_deposit_u64
]

private def hasDivLike (e : Expr) : Bool :=
  (e.find? fun t =>
    t.isAppOf ``HDiv.hDiv || t.isAppOf ``SharePoolMath.mintShares ||
    t.isAppOf ``SharePoolMath.redeemAssets || t.isAppOf ``SharePoolMath.burnSharesForAssets).isSome

private def rewriteDivEqsInTarget : TacticM Unit := withMainContext do
  let mut eqs : Array Expr := #[]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let some (_, lhs, rhs) := (← instantiateMVars decl.type).eq? | continue
    let isAtom := lhs.isFVar || lhs.isAppOfArity ``UInt64.toNat 1
    if isAtom && hasDivLike rhs && (rhs.find? (· == lhs)).isNone then
      eqs := eqs.push decl.toExpr
  for _ in [0:2] do
    for eqPf in eqs do
      let saved ← saveState
      try
        let r ← (← getMainGoal).rewrite (← getMainTarget) eqPf
        let g' ← (← getMainGoal).replaceTargetEq r.eNew r.eqProof
        replaceMainGoal [g']
      catch _ =>
        restoreState saved

private def isArithType (ty : Expr) : Bool :=
  ty.isConstOf ``Nat || ty.isConstOf ``UInt64 || ty.isConstOf ``Int

private partial def stripLets : Expr → Expr
  | .mdata _ e => stripLets e
  | .letE _ _ v b _ => stripLets (b.instantiate1 v)
  | e => e

private def isShareMathTarget (e : Expr) : Bool :=
  let e := stripLets e
  match e.getAppFn.constName? with
  | some ``LE.le | some ``LT.lt | some ``GE.ge | some ``GT.gt | some ``And => true
  | some ``Eq => e.getAppArgs.size == 3 && isArithType e.getAppArgs[0]!
  | _ => false

private def runRoundAtom : TacticM Bool := withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  unless isShareMathTarget tgt do return false
  evalTactic (← `(tactic| simp -failIfUnchanged only [ge_iff_le, gt_iff_lt]))
  if (← getGoals).isEmpty then return true
  rewriteDivEqsInTarget
  for nm in roundLemmas do
    if ← tryApplyRoundLemma nm then return true
  return false

private partial def runShareRoundAll : TacticM Bool := do
  let saved ← saveState
  try
    if (stripLets (← instantiateMVars (← getMainTarget))).isAppOfArity ``And 2 then
      evalTactic (← `(tactic| constructor))
      for g in ← getGoals do
        setGoals [g]
        unless ← runShareRoundAll do
          restoreState saved
          return false
      setGoals []
      return true
    if ← runRoundAtom then return true
    restoreState saved
    return false
  catch _ =>
    restoreState saved
    return false

/-- Close directed-rounding `mulDiv` / `Nat.div` floor/ceil cross-multiplication,
    non-dilution, round-trip, and delayed-exit payout inequalities in one line. -/
elab "svm_share_round" : tactic => focus do
  unless ← runShareRoundAll do
    throwError "svm_share_round: goal does not match a directed-rounding or share-pool rule"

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
  return (seen.insert ty, hs.push { userName := ← mkFreshUserName `hsp, type := ty, value := pf })

private def extractShareFacts : TacticM Unit := withMainContext do
  let mut seen : Std.HashSet Expr := {}
  for decl in ← getLCtx do seen := seen.insert decl.type
  let mut hs : Array Hypothesis := #[]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let some (_, lhs, rhs) := decl.type.eq? | continue
    unless rhs.isAppOf ``SvmStep.ok do continue
    let .const op _ := lhs.getAppFn | continue
    let args := lhs.getAppArgs
    if args.size ≥ 4 && (op == ``Math.mulDiv64 || op == ``mulDivFloor64) then
      let roomTy := mkNatLE (mkNatLit 8)
        (mkApp (mkConst ``UInt64.toNat) (mkApp (mkConst ``SvmState.stackSp) args[3]!))
      if let some room ← proveNatBound? roomTy then
        if let some hLe ← proveNatBound? (← mkAppM ``LE.le #[args[0]!, args[2]!]) then
          let pf ← withTransparency .default <|
            mkAppM ``redeemAssets_preserves_backing #[room, hLe, decl.toExpr]
          (seen, hs) ← addFactIfNew seen hs pf
    let lemma? : Option Name := match op with
      | ``SharePoolMath.mintShares64 => some ``mintShares64_nat
      | ``SharePoolMath.redeemAssets64 => some ``redeemAssets64_nat
      | ``SharePoolMath.burnSharesForAssets64 => some ``burnSharesForAssets64_nat
      | _ => none
    let some nm := lemma? | continue
    let roomTy := mkNatLE (mkNatLit 8)
      (mkApp (mkConst ``UInt64.toNat) (mkApp (mkConst ``SvmState.stackSp) lhs.appArg!))
    let some room ← proveNatBound? roomTy | continue
    let pf ← withTransparency .default <| mkAppM nm #[room, decl.toExpr]
    for f in projAnd pf (← inferType pf) do (seen, hs) ← addFactIfNew seen hs f
  unless hs.isEmpty do replaceMainGoal [(← (← getMainGoal).assertHypotheses hs).2]

private partial def closeNormShareGoals : TacticM Bool := do
  let gs ← getGoals
  if gs.isEmpty then return true
  for g in gs do
    setGoals [g]
    if (stripLets (← instantiateMVars (← getMainTarget))).isAppOfArity ``And 2 then
      evalTactic (← `(tactic| constructor))
      unless ← closeNormShareGoals do return false
    else if ← runShareRoundAll then continue
    else
      let closed ← try
        evalTactic (← `(tactic| omega))
        pure (← getGoals).isEmpty
      catch _ => pure false
      unless closed do return false
  setGoals []
  return true

/-- Normalize `UInt64` share-pool, checked-arithmetic, and delayed-exit goals via
    `UInt64ArithAuto` + `SharePoolMath` + `SharePoolAuto` + `QueueDrainAuto` and close them. -/
elab "svm_share_math" : tactic => focus do
  let saved ← saveState
  try
    unless isShareMathTarget (← instantiateMVars (← getMainTarget)) do
      restoreState saved
      throwError "svm_share_math: goal is not a share-pool or arithmetic inequality/equality"
    if ← runShareRoundAll then return
    extractShareFacts
    evalTactic (← `(tactic| simp -failIfUnchanged only
      [MathAuto.le_iff_toNat, MathAuto.lt_iff_toNat, minU64_toNat] at *))
    if (← getGoals).isEmpty then return
    evalTactic (← `(tactic| simp -failIfUnchanged (discharger := first | assumption | omega) only
      [toNat_sub_minU64_eq, MathAuto.toNat_sub_eq] at *))
    if (← getGoals).isEmpty then return
    evalTactic (← `(tactic| svm_u64_norm))
    if (← getGoals).isEmpty then return
    if ← closeNormShareGoals then return
    restoreState saved
    throwError "svm_share_math: could not close share-pool/rounding goal"
  catch e =>
    restoreState saved
    throw e

end Tactics

/-! ### 4. Self-Contained Synthetic Benchmarks (`< 20k` Heartbeats) & Negative Regression -/

namespace SelfTest

open Lean Elab Tactic in
local elab "check_share_budget " name:str tac:tacticSeq : tactic => do
  let start ← IO.getNumHeartbeats
  evalTactic tac
  let used := (← IO.getNumHeartbeats) - start
  if used ≥ 20000 * 1000 then
    throwError "{name.getString} used {used / 1000} heartbeats (limit: 20000)"
  logInfo m!"{name.getString}: {used / 1000} heartbeats"

private theorem bench_deposit_roundtrip_and_non_dilution
    (depositIn S nav minted redeemOut : UInt64) (s s1 s2 : SvmState)
    (hS : 0 < S.toNat) (hSp1 : 8 ≤ s.stackSp.toNat) (hSp2 : 8 ≤ s1.stackSp.toNat)
    (hMint : Math.mulDiv64 depositIn S nav s = .ok minted s1)
    (hSAdd : S.toNat + minted.toNat < 2 ^ 64) (hAAdd : nav.toNat + depositIn.toNat < 2 ^ 64)
    (hRed : Math.mulDiv64 minted (nav + depositIn) (S + minted) s1 = .ok redeemOut s2) :
    redeemOut ≤ depositIn ∧ (nav + depositIn).toNat * S.toNat ≥ nav.toNat * (S + minted).toNat := by
  check_share_budget "Benchmark 1: Deposit round-trip + non-dilution (svm_share_math)"
    svm_share_math

private theorem bench_delayed_exit_solvency_and_mono
    (burn nav0 S0 nav1 S1 live0 live1 cap0 cap1 : UInt64) (s0 s0' s1 s1' : SvmState)
    (hSp0 : 8 ≤ s0.stackSp.toNat) (hSp1 : 8 ≤ s1.stackSp.toNat) (hBurn : burn ≤ S0)
    (hL0 : Math.mulDiv64 burn nav0 S0 s0 = .ok live0 s0')
    (hL1 : Math.mulDiv64 burn nav1 S1 s1 = .ok live1 s1')
    (hRat : nav0.toNat * S1.toNat ≤ nav1.toNat * S0.toNat) (hCap : cap0 ≤ cap1) :
    minU64 live0 cap0 ≤ nav0 ∧
    nav0.toNat * (S0 - burn).toNat ≤ (nav0 - minU64 live0 cap0).toNat * S0.toNat ∧
    minU64 live0 cap0 ≤ minU64 live1 cap1 := by
  check_share_budget "Benchmark 2: Delayed-exit solvency + monotonicity (svm_share_math)"
    svm_share_math

private theorem bench_directed_rounding_one_liner (a b c : Nat) (hc : 0 < c) :
    c * (a * b / c) ≤ a * b ∧ a * b ≤ c * ((a * b + c - 1) / c) := by
  check_share_budget "Benchmark 3: Directed-rounding floor/ceil (svm_share_round)"
    svm_share_round

/-- Negative regression: `svm_share_math` and `svm_share_round` must fail cleanly with zero
    panics on non-matching or unprovable goals. -/
example (_p : Prop) (h : _p) (_a _b : Nat) : _p := by
  fail_if_success svm_share_round
  fail_if_success svm_share_math
  fail_if_success (have _ : _a ≤ _b := by svm_share_round)
  fail_if_success (have _ : _a ≤ _b := by svm_share_math)
  exact h

end SelfTest

end LeanSVM.Verify.SharePoolTactic

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.SharePoolTactic."
