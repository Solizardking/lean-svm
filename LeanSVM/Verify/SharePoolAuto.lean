/-
  LeanSVM.Verify.SharePoolAuto
  Reusable share-pool NAV-ratio, rational `LossBudget`, queued-withdrawal payout lower bound,
  and floor-mint / ceil-burn non-dilution algebra for `lean-svm` Solana programs:
    1. `LossBudget` (`num`, `den`, `hDen : 0 < den`) with `.zero`, `.add`, `.addStep`,
       `.scale`, `.le`, and algebraic combinators.
    2. `LossBoundedRatio` (`nav0 * sh1 * L.den ≤ nav1 * sh0 * L.den + L.num * sh0 * sh1`) with
       reflexivity, weakening, transitivity, zero-loss invariance under non-dilutive steps,
       and exact same-share capital-drop accumulation.
    3. `claimPayout` and `proratedClaimPayout` monotonicity and exact (zero `+1` rounding slop)
       loss-bounded payout lower-bound theorem (`proratedClaimPayout_loss_bound`,
       `proratedClaimPayout_zero_loss`, `request_cap_loss_bound`).
    4. Generic floor-mint / ceil-burn / capped-withdrawal non-dilution and roundtrip lemmas
       compatible with `LeanSVM.Verify.MathAuto`.

  Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only).
  Clean default-budget kernel proofs with zero warnings.
-/
import LeanSVM.Verify.MathAuto
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace LeanSVM.Verify.SharePoolAuto

open LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.MathAuto

/-! ### 1. Rational Cumulative Per-Share Loss Budget (`LossBudget`) -/

/-- Rational cumulative per-share realised loss budget `num / den` (`den > 0`). -/
structure LossBudget where
  num : Nat
  den : Nat
  hDen : 0 < den

namespace LossBudget

/-- Zero loss budget (`0 / 1`). -/
def zero : LossBudget := ⟨0, 1, Nat.zero_lt_one⟩

/-- Sum of two rational loss budgets: `L1.num / L1.den + L2.num / L2.den`. -/
def add (L1 L2 : LossBudget) : LossBudget :=
  ⟨L1.num * L2.den + L2.num * L1.den, L1.den * L2.den, Nat.mul_pos L1.hDen L2.hDen⟩

/-- Accumulate a single same-supply capital drop `loss` over `shares > 0`.
    Returns `L` unchanged when `loss = 0`. -/
def addStep (L : LossBudget) (loss shares : Nat) (hSh : 0 < shares) : LossBudget :=
  if loss = 0 then L
  else ⟨L.num * shares + loss * L.den, L.den * shares, Nat.mul_pos L.hDen hSh⟩

/-- Scale a loss budget by a natural number `k`: `(k * L.num) / L.den`. -/
def scale (k : Nat) (L : LossBudget) : LossBudget :=
  ⟨k * L.num, L.den, L.hDen⟩

/-- Rational order `L1 ≤ L2` (`L1.num * L2.den ≤ L2.num * L1.den`). -/
def le (L1 L2 : LossBudget) : Prop :=
  L1.num * L2.den ≤ L2.num * L1.den

theorem le_refl (L : LossBudget) : L.le L :=
  Nat.le_refl _

theorem le_trans {L1 L2 L3 : LossBudget} (h12 : L1.le L2) (h23 : L2.le L3) : L1.le L3 := by
  unfold le at h12 h23 ⊢
  have h1 := Nat.mul_le_mul_right L3.den h12
  have h2 := Nat.mul_le_mul_right L1.den h23
  have e1 : L1.num * L2.den * L3.den = L1.num * L3.den * L2.den := by ac_rfl
  have e2 : L2.num * L1.den * L3.den = L2.num * L3.den * L1.den := by ac_rfl
  have e3 : L3.num * L2.den * L1.den = L3.num * L1.den * L2.den := by ac_rfl
  have hMul : L1.num * L3.den * L2.den ≤ L3.num * L1.den * L2.den := by
    calc L1.num * L3.den * L2.den
        = L1.num * L2.den * L3.den := e1.symm
      _ ≤ L2.num * L1.den * L3.den := h1
      _ = L2.num * L3.den * L1.den := e2
      _ ≤ L3.num * L2.den * L1.den := h2
      _ = L3.num * L1.den * L2.den := e3
  exact Nat.le_of_mul_le_mul_right hMul L2.hDen

theorem zero_le (L : LossBudget) : zero.le L := by
  unfold le zero
  simp only [Nat.zero_mul, Nat.zero_le]

theorem le_add_left (L1 L2 : LossBudget) : L1.le (L1.add L2) := by
  unfold le add
  dsimp only
  have hEq : L1.num * (L1.den * L2.den) = L1.num * L2.den * L1.den := by ac_rfl
  rw [hEq, Nat.add_mul]
  exact Nat.le_add_right _ _

theorem le_add_right (L1 L2 : LossBudget) : L2.le (L1.add L2) := by
  unfold le add
  dsimp only
  have hEq : L2.num * (L1.den * L2.den) = L2.num * L1.den * L2.den := by ac_rfl
  rw [hEq, Nat.add_mul]
  exact Nat.le_add_left _ _

theorem addStep_zero (L : LossBudget) (shares : Nat) (hSh : 0 < shares) :
    L.addStep 0 shares hSh = L := by
  unfold addStep
  simp only [↓reduceIte]

theorem le_addStep (L : LossBudget) (loss shares : Nat) (hSh : 0 < shares) :
    L.le (L.addStep loss shares hSh) := by
  unfold addStep
  by_cases hz : loss = 0
  · simp only [hz, ↓reduceIte]
    exact le_refl L
  · simp only [hz, ↓reduceIte]
    unfold le
    dsimp only
    have hEq : L.num * (L.den * shares) = L.num * shares * L.den := by ac_rfl
    rw [hEq, Nat.add_mul]
    exact Nat.le_add_right _ _

theorem scale_zero (L : LossBudget) : (scale 0 L).num = 0 :=
  Nat.zero_mul L.num

theorem scale_one (L : LossBudget) : scale 1 L = L := by
  cases L with
  | mk num den hDen =>
    unfold scale
    simp only [Nat.one_mul]

theorem scale_mono {k1 k2 : Nat} {L1 L2 : LossBudget} (hk : k1 ≤ k2) (hL : L1.le L2) :
    (scale k1 L1).le (scale k2 L2) := by
  unfold le at hL ⊢
  unfold scale
  dsimp only
  calc k1 * L1.num * L2.den
      = k1 * (L1.num * L2.den) := by ac_rfl
    _ ≤ k2 * (L2.num * L1.den) := Nat.mul_le_mul hk hL
    _ = k2 * L2.num * L1.den := by ac_rfl

end LossBudget

/-! ### 2. Loss-Adjusted NAV-per-Share Ratio Invariant (`LossBoundedRatio`) -/

/-- Ratio lower-bound invariant `nav0 / sh0 ≤ nav1 / sh1 + L.num / L.den`, cleared of
    denominators. -/
def LossBoundedRatio (nav0 sh0 nav1 sh1 : Nat) (L : LossBudget) : Prop :=
  nav0 * sh1 * L.den ≤ nav1 * sh0 * L.den + L.num * sh0 * sh1

theorem lossBoundedRatio_refl (nav0 sh0 : Nat) :
    LossBoundedRatio nav0 sh0 nav0 sh0 LossBudget.zero := by
  unfold LossBoundedRatio LossBudget.zero
  simp only [Nat.mul_one, Nat.zero_mul, Nat.add_zero]
  exact Nat.le_refl _

/-- Any non-dilutive transition `nav0 * sh1 ≤ nav1 * sh0` satisfies `LossBoundedRatio`
    with zero loss budget. -/
theorem lossBoundedRatio_of_nonDilutive {nav0 sh0 nav1 sh1 : Nat}
    (h : nav0 * sh1 ≤ nav1 * sh0) :
    LossBoundedRatio nav0 sh0 nav1 sh1 LossBudget.zero := by
  unfold LossBoundedRatio LossBudget.zero
  simp only [Nat.mul_one, Nat.zero_mul, Nat.add_zero]
  exact h

/-- Weakening `LossBoundedRatio` along `L1 ≤ L2`. -/
theorem lossBoundedRatio_weaken {nav0 sh0 nav1 sh1 : Nat} {L1 L2 : LossBudget}
    (hL : L1.le L2) (h : LossBoundedRatio nav0 sh0 nav1 sh1 L1) :
    LossBoundedRatio nav0 sh0 nav1 sh1 L2 := by
  unfold LossBoundedRatio at h ⊢
  unfold LossBudget.le at hL
  have h1 := Nat.mul_le_mul_right L2.den h
  have h2 := Nat.mul_le_mul_right (sh0 * sh1) hL
  have e1 : nav0 * sh1 * L1.den * L2.den = nav0 * sh1 * L2.den * L1.den := by ac_rfl
  have e2 : (nav1 * sh0 * L1.den + L1.num * sh0 * sh1) * L2.den =
      nav1 * sh0 * L2.den * L1.den + L1.num * L2.den * (sh0 * sh1) := by
    rw [Nat.add_mul]
    congr 1
    · ac_rfl
    · ac_rfl
  have e3 : nav1 * sh0 * L2.den * L1.den + L2.num * L1.den * (sh0 * sh1) =
      (nav1 * sh0 * L2.den + L2.num * sh0 * sh1) * L1.den := by
    rw [Nat.add_mul]
    congr 1
    ac_rfl
  have hMul : nav0 * sh1 * L2.den * L1.den ≤
      (nav1 * sh0 * L2.den + L2.num * sh0 * sh1) * L1.den := by
    calc nav0 * sh1 * L2.den * L1.den
        = nav0 * sh1 * L1.den * L2.den := e1.symm
      _ ≤ (nav1 * sh0 * L1.den + L1.num * sh0 * sh1) * L2.den := h1
      _ = nav1 * sh0 * L2.den * L1.den + L1.num * L2.den * (sh0 * sh1) := e2
      _ ≤ nav1 * sh0 * L2.den * L1.den + L2.num * L1.den * (sh0 * sh1) :=
          Nat.add_le_add_left h2 _
      _ = (nav1 * sh0 * L2.den + L2.num * sh0 * sh1) * L1.den := e3
  exact Nat.le_of_mul_le_mul_right hMul L1.hDen

/-- Transitivity of `LossBoundedRatio`: composes two loss budgets by `L1.add L2`. -/
theorem lossBoundedRatio_trans {nav0 sh0 nav1 sh1 nav2 sh2 : Nat} {L1 L2 : LossBudget}
    (h1Pos : 0 < sh1)
    (h01 : LossBoundedRatio nav0 sh0 nav1 sh1 L1)
    (h12 : LossBoundedRatio nav1 sh1 nav2 sh2 L2) :
    LossBoundedRatio nav0 sh0 nav2 sh2 (L1.add L2) := by
  unfold LossBoundedRatio at h01 h12 ⊢
  unfold LossBudget.add
  dsimp only
  have hA := Nat.mul_le_mul_right (sh2 * L2.den) h01
  have hB := Nat.mul_le_mul_right (sh0 * L1.den) h12
  have e1 : nav0 * sh1 * L1.den * (sh2 * L2.den) = nav0 * sh2 * (L1.den * L2.den) * sh1 := by
    ac_rfl
  have e2 : (nav1 * sh0 * L1.den + L1.num * sh0 * sh1) * (sh2 * L2.den) =
      nav1 * sh2 * L2.den * (sh0 * L1.den) + L1.num * L2.den * sh0 * sh2 * sh1 := by
    rw [Nat.add_mul]
    congr 1
    · ac_rfl
    · ac_rfl
  have e3 : (nav2 * sh1 * L2.den + L2.num * sh1 * sh2) * (sh0 * L1.den) +
        L1.num * L2.den * sh0 * sh2 * sh1 =
      (nav2 * sh0 * (L1.den * L2.den) + (L1.num * L2.den + L2.num * L1.den) * sh0 * sh2) * sh1 := by
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
    have t1 : nav2 * sh1 * L2.den * (sh0 * L1.den) = nav2 * sh0 * (L1.den * L2.den) * sh1 := by
      ac_rfl
    have t2 : L2.num * sh1 * sh2 * (sh0 * L1.den) = L2.num * L1.den * sh0 * sh2 * sh1 := by
      ac_rfl
    rw [t1, t2]
    omega
  have hMul : nav0 * sh2 * (L1.den * L2.den) * sh1 ≤
      (nav2 * sh0 * (L1.den * L2.den) +
        (L1.num * L2.den + L2.num * L1.den) * sh0 * sh2) * sh1 := by
    calc nav0 * sh2 * (L1.den * L2.den) * sh1
        = nav0 * sh1 * L1.den * (sh2 * L2.den) := e1.symm
      _ ≤ (nav1 * sh0 * L1.den + L1.num * sh0 * sh1) * (sh2 * L2.den) := hA
      _ = nav1 * sh2 * L2.den * (sh0 * L1.den) + L1.num * L2.den * sh0 * sh2 * sh1 := e2
      _ ≤ (nav2 * sh1 * L2.den + L2.num * sh1 * sh2) * (sh0 * L1.den) +
          L1.num * L2.den * sh0 * sh2 * sh1 := Nat.add_le_add_right hB _
      _ = (nav2 * sh0 * (L1.den * L2.den) +
          (L1.num * L2.den + L2.num * L1.den) * sh0 * sh2) * sh1 := e3
  exact Nat.le_of_mul_le_mul_right hMul h1Pos

/-- Non-dilutive steps (`nav1 * sh2 ≤ nav2 * sh1`) preserve `LossBoundedRatio` with
    zero increase in `LossBudget`. -/
theorem lossBoundedRatio_nonDilutive {nav0 sh0 nav1 sh1 nav2 sh2 : Nat} {L : LossBudget}
    (h1Pos : 0 < sh1) (hPrev : LossBoundedRatio nav0 sh0 nav1 sh1 L)
    (hStep : nav1 * sh2 ≤ nav2 * sh1) :
    LossBoundedRatio nav0 sh0 nav2 sh2 L := by
  unfold LossBoundedRatio at hPrev ⊢
  have hA : nav0 * sh1 * L.den * sh2 ≤ (nav1 * sh0 * L.den + L.num * sh0 * sh1) * sh2 :=
    Nat.mul_le_mul_right sh2 hPrev
  have hB : nav1 * sh2 * (sh0 * L.den) ≤ nav2 * sh1 * (sh0 * L.den) :=
    Nat.mul_le_mul_right (sh0 * L.den) hStep
  have hEq1 : nav0 * sh1 * L.den * sh2 = nav0 * sh2 * L.den * sh1 := by ac_rfl
  have hEq2 : (nav1 * sh0 * L.den + L.num * sh0 * sh1) * sh2 =
      nav1 * sh2 * (sh0 * L.den) + L.num * sh0 * sh2 * sh1 := by
    rw [Nat.add_mul]
    congr 1
    · ac_rfl
    · ac_rfl
  have hEq3 : nav2 * sh1 * (sh0 * L.den) + L.num * sh0 * sh2 * sh1 =
      (nav2 * sh0 * L.den + L.num * sh0 * sh2) * sh1 := by
    rw [Nat.add_mul]
    congr 1
    ac_rfl
  have hMul : nav0 * sh2 * L.den * sh1 ≤ (nav2 * sh0 * L.den + L.num * sh0 * sh2) * sh1 := by
    calc nav0 * sh2 * L.den * sh1
        = nav0 * sh1 * L.den * sh2 := hEq1.symm
      _ ≤ (nav1 * sh0 * L.den + L.num * sh0 * sh1) * sh2 := hA
      _ = nav1 * sh2 * (sh0 * L.den) + L.num * sh0 * sh2 * sh1 := hEq2
      _ ≤ nav2 * sh1 * (sh0 * L.den) + L.num * sh0 * sh2 * sh1 := Nat.add_le_add_right hB _
      _ = (nav2 * sh0 * L.den + L.num * sh0 * sh2) * sh1 := hEq3
  exact Nat.le_of_mul_le_mul_right hMul h1Pos

/-- Same-supply steps (`sh2 = sh1`) preserve `LossBoundedRatio` while adding only
    `(nav1 - nav2) / sh1` (zero when `nav1 ≤ nav2`). -/
theorem lossBoundedRatio_sameShares {nav0 sh0 nav1 sh1 nav2 sh2 : Nat} {L : LossBudget}
    (h1Pos : 0 < sh1) (hPrev : LossBoundedRatio nav0 sh0 nav1 sh1 L) (hSame : sh2 = sh1) :
    LossBoundedRatio nav0 sh0 nav2 sh2 (L.addStep (nav1 - nav2) sh1 h1Pos) := by
  subst sh2
  unfold LossBudget.addStep
  by_cases hZero : nav1 - nav2 = 0
  · simp only [hZero, ↓reduceIte]
    have hLe : nav1 ≤ nav2 := Nat.sub_eq_zero_iff_le.mp hZero
    exact lossBoundedRatio_nonDilutive h1Pos hPrev (Nat.mul_le_mul_right sh1 hLe)
  · simp only [hZero, ↓reduceIte]
    unfold LossBoundedRatio at hPrev ⊢
    dsimp only
    have hGap : nav1 ≤ nav2 + (nav1 - nav2) := by omega
    have hMulPrev : nav0 * sh1 * L.den * sh1 ≤ (nav1 * sh0 * L.den + L.num * sh0 * sh1) * sh1 :=
      Nat.mul_le_mul_right sh1 hPrev
    have hMulGap : nav1 * (sh0 * L.den * sh1) ≤ (nav2 + (nav1 - nav2)) * (sh0 * L.den * sh1) :=
      Nat.mul_le_mul_right (sh0 * L.den * sh1) hGap
    have hL : nav0 * sh1 * (L.den * sh1) = nav0 * sh1 * L.den * sh1 := by ac_rfl
    have hM : (nav1 * sh0 * L.den + L.num * sh0 * sh1) * sh1 =
        nav1 * (sh0 * L.den * sh1) + L.num * sh1 * sh0 * sh1 := by
      rw [Nat.add_mul]
      congr 1
      · ac_rfl
      · ac_rfl
    have hR : (nav2 + (nav1 - nav2)) * (sh0 * L.den * sh1) + L.num * sh1 * sh0 * sh1 =
        nav2 * sh0 * (L.den * sh1) + (L.num * sh1 + (nav1 - nav2) * L.den) * sh0 * sh1 := by
      rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
      have e1 : nav2 * (sh0 * L.den * sh1) = nav2 * sh0 * (L.den * sh1) := by ac_rfl
      have e2 : (nav1 - nav2) * (sh0 * L.den * sh1) = (nav1 - nav2) * L.den * sh0 * sh1 := by
        ac_rfl
      rw [e1, e2]
      omega
    calc nav0 * sh1 * (L.den * sh1)
        = nav0 * sh1 * L.den * sh1 := hL
      _ ≤ (nav1 * sh0 * L.den + L.num * sh0 * sh1) * sh1 := hMulPrev
      _ = nav1 * (sh0 * L.den * sh1) + L.num * sh1 * sh0 * sh1 := hM
      _ ≤ (nav2 + (nav1 - nav2)) * (sh0 * L.den * sh1) + L.num * sh1 * sh0 * sh1 :=
          Nat.add_le_add_right hMulGap _
      _ = nav2 * sh0 * (L.den * sh1) + (L.num * sh1 + (nav1 - nav2) * L.den) * sh0 * sh1 := hR

/-! ### 3. Queued-Withdrawal Payouts & Exact Loss-Bounded Lower Bounds -/

/-- Exact capped claimable payout `min(⌊burn * nav / sh⌋, exitCap)`. -/
def claimPayout (burn nav sh exitCap : Nat) : Nat :=
  min (burn * nav / sh) exitCap

/-- Exact prorated queued-withdrawal payout
    `min(⌊burn * nav / sh⌋, ⌊burn * exitCap / pending⌋)`. -/
def proratedClaimPayout (burn nav sh exitCap pending : Nat) : Nat :=
  claimPayout burn nav sh (burn * exitCap / pending)

theorem proratedClaimPayout_full {nav sh exitCap pending : Nat} (hP : 0 < pending) :
    proratedClaimPayout pending nav sh exitCap pending = claimPayout pending nav sh exitCap := by
  unfold proratedClaimPayout
  rw [Nat.mul_div_cancel_left exitCap hP]

theorem claimPayout_mono_of_ratio {burn nav0 sh0 nav1 sh1 exitCap : Nat}
    (hS0 : 0 < sh0) (hS1 : 0 < sh1) (hRatio : nav0 * sh1 ≤ nav1 * sh0) :
    claimPayout burn nav0 sh0 exitCap ≤ claimPayout burn nav1 sh1 exitCap := by
  have hDiv : burn * nav0 / sh0 ≤ burn * nav1 / sh1 := by
    rw [Nat.le_div_iff_mul_le hS1]
    apply Nat.le_of_mul_le_mul_right (c := sh0) _ hS0
    calc burn * nav0 / sh0 * sh1 * sh0
        = (burn * nav0 / sh0 * sh0) * sh1 := by ac_rfl
      _ ≤ (burn * nav0) * sh1 := Nat.mul_le_mul_right sh1 (Nat.div_mul_le_self _ _)
      _ = burn * (nav0 * sh1) := by ac_rfl
      _ ≤ burn * (nav1 * sh0) := Nat.mul_le_mul_left burn hRatio
      _ = burn * nav1 * sh0 := by ac_rfl
  unfold claimPayout
  omega

theorem proratedClaimPayout_mono_of_ratio {burn nav0 sh0 nav1 sh1 exitCap pending : Nat}
    (hS0 : 0 < sh0) (hS1 : 0 < sh1) (hRatio : nav0 * sh1 ≤ nav1 * sh0) :
    proratedClaimPayout burn nav0 sh0 exitCap pending ≤
      proratedClaimPayout burn nav1 sh1 exitCap pending :=
  claimPayout_mono_of_ratio hS0 hS1 hRatio

theorem proratedClaimPayout_mono_exitCap {burn nav sh cap0 cap1 pending : Nat}
    (hCap : cap0 ≤ cap1) :
    proratedClaimPayout burn nav sh cap0 pending ≤
      proratedClaimPayout burn nav sh cap1 pending := by
  unfold proratedClaimPayout claimPayout
  have hDiv : burn * cap0 / pending ≤ burn * cap1 / pending :=
    Nat.div_le_div_right (Nat.mul_le_mul_left burn hCap)
  omega

/-- **Exact Loss-Bounded Queued-Withdrawal Payout Lower Bound**:
    Under `LossBoundedRatio nav0 sh0 nav1 sh1 L`, `proratedClaimPayout` drops by at most
    `ceilDiv (burn * L.num) L.den` (zero `+1` rounding slop). -/
theorem proratedClaimPayout_loss_bound {burn nav0 sh0 nav1 sh1 exitCap pending : Nat}
    {L : LossBudget}
    (hS0 : 0 < sh0) (hS1 : 0 < sh1) (hRatio : LossBoundedRatio nav0 sh0 nav1 sh1 L) :
    proratedClaimPayout burn nav0 sh0 exitCap pending - ceilDiv (burn * L.num) L.den ≤
      proratedClaimPayout burn nav1 sh1 exitCap pending := by
  have hLive : burn * nav0 / sh0 - ceilDiv (burn * L.num) L.den ≤ burn * nav1 / sh1 := by
    let q0 := burn * nav0 / sh0
    let q1 := burn * nav1 / sh1
    let r := ceilDiv (burn * L.num) L.den
    have hQ0 : q0 * sh0 ≤ burn * nav0 := Nat.div_mul_le_self (burn * nav0) sh0
    have hQ1 : burn * nav1 < (q1 + 1) * sh1 := by
      have hdm := Nat.div_add_mod (burn * nav1) sh1
      have hm := Nat.mod_lt (burn * nav1) hS1
      change sh1 * q1 + burn * nav1 % sh1 = burn * nav1 at hdm
      rw [Nat.mul_comm] at hdm
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have hR : burn * L.num ≤ r * L.den := le_ceilDiv_mul (burn * L.num) L.den L.hDen
    have hDenPos : 0 < sh0 * sh1 * L.den := Nat.mul_pos (Nat.mul_pos hS0 hS1) L.hDen
    have hStep1 : q0 * (sh0 * sh1 * L.den) ≤ burn * (nav0 * sh1 * L.den) := by
      have h := Nat.mul_le_mul_right (sh1 * L.den) hQ0
      have e1 : q0 * sh0 * (sh1 * L.den) = q0 * (sh0 * sh1 * L.den) := by ac_rfl
      have e2 : burn * nav0 * (sh1 * L.den) = burn * (nav0 * sh1 * L.den) := by ac_rfl
      rwa [e1, e2] at h
    have hStep2 : burn * (nav0 * sh1 * L.den) ≤
        burn * nav1 * (sh0 * L.den) + burn * L.num * (sh0 * sh1) := by
      have h := Nat.mul_le_mul_left burn hRatio
      have e1 : burn * (nav1 * sh0 * L.den + L.num * sh0 * sh1) =
          burn * nav1 * (sh0 * L.den) + burn * L.num * (sh0 * sh1) := by
        rw [Nat.mul_add]
        congr 1
        · ac_rfl
        · ac_rfl
      rwa [e1] at h
    have hStep3 : burn * nav1 * (sh0 * L.den) < (q1 + 1) * (sh0 * sh1 * L.den) := by
      have h := Nat.mul_lt_mul_of_pos_right hQ1 (Nat.mul_pos hS0 L.hDen)
      have e1 : (q1 + 1) * sh1 * (sh0 * L.den) = (q1 + 1) * (sh0 * sh1 * L.den) := by ac_rfl
      rwa [e1] at h
    have hStep4 : burn * L.num * (sh0 * sh1) ≤ r * (sh0 * sh1 * L.den) := by
      have h := Nat.mul_le_mul_right (sh0 * sh1) hR
      have e1 : r * L.den * (sh0 * sh1) = r * (sh0 * sh1 * L.den) := by ac_rfl
      rwa [e1] at h
    have hStrict : q0 * (sh0 * sh1 * L.den) < (q1 + r + 1) * (sh0 * sh1 * L.den) := by
      have eR : (q1 + 1) * (sh0 * sh1 * L.den) + r * (sh0 * sh1 * L.den) =
          (q1 + r + 1) * (sh0 * sh1 * L.den) := by
        rw [← Nat.add_mul]
        congr 1
        omega
      omega
    have hLt : q0 < q1 + r + 1 := Nat.lt_of_mul_lt_mul_right hStrict
    exact Nat.sub_le_of_le_add (by omega)
  unfold proratedClaimPayout claimPayout
  have hM := Nat.min_le_left (burn * nav0 / sh0) (burn * exitCap / pending)
  have hM2 := Nat.min_le_right (burn * nav0 / sh0) (burn * exitCap / pending)
  exact Nat.le_min.mpr ⟨Nat.le_trans (Nat.sub_le_sub_right hM _) hLive,
    Nat.le_trans (Nat.sub_le _ _) hM2⟩

theorem proratedClaimPayout_zero_loss {burn nav0 sh0 nav1 sh1 exitCap pending : Nat}
    {L : LossBudget}
    (hS0 : 0 < sh0) (hS1 : 0 < sh1)
    (hRatio : LossBoundedRatio nav0 sh0 nav1 sh1 L) (hZero : L.num = 0) :
    proratedClaimPayout burn nav0 sh0 exitCap pending ≤
      proratedClaimPayout burn nav1 sh1 exitCap pending := by
  have hB := proratedClaimPayout_loss_bound (burn := burn) (exitCap := exitCap) (pending := pending)
    hS0 hS1 hRatio
  have hCeil0 : ceilDiv 0 L.den = 0 := by
    rw [ceilDiv_eq 0 L.den]
    have hD := L.hDen
    exact Nat.div_eq_of_lt (by omega)
  rw [hZero, Nat.mul_zero, hCeil0, Nat.sub_zero] at hB
  exact hB

/-- Full-claim specialization for a snapshotted `exitCap = req * nav0 / sh0`. -/
theorem request_cap_loss_bound {req nav0 sh0 nav1 sh1 : Nat} {L : LossBudget}
    (hReq : 0 < req) (hS0 : 0 < sh0) (hS1 : 0 < sh1)
    (hRatio : LossBoundedRatio nav0 sh0 nav1 sh1 L) :
    let exitCap := req * nav0 / sh0
    exitCap - ceilDiv (req * L.num) L.den ≤ proratedClaimPayout req nav1 sh1 exitCap req := by
  intro exitCap
  have hEq : proratedClaimPayout req nav0 sh0 exitCap req = exitCap := by
    unfold proratedClaimPayout claimPayout
    have hCap : req * exitCap / req = exitCap := Nat.mul_div_cancel_left exitCap hReq
    rw [hCap]
    exact Nat.min_self exitCap
  have hB := proratedClaimPayout_loss_bound (burn := req) (exitCap := exitCap) (pending := req)
    hS0 hS1 hRatio
  rwa [hEq] at hB

/-! ### 4. Generic Floor-Mint / Ceil-Burn / Non-Dilution Lemmas -/

/-- Floor-minted deposit (`m = ⌊amt * sh / nav⌋`) is non-dilutive for both `cash ≤ nav`
    and `nav`. -/
theorem deposit_floor_nonDilutive {cash nav sh amt m : Nat}
    (hLe : cash ≤ nav) (hMint : m = amt * sh / nav) :
    cash * (sh + m) ≤ (cash + amt) * sh ∧ nav * (sh + m) ≤ (nav + amt) * sh := by
  have hm : m * nav ≤ amt * sh := by
    rw [hMint]
    exact Nat.div_mul_le_self _ _
  have hNavMono : nav * (sh + m) ≤ (nav + amt) * sh := by
    calc nav * (sh + m)
        = nav * sh + m * nav := by rw [Nat.mul_add, Nat.mul_comm nav m]
      _ ≤ nav * sh + amt * sh := Nat.add_le_add_left hm _
      _ = (nav + amt) * sh := (Nat.add_mul nav amt sh).symm
  have hCashMono : cash * (sh + m) ≤ (cash + amt) * sh := by
    have hcm : cash * m ≤ m * nav := by
      rw [Nat.mul_comm cash m]
      exact Nat.mul_le_mul_left m hLe
    calc cash * (sh + m)
        = cash * sh + cash * m := Nat.mul_add cash sh m
      _ ≤ cash * sh + m * nav := Nat.add_le_add_left hcm _
      _ ≤ cash * sh + amt * sh := Nat.add_le_add_left hm _
      _ = (cash + amt) * sh := (Nat.add_mul cash amt sh).symm
  exact ⟨hCashMono, hNavMono⟩

/-- Capped / floor-redeemed withdrawal (`out ≤ ⌊burn * nav / sh⌋`) is non-dilutive. -/
theorem withdraw_capped_nonDilutive {nav sh burn out : Nat}
    (hBurn : burn ≤ sh) (hOut : out ≤ burn * nav / sh) :
    nav * (sh - burn) ≤ (nav - out) * sh := by
  have hOutMul : out * sh ≤ burn * nav :=
    Nat.le_trans (Nat.mul_le_mul_right sh hOut) (Nat.div_mul_le_self (burn * nav) sh)
  have hBurnMul : burn * nav ≤ sh * nav := Nat.mul_le_mul_right nav hBurn
  have hEq1 : nav * (sh - burn) = nav * sh - nav * burn := Nat.mul_sub_left_distrib nav sh burn
  have hEq2 : (nav - out) * sh = nav * sh - out * sh := Nat.mul_sub_right_distrib nav out sh
  rw [hEq1, hEq2, Nat.mul_comm nav burn]
  omega

/-- Floor-redeemed withdrawal (`out = ⌊burn * nav / sh⌋`) is non-dilutive. -/
theorem withdraw_floor_nonDilutive {nav sh burn out : Nat}
    (hBurn : burn ≤ sh) (hOut : out = burn * nav / sh) :
    nav * (sh - burn) ≤ (nav - out) * sh :=
  withdraw_capped_nonDilutive hBurn (Nat.le_of_eq hOut)

/-- Ceil-burned withdrawal (`burn = ⌈out * sh / nav⌉`) is non-dilutive. -/
theorem withdraw_ceilBurn_nonDilutive {nav sh burn out : Nat}
    (hNav : 0 < nav) (hBurnEq : burn = ceilDiv (out * sh) nav) :
    nav * (sh - burn) ≤ (nav - out) * sh := by
  have hCeil : out * sh ≤ burn * nav := by
    rw [hBurnEq]
    exact le_ceilDiv_mul (out * sh) nav hNav
  have hEq1 : nav * (sh - burn) = nav * sh - nav * burn := Nat.mul_sub_left_distrib nav sh burn
  have hEq2 : (nav - out) * sh = nav * sh - out * sh := Nat.mul_sub_right_distrib nav out sh
  rw [hEq1, hEq2, Nat.mul_comm nav burn]
  omega

/-- Fixed-price deposit-then-redeem roundtrip never extracts more assets than deposited. -/
theorem floor_mint_redeem_roundtrip_le {amt sh nav : Nat} (hSh : 0 < sh) (_hNav : 0 < nav) :
    (amt * sh / nav) * nav / sh ≤ amt := by
  rw [Nat.div_le_iff_le_mul_add_pred hSh, Nat.mul_comm sh amt]
  have h1 : (amt * sh / nav) * nav ≤ amt * sh := Nat.div_mul_le_self (amt * sh) nav
  omega

/-- Post-deposit roundtrip: floor-minting `m = ⌊amt * sh / nav⌋` shares on a deposit of `amt`
    and immediately floor-redeeming `m` against the post-deposit pool `(nav + amt, sh + m)`
    never extracts more assets than deposited. -/
theorem floor_mint_postDeposit_redeem_le {amt sh nav : Nat} (hSh : 0 < sh) (_hNav : 0 < nav) :
    let m := amt * sh / nav
    m * (nav + amt) / (sh + m) ≤ amt := by
  intro m
  have hPos : 0 < sh + m := Nat.add_pos_left hSh m
  rw [Nat.div_le_iff_le_mul_add_pred hPos]
  have hm : m * nav ≤ amt * sh := Nat.div_mul_le_self (amt * sh) nav
  have hMul : m * (nav + amt) ≤ (sh + m) * amt := by
    calc m * (nav + amt)
        = m * nav + m * amt := Nat.mul_add m nav amt
      _ ≤ amt * sh + m * amt := Nat.add_le_add_right hm _
      _ = (sh + m) * amt := by
          rw [Nat.add_mul, Nat.mul_comm sh amt]
  omega

/-- Ceil-burn always covers the target withdrawal `out` upon floor-redemption. -/
theorem ceil_burn_redeem_roundtrip_ge {out sh nav : Nat} (hSh : 0 < sh) (hNav : 0 < nav) :
    out ≤ ceilDiv (out * sh) nav * nav / sh := by
  rw [Nat.le_div_iff_mul_le hSh]
  exact le_ceilDiv_mul (out * sh) nav hNav

end LeanSVM.Verify.SharePoolAuto

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.SharePoolAuto."
