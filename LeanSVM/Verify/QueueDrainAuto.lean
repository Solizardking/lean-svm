/-
  LeanSVM.Verify.QueueDrainAuto
  Generic delayed-withdrawal queue state machine, queued-vs-liquid solvency, cancel-requeue and
  partial-withdrawal conservation, sequential claimant drain termination, pro-rata/capped payout
  conservation across arbitrary claimant lists, and multi-leg `UInt64` waterfall/rebalance algebra
  for `lean-svm` Solana programs:
    1. Epoch/slot-delayed withdrawal queue algebra: `QueueMaturity`, `QueueState`, `OtherQueueStep`,
       `OtherQueueTrace` non-interference (`otherQueueTrace_preserves_covers`,
       `otherQueueTrace_proratedPayout_mono`), cancel-requeue conservation, partial-burn cap
       subadditivity (`prorated_cap_sum_le`, `prorated_cap_list_sum_le`), and queued-vs-liquid
       solvency (`queued_vs_liquid_solvency`).
    2. Generic list-sum, pigeonhole, filter, and `Nodup` drain helpers (`sum_eq_zero_iff`,
       `exists_pos_of_sum_pos`, `exists_lt_of_sum_lt`, `sum_le_sum_of_pointwise`,
       `sum_filter_pos`, `sum_congr_mem`, `sum_mem_le`, `nodup_two_prefix_tail`) and generic
       sequential drain trace machine (`DrainTrace` with `.preserves_inv`, `.measure_exact`,
       `.measure_zero_of_full`, `.headroom_preserved`).
    3. Sequential pro-rata and FIFO capped-payout conservation across arbitrary claimant lists:
       `seqProRataPayouts` (sum ≤ pool, exact zero-dust exhaustion, every claimant receives ≥
       initial pro-rata share) and `seqCappedPayouts` (sum = `min caps.sum pool`, full payout
       under solvency, pointwise cap bound).
    4. Multi-leg `UInt64` saturating-gain, 3-tier shortfall waterfall, senior-first credit
       conservation, and lock-rebalance dichotomy algebra (`satAddRoom_no_wrap`,
       `three_tier_shortfall_toNat`, `senior_credit_u64_conservation`,
       `lock_rebalance_dichotomy`).

  Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only).
  Clean default-budget kernel proofs with zero warnings.
-/
import LeanSVM.Verify.SharePoolAuto
import LeanSVM.Verify.ProRata
import LeanSVM.Verify.WaterfallAlgebra
import LeanSVM.Verify.TypedMath
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace LeanSVM.Verify.QueueDrainAuto

open LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.SharePoolAuto

/-! ### 1. Epoch/Slot-Delayed Withdrawal Queue & Queued-vs-Liquid Solvency -/

section DelayedQueue

/-- A queued withdrawal request is mature once both its explicit unlock slot and the account's
    deposit cooldown (`lastDeposit + cooldown`) have elapsed. -/
def QueueMaturity (unlockSlot lastDepositSlot cooldownSlots curSlot : Nat) : Prop :=
  unlockSlot ≤ curSlot ∧ lastDepositSlot + cooldownSlots ≤ curSlot

theorem QueueMaturity.mono {u d c t t' : Nat} (h : QueueMaturity u d c t) (ht : t ≤ t') :
    QueueMaturity u d c t' :=
  ⟨Nat.le_trans h.1 ht, Nat.le_trans h.2 ht⟩

theorem QueueMaturity.of_zero_delay {d t : Nat} (h : d ≤ t) :
    QueueMaturity t d 0 t :=
  ⟨Nat.le_refl t, by omega⟩

theorem QueueMaturity.of_add_delay {reqSlot delay d c t : Nat}
    (hUnlock : reqSlot + delay ≤ t) (hCool : d + c ≤ t) :
    QueueMaturity (reqSlot + delay) d c t :=
  ⟨hUnlock, hCool⟩

theorem QueueMaturity.u64_of_le {u d c t : UInt64}
    (hu : u ≤ t) (hd : d.toNat + c.toNat ≤ t.toNat) :
    QueueMaturity u.toNat d.toNat c.toNat t.toNat :=
  ⟨UInt64.le_iff_toNat_le.mp hu, hd⟩

/-- Abstract share-pool + delayed-withdrawal-queue state `(cash, totalShares, totalPending)`. -/
structure QueueState where
  cash : Nat
  totalShares : Nat
  totalPending : Nat

/-- Liquid (un-queued) shares in a `QueueState`. -/
def QueueState.liquidShares (q : QueueState) : Nat :=
  q.totalShares - q.totalPending

/-- Queue well-formedness: queued pending shares never exceed total shares. -/
def QueueState.WellFormed (q : QueueState) : Prop :=
  q.totalPending ≤ q.totalShares

/-- Coverage of a protected holder with `b` total shares and `p ≤ b` pending shares,
    ensuring both their pending shares fit in `totalPending` and their un-queued liquid shares
    `b - p` fit in `liquidShares`. -/
def QueueState.Covers (b p : Nat) (q : QueueState) : Prop :=
  b ≤ q.totalShares ∧ p ≤ b ∧ p ≤ q.totalPending ∧
    q.totalPending ≤ q.totalShares ∧ b - p ≤ q.liquidShares

theorem QueueState.covers_wellFormed {b p : Nat} {q : QueueState} (h : q.Covers b p) :
    q.WellFormed :=
  h.2.2.2.1

theorem QueueState.liquid_add_pending {q : QueueState} (h : q.WellFormed) :
    q.liquidShares + q.totalPending = q.totalShares :=
  Nat.sub_add_cancel h

theorem QueueState.totalShares_pos {b p : Nat} {q : QueueState} (hb : 0 < b) (h : q.Covers b p) :
    0 < q.totalShares :=
  Nat.lt_of_lt_of_le hb h.1

/-- One queue/pool operation by another participant that leaves the protected holder's `b` shares,
    `p` pending shares, and `b - p` un-queued liquid shares untouched. -/
inductive OtherQueueStep (b p : Nat) : QueueState → QueueState → Prop where
  | deposit (q : QueueState) (amt mint : Nat)
      (hMint : mint * q.cash ≤ amt * q.totalShares) :
      OtherQueueStep b p q ⟨q.cash + amt, q.totalShares + mint, q.totalPending⟩
  | donate (q : QueueState) (amt : Nat) :
      OtherQueueStep b p q ⟨q.cash + amt, q.totalShares, q.totalPending⟩
  | request (q : QueueState) (req : Nat)
      (hFit : q.totalPending + req + (b - p) ≤ q.totalShares) :
      OtherQueueStep b p q ⟨q.cash, q.totalShares, q.totalPending + req⟩
  | cancel (q : QueueState) (canc : Nat) (hFit : canc + p ≤ q.totalPending) :
      OtherQueueStep b p q ⟨q.cash, q.totalShares, q.totalPending - canc⟩
  | withdrawQueued (q : QueueState) (burn pay : Nat)
      (hBurn : burn + b ≤ q.totalShares) (hPend : burn + p ≤ q.totalPending)
      (hPay : pay ≤ burn * q.cash / q.totalShares) :
      OtherQueueStep b p q ⟨q.cash - pay, q.totalShares - burn, q.totalPending - burn⟩
  | withdrawInstant (q : QueueState) (burn pay : Nat)
      (hBurn : burn + b ≤ q.totalShares)
      (hLiq : q.totalPending + burn + (b - p) ≤ q.totalShares)
      (hPay : pay ≤ burn * q.cash / q.totalShares) :
      OtherQueueStep b p q ⟨q.cash - pay, q.totalShares - burn, q.totalPending⟩

/-- Reflexive-transitive interleaving of other participants' queue/pool operations. -/
inductive OtherQueueTrace (b p : Nat) : QueueState → QueueState → Prop where
  | refl (q : QueueState) : OtherQueueTrace b p q q
  | step {q0 q1 q2 : QueueState} (tr : OtherQueueTrace b p q0 q1)
      (st : OtherQueueStep b p q1 q2) : OtherQueueTrace b p q0 q2

theorem OtherQueueTrace.single {b p : Nat} {q0 q1 : QueueState} (st : OtherQueueStep b p q0 q1) :
    OtherQueueTrace b p q0 q1 :=
  .step (.refl q0) st

theorem OtherQueueTrace.trans {b p : Nat} {q0 q1 q2 : QueueState}
    (t1 : OtherQueueTrace b p q0 q1) (t2 : OtherQueueTrace b p q1 q2) :
    OtherQueueTrace b p q0 q2 := by
  induction t2 with
  | refl => exact t1
  | step _ st ih => exact .step ih st

theorem otherQueueStep_preserves {b p c0 s0 : Nat} {q1 q2 : QueueState}
    (hb : 0 < b) (hCov : q1.Covers b p) (hRat : c0 * q1.totalShares ≤ q1.cash * s0)
    (st : OtherQueueStep b p q1 q2) :
    q2.Covers b p ∧ c0 * q2.totalShares ≤ q2.cash * s0 := by
  obtain ⟨hbS, hpb, hpP, hPS, hLiqCov⟩ := hCov
  have hSpos : 0 < q1.totalShares := Nat.lt_of_lt_of_le hb hbS
  cases st with
  | deposit amt mint hMint =>
    dsimp only [QueueState.Covers, QueueState.liquidShares] at hbS hpb hpP hPS hLiqCov hRat hSpos ⊢
    have hStep : q1.cash * (q1.totalShares + mint) ≤ (q1.cash + amt) * q1.totalShares := by
      calc q1.cash * (q1.totalShares + mint)
          = q1.cash * q1.totalShares + mint * q1.cash := by
            rw [Nat.mul_add, Nat.mul_comm q1.cash mint]
        _ ≤ q1.cash * q1.totalShares + amt * q1.totalShares := Nat.add_le_add_left hMint _
        _ = (q1.cash + amt) * q1.totalShares := (Nat.add_mul q1.cash amt q1.totalShares).symm
    refine ⟨⟨Nat.le_add_right_of_le hbS, hpb, hpP, Nat.le_add_right_of_le hPS, by omega⟩, ?_⟩
    apply Nat.le_of_mul_le_mul_right _ hSpos
    calc c0 * (q1.totalShares + mint) * q1.totalShares
        = (c0 * q1.totalShares) * (q1.totalShares + mint) := by ac_rfl
      _ ≤ (q1.cash * s0) * (q1.totalShares + mint) := Nat.mul_le_mul_right _ hRat
      _ = s0 * (q1.cash * (q1.totalShares + mint)) := by ac_rfl
      _ ≤ s0 * ((q1.cash + amt) * q1.totalShares) := Nat.mul_le_mul_left _ hStep
      _ = (q1.cash + amt) * s0 * q1.totalShares := by ac_rfl
  | donate amt =>
    dsimp only [QueueState.Covers, QueueState.liquidShares] at hbS hpb hpP hPS hLiqCov hRat ⊢
    refine ⟨⟨hbS, hpb, hpP, hPS, hLiqCov⟩, ?_⟩
    exact Nat.le_trans hRat (Nat.mul_le_mul_right s0 (Nat.le_add_right q1.cash amt))
  | request req hFit =>
    dsimp only [QueueState.Covers, QueueState.liquidShares] at hbS hpb hpP hPS hLiqCov hRat ⊢
    exact ⟨⟨hbS, hpb, Nat.le_add_right_of_le hpP, by omega, by omega⟩, hRat⟩
  | cancel canc hFit =>
    dsimp only [QueueState.Covers, QueueState.liquidShares] at hbS hpb hpP hPS hLiqCov hRat ⊢
    exact ⟨⟨hbS, hpb, by omega, by omega, by omega⟩, hRat⟩
  | withdrawQueued burn pay hBurn hPend hPay =>
    dsimp only [QueueState.Covers, QueueState.liquidShares] at hbS hpb hpP hPS hLiqCov hRat hSpos ⊢
    have hStep := withdraw_capped_nonDilutive (by omega) hPay
    refine ⟨⟨by omega, hpb, by omega, by omega, by omega⟩, ?_⟩
    apply Nat.le_of_mul_le_mul_right _ hSpos
    calc c0 * (q1.totalShares - burn) * q1.totalShares
        = (c0 * q1.totalShares) * (q1.totalShares - burn) := by ac_rfl
      _ ≤ (q1.cash * s0) * (q1.totalShares - burn) := Nat.mul_le_mul_right _ hRat
      _ = s0 * (q1.cash * (q1.totalShares - burn)) := by ac_rfl
      _ ≤ s0 * ((q1.cash - pay) * q1.totalShares) := Nat.mul_le_mul_left _ hStep
      _ = (q1.cash - pay) * s0 * q1.totalShares := by ac_rfl
  | withdrawInstant burn pay hBurn hLiq hPay =>
    dsimp only [QueueState.Covers, QueueState.liquidShares] at hbS hpb hpP hPS hLiqCov hRat hSpos ⊢
    have hStep := withdraw_capped_nonDilutive (by omega) hPay
    refine ⟨⟨by omega, hpb, hpP, by omega, by omega⟩, ?_⟩
    apply Nat.le_of_mul_le_mul_right _ hSpos
    calc c0 * (q1.totalShares - burn) * q1.totalShares
        = (c0 * q1.totalShares) * (q1.totalShares - burn) := by ac_rfl
      _ ≤ (q1.cash * s0) * (q1.totalShares - burn) := Nat.mul_le_mul_right _ hRat
      _ = s0 * (q1.cash * (q1.totalShares - burn)) := by ac_rfl
      _ ≤ s0 * ((q1.cash - pay) * q1.totalShares) := Nat.mul_le_mul_left _ hStep
      _ = (q1.cash - pay) * s0 * q1.totalShares := by ac_rfl

/-- Across any interleaving of other participants' queue operations, protected share/pending
    coverage is preserved and the cash-per-share ratio never decreases. -/
theorem otherQueueTrace_preserves_covers {b p : Nat} {q0 q1 : QueueState}
    (hb : 0 < b) (hCov : q0.Covers b p) (tr : OtherQueueTrace b p q0 q1) :
    q1.Covers b p ∧ q0.cash * q1.totalShares ≤ q1.cash * q0.totalShares := by
  induction tr with
  | refl => exact ⟨hCov, Nat.le_refl _⟩
  | step _ st ih => exact otherQueueStep_preserves hb ih.1 ih.2 st

/-- Protected holder's `claimPayout` never shrinks across any `OtherQueueTrace`. -/
theorem otherQueueTrace_claimPayout_mono {b p xCap : Nat} {q0 q1 : QueueState}
    (hb : 0 < b) (hCov : q0.Covers b p) (tr : OtherQueueTrace b p q0 q1) :
    claimPayout b q0.cash q0.totalShares xCap ≤ claimPayout b q1.cash q1.totalShares xCap := by
  obtain ⟨hCov1, hRat⟩ := otherQueueTrace_preserves_covers hb hCov tr
  exact claimPayout_mono_of_ratio (q0.totalShares_pos hb hCov) (q1.totalShares_pos hb hCov1) hRat

/-- Protected holder's `proratedClaimPayout` never shrinks across any `OtherQueueTrace`. -/
theorem otherQueueTrace_proratedPayout_mono {b p burn xCap : Nat} {q0 q1 : QueueState}
    (hb : 0 < b) (hCov : q0.Covers b p) (tr : OtherQueueTrace b p q0 q1) :
    proratedClaimPayout burn q0.cash q0.totalShares xCap p ≤
      proratedClaimPayout burn q1.cash q1.totalShares xCap p := by
  obtain ⟨hCov1, hRat⟩ := otherQueueTrace_preserves_covers hb hCov tr
  exact proratedClaimPayout_mono_of_ratio (q0.totalShares_pos hb hCov)
    (q1.totalShares_pos hb hCov1) hRat

/-- Cancel-and-requeue conservation: cancelling `oldP ≤ totalPending` and re-queueing `newP`
    with `totalPending - oldP + newP ≤ totalShares` preserves `WellFormed` and total shares. -/
theorem cancel_requeue_conserves {q : QueueState} {oldP newP : Nat}
    (hOld : oldP ≤ q.totalPending) (hFit : q.totalPending - oldP + newP ≤ q.totalShares) :
    let q' : QueueState := ⟨q.cash, q.totalShares, q.totalPending - oldP + newP⟩
    q'.WellFormed ∧ q'.totalShares = q.totalShares ∧
      q'.totalPending + oldP = q.totalPending + newP := by
  refine ⟨hFit, rfl, ?_⟩
  dsimp only
  omega

/-- Partial withdrawal split: burning `0 < burn ≤ p` from a pending claim with payout bounded by
    pro-rata floor `pay ≤ burn * q.cash / q.totalShares` reduces `totalShares` and `totalPending`
    by `burn`, preserves `WellFormed`, satisfies `pay ≤ q.cash`, preserves the remaining
    cash-per-share ratio (`q.cash * q'.totalShares ≤ q'.cash * q.totalShares`), and clears `p`
    when `burn = p`. -/
theorem partial_withdraw_pending_split {q : QueueState} {p burn pay : Nat}
    (hWf : q.WellFormed) (hp : p ≤ q.totalPending) (hBurnPos : 0 < burn) (hBurn : burn ≤ p)
    (hPay : pay ≤ burn * q.cash / q.totalShares) :
    let q' : QueueState := ⟨q.cash - pay, q.totalShares - burn, q.totalPending - burn⟩
    q'.WellFormed ∧ p - burn ≤ q'.totalPending ∧ pay ≤ q.cash ∧
      q.cash * q'.totalShares ≤ q'.cash * q.totalShares ∧ (burn = p → p - burn = 0) := by
  dsimp only [QueueState.WellFormed] at hWf ⊢
  have hSpos : 0 < q.totalShares := by omega
  have hBurnLe : burn ≤ q.totalShares := by omega
  have hRatio := withdraw_capped_nonDilutive hBurnLe hPay
  have hPayLe : pay ≤ q.cash := by
    apply Nat.le_of_mul_le_mul_right _ hSpos
    have h1 : pay * q.totalShares ≤ burn * q.cash :=
      Nat.le_trans (Nat.mul_le_mul_right q.totalShares hPay) (Nat.div_mul_le_self _ _)
    have h2 : burn * q.cash ≤ q.cash * q.totalShares := by
      rw [Nat.mul_comm q.cash q.totalShares]
      exact Nat.mul_le_mul_right q.cash hBurnLe
    exact Nat.le_trans h1 h2
  refine ⟨by omega, by omega, hPayLe, hRatio, fun h => by omega⟩

/-- Floor-division superadditivity: `⌊a / d⌋ + ⌊b / d⌋ ≤ ⌊(a + b) / d⌋`. -/
theorem div_add_div_le_add_div (a b d : Nat) :
    a / d + b / d ≤ (a + b) / d := by
  by_cases hd : d = 0
  · subst hd
    simp only [Nat.div_zero, Nat.add_zero, Nat.le_refl]
  · have hPos : 0 < d := Nat.pos_of_ne_zero hd
    rw [Nat.le_div_iff_mul_le hPos, Nat.add_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self a d) (Nat.div_mul_le_self b d)

/-- Splitting a queued withdrawal into two partial burns `b1 + b2 ≤ pending` can NEVER extract
    more cap than the single exit cap `cap`. -/
theorem prorated_cap_sum_le {b1 b2 cap pending : Nat} (hP : 0 < pending)
    (hSum : b1 + b2 ≤ pending) :
    b1 * cap / pending + b2 * cap / pending ≤ cap := by
  have h1 : b1 * cap / pending + b2 * cap / pending ≤ (b1 * cap + b2 * cap) / pending :=
    div_add_div_le_add_div (b1 * cap) (b2 * cap) pending
  have h2 : (b1 * cap + b2 * cap) / pending ≤ (pending * cap) / pending := by
    rw [← Nat.add_mul]
    exact Nat.div_le_div_right (Nat.mul_le_mul_right cap hSum)
  rw [Nat.mul_div_cancel_left cap hP] at h2
  exact Nat.le_trans h1 h2

/-- Splitting a queued withdrawal into an arbitrary list of partial burns `burns` with
    `burns.sum ≤ pending` can NEVER extract more cap than `cap`. -/
theorem prorated_cap_list_sum_le (burns : List Nat) {cap pending : Nat} (hP : 0 < pending)
    (hSum : burns.sum ≤ pending) :
    (burns.map fun b => b * cap / pending).sum ≤ cap := by
  have hAux : ∀ (xs : List Nat),
      (xs.map fun b => b * cap / pending).sum ≤ (xs.sum * cap) / pending := by
    intro xs
    induction xs with
    | nil => simp only [List.map_nil, List.sum_nil, Nat.zero_mul, Nat.zero_div, Nat.le_refl]
    | cons x rest ih =>
      simp only [List.map_cons, List.sum_cons, Nat.add_mul]
      exact Nat.le_trans (Nat.add_le_add_left ih _)
        (div_add_div_le_add_div (x * cap) (rest.sum * cap) pending)
  have hBound : (burns.sum * cap) / pending ≤ (pending * cap) / pending :=
    Nat.div_le_div_right (Nat.mul_le_mul_right cap hSum)
  rw [Nat.mul_div_cancel_left cap hP] at hBound
  exact Nat.le_trans (hAux burns) hBound

/-- Queued-vs-liquid solvency: if queued shares `totalPending ≤ totalShares` are paid at most
    their pro-rata cash `pay ≤ totalPending * cash / totalShares`, then `pay ≤ cash` and the
    remaining liquid holders keep a non-decreasing cash-per-share ratio. -/
theorem queued_vs_liquid_solvency {q : QueueState} {pay : Nat}
    (hS : 0 < q.totalShares) (hWf : q.WellFormed)
    (hPay : pay ≤ q.totalPending * q.cash / q.totalShares) :
    pay ≤ q.cash ∧
      q.cash * q.liquidShares ≤ (q.cash - pay) * q.totalShares := by
  have hRatio := withdraw_capped_nonDilutive hWf hPay
  have hpLe : pay ≤ q.cash := by
    apply Nat.le_of_mul_le_mul_right _ hS
    have h1 : pay * q.totalShares ≤ q.totalPending * q.cash :=
      Nat.le_trans (Nat.mul_le_mul_right q.totalShares hPay) (Nat.div_mul_le_self _ _)
    have h2 : q.totalPending * q.cash ≤ q.cash * q.totalShares := by
      rw [Nat.mul_comm q.cash q.totalShares]
      exact Nat.mul_le_mul_right q.cash hWf
    exact Nat.le_trans h1 h2
  exact ⟨hpLe, hRatio⟩

/-- Protected-holder queued-vs-liquid solvency: under `q.Covers b p` with `0 < b`, draining all
    queued shares at most pro-rata (`pay ≤ q.totalPending * q.cash / q.totalShares`) leaves
    `pay ≤ q.cash`, preserves `b - p ≤ q.liquidShares`, and keeps the remaining liquid cash ratio
    non-decreasing for the protected holder's `b - p` liquid shares. -/
theorem covers_queued_vs_liquid_solvency {q : QueueState} {b p pay : Nat}
    (hb : 0 < b) (hCov : q.Covers b p)
    (hPay : pay ≤ q.totalPending * q.cash / q.totalShares) :
    pay ≤ q.cash ∧ b - p ≤ q.liquidShares ∧
      q.cash * q.liquidShares ≤ (q.cash - pay) * q.totalShares := by
  have ⟨hPayLe, hRatio⟩ := queued_vs_liquid_solvency (q.totalShares_pos hb hCov)
    (q.covers_wellFormed hCov) hPay
  exact ⟨hPayLe, hCov.2.2.2.2, hRatio⟩

end DelayedQueue

/-! ### 2. List-Sum Pigeonhole, Filter, `Nodup`, and Generic Sequential `DrainTrace` -/

section DrainMachine

/-- Sum of mapped `Nat` values is zero iff every element maps to zero. -/
theorem sum_eq_zero_iff {α : Type} (f : α → Nat) (xs : List α) :
    (xs.map f).sum = 0 ↔ ∀ x ∈ xs, f x = 0 := by
  induction xs with
  | nil => simp only [List.map_nil, List.sum_nil, List.not_mem_nil, false_implies, implies_true]
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, List.mem_cons]
    constructor
    · intro h x hx
      have ha : f a = 0 := by omega
      have hr : (rest.map f).sum = 0 := by omega
      rcases hx with rfl | hmem
      · exact ha
      · exact ih.mp hr x hmem
    · intro hall
      have ha : f a = 0 := hall a (Or.inl rfl)
      have hr : (rest.map f).sum = 0 := ih.mpr (fun x hx => hall x (Or.inr hx))
      omega

/-- Pigeonhole principle: if a mapped sum is positive, some element has a positive value. -/
theorem exists_pos_of_sum_pos {α : Type} (f : α → Nat) {xs : List α}
    (hPos : 0 < (xs.map f).sum) : ∃ x ∈ xs, 0 < f x := by
  induction xs with
  | nil => simp only [List.map_nil, List.sum_nil, Nat.lt_irrefl] at hPos
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons] at hPos
    by_cases ha : 0 < f a
    · exact ⟨a, List.mem_cons_self, ha⟩
    · have h0 : f a = 0 := Nat.eq_zero_of_not_pos ha
      obtain ⟨x, hx, hfx⟩ := ih (by omega)
      exact ⟨x, List.mem_cons_of_mem a hx, hfx⟩

/-- Pointwise dominance lifts to mapped list sums. -/
theorem sum_le_sum_of_pointwise {α : Type} {f g : α → Nat} {xs : List α}
    (hle : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (hle a List.mem_cons_self)
      (ih (fun x hx => hle x (List.mem_cons_of_mem a hx)))

/-- Strict pigeonhole: if `(xs.map f).sum < (xs.map g).sum`, some element satisfies `f x < g x`. -/
theorem exists_lt_of_sum_lt {α : Type} {f g : α → Nat} {xs : List α}
    (hlt : (xs.map f).sum < (xs.map g).sum) : ∃ x ∈ xs, f x < g x := by
  refine Classical.byContradiction fun hNone => ?_
  have hle : ∀ x ∈ xs, g x ≤ f x := fun x hx =>
    Nat.le_of_not_lt fun hlt' => hNone ⟨x, hx, hlt'⟩
  have hSum := sum_le_sum_of_pointwise hle
  omega

/-- Congruence of mapped list sums under pointwise equality on list members. -/
theorem sum_congr_mem {α : Type} {f g : α → Nat} {xs : List α}
    (heq : ∀ x ∈ xs, f x = g x) : (xs.map f).sum = (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [heq a List.mem_cons_self, ih (fun x hx => heq x (List.mem_cons_of_mem a hx))]

/-- Filtering out zero-valued entries preserves the mapped list sum. -/
theorem sum_filter_pos {α : Type} (f : α → Nat) (xs : List α) :
    ((xs.filter fun a => decide (0 < f a)).map f).sum = (xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    by_cases h : 0 < f x
    · simp only [decide_eq_true h, ↓reduceIte, List.map_cons, List.sum_cons, ih]
    · have h0 : f x = 0 := Nat.eq_zero_of_not_pos h
      rw [h0]
      simp only [Nat.lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, ih]

/-- Every member's mapped value is bounded by the total mapped sum. -/
theorem sum_mem_le {α : Type} (f : α → Nat) {xs : List α} {x : α} (hx : x ∈ xs) :
    f x ≤ (xs.map f).sum := by
  induction xs with
  | nil => cases hx
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih hmem) (Nat.le_add_left _ _)

/-- Stripping the head element from a `(k1 :: k2 :: e :: es).Nodup` list preserves `Nodup` on
    `k1 :: k2 :: es`. -/
theorem nodup_two_prefix_tail {α : Type} {k1 k2 e : α} {es : List α}
    (hnd : (k1 :: k2 :: e :: es).Nodup) : (k1 :: k2 :: es).Nodup := by
  have h1 := List.nodup_cons.mp hnd
  have h2 := List.nodup_cons.mp h1.2
  have h3 := List.nodup_cons.mp h2.2
  refine List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_cons.mpr ⟨fun h => ?_, h3.2⟩⟩
  · simp only [List.mem_cons] at h
    rcases h with rfl | h'
    · exact h1.1 List.mem_cons_self
    · exact h1.1 (List.mem_cons_of_mem k2 (List.mem_cons_of_mem e h'))
  · exact h2.1 (List.mem_cons_of_mem e h)

/-- Generic sequential drain trace processing a finite list of claimants/entries one by one. -/
inductive DrainTrace {S α : Type} (Step : S → α → S → Prop) : S → List α → S → Prop where
  | nil (s : S) : DrainTrace Step s [] s
  | cons {s0 s1 s2 : S} {a : α} {rest : List α}
      (st : Step s0 a s1) (tr : DrainTrace Step s1 rest s2) :
      DrainTrace Step s0 (a :: rest) s2

theorem DrainTrace.single {S α : Type} {Step : S → α → S → Prop} {s0 s1 : S} {a : α}
    (st : Step s0 a s1) : DrainTrace Step s0 [a] s1 :=
  .cons st (.nil s1)

theorem DrainTrace.append {S α : Type} {Step : S → α → S → Prop}
    {s0 s1 s2 : S} {xs ys : List α}
    (t1 : DrainTrace Step s0 xs s1) (t2 : DrainTrace Step s1 ys s2) :
    DrainTrace Step s0 (xs ++ ys) s2 := by
  induction t1 with
  | nil => exact t2
  | cons st _ ih => exact .cons st (ih t2)

/-- Lift a per-step invariant `Inv : S → List α → Prop` across an entire `DrainTrace`. -/
theorem DrainTrace.preserves_inv {S α : Type} {Step : S → α → S → Prop}
    {Inv : S → List α → Prop}
    (hStep : ∀ {s s' a rest}, Step s a s' → Inv s (a :: rest) → Inv s' rest)
    {s0 s1 : S} {xs : List α} (tr : DrainTrace Step s0 xs s1) (h0 : Inv s0 xs) :
    Inv s1 [] := by
  induction tr with
  | nil => exact h0
  | cons st _ ih => exact ih (hStep st h0)

/-- Exact measure conservation: if each drain step reduces `measure s` by `weight a`, then
    `measure sEnd + (xs.map weight).sum = measure s0`. -/
theorem DrainTrace.measure_exact {S α : Type} {Step : S → α → S → Prop}
    (measure : S → Nat) (weight : α → Nat)
    (hStep : ∀ {s s' a}, Step s a s' → measure s' + weight a = measure s)
    {s0 s1 : S} {xs : List α} (tr : DrainTrace Step s0 xs s1) :
    measure s1 + (xs.map weight).sum = measure s0 := by
  induction tr with
  | nil => simp only [List.map_nil, List.sum_nil, Nat.add_zero]
  | cons st _ ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := hStep st
    omega

/-- Exact zero-drain termination: when `measure s0 = (xs.map weight).sum`, draining all of `xs`
    drives `measure sEnd = 0`. -/
theorem DrainTrace.measure_zero_of_full {S α : Type} {Step : S → α → S → Prop}
    (measure : S → Nat) (weight : α → Nat)
    (hStep : ∀ {s s' a}, Step s a s' → measure s' + weight a = measure s)
    {s0 s1 : S} {xs : List α} (tr : DrainTrace Step s0 xs s1)
    (hFull : measure s0 = (xs.map weight).sum) :
    measure s1 = 0 := by
  have hEx := tr.measure_exact measure weight hStep
  omega

/-- Constructive existence of a full `DrainTrace` from a per-element progress hypothesis:
    if every element `x ∈ xs` can be stepped from any `Inv`-satisfying state while preserving
    `Inv`, then there exists a post-state `s1` reachable via `DrainTrace Step s0 xs s1` with
    `Inv s1`. -/
theorem DrainTrace.exists_of_step {S α : Type} {Step : S → α → S → Prop} {Inv : S → Prop}
    {s0 : S} {xs : List α} (h0 : Inv s0)
    (hProg : ∀ s x, Inv s → x ∈ xs → ∃ s', Step s x s' ∧ Inv s') :
    ∃ s1, DrainTrace Step s0 xs s1 ∧ Inv s1 := by
  induction xs generalizing s0 with
  | nil => exact ⟨s0, .nil s0, h0⟩
  | cons a rest ih =>
    obtain ⟨s1, hSt, hInv1⟩ := hProg s0 a h0 List.mem_cons_self
    obtain ⟨s2, hTr, hInv2⟩ :=
      ih hInv1 (fun s x hInv hx => hProg s x hInv (List.mem_cons_of_mem a hx))
    exact ⟨s2, .cons hSt hTr, hInv2⟩

/-- Monotone measure decrease: if each step decreases `measure` by at least `1`, then
    `measure sEnd + xs.length ≤ measure s0`. -/
theorem DrainTrace.measure_sub_length {S α : Type} {Step : S → α → S → Prop}
    (measure : S → Nat)
    (hStep : ∀ {s s' a}, Step s a s' → measure s' + 1 ≤ measure s)
    {s0 s1 : S} {xs : List α} (tr : DrainTrace Step s0 xs s1) :
    measure s1 + xs.length ≤ measure s0 := by
  induction tr with
  | nil => simp only [List.length_nil, Nat.add_zero, Nat.le_refl]
  | cons st _ ih =>
    simp only [List.length_cons]
    have h1 := hStep st
    omega

/-- Headroom preservation across a drain trace: if each step grows `bal s` by at most `inflow a`,
    then `bal s1 ≤ bal s0 + (xs.map inflow).sum`. -/
theorem DrainTrace.headroom_preserved {S α : Type} {Step : S → α → S → Prop}
    (bal : S → Nat) (inflow : α → Nat)
    (hStep : ∀ {s s' a}, Step s a s' → bal s' ≤ bal s + inflow a)
    {s0 s1 : S} {xs : List α} (tr : DrainTrace Step s0 xs s1) :
    bal s1 ≤ bal s0 + (xs.map inflow).sum := by
  induction tr with
  | nil => simp only [List.map_nil, List.sum_nil, Nat.add_zero, Nat.le_refl]
  | cons st _ ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := hStep st
    omega

end DrainMachine

/-! ### 3. Sequential Pro-Rata & Capped-Payout Conservation Across Arbitrary Claimant Lists -/

section ClaimantPayouts

/-- Sequential floored pro-rata payout list: each claimant `w` receives `⌊w * pool / totalW⌋`,
    and the remaining `(pool - q, totalW - w)` carries forward to subsequent claimants. -/
def seqProRataPayouts (pool totalW : Nat) : List Nat → List Nat
  | [] => []
  | w :: rest =>
    let q := mulDivNat w pool totalW
    q :: seqProRataPayouts (pool - q) (totalW - w) rest

theorem seqProRataPayouts_length (pool totalW : Nat) (ws : List Nat) :
    (seqProRataPayouts pool totalW ws).length = ws.length := by
  induction ws generalizing pool totalW with
  | nil => rfl
  | cons w rest ih =>
    simp only [seqProRataPayouts, List.length_cons, ih]

/-- **Sequential Pro-Rata Solvency Conservation**: total sequential pro-rata payouts across any
    claimant list `ws` with `ws.sum ≤ totalW` never exceed `pool`. -/
theorem seqProRataPayouts_sum_le_pool (pool totalW : Nat) (ws : List Nat)
    (hSum : ws.sum ≤ totalW) :
    (seqProRataPayouts pool totalW ws).sum ≤ pool := by
  induction ws generalizing pool totalW with
  | nil => simp only [seqProRataPayouts, List.sum_nil, Nat.zero_le]
  | cons w rest ih =>
    simp only [seqProRataPayouts, List.sum_cons] at hSum ⊢
    by_cases hT : totalW = 0
    · subst hT
      have hq : mulDivNat w pool 0 = 0 := Nat.div_zero _
      have hw : w = 0 := by omega
      subst hw
      rw [hq, Nat.sub_zero, Nat.zero_add]
      exact ih pool 0 (by omega)
    · have hTpos : 0 < totalW := Nat.pos_of_ne_zero hT
      have hqLe : mulDivNat w pool totalW ≤ pool :=
        proRata_payout_le_pool w pool totalW (by omega) hTpos
      have hRec := ih (pool - mulDivNat w pool totalW) (totalW - w) (by omega)
      omega

/-- **Exact Zero-Dust Exhaustion**: when all claimants drain sequentially (`ws.sum = totalW`) and
    at least one claimant has positive weight (specifically the last positive weight), the entire
    pool is paid out (`sum = pool`) with zero trapped dust! -/
theorem seqProRataPayouts_exact_exhaustion (pool totalW : Nat) (ws : List Nat)
    (hPos : 0 < totalW) (hFull : ws.sum = totalW) :
    (seqProRataPayouts pool totalW ws).sum = pool := by
  induction ws generalizing pool totalW with
  | nil =>
    simp only [List.sum_nil] at hFull
    omega
  | cons w rest ih =>
    simp only [seqProRataPayouts, List.sum_cons] at hFull ⊢
    by_cases hRest : rest.sum = 0
    · have hwEq : w = totalW := by omega
      subst hwEq
      have hq : mulDivNat w pool w = pool := by
        unfold mulDivNat
        exact Nat.mul_div_cancel_left pool hPos
      have hZero : (seqProRataPayouts (pool - pool) (w - w) rest).sum ≤ pool - pool :=
        seqProRataPayouts_sum_le_pool (pool - pool) (w - w) rest (by omega)
      rw [hq]
      omega
    · have hT' : 0 < totalW - w := by omega
      have hqLe : mulDivNat w pool totalW ≤ pool :=
        proRata_payout_le_pool w pool totalW (by omega) hPos
      have hRec := ih (pool - mulDivNat w pool totalW) (totalW - w) hT' (by omega)
      omega

/-- **Order-Independent Anti-Dilution Across Arbitrary Lists**: every claimant `k` in a
    sequential pro-rata drain receives AT LEAST their initial pro-rata share
    `⌊ws[k] * pool / totalW⌋`. -/
theorem seqProRataPayouts_ge_initial (pool totalW : Nat) (ws : List Nat)
    (hSum : ws.sum ≤ totalW) (k : Nat) (hk : k < ws.length) :
    mulDivNat (ws[k]'hk) pool totalW ≤
      (seqProRataPayouts pool totalW ws)[k]'(seqProRataPayouts_length pool totalW ws ▸ hk) := by
  induction ws generalizing pool totalW k with
  | nil => cases hk
  | cons w rest ih =>
    cases k with
    | zero =>
      simp only [seqProRataPayouts, List.getElem_cons_zero, Nat.le_refl]
    | succ k' =>
      simp only [List.length_cons] at hk
      have hk' : k' < rest.length := Nat.lt_of_succ_lt_succ hk
      simp only [List.sum_cons] at hSum
      simp only [seqProRataPayouts, List.getElem_cons_succ]
      by_cases hRest0 : rest.sum = 0
      · have hw0 : rest[k']'hk' = 0 := by
          have hmem : rest[k']'hk' ∈ rest := List.getElem_mem hk'
          have hAll := (sum_eq_zero_iff id rest).mp (by simpa only [List.map_id] using hRest0)
          exact hAll _ hmem
        rw [hw0]
        unfold mulDivNat
        simp only [Nat.zero_mul, Nat.zero_div, Nat.zero_le]
      · have hwLt : w < totalW := by omega
        have hStep := proRata_later_claimer_non_decreasing w (rest[k']'hk') pool totalW hwLt
        have hRec := ih (pool - mulDivNat w pool totalW) (totalW - w) (by omega) k' hk'
        exact Nat.le_trans hStep hRec

/-- Sequential FIFO capped payout list: each claimant with cap `c` receives `min c remainingPool`. -/
def seqCappedPayouts (pool : Nat) : List Nat → List Nat
  | [] => []
  | c :: rest =>
    let q := min c pool
    q :: seqCappedPayouts (pool - q) rest

theorem seqCappedPayouts_length (pool : Nat) (caps : List Nat) :
    (seqCappedPayouts pool caps).length = caps.length := by
  induction caps generalizing pool with
  | nil => rfl
  | cons c rest ih => simp only [seqCappedPayouts, List.length_cons, ih]

/-- **Exact FIFO Capped Payout Conservation**: total sequential capped payouts equal
    `min caps.sum pool`. -/
theorem seqCappedPayouts_sum_eq_min (pool : Nat) (caps : List Nat) :
    (seqCappedPayouts pool caps).sum = min caps.sum pool := by
  induction caps generalizing pool with
  | nil => simp only [seqCappedPayouts, List.sum_nil, Nat.zero_min]
  | cons c rest ih =>
    simp only [seqCappedPayouts, List.sum_cons, ih]
    omega

/-- Under full solvency (`caps.sum ≤ pool`), every claimant in a FIFO capped drain receives
    their exact full cap. -/
theorem seqCappedPayouts_full_of_solvent (pool : Nat) (caps : List Nat)
    (hSolv : caps.sum ≤ pool) :
    seqCappedPayouts pool caps = caps := by
  induction caps generalizing pool with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.sum_cons] at hSolv
    simp only [seqCappedPayouts]
    have hMin : min c pool = c := Nat.min_eq_left (by omega)
    rw [hMin, ih (pool - c) (by omega)]

/-- Every claimant in a FIFO capped drain receives at most their cap. -/
theorem seqCappedPayouts_le_cap (pool : Nat) (caps : List Nat) (k : Nat) (hk : k < caps.length) :
    (seqCappedPayouts pool caps)[k]'(seqCappedPayouts_length pool caps ▸ hk) ≤ caps[k]'hk := by
  induction caps generalizing pool k with
  | nil => cases hk
  | cons c rest ih =>
    cases k with
    | zero =>
      simp only [seqCappedPayouts, List.getElem_cons_zero]
      exact Nat.min_le_left c pool
    | succ k' =>
      simp only [seqCappedPayouts, List.getElem_cons_succ]
      exact ih (pool - min c pool) k' (Nat.lt_of_succ_lt_succ hk)

end ClaimantPayouts

/-! ### 4. Multi-Leg `UInt64` Saturating-Gain, Shortfall Waterfall & Lock-Rebalance Algebra -/

section MultiLegU64

/-- Saturating addition headroom: caps `g` to `min(g, min(UInt64.MAX - p, UInt64.MAX - t))`. -/
def satAddRoom (g p t : UInt64) : UInt64 :=
  let rp := (0xFFFFFFFFFFFFFFFF : UInt64) - p
  let rt := (0xFFFFFFFFFFFFFFFF : UInt64) - t
  let room := if rp < rt then rp else rt
  if g < room then g else room

/-- `satAddRoom g p t` never wraps when added to either `t` or `p`. -/
theorem satAddRoom_no_wrap (g p t : UInt64) :
    t.toNat + (satAddRoom g p t).toNat < 2 ^ 64 ∧
    p.toNat + (satAddRoom g p t).toNat < 2 ^ 64 := by
  unfold satAddRoom
  dsimp only
  have hlt := t.toNat_lt
  have hlp := p.toNat_lt
  have hmax : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := by decide
  have hrt : ((0xFFFFFFFFFFFFFFFF : UInt64) - t).toNat = 2 ^ 64 - 1 - t.toNat := by
    rw [u64_sub_toNat_noWrap (by omega), hmax]
  have hrp : ((0xFFFFFFFFFFFFFFFF : UInt64) - p).toNat = 2 ^ 64 - 1 - p.toNat := by
    rw [u64_sub_toNat_noWrap (by omega), hmax]
  let room := if (0xFFFFFFFFFFFFFFFF : UInt64) - p < (0xFFFFFFFFFFFFFFFF : UInt64) - t
    then (0xFFFFFFFFFFFFFFFF : UInt64) - p else (0xFFFFFFFFFFFFFFFF : UInt64) - t
  have hroom : room.toNat ≤ ((0xFFFFFFFFFFFFFFFF : UInt64) - t).toNat ∧
      room.toNat ≤ ((0xFFFFFFFFFFFFFFFF : UInt64) - p).toNat := by
    dsimp only [room]
    by_cases h : (0xFFFFFFFFFFFFFFFF : UInt64) - p < (0xFFFFFFFFFFFFFFFF : UInt64) - t
    · simp only [h, ↓reduceIte]
      exact ⟨Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp h), Nat.le_refl _⟩
    · simp only [h, ↓reduceIte]
      have hge : ((0xFFFFFFFFFFFFFFFF : UInt64) - t).toNat ≤
          ((0xFFFFFFFFFFFFFFFF : UInt64) - p).toNat :=
        Nat.le_of_not_lt fun hlt' => h (UInt64.lt_iff_toNat_lt.mpr hlt')
      exact ⟨Nat.le_refl _, hge⟩
  have hgain : (if g < room then g else room).toNat ≤ room.toNat := by
    by_cases h : g < room
    · simp only [h, ↓reduceIte]
      exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp h)
    · simp only [h, ↓reduceIte]
      exact Nat.le_refl _
  change t.toNat + (if g < room then g else room).toNat < 2 ^ 64 ∧
    p.toNat + (if g < room then g else room).toNat < 2 ^ 64
  omega

theorem minU64_toNat (a b : UInt64) : (minU64 a b).toNat = min a.toNat b.toNat := by
  unfold minU64
  by_cases h : a ≤ b
  · simp only [h, ↓reduceIte]
    exact (Nat.min_eq_left (UInt64.le_iff_toNat_le.mp h)).symm
  · simp only [h, ↓reduceIte]
    have hgt : b.toNat ≤ a.toNat := Nat.le_of_not_le fun hle => h (UInt64.le_iff_toNat_le.mpr hle)
    exact (Nat.min_eq_right hgt).symm

theorem minU64_le_left_toNat (a b : UInt64) : (minU64 a b).toNat ≤ a.toNat := by
  rw [minU64_toNat]
  exact Nat.min_le_left _ _

theorem minU64_le_right_toNat (a b : UInt64) : (minU64 a b).toNat ≤ b.toNat := by
  rw [minU64_toNat]
  exact Nat.min_le_right _ _

theorem sub_minU64_toNat (a b : UInt64) : (a - minU64 a b).toNat = a.toNat - b.toNat := by
  rw [u64_sub_toNat_noWrap (minU64_le_left_toNat a b), minU64_toNat]
  omega

/-- Exact 3-tier waterfall shortfall in `Nat`: draining `t1`, then `t2`, then `t3` from `loss`
    yields exact residual `loss - t1 - t2 - t3` with zero wrap. -/
theorem three_tier_shortfall_toNat (loss t1 t2 t3 : UInt64) :
    let d1 := minU64 loss t1
    let d2 := minU64 (loss - d1) t2
    let d3 := minU64 ((loss - d1) - d2) t3
    (((loss - d1) - d2) - d3).toNat = loss.toNat - t1.toNat - t2.toNat - t3.toNat := by
  dsimp only
  rw [sub_minU64_toNat, sub_minU64_toNat, sub_minU64_toNat]

/-- Exact `UInt64` senior-first credit conservation: `amt` repays `repay = minU64 amt fronted`
    to `senior` first and routes `toPool = amt - repay` to `pool`, conserving
    `senior' + pool' = senior + pool + amt` without wrap. -/
theorem senior_credit_u64_conservation (fronted senior pool amt : UInt64)
    (hBound : senior.toNat + pool.toNat + amt.toNat < 2 ^ 64) :
    let repay := minU64 amt fronted
    let toPool := amt - repay
    (senior + repay).toNat + (pool + toPool).toNat = senior.toNat + pool.toNat + amt.toNat ∧
    (fronted - repay).toNat + repay.toNat = fronted.toNat ∧
    (0 < toPool.toNat → fronted - repay = 0) := by
  dsimp only
  have hRepA : (minU64 amt fronted).toNat ≤ amt.toNat := minU64_le_left_toNat amt fronted
  have hRepF : (minU64 amt fronted).toNat ≤ fronted.toNat := minU64_le_right_toNat amt fronted
  have hSubA : (amt - minU64 amt fronted).toNat = amt.toNat - (minU64 amt fronted).toNat :=
    u64_sub_toNat_noWrap hRepA
  have hSubF : (fronted - minU64 amt fronted).toNat =
      fronted.toNat - (minU64 amt fronted).toNat :=
    u64_sub_toNat_noWrap hRepF
  have hAddS : (senior + minU64 amt fronted).toNat =
      senior.toNat + (minU64 amt fronted).toNat :=
    u64_add_toNat_noWrap (by omega)
  have hAddP : (pool + (amt - minU64 amt fronted)).toNat =
      pool.toNat + (amt - minU64 amt fronted).toNat :=
    u64_add_toNat_noWrap (by omega)
  refine ⟨by omega, by omega, fun hPos => ?_⟩
  have hMin := minU64_toNat amt fronted
  apply UInt64.toNat_inj.mp
  rw [hSubF, UInt64.toNat_zero]
  omega

/-- Generic `UInt64` lock-rebalance dichotomy and exact conservation: topping up `oldLock`
    toward `target` using free capital `cap` (or releasing excess when `target ≤ oldLock` under
    explicit non-overflow headroom `cap + (oldLock - target) < UInt64.size`) either reaches
    `target` exactly or exhausts `cap` to `0`, and strictly conserves
    `newCap.toNat + newLock.toNat = cap.toNat + oldLock.toNat` with zero `UInt64` wrap. -/
theorem lock_rebalance_dichotomy (oldLock target cap : UInt64)
    (hHeadroom : target ≤ oldLock → cap.toNat + (oldLock.toNat - target.toNat) < UInt64.size) :
    let newLock := if oldLock < target then oldLock + minU64 (target - oldLock) cap else target
    let newCap := if oldLock < target then cap - minU64 (target - oldLock) cap
      else cap + (oldLock - target)
    (newLock = target ∨ newCap = 0) ∧
      newCap.toNat + newLock.toNat = cap.toNat + oldLock.toNat := by
  dsimp only
  by_cases hlt : oldLock < target
  · simp only [hlt, ↓reduceIte]
    have hltN : oldLock.toNat < target.toNat := UInt64.lt_iff_toNat_lt.mp hlt
    have hDiff : (target - oldLock).toNat = target.toNat - oldLock.toNat :=
      u64_sub_toNat_noWrap (Nat.le_of_lt hltN)
    have hMin := minU64_toNat (target - oldLock) cap
    have hMinLeCap : (minU64 (target - oldLock) cap).toNat ≤ cap.toNat :=
      minU64_le_right_toNat (target - oldLock) cap
    have hMinLeDiff : (minU64 (target - oldLock) cap).toNat ≤ target.toNat - oldLock.toNat := by
      have hL := minU64_le_left_toNat (target - oldLock) cap
      omega
    have hFit : oldLock.toNat + (minU64 (target - oldLock) cap).toNat < 2 ^ 64 := by
      have := target.toNat_lt
      omega
    have hAddLock : (oldLock + minU64 (target - oldLock) cap).toNat =
        oldLock.toNat + (minU64 (target - oldLock) cap).toNat :=
      u64_add_toNat_noWrap hFit
    have hSubCap : (cap - minU64 (target - oldLock) cap).toNat =
        cap.toNat - (minU64 (target - oldLock) cap).toNat :=
      u64_sub_toNat_noWrap hMinLeCap
    refine ⟨?_, by omega⟩
    by_cases hCover : (target - oldLock).toNat ≤ cap.toNat
    · left
      apply UInt64.toNat_inj.mp
      have hEq : (minU64 (target - oldLock) cap).toNat = target.toNat - oldLock.toNat := by
        rw [hMin, Nat.min_eq_left hCover, hDiff]
      omega
    · right
      apply UInt64.toNat_inj.mp
      have hEq : (minU64 (target - oldLock) cap).toNat = cap.toNat := by
        rw [hMin, Nat.min_eq_right (Nat.le_of_not_le hCover)]
      rw [hSubCap, hEq, UInt64.toNat_zero]
      omega
  · simp only [hlt, ↓reduceIte]
    have hLeN : target.toNat ≤ oldLock.toNat :=
      Nat.le_of_not_lt fun h => hlt (UInt64.lt_iff_toNat_lt.mpr h)
    have hLe : target ≤ oldLock := UInt64.le_iff_toNat_le.mpr hLeN
    have hDiff : (oldLock - target).toNat = oldLock.toNat - target.toNat :=
      u64_sub_toNat_noWrap hLeN
    have hRoom : cap.toNat + (oldLock - target).toNat < 2 ^ 64 := by
      have hR := hHeadroom hLe
      have hSz : UInt64.size = 2 ^ 64 := rfl
      omega
    have hAddCap : (cap + (oldLock - target)).toNat =
        cap.toNat + (oldLock - target).toNat :=
      u64_add_toNat_noWrap hRoom
    exact ⟨Or.inl trivial, by omega⟩

end MultiLegU64

end LeanSVM.Verify.QueueDrainAuto

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.QueueDrainAuto."
