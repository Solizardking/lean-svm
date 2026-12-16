/-
  Examples.Falcon512SqueezeRefine
  Refinement of the on-chain SHAKE256 squeeze (`sampleBlock`/`squeezeLoop`, the HashToPoint
  rejection sampler) against `LeanSVM.Falcon512.hashToPointLoop`.

  - `rateBytes_mem`: the spec's 136 rate bytes of `stOf` are the raw state bytes in memory.
  - `sampleBlock_spec`: one pass over the 68 big-endian 16-bit words appends exactly
    `blockSamples` of those bytes to the samples in `C` (capped at 512), with the counter
    tracking how many are stored (`Cagree`).
  - `squeezeLoop_spec`: the loop follows `hashToPointLoop` block by block (permuting between
    blocks via `permute_spec`); on spec success `C` holds the spec array, on spec fuel
    exhaustion the machine returns an error.
  - `squeeze_spec`: from a zeroed counter, the machine's 64-block budget agrees with the
    spec's 1024 (`hashToPointLoop_mono`).
-/
import Examples.Falcon512ShakeRefine

set_option autoImplicit false
set_option linter.unusedSimpArgs false

open LeanSVM LeanSVM.Verify
open Examples.Falcon512Verify Examples.Falcon512Refine Examples.Falcon512KeccakRefine
  Examples.Falcon512ShakeRefine

namespace Examples.Falcon512SqueezeRefine

theorem u64_roundtrip (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    Keccak256.u64ToLeBytes (Keccak256.leU64 b0 b1 b2 b3 b4 b5 b6 b7) = [b0, b1, b2, b3, b4, b5, b6, b7] := by
  have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have h2 := b2.toNat_lt; have h3 := b3.toNat_lt
  have h4 := b4.toNat_lt; have h5 := b5.toNat_lt; have h6 := b6.toNat_lt; have h7 := b7.toNat_lt
  unfold Keccak256.u64ToLeBytes Keccak256.leU64
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.mp <;>
    rw [UInt8.toNat_ofNat'] <;> omega

/-- The `k` state bytes from offset `p`. -/
def RBfrom (s : SvmState) (scr : UInt64) : Nat → Nat → List UInt8
  | _, 0 => []
  | p, k + 1 => s.mem (scr + (ST_OFF + UInt64.ofNat p)) :: RBfrom s scr (p + 1) k

theorem rateBytes_mem (s : SvmState) (scr : UInt64) :
    Shake256.rateBytes (stOf s scr) = RBfrom s scr 0 136 := by
  simp only [Shake256.rateBytes, stOf, readU64_leU64, u64_roundtrip, RBfrom, List.cons_append,
    List.nil_append, List.append_nil]
  simp only [UInt64.add_assoc, UInt64.reduceAdd, UInt64.reduceMul, UInt64.reduceOfNat, Nat.reduceAdd]

theorem ldU64_intro (P : SvmState → Prop) (scr off : UInt64) (f : UInt64 → SolanaM Unit)
    (s : SvmState) (h : ∀ x, x = s.readU64 (scr + off) → Post P (f x s)) :
    Post P ((loadU64 scr off >>= f) s) := h _ rfl


/-- Accepted-sample counter. -/
def CntOf (s : SvmState) (scr : UInt64) : Nat := (s.readU64 (scr + (META_OFF + M_CNT))).toNat

/-- `C` holds the first `min |acc| 512` samples and the counter says how many. -/
def Cagree (s : SvmState) (scr : UInt64) (acc : List Nat) : Prop :=
  CntOf s scr = min acc.length 512 ∧ ∀ i, i < min acc.length 512 → A s scr C_OFF i = acc[i]!

/-- Frame of the sampler: only `C` and the metadata words change. -/
def SFrame (s s' : SvmState) (scr : UInt64) : Prop :=
  ∀ x, ¬ inSpanNat (scr + C_OFF) 4096 x → ¬ inSpanNat (scr + (META_OFF + M_CNT)) 8 x → s'.mem x = s.mem x

theorem app_get (acc r : List Nat) (i : Nat) (hi : i < acc.length) : (acc ++ r)[i]! = acc[i]! := by
  rw [getElem!_pos (acc ++ r) i (by simp; omega), getElem!_pos acc i hi, List.getElem_append_left hi]

theorem app_get_len (acc r : List Nat) (x : Nat) : (acc ++ x :: r)[acc.length]! = x := by
  rw [getElem!_pos (acc ++ x :: r) acc.length (by simp)]; simp

theorem st_byte_addr (scr : UInt64) (q : Nat) (hm : scr.toNat + 27904 ≤ 2 ^ 64) (hq : q < 200) :
    (scr + (ST_OFF + UInt64.ofNat q)).toNat = scr.toNat + 20480 + q := by
  rw [pos_addr scr _ hm (by rw [UInt64.toNat_ofNat']; omega), UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (by omega)]

theorem RBfrom_congr (s s' : SvmState) (scr : UInt64)
    (h : ∀ q, q < 136 → s'.mem (scr + (ST_OFF + UInt64.ofNat q)) = s.mem (scr + (ST_OFF + UInt64.ofNat q))) :
    ∀ k p, p + k ≤ 136 → RBfrom s' scr p k = RBfrom s scr p k := by
  intro k
  induction k with
  | zero => intro p _; rfl
  | succ k ih => intro p hp; simp only [RBfrom]; rw [h p (by omega), ih (p + 1) (by omega)]

theorem SFrame_RB (s s' : SvmState) (scr : UInt64) (hm : scr.toNat + 27904 ≤ 2 ^ 64)
    (hf : SFrame s s' scr) : ∀ k p, p + k ≤ 136 → RBfrom s' scr p k = RBfrom s scr p k := by
  apply RBfrom_congr; intro q hq
  have ha := st_byte_addr scr q hm (by omega)
  have eC : (scr + C_OFF).toNat = scr.toNat + 8192 := by
    have h0 : C_OFF.toNat = 8192 := rfl
    rw [UInt64.toNat_add, h0]; exact Nat.mod_eq_of_lt (by omega)
  have eM : (scr + (META_OFF + M_CNT)).toNat = scr.toNat + 21528 := by
    have h0 : (META_OFF + M_CNT).toNat = 21528 := rfl
    rw [UInt64.toNat_add, h0]; exact Nat.mod_eq_of_lt (by omega)
  apply hf <;> unfold inSpanNat <;> simp only [ha, eC, eM] <;> omega

theorem Cagree_full (s : SvmState) (scr : UInt64) (acc r : List Nat) (hl : 512 ≤ acc.length)
    (h : Cagree s scr acc) : Cagree s scr (acc ++ r) := by
  obtain ⟨hc, ha⟩ := h
  have e1 : min acc.length 512 = 512 := by omega
  have e2 : min (acc ++ r).length 512 = 512 := by simp; omega
  refine ⟨by rw [hc, e1, e2], fun i hi => ?_⟩
  rw [e2] at hi
  rw [ha i (by omega), app_get acc r i (by omega)]

theorem blockSamples_cons (b0 b1 : UInt8) (rest : List UInt8) :
    Falcon512.blockSamples (b0 :: b1 :: rest) =
      if b0.toNat * 256 + b1.toNat < 61445 then ((b0.toNat * 256 + b1.toNat) % 12289) ::
        Falcon512.blockSamples rest
      else Falcon512.blockSamples rest := rfl

theorem sampleBlock_spec (scr : UInt64) (hm : scr.toNat + 27904 ≤ 2 ^ 64) :
    ∀ (m : Nat) (t : UInt64) (s : SvmState) (acc : List Nat), t.toNat + m = 68 → Cagree s scr acc →
      Post (fun s' => Cagree s' scr
          (acc ++ Falcon512.blockSamples (RBfrom s scr (2 * t.toNat) (136 - 2 * t.toNat))) ∧
          SFrame s s' scr)
        (sampleBlock scr t s) := by
  have hFC : Fits scr C_OFF := by unfold Fits; show scr.toNat + 8192 + 4096 ≤ _; omega
  have eC : (scr + C_OFF).toNat = scr.toNat + 8192 := by
    have h0 : C_OFF.toNat = 8192 := rfl
    rw [UInt64.toNat_add, h0]; exact Nat.mod_eq_of_lt (by omega)
  have eM : (scr + (META_OFF + M_CNT)).toNat = scr.toNat + 21528 := by
    have h0 : (META_OFF + M_CNT).toNat = 21528 := rfl
    rw [UInt64.toNat_add, h0]; exact Nat.mod_eq_of_lt (by omega)
  have eMC : (scr + (META_OFF + M_CNT)).toNat = scr.toNat + 21528 := by
    have h0 : (META_OFF + M_CNT).toNat = 21528 := rfl
    rw [UInt64.toNat_add, h0]; exact Nat.mod_eq_of_lt (by omega)
  intro m
  induction m with
  | zero =>
    intro t s acc ht hC
    rw [sampleBlock.eq_1]
    have : ¬ t < 68 := by rw [UInt64.lt_iff_toNat_lt]; show ¬ t.toNat < 68; omega
    simp only [this, ↓reduceIte]
    refine ⟨s, rfl, ?_, fun _ _ _ => rfl⟩
    rw [show 136 - 2 * t.toNat = 0 by omega]
    simp only [RBfrom, Falcon512.blockSamples, List.append_nil]; exact hC
  | succ m ih =>
    intro t s acc ht hC
    rw [sampleBlock.eq_1]
    have hlt : t < 68 := by rw [UInt64.lt_iff_toNat_lt]; show t.toNat < 68; omega
    simp only [hlt, ↓reduceIte]
    refine ldU64_intro _ _ _ _ _ ?_; intro cnt hcnt
    refine ld8_intro _ _ _ _ _ ?_; intro hi hhi
    refine ld8_intro _ _ _ _ _ ?_; intro lo hlo
    have hcn : cnt.toNat = min acc.length 512 := by rw [hcnt]; exact hC.1
    -- the two bytes are the head of the remaining byte list
    have hRB : RBfrom s scr (2 * t.toNat) (136 - 2 * t.toNat) =
        hi :: lo :: RBfrom s scr (2 * (t + 1).toNat) (136 - 2 * (t + 1).toNat) := by
      have ht1 : (t + 1).toNat = t.toNat + 1 := by
        rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by show t.toNat + 1 < 2 ^ 64; omega)
      rw [show 136 - 2 * t.toNat = (136 - 2 * (t + 1).toNat) + 1 + 1 by omega]
      simp only [RBfrom]
      rw [show 2 * t.toNat + 1 + 1 = 2 * (t + 1).toNat by omega, hhi, hlo]
      have hA1 : scr + (ST_OFF + UInt64.ofNat (2 * t.toNat)) = scr + (ST_OFF + 2 * t) := by
        apply UInt64.toNat_inj.mp
        rw [st_byte_addr scr _ hm (by omega), pos_addr scr _ hm (by
          rw [UInt64.toNat_mul]; show (2 % 2 ^ 64 * t.toNat) % 2 ^ 64 < 200; omega)]
        rw [UInt64.toNat_mul]; show _ = _ + (2 % 2 ^ 64 * t.toNat) % 2 ^ 64; omega
      have hA2 : scr + (ST_OFF + UInt64.ofNat (2 * t.toNat + 1)) = scr + (ST_OFF + 2 * t + 1) := by
        apply UInt64.toNat_inj.mp
        rw [st_byte_addr scr _ hm (by omega)]
        have h2t : (ST_OFF + 2 * t + 1).toNat = 20480 + 2 * t.toNat + 1 := by
          rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul]
          show ((20480 % 2 ^ 64 + (2 % 2 ^ 64 * t.toNat) % 2 ^ 64) % 2 ^ 64 + 1 % 2 ^ 64) % 2 ^ 64 = _
          omega
        rw [UInt64.toNat_add, h2t]; omega
      rw [hA1, hA2]
    rw [hRB]
    have hw : (hi.toUInt64 * 256 + lo.toUInt64).toNat = hi.toNat * 256 + lo.toNat := by
      have := hi.toNat_lt; have := lo.toNat_lt
      rw [UInt64.toNat_add, UInt64.toNat_mul, UInt8.toNat_toUInt64, UInt8.toNat_toUInt64]
      show ((hi.toNat * 256 % 2 ^ 64) + lo.toNat) % 2 ^ 64 = _
      omega
    rw [blockSamples_cons]
    have hN : N.toNat = 512 := rfl
    have hQ : Q.toNat = 12289 := rfl
    have htt : (t + 1).toNat = t.toNat + 1 := by
      rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by show t.toNat + 1 < 2 ^ 64; omega)
    have hRB1 : ∀ s2 : SvmState, SFrame s s2 scr →
        RBfrom s2 scr (2 * (t + 1).toNat) (136 - 2 * (t + 1).toNat) =
          RBfrom s scr (2 * (t + 1).toNat) (136 - 2 * (t + 1).toNat) := fun s2 hf =>
      SFrame_RB s s2 scr hm hf _ _ (by omega)
    by_cases hc : (decide (cnt < N) && decide (hi.toUInt64 * 256 + lo.toUInt64 < 61445)) = true
    · have hcN : cnt.toNat < 512 ∧ hi.toNat * 256 + lo.toNat < 61445 := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, hw, hN, UInt64.reduceToNat] at hc
        exact ⟨hc.1, hc.2⟩
      simp only [hc, ↓reduceIte]
      have hcl : cnt.toNat = acc.length := by omega
      show Post _ (sampleBlock scr (t + 1)
        ((s.writeU64 (scr + (C_OFF + cnt * 8)) ((hi.toUInt64 * 256 + lo.toUInt64) % Q)).writeU64
          (scr + (META_OFF + M_CNT)) (cnt + 1)))
      have hia : scr + (C_OFF + cnt * 8) = ia scr C_OFF (UInt64.ofNat acc.length) := by
        unfold ia; rw [← hcl, UInt64.ofNat_toNat]
      rw [hia]
      generalize hv : (hi.toUInt64 * 256 + lo.toUInt64) % Q = v
      have hvn : v.toNat = (hi.toNat * 256 + lo.toNat) % 12289 := by
        rw [← hv, UInt64.toNat_mod, hw, hQ]
      generalize hs1 : s.writeU64 (ia scr C_OFF (UInt64.ofNat acc.length)) v = s1
      generalize hs2 : s1.writeU64 (scr + (META_OFF + M_CNT)) (cnt + 1) = s2
      have hlenia := ia_toNat scr C_OFF hFC acc.length (by omega)
      have hCC : (C_OFF).toNat = 8192 := rfl
      have h8 : (8 : UInt64).toNat = 8 := rfl
      -- the metadata write does not touch `C`
      have hA21 : ∀ i, i < 512 → A s2 scr C_OFF i = A s1 scr C_OFF i := by
        intro i hi512
        apply Examples.Falcon512SigRefine.A_eq_of_mem s1 s2 scr C_OFF hFC i hi512
        intro x hx; rw [← hs2]
        apply mem_writeU64_outside_span _ _ x _ (by rw [eMC]; omega)
        intro hin; unfold inSpan at hin hx; rw [h8, eMC] at hin
        rw [h8, ia_toNat scr C_OFF hFC i hi512, hCC] at hx; omega
      have hC2 : Cagree s2 scr (acc ++ [(hi.toNat * 256 + lo.toNat) % 12289]) := by
        refine ⟨?_, fun i hi' => ?_⟩
        · unfold CntOf; rw [← hs2, readU64_writeU64_same']
          have : (cnt + 1).toNat = cnt.toNat + 1 := by
            rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by show cnt.toNat + 1 < 2 ^ 64; omega)
          rw [this]; simp; omega
        · have hl : (acc ++ [(hi.toNat * 256 + lo.toNat) % 12289]).length = acc.length + 1 := by simp
          rw [hl] at hi'
          rw [hA21 i (by omega), ← hs1, A_write s scr C_OFF hFC acc.length (by omega) v i (by omega)]
          by_cases hie : i = acc.length
          · rw [if_pos hie, hie, hvn, app_get_len acc [] _]
          · rw [if_neg hie, hC.2 i (by omega), app_get acc _ i (by omega)]
      have hF2 : SFrame s s2 scr := by
        intro x hxC hxM
        rw [← hs2, ← hs1]
        unfold inSpanNat at hxC hxM; rw [eC] at hxC; rw [eM] at hxM
        rw [mem_writeU64_outside_span _ _ x _ (by rw [eMC]; omega)
            (by unfold inSpan; rw [h8, eMC]; omega),
          mem_writeU64_outside_span _ _ x _ (by rw [hlenia, hCC]; omega)
            (by unfold inSpan; rw [h8, hlenia, hCC]; omega)]
      obtain ⟨s3, e3, hC3, hF3⟩ := ih (t + 1) s2 _ (by
        have : (t + 1).toNat = t.toNat + 1 := by
          rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by show t.toNat + 1 < 2 ^ 64; omega)
        omega) hC2
      refine ⟨s3, e3, ?_, fun x hxC hxM => (hF3 x hxC hxM).trans (hF2 x hxC hxM)⟩
      rw [if_pos hcN.2]
      rw [hRB1 s2 hF2, List.append_assoc, List.singleton_append] at hC3
      exact hC3
    · have hc' : (decide (cnt < N) && decide (hi.toUInt64 * 256 + lo.toUInt64 < 61445)) = false := by
        simpa using hc
      simp only [hc', Bool.false_eq_true, ↓reduceIte]
      have ht1 : (t + 1).toNat + m = 68 := by
        have : (t + 1).toNat = t.toNat + 1 := by
          rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by show t.toNat + 1 < 2 ^ 64; omega)
        omega
      by_cases hwb : hi.toNat * 256 + lo.toNat < 61445
      · have hfull : 512 ≤ acc.length := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt, hw, hN, UInt64.reduceToNat] at hc'
          omega
        obtain ⟨s3, e3, hC3, hF3⟩ := ih (t + 1) s _ ht1
          (Cagree_full s scr acc [(hi.toNat * 256 + lo.toNat) % 12289] hfull hC)
        refine ⟨s3, e3, ?_, hF3⟩
        rw [if_pos hwb]
        rw [List.append_assoc, List.singleton_append] at hC3
        exact hC3
      · obtain ⟨s3, e3, hC3, hF3⟩ := ih (t + 1) s acc ht1 hC
        exact ⟨s3, e3, by rw [if_neg hwb]; exact hC3, hF3⟩

theorem lane_frame (s s' : SvmState) (scr : UInt64) (hm : scr.toNat + 27904 ≤ 2 ^ 64) (i : Nat)
    (hi : i < 25) (h : ∀ x, (scr.toNat + 20480 + 8 * i ≤ x.toNat ∧ x.toNat < scr.toNat + 20480 + 8 * i + 8) →
      s'.mem x = s.mem x) :
    lane s' scr i = lane s scr i := by
  have hb := lane_base scr i hm hi
  unfold lane; congr 1
  apply readU64_eq_of_memEqRange (by rw [hb]; omega)
  intro y hy; unfold inSpan at hy
  have h8 : (8 : UInt64).toNat = 8 := rfl
  rw [hb, h8] at hy; exact h y hy

theorem stOf_SFrame (s s' : SvmState) (scr : UInt64) (hm : scr.toNat + 27904 ≤ 2 ^ 64)
    (hf : SFrame s s' scr) : stOf s' scr = stOf s scr := by
  have eC : (scr + C_OFF).toNat = scr.toNat + 8192 := by
    have h0 : C_OFF.toNat = 8192 := rfl
    rw [UInt64.toNat_add, h0]; exact Nat.mod_eq_of_lt (by omega)
  have eM : (scr + (META_OFF + M_CNT)).toNat = scr.toNat + 21528 := by
    have h0 : (META_OFF + M_CNT).toNat = 21528 := rfl
    rw [UInt64.toNat_add, h0]; exact Nat.mod_eq_of_lt (by omega)
  have key : ∀ i, i < 25 → lane s' scr i = lane s scr i := fun i hi =>
    lane_frame s s' scr hm i hi (fun x hx => hf x (by unfold inSpanNat; rw [eC]; omega)
      (by unfold inSpanNat; rw [eM]; omega))
  rw [stOf_lanes, stOf_lanes]
  simp only [key _ (by decide : (0:Nat) < 25), key 1 (by decide), key 2 (by decide), key 3 (by decide),
    key 4 (by decide), key 5 (by decide), key 6 (by decide), key 7 (by decide), key 8 (by decide),
    key 9 (by decide), key 10 (by decide), key 11 (by decide), key 12 (by decide), key 13 (by decide),
    key 14 (by decide), key 15 (by decide), key 16 (by decide), key 17 (by decide), key 18 (by decide),
    key 19 (by decide), key 20 (by decide), key 21 (by decide), key 22 (by decide), key 23 (by decide),
    key 24 (by decide)]

theorem RCHeld_SFrame (s s' : SvmState) (scr : UInt64) (hm : scr.toNat + 27904 ≤ 2 ^ 64)
    (hf : SFrame s s' scr) (h : RCHeld s scr) : RCHeld s' scr := by
  intro i hi
  rw [← h i hi]
  have ha := rc_addr scr i hm hi
  have eC : (scr + C_OFF).toNat = scr.toNat + 8192 := by
    have h0 : C_OFF.toNat = 8192 := rfl
    rw [UInt64.toNat_add, h0]; exact Nat.mod_eq_of_lt (by omega)
  have eM : (scr + (META_OFF + M_CNT)).toNat = scr.toNat + 21528 := by
    have h0 : (META_OFF + M_CNT).toNat = 21528 := rfl
    rw [UInt64.toNat_add, h0]; exact Nat.mod_eq_of_lt (by omega)
  rw [readU64_eq_of_memEqRange (s2 := s) (by rw [ha]; omega)]
  intro y hy; unfold inSpan at hy
  have h8 : (8 : UInt64).toNat = 8 := rfl
  rw [ha, h8] at hy
  exact hf y (by unfold inSpanNat; rw [eC]; omega) (by unfold inSpanNat; rw [eM]; omega)

theorem Cagree_STframe (s s' : SvmState) (scr : UInt64) (acc : List Nat) (hm : scr.toNat + 27904 ≤ 2 ^ 64)
    (hf : ∀ x, ¬ inSpanNat (scr + ST_OFF) 456 x → s'.mem x = s.mem x) (h : Cagree s scr acc) :
    Cagree s' scr acc := by
  have hFC : Fits scr C_OFF := by unfold Fits; show scr.toNat + 8192 + 4096 ≤ _; omega
  have eS : (scr + ST_OFF).toNat = scr.toNat + 20480 := by
    have h0 : ST_OFF.toNat = 20480 := rfl
    rw [UInt64.toNat_add, h0]; exact Nat.mod_eq_of_lt (by omega)
  have eMC : (scr + (META_OFF + M_CNT)).toNat = scr.toNat + 21528 := by
    have h0 : (META_OFF + M_CNT).toNat = 21528 := rfl
    rw [UInt64.toNat_add, h0]; exact Nat.mod_eq_of_lt (by omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  obtain ⟨hc, ha⟩ := h
  refine ⟨?_, fun i hi => ?_⟩
  · unfold CntOf at hc ⊢
    rw [← hc, readU64_eq_of_memEqRange (s2 := s) (by rw [eMC]; omega)]
    intro y hy; unfold inSpan at hy; rw [eMC, h8] at hy
    exact hf y (by unfold inSpanNat; rw [eS]; omega)
  · rw [← ha i hi]
    apply Examples.Falcon512SigRefine.A_eq_of_mem s s' scr C_OFF hFC i (by omega)
    intro y hy; unfold inSpan at hy
    have hCC : (C_OFF).toNat = 8192 := rfl
    rw [h8, ia_toNat scr C_OFF hFC i (by omega), hCC] at hy
    exact hf y (by unfold inSpanNat; rw [eS]; omega)

theorem ldU64_eq {α : Type} (scr off : UInt64) (f : UInt64 → SolanaM α) (s : SvmState) :
    (loadU64 scr off >>= f) s = f (s.readU64 (scr + off)) s := rfl

theorem bind_ok {α : Type} (m : SolanaM Unit) (f : Unit → SolanaM α) (s s1 : SvmState)
    (h : m s = .ok () s1) : (m >>= f) s = f () s1 := by
  show SolanaM.bind m f s = _; simp only [SolanaM.bind, h]

/-- Frame of the whole squeeze: only `C`, the metadata words and the Keccak state block change. -/
def SqFrame (s s' : SvmState) (scr : UInt64) : Prop :=
  ∀ x, ¬ inSpanNat (scr + C_OFF) 4096 x → ¬ inSpanNat (scr + (META_OFF + M_CNT)) 8 x →
    ¬ inSpanNat (scr + ST_OFF) 456 x → s'.mem x = s.mem x

theorem take_toArray_get (l : List Nat) (i : Nat) (hi : i < 512) (hl : 512 ≤ l.length) :
    (l.take 512).toArray[i]! = l[i]! := by
  rw [getElem!_pos (l.take 512).toArray i (by simp; omega), getElem!_pos l i (by omega)]
  simp

/-- **Refinement of the squeeze loop.** From block `k` (64 − `m` blocks left), with `C` and the
    counter agreeing with `acc` and the round constants in place: if the spec's
    `hashToPointLoop` with `m` blocks of fuel returns `arr`, the machine succeeds with `C = arr`;
    if it returns `none`, the machine fails. -/
theorem squeezeLoop_spec (scr : UInt64) (hm : scr.toNat + 27904 ≤ 2 ^ 64) :
    ∀ (m : Nat) (k : UInt64) (s : SvmState) (acc : List Nat), k.toNat + m = 64 →
      Cagree s scr acc → acc.length < 512 → RCHeld s scr →
      (∀ arr, Falcon512.hashToPointLoop (stOf s scr) acc m = some arr →
        ∃ s', squeezeLoop scr k s = .ok () s' ∧ (∀ i, i < 512 → A s' scr C_OFF i = arr[i]!) ∧
          SqFrame s s' scr) ∧
      (Falcon512.hashToPointLoop (stOf s scr) acc m = none → ∃ c s', squeezeLoop scr k s = .err c s') := by
  intro m
  induction m with
  | zero =>
    intro k s acc hk _ _ _
    refine ⟨fun arr h => by simp [Falcon512.hashToPointLoop] at h, fun _ => ?_⟩
    rw [squeezeLoop.eq_1]
    have : ¬ k < 64 := by rw [UInt64.lt_iff_toNat_lt]; show ¬ k.toNat < 64; omega
    simp only [this, ↓reduceIte]
    exact ⟨_, _, rfl⟩
  | succ m ih =>
    intro k s acc hk hC hlen hRC
    rw [squeezeLoop.eq_1]
    have hlt : k < 64 := by rw [UInt64.lt_iff_toNat_lt]; show k.toNat < 64; omega
    simp only [hlt, ↓reduceIte]
    obtain ⟨s1, e1, hC1, hF1⟩ := sampleBlock_spec scr hm 68 0 s acc (by simp) hC
    simp only [UInt64.toNat_zero, Nat.mul_zero, Nat.sub_zero, ← rateBytes_mem] at hC1
    rw [bind_ok _ _ _ _ e1]
    rw [ldU64_eq]
    have hcn : (s1.readU64 (scr + (META_OFF + M_CNT))).toNat =
        min (acc ++ Falcon512.blockSamples (Shake256.rateBytes (stOf s scr))).length 512 := hC1.1
    generalize s1.readU64 (scr + (META_OFF + M_CNT)) = cnt at hcn
    generalize hacc : acc ++ Falcon512.blockSamples (Shake256.rateBytes (stOf s scr)) = acc' at hC1 hcn
    have hspec : Falcon512.hashToPointLoop (stOf s scr) acc (m + 1) =
        if acc'.length ≥ 512 then some (acc'.take 512).toArray
        else Falcon512.hashToPointLoop (Keccak256.permute (stOf s scr)) acc' m := by
      rw [← hacc]; rfl
    rw [hspec]
    have hN : N.toNat = 512 := rfl
    by_cases hfull : acc'.length ≥ 512
    · have hnc : ¬ cnt < N := by rw [UInt64.lt_iff_toNat_lt, hcn, hN]; omega
      simp only [hfull, hnc, decide_false, ↓reduceIte, Bool.false_eq_true]
      refine ⟨fun arr harr => ⟨s1, rfl, fun i hi => ?_, ?_⟩, fun h => by simp at h⟩
      · cases harr
        rw [hC1.2 i (by omega), take_toArray_get acc' i hi hfull]
      · intro x hxC hxM _; exact hF1 x hxC hxM
    · have hc : cnt < N := by rw [UInt64.lt_iff_toNat_lt, hcn, hN]; omega
      simp only [hfull, hc, decide_true, ↓reduceIte]
      have hR1 := RCHeld_SFrame s s1 scr hm hF1 hRC
      obtain ⟨s2, e2, hl2, hf2⟩ := permute_spec scr s1 hm hR1
      rw [bind_ok _ _ _ _ e2]
      have hst : stOf s2 scr = Keccak256.permute (stOf s scr) := by
        rw [hl2, stOf_SFrame s s1 scr hm hF1]
      have hk1 : (k + 1).toNat = k.toNat + 1 := by
        rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by show k.toNat + 1 < 2 ^ 64; omega)
      obtain ⟨hsome, hnone⟩ := ih (k + 1) s2 acc' (by omega)
        (Cagree_STframe s1 s2 scr acc' hm hf2 hC1) (by omega) (RCHeld_frame s1 s2 scr hm hf2 hR1)
      rw [hst] at hsome hnone
      refine ⟨fun arr harr => ?_, hnone⟩
      obtain ⟨s3, e3, hA3, hF3⟩ := hsome arr harr
      refine ⟨s3, e3, hA3, fun x hxC hxM hxS => ?_⟩
      rw [hF3 x hxC hxM hxS, hf2 x hxS, hF1 x hxC hxM]

/-- More fuel never changes a successful squeeze. -/
theorem hashToPointLoop_mono (st : Keccak256.State) (acc : List Nat) (m d : Nat) (arr : Array Nat)
    (h : Falcon512.hashToPointLoop st acc m = some arr) :
    Falcon512.hashToPointLoop st acc (m + d) = some arr := by
  induction m generalizing st acc with
  | zero => simp [Falcon512.hashToPointLoop] at h
  | succ m ih =>
    rw [show m + 1 + d = (m + d) + 1 by omega]
    simp only [Falcon512.hashToPointLoop] at h ⊢
    split at h
    · rename_i hc; rw [if_pos hc]; exact h
    · rename_i hc; rw [if_neg hc]; exact ih _ _ h

/-- **Squeeze refinement.** From a zeroed sample counter and a loaded round-constant table,
    if the spec squeeze succeeds within the machine's 64-block budget, `squeezeLoop scr 0`
    succeeds, leaves exactly the spec's `hashToPoint` samples in `C`, and writes only `C`,
    the metadata words and the Keccak state. If the spec runs out of fuel, so does the
    machine (it returns an error). -/
theorem squeeze_spec (scr : UInt64) (s : SvmState) (hm : scr.toNat + 27904 ≤ 2 ^ 64)
    (h0 : CntOf s scr = 0) (hRC : RCHeld s scr) :
    (∀ arr, Falcon512.hashToPointLoop (stOf s scr) [] 64 = some arr →
      Falcon512.hashToPointLoop (stOf s scr) [] 1024 = some arr ∧
      ∃ s', squeezeLoop scr 0 s = .ok () s' ∧ (∀ i, i < 512 → A s' scr C_OFF i = arr[i]!) ∧
        SqFrame s s' scr) ∧
    (Falcon512.hashToPointLoop (stOf s scr) [] 64 = none → ∃ c s', squeezeLoop scr 0 s = .err c s') := by
  obtain ⟨hs, hn⟩ := squeezeLoop_spec scr hm 64 0 s [] (by simp) ⟨by simpa using h0, by simp⟩
    (by simp) hRC
  exact ⟨fun arr h => ⟨hashToPointLoop_mono _ _ 64 960 arr h, hs arr h⟩, hn⟩

end Examples.Falcon512SqueezeRefine

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "Examples.Falcon512SqueezeRefine.")
