/-
  Examples.Falcon512EntryRefine
  Composition of the per-phase refinement proofs into the entrypoint's segments.

  - `memcpy_spec`, `memset_spec`: byte-level effect of the two syscalls (non-overlapping copy).
  - `hashPhase_spec`: the entrypoint's HashToPoint segment (copy `nonce ‖ msg` into `BUF`, zero
    the Keccak state, load the round constants, absorb, zero the counter, squeeze) leaves exactly
    the spec's `hashToPoint` samples in `C` when the spec succeeds within the machine's 64
    blocks, agrees with the spec's 1024-block fuel, and errors when the spec runs out. It writes
    only `C`, the state/temp/round-constant block, the counter and `BUF`.

  - Region frames for every arithmetic loop (`powTable_frame`, `tables_frame`, `nttLevels_frame`,
    `pointwise_frame`, `inttLevels_frame`, `normS1_frame`).
  - `arithPhase_spec`: the arithmetic tail (twiddle tables, `NTT(h)`, `NTT(s₂)`, pointwise
    product, inverse butterflies, `‖s₁‖²` accumulation), started from memory holding `h`, `s₂`
    and reduced `C`, ends with the accumulator equal to the spec's `sqNorm s₁`, where
    `s₁ = center(modq(c − mulNtt s₂ h))` exactly as in `Falcon512.verifyWith`. It writes only
    `H`/`S2`, the twiddle and power tables, and the accumulator.

  The end-to-end statement, `entrypoint_sound`, is in `Examples/Falcon512EndToEnd.lean`.
-/
import Examples.Falcon512SqueezeRefine

set_option autoImplicit false
set_option linter.unusedSimpArgs false

open LeanSVM LeanSVM.Verify
open Examples.Falcon512Verify Examples.Falcon512Refine Examples.Falcon512KeccakRefine
  Examples.Falcon512ShakeRefine Examples.Falcon512SqueezeRefine

namespace Examples.Falcon512EntryRefine

theorem off_eq (dst : UInt64) (o : Nat) (h : dst.toNat + o < 2 ^ 64) :
    (dst + o.toUInt64).toNat = dst.toNat + o := by
  rw [UInt64.toNat_add, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : o < 2 ^ 64)]
  exact Nat.mod_eq_of_lt h

theorem u64_add_sub_left (a b : UInt64) : a + b - a = b := by grind

theorem memset_loop (dst val len : UInt64) (hd : dst.toNat + len.toNat ≤ 2 ^ 64) :
    ∀ i (st : SvmState), i ≤ len.toNat → ∀ x,
      (sysMemset.loop dst val len i st).mem x =
        if dst.toNat + (len.toNat - i) ≤ x.toNat ∧ x.toNat < dst.toNat + len.toNat then val.toUInt8
        else st.mem x := by
  intro i
  induction i with
  | zero => intro st _ x; simp only [sysMemset.loop]; rw [if_neg (by omega)]
  | succ n ih =>
    intro st hn x
    simp only [sysMemset.loop]
    rw [ih _ (by omega) x]
    have ha := off_eq dst (len.toNat - (n + 1)) (by omega)
    simp only [SvmState.writeU8]
    by_cases hx : x = dst + (len.toNat - (n + 1)).toUInt64
    · subst hx; simp only [beq_self_eq_true, ↓reduceIte, ite_self]; rw [ha, if_pos (by omega)]
    · have hx' : x.toNat ≠ dst.toNat + (len.toNat - (n + 1)) := by
        intro h; apply hx; apply UInt64.toNat_inj.mp; rw [ha, h]
      have hb : (x == dst + (len.toNat - (n + 1)).toUInt64) = false := by simpa using hx
      rw [hb]
      by_cases hc : dst.toNat + (len.toNat - n) ≤ x.toNat ∧ x.toNat < dst.toNat + len.toNat
      · rw [if_pos hc, if_pos (by omega)]
      · rw [if_neg hc]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [if_neg (by omega)]

theorem memset_spec (dst val len : UInt64) (s : SvmState) (hd : dst.toNat + len.toNat ≤ 2 ^ 64) :
    ∃ s', memset dst val len s = .ok () s' ∧ ∀ x, s'.mem x =
      if dst.toNat ≤ x.toNat ∧ x.toNat < dst.toNat + len.toNat then val.toUInt8 else s.mem x := by
  refine ⟨_, rfl, fun x => ?_⟩
  rw [memset_loop dst val len hd _ s (Nat.le_refl _) x, Nat.sub_self, Nat.add_zero]

theorem memcpy_loop (dst src len : UInt64) (s0 : SvmState) (hd : dst.toNat + len.toNat ≤ 2 ^ 64)
    (hs : src.toNat + len.toNat ≤ 2 ^ 64)
    (hdis : dst.toNat + len.toNat ≤ src.toNat ∨ src.toNat + len.toNat ≤ dst.toNat) :
    ∀ i (st : SvmState), i ≤ len.toNat →
      (∀ y, src.toNat ≤ y.toNat → y.toNat < src.toNat + len.toNat → st.mem y = s0.mem y) → ∀ x,
      (sysMemcpy.loop dst src len i st).mem x =
        if dst.toNat + (len.toNat - i) ≤ x.toNat ∧ x.toNat < dst.toNat + len.toNat then
          s0.mem (src + (x - dst))
        else st.mem x := by
  intro i
  induction i with
  | zero => intro st _ _ x; simp only [sysMemcpy.loop]; rw [if_neg (by omega)]
  | succ n ih =>
    intro st hn hsrc x
    simp only [sysMemcpy.loop]
    have ha := off_eq dst (len.toNat - (n + 1)) (by omega)
    have hsa := off_eq src (len.toNat - (n + 1)) (by omega)
    rw [ih _ (by omega) ?_ x]
    · simp only [SvmState.writeU8, SvmState.readU8]
      by_cases hx : x = dst + (len.toNat - (n + 1)).toUInt64
      · subst hx; rw [ha, u64_add_sub_left]
        simp only [beq_self_eq_true, ↓reduceIte]
        rw [if_neg (by omega), if_pos (by omega)]
        exact hsrc (src + (len.toNat - (n + 1)).toUInt64) (by rw [hsa]; omega) (by rw [hsa]; omega)
      · have hx' : x.toNat ≠ dst.toNat + (len.toNat - (n + 1)) := by
          intro h; apply hx; apply UInt64.toNat_inj.mp; rw [ha, h]
        have hb : (x == dst + (len.toNat - (n + 1)).toUInt64) = false := by simpa using hx
        rw [hb]
        by_cases hc : dst.toNat + (len.toNat - n) ≤ x.toNat ∧ x.toNat < dst.toNat + len.toNat
        · rw [if_pos hc, if_pos (by omega)]
        · rw [if_neg hc]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [if_neg (by omega)]
    · intro y hy1 hy2
      simp only [SvmState.writeU8]
      have hne : (y == dst + (len.toNat - (n + 1)).toUInt64) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro h; rw [h, ha] at hy1 hy2; omega
      rw [hne]; exact hsrc y hy1 hy2

theorem memcpy_spec (dst src len : UInt64) (s : SvmState) (hd : dst.toNat + len.toNat ≤ 2 ^ 64)
    (hs : src.toNat + len.toNat ≤ 2 ^ 64)
    (hdis : dst.toNat + len.toNat ≤ src.toNat ∨ src.toNat + len.toNat ≤ dst.toNat) :
    ∃ s', memcpy dst src len s = .ok () s' ∧ ∀ x, s'.mem x =
      if dst.toNat ≤ x.toNat ∧ x.toNat < dst.toNat + len.toNat then s.mem (src + (x - dst))
      else s.mem x := by
  have hc : (len != 0 && !(dst.toNat + len.toNat ≤ src.toNat || src.toNat + len.toNat ≤ dst.toNat)) = false := by
    rcases hdis with h | h <;> simp [h]
  refine ⟨sysMemcpy.loop dst src len len.toNat s, ?_, fun x => ?_⟩
  · show sysMemcpy dst src len s = _
    unfold sysMemcpy; rw [hc]; rfl
  · rw [memcpy_loop dst src len s hd hs hdis _ s (Nat.le_refl _) (fun _ _ _ => rfl) x,
      Nat.sub_self, Nat.add_zero]

/-- `n` bytes of memory starting at `p`. -/
def bytesAt (s : SvmState) (p : UInt64) (n : Nat) : List UInt8 :=
  (List.range n).map fun i => s.mem (p + UInt64.ofNat i)

theorem bytesAt_length (s : SvmState) (p : UInt64) (n : Nat) : (bytesAt s p n).length = n := by
  simp [bytesAt]

theorem bytesAt_get (s : SvmState) (p : UInt64) (n t : Nat) (ht : t < n) :
    (bytesAt s p n)[t]! = s.mem (p + UInt64.ofNat t) := by
  unfold bytesAt
  rw [getElem!_pos _ t (by simp; omega)]; simp

theorem addN (b : UInt64) (k : Nat) (h : b.toNat + k < 2 ^ 64) : (b + UInt64.ofNat k).toNat = b.toNat + k := by
  rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
  exact Nat.mod_eq_of_lt h

theorem lane_zero (s : SvmState) (scr : UInt64) (hm : scr.toNat + 27904 ≤ 2 ^ 64) (i : Nat) (hi : i < 25)
    (h : ∀ x, (scr.toNat + 20480 + 8 * i ≤ x.toNat ∧ x.toNat < scr.toNat + 20480 + 8 * i + 8) → s.mem x = 0) :
    lane s scr i = 0 := by
  have hz : lane ({ s with mem := fun _ => 0 } : SvmState) scr i = 0 := by
    unfold lane; rw [readU64_leU64]; simp [Keccak256.leU64]
  rw [← hz]
  exact lane_frame _ _ scr hm i hi (fun x hx => h x hx)

theorem stOf_zero (s : SvmState) (scr : UInt64) (hm : scr.toNat + 27904 ≤ 2 ^ 64)
    (h : ∀ x, (scr.toNat + 20480 ≤ x.toNat ∧ x.toNat < scr.toNat + 20680) → s.mem x = 0) :
    stOf s scr = Keccak256.initState := by
  have key : ∀ i, i < 25 → lane s scr i = 0 := fun i hi =>
    lane_zero s scr hm i hi (fun x hx => h x (by omega))
  rw [stOf_lanes]
  simp only [key _ (by decide : (0:Nat) < 25), key 1 (by decide), key 2 (by decide), key 3 (by decide),
    key 4 (by decide), key 5 (by decide), key 6 (by decide), key 7 (by decide), key 8 (by decide),
    key 9 (by decide), key 10 (by decide), key 11 (by decide), key 12 (by decide), key 13 (by decide),
    key 14 (by decide), key 15 (by decide), key 16 (by decide), key 17 (by decide), key 18 (by decide),
    key 19 (by decide), key 20 (by decide), key 21 (by decide), key 22 (by decide), key 23 (by decide),
    key 24 (by decide)]
  rfl

theorem stOf_frame (s s' : SvmState) (scr : UInt64) (hm : scr.toNat + 27904 ≤ 2 ^ 64)
    (h : ∀ x, (scr.toNat + 20480 ≤ x.toNat ∧ x.toNat < scr.toNat + 20680) → s'.mem x = s.mem x) :
    stOf s' scr = stOf s scr := by
  have key : ∀ i, i < 25 → lane s' scr i = lane s scr i := fun i hi =>
    lane_frame s s' scr hm i hi (fun x hx => h x (by omega))
  rw [stOf_lanes, stOf_lanes]
  simp only [key _ (by decide : (0:Nat) < 25), key 1 (by decide), key 2 (by decide), key 3 (by decide),
    key 4 (by decide), key 5 (by decide), key 6 (by decide), key 7 (by decide), key 8 (by decide),
    key 9 (by decide), key 10 (by decide), key 11 (by decide), key 12 (by decide), key 13 (by decide),
    key 14 (by decide), key 15 (by decide), key 16 (by decide), key 17 (by decide), key 18 (by decide),
    key 19 (by decide), key 20 (by decide), key 21 (by decide), key 22 (by decide), key 23 (by decide),
    key 24 (by decide)]

/-- The entrypoint's HashToPoint segment: copy `nonce ‖ msg` into `BUF`, zero the state, load the
    round constants, absorb, zero the counter, squeeze. -/
def hashPhase (scr sig sigLen msgLen : UInt64) : SolanaM Unit := do
  memcpy (scr + BUF_OFF) (sig + 1) 40
  memcpy (scr + BUF_OFF + 40) (sig + sigLen) msgLen
  memset (scr + ST_OFF) 0 200
  initKeccakTables scr
  absorbPhase scr (msgLen + 40)
  storeU64 scr (META_OFF + M_CNT) 0
  squeezeLoop scr 0

/-- Frame of the hash phase: only `C`, the state/temp/round-constant block, the counter and `BUF`. -/
def HFrame (s s' : SvmState) (scr : UInt64) : Prop :=
  ∀ x, ¬ inSpanNat (scr + C_OFF) 4096 x → ¬ inSpanNat (scr + ST_OFF) 1024 x →
    ¬ inSpanNat (scr + (META_OFF + M_CNT)) 8 x → ¬ inSpanNat (scr + BUF_OFF) 2048 x → s'.mem x = s.mem x

theorem hashPhase_spec (scr sig sigLen msgLen : UInt64) (s : SvmState)
    (hm : scr.toNat + 27904 ≤ 2 ^ 64) (hml : msgLen.toNat + 40 ≤ 2048) (hsl : 41 ≤ sigLen.toNat)
    (hsig : sig.toNat + sigLen.toNat + msgLen.toNat < 2 ^ 64)
    (hdis : sig.toNat + sigLen.toNat + msgLen.toNat ≤ scr.toNat ∨ scr.toNat + 27904 ≤ sig.toNat) :
    let pre := bytesAt s (sig + 1) 40 ++ bytesAt s (sig + sigLen) msgLen.toNat
    (∀ arr, Falcon512.hashToPointLoop (Shake256.absorb pre) [] 64 = some arr →
      Falcon512.hashToPointLoop (Shake256.absorb pre) [] 1024 = some arr ∧
      ∃ s', hashPhase scr sig sigLen msgLen s = .ok () s' ∧
        (∀ i, i < 512 → A s' scr C_OFF i = arr[i]!) ∧ HFrame s s' scr) ∧
    (Falcon512.hashToPointLoop (Shake256.absorb pre) [] 64 = none →
      ∃ c s', hashPhase scr sig sigLen msgLen s = .err c s') := by
  intro pre
  have eB : (scr + BUF_OFF).toNat = scr.toNat + 21760 := by
    have h0 : BUF_OFF.toNat = 21760 := rfl
    rw [UInt64.toNat_add, h0]; exact Nat.mod_eq_of_lt (by omega)
  have eB40 : (scr + BUF_OFF + 40).toNat = scr.toNat + 21800 := by
    rw [UInt64.toNat_add, eB]; exact Nat.mod_eq_of_lt (by show scr.toNat + 21760 + 40 < _; omega)
  have eS : (scr + ST_OFF).toNat = scr.toNat + 20480 := by
    have h0 : ST_OFF.toNat = 20480 := rfl
    rw [UInt64.toNat_add, h0]; exact Nat.mod_eq_of_lt (by omega)
  have eC : (scr + C_OFF).toNat = scr.toNat + 8192 := by
    have h0 : C_OFF.toNat = 8192 := rfl
    rw [UInt64.toNat_add, h0]; exact Nat.mod_eq_of_lt (by omega)
  have eR : (scr + RC_OFF).toNat = scr.toNat + 21056 := by
    have h0 : RC_OFF.toNat = 21056 := rfl
    rw [UInt64.toNat_add, h0]; exact Nat.mod_eq_of_lt (by omega)
  have eMC : (scr + (META_OFF + M_CNT)).toNat = scr.toNat + 21528 := by
    have h0 : (META_OFF + M_CNT).toNat = 21528 := rfl
    rw [UInt64.toNat_add, h0]; exact Nat.mod_eq_of_lt (by omega)
  have eS1 : (sig + 1).toNat = sig.toNat + 1 := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by show sig.toNat + 1 < _; omega)
  have eSL : (sig + sigLen).toNat = sig.toNat + sigLen.toNat := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have h200 : (200 : UInt64).toNat = 200 := rfl
  -- 1. nonce
  obtain ⟨s1, e1, m1⟩ := memcpy_spec (scr + BUF_OFF) (sig + 1) 40 s (by rw [eB, h40]; omega)
    (by rw [eS1, h40]; omega) (by rw [eB, eS1, h40]; omega)
  -- 2. message
  have hsrc1 : ∀ y, sig.toNat ≤ y.toNat → y.toNat < sig.toNat + sigLen.toNat + msgLen.toNat →
      s1.mem y = s.mem y := by
    intro y hy1 hy2; rw [m1 y, if_neg (by rw [eB, h40]; omega)]
  obtain ⟨s2, e2, m2⟩ := memcpy_spec (scr + BUF_OFF + 40) (sig + sigLen) msgLen s1 (by rw [eB40]; omega)
    (by rw [eSL]; omega) (by rw [eB40, eSL]; omega)
  -- 3. zero state
  obtain ⟨s3, e3, m3⟩ := memset_spec (scr + ST_OFF) 0 200 s2 (by rw [eS, h200]; omega)
  -- buffer contents
  have hB3 : BufHeld s3 scr pre := by
    intro t ht
    have hlen : pre.length = 40 + msgLen.toNat := by simp [pre, bytesAt_length]
    rw [hlen] at ht
    have ha := buf_addr scr t hm (by omega)
    rw [m3, if_neg (by rw [eS, h200, ha]; omega), m2]
    by_cases ht40 : t < 40
    · rw [if_neg (by rw [eB40, ha]; omega), m1, if_pos (by rw [eB, ha, h40]; omega)]
      have hpre : pre[t]! = (bytesAt s (sig + 1) 40)[t]! := by
        show (bytesAt s (sig + 1) 40 ++ bytesAt s (sig + sigLen) msgLen.toNat)[t]! = _
        rw [getElem!_pos _ t (by simp [bytesAt_length]; omega),
          getElem!_pos (bytesAt s (sig + 1) 40) t (by simp [bytesAt_length]; omega)]
        exact List.getElem_append_left _
      have hoff : scr + (BUF_OFF + UInt64.ofNat t) - (scr + BUF_OFF) = UInt64.ofNat t := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, ha, eB]; omega), ha, eB,
          UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : t < 2 ^ 64)]; omega
      rw [hpre, bytesAt_get _ _ _ _ ht40, hoff]
    · rw [if_pos (by rw [eB40, ha]; omega)]
      have hoff : scr + (BUF_OFF + UInt64.ofNat t) - (scr + BUF_OFF + 40) = UInt64.ofNat (t - 40) := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, ha, eB40]; omega), ha, eB40,
          UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : t - 40 < 2 ^ 64)]; omega
      rw [hoff, hsrc1 _ (by rw [addN _ _ (by rw [eSL]; omega), eSL]; omega)
        (by rw [addN _ _ (by rw [eSL]; omega), eSL]; omega)]
      have hpre : pre[t]! = (bytesAt s (sig + sigLen) msgLen.toNat)[t - 40]! := by
        show (bytesAt s (sig + 1) 40 ++ bytesAt s (sig + sigLen) msgLen.toNat)[t]! = _
        rw [getElem!_pos _ t (by simp [bytesAt_length]; omega),
          getElem!_pos (bytesAt s (sig + sigLen) msgLen.toNat) (t - 40) (by simp [bytesAt_length]; omega)]
        rw [List.getElem_append_right (by simp [bytesAt_length]; omega)]
        simp [bytesAt_length]
      rw [hpre, bytesAt_get _ _ _ _ (by omega)]
  have hz3 : stOf s3 scr = Keccak256.initState := by
    apply stOf_zero s3 scr hm
    intro x hx; rw [m3, if_pos (by rw [eS, h200]; omega)]; rfl
  have hplen : pre.length = msgLen.toNat + 40 := by simp [pre, bytesAt_length]; omega
  -- 4. round constants
  obtain ⟨s4, e4, hR4, hf4⟩ := initKeccakTables_spec scr s3 hm
  have hz4 : stOf s4 scr = Keccak256.initState := by
    rw [← hz3]; apply stOf_frame s3 s4 scr hm
    intro x hx; exact hf4 x (by unfold inSpanNat; rw [eR]; omega)
  have hB4 : BufHeld s4 scr pre := by
    intro t ht
    rw [hf4 _ (by unfold inSpanNat; rw [eR, buf_addr scr t hm (by omega)]; omega)]
    exact hB3 t ht
  -- 5. absorb
  have htot : (msgLen + 40).toNat = msgLen.toNat + 40 := by
    rw [UInt64.toNat_add, h40]; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨s5, e5, hl5, hf5⟩ := absorbPhase_spec scr (msgLen + 40) pre s4 hm (by rw [htot, hplen])
    (by rw [htot]; omega) hz4 hB4 hR4
  have hR5 := RCHeld_frame s4 s5 scr hm hf5 hR4
  -- 6. counter
  generalize hs6 : s5.writeU64 (scr + (META_OFF + M_CNT)) 0 = s6
  have e6 : storeU64 scr (META_OFF + M_CNT) 0 s5 = .ok () s6 := by rw [← hs6]; rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hf6 : SFrame s5 s6 scr := by
    intro x _ hxM; rw [← hs6]
    apply mem_writeU64_outside_span _ _ x _ (by rw [eMC]; omega)
    unfold inSpan; unfold inSpanNat at hxM; rw [h8]; rw [eMC] at hxM ⊢; omega
  have hc6 : CntOf s6 scr = 0 := by unfold CntOf; rw [← hs6, readU64_writeU64_same']; rfl
  have hst6 : stOf s6 scr = Shake256.absorb pre := by rw [stOf_SFrame s5 s6 scr hm hf6, hl5]
  have hR6 := RCHeld_SFrame s5 s6 scr hm hf6 hR5
  -- 7. squeeze
  obtain ⟨hs, hn⟩ := squeeze_spec scr s6 hm hc6 hR6
  rw [hst6] at hs hn
  have run : hashPhase scr sig sigLen msgLen s = squeezeLoop scr 0 s6 := by
    unfold hashPhase
    rw [bind_ok _ _ _ _ e1, bind_ok _ _ _ _ e2, bind_ok _ _ _ _ e3, bind_ok _ _ _ _ e4,
      bind_ok _ _ _ _ e5, bind_ok _ _ _ _ e6]
  rw [run]
  refine ⟨fun arr harr => ?_, hn⟩
  obtain ⟨h1024, s7, e7, hA7, hF7⟩ := hs arr harr
  refine ⟨h1024, s7, e7, hA7, fun x hxC hxS hxM hxB => ?_⟩
  unfold inSpanNat at hxC hxS hxM hxB
  rw [eC] at hxC; rw [eS] at hxS; rw [eMC] at hxM; rw [eB] at hxB
  rw [hF7 x (by unfold inSpanNat; rw [eC]; omega) (by unfold inSpanNat; rw [eMC]; omega)
      (by unfold inSpanNat; rw [eS]; omega),
    ← hs6, mem_writeU64_outside_span _ _ x _ (by rw [eMC]; omega) (by unfold inSpan; rw [h8, eMC]; omega),
    hf5 x (by unfold inSpanNat; rw [eS]; omega), hf4 x (by unfold inSpanNat; rw [eR]; omega),
    m3, if_neg (by rw [eS, h200]; omega), m2, if_neg (by rw [eB40]; omega),
    m1, if_neg (by rw [eB, h40]; omega)]

/-! ## Arithmetic tail -/

section Tail
set_option maxRecDepth 8000


/-- `s'` agrees with `s` outside `[scr + base, scr + base + len)`. -/
def Out (s s' : SvmState) (scr base : UInt64) (len : Nat) : Prop :=
  ∀ x, ¬ inSpanNat (scr + base) len x → s'.mem x = s.mem x

theorem Out_refl (s : SvmState) (scr base : UInt64) (len : Nat) : Out s s scr base len := fun _ _ => rfl

theorem Out_trans (s1 s2 s3 : SvmState) (scr base : UInt64) (len : Nat)
    (h1 : Out s1 s2 scr base len) (h2 : Out s2 s3 scr base len) : Out s1 s3 scr base len :=
  fun x hx => (h2 x hx).trans (h1 x hx)

theorem Out_of_inSpan (s s' : SvmState) (scr base : UInt64)
    (h : ∀ x : UInt64, ¬ inSpan (scr + base) 4096 x → s'.mem x = s.mem x) : Out s s' scr base 4096 := by
  intro x hx; apply h; unfold inSpan; unfold inSpanNat at hx
  have : (4096 : UInt64).toNat = 4096 := rfl
  rw [this]; exact hx

theorem ctBlocks_frame (scr base len nb : UInt64) (hF : Fits scr base)
    (hL : 0 < len.toNat) (hnb : nb.toNat * (2 * len.toNat) ≤ 512) :
    ∀ F (blk : UInt64), nb.toNat - blk.toNat = F → blk.toNat ≤ nb.toNat →
    ∀ (s : SvmState) (r : Unit) (s' : SvmState),
      ctBlocks scr base len nb blk s = .ok r s' → Out s s' scr base 4096 := by
  intro F
  induction F with
  | zero =>
    intro blk hF0 hbl s r s' h
    have hbge : ¬ blk < nb := by rw [UInt64.lt_iff_toNat_lt]; omega
    rw [ctBlocks.eq_1] at h
    simp only [hbge, ite_false] at h
    have h2 : SvmStep.ok () s = SvmStep.ok r s' := h
    have hs : s' = s := (SvmStep.ok.inj h2).2.symm
    subst hs; exact Out_refl _ _ _ _
  | succ F ih =>
    intro blk hF0 hbl s r s' h
    have hblt : blk < nb := by rw [UInt64.lt_iff_toNat_lt]; omega
    have hb : blk.toNat < nb.toNat := UInt64.lt_iff_toNat_lt.mp hblt
    have hnb' : nb.toNat ≤ 256 := by
      have : nb.toNat * 2 ≤ nb.toNat * (2 * len.toNat) := Nat.mul_le_mul_left _ (by omega)
      omega
    have hb1 : (blk.toNat + 1) * (2 * len.toNat) ≤ nb.toNat * (2 * len.toNat) :=
      Nat.mul_le_mul_right _ hb
    have hb2 : (blk.toNat + 1) * (2 * len.toNat) = blk.toNat * (2 * len.toNat) + 2 * len.toNat :=
      Nat.succ_mul _ _
    have hb3 : blk.toNat * 2 * len.toNat = blk.toNat * (2 * len.toNat) := Nat.mul_assoc _ _ _
    have hbj1 : (blk + 1).toNat = blk.toNat + 1 := by
      rw [UInt64.toNat_add]; simp; omega
    have e1 : (blk * 2).toNat = blk.toNat * 2 := by
      rw [UInt64.toNat_mul, show (2 : UInt64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
    have hbl512 : blk.toNat * 2 * len.toNat ≤ 512 := by rw [hb3]; omega
    have e2 : (blk * 2 * len).toNat = blk.toNat * 2 * len.toNat := by
      rw [UInt64.toNat_mul, e1, Nat.mod_eq_of_lt (by omega)]
    have hse : (blk * 2 * len).toNat + 2 * len.toNat ≤ 512 := by rw [e2, hb3]; omega
    rw [ctBlocks.eq_1] at h
    simp only [hblt, ite_true, bind, SolanaM.bind, ldw, loadU64, rawLoadU64, ia_eq] at h
    rcases hc : ctInner scr base (s.readU64 (ia scr Z_OFF (nb + blk))) (blk * 2 * len) len 0 s
      with ⟨a, s1⟩ | ⟨c, s1⟩
    · rw [hc] at h
      simp only at h
      have hfr := ctInner_frame scr base _ (blk * 2 * len) len hF hse _ 0 rfl (by simp) s a s1 hc
      exact Out_trans _ _ _ _ _ _ (Out_of_inSpan _ _ _ _ hfr)
        (ih (blk + 1) (by omega) (by omega) s1 r s' h)
    · rw [hc] at h; simp only at h; cases h

theorem shr_pos : ∀ m, m < 9 → 256 >>> m ≥ 1 := by decide

theorem nttLevels_frame (scr base : UInt64) (hF : Fits scr base) :
    ∀ F (m : Nat), 9 - m = F → m ≤ 9 →
    ∀ (s : SvmState) (r : Unit) (s' : SvmState),
      nttLevels scr base (UInt64.ofNat m) s = .ok r s' → Out s s' scr base 4096 := by
  intro F
  induction F with
  | zero =>
    intro m hF0 hm9 s r s' h
    have hm : m = 9 := by omega
    subst hm
    rw [nttLevels.eq_1] at h
    simp only [show ¬ (UInt64.ofNat 9 < 9) by decide, ite_false] at h
    have h2 : SvmStep.ok () s = SvmStep.ok r s' := h
    have hs : s' = s := (SvmStep.ok.inj h2).2.symm
    subst hs; exact Out_refl _ _ _ _
  | succ F ih =>
    intro m hF0 hm9 s r s' h
    have hm : m < 9 := by omega
    have hlt : UInt64.ofNat m < 9 := by
      rw [UInt64.lt_iff_toNat_lt, ofNat_toNat_small _ (by omega)]; exact hm
    obtain ⟨e1, e2, _, _, hprod⟩ := shift_facts m hm
    rw [nttLevels.eq_1] at h
    simp only [hlt, ite_true, bind, SolanaM.bind] at h
    rcases hc : ctBlocks scr base (256 >>> UInt64.ofNat m) (1 <<< UInt64.ofNat m) 0 s
      with ⟨a1, s1⟩ | ⟨c, s1⟩
    · rw [hc] at h
      simp only at h
      rw [ofNat_succ m (by omega)] at h
      have hL : 0 < (256 >>> UInt64.ofNat m).toNat := by
        rw [e1]; have := shr_pos m hm; omega
      have hfr := ctBlocks_frame scr base _ _ hF hL (by rw [e1, e2, hprod]; exact Nat.le_refl _) _ 0 rfl (by simp) s a1 s1 hc
      exact Out_trans _ _ _ _ _ _ hfr (ih (m + 1) (by omega) (by omega) s1 r s' h)
    · rw [hc] at h; simp only at h; cases h

theorem gsBlocks_frame (scr base len nb : UInt64) (hF : Fits scr base)
    (hL : 0 < len.toNat) (hnb : nb.toNat * (2 * len.toNat) ≤ 512) :
    ∀ F (blk : UInt64), nb.toNat - blk.toNat = F → blk.toNat ≤ nb.toNat →
    ∀ (s : SvmState) (r : Unit) (s' : SvmState),
      gsBlocks scr base len nb blk s = .ok r s' → Out s s' scr base 4096 := by
  intro F
  induction F with
  | zero =>
    intro blk hF0 hbl s r s' h
    have hbge : ¬ blk < nb := by rw [UInt64.lt_iff_toNat_lt]; omega
    rw [gsBlocks.eq_1] at h
    simp only [hbge, ite_false] at h
    have h2 : SvmStep.ok () s = SvmStep.ok r s' := h
    have hs : s' = s := (SvmStep.ok.inj h2).2.symm
    subst hs; exact Out_refl _ _ _ _
  | succ F ih =>
    intro blk hF0 hbl s r s' h
    have hblt : blk < nb := by rw [UInt64.lt_iff_toNat_lt]; omega
    have hb : blk.toNat < nb.toNat := UInt64.lt_iff_toNat_lt.mp hblt
    have hnb' : nb.toNat ≤ 256 := by
      have : nb.toNat * 2 ≤ nb.toNat * (2 * len.toNat) := Nat.mul_le_mul_left _ (by omega)
      omega
    have hb1 : (blk.toNat + 1) * (2 * len.toNat) ≤ nb.toNat * (2 * len.toNat) :=
      Nat.mul_le_mul_right _ hb
    have hb2 : (blk.toNat + 1) * (2 * len.toNat) = blk.toNat * (2 * len.toNat) + 2 * len.toNat :=
      Nat.succ_mul _ _
    have hb3 : blk.toNat * 2 * len.toNat = blk.toNat * (2 * len.toNat) := Nat.mul_assoc _ _ _
    have hbj1 : (blk + 1).toNat = blk.toNat + 1 := by
      rw [UInt64.toNat_add]; simp; omega
    have e1 : (blk * 2).toNat = blk.toNat * 2 := by
      rw [UInt64.toNat_mul, show (2 : UInt64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
    have hbl512 : blk.toNat * 2 * len.toNat ≤ 512 := by rw [hb3]; omega
    have e2 : (blk * 2 * len).toNat = blk.toNat * 2 * len.toNat := by
      rw [UInt64.toNat_mul, e1, Nat.mod_eq_of_lt (by omega)]
    have hse : (blk * 2 * len).toNat + 2 * len.toNat ≤ 512 := by rw [e2, hb3]; omega
    rw [gsBlocks.eq_1] at h
    simp only [hblt, ite_true, bind, SolanaM.bind, ldw, loadU64, rawLoadU64, ia_eq] at h
    rcases hc : gsInner scr base (s.readU64 (ia scr IZ_OFF (nb + blk))) (blk * 2 * len) len 0 s
      with ⟨a, s1⟩ | ⟨c, s1⟩
    · rw [hc] at h
      simp only at h
      have hfr := gsInner_frame scr base _ (blk * 2 * len) len hF hse _ 0 rfl (by simp) s a s1 hc
      exact Out_trans _ _ _ _ _ _ (Out_of_inSpan _ _ _ _ hfr)
        (ih (blk + 1) (by omega) (by omega) s1 r s' h)
    · rw [hc] at h; simp only at h; cases h

theorem shl_pos : ∀ m, m < 9 → 1 <<< m ≥ 1 := by decide

theorem inttLevels_frame (scr base : UInt64) (hF : Fits scr base) :
    ∀ F (m : Nat), 9 - m = F → m ≤ 9 →
    ∀ (s : SvmState) (r : Unit) (s' : SvmState),
      inttLevels scr base (UInt64.ofNat m) s = .ok r s' → Out s s' scr base 4096 := by
  intro F
  induction F with
  | zero =>
    intro m hF0 hm9 s r s' h
    have hm : m = 9 := by omega
    subst hm
    rw [inttLevels.eq_1] at h
    simp only [show ¬ (UInt64.ofNat 9 < 9) by decide, ite_false] at h
    have h2 : SvmStep.ok () s = SvmStep.ok r s' := h
    have hs : s' = s := (SvmStep.ok.inj h2).2.symm
    subst hs; exact Out_refl _ _ _ _
  | succ F ih =>
    intro m hF0 hm9 s r s' h
    have hm : m < 9 := by omega
    have hlt : UInt64.ofNat m < 9 := by
      rw [UInt64.lt_iff_toNat_lt, ofNat_toNat_small _ (by omega)]; exact hm
    obtain ⟨e1, e2, _, _, hprod⟩ := ishift_facts m hm
    rw [inttLevels.eq_1] at h
    simp only [hlt, ite_true, bind, SolanaM.bind] at h
    rcases hc : gsBlocks scr base (1 <<< UInt64.ofNat m) (256 >>> UInt64.ofNat m) 0 s
      with ⟨a1, s1⟩ | ⟨c, s1⟩
    · rw [hc] at h
      simp only at h
      rw [ofNat_succ m (by omega)] at h
      have hL : 0 < (1 <<< UInt64.ofNat m).toNat := by
        rw [e1]; have := shl_pos m hm; omega
      have hfr := gsBlocks_frame scr base _ _ hF hL (by rw [e1, e2, hprod]; exact Nat.le_refl _) _ 0 rfl (by simp) s a1 s1 hc
      exact Out_trans _ _ _ _ _ _ hfr (ih (m + 1) (by omega) (by omega) s1 r s' h)
    · rw [hc] at h; simp only at h; cases h

theorem wr_Out (s : SvmState) (scr base : UInt64) (hF : Fits scr base) (i : Nat) (hi : i < 512) (v : UInt64) :
    Out s (s.writeU64 (ia scr base (UInt64.ofNat i)) v) scr base 4096 :=
  Out_of_inSpan _ _ _ _ (write_frame s scr base hF i hi v)

theorem pointwise_frame (scr : UInt64) (hF1 : Fits scr S2_OFF) :
    ∀ F (i : UInt64), 512 - i.toNat = F → i.toNat ≤ 512 →
    ∀ (s : SvmState) (r : Unit) (s' : SvmState),
      pointwise scr i s = .ok r s' → Out s s' scr S2_OFF 4096 := by
  intro F
  induction F with
  | zero =>
    intro i hF0 hi s r s' h
    have hige : ¬ i < N := by rw [UInt64.lt_iff_toNat_lt]; show ¬ _ < 512; omega
    rw [pointwise.eq_1] at h
    simp only [hige, ite_false] at h
    have h2 : SvmStep.ok () s = SvmStep.ok r s' := h
    have hs' : s' = s := (SvmStep.ok.inj h2).2.symm
    subst hs'; exact Out_refl _ _ _ _
  | succ F ih =>
    intro i hF0 hi s r s' h
    have hilt : i < N := by rw [UInt64.lt_iff_toNat_lt]; show _ < 512; omega
    have hi512 : i.toNat < 512 := UInt64.lt_iff_toNat_lt.mp hilt
    have hi1 : (i + 1).toNat = i.toNat + 1 := by
      rw [UInt64.toNat_add]; simp; omega
    rw [pointwise.eq_1] at h
    simp only [hilt, ite_true, bind, SolanaM.bind, ldw, stw, loadU64, storeU64, rawLoadU64,
      rawStoreU64, ia_eq] at h
    have hw : ia scr S2_OFF i = ia scr S2_OFF (UInt64.ofNat i.toNat) := by
      rw [← lvl_ofNat i]
    rw [hw] at h
    generalize (s.readU64 (ia scr S2_OFF (UInt64.ofNat i.toNat)) * s.readU64 (ia scr H_OFF i)) % Q = V at h
    exact Out_trans _ _ _ _ _ _ (wr_Out s scr S2_OFF hF1 _ hi512 V)
      (ih (i + 1) (by omega) (by omega) _ r s' h)

theorem powTable_frame (scr : UInt64) (hF : Fits scr P_OFF) :
    ∀ F (k cur : UInt64), 512 - k.toNat = F → k.toNat ≤ 512 →
    ∀ (s : SvmState) (r : Unit) (s' : SvmState),
      powTable scr k cur s = .ok r s' → Out s s' scr P_OFF 4096 := by
  intro F
  induction F with
  | zero =>
    intro k cur hF0 hk s r s' h
    have hkge : ¬ k < N := by rw [UInt64.lt_iff_toNat_lt]; show ¬ _ < 512; omega
    rw [powTable.eq_1] at h
    simp only [hkge, ite_false] at h
    have h2 : SvmStep.ok () s = SvmStep.ok r s' := h
    have hs : s' = s := (SvmStep.ok.inj h2).2.symm
    subst hs; exact Out_refl _ _ _ _
  | succ F ih =>
    intro k cur hF0 hk s r s' h
    have hklt : k < N := by rw [UInt64.lt_iff_toNat_lt]; show _ < 512; omega
    have hk512 : k.toNat < 512 := UInt64.lt_iff_toNat_lt.mp hklt
    have hk1 : (k + 1).toNat = k.toNat + 1 := by
      rw [UInt64.toNat_add]; simp; omega
    rw [powTable.eq_1] at h
    simp only [hklt, ite_true, bind, SolanaM.bind, stw, storeU64, rawStoreU64, ia_eq] at h
    have hw : ia scr P_OFF k = ia scr P_OFF (UInt64.ofNat k.toNat) := by rw [← lvl_ofNat k]
    rw [hw] at h
    exact Out_trans _ _ _ _ _ _ (wr_Out s scr P_OFF hF _ hk512 cur)
      (ih (k + 1) _ (by omega) (by omega) _ r s' h)

theorem Out_mono (s s' : SvmState) (scr b1 b2 : UInt64) (l1 l2 : Nat) (hm : scr.toNat + 27904 ≤ 2 ^ 64)
    (hb1 : b1.toNat + l1 ≤ 27904) (hb2 : b2.toNat + l2 ≤ 27904) (hb1' : b1.toNat < 27904) (hb2' : b2.toNat < 27904)
    (hsub : b2.toNat ≤ b1.toNat ∧ b1.toNat + l1 ≤ b2.toNat + l2) (h : Out s s' scr b1 l1) :
    Out s s' scr b2 l2 := by
  intro x hx; apply h; unfold inSpanNat at hx ⊢
  have e1 : (scr + b1).toNat = scr.toNat + b1.toNat := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  have e2 : (scr + b2).toNat = scr.toNat + b2.toNat := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  rw [e1]; rw [e2] at hx; omega

theorem tables_frame (scr : UInt64) (hm : scr.toNat + 27904 ≤ 2 ^ 64) :
    ∀ F (k : UInt64), 512 - k.toNat = F → k.toNat ≤ 512 →
    ∀ (s : SvmState) (r : Unit) (s' : SvmState),
      tables scr k s = .ok r s' → Out s s' scr Z_OFF 8192 := by
  have hZ : Fits scr Z_OFF := by unfold Fits; show scr.toNat + 12288 + 4096 ≤ _; omega
  have hI : Fits scr IZ_OFF := by unfold Fits; show scr.toNat + 16384 + 4096 ≤ _; omega
  have mZ : ∀ s s', Out s s' scr Z_OFF 4096 → Out s s' scr Z_OFF 8192 := fun s s' h =>
    Out_mono s s' scr Z_OFF Z_OFF 4096 8192 hm (by decide) (by decide) (by decide) (by decide) (by decide) h
  have mI : ∀ s s', Out s s' scr IZ_OFF 4096 → Out s s' scr Z_OFF 8192 := fun s s' h =>
    Out_mono s s' scr IZ_OFF Z_OFF 4096 8192 hm (by decide) (by decide) (by decide) (by decide) (by decide) h
  intro F
  induction F with
  | zero =>
    intro k hF0 hk s r s' h
    have hkge : ¬ k < N := by rw [UInt64.lt_iff_toNat_lt]; show ¬ _ < 512; omega
    rw [tables.eq_1] at h
    simp only [hkge, ite_false] at h
    have h2 : SvmStep.ok () s = SvmStep.ok r s' := h
    have hs : s' = s := (SvmStep.ok.inj h2).2.symm
    subst hs; exact Out_refl _ _ _ _
  | succ F ih =>
    intro k hF0 hk s r s' h
    have hklt : k < N := by rw [UInt64.lt_iff_toNat_lt]; show _ < 512; omega
    have hk512 : k.toNat < 512 := UInt64.lt_iff_toNat_lt.mp hklt
    have hk1 : (k + 1).toNat = k.toNat + 1 := by
      rw [UInt64.toNat_add]; simp; omega
    rw [tables.eq_1] at h
    simp only [hklt, ite_true, bind, SolanaM.bind, ldw, stw, loadU64, storeU64, rawLoadU64,
      rawStoreU64, ia_eq] at h
    have hwZ : ia scr Z_OFF k = ia scr Z_OFF (UInt64.ofNat k.toNat) := by rw [← lvl_ofNat k]
    have hwI : ia scr IZ_OFF k = ia scr IZ_OFF (UInt64.ofNat k.toNat) := by rw [← lvl_ofNat k]
    generalize brv9 k = e at h
    generalize s.readU64 (ia scr P_OFF e) = zv at h
    rw [hwZ] at h
    generalize hs1 : s.writeU64 (ia scr Z_OFF (UInt64.ofNat k.toNat)) zv = s1 at h
    have f1 : Out s s1 scr Z_OFF 8192 := by rw [← hs1]; exact mZ _ _ (wr_Out s scr Z_OFF hZ _ hk512 zv)
    have key : ∀ (V : UInt64) (s2 : SvmState),
        s2 = s1.writeU64 (ia scr IZ_OFF (UInt64.ofNat k.toNat)) V →
        tables scr (k + 1) s2 = .ok r s' → Out s s' scr Z_OFF 8192 := by
      intro V s2 hs2 h2
      have f2 : Out s1 s2 scr Z_OFF 8192 := by rw [hs2]; exact mI _ _ (wr_Out s1 scr IZ_OFF hI _ hk512 V)
      exact Out_trans _ _ _ _ _ _ (Out_trans _ _ _ _ _ _ f1 f2) (ih (k + 1) (by omega) (by omega) s2 r s' h2)
    by_cases he0 : (e == 0) = true
    · rw [ite_eq_left he0] at h
      simp only [SolanaM.bind, rawStoreU64] at h
      rw [hwI] at h
      exact key 1 _ rfl h
    · rw [ite_eq_right he0] at h
      simp only [SolanaM.bind, rawLoadU64, rawStoreU64] at h
      rw [hwI] at h
      exact key _ _ rfl h

theorem wr8_Out (s : SvmState) (scr off v : UInt64) (h : (scr + off).toNat + 8 ≤ 2 ^ 64) :
    Out s (s.writeU64 (scr + off) v) scr off 8 := by
  intro x hx
  apply mem_writeU64_outside_span _ _ x _ h
  unfold inSpan; unfold inSpanNat at hx
  have : (8 : UInt64).toNat = 8 := rfl
  rw [this]; exact hx

theorem normS1_frame (scr : UInt64) (hm : scr.toNat + 27904 ≤ 2 ^ 64) :
    ∀ F (i : UInt64), 512 - i.toNat = F → i.toNat ≤ 512 →
    ∀ (s : SvmState) (r : Unit) (s' : SvmState),
      normS1 scr i s = .ok r s' → Out s s' scr (META_OFF + M_ACC) 8 := by
  have hA : (scr + (META_OFF + M_ACC)).toNat + 8 ≤ 2 ^ 64 := by
    have h0 : (META_OFF + M_ACC).toNat = 21536 := rfl
    rw [UInt64.toNat_add, h0, Nat.mod_eq_of_lt (by omega)]; omega
  intro F
  induction F with
  | zero =>
    intro i hF0 hi s r s' h
    have hige : ¬ i < N := by rw [UInt64.lt_iff_toNat_lt]; show ¬ _ < 512; omega
    rw [normS1.eq_1] at h
    simp only [hige, ite_false] at h
    have h2 : SvmStep.ok () s = SvmStep.ok r s' := h
    have hs' : s' = s := (SvmStep.ok.inj h2).2.symm
    subst hs'; exact Out_refl _ _ _ _
  | succ F ih =>
    intro i hF0 hi s r s' h
    have hilt : i < N := by rw [UInt64.lt_iff_toNat_lt]; show _ < 512; omega
    have hi1 : (i + 1).toNat = i.toNat + 1 := by
      rw [UInt64.toNat_add]; simp; omega
    rw [normS1.eq_1] at h
    simp only [hilt, ite_true, bind, SolanaM.bind, ldw, loadU64, storeU64, rawLoadU64,
      rawStoreU64, ia_eq] at h
    generalize s.readU64 (scr + (META_OFF + M_ACC)) + _ = V at h
    exact Out_trans _ _ _ _ _ _ (wr8_Out s scr _ V hA) (ih (i + 1) (by omega) (by omega) _ r s' h)

theorem nInv_val : Falcon512.nInv = 12265 := by decide +kernel

theorem sq_center (c t : Nat) (hc : c < 12289) (ht : t < 12289) :
    (if (c + 12289 - t) % 12289 > 6144 then 12289 - (c + 12289 - t) % 12289 else (c + 12289 - t) % 12289) *
    (if (c + 12289 - t) % 12289 > 6144 then 12289 - (c + 12289 - t) % 12289 else (c + 12289 - t) % 12289) =
    (Falcon512.center (Falcon512.modq ((c : Int) - (t : Int))) *
      Falcon512.center (Falcon512.modq ((c : Int) - (t : Int)))).toNat := by
  generalize hd : (c + 12289 - t) % 12289 = d
  have hm : Falcon512.modq ((c : Int) - (t : Int)) = d := by
    unfold Falcon512.modq Falcon512.q; omega
  rw [hm]
  unfold Falcon512.center Falcon512.q
  have hdl : d < 12289 := by rw [← hd]; exact Nat.mod_lt _ (by decide)
  by_cases h : d > 6144
  · rw [ite_eq_left h, ite_eq_left (show d > 12289 / 2 by omega)]
    have he : ((d : Int) - ((12289 : Nat) : Int)) = -(((12289 - d : Nat)) : Int) := by omega
    rw [he, Int.neg_mul_neg, ← Int.natCast_mul, Int.toNat_natCast]
  · rw [ite_eq_right h, ite_eq_right (show ¬ d > 12289 / 2 by omega), ← Int.natCast_mul, Int.toNat_natCast]

theorem foldl_add_eq {α : Type} (f : α → Nat) : ∀ (l : List α) (a : Nat),
    l.foldl (fun acc x => acc + f x) a = a + (l.map f).sum := by
  intro l; induction l with
  | nil => intro a; simp
  | cons x l ih => intro a; rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]; omega

theorem sqNorm_eq (g : Nat → Int) :
    Falcon512.sqNorm ((List.range 512).map g) = normSum (fun k => (g k * g k).toNat) 0 := by
  unfold Falcon512.sqNorm normSum
  rw [List.foldl_map, foldl_add_eq (fun k => (g k * g k).toNat), List.range_eq_range']
  simp

theorem normSum_le (f : Nat → Nat) (B : Nat) (hf : ∀ k, k < 512 → f k ≤ B) :
    ∀ m i, 512 - i = m → normSum f i ≤ m * B := by
  intro m; induction m with
  | zero => intro i hi; unfold normSum; rw [hi]; simp
  | succ m ih =>
    intro i hi
    rw [normSum_succ f i (by omega)]
    have := ih (i + 1) (by omega); have := hf i (by omega)
    rw [Nat.succ_mul]; omega

theorem bind_ok_inv {α : Type} (m : SolanaM Unit) (f : Unit → SolanaM α) (s s' : SvmState) (r : α)
    (h : (m >>= f) s = .ok r s') : ∃ s1, m s = .ok () s1 ∧ f () s1 = .ok r s' := by
  have h' : SolanaM.bind m f s = .ok r s' := h
  unfold SolanaM.bind at h'
  rcases hm : m s with ⟨u, s1⟩ | ⟨c, s1⟩
  · rw [hm] at h'; exact ⟨s1, rfl, h'⟩
  · rw [hm] at h'; cases h'

theorem A_Out (s s' : SvmState) (scr base b : UInt64) (l : Nat) (hm : scr.toNat + 27904 ≤ 2 ^ 64)
    (hbase : base.toNat + 4096 ≤ 27904) (hb : b.toNat + l ≤ 27904) (hb' : b.toNat < 27904)
    (hdis : base.toNat + 4096 ≤ b.toNat ∨ b.toNat + l ≤ base.toNat) (h : Out s s' scr b l)
    (k : Nat) (hk : k < 512) : A s' scr base k = A s scr base k := by
  have hF : Fits scr base := by unfold Fits; omega
  have hk8 := ia_toNat scr base hF k hk
  have e1 : (scr + b).toNat = scr.toNat + b.toNat := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  unfold A; congr 1
  apply readU64_eq_of_memEqRange (by rw [hk8]; omega)
  intro y hy; unfold inSpan at hy
  have h8 : (8 : UInt64).toNat = 8 := rfl
  rw [hk8, h8] at hy
  exact h y (by unfold inSpanNat; rw [e1]; omega)

/-- Frame of the arithmetic tail: `H`/`S2`, the twiddle tables, the power table, the accumulator. -/
def TFrame (s s' : SvmState) (scr : UInt64) : Prop :=
  ∀ x, ¬ inSpanNat (scr + H_OFF) 8192 x → ¬ inSpanNat (scr + Z_OFF) 8192 x →
    ¬ inSpanNat (scr + P_OFF) 4096 x → ¬ inSpanNat (scr + (META_OFF + M_ACC)) 8 x → s'.mem x = s.mem x

theorem TFrame_trans (s1 s2 s3 : SvmState) (scr : UInt64) (h1 : TFrame s1 s2 scr) (h2 : TFrame s2 s3 scr) :
    TFrame s1 s3 scr := fun x a b c d => (h2 x a b c d).trans (h1 x a b c d)

theorem T_HS (s s' : SvmState) (scr base : UInt64) (hm : scr.toNat + 27904 ≤ 2 ^ 64)
    (hb : base.toNat + 4096 ≤ 8192) (h : Out s s' scr base 4096) : TFrame s s' scr :=
  fun x hx _ _ _ => Out_mono s s' scr base H_OFF 4096 8192 hm (by omega) (by decide) (by omega) (by decide)
    ⟨by show 0 ≤ _; omega, by show _ ≤ 0 + 8192; omega⟩ h x hx
theorem T_Z (s s' : SvmState) (scr : UInt64)
    (h : Out s s' scr Z_OFF 8192) : TFrame s s' scr := fun x _ hx _ _ => h x hx
theorem T_P (s s' : SvmState) (scr : UInt64)
    (h : Out s s' scr P_OFF 4096) : TFrame s s' scr := fun x _ _ hx _ => h x hx
theorem T_A (s s' : SvmState) (scr : UInt64)
    (h : Out s s' scr (META_OFF + M_ACC) 8) : TFrame s s' scr := fun x _ _ _ hx => h x hx

theorem arr_map_get (u : Array Nat) (f : Nat → Nat) (i : Nat) (hi : i < u.size) :
    (u.map f)[i]! = f u[i]! := by
  rw [getElem!_pos (u.map f) i (by simp; exact hi), getElem!_pos u i hi]; simp

/-- The entrypoint's arithmetic tail: twiddle tables, `NTT(h)`, `NTT(s₂)`, pointwise product,
    inverse butterflies, then the `‖s₁‖²` accumulation. -/
def arithPhase (scr : UInt64) : SolanaM Unit := do
  powTable scr 0 1
  tables scr 0
  nttLevels scr H_OFF 0
  nttLevels scr S2_OFF 0
  pointwise scr 0
  inttLevels scr S2_OFF 0
  storeU64 scr (META_OFF + M_ACC) 0
  normS1 scr 0

theorem sqd_le (s : SvmState) (scr : UInt64) (k : Nat) : sqd s scr k ≤ 6144 * 6144 := by
  unfold sqd; simp only []
  generalize (A s scr C_OFF k + 12289 - A s scr S2_OFF k * 12265 % 12289) % 12289 = d
  split
  · rename_i h; by_cases hd : d ≤ 12289
    · exact Nat.mul_le_mul (by omega) (by omega)
    · rw [show 12289 - d = 0 by omega]; simp
  · rename_i h; exact Nat.mul_le_mul (by omega) (by omega)

theorem mulNtt_eq (a h : Array Nat) :
    Falcon512.mulNtt a h =
      (inttFrom Falcon512.izetas 0 (pointwiseProd (nttFrom Falcon512.zetas 0 a) (nttFrom Falcon512.zetas 0 h))).map
        (fun x => x * Falcon512.nInv % Falcon512.q) := by
  unfold Falcon512.mulNtt Falcon512.intt
  rw [ntt_eq_nttFrom, ntt_eq_nttFrom, ← intt_levels_eq_inttFrom]; rfl

theorem arithPhase_spec (scr : UInt64) (hm : scr.toNat + 27904 ≤ 2 ^ 64) (s s' : SvmState)
    (h a : Array Nat)
    (hH : Rep s scr H_OFF h) (hHl : ∀ n, n < 512 → A s scr H_OFF n < 12289)
    (hS : Rep s scr S2_OFF a) (hSl : ∀ n, n < 512 → A s scr S2_OFF n < 12289)
    (hCl : ∀ n, n < 512 → A s scr C_OFF n < 12289)
    (hrun : arithPhase scr s = .ok () s') :
    (s'.readU64 (accAddr scr)).toNat = Falcon512.sqNorm ((List.range 512).map fun i =>
      Falcon512.center (Falcon512.modq ((A s scr C_OFF i : Int) - ((Falcon512.mulNtt a h)[i]! : Int)))) ∧
    TFrame s s' scr := by
  have hFH : Fits scr H_OFF := by unfold Fits; show scr.toNat + 0 + 4096 ≤ _; omega
  have hFS : Fits scr S2_OFF := by unfold Fits; show scr.toNat + 4096 + 4096 ≤ _; omega
  have hFC : Fits scr C_OFF := by unfold Fits; show scr.toNat + 8192 + 4096 ≤ _; omega
  have hFZ : Fits scr Z_OFF := by unfold Fits; show scr.toNat + 12288 + 4096 ≤ _; omega
  have hFI : Fits scr IZ_OFF := by unfold Fits; show scr.toNat + 16384 + 4096 ≤ _; omega
  have hFP : Fits scr P_OFF := by unfold Fits; show scr.toNat + 23808 + 4096 ≤ _; omega
  unfold arithPhase at hrun
  obtain ⟨s1, e1, hrun⟩ := bind_ok_inv _ _ _ _ _ hrun
  obtain ⟨s2, e2, hrun⟩ := bind_ok_inv _ _ _ _ _ hrun
  obtain ⟨s3, e3, hrun⟩ := bind_ok_inv _ _ _ _ _ hrun
  obtain ⟨s4, e4, hrun⟩ := bind_ok_inv _ _ _ _ _ hrun
  obtain ⟨s5, e5, hrun⟩ := bind_ok_inv _ _ _ _ _ hrun
  obtain ⟨s6, e6, hrun⟩ := bind_ok_inv _ _ _ _ _ hrun
  obtain ⟨s7, e7, e8⟩ := bind_ok_inv _ _ _ _ _ hrun
  -- frames
  have o1 := powTable_frame scr hFP _ 0 1 rfl (by simp) s () s1 e1
  have o2 := tables_frame scr hm _ 0 rfl (by simp) s1 () s2 e2
  have o3 := nttLevels_frame scr H_OFF hFH _ 0 rfl (by omega) s2 () s3 e3
  have o4 := nttLevels_frame scr S2_OFF hFS _ 0 rfl (by omega) s3 () s4 e4
  have o5 := pointwise_frame scr hFS _ 0 rfl (by simp) s4 () s5 e5
  have o6 := inttLevels_frame scr S2_OFF hFS _ 0 rfl (by omega) s5 () s6 e6
  have hs7 : s7 = s6.writeU64 (scr + (META_OFF + M_ACC)) 0 := by
    have : storeU64 scr (META_OFF + M_ACC) 0 s6 = .ok () (s6.writeU64 (scr + (META_OFF + M_ACC)) 0) := rfl
    rw [this] at e7; exact ((SvmStep.ok.inj e7).2).symm
  have hA8 : (scr + (META_OFF + M_ACC)).toNat + 8 ≤ 2 ^ 64 := by
    have h0 : (META_OFF + M_ACC).toNat = 21536 := rfl
    rw [UInt64.toNat_add, h0, Nat.mod_eq_of_lt (by omega)]; omega
  have o7 : Out s6 s7 scr (META_OFF + M_ACC) 8 := by rw [hs7]; exact wr8_Out s6 scr _ 0 hA8
  have o8 := normS1_frame scr hm _ 0 rfl (by simp) s7 () s' e8
  -- the step-wise "A unchanged" facts
  have aP : ∀ base : UInt64, base.toNat + 4096 ≤ 23808 → ∀ k, k < 512 → A s1 scr base k = A s scr base k :=
    fun base hb k hk => A_Out s s1 scr base P_OFF 4096 hm (by omega) (by decide) (by decide) (Or.inl hb) o1 k hk
  have aZ : ∀ base : UInt64, base.toNat + 4096 ≤ 12288 → ∀ k, k < 512 → A s2 scr base k = A s1 scr base k :=
    fun base hb k hk => A_Out s1 s2 scr base Z_OFF 8192 hm (by omega) (by decide) (by decide) (Or.inl hb) o2 k hk
  -- tables
  obtain ⟨hZ2, hI2⟩ := tables_setup scr hFP hFZ hFI s s1 s2 () () e1 e2
  have hH2 : Rep s2 scr H_OFF h := ⟨hH.1, fun n hn => by
    rw [aZ H_OFF (by decide) n hn, aP H_OFF (by decide) n hn]; exact hH.2 n hn⟩
  have hS2 : Rep s2 scr S2_OFF a := ⟨hS.1, fun n hn => by
    rw [aZ S2_OFF (by decide) n hn, aP S2_OFF (by decide) n hn]; exact hS.2 n hn⟩
  have hH2l : ∀ n, n < 512 → A s2 scr H_OFF n < 12289 := fun n hn => by
    rw [aZ H_OFF (by decide) n hn, aP H_OFF (by decide) n hn]; exact hHl n hn
  have hS2l : ∀ n, n < 512 → A s2 scr S2_OFF n < 12289 := fun n hn => by
    rw [aZ S2_OFF (by decide) n hn, aP S2_OFF (by decide) n hn]; exact hSl n hn
  have hC2 : ∀ n, n < 512 → A s2 scr C_OFF n = A s scr C_OFF n := fun n hn => by
    rw [aZ C_OFF (by decide) n hn, aP C_OFF (by decide) n hn]
  -- NTT(h)
  obtain ⟨hr3, hi3, hz3⟩ := nttLevels_spec scr H_OFF hFH hFZ (Or.inl (by decide)) Falcon512.zetas zetas_lt
    _ 0 rfl (by omega) s2 () s3 h hH2 hH2l hZ2 e3
  have aH : ∀ (t t' : SvmState) (base : UInt64), Out t t' scr H_OFF 4096 → base.toNat ≥ 4096 →
      base.toNat + 4096 ≤ 27904 → ∀ k, k < 512 → A t' scr base k = A t scr base k :=
    fun t t' base o hb hb2 k hk => A_Out t t' scr base H_OFF 4096 hm hb2 (by decide) (by decide)
      (Or.inr (by show 0 + 4096 ≤ _; omega)) o k hk
  have aS : ∀ (t t' : SvmState) (base : UInt64), Out t t' scr S2_OFF 4096 →
      (base.toNat + 4096 ≤ 4096 ∨ 8192 ≤ base.toNat) →
      base.toNat + 4096 ≤ 27904 → ∀ k, k < 512 → A t' scr base k = A t scr base k :=
    fun t t' base o hb hb2 k hk => A_Out t t' scr base S2_OFF 4096 hm hb2 (by decide) (by decide)
      (by rcases hb with hb | hb; exact Or.inl hb; exact Or.inr (by show 4096 + 4096 ≤ _; omega)) o k hk
  have hS3 : Rep s3 scr S2_OFF a := ⟨hS.1, fun n hn => by
    rw [aH s2 s3 S2_OFF o3 (by decide) (by decide) n hn]; exact hS2.2 n hn⟩
  have hS3l : ∀ n, n < 512 → A s3 scr S2_OFF n < 12289 := fun n hn => by
    rw [aH s2 s3 S2_OFF o3 (by decide) (by decide) n hn]; exact hS2l n hn
  have hZ3 : ∀ k, k < 512 → A s3 scr Z_OFF k = Falcon512.zetas[k]! := fun k hk => by rw [hz3 k hk]; exact hZ2 k hk
  -- NTT(s₂)
  obtain ⟨hr4, hi4, _⟩ := nttLevels_spec scr S2_OFF hFS hFZ (Or.inl (by decide)) Falcon512.zetas zetas_lt
    _ 0 rfl (by omega) s3 () s4 a hS3 hS3l hZ3 e4
  have hH4 : Rep s4 scr H_OFF (nttFrom Falcon512.zetas 0 h) := ⟨hr3.1, fun n hn => by
    rw [aS s3 s4 H_OFF o4 (Or.inl (by decide)) (by decide) n hn]; exact hr3.2 n hn⟩
  have hH4l : ∀ n, n < 512 → A s4 scr H_OFF n < 12289 := fun n hn => by
    rw [aS s3 s4 H_OFF o4 (Or.inl (by decide)) (by decide) n hn]; exact hi3 n hn
  -- pointwise
  obtain ⟨hr5, _, hi5⟩ := pointwise_rep scr hFS hFH s4 () s5 _ _ hr4 hH4 hi4 hH4l e5
  -- inverse
  have hIZ5 : ∀ k, k < 512 → A s5 scr IZ_OFF k = Falcon512.izetas[k]! := by
    intro k hk
    rw [aS s4 s5 IZ_OFF o5 (Or.inr (by decide)) (by decide) k hk,
      aS s3 s4 IZ_OFF o4 (Or.inr (by decide)) (by decide) k hk,
      aH s2 s3 IZ_OFF o3 (by decide) (by decide) k hk]
    exact hI2 k hk
  obtain ⟨hr6, hi6, _⟩ := iinttLevels_spec scr S2_OFF hFS hFI (Or.inl (by decide)) Falcon512.izetas izetas_lt
    _ 0 rfl (by omega) s5 () s6 _ hr5 hi5 hIZ5 e6
  -- C survives
  have hC6 : ∀ n, n < 512 → A s6 scr C_OFF n = A s scr C_OFF n := by
    intro n hn
    rw [aS s5 s6 C_OFF o6 (Or.inr (by decide)) (by decide) n hn,
      aS s4 s5 C_OFF o5 (Or.inr (by decide)) (by decide) n hn,
      aS s3 s4 C_OFF o4 (Or.inr (by decide)) (by decide) n hn,
      aH s2 s3 C_OFF o3 (by decide) (by decide) n hn]
    exact hC2 n hn
  have aAcc : ∀ base : UInt64, base.toNat + 4096 ≤ 21536 → ∀ k, k < 512 → A s7 scr base k = A s6 scr base k :=
    fun base hb k hk => A_Out s6 s7 scr base _ 8 hm (by omega) (by decide) (by decide) (Or.inl (by
      show _ ≤ 21536; omega)) o7 k hk
  have hacc7 : (s7.readU64 (accAddr scr)).toNat = 0 := by
    rw [hs7]; unfold accAddr; rw [readU64_writeU64_same']; rfl
  have hS7l : ∀ n, n < 512 → A s7 scr S2_OFF n < 12289 := fun n hn => by
    rw [aAcc S2_OFF (by decide) n hn]; exact hi6 n hn
  have hC7 : ∀ n, n < 512 → A s7 scr C_OFF n = A s scr C_OFF n := fun n hn => by
    rw [aAcc C_OFF (by decide) n hn]; exact hC6 n hn
  have hC7l : ∀ n, n < 512 → A s7 scr C_OFF n < 12289 := fun n hn => by rw [hC7 n hn]; exact hCl n hn
  have hbound : normSum (sqd s7 scr) 0 ≤ 512 * (6144 * 6144) :=
    normSum_le _ _ (fun k _ => sqd_le s7 scr k) 512 0 rfl
  have hn := normS1_spec scr hFS hFC (by omega) _ 0 rfl (by simp) s7 () s' hS7l hC7l
    (by rw [hacc7]; show 0 + normSum (sqd s7 scr) 0 < 2 ^ 64; omega) e8
  refine ⟨?_, ?_⟩
  · rw [hn, hacc7, Nat.zero_add, sqNorm_eq]
    show normSum (sqd s7 scr) (0 : UInt64).toNat = _
    apply normSum_congr
    intro k hk
    have hu : A s7 scr S2_OFF k = (inttFrom Falcon512.izetas 0
        (pointwiseProd (nttFrom Falcon512.zetas 0 a) (nttFrom Falcon512.zetas 0 h)))[k]! := by
      rw [aAcc S2_OFF (by decide) k hk]; exact hr6.2 k hk
    rw [mulNtt_eq, arr_map_get _ _ _ (by rw [hr6.1]; exact hk), ← hu, nInv_val]
    unfold sqd; simp only []
    rw [hC7 k hk]
    exact sq_center _ _ (hCl k hk) (Nat.mod_lt _ (by decide))
  · exact TFrame_trans _ _ _ _ (T_P s s1 scr o1) <| TFrame_trans _ _ _ _ (T_Z s1 s2 scr o2) <|
      TFrame_trans _ _ _ _ (T_HS s2 s3 scr H_OFF hm (by decide) o3) <|
      TFrame_trans _ _ _ _ (T_HS s3 s4 scr S2_OFF hm (by decide) o4) <|
      TFrame_trans _ _ _ _ (T_HS s4 s5 scr S2_OFF hm (by decide) o5) <|
      TFrame_trans _ _ _ _ (T_HS s5 s6 scr S2_OFF hm (by decide) o6) <|
      TFrame_trans _ _ _ _ (T_A s6 s7 scr o7) (T_A s7 s' scr o8)

end Tail

end Examples.Falcon512EntryRefine

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "Examples.Falcon512EntryRefine.")
