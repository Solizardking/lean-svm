/-
  Examples.Falcon512EntryRefine
  Composition of the per-phase refinement proofs into the on-chain entrypoint (work in progress).

  - `memcpy_spec`, `memset_spec`: byte-level effect of the two syscalls (non-overlapping copy).
  - `hashPhase_spec`: the entrypoint's HashToPoint segment (copy `nonce ‖ msg` into `BUF`, zero
    the Keccak state, load the round constants, absorb, zero the counter, squeeze) leaves exactly
    the spec's `hashToPoint` samples in `C` when the spec succeeds within the machine's 64
    blocks, agrees with the spec's 1024-block fuel, and errors when the spec runs out. It writes
    only `C`, the state/temp/round-constant block, the counter and `BUF`.

  Planned: the arithmetic tail (tables, NTTs, pointwise product, norm) and the full entrypoint.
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

end Examples.Falcon512EntryRefine

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "Examples.Falcon512EntryRefine.")
