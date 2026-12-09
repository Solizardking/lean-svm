/-
  Examples.Falcon512SigRefine
  Refinement of the on-chain Falcon-512 signature decoder against the pure reference
  (work in progress).  This file so far: the bit view of the body.
-/
import Examples.Falcon512DecodeRefine

set_option autoImplicit false

open LeanSVM LeanSVM.Verify
open Examples.Falcon512Verify Examples.Falcon512Refine

namespace Examples.Falcon512SigRefine
open Falcon512

/-- The bit at position `p` (big-endian within each byte) of a byte list. -/
def bitAt (body : List UInt8) (p : Nat) : Bool :=
  (body[p / 8]!).toNat.testBit (7 - p % 8)

theorem bitsOf_cons (b : UInt8) (bs : List UInt8) :
    bitsOf (b :: bs) =
      [b.toNat.testBit 7, b.toNat.testBit 6, b.toNat.testBit 5, b.toNat.testBit 4,
       b.toNat.testBit 3, b.toNat.testBit 2, b.toNat.testBit 1, b.toNat.testBit 0] ++ bitsOf bs := by
  simp [bitsOf]

theorem bitsOf_length (body : List UInt8) : (bitsOf body).length = 8 * body.length := by
  induction body with
  | nil => simp [bitsOf]
  | cons b bs ih => rw [bitsOf_cons, List.length_append, ih]; simp; omega

theorem bitsOf_get (body : List UInt8) (p : Nat) (hp : p < 8 * body.length) :
    (bitsOf body)[p]! = bitAt body p := by
  induction body generalizing p with
  | nil => simp at hp
  | cons b bs ih =>
    rw [bitsOf_cons]
    by_cases h8 : p < 8
    · have hp0 : p / 8 = 0 := by omega
      have hpm : p % 8 = p := by omega
      unfold bitAt
      rw [hp0, hpm]
      have : (b :: bs)[0]! = b := rfl
      rw [this]
      rw [getElem!_pos _ p (by simp; omega), List.getElem_append_left (by simp; omega)]
      have hc : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · have h1 : (8 : Nat) ≤ p := by omega
      have e : [b.toNat.testBit 7, b.toNat.testBit 6, b.toNat.testBit 5, b.toNat.testBit 4,
          b.toNat.testBit 3, b.toNat.testBit 2, b.toNat.testBit 1, b.toNat.testBit 0].length = 8 := rfl
      rw [getElem!_pos _ p (by simp [bitsOf_length]; simp at hp; omega),
        List.getElem_append_right (by rw [e]; exact h1)]
      simp only [e]
      have := ih (p - 8) (by simp at hp; omega)
      rw [getElem!_pos _ (p - 8) (by simp [bitsOf_length]; simp at hp; omega)] at this
      rw [this]
      unfold bitAt
      have hq : p / 8 = (p - 8) / 8 + 1 := by omega
      have hm : p % 8 = (p - 8) % 8 := by omega
      rw [hq, hm]
      rfl

/-- The body bytes sit at `bp ..`. -/
def SigMem (s : SvmState) (bp : UInt64) (body : List UInt8) : Prop :=
  ∀ j, j < body.length → s.readU8 (bp + UInt64.ofNat j) = body[j]!

theorem bit_extract (b : UInt8) (k : UInt64) (hk : k.toNat ≤ 7) :
    ((b.toUInt64 >>> k) &&& 1) = if b.toNat.testBit k.toNat then 1 else 0 := by
  have hk' : k.toNat % 64 = k.toNat := by omega
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and, UInt64.toNat_shiftRight, UInt8.toNat_toUInt64, hk']
  have h1 : (1 : UInt64).toNat = 1 := rfl
  rw [h1, Nat.and_one_is_mod]
  unfold Nat.testBit
  rw [Nat.and_comm 1]
  have h2 : b.toNat >>> k.toNat % 2 = 0 ∨ b.toNat >>> k.toNat % 2 = 1 := by omega
  rcases h2 with h2 | h2
  · rw [h2]; simp [Nat.and_one_is_mod, h2]
  · rw [h2]; simp [Nat.and_one_is_mod, h2]

theorem getBit_spec (s : SvmState) (bp p : UInt64) (body : List UInt8)
    (hmem : SigMem s bp body) (hp : p.toNat < 8 * body.length) :
    getBit bp p s = .ok (if bitAt body p.toNat then 1 else 0) s := by
  have hq : (p >>> 3).toNat = p.toNat / 8 := by
    rw [UInt64.toNat_shiftRight]; show p.toNat >>> (3 % 64) = _
    rw [Nat.shiftRight_eq_div_pow]
  have hr : (p &&& 7).toNat = p.toNat % 8 := by
    rw [UInt64.toNat_and]; show p.toNat &&& 2 ^ 3 - 1 = _
    exact Nat.and_two_pow_sub_one_eq_mod _ 3
  have hb : s.readU8 (bp + (p >>> 3)) = body[p.toNat / 8]! := by
    have := hmem (p >>> 3).toNat (by rw [hq]; omega)
    rwa [← lvl_ofNat (p >>> 3), hq] at this
  have hk : (7 - (p &&& 7)).toNat = 7 - p.toNat % 8 := by
    have h7 : p &&& 7 ≤ 7 := by rw [UInt64.le_iff_toNat_le, hr]; show _ ≤ 7; omega
    rw [UInt64.toNat_sub_of_le _ _ h7, hr]; rfl
  unfold getBit
  simp only [bind, SolanaM.bind, loadU8, rawLoadU8, pure, SolanaM.pure]
  rw [hb, bit_extract _ _ (by rw [hk]; omega), hk]
  rfl

theorem readUnary_drop : ∀ (l : List Bool) (k z : Nat) (rest : List Bool),
    readUnary l k = some (z, rest) → k ≤ z ∧ rest = l.drop (z - k + 1) := by
  intro l
  induction l with
  | nil => intro k z rest h; simp [readUnary] at h
  | cons b l ih =>
    intro k z rest h
    cases b with
    | true =>
      simp [readUnary] at h
      obtain ⟨rfl, rfl⟩ := h
      simp
    | false =>
      simp only [readUnary] at h
      obtain ⟨h1, h2⟩ := ih (k + 1) z rest h
      refine ⟨by omega, ?_⟩
      rw [h2]
      have : z - k + 1 = (z - (k + 1) + 1) + 1 := by omega
      rw [this]; rfl

theorem SigMem_write (s : SvmState) (bp a v : UInt64) (body : List UInt8)
    (hnw : bp.toNat + body.length ≤ 2 ^ 64) (ha : a.toNat + 8 ≤ 2 ^ 64)
    (hd : a.toNat + 8 ≤ bp.toNat ∨ bp.toNat + body.length ≤ a.toNat) (h : SigMem s bp body) :
    SigMem (s.writeU64 a v) bp body := by
  intro j hj
  have hj' : (bp + UInt64.ofNat j).toNat = bp.toNat + j := by
    rw [UInt64.toNat_add, ofNat_toNat_small j (by omega), Nat.mod_eq_of_lt (by omega)]
  have := mem_writeU64_outside_span s a (bp + UInt64.ofNat j) v ha (by
    intro hin; unfold inSpan at hin
    have h8 : (8 : UInt64).toNat = 8 := rfl
    rw [hj', h8] at hin; omega)
  exact (show (s.writeU64 a v).readU8 (bp + UInt64.ofNat j) = _ from this).trans (h j hj)

set_option maxRecDepth 8000 in
theorem unary_spec (scr bp tb : UInt64) (body : List UInt8) (htb : tb.toNat = 8 * body.length)
    (hm : scr.toNat + 21504 + 16 ≤ 2 ^ 64) (hnw : bp.toNat + body.length ≤ 2 ^ 64)
    (hd : bp.toNat + body.length ≤ scr.toNat + 21504 ∨ scr.toNat + 21520 ≤ bp.toNat)
    (low : UInt64) (hl : low.toNat ≤ 127) :
    ∀ F (k : UInt64), 17 - k.toNat = F → k.toNat ≤ 17 → low.toNat + 128 * k.toNat ≤ 2047 →
      ∀ s : SvmState, SigMem s bp body →
      (∀ (r : Unit) (s' : SvmState), Falcon512Verify.unary scr bp tb low k s = .ok r s' →
        ∃ z' rest',
          readUnary ((bitsOf body).drop (s.readU64 (scr + (META_OFF + M_P))).toNat) k.toNat =
            some (z', rest') ∧
          low.toNat + 128 * z' ≤ 2047 ∧
          (s'.readU64 (scr + (META_OFF + M_Z))).toNat = z' ∧
          (s'.readU64 (scr + (META_OFF + M_P))).toNat =
            (s.readU64 (scr + (META_OFF + M_P))).toNat + (z' - k.toNat) + 1 ∧
          ∀ x : UInt64, ¬ inSpan (scr + (META_OFF + M_P)) 16 x → s'.mem x = s.mem x) ∧
      ((∃ z' rest',
          readUnary ((bitsOf body).drop (s.readU64 (scr + (META_OFF + M_P))).toNat) k.toNat =
            some (z', rest') ∧ low.toNat + 128 * z' ≤ 2047) →
        ∃ s', Falcon512Verify.unary scr bp tb low k s = .ok () s') := by
  have hPn : (scr + (META_OFF + M_P)).toNat = scr.toNat + 21504 := by
    rw [UInt64.toNat_add]
    show (scr.toNat + 21504) % _ = _
    exact Nat.mod_eq_of_lt (by omega)
  have hZn : (scr + (META_OFF + M_Z)).toNat = scr.toNat + 21512 := by
    rw [UInt64.toNat_add]
    show (scr.toNat + 21512) % _ = _
    exact Nat.mod_eq_of_lt (by omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  intro F
  induction F with
  | zero =>
    intro k hF0 hk hlow s hmem
    omega
  | succ F ih =>
    intro k hF0 hk hlow s hmem
    have hk17 : k < 17 := by rw [UInt64.lt_iff_toNat_lt]; show _ < 17; omega
    -- frame facts for writes to the two metadata words
    have hfr : ∀ (st : SvmState) (a v : UInt64), (a.toNat = scr.toNat + 21504 ∨ a.toNat = scr.toNat + 21512) →
        ∀ x : UInt64, ¬ inSpan (scr + (META_OFF + M_P)) 16 x → (st.writeU64 a v).mem x = st.mem x := by
      intro st a v ha x hx
      apply mem_writeU64_outside_span st a x v (by omega)
      intro hin; apply hx
      unfold inSpan at hin ⊢
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have h16 : (16 : UInt64).toNat = 16 := rfl
      rw [h8] at hin; rw [h16, hPn]; omega
    rw [Falcon512Verify.unary.eq_1]
    simp only [hk17, ite_true, bind, SolanaM.bind, loadU64, rawLoadU64, SolanaM.require, SolanaM.pure]
    generalize hP : s.readU64 (scr + (META_OFF + M_P)) = p
    by_cases hp : p < tb
    · have hq : (if decide (p < tb) = true then SolanaM.pure () else SolanaM.fail E_SIG) s =
          SvmStep.ok () s := by simp [hp, SolanaM.pure]
      have hpn : p.toNat < 8 * body.length := by
        rw [← htb]; exact UInt64.lt_iff_toNat_lt.mp hp
      have hp1 : (p + 1).toNat = p.toNat + 1 := by
        rw [UInt64.toNat_add]; show (p.toNat + 1) % _ = _
        have := tb.toNat_lt; exact Nat.mod_eq_of_lt (by omega)
      have hdrop : (bitsOf body).drop p.toNat =
          bitAt body p.toNat :: (bitsOf body).drop (p.toNat + 1) := by
        have hlt : p.toNat < (bitsOf body).length := by rw [bitsOf_length]; exact hpn
        rw [List.drop_eq_getElem_cons hlt, ← getElem!_pos (bitsOf body) p.toNat hlt,
          bitsOf_get body p.toNat hpn]
      simp only [hq]
      rw [getBit_spec s bp p body hmem hpn]
      simp only [storeU64, rawStoreU64]
      generalize hs1 : s.writeU64 (scr + (META_OFF + M_P)) (p + 1) = s1
      have hP1 : s1.readU64 (scr + (META_OFF + M_P)) = p + 1 := by rw [← hs1]; simp
      have hm1 : SigMem s1 bp body := by
        rw [← hs1]
        apply SigMem_write s bp _ _ body hnw (by rw [hPn]; omega) _ hmem
        rw [hPn]; omega
      have hf1 : ∀ x : UInt64, ¬ inSpan (scr + (META_OFF + M_P)) 16 x → s1.mem x = s.mem x := by
        intro x hx; rw [← hs1]; exact hfr s _ _ (Or.inl hPn) x hx
      by_cases hb : bitAt body p.toNat = true
      · rw [hb]
        simp only [ite_true, beq_self_eq_true]
        generalize hs2 : s1.writeU64 (scr + (META_OFF + M_Z)) k = s2
        have hZ2 : s2.readU64 (scr + (META_OFF + M_Z)) = k := by rw [← hs2]; simp
        have hP2 : s2.readU64 (scr + (META_OFF + M_P)) = p + 1 := by
          rw [← hs2, readU64_writeU64_disjoint_span _ _ _ _ (by rw [hZn]; omega) (by rw [hPn]; omega)
            (by unfold spansDisjoint; rw [hZn, hPn]; show _ ≤ _ ∨ _ ≤ _; omega), hP1]
        have hf2 : ∀ x : UInt64, ¬ inSpan (scr + (META_OFF + M_P)) 16 x → s2.mem x = s.mem x := by
          intro x hx; rw [← hs2, hfr s1 _ _ (Or.inr hZn) x hx]; exact hf1 x hx
        have hru : readUnary ((bitsOf body).drop p.toNat) k.toNat =
            some (k.toNat, (bitsOf body).drop (p.toNat + 1)) := by
          rw [hdrop, hb]; simp [readUnary]
        refine ⟨fun r s' h => ?_, fun _ => ⟨s2, by rw [← hs2]; rfl⟩⟩
        have h2 : SvmStep.ok () s2 = SvmStep.ok r s' := by rw [← hs2]; exact h
        have hs' : s' = s2 := (SvmStep.ok.inj h2).2.symm
        subst hs'
        refine ⟨k.toNat, _, hru, by omega, ?_, ?_, hf2⟩
        · rw [hZ2]
        · rw [hP2, hp1]; omega
      · have hb' : bitAt body p.toNat = false := by simpa using hb
        have hk1 : (k + 1).toNat = k.toNat + 1 := by
          rw [UInt64.toNat_add]; show (k.toNat + 1) % _ = _
          exact Nat.mod_eq_of_lt (by omega)
        have hcn : (low + 128 * (k + 1) ≤ 2047) ↔ low.toNat + 128 * (k.toNat + 1) ≤ 2047 := by
          rw [UInt64.le_iff_toNat_le, UInt64.toNat_add, UInt64.toNat_mul, hk1]
          have e1 : (128 : UInt64).toNat = 128 := rfl
          have e2 : (2047 : UInt64).toNat = 2047 := rfl
          rw [e1, e2]
          have : 128 * (k.toNat + 1) % 2 ^ 64 = 128 * (k.toNat + 1) := Nat.mod_eq_of_lt (by omega)
          rw [this, Nat.mod_eq_of_lt (show low.toNat + 128 * (k.toNat + 1) < 2 ^ 64 by omega)]
        have hru : readUnary ((bitsOf body).drop p.toNat) k.toNat =
            readUnary ((bitsOf body).drop (p.toNat + 1)) (k.toNat + 1) := by
          rw [hdrop, hb']; simp [readUnary]
        rw [hb']
        simp only [Bool.false_eq_true, ite_false]
        have h01 : ((0 : UInt64) == 1) = false := rfl
        simp only [h01, Bool.false_eq_true, ite_false]
        by_cases hc : low + 128 * (k + 1) ≤ 2047
        · have hcN := hcn.mp hc
          have hq2 : (if decide (low + 128 * (k + 1) ≤ 2047) = true then SolanaM.pure () else
              SolanaM.fail E_SIG) s1 = SvmStep.ok () s1 := by simp [hc, SolanaM.pure]
          simp only [SolanaM.bind, hq2]
          obtain ⟨ih1, ih2⟩ := ih (k + 1) (by omega) (by omega) (by omega) s1 hm1
          rw [hP1, hp1, hk1] at ih1 ih2
          refine ⟨fun r s' h => ?_, fun hx => ?_⟩
          · obtain ⟨z', rest', e1, e2, e3, e4, e5⟩ := ih1 r s' h
            refine ⟨z', rest', ?_, e2, e3, ?_, fun x hx => ?_⟩
            · rw [hru]; exact e1
            · have := (readUnary_drop _ _ _ _ e1).1
              rw [e4]; omega
            · rw [e5 x hx]; exact hf1 x hx
          · obtain ⟨z', rest', e1, e2⟩ := hx
            rw [hru] at e1
            exact ih2 ⟨z', rest', e1, e2⟩
        · have hq2 : (if decide (low + 128 * (k + 1) ≤ 2047) = true then SolanaM.pure () else
              SolanaM.fail E_SIG) s1 = SvmStep.err E_SIG s1 := by simp [hc, SolanaM.fail]
          simp only [SolanaM.bind, hq2]
          refine ⟨fun r s' h => (by simp at h), fun hx => ?_⟩
          exfalso
          obtain ⟨z', rest', e1, e2⟩ := hx
          rw [hru] at e1
          have := (readUnary_drop _ _ _ _ e1).1
          exact hc (hcn.mpr (by omega))
    · have hq : (if decide (p < tb) = true then SolanaM.pure () else SolanaM.fail E_SIG) s =
          SvmStep.err E_SIG s := by simp [hp, SolanaM.fail]
      simp only [hq]
      refine ⟨fun r s' h => (by simp at h), fun hx => ?_⟩
      exfalso
      obtain ⟨z', rest', e1, e2⟩ := hx
      have hge : 8 * body.length ≤ p.toNat := by
        rw [← htb]; exact UInt64.not_lt.mp hp |> UInt64.le_iff_toNat_le.mp
      rw [List.drop_eq_nil_of_le (by rw [bitsOf_length]; exact hge)] at e1
      simp [readUnary] at e1

/-! ### The 8-bit window read by `decodeS2` -/

def winBits (r b0 b1 : Nat) : List Bool :=
  (List.range 8).map fun j => if r + j < 8 then b0.testBit (7 - (r + j)) else b1.testBit (15 - (r + j))

theorem byte_bits : ∀ n, n < 256 → bitsToNat ((List.range 8).map fun j => n.testBit (7 - j)) = n := by
  decide +kernel

theorem testBit_X (b0 b1 m : Nat) (h1 : b1 < 256) :
    (b0 * 256 + b1).testBit m = if m < 8 then b1.testBit m else b0.testBit (m - 8) := by
  have := Nat.testBit_two_pow_mul_add (a := b0) (b := b1) (i := 8) h1 m
  rw [show b0 * 256 + b1 = 2 ^ 8 * b0 + b1 by rw [Nat.mul_comm]]
  exact this

theorem win_eq (r b0 b1 : Nat) (hr : r < 8) (_h0 : b0 < 256) (h1 : b1 < 256) :
    ((b0 * 256 + b1) >>> (8 - r)) % 256 = bitsToNat (winBits r b0 b1) := by
  have hY : ((b0 * 256 + b1) >>> (8 - r)) % 256 < 256 := Nat.mod_lt _ (by omega)
  rw [← byte_bits _ hY]
  congr 1
  apply List.map_congr_left
  intro j hj
  have hj8 : j < 8 := List.mem_range.mp hj
  rw [show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
    testBit_X _ _ _ h1]
  have e : 8 - r + (7 - j) = 15 - (r + j) := by omega
  rw [e]
  by_cases hc : r + j < 8
  · have : ¬ (15 - (r + j) < 8) := by omega
    simp [hc, this, show 7 - j < 8 by omega]
    congr 1; omega
  · have : 15 - (r + j) < 8 := by omega
    simp [hc, this, show 7 - j < 8 by omega]

theorem w_val (b0 b1 : UInt8) (r : UInt64) (hr : r.toNat < 8) :
    ((((b0.toUInt64 <<< 8) ||| b1.toUInt64) >>> (8 - r)) &&& 0xFF).toNat =
      ((b0.toNat * 256 + b1.toNat) >>> (8 - r.toNat)) % 256 := by
  have hr2 : r ≤ 8 := by rw [UInt64.le_iff_toNat_le]; show _ ≤ 8; omega
  have hsub : (8 - r).toNat = 8 - r.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ hr2]; rfl
  simp only [UInt64.toNat_and, UInt64.toNat_shiftRight, UInt64.toNat_or, UInt64.toNat_shiftLeft,
    UInt8.toNat_toUInt64, hsub]
  have h8 : UInt64.toNat 8 = 8 := rfl
  have hm : UInt64.toNat 255 = 2 ^ 8 - 1 := rfl
  have hb0 : b0.toNat < 256 := b0.toNat_lt
  have hb1 : b1.toNat < 256 := b1.toNat_lt
  have e1 : b0.toNat <<< (UInt64.toNat 8 % 64) % 2 ^ 64 = b0.toNat * 256 := by
    rw [h8]
    show b0.toNat <<< 8 % 2 ^ 64 = _
    rw [Nat.shiftLeft_eq, show (2 : Nat) ^ 8 = 256 from rfl]; apply Nat.mod_eq_of_lt; omega
  have e2 : b0.toNat * 256 ||| b1.toNat = b0.toNat * 256 + b1.toNat := by
    have := Nat.shiftLeft_add_eq_or_of_lt (i := 8) (b := b1.toNat) (by omega) b0.toNat
    rw [Nat.shiftLeft_eq] at this
    simpa using this.symm
  rw [e1, e2, hm, Nat.and_two_pow_sub_one_eq_mod]
  have : (8 - r.toNat) % 64 = 8 - r.toNat := Nat.mod_eq_of_lt (by omega)
  rw [this]

theorem winBits_bitAt (body : List UInt8) (p : Nat) (b1 : Nat)
    (hb1 : p % 8 ≠ 0 → b1 = (body[p / 8 + 1]!).toNat) :
    winBits (p % 8) (body[p / 8]!).toNat b1 = (List.range 8).map fun j => bitAt body (p + j) := by
  unfold winBits
  apply List.map_congr_left
  intro j hj
  have hj8 : j < 8 := List.mem_range.mp hj
  unfold bitAt
  by_cases hc : p % 8 + j < 8
  · rw [if_pos hc]
    have e1 : (p + j) / 8 = p / 8 := by omega
    have e2 : (p + j) % 8 = p % 8 + j := by omega
    rw [e1, e2]
  · rw [if_neg hc, hb1 (by omega)]
    have e1 : (p + j) / 8 = p / 8 + 1 := by omega
    have e2 : 7 - (p + j) % 8 = 15 - (p % 8 + j) := by omega
    rw [e1, e2]

theorem drop_bit (body : List UInt8) (p : Nat) (hp : p < 8 * body.length) :
    (bitsOf body).drop p = bitAt body p :: (bitsOf body).drop (p + 1) := by
  have hlt : p < (bitsOf body).length := by rw [bitsOf_length]; exact hp
  rw [List.drop_eq_getElem_cons hlt, ← getElem!_pos (bitsOf body) p hlt, bitsOf_get body p hp]

theorem drop_byte (body : List UInt8) (p : Nat) (hp : p + 8 ≤ 8 * body.length) :
    (bitsOf body).drop p =
      bitAt body p :: bitAt body (p + 1) :: bitAt body (p + 2) :: bitAt body (p + 3) ::
      bitAt body (p + 4) :: bitAt body (p + 5) :: bitAt body (p + 6) :: bitAt body (p + 7) ::
      (bitsOf body).drop (p + 8) := by
  rw [drop_bit body p (by omega), drop_bit body (p + 1) (by omega), drop_bit body (p + 2) (by omega),
    drop_bit body (p + 3) (by omega), drop_bit body (p + 4) (by omega),
    drop_bit body (p + 5) (by omega), drop_bit body (p + 6) (by omega),
    drop_bit body (p + 7) (by omega)]

theorem decodeCoeff_len (l : List Bool) (c : Int) (rest : List Bool)
    (h : decodeCoeff l = some (c, rest)) : 8 ≤ l.length := by
  match l, h with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, _ => simp

theorem bitsToNat8 (x0 x1 x2 x3 x4 x5 x6 x7 : Bool) :
    bitsToNat [x0, x1, x2, x3, x4, x5, x6, x7] =
      128 * (if x0 then 1 else 0) + bitsToNat [x1, x2, x3, x4, x5, x6, x7] := by
  simp only [bitsToNat, List.foldl_cons, List.foldl_nil]
  omega

theorem bitsToNat7_lt (x1 x2 x3 x4 x5 x6 x7 : Bool) :
    bitsToNat [x1, x2, x3, x4, x5, x6, x7] < 128 := by
  simp only [bitsToNat, List.foldl_cons, List.foldl_nil]
  split <;> split <;> split <;> split <;> split <;> split <;> split <;> omega

/-- `A` depends only on the eight bytes of its word. -/
theorem A_eq_of_mem (s s' : SvmState) (scr base : UInt64) (hF : Fits scr base) (n : Nat)
    (hn : n < 512) (h : ∀ x : UInt64, inSpan (ia scr base (UInt64.ofNat n)) 8 x → s'.mem x = s.mem x) :
    A s' scr base n = A s scr base n := by
  unfold A
  have hk := ia_toNat scr base hF n hn
  have hF' := hF; unfold Fits at hF'
  rw [readU64_eq_of_memEqRange (s1 := s') (s2 := s) (by rw [hk]; omega) (fun x hx => h x hx)]

end Examples.Falcon512SigRefine
