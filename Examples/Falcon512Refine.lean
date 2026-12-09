/-
  Examples.Falcon512Refine
  Refinement of the on-chain Falcon-512 verifier's memory-level loops against the pure
  reference `LeanSVM.Falcon512` / `LeanSVM.NttCorrect` (work in progress).

  Done: `ctInner_spec` — running the program's Cooley–Tukey butterfly loop `ctInner` on any
  `SvmState` whose `u64` array (at scratch offset `base`, 512 words) holds reduced values
  produces exactly the pure butterfly formula (`LeanSVM.NttCorrect.nF` / `nG`) on every word,
  leaves all words reduced, and touches nothing else of the array. No assumptions beyond the
  region fitting in the address space and reduced inputs.

  Planned (not yet done): the block / level loops (`ctBlocks`, `nttLevels`, their Gentleman–Sande
  mirrors and `pointwise`), then Keccak, the two decoders, and the entrypoint glue.
-/
import Examples.Falcon512Verify
import LeanSVM.Verify.Memory
import LeanSVM.NttCorrect
import LeanSVM.Verify.Hygiene

open LeanSVM LeanSVM.Verify
open Examples.Falcon512Verify

namespace Examples.Falcon512Refine

/-- Byte address of word `i` of the `u64` array at scratch offset `base`. -/
def ia (scr base : UInt64) (i : UInt64) : UInt64 := scr + (base + i * 8)

/-- Word `n` (as a natural number) of the array, read from memory. -/
def A (s : SvmState) (scr base : UInt64) (n : Nat) : Nat :=
  (s.readU64 (ia scr base (UInt64.ofNat n))).toNat

/-- The region fits in the address space. -/
def Fits (scr base : UInt64) : Prop := scr.toNat + base.toNat + 4096 ≤ 2 ^ 64

theorem ia_toNat (scr base : UInt64) (h : Fits scr base) (n : Nat) (hn : n < 512) :
    (ia scr base (UInt64.ofNat n)).toNat = scr.toNat + base.toNat + 8 * n := by
  unfold Fits at h
  have h1 : (UInt64.ofNat n).toNat = n := by
    simp; omega
  have h2 : (UInt64.ofNat n * 8).toNat = 8 * n := by
    rw [UInt64.toNat_mul, h1]; show n * (8 : UInt64).toNat % _ = _
    have : (8 : UInt64).toNat = 8 := rfl
    rw [this, Nat.mod_eq_of_lt (by omega)]; omega
  unfold ia
  have h3 : (base + UInt64.ofNat n * 8).toNat = base.toNat + 8 * n := by
    rw [UInt64.toNat_add, h2, Nat.mod_eq_of_lt (by have := base.toNat_lt; omega)]
  rw [UInt64.toNat_add, h3, Nat.mod_eq_of_lt (by omega)]; omega

/-- Writing word `i'` leaves every other word of the region unchanged. -/
theorem A_write (s : SvmState) (scr base : UInt64) (h : Fits scr base) (i' : Nat) (hi' : i' < 512)
    (v : UInt64) (n : Nat) (hn : n < 512) :
    A (s.writeU64 (ia scr base (UInt64.ofNat i')) v) scr base n =
      if n = i' then v.toNat else A s scr base n := by
  unfold A
  have h' := h; unfold Fits at h'
  by_cases hne : n = i'
  · subst hne
    rw [ite_eq_left rfl, SvmState.readU64_writeU64_same]
  · rw [ite_eq_right hne]
    congr 1
    apply readU64_writeU64_disjoint_span
    · rw [ia_toNat scr base h i' hi']; omega
    · rw [ia_toNat scr base h n hn]; omega
    · unfold spansDisjoint
      rw [ia_toNat scr base h i' hi', ia_toNat scr base h n hn]
      have : (8 : UInt64).toNat = 8 := rfl
      rw [this]; omega

theorem u_add_ofNat (a b : UInt64) (h : a.toNat + b.toNat < 2 ^ 64) :
    a + b = UInt64.ofNat (a.toNat + b.toNat) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt h]; simp; omega

theorem ofNat_toNat_small (n : Nat) (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n := by
  simp; omega

/-- The two stored butterfly outputs, as naturals. -/
theorem bfly_vals (z x y : UInt64) (hz : z.toNat < 12289) (hx : x.toNat < 12289)
    (hy : y.toNat < 12289) :
    ((x + z * y % Q) % Q).toNat = (x.toNat + z.toNat * y.toNat % 12289) % 12289 ∧
    ((x + Q - z * y % Q) % Q).toNat = (x.toNat + 12289 - z.toNat * y.toNat % 12289) % 12289 := by
  have hQ : Q.toNat = 12289 := rfl
  have hzy : (z * y).toNat = z.toNat * y.toNat := by
    rw [UInt64.toNat_mul]; apply Nat.mod_eq_of_lt
    have : z.toNat * y.toNat < 12289 * 12289 := Nat.mul_lt_mul'' hz hy
    omega
  have ht : (z * y % Q).toNat = z.toNat * y.toNat % 12289 := by
    rw [UInt64.toNat_mod, hzy, hQ]
  have htl : (z * y % Q).toNat < 12289 := by rw [ht]; exact Nat.mod_lt _ (by decide)
  constructor
  · have hs : (x + z * y % Q).toNat = x.toNat + z.toNat * y.toNat % 12289 := by
      rw [UInt64.toNat_add, ht]; apply Nat.mod_eq_of_lt; omega
    rw [UInt64.toNat_mod, hs, hQ]
  · have hxq : (x + Q).toNat = x.toNat + 12289 := by
      rw [UInt64.toNat_add, hQ]; apply Nat.mod_eq_of_lt; omega
    have hle : (z * y % Q) ≤ x + Q := by
      rw [UInt64.le_iff_toNat_le, hxq]; omega
    rw [UInt64.toNat_mod, UInt64.toNat_sub_of_le _ _ hle, hxq, ht, hQ]

theorem ia_eq (scr base x : UInt64) : scr + (base + x * 8) = ia scr base x := rfl

set_option maxRecDepth 8000 in
theorem ctInner_spec (scr base z start len : UInt64) (hF : Fits scr base)
    (hz : z.toNat < 12289) (hse : start.toNat + 2 * len.toNat ≤ 512) :
    ∀ F (j : UInt64), len.toNat - j.toNat = F → j.toNat ≤ len.toNat →
    ∀ (s : SvmState) (r : Unit) (s' : SvmState), (∀ n, n < 512 → A s scr base n < 12289) →
      ctInner scr base z start len j s = .ok r s' →
      (∀ n, n < 512 → A s' scr base n =
         if start.toNat + j.toNat ≤ n ∧ n < start.toNat + len.toNat then
           (A s scr base n + z.toNat * A s scr base (n + len.toNat) % 12289) % 12289
         else if start.toNat + len.toNat + j.toNat ≤ n ∧ n < start.toNat + 2 * len.toNat then
           (A s scr base (n - len.toNat) + 12289 - z.toNat * A s scr base n % 12289) % 12289
         else A s scr base n) ∧
      (∀ n, n < 512 → A s' scr base n < 12289) := by
  intro F
  induction F with
  | zero =>
    intro j hF0 hjl s r s' hinv h
    have hjge : ¬ j < len := by
      rw [UInt64.lt_iff_toNat_lt]; omega
    rw [ctInner.eq_1] at h
    simp only [hjge, ite_false] at h
    have hs : s' = s := by
      have h2 : SvmStep.ok () s = SvmStep.ok r s' := h
      exact (SvmStep.ok.inj h2).2.symm
    subst hs
    refine ⟨fun n hn => ?_, hinv⟩
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  | succ F ih =>
    intro j hF0 hjl s r s' hinv h
    have hjlt : j < len := by rw [UInt64.lt_iff_toNat_lt]; omega
    have hj1 : (j + 1).toNat = j.toNat + 1 := by
      rw [UInt64.toNat_add]; simp; omega
    have hsj : start + j = UInt64.ofNat (start.toNat + j.toNat) :=
      u_add_ofNat _ _ (by omega)
    have hsjl : start + j + len = UInt64.ofNat (start.toNat + j.toNat + len.toNat) := by
      rw [hsj, u_add_ofNat _ _ (by rw [ofNat_toNat_small _ (by omega)]; omega),
        ofNat_toNat_small _ (by omega)]
    rw [ctInner.eq_1] at h
    simp only [hjlt, ite_true, bind, SolanaM.bind, ldw, stw, loadU64, storeU64, rawLoadU64,
      rawStoreU64, ia_eq] at h
    have hjn : j.toNat < len.toNat := UInt64.lt_iff_toNat_lt.mp hjlt
    have hlt1 : start.toNat + j.toNat < 512 := by omega
    have hlt2 : start.toNat + j.toNat + len.toNat < 512 := by omega
    have hxA : (s.readU64 (ia scr base (start + j))).toNat = A s scr base (start.toNat + j.toNat) := by
      rw [hsj]; rfl
    have hyA : (s.readU64 (ia scr base (start + j + len))).toNat =
        A s scr base (start.toNat + j.toNat + len.toNat) := by
      rw [hsjl]; rfl
    have hx12 := hinv _ hlt1
    have hy12 := hinv _ hlt2
    obtain ⟨hv1, hv2⟩ := bfly_vals z (s.readU64 (ia scr base (start + j)))
      (s.readU64 (ia scr base (start + j + len))) hz (by rw [hxA]; exact hx12)
      (by rw [hyA]; exact hy12)
    rw [hxA, hyA] at hv1 hv2
    generalize hV1 : (s.readU64 (ia scr base (start + j)) +
      z * s.readU64 (ia scr base (start + j + len)) % Q) % Q = V1 at h hv1
    generalize hV2 : (s.readU64 (ia scr base (start + j)) + Q -
      z * s.readU64 (ia scr base (start + j + len)) % Q) % Q = V2 at h hv2
    rw [hsjl, hsj] at h
    generalize hs1 : (s.writeU64 (ia scr base (UInt64.ofNat (start.toNat + j.toNat))) V1).writeU64
      (ia scr base (UInt64.ofNat (start.toNat + j.toNat + len.toNat))) V2 = s1 at h
    have hA1 : ∀ n, n < 512 → A s1 scr base n =
        if n = start.toNat + j.toNat + len.toNat then V2.toNat
        else if n = start.toNat + j.toNat then V1.toNat else A s scr base n := by
      intro n hn
      rw [← hs1, A_write _ _ _ hF _ hlt2 _ _ hn, A_write _ _ _ hF _ hlt1 _ _ hn]
    have hinv1 : ∀ n, n < 512 → A s1 scr base n < 12289 := by
      intro n hn
      rw [hA1 n hn]
      split
      · rw [hv2]; exact Nat.mod_lt _ (by decide)
      · split
        · rw [hv1]; exact Nat.mod_lt _ (by decide)
        · exact hinv n hn
    obtain ⟨hform, hlt'⟩ := ih (j + 1) (by omega) (by omega) s1 r s' hinv1 h
    refine ⟨fun n hn => ?_, hlt'⟩
    rw [hform n hn, hj1]
    have hcase : n = start.toNat + j.toNat ∨ n = start.toNat + j.toNat + len.toNat ∨
        (start.toNat + j.toNat < n ∧ n < start.toNat + len.toNat) ∨
        (start.toNat + len.toNat + j.toNat < n ∧ n < start.toNat + 2 * len.toNat) ∨
        (n < start.toNat + j.toNat ∨
          (start.toNat + len.toNat ≤ n ∧ n < start.toNat + len.toNat + j.toNat) ∨
          start.toNat + 2 * len.toNat ≤ n) := by omega
    have key : ∀ m, m < 512 → m ≠ start.toNat + j.toNat → m ≠ start.toNat + j.toNat + len.toNat →
        A s1 scr base m = A s scr base m := by
      intro m hm h1 h2
      rw [hA1 m hm]
      simp only [h1, h2, ite_false]
    have k1 : A s1 scr base (start.toNat + j.toNat) = V1.toNat := by
      rw [hA1 _ hlt1]; simp only [show ¬(start.toNat + j.toNat = start.toNat + j.toNat + len.toNat)
        by omega, ite_false, ite_true]
    have k2 : A s1 scr base (start.toNat + j.toNat + len.toNat) = V2.toNat := by
      rw [hA1 _ hlt2]; simp only [ite_true]
    by_cases c1 : start.toNat + (j.toNat + 1) ≤ n ∧ n < start.toNat + len.toNat <;>
    by_cases c2 : start.toNat + len.toNat + (j.toNat + 1) ≤ n ∧ n < start.toNat + 2 * len.toNat <;>
    by_cases d1 : start.toNat + j.toNat ≤ n ∧ n < start.toNat + len.toNat <;>
    by_cases d2 : start.toNat + len.toNat + j.toNat ≤ n ∧ n < start.toNat + 2 * len.toNat <;>
    simp only [c1, c2, d1, d2, and_self, and_true, ↓reduceIte] <;>
    first | (exfalso; omega) | skip
    · rw [key n hn (by omega) (by omega),
        key (n + len.toNat) (by omega) (by omega) (by omega)]
    · rw [key (n - len.toNat) (by omega) (by omega) (by omega), key n hn (by omega) (by omega)]
    · obtain rfl : n = start.toNat + j.toNat := by omega
      rw [ite_eq_right (by omega), k1, hv1]
    · obtain rfl : n = start.toNat + j.toNat + len.toNat := by omega
      rw [ite_eq_right (by omega), k2, hv2]
      simp only [show start.toNat + j.toNat + len.toNat - len.toNat = start.toNat + j.toNat by omega]
    · exact key n hn (by omega) (by omega)

end Examples.Falcon512Refine

-- Build-time audit: every theorem in this namespace uses only the standard axioms.
open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "Examples.Falcon512Refine.")
