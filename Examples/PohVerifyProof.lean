import Examples.PohVerify
import Examples.Falcon512EndToEnd

/-!
# The on-chain PoH verifier decides exactly the spec

`Examples.PohVerify.entrypoint` checks a Proof of History segment with `sol_sha256`.
This file proves, against `LeanSVM`'s `SolanaM` semantics (`sysSha256` is byte-exact FIPS 180-4
SHA-256 over the slice descriptors), that it decides exactly `Examples.PohSpec.verify`:

- `hashLoop_spec`, `eqLoop_spec`, `copyLoop_spec`, `stepEntry_spec`: each piece computes its
  spec value, writes only the 64-byte scratch block, and never fails.
- `loop_spec`: over `k` records, `loop` succeeds exactly when `PohSpec.verify` accepts the
  decoded entries, leaving `PohSpec.final` in the scratch block; otherwise it fails with
  `E_HASH`.
- `verifyCore_spec` / `verifyCore_iff`: the same from the start hash, after the descriptor setup.
- `entrypoint_iff`: once the account and instruction checks pass, `entrypoint` succeeds if and
  only if `PohSpec.verify` accepts the start hash and the records of the instruction data, and
  then the scratch account holds the segment's last hash.

Hypotheses are about memory layout only: the scratch block is 8-byte aligned (as the loader
aligns account data) and does not wrap; the instruction data does not wrap and does not
overlap the scratch block.
-/
open LeanSVM LeanSVM.Verify Examples.PohVerify Examples.PohSpec

namespace Examples.PohVerifyProof

attribute [local irreducible] LeanSVM.Sha256.hash

theorem hashN_succ (n : Nat) (h : List UInt8) : hashN (n + 1) h = hashN n (Sha256.hash h) := by
  simp only [hashN]

theorem bind_step {α β : Type} {m : SolanaM α} {s s1 : SvmState} {a : α} (f : α → SolanaM β)
    (h : m s = .ok a s1) : (m >>= f) s = f a s1 := by
  show SolanaM.bind m f s = _
  unfold SolanaM.bind; rw [h]

theorem bind_err {α β : Type} {m : SolanaM α} {s s1 : SvmState} {c : UInt64} (f : α → SolanaM β)
    (h : m s = .err c s1) : (m >>= f) s = .err c s1 := by
  show SolanaM.bind m f s = _
  unfold SolanaM.bind; rw [h]

theorem tn {a b : UInt64} (h : a.toNat + b.toNat < 2 ^ 64) : (a + b).toNat = a.toNat + b.toNat :=
  u64_add_toNat_noWrap h

theorem sub1 {k : UInt64} (h : k ≠ 0) : (k - 1).toNat = k.toNat - 1 := by
  have : k.toNat ≠ 0 := fun h0 => h (UInt64.toNat_inj.mp (by simpa using h0))
  rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; show 1 ≤ k.toNat; omega)]; rfl

/-! ## The scratch block -/

/-- Layout of the 64-byte scratch block: two slice descriptors at `[0, 32)`, the hash at `[32, 64)`. -/
structure Lay (scr : UInt64) : Prop where
  nz : scr ≠ 0
  al : scr.toNat % 8 = 0
  fit : scr.toNat + 64 < 2 ^ 64

/-- Only the scratch block changed. -/
def Out (scr : UInt64) (s s' : SvmState) : Prop := ∀ x : UInt64, ¬ inSpan scr 64 x → s'.mem x = s.mem x

theorem Out_refl (scr : UInt64) (s : SvmState) : Out scr s s := fun _ _ => rfl
theorem Out_trans {scr : UInt64} {s1 s2 s3 : SvmState} (h1 : Out scr s1 s2) (h2 : Out scr s2 s3) :
    Out scr s1 s3 := fun x hx => (h2 x hx).trans (h1 x hx)

/-- The descriptor words the loops rely on. -/
def D (scr : UInt64) (s : SvmState) : Prop :=
  s.readU64 scr = scr + 32 ∧ s.readU64 (scr + 8) = 32 ∧ s.readU64 (scr + 24) = 32

/-- The current hash. -/
def cur (scr : UInt64) (s : SvmState) : List UInt8 := s.readBytes (scr + 32) 32

section
variable {scr : UInt64} (hL : Lay scr)
include hL

theorem t8 : (scr + 8).toNat = scr.toNat + 8 := tn (by have := hL.fit; show _ + 8 < _; omega)
theorem t16 : (scr + 16).toNat = scr.toNat + 16 := tn (by have := hL.fit; show _ + 16 < _; omega)
theorem t24 : (scr + 24).toNat = scr.toNat + 24 := tn (by have := hL.fit; show _ + 24 < _; omega)
theorem t32 : (scr + 32).toNat = scr.toNat + 32 := tn (by have := hL.fit; show _ + 32 < _; omega)

/-- Writing 32 bytes at `scr + 32`: only the scratch block changes, the descriptors stay. -/
theorem wb (s : SvmState) (bs : List UInt8) (hlen : bs.length = 32) :
    Out scr s (s.writeBytes (scr + 32) bs) ∧ (D scr s → D scr (s.writeBytes (scr + 32) bs)) ∧
    cur scr (s.writeBytes (scr + 32) bs) = bs ∧
    (∀ x : UInt64, (x.toNat < scr.toNat + 32 ∨ scr.toNat + 64 ≤ x.toNat) →
      (s.writeBytes (scr + 32) bs).mem x = s.mem x) := by
  have h32 := t32 hL; have hf := hL.fit
  have hout : ∀ x : UInt64, (x.toNat < scr.toNat + 32 ∨ scr.toNat + 64 ≤ x.toNat) →
      (s.writeBytes (scr + 32) bs).mem x = s.mem x := fun x hx =>
    SvmState.writeBytes_mem_outside s _ bs x (by omega) (by omega)
  refine ⟨fun x hx => hout x (by unfold inSpan at hx; have : (64 : UInt64).toNat = 64 := rfl; omega),
    fun ⟨d0, d8, d24⟩ => ⟨?_, ?_, ?_⟩, ?_, hout⟩
  · exact (readU64_eq_of_memEqRange (by omega) (fun x hx => hout x (by
      unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; omega))).trans d0
  · have := t8 hL
    exact (readU64_eq_of_memEqRange (by omega) (fun x hx => hout x (by
      unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; omega))).trans d8
  · have := t24 hL
    exact (readU64_eq_of_memEqRange (by omega) (fun x hx => hout x (by
      unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; omega))).trans d24
  · unfold cur; have h := SvmState.readBytes_writeBytes_same s (scr + 32) bs (by omega)
    rwa [hlen] at h

theorem sha_one (s : SvmState) (hD : D scr s) :
    LeanSVM.sha256 scr 1 (scr + CUR) s = .ok 0 (s.writeBytes (scr + 32) (Sha256.hash (cur scr s))) := by
  have h32 := t32 hL; have hf := hL.fit
  have hnz : (scr + 32 == 0) = false := by
    apply beq_false_of_ne; intro h; have := congrArg UInt64.toNat h; rw [h32] at this; simp at this
  have hs : (scr == 0) = false := beq_false_of_ne hL.nz
  have ha : (scr.toNat % 8 != 0) = false := by simp [hL.al]
  have hv : s.readSliceVec scr 1 = cur scr s := by
    simp [SvmState.readSliceVec, hD.1, hD.2.1, cur]
  unfold LeanSVM.sha256 sysSha256
  rw [if_neg (by simp [CUR, hnz, hs, ha])]
  show SvmStep.ok 0 (s.writeBytes (scr + 32) (Sha256.hash (s.readSliceVec scr 1))) = _
  rw [hv]

theorem hashLoop_spec : ∀ (n : Nat) (k : UInt64) (s : SvmState), k.toNat = n → D scr s →
    ∃ s', hashLoop scr k s = .ok () s' ∧ D scr s' ∧ Out scr s s' ∧ cur scr s' = hashN n (cur scr s) := by
  intro n; induction n with
  | zero =>
    intro k s hk hD
    have : k = 0 := UInt64.toNat_inj.mp (by simpa using hk)
    refine ⟨s, ?_, hD, Out_refl _ _, rfl⟩
    rw [hashLoop, dif_pos this]; rfl
  | succ n ih =>
    intro k s hk hD
    have hk0 : k ≠ 0 := fun h => by subst h; simp at hk
    obtain ⟨o1, d1, c1, _⟩ := wb hL s (Sha256.hash (cur scr s)) (Sha256.hash_length _)
    obtain ⟨s', e', d', o', c'⟩ := ih (k - 1) _ (by rw [sub1 hk0]; omega) (d1 hD)
    refine ⟨s', ?_, d', Out_trans o1 o', ?_⟩
    · rw [hashLoop, dif_neg hk0, bind_step _ (sha_one hL s hD)]; exact e'
    · rw [c', c1, hashN_succ]

end

/-! ## Byte loops -/

theorem eqLoop_spec : ∀ (n : Nat) (a b k : UInt64) (s : SvmState), k.toNat = n →
    a.toNat + n < 2 ^ 64 → b.toNat + n < 2 ^ 64 →
    eqLoop a b k s = .ok (s.readBytes a n == s.readBytes b n) s := by
  intro n; induction n with
  | zero =>
    intro a b k s hk _ _
    have : k = 0 := UInt64.toNat_inj.mp (by simpa using hk)
    rw [eqLoop, dif_pos this]; rfl
  | succ n ih =>
    intro a b k s hk ha hb
    have hk0 : k ≠ 0 := fun h => by subst h; simp at hk
    have ea : (a + 1).toNat = a.toNat + 1 := tn (by show _ + 1 < _; omega)
    have eb : (b + 1).toNat = b.toNat + 1 := tn (by show _ + 1 < _; omega)
    rw [eqLoop, dif_neg hk0]
    simp only [loadU8, u64_add_0]
    rw [bind_step _ (rfl : rawLoadU8 a s = .ok (s.readU8 a) s),
        bind_step _ (rfl : rawLoadU8 b s = .ok (s.readU8 b) s)]
    simp only [SvmState.readBytes, List.cons_beq_cons]
    by_cases hx : (s.readU8 a == s.readU8 b) = true
    · rw [if_pos hx, hx, Bool.true_and]
      exact ih _ _ _ s (by rw [sub1 hk0]; omega) (by omega) (by omega)
    · have hf : (s.readU8 a == s.readU8 b) = false := by simpa using hx
      rw [if_neg hx, hf, Bool.false_and]; rfl

theorem copyLoop_spec : ∀ (n : Nat) (dst src k : UInt64) (s : SvmState), k.toNat = n →
    dst.toNat + n < 2 ^ 64 → src.toNat + n < 2 ^ 64 →
    (dst.toNat + n ≤ src.toNat ∨ src.toNat + n ≤ dst.toNat) →
    ∃ s', copyLoop dst src k s = .ok () s' ∧ s'.readBytes dst n = s.readBytes src n ∧
      ∀ x : UInt64, (x.toNat < dst.toNat ∨ dst.toNat + n ≤ x.toNat) → s'.mem x = s.mem x := by
  intro n; induction n with
  | zero =>
    intro dst src k s hk _ _ _
    have : k = 0 := UInt64.toNat_inj.mp (by simpa using hk)
    exact ⟨s, by rw [copyLoop, dif_pos this]; rfl, rfl, fun _ _ => rfl⟩
  | succ n ih =>
    intro dst src k s hk hd hs hdis
    have hk0 : k ≠ 0 := fun h => by subst h; simp at hk
    have ed : (dst + 1).toNat = dst.toNat + 1 := tn (by show _ + 1 < _; omega)
    have es : (src + 1).toNat = src.toNat + 1 := tn (by show _ + 1 < _; omega)
    let s1 := s.writeU8 dst (s.readU8 src)
    have h1 : ∀ x : UInt64, x ≠ dst → s1.mem x = s.mem x := fun x hx => mem_writeU8_ne s dst x _ hx
    obtain ⟨s', e', c', o'⟩ := ih (dst + 1) (src + 1) (k - 1) s1 (by rw [sub1 hk0]; omega)
      (by omega) (by omega) (by omega)
    refine ⟨s', ?_, ?_, ?_⟩
    · rw [copyLoop, dif_neg hk0]
      simp only [loadU8, storeU8, u64_add_0]
      rw [bind_step _ (rfl : rawLoadU8 src s = .ok (s.readU8 src) s),
          bind_step _ (rfl : rawStoreU8 dst (s.readU8 src) s = .ok () s1)]
      exact e'
    · simp only [SvmState.readBytes]
      have m0 : s'.readU8 dst = s.readU8 src := by
        show s'.mem dst = s.mem src
        rw [o' dst (by omega)]; show (s.writeU8 dst (s.readU8 src)).mem dst = _
        simp [SvmState.writeU8, SvmState.readU8]
      rw [m0, c']
      congr 1
      apply SvmState.readBytes_eq_of_mem_eq _ _ _ _ (by omega)
      intro x hx1 hx2
      exact h1 x (fun h => by subst h; omega)
    · intro x hx
      rw [o' x (by omega), h1 x (fun h => by subst h; omega)]

/-! ## One record -/

/-- The record at `rec`, decoded as the spec's entry. -/
def entryAt (s : SvmState) (rec : UInt64) : Entry where
  numHashes := (s.readU64 rec).toNat
  mixin := if s.readU64 (rec + 8) = 0 then none else some (s.readBytes (rec + 16) 32)
  hash := s.readBytes (rec + 48) 32

/-- The record at `rec` does not wrap and lies outside the scratch block. -/
def Rec (scr rec : UInt64) : Prop :=
  rec.toNat + 80 < 2 ^ 64 ∧ (rec.toNat + 80 ≤ scr.toNat ∨ scr.toNat + 64 ≤ rec.toNat)

theorem outR {scr : UInt64} {s s' : SvmState} (hO : Out scr s s') (a : UInt64) (n : Nat)
    (h : a.toNat + n ≤ scr.toNat ∨ scr.toNat + 64 ≤ a.toNat) :
    ∀ x : UInt64, a.toNat ≤ x.toNat → x.toNat < a.toNat + n → s'.mem x = s.mem x := fun x h1 h2 =>
  hO x (by unfold inSpan; have : (64 : UInt64).toNat = 64 := rfl; omega)

theorem entryAt_congr {scr rec : UInt64} {s s' : SvmState} (hO : Out scr s s') (hR : Rec scr rec) :
    entryAt s' rec = entryAt s rec := by
  obtain ⟨hr, hd⟩ := hR
  have e8 : (rec + 8).toNat = rec.toNat + 8 := tn (by show _ + 8 < _; omega)
  have e16 : (rec + 16).toNat = rec.toNat + 16 := tn (by show _ + 16 < _; omega)
  have e48 : (rec + 48).toNat = rec.toNat + 48 := tn (by show _ + 48 < _; omega)
  have r0 : s'.readU64 rec = s.readU64 rec :=
    readU64_eq_of_memEqRange (by omega) (fun x hx => by
      unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl
      exact outR hO rec 80 (by omega) x (by omega) (by omega))
  have r8 : s'.readU64 (rec + 8) = s.readU64 (rec + 8) :=
    readU64_eq_of_memEqRange (by omega) (fun x hx => by
      unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl
      exact outR hO rec 80 (by omega) x (by omega) (by omega))
  have r16 : s'.readBytes (rec + 16) 32 = s.readBytes (rec + 16) 32 :=
    SvmState.readBytes_eq_of_mem_eq _ _ _ _ (by omega) (fun x h1 h2 =>
      outR hO rec 80 (by omega) x (by omega) (by omega))
  have r48 : s'.readBytes (rec + 48) 32 = s.readBytes (rec + 48) 32 :=
    SvmState.readBytes_eq_of_mem_eq _ _ _ _ (by omega) (fun x h1 h2 =>
      outR hO rec 80 (by omega) x (by omega) (by omega))
  unfold entryAt; rw [r0, r8, r16, r48]

section
variable {scr : UInt64} (hL : Lay scr)
include hL

theorem sha_two (s : SvmState) (hD : D scr s) (m : UInt64) (hm : s.readU64 (scr + 16) = m) :
    LeanSVM.sha256 scr 2 (scr + CUR) s =
      .ok 0 (s.writeBytes (scr + 32) (Sha256.hash (cur scr s ++ s.readBytes m 32))) := by
  have h32 := t32 hL; have hf := hL.fit
  have hnz : (scr + 32 == 0) = false := by
    apply beq_false_of_ne; intro h; have := congrArg UInt64.toNat h; rw [h32] at this; simp at this
  have hs : (scr == 0) = false := beq_false_of_ne hL.nz
  have ha : (scr.toNat % 8 != 0) = false := by simp [hL.al]
  have e24 : scr + 16 + 8 = scr + 24 := by rw [u64_add_assoc]; rfl
  have hv : s.readSliceVec scr 2 = cur scr s ++ s.readBytes m 32 := by
    simp [SvmState.readSliceVec, hD.1, hD.2.1, cur, hm, e24, hD.2.2]
  unfold LeanSVM.sha256 sysSha256
  rw [if_neg (by simp [CUR, hnz, hs, ha])]
  show SvmStep.ok 0 (s.writeBytes (scr + 32) (Sha256.hash (s.readSliceVec scr 2))) = _
  rw [hv]

/-- Storing the mixin pointer at `scr + 16`. -/
theorem st16 (s : SvmState) (hD : D scr s) (v : UInt64) :
    D scr (s.writeU64 (scr + 16) v) ∧ Out scr s (s.writeU64 (scr + 16) v) ∧
    cur scr (s.writeU64 (scr + 16) v) = cur scr s ∧ (s.writeU64 (scr + 16) v).readU64 (scr + 16) = v := by
  have h8 := t8 hL; have h16 := t16 hL; have h24 := t24 hL; have h32 := t32 hL; have hf := hL.fit
  have e8 : (8 : UInt64).toNat = 8 := rfl
  have hout : ∀ x : UInt64, (x.toNat < scr.toNat + 16 ∨ scr.toNat + 24 ≤ x.toNat) →
      (s.writeU64 (scr + 16) v).mem x = s.mem x := fun x hx =>
    mem_writeU64_outside_span s _ x v (by omega) (by unfold inSpan; omega)
  refine ⟨⟨?_, ?_, ?_⟩, fun x hx => hout x (by unfold inSpan at hx; have : (64 : UInt64).toNat = 64 := rfl; omega),
    ?_, readU64_writeU64_same' s _ v⟩
  · exact (readU64_eq_of_memEqRange (by omega) (fun x hx => hout x (by unfold inSpan at hx; omega))).trans hD.1
  · exact (readU64_eq_of_memEqRange (by omega) (fun x hx => hout x (by unfold inSpan at hx; omega))).trans hD.2.1
  · exact (readU64_eq_of_memEqRange (by omega) (fun x hx => hout x (by unfold inSpan at hx; omega))).trans hD.2.2
  · exact SvmState.readBytes_eq_of_mem_eq _ _ _ _ (by omega) (fun x h1 h2 => hout x (by omega))

theorem stepEntry_spec (rec : UInt64) (hR : Rec scr rec) (s : SvmState) (hD : D scr s) :
    ∃ s', stepEntry scr rec s =
        .ok (nextHash (cur scr s) (entryAt s rec) == (entryAt s rec).hash) s' ∧
      D scr s' ∧ Out scr s s' ∧ cur scr s' = nextHash (cur scr s) (entryAt s rec) := by
  have h32 := t32 hL; have hf := hL.fit
  obtain ⟨hr, hdj⟩ := hR
  have e48 : (rec + 48).toNat = rec.toNat + 48 := tn (by show _ + 48 < _; omega)
  have e16 : (rec + 16).toNat = rec.toNat + 16 := tn (by show _ + 16 < _; omega)
  -- the comparison at the end, from any state that only changed the scratch block
  have fin : ∀ s1 : SvmState, Out scr s s1 →
      eqLoop (scr + CUR) (rec + 48) 32 s1 = .ok (cur scr s1 == (entryAt s rec).hash) s1 := by
    intro s1 o1
    rw [eqLoop_spec 32 (scr + CUR) (rec + 48) 32 s1 rfl (by show (scr + 32).toNat + 32 < _; omega)
      (by omega)]
    have : s1.readBytes (rec + 48) 32 = s.readBytes (rec + 48) 32 :=
      SvmState.readBytes_eq_of_mem_eq _ _ _ _ (by omega) (fun x h1 h2 =>
        outR o1 rec 80 (by omega) x (by omega) (by omega))
    rw [this]; rfl
  unfold stepEntry
  simp only [loadU64, u64_add_0]
  rw [bind_step _ (rfl : rawLoadU64 rec s = .ok (s.readU64 rec) s),
      bind_step _ (rfl : rawLoadU64 (rec + 8) s = .ok (s.readU64 (rec + 8)) s)]
  by_cases hk : (s.readU64 (rec + 8) == 0) = true
  · have hk' : s.readU64 (rec + 8) = 0 := by simpa using hk
    have hn : nextHash (cur scr s) (entryAt s rec) = hashN (s.readU64 rec).toNat (cur scr s) := by
      simp [nextHash, entryAt, hk']
    rw [if_pos hk]
    obtain ⟨s1, e1, d1, o1, c1⟩ := hashLoop_spec hL _ (s.readU64 rec) s rfl hD
    refine ⟨s1, ?_, d1, o1, by rw [c1, hn]⟩
    rw [bind_step _ e1, fin s1 o1, c1, hn]
  · have hk' : s.readU64 (rec + 8) ≠ 0 := by simpa using hk
    have hn : nextHash (cur scr s) (entryAt s rec) =
        Sha256.hash (hashN ((s.readU64 rec).toNat - 1) (cur scr s) ++ s.readBytes (rec + 16) 32) := by
      simp [nextHash, entryAt, hk']
    rw [if_neg hk]
    have hn1 : (if (s.readU64 rec == 0) = true then (0 : UInt64) else s.readU64 rec - 1).toNat =
        (s.readU64 rec).toNat - 1 := by
      by_cases h0 : s.readU64 rec = 0
      · simp [h0]
      · simp only [h0, beq_iff_eq, if_false]; exact sub1 h0
    obtain ⟨s1, e1, d1, o1, c1⟩ := hashLoop_spec hL _ _ s hn1 hD
    obtain ⟨d2, o2, c2, m2⟩ := st16 hL s1 d1 (rec + 16)
    let s2 := s1.writeU64 (scr + 16) (rec + 16)
    have mx : s2.readBytes (rec + 16) 32 = s.readBytes (rec + 16) 32 :=
      SvmState.readBytes_eq_of_mem_eq _ _ _ _ (by omega) (fun x h1 h2 =>
        outR (Out_trans o1 o2) rec 80 (by omega) x (by omega) (by omega))
    have e3 := sha_two hL s2 d2 (rec + 16) m2
    let bs := Sha256.hash (cur scr s2 ++ s2.readBytes (rec + 16) 32)
    obtain ⟨o3, d3, c3, _⟩ := wb hL s2 bs (Sha256.hash_length _)
    have cb : bs = nextHash (cur scr s) (entryAt s rec) := by
      show Sha256.hash (cur scr s2 ++ s2.readBytes (rec + 16) 32) = _
      rw [c2, c1, mx, hn]
    have o13 := Out_trans (Out_trans o1 o2) o3
    refine ⟨s2.writeBytes (scr + 32) bs, ?_, d3 d2, o13, by rw [c3, cb]⟩
    rw [bind_step _ e1]
    simp only [storeU64]
    rw [bind_step _ (rfl : rawStoreU64 (scr + 16) (rec + 16) s1 = .ok () s2), bind_step _ e3]
    show eqLoop (scr + CUR) (rec + 48) 32 (s2.writeBytes (scr + 32) bs) = _
    rw [fin _ o13, c3, cb]

end

/-! ## All records -/

/-- `n` records from `rec`, decoded. -/
def entries (s : SvmState) (rec : UInt64) : Nat → List Entry
  | 0 => []
  | k + 1 => entryAt s rec :: entries s (rec + 80) k

/-- `n` records from `rec` do not wrap and lie outside the scratch block. -/
def Recs (scr rec : UInt64) (n : Nat) : Prop :=
  rec.toNat + 80 * n < 2 ^ 64 ∧ (rec.toNat + 80 * n ≤ scr.toNat ∨ scr.toNat + 64 ≤ rec.toNat)

theorem Recs_head {scr rec : UInt64} {n : Nat} (h : Recs scr rec (n + 1)) : Rec scr rec := by
  obtain ⟨h1, h2⟩ := h; exact ⟨by omega, by omega⟩

theorem Recs_tail {scr rec : UInt64} {n : Nat} (h : Recs scr rec (n + 1)) : Recs scr (rec + 80) n := by
  obtain ⟨h1, h2⟩ := h
  have e : (rec + 80).toNat = rec.toNat + 80 := tn (by show _ + 80 < _; omega)
  unfold Recs; rw [e]; exact ⟨by omega, by omega⟩

theorem entries_congr {scr : UInt64} {s s' : SvmState} (hO : Out scr s s') :
    ∀ (n : Nat) (rec : UInt64), Recs scr rec n → entries s' rec n = entries s rec n := by
  intro n; induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro rec h
    simp only [entries]
    rw [entryAt_congr hO (Recs_head h), ih _ (Recs_tail h)]

/-- What a run says: success exactly when the spec accepts (then the scratch block holds the
    last hash and nothing outside it changed), failure with `E_HASH` exactly when it rejects. -/
def Res (scr : UInt64) (h0 : List UInt8) (es : List Entry) (s : SvmState) : SvmStep Unit → Prop
  | .ok _ s' => verify h0 es = true ∧ cur scr s' = final h0 es ∧ Out scr s s'
  | .err c _ => verify h0 es = false ∧ c = E_HASH

section
variable {scr : UInt64} (hL : Lay scr)
include hL

theorem loop_spec : ∀ (n : Nat) (rec k : UInt64) (s : SvmState), k.toNat = n → Recs scr rec n →
    D scr s → Res scr (cur scr s) (entries s rec n) s (loop scr rec k s) := by
  intro n; induction n with
  | zero =>
    intro rec k s hk _ _
    have : k = 0 := UInt64.toNat_inj.mp (by simpa using hk)
    rw [loop, dif_pos this]
    exact ⟨rfl, rfl, Out_refl _ _⟩
  | succ n ih =>
    intro rec k s hk hR hD
    have hk0 : k ≠ 0 := fun h => by subst h; simp at hk
    obtain ⟨s1, e1, d1, o1, c1⟩ := stepEntry_spec hL rec (Recs_head hR) s hD
    have hih := ih (rec + 80) (k - 1) s1 (by rw [sub1 hk0]; omega) (Recs_tail hR) d1
    rw [entries_congr o1 n _ (Recs_tail hR), c1] at hih
    rw [loop, dif_neg hk0, bind_step _ e1]
    simp only [entries]
    by_cases hb : (nextHash (cur scr s) (entryAt s rec) == (entryAt s rec).hash) = true
    · rw [hb, bind_step _ (rfl : SolanaM.require true E_HASH s1 = .ok () s1)]
      revert hih
      cases loop scr (rec + 80) (k - 1) s1 with
      | ok _ s' =>
        intro ⟨v, c, o⟩
        exact ⟨by simp only [verify, hb, v, Bool.and_self], by simp only [final]; exact c, Out_trans o1 o⟩
      | err c _ =>
        intro ⟨v, hc⟩
        exact ⟨by simp only [verify, hb, v, Bool.and_false], hc⟩
    · have hf : (nextHash (cur scr s) (entryAt s rec) == (entryAt s rec).hash) = false := by simpa using hb
      rw [hf, bind_err _ (rfl : SolanaM.require false E_HASH s1 = .err E_HASH s1)]
      exact ⟨by simp only [verify, hf, Bool.false_and], rfl⟩

/-- The start hash does not wrap and lies outside the scratch block. -/
def Start (scr start : UInt64) : Prop :=
  start.toNat + 32 < 2 ^ 64 ∧ (start.toNat + 32 ≤ scr.toNat ∨ scr.toNat + 64 ≤ start.toNat)

theorem verifyCore_spec (start rec k : UInt64) (s : SvmState) (hS : Start scr start)
    (hR : Recs scr rec k.toNat) :
    Res scr (s.readBytes start 32) (entries s rec k.toNat) s (verifyCore scr start rec k s) := by
  have h8 := t8 hL; have h24 := t24 hL; have h32 := t32 hL; have hf := hL.fit
  have e8 : (8 : UInt64).toNat = 8 := rfl
  let s1 := s.writeU64 scr (scr + 32)
  let s2 := s1.writeU64 (scr + 8) 32
  let s3 := s2.writeU64 (scr + 24) 32
  have w : ∀ (t : SvmState) (a v : UInt64), scr.toNat ≤ a.toNat → a.toNat + 8 ≤ scr.toNat + 64 →
      Out scr t (t.writeU64 a v) := fun t a v ha hb x hx =>
    mem_writeU64_outside_span t a x v (by omega) (by
      unfold inSpan at hx ⊢; have : (64 : UInt64).toNat = 64 := rfl; omega)
  have o3 : Out scr s s3 :=
    Out_trans (Out_trans (w s scr _ (by omega) (by omega)) (w s1 (scr + 8) _ (by omega) (by omega)))
      (w s2 (scr + 24) _ (by omega) (by omega))
  have d3 : D scr s3 := by
    refine ⟨?_, ?_, readU64_writeU64_same' _ _ _⟩
    · show (s2.writeU64 (scr + 24) 32).readU64 scr = _
      rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by unfold spansDisjoint; omega)]
      show (s1.writeU64 (scr + 8) 32).readU64 scr = _
      rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by unfold spansDisjoint; omega)]
      exact readU64_writeU64_same' _ _ _
    · show (s2.writeU64 (scr + 24) 32).readU64 (scr + 8) = _
      rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by unfold spansDisjoint; omega)]
      exact readU64_writeU64_same' _ _ _
  obtain ⟨hs1, hs2⟩ := hS
  obtain ⟨s4, e4, c4, f4⟩ := copyLoop_spec 32 (scr + CUR) start 32 s3 rfl
    (by show (scr + 32).toNat + 32 < _; omega) (by omega) (by show _ ∨ _; rw [show (scr + CUR).toNat = scr.toNat + 32 from h32]; omega)
  have o4 : Out scr s3 s4 := fun x hx => f4 x (by
    unfold inSpan at hx; have : (64 : UInt64).toNat = 64 := rfl
    rw [show (scr + CUR).toNat = scr.toNat + 32 from h32]; omega)
  have d4 : D scr s4 := by
    have fr : ∀ a : UInt64, scr.toNat ≤ a.toNat → a.toNat + 8 ≤ scr.toNat + 32 → s4.readU64 a = s3.readU64 a :=
      fun a h1 h2 => readU64_eq_of_memEqRange (by omega) (fun x hx => f4 x (by
        unfold inSpan at hx; rw [show (scr + CUR).toNat = scr.toNat + 32 from h32]; omega))
    exact ⟨(fr scr (by omega) (by omega)).trans d3.1, (fr _ (by omega) (by omega)).trans d3.2.1,
      (fr _ (by omega) (by omega)).trans d3.2.2⟩
  have o34 := Out_trans o3 o4
  have cs : cur scr s4 = s.readBytes start 32 := by
    show s4.readBytes (scr + CUR) 32 = _
    rw [c4]
    exact SvmState.readBytes_eq_of_mem_eq _ _ _ _ (by omega) (fun x h1 h2 =>
      outR o3 start 32 (by omega) x h1 h2)
  have hl := loop_spec hL k.toNat rec k s4 rfl hR d4
  rw [cs, entries_congr o34 _ _ hR] at hl
  unfold verifyCore
  simp only [storeU64, u64_add_0]
  rw [bind_step _ (rfl : rawStoreU64 scr (scr + CUR) s = .ok () s1),
      bind_step _ (rfl : rawStoreU64 (scr + 8) 32 s1 = .ok () s2),
      bind_step _ (rfl : rawStoreU64 (scr + 24) 32 s2 = .ok () s3), bind_step _ e4]
  revert hl
  cases loop scr rec k s4 with
  | ok _ s' => intro ⟨v, c, o⟩; exact ⟨v, c, Out_trans o34 o⟩
  | err c _ => intro h; exact h

/-- **The core decides exactly the spec.** -/
theorem verifyCore_iff (start rec k : UInt64) (s : SvmState) (hS : Start scr start)
    (hR : Recs scr rec k.toNat) :
    (∃ s', verifyCore scr start rec k s = .ok () s') ↔
      verify (s.readBytes start 32) (entries s rec k.toNat) = true := by
  have h := verifyCore_spec hL start rec k s hS hR
  revert h
  cases verifyCore scr start rec k s with
  | ok _ s' => intro ⟨v, _, _⟩; exact ⟨fun _ => v, fun _ => ⟨s', rfl⟩⟩
  | err c _ =>
    intro ⟨v, _⟩
    constructor
    · intro ⟨_, h⟩; cases h
    · intro h; rw [v] at h; cases h

end

/-! ## The entrypoint -/

/-- The account and instruction-layout checks at the head of `entrypoint`. -/
def checks (input : Ptr) : SolanaM (UInt64 × UInt64 × UInt64 × UInt64) := do
  let (scrAcc, ix, progId) ← Input.parse1 input
  let writable ← AccountView.isWritable scrAcc
  SolanaM.require writable E_ACCOUNTS
  let owned ← pubkeyEq (AccountView.ownerPtr scrAcc) progId
  SolanaM.require owned E_ACCOUNTS
  let scrLen ← AccountView.dataLen scrAcc
  SolanaM.require (scrLen ≥ 64) E_ACCOUNTS
  SolanaM.require (ix.len ≥ 32 && (ix.len - 32) % REC == 0) E_IX
  return (AccountView.dataPtr scrAcc, ix.ptr, ix.ptr + 32, (ix.len - 32) / REC)

/-- `entrypoint` is `checks` followed by `verifyCore`. -/
theorem entrypoint_split (input : Ptr) :
    entrypoint input = (checks input >>= fun (scr, start, rec, k) => verifyCore scr start rec k) := by
  unfold entrypoint checks
  simp only [bind_assoc, pure_bind]

open Examples.Falcon512EndToEnd in
/-- The checks only read memory. -/
theorem RO_checks (input : Ptr) : RO (checks input) := by
  unfold checks
  refine RO_bind _ _ ?_ (fun x => ?_)
  · unfold Input.parse1; ro_tac
    all_goals first | exact RO_nextCursor _ | exact RO_skip _ _ _ (Nat.lt_succ_self _)
  · obtain ⟨a, b, c⟩ := x
    dsimp only
    ro_tac
    all_goals first | exact RO_pubkeyEq _ _ | (unfold AccountView.isWritable; ro_tac)

/-- **The on-chain PoH verifier decides exactly the spec.** Once the account and instruction
    checks pass (they only read memory), `entrypoint` succeeds if and only if
    `PohSpec.verify` accepts the start hash and the records of the instruction data, as read
    from the starting state. The hypotheses are about the loader's memory layout. -/
theorem entrypoint_iff (input : Ptr) (s : SvmState) (scr start rec k : UInt64)
    (hc : checks input s = .ok (scr, start, rec, k) s) (hL : Lay scr) (hS : Start scr start)
    (hR : Recs scr rec k.toNat) :
    (∃ s', entrypoint input s = .ok () s') ↔
      verify (s.readBytes start 32) (entries s rec k.toNat) = true := by
  rw [entrypoint_split, bind_step _ hc]
  exact verifyCore_iff hL start rec k s hS hR

/-- On success the scratch account holds the segment's last hash, and nothing outside the
    64-byte scratch block changed. -/
theorem entrypoint_final (input : Ptr) (s s' : SvmState) (scr start rec k : UInt64)
    (hc : checks input s = .ok (scr, start, rec, k) s) (hL : Lay scr) (hS : Start scr start)
    (hR : Recs scr rec k.toNat) (h : entrypoint input s = .ok () s') :
    s'.readBytes (scr + 32) 32 = final (s.readBytes start 32) (entries s rec k.toNat) ∧
      Out scr s s' := by
  rw [entrypoint_split, bind_step _ hc] at h
  have h' : verifyCore scr start rec k s = .ok () s' := h
  have r := verifyCore_spec hL start rec k s hS hR
  rw [h'] at r
  exact ⟨r.2.1, r.2.2⟩

/-- **Soundness without the checks hypothesis:** whenever `entrypoint` succeeds, the checks
    passed on the unchanged state, and (given the layout) the spec accepts. -/
theorem entrypoint_sound (input : Ptr) (s s' : SvmState) (h : entrypoint input s = .ok () s') :
    ∃ scr start rec k, checks input s = .ok (scr, start, rec, k) s ∧
      (Lay scr → Start scr start → Recs scr rec k.toNat →
        verify (s.readBytes start 32) (entries s rec k.toNat) = true) := by
  have h0 := h
  rw [entrypoint_split] at h
  obtain ⟨⟨scr, start, rec, k⟩, s0, e, _⟩ := Examples.Falcon512EndToEnd.bind_inv _ _ _ _ _ h
  have hs0 : s0 = s := RO_checks input s _ s0 e
  rw [hs0] at e
  exact ⟨scr, start, rec, k, e, fun hL hS hR => (entrypoint_iff input s scr start rec k e hL hS hR).mp ⟨s', h0⟩⟩

end Examples.PohVerifyProof

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "Examples.PohVerifyProof.")
