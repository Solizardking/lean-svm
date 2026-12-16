/-
  Examples.Falcon512KeccakRefine
  Refinement of the on-chain Keccak-f[1600] against `LeanSVM.Keccak256`.

  - `keccakRound_spec`: one unrolled machine round succeeds, leaves the 25 lanes at `ST_OFF`
    (`stOf`) equal to `Keccak256.keccakRound` of the lanes before, and writes only the
    ST/B block. The proof steps the 100 loads/stores symbolically (`ld_intro`/`st_intro`),
    resolves every read through the write chain, then matches each lane's `UInt64`
    expression against the spec's `Nat` arithmetic (`rotl_toNat`, `xor_all1_not`).
  - `initKeccakTables_spec`: the table set-up installs the 24 round constants (`RCHeld`).
  - `permute_spec`: with `RCHeld`, the 24-round `permute` refines `Keccak256.permute`.

  The SHAKE256 absorb built on this is in `Examples/Falcon512ShakeRefine.lean`.
-/
import Examples.Falcon512SigRefine

set_option autoImplicit false

open LeanSVM LeanSVM.Verify
open Examples.Falcon512Verify Examples.Falcon512Refine

namespace Examples.Falcon512KeccakRefine

theorem xor_all1 (b : UInt64) : (b ^^^ 0xFFFFFFFFFFFFFFFF).toNat = 18446744073709551615 - b.toNat := by
  have : b ^^^ 0xFFFFFFFFFFFFFFFF = ~~~b := by
    apply UInt64.toBitVec_inj.mp
    simp only [UInt64.toBitVec_xor, UInt64.toBitVec_not]
    rw [show UInt64.toBitVec 18446744073709551615 = BitVec.allOnes 64 by rfl, BitVec.xor_allOnes]
  rw [this, UInt64.toNat_not]; rfl

theorem xor_all1_not (b : UInt64) : b ^^^ 0xFFFFFFFFFFFFFFFF = ~~~b := by
  apply UInt64.toBitVec_inj.mp
  simp only [UInt64.toBitVec_xor, UInt64.toBitVec_not]
  rw [show UInt64.toBitVec 18446744073709551615 = BitVec.allOnes 64 by rfl, BitVec.xor_allOnes]

theorem rotl_toNat (x a b : UInt64) (hab : a.toNat + b.toNat = 64) (ha : 0 < a.toNat) (hb : 0 < b.toNat) :
    ((x <<< a) ||| (x >>> b)).toNat = (x.toNat % 2 ^ b.toNat) * 2 ^ a.toNat + x.toNat / 2 ^ b.toNat := by
  have hx := x.toNat_lt
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight,
    Nat.mod_eq_of_lt (show a.toNat < 64 by omega), Nat.mod_eq_of_lt (show b.toNat < 64 by omega),
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have h64 : (2:Nat) ^ 64 = 2 ^ b.toNat * 2 ^ a.toNat := by rw [← Nat.pow_add]; congr 1; omega
  have e1 : x.toNat * 2 ^ a.toNat % 2 ^ 64 = (x.toNat % 2 ^ b.toNat) * 2 ^ a.toNat := by
    rw [h64, Nat.mul_mod_mul_right]
  rw [e1]
  have hlt : x.toNat / 2 ^ b.toNat < 2 ^ a.toNat := by
    apply Nat.div_lt_of_lt_mul; rw [← h64]; exact hx
  rw [← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hlt, Nat.shiftLeft_eq]

/-- Read-after-write at two scratch offsets at least a word apart. -/
theorem rd_wr_ne (s : SvmState) (scr c1 c2 v : UInt64) (hm : scr.toNat + 27904 ≤ 2 ^ 64)
    (h1 : c1.toNat + 8 ≤ 27904) (h2 : c2.toNat + 8 ≤ 27904)
    (hd : c1.toNat + 8 ≤ c2.toNat ∨ c2.toNat + 8 ≤ c1.toNat) :
    (s.writeU64 (scr + c1) v).readU64 (scr + c2) = s.readU64 (scr + c2) := by
  have e1 : (scr + c1).toNat = scr.toNat + c1.toNat := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  have e2 : (scr + c2).toNat = scr.toNat + c2.toNat := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  exact readU64_writeU64_disjoint_span s _ _ v (by rw [e1]; omega) (by rw [e2]; omega)
    (by unfold spansDisjoint; rw [e1, e2, h8]; omega)

/-- "The run succeeds and ends in a state satisfying `P`." -/
def Post (P : SvmState → Prop) (r : SvmStep Unit) : Prop := ∃ s', r = .ok () s' ∧ P s'

theorem ld_intro (P : SvmState → Prop) (scr off i : UInt64) (f : UInt64 → SolanaM Unit)
    (s : SvmState) (h : ∀ x, x = s.readU64 (scr + (off + i * 8)) → Post P (f x s)) :
    Post P ((ldw scr off i >>= f) s) := h _ rfl

theorem st_intro (P : SvmState → Prop) (scr off i v : UInt64) (f : Unit → SolanaM Unit)
    (s : SvmState) (h : ∀ s', s' = s.writeU64 (scr + (off + i * 8)) v → Post P (f () s')) :
    Post P ((stw scr off i v >>= f) s) := h _ rfl

theorem st_last (P : SvmState → Prop) (scr off i v : UInt64) (s : SvmState)
    (h : ∀ s', s' = s.writeU64 (scr + (off + i * 8)) v → P s') :
    Post P (stw scr off i v s) := ⟨_, rfl, h _ rfl⟩

/-- The 25 Keccak lanes held at `ST_OFF`, as the pure spec state (lane `x + 5y` is `a{x}{y}`). -/
def stOf (s : SvmState) (scr : UInt64) : Keccak256.State :=
  { a00 := (s.readU64 (scr + (ST_OFF + 0 * 8))).toNat, a10 := (s.readU64 (scr + (ST_OFF + 1 * 8))).toNat,
    a20 := (s.readU64 (scr + (ST_OFF + 2 * 8))).toNat, a30 := (s.readU64 (scr + (ST_OFF + 3 * 8))).toNat,
    a40 := (s.readU64 (scr + (ST_OFF + 4 * 8))).toNat, a01 := (s.readU64 (scr + (ST_OFF + 5 * 8))).toNat,
    a11 := (s.readU64 (scr + (ST_OFF + 6 * 8))).toNat, a21 := (s.readU64 (scr + (ST_OFF + 7 * 8))).toNat,
    a31 := (s.readU64 (scr + (ST_OFF + 8 * 8))).toNat, a41 := (s.readU64 (scr + (ST_OFF + 9 * 8))).toNat,
    a02 := (s.readU64 (scr + (ST_OFF + 10 * 8))).toNat, a12 := (s.readU64 (scr + (ST_OFF + 11 * 8))).toNat,
    a22 := (s.readU64 (scr + (ST_OFF + 12 * 8))).toNat, a32 := (s.readU64 (scr + (ST_OFF + 13 * 8))).toNat,
    a42 := (s.readU64 (scr + (ST_OFF + 14 * 8))).toNat, a03 := (s.readU64 (scr + (ST_OFF + 15 * 8))).toNat,
    a13 := (s.readU64 (scr + (ST_OFF + 16 * 8))).toNat, a23 := (s.readU64 (scr + (ST_OFF + 17 * 8))).toNat,
    a33 := (s.readU64 (scr + (ST_OFF + 18 * 8))).toNat, a43 := (s.readU64 (scr + (ST_OFF + 19 * 8))).toNat,
    a04 := (s.readU64 (scr + (ST_OFF + 20 * 8))).toNat, a14 := (s.readU64 (scr + (ST_OFF + 21 * 8))).toNat,
    a24 := (s.readU64 (scr + (ST_OFF + 22 * 8))).toNat, a34 := (s.readU64 (scr + (ST_OFF + 23 * 8))).toNat,
    a44 := (s.readU64 (scr + (ST_OFF + 24 * 8))).toNat }

theorem keccakRound_lanes (scr rc : UInt64) (s : SvmState) (hm : scr.toNat + 27904 ≤ 2 ^ 64) :
    Post (fun s' => stOf s' scr = Keccak256.keccakRound (stOf s scr) rc.toNat)
      (keccakRound scr rc s) := by
  generalize hP : (fun s' => stOf s' scr = Keccak256.keccakRound (stOf s scr) rc.toNat) = P
  unfold keccakRound
  refine ld_intro P _ _ _ _ _ ?_; intro a0 ha0
  refine ld_intro P _ _ _ _ _ ?_; intro a5 ha5
  refine ld_intro P _ _ _ _ _ ?_; intro a10 ha10
  refine ld_intro P _ _ _ _ _ ?_; intro a15 ha15
  refine ld_intro P _ _ _ _ _ ?_; intro a20 ha20
  refine ld_intro P _ _ _ _ _ ?_; intro a1 ha1
  refine ld_intro P _ _ _ _ _ ?_; intro a6 ha6
  refine ld_intro P _ _ _ _ _ ?_; intro a11 ha11
  refine ld_intro P _ _ _ _ _ ?_; intro a16 ha16
  refine ld_intro P _ _ _ _ _ ?_; intro a21 ha21
  refine ld_intro P _ _ _ _ _ ?_; intro a2 ha2
  refine ld_intro P _ _ _ _ _ ?_; intro a7 ha7
  refine ld_intro P _ _ _ _ _ ?_; intro a12 ha12
  refine ld_intro P _ _ _ _ _ ?_; intro a17 ha17
  refine ld_intro P _ _ _ _ _ ?_; intro a22 ha22
  refine ld_intro P _ _ _ _ _ ?_; intro a3 ha3
  refine ld_intro P _ _ _ _ _ ?_; intro a8 ha8
  refine ld_intro P _ _ _ _ _ ?_; intro a13 ha13
  refine ld_intro P _ _ _ _ _ ?_; intro a18 ha18
  refine ld_intro P _ _ _ _ _ ?_; intro a23 ha23
  refine ld_intro P _ _ _ _ _ ?_; intro a4 ha4
  refine ld_intro P _ _ _ _ _ ?_; intro a9 ha9
  refine ld_intro P _ _ _ _ _ ?_; intro a14 ha14
  refine ld_intro P _ _ _ _ _ ?_; intro a19 ha19
  refine ld_intro P _ _ _ _ _ ?_; intro a24 ha24
  try dsimp only
  refine st_intro P _ _ _ _ _ _ ?_; intro s1 hs1
  try dsimp only
  refine st_intro P _ _ _ _ _ _ ?_; intro s2 hs2
  try dsimp only
  refine st_intro P _ _ _ _ _ _ ?_; intro s3 hs3
  try dsimp only
  refine st_intro P _ _ _ _ _ _ ?_; intro s4 hs4
  try dsimp only
  refine st_intro P _ _ _ _ _ _ ?_; intro s5 hs5
  try dsimp only
  refine st_intro P _ _ _ _ _ _ ?_; intro s6 hs6
  try dsimp only
  refine st_intro P _ _ _ _ _ _ ?_; intro s7 hs7
  try dsimp only
  refine st_intro P _ _ _ _ _ _ ?_; intro s8 hs8
  try dsimp only
  refine st_intro P _ _ _ _ _ _ ?_; intro s9 hs9
  try dsimp only
  refine st_intro P _ _ _ _ _ _ ?_; intro s10 hs10
  try dsimp only
  refine st_intro P _ _ _ _ _ _ ?_; intro s11 hs11
  try dsimp only
  refine st_intro P _ _ _ _ _ _ ?_; intro s12 hs12
  try dsimp only
  refine st_intro P _ _ _ _ _ _ ?_; intro s13 hs13
  try dsimp only
  refine st_intro P _ _ _ _ _ _ ?_; intro s14 hs14
  try dsimp only
  refine st_intro P _ _ _ _ _ _ ?_; intro s15 hs15
  try dsimp only
  refine st_intro P _ _ _ _ _ _ ?_; intro s16 hs16
  try dsimp only
  refine st_intro P _ _ _ _ _ _ ?_; intro s17 hs17
  try dsimp only
  refine st_intro P _ _ _ _ _ _ ?_; intro s18 hs18
  try dsimp only
  refine st_intro P _ _ _ _ _ _ ?_; intro s19 hs19
  try dsimp only
  refine st_intro P _ _ _ _ _ _ ?_; intro s20 hs20
  try dsimp only
  refine st_intro P _ _ _ _ _ _ ?_; intro s21 hs21
  try dsimp only
  refine st_intro P _ _ _ _ _ _ ?_; intro s22 hs22
  try dsimp only
  refine st_intro P _ _ _ _ _ _ ?_; intro s23 hs23
  try dsimp only
  refine st_intro P _ _ _ _ _ _ ?_; intro s24 hs24
  try dsimp only
  refine st_intro P _ _ _ _ _ _ ?_; intro s25 hs25
  refine ld_intro P _ _ _ _ _ ?_; intro b0 hb0
  refine ld_intro P _ _ _ _ _ ?_; intro b1 hb1
  refine ld_intro P _ _ _ _ _ ?_; intro b2 hb2
  refine ld_intro P _ _ _ _ _ ?_; intro b3 hb3
  refine ld_intro P _ _ _ _ _ ?_; intro b4 hb4
  refine st_intro P _ _ _ _ _ _ ?_; intro s26 hs26
  refine st_intro P _ _ _ _ _ _ ?_; intro s27 hs27
  refine st_intro P _ _ _ _ _ _ ?_; intro s28 hs28
  refine st_intro P _ _ _ _ _ _ ?_; intro s29 hs29
  refine st_intro P _ _ _ _ _ _ ?_; intro s30 hs30
  refine ld_intro P _ _ _ _ _ ?_; intro b5 hb5
  refine ld_intro P _ _ _ _ _ ?_; intro b6 hb6
  refine ld_intro P _ _ _ _ _ ?_; intro b7 hb7
  refine ld_intro P _ _ _ _ _ ?_; intro b8 hb8
  refine ld_intro P _ _ _ _ _ ?_; intro b9 hb9
  refine st_intro P _ _ _ _ _ _ ?_; intro s31 hs31
  refine st_intro P _ _ _ _ _ _ ?_; intro s32 hs32
  refine st_intro P _ _ _ _ _ _ ?_; intro s33 hs33
  refine st_intro P _ _ _ _ _ _ ?_; intro s34 hs34
  refine st_intro P _ _ _ _ _ _ ?_; intro s35 hs35
  refine ld_intro P _ _ _ _ _ ?_; intro b10 hb10
  refine ld_intro P _ _ _ _ _ ?_; intro b11 hb11
  refine ld_intro P _ _ _ _ _ ?_; intro b12 hb12
  refine ld_intro P _ _ _ _ _ ?_; intro b13 hb13
  refine ld_intro P _ _ _ _ _ ?_; intro b14 hb14
  refine st_intro P _ _ _ _ _ _ ?_; intro s36 hs36
  refine st_intro P _ _ _ _ _ _ ?_; intro s37 hs37
  refine st_intro P _ _ _ _ _ _ ?_; intro s38 hs38
  refine st_intro P _ _ _ _ _ _ ?_; intro s39 hs39
  refine st_intro P _ _ _ _ _ _ ?_; intro s40 hs40
  refine ld_intro P _ _ _ _ _ ?_; intro b15 hb15
  refine ld_intro P _ _ _ _ _ ?_; intro b16 hb16
  refine ld_intro P _ _ _ _ _ ?_; intro b17 hb17
  refine ld_intro P _ _ _ _ _ ?_; intro b18 hb18
  refine ld_intro P _ _ _ _ _ ?_; intro b19 hb19
  refine st_intro P _ _ _ _ _ _ ?_; intro s41 hs41
  refine st_intro P _ _ _ _ _ _ ?_; intro s42 hs42
  refine st_intro P _ _ _ _ _ _ ?_; intro s43 hs43
  refine st_intro P _ _ _ _ _ _ ?_; intro s44 hs44
  refine st_intro P _ _ _ _ _ _ ?_; intro s45 hs45
  refine ld_intro P _ _ _ _ _ ?_; intro b20 hb20
  refine ld_intro P _ _ _ _ _ ?_; intro b21 hb21
  refine ld_intro P _ _ _ _ _ ?_; intro b22 hb22
  refine ld_intro P _ _ _ _ _ ?_; intro b23 hb23
  refine ld_intro P _ _ _ _ _ ?_; intro b24 hb24
  refine st_intro P _ _ _ _ _ _ ?_; intro s46 hs46
  refine st_intro P _ _ _ _ _ _ ?_; intro s47 hs47
  refine st_intro P _ _ _ _ _ _ ?_; intro s48 hs48
  refine st_intro P _ _ _ _ _ _ ?_; intro s49 hs49
  refine st_last P _ _ _ _ _ ?_; intro s50 hs50
  subst hP
  show stOf s50 scr = _
  subst hs50 hs49 hs48 hs47 hs46 hs45 hs44 hs43 hs42 hs41 hs40 hs39 hs38 hs37 hs36 hs35 hs34 hs33 hs32 hs31 hs30 hs29 hs28 hs27 hs26
  subst hs25 hs24 hs23 hs22 hs21 hs20 hs19 hs18 hs17 hs16 hs15 hs14 hs13 hs12 hs11 hs10 hs9 hs8 hs7 hs6 hs5 hs4 hs3 hs2 hs1
  simp only [stOf]
  simp (disch := first | assumption | decide) only [readU64_writeU64_same', rd_wr_ne] at *
  rw [← ha0, ← ha1, ← ha2, ← ha3, ← ha4, ← ha5, ← ha6, ← ha7, ← ha8, ← ha9, ← ha10, ← ha11,
    ← ha12, ← ha13, ← ha14, ← ha15, ← ha16, ← ha17, ← ha18, ← ha19, ← ha20, ← ha21, ← ha22,
    ← ha23, ← ha24]
  subst hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 hb13 hb14 hb15 hb16 hb17 hb18
    hb19 hb20 hb21 hb22 hb23 hb24
  clear ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 ha8 ha9 ha10 ha11 ha12 ha13 ha14 ha15 ha16 ha17 ha18
    ha19 ha20 ha21 ha22 ha23 ha24
  simp only [Keccak256.keccakRound, Keccak256.forceNat5_apply, Keccak256.chiRow_apply,
    Keccak256.forceNat_apply, Keccak256.State.mk.injEq]
  simp only [ALL1, xor_all1_not]
  simp (disch := decide) only [UInt64.toNat_xor, UInt64.toNat_and, UInt64.toNat_not, rotl_toNat,
    Keccak256.rotl64, Keccak256.mask64, UInt64.reduceToNat, Nat.reducePow, Nat.reduceSub, UInt64.size, and_self]

/-- A store inside the ST/B block `[ST_OFF, B_OFF + 200)` leaves bytes outside it alone. -/
theorem wr_out (s : SvmState) (scr c v x : UInt64) (hm : scr.toNat + 27904 ≤ 2 ^ 64)
    (hc : 20480 ≤ c.toNat ∧ c.toNat + 8 ≤ 20936) (hx : ¬ inSpanNat (scr + ST_OFF) 456 x) :
    (s.writeU64 (scr + c) v).mem x = s.mem x := by
  have e1 : (scr + c).toNat = scr.toNat + c.toNat := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  have e2 : (scr + ST_OFF).toNat = scr.toNat + 20480 := by
    have h0 : ST_OFF.toNat = 20480 := rfl
    rw [UInt64.toNat_add, h0]; exact Nat.mod_eq_of_lt (by omega)
  apply mem_writeU64_outside_span s _ x v (by rw [e1]; omega)
  unfold inSpan; unfold inSpanNat at hx; rw [e2] at hx; rw [e1]
  have h8 : (8 : UInt64).toNat = 8 := rfl
  rw [h8]; omega

/-- One machine round succeeds and writes only the ST/B block. -/
theorem keccakRound_frame (scr rc : UInt64) (s : SvmState) (hm : scr.toNat + 27904 ≤ 2 ^ 64) :
    Post (fun s' => ∀ x, ¬ inSpanNat (scr + ST_OFF) 456 x → s'.mem x = s.mem x)
      (keccakRound scr rc s) := by
  generalize hP : (fun s' : SvmState => ∀ x, ¬ inSpanNat (scr + ST_OFF) 456 x → s'.mem x = s.mem x) = P
  unfold keccakRound
  refine ld_intro P _ _ _ _ _ ?_; intro a0 ha0
  refine ld_intro P _ _ _ _ _ ?_; intro a5 ha5
  refine ld_intro P _ _ _ _ _ ?_; intro a10 ha10
  refine ld_intro P _ _ _ _ _ ?_; intro a15 ha15
  refine ld_intro P _ _ _ _ _ ?_; intro a20 ha20
  refine ld_intro P _ _ _ _ _ ?_; intro a1 ha1
  refine ld_intro P _ _ _ _ _ ?_; intro a6 ha6
  refine ld_intro P _ _ _ _ _ ?_; intro a11 ha11
  refine ld_intro P _ _ _ _ _ ?_; intro a16 ha16
  refine ld_intro P _ _ _ _ _ ?_; intro a21 ha21
  refine ld_intro P _ _ _ _ _ ?_; intro a2 ha2
  refine ld_intro P _ _ _ _ _ ?_; intro a7 ha7
  refine ld_intro P _ _ _ _ _ ?_; intro a12 ha12
  refine ld_intro P _ _ _ _ _ ?_; intro a17 ha17
  refine ld_intro P _ _ _ _ _ ?_; intro a22 ha22
  refine ld_intro P _ _ _ _ _ ?_; intro a3 ha3
  refine ld_intro P _ _ _ _ _ ?_; intro a8 ha8
  refine ld_intro P _ _ _ _ _ ?_; intro a13 ha13
  refine ld_intro P _ _ _ _ _ ?_; intro a18 ha18
  refine ld_intro P _ _ _ _ _ ?_; intro a23 ha23
  refine ld_intro P _ _ _ _ _ ?_; intro a4 ha4
  refine ld_intro P _ _ _ _ _ ?_; intro a9 ha9
  refine ld_intro P _ _ _ _ _ ?_; intro a14 ha14
  refine ld_intro P _ _ _ _ _ ?_; intro a19 ha19
  refine ld_intro P _ _ _ _ _ ?_; intro a24 ha24
  try dsimp only
  refine st_intro P _ _ _ _ _ _ ?_; intro s1 hs1
  try dsimp only
  refine st_intro P _ _ _ _ _ _ ?_; intro s2 hs2
  try dsimp only
  refine st_intro P _ _ _ _ _ _ ?_; intro s3 hs3
  try dsimp only
  refine st_intro P _ _ _ _ _ _ ?_; intro s4 hs4
  try dsimp only
  refine st_intro P _ _ _ _ _ _ ?_; intro s5 hs5
  try dsimp only
  refine st_intro P _ _ _ _ _ _ ?_; intro s6 hs6
  try dsimp only
  refine st_intro P _ _ _ _ _ _ ?_; intro s7 hs7
  try dsimp only
  refine st_intro P _ _ _ _ _ _ ?_; intro s8 hs8
  try dsimp only
  refine st_intro P _ _ _ _ _ _ ?_; intro s9 hs9
  try dsimp only
  refine st_intro P _ _ _ _ _ _ ?_; intro s10 hs10
  try dsimp only
  refine st_intro P _ _ _ _ _ _ ?_; intro s11 hs11
  try dsimp only
  refine st_intro P _ _ _ _ _ _ ?_; intro s12 hs12
  try dsimp only
  refine st_intro P _ _ _ _ _ _ ?_; intro s13 hs13
  try dsimp only
  refine st_intro P _ _ _ _ _ _ ?_; intro s14 hs14
  try dsimp only
  refine st_intro P _ _ _ _ _ _ ?_; intro s15 hs15
  try dsimp only
  refine st_intro P _ _ _ _ _ _ ?_; intro s16 hs16
  try dsimp only
  refine st_intro P _ _ _ _ _ _ ?_; intro s17 hs17
  try dsimp only
  refine st_intro P _ _ _ _ _ _ ?_; intro s18 hs18
  try dsimp only
  refine st_intro P _ _ _ _ _ _ ?_; intro s19 hs19
  try dsimp only
  refine st_intro P _ _ _ _ _ _ ?_; intro s20 hs20
  try dsimp only
  refine st_intro P _ _ _ _ _ _ ?_; intro s21 hs21
  try dsimp only
  refine st_intro P _ _ _ _ _ _ ?_; intro s22 hs22
  try dsimp only
  refine st_intro P _ _ _ _ _ _ ?_; intro s23 hs23
  try dsimp only
  refine st_intro P _ _ _ _ _ _ ?_; intro s24 hs24
  try dsimp only
  refine st_intro P _ _ _ _ _ _ ?_; intro s25 hs25
  refine ld_intro P _ _ _ _ _ ?_; intro b0 hb0
  refine ld_intro P _ _ _ _ _ ?_; intro b1 hb1
  refine ld_intro P _ _ _ _ _ ?_; intro b2 hb2
  refine ld_intro P _ _ _ _ _ ?_; intro b3 hb3
  refine ld_intro P _ _ _ _ _ ?_; intro b4 hb4
  refine st_intro P _ _ _ _ _ _ ?_; intro s26 hs26
  refine st_intro P _ _ _ _ _ _ ?_; intro s27 hs27
  refine st_intro P _ _ _ _ _ _ ?_; intro s28 hs28
  refine st_intro P _ _ _ _ _ _ ?_; intro s29 hs29
  refine st_intro P _ _ _ _ _ _ ?_; intro s30 hs30
  refine ld_intro P _ _ _ _ _ ?_; intro b5 hb5
  refine ld_intro P _ _ _ _ _ ?_; intro b6 hb6
  refine ld_intro P _ _ _ _ _ ?_; intro b7 hb7
  refine ld_intro P _ _ _ _ _ ?_; intro b8 hb8
  refine ld_intro P _ _ _ _ _ ?_; intro b9 hb9
  refine st_intro P _ _ _ _ _ _ ?_; intro s31 hs31
  refine st_intro P _ _ _ _ _ _ ?_; intro s32 hs32
  refine st_intro P _ _ _ _ _ _ ?_; intro s33 hs33
  refine st_intro P _ _ _ _ _ _ ?_; intro s34 hs34
  refine st_intro P _ _ _ _ _ _ ?_; intro s35 hs35
  refine ld_intro P _ _ _ _ _ ?_; intro b10 hb10
  refine ld_intro P _ _ _ _ _ ?_; intro b11 hb11
  refine ld_intro P _ _ _ _ _ ?_; intro b12 hb12
  refine ld_intro P _ _ _ _ _ ?_; intro b13 hb13
  refine ld_intro P _ _ _ _ _ ?_; intro b14 hb14
  refine st_intro P _ _ _ _ _ _ ?_; intro s36 hs36
  refine st_intro P _ _ _ _ _ _ ?_; intro s37 hs37
  refine st_intro P _ _ _ _ _ _ ?_; intro s38 hs38
  refine st_intro P _ _ _ _ _ _ ?_; intro s39 hs39
  refine st_intro P _ _ _ _ _ _ ?_; intro s40 hs40
  refine ld_intro P _ _ _ _ _ ?_; intro b15 hb15
  refine ld_intro P _ _ _ _ _ ?_; intro b16 hb16
  refine ld_intro P _ _ _ _ _ ?_; intro b17 hb17
  refine ld_intro P _ _ _ _ _ ?_; intro b18 hb18
  refine ld_intro P _ _ _ _ _ ?_; intro b19 hb19
  refine st_intro P _ _ _ _ _ _ ?_; intro s41 hs41
  refine st_intro P _ _ _ _ _ _ ?_; intro s42 hs42
  refine st_intro P _ _ _ _ _ _ ?_; intro s43 hs43
  refine st_intro P _ _ _ _ _ _ ?_; intro s44 hs44
  refine st_intro P _ _ _ _ _ _ ?_; intro s45 hs45
  refine ld_intro P _ _ _ _ _ ?_; intro b20 hb20
  refine ld_intro P _ _ _ _ _ ?_; intro b21 hb21
  refine ld_intro P _ _ _ _ _ ?_; intro b22 hb22
  refine ld_intro P _ _ _ _ _ ?_; intro b23 hb23
  refine ld_intro P _ _ _ _ _ ?_; intro b24 hb24
  refine st_intro P _ _ _ _ _ _ ?_; intro s46 hs46
  refine st_intro P _ _ _ _ _ _ ?_; intro s47 hs47
  refine st_intro P _ _ _ _ _ _ ?_; intro s48 hs48
  refine st_intro P _ _ _ _ _ _ ?_; intro s49 hs49
  refine st_last P _ _ _ _ _ ?_; intro s50 hs50
  subst hP
  intro x hx
  subst hs50 hs49 hs48 hs47 hs46 hs45 hs44 hs43 hs42 hs41 hs40 hs39 hs38 hs37 hs36 hs35 hs34 hs33 hs32 hs31 hs30 hs29 hs28 hs27 hs26
  subst hs25 hs24 hs23 hs22 hs21 hs20 hs19 hs18 hs17 hs16 hs15 hs14 hs13 hs12 hs11 hs10 hs9 hs8 hs7 hs6 hs5 hs4 hs3 hs2 hs1
  simp (disch := first | assumption | decide) only [wr_out]

/-! ### All 24 rounds -/

theorem post_and {P Q : SvmState → Prop} {r : SvmStep Unit} (h1 : Post P r) (h2 : Post Q r) :
    Post (fun s => P s ∧ Q s) r := by
  obtain ⟨s1, e1, p1⟩ := h1; obtain ⟨s2, e2, p2⟩ := h2
  rw [e1] at e2; cases e2; exact ⟨s1, e1, p1, p2⟩

theorem post_bind (Q P : SvmState → Prop) (m : SolanaM Unit) (f : Unit → SolanaM Unit)
    (s : SvmState) (hm : Post Q (m s)) (hf : ∀ s', Q s' → Post P (f () s')) :
    Post P ((m >>= f) s) := by
  obtain ⟨s1, h1, hq⟩ := hm
  show Post P (SolanaM.bind m f s)
  simp only [SolanaM.bind, h1]; exact hf s1 hq

/-- Lanes and frame of one round, together. -/
theorem keccakRound_spec (scr rc : UInt64) (s : SvmState) (hm : scr.toNat + 27904 ≤ 2 ^ 64) :
    Post (fun s' => stOf s' scr = Keccak256.keccakRound (stOf s scr) rc.toNat ∧
        ∀ x, ¬ inSpanNat (scr + ST_OFF) 456 x → s'.mem x = s.mem x)
      (keccakRound scr rc s) :=
  post_and (keccakRound_lanes scr rc s hm) (keccakRound_frame scr rc s hm)

theorem rc_addr (scr : UInt64) (i : Nat) (hm : scr.toNat + 27904 ≤ 2 ^ 64) (hi : i < 24) :
    (scr + (RC_OFF + UInt64.ofNat i * 8)).toNat = scr.toNat + (21056 + i * 8) := by
  have h0 : RC_OFF.toNat = 21056 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat', h0, h8]
  have : i % 2 ^ 64 = i := Nat.mod_eq_of_lt (by omega)
  rw [this]; omega

/-- The round-constant table as the machine holds it. -/
def RCHeld (s : SvmState) (scr : UInt64) : Prop :=
  ∀ i, i < 24 → (s.readU64 (scr + (RC_OFF + UInt64.ofNat i * 8))).toNat = Keccak256.RC[i]!

theorem RCHeld_frame (s s' : SvmState) (scr : UInt64) (hm : scr.toNat + 27904 ≤ 2 ^ 64)
    (hf : ∀ x, ¬ inSpanNat (scr + ST_OFF) 456 x → s'.mem x = s.mem x) (h : RCHeld s scr) :
    RCHeld s' scr := by
  intro i hi
  rw [← h i hi]
  have ha := rc_addr scr i hm hi
  have e2 : (scr + ST_OFF).toNat = scr.toNat + 20480 := by
    have h0 : ST_OFF.toNat = 20480 := rfl
    rw [UInt64.toNat_add, h0]; exact Nat.mod_eq_of_lt (by omega)
  rw [readU64_eq_of_memEqRange (s2 := s) (by rw [ha]; omega)]
  intro y hy
  apply hf
  unfold inSpan at hy; unfold inSpanNat
  have h8 : (8 : UInt64).toNat = 8 := rfl
  rw [ha, h8] at hy; rw [e2]; omega

theorem RC_length : Keccak256.RC.length = 24 := rfl

theorem keccakRounds_spec (scr : UInt64) (hm : scr.toNat + 27904 ≤ 2 ^ 64) :
    ∀ (n : Nat) (r : UInt64) (s : SvmState), r.toNat + n = 24 → RCHeld s scr →
      Post (fun s' => stOf s' scr = Keccak256.runRounds (Keccak256.RC.drop r.toNat) (stOf s scr) ∧
          ∀ x, ¬ inSpanNat (scr + ST_OFF) 456 x → s'.mem x = s.mem x)
        (keccakRounds scr r s) := by
  intro n
  induction n with
  | zero =>
    intro r s hr _
    rw [keccakRounds.eq_1]
    have : ¬ r < 24 := by rw [UInt64.lt_iff_toNat_lt]; show ¬ r.toNat < 24; omega
    simp only [this, ite_false]
    refine ⟨s, rfl, ?_, fun _ _ => rfl⟩
    rw [List.drop_eq_nil_of_le (by rw [RC_length]; omega)]; rfl
  | succ n ih =>
    intro r s hr hRC
    rw [keccakRounds.eq_1]
    have hlt : r < 24 := by rw [UInt64.lt_iff_toNat_lt]; show r.toNat < 24; omega
    simp only [hlt, ite_true]
    refine ld_intro _ _ _ _ _ _ ?_
    intro rc hrc
    refine post_bind _ _ _ _ _ (keccakRound_spec scr rc s hm) ?_
    rintro s1 ⟨hl1, hf1⟩
    have hr1 : (r + 1).toNat = r.toNat + 1 := by
      rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by show r.toNat + 1 < 2 ^ 64; omega)
    obtain ⟨s2, e2, hl2, hf2⟩ := ih (r + 1) s1 (by omega) (RCHeld_frame s s1 scr hm hf1 hRC)
    refine ⟨s2, e2, ?_, fun x hx => (hf2 x hx).trans (hf1 x hx)⟩
    have hrcv : rc.toNat = Keccak256.RC[r.toNat]! := by
      have := hRC r.toNat (by omega)
      rw [UInt64.ofNat_toNat] at this; rw [hrc]; exact this
    have hd : Keccak256.RC.drop r.toNat =
        Keccak256.RC[r.toNat]! :: Keccak256.RC.drop (r.toNat + 1) := by
      have hlt' : r.toNat < Keccak256.RC.length := by rw [RC_length]; omega
      rw [List.drop_eq_getElem_cons hlt', getElem!_pos Keccak256.RC r.toNat hlt']
    rw [hl2, hl1, hr1, hd, hrcv]
    simp only [Keccak256.runRounds, Keccak256.forceState_apply]

/-- **Refinement of the machine permutation**: with the round-constant table in place,
    `permute` succeeds, leaves `stOf` equal to the pure `Keccak256.permute`, and writes
    nothing outside the ST/B block. -/
theorem permute_spec (scr : UInt64) (s : SvmState) (hm : scr.toNat + 27904 ≤ 2 ^ 64)
    (hRC : RCHeld s scr) :
    Post (fun s' => stOf s' scr = Keccak256.permute (stOf s scr) ∧
        ∀ x, ¬ inSpanNat (scr + ST_OFF) 456 x → s'.mem x = s.mem x)
      (permute scr s) := by
  unfold permute
  exact keccakRounds_spec scr hm 24 0 s rfl hRC

/-! ### Round-constant table -/

/-- A store inside the RC table `[RC_OFF, RC_OFF + 192)` leaves bytes outside it alone. -/
theorem wr_out_rc (s : SvmState) (scr c v x : UInt64) (hm : scr.toNat + 27904 ≤ 2 ^ 64)
    (hc : 21056 ≤ c.toNat ∧ c.toNat + 8 ≤ 21248) (hx : ¬ inSpanNat (scr + RC_OFF) 192 x) :
    (s.writeU64 (scr + c) v).mem x = s.mem x := by
  have e1 : (scr + c).toNat = scr.toNat + c.toNat := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  have e2 : (scr + RC_OFF).toNat = scr.toNat + 21056 := by
    have h0 : RC_OFF.toNat = 21056 := rfl
    rw [UInt64.toNat_add, h0]; exact Nat.mod_eq_of_lt (by omega)
  apply mem_writeU64_outside_span s _ x v (by rw [e1]; omega)
  unfold inSpan; unfold inSpanNat at hx; rw [e2] at hx; rw [e1]
  have h8 : (8 : UInt64).toNat = 8 := rfl
  rw [h8]; omega

/-- `initKeccakTables` succeeds, installs the 24 round constants, and writes nothing else. -/
theorem initKeccakTables_spec (scr : UInt64) (s : SvmState) (hm : scr.toNat + 27904 ≤ 2 ^ 64) :
    Post (fun s' => RCHeld s' scr ∧ ∀ x, ¬ inSpanNat (scr + RC_OFF) 192 x → s'.mem x = s.mem x)
      (initKeccakTables scr s) := by
  generalize hP : (fun s' : SvmState => RCHeld s' scr ∧
    ∀ x, ¬ inSpanNat (scr + RC_OFF) 192 x → s'.mem x = s.mem x) = P
  unfold initKeccakTables
  refine st_intro _ _ _ _ _ _ _ ?_; intro t1 ht1
  refine st_intro _ _ _ _ _ _ _ ?_; intro t2 ht2
  refine st_intro _ _ _ _ _ _ _ ?_; intro t3 ht3
  refine st_intro _ _ _ _ _ _ _ ?_; intro t4 ht4
  refine st_intro _ _ _ _ _ _ _ ?_; intro t5 ht5
  refine st_intro _ _ _ _ _ _ _ ?_; intro t6 ht6
  refine st_intro _ _ _ _ _ _ _ ?_; intro t7 ht7
  refine st_intro _ _ _ _ _ _ _ ?_; intro t8 ht8
  refine st_intro _ _ _ _ _ _ _ ?_; intro t9 ht9
  refine st_intro _ _ _ _ _ _ _ ?_; intro t10 ht10
  refine st_intro _ _ _ _ _ _ _ ?_; intro t11 ht11
  refine st_intro _ _ _ _ _ _ _ ?_; intro t12 ht12
  refine st_intro _ _ _ _ _ _ _ ?_; intro t13 ht13
  refine st_intro _ _ _ _ _ _ _ ?_; intro t14 ht14
  refine st_intro _ _ _ _ _ _ _ ?_; intro t15 ht15
  refine st_intro _ _ _ _ _ _ _ ?_; intro t16 ht16
  refine st_intro _ _ _ _ _ _ _ ?_; intro t17 ht17
  refine st_intro _ _ _ _ _ _ _ ?_; intro t18 ht18
  refine st_intro _ _ _ _ _ _ _ ?_; intro t19 ht19
  refine st_intro _ _ _ _ _ _ _ ?_; intro t20 ht20
  refine st_intro _ _ _ _ _ _ _ ?_; intro t21 ht21
  refine st_intro _ _ _ _ _ _ _ ?_; intro t22 ht22
  refine st_intro _ _ _ _ _ _ _ ?_; intro t23 ht23
  refine st_last _ _ _ _ _ _ ?_; intro t24 ht24
  subst hP
  subst ht24 ht23 ht22 ht21 ht20 ht19 ht18 ht17 ht16 ht15 ht14 ht13 ht12 ht11 ht10 ht9 ht8 ht7 ht6 ht5 ht4 ht3 ht2 ht1
  refine ⟨?_, fun x hx => ?_⟩
  · intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp (disch := first | assumption | decide) only [UInt64.reduceOfNat, readU64_writeU64_same',
        rd_wr_ne]
      rfl
  · simp (disch := first | assumption | decide) only [wr_out_rc]

end Examples.Falcon512KeccakRefine

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "Examples.Falcon512KeccakRefine.")
