/-
  Examples.Falcon512ShakeRefine
  Refinement of the on-chain SHAKE256 absorb (byte-at-a-time) against the lane-wise
  `LeanSVM.Shake256.absorb`.

  - Pure half: `absorb_eq` shows `Shake256.absorb msg` equals the byte-level `absorbFold`
    (XOR each byte into its lane, permute after byte 135) followed by `finishPad`. The key
    facts are `leU64_xor` (little-endian packing of disjoint bytes is XOR) and
    `absorbStream_short` for the padded tail.
  - Machine half: `xorStateByte_spec` (one byte XOR in memory is one `byteXor` on `stOf`,
    via `readU64_leU64`), `absorbLoop_spec` (the loop follows `absorbFold` given the message
    in `BUF` and the round constants), and `absorbPhase_spec`, the entrypoint's absorb-and-pad
    tail, ending in `stOf = Shake256.absorb msg`.

  The squeeze loop (`sampleBlock`/`squeezeLoop`) against `hashToPointLoop` is in
  `Examples/Falcon512SqueezeRefine.lean`.
-/
import Examples.Falcon512KeccakRefine

set_option autoImplicit false
set_option linter.unusedSimpArgs false

open LeanSVM LeanSVM.Verify
open Examples.Falcon512Verify Examples.Falcon512Refine Examples.Falcon512KeccakRefine

namespace Examples.Falcon512ShakeRefine

abbrev KS := Keccak256.State

/-! ### Pure byte-level sponge -/

/-- XOR byte value `b` into byte `pos` (little-endian within lane `pos / 8`) of the rate. -/
def byteXor (st : KS) (pos b : Nat) : KS := Keccak256.xorRateLane st (pos / 8) (b * 256 ^ (pos % 8))

/-- Byte-at-a-time absorb, mirroring the machine `absorbLoop`: permute after byte 135. -/
def absorbFold : List UInt8 → Nat → KS → KS
  | [], _, st => st
  | b :: rest, pos, st =>
    if pos = 135 then absorbFold rest 0 (Keccak256.permute (byteXor st pos b.toNat))
    else absorbFold rest (pos + 1) (byteXor st pos b.toNat)

/-- SHAKE256 padding (`0x1F` at `pos`, `0x80` at byte 135) and the final permutation. -/
def finishPad (st : KS) (pos : Nat) : KS :=
  Keccak256.permute (byteXor (byteXor st pos 0x1f) 135 0x80)

theorem xorRateLane_xor (st : KS) (i w1 w2 : Nat) :
    Keccak256.xorRateLane (Keccak256.xorRateLane st i w1) i w2 =
      Keccak256.xorRateLane st i (w1 ^^^ w2) := by
  unfold Keccak256.xorRateLane
  split <;> simp only [Keccak256.forceNat_apply, Nat.xor_assoc]

theorem add_xor (a x n : Nat) (ha : a < 2 ^ n) : a + x * 2 ^ n = a ^^^ x * 2 ^ n := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_xor, Nat.add_comm, Nat.mul_comm, Nat.testBit_two_pow_mul_add _ ha,
    Nat.testBit_two_pow_mul]
  by_cases hi : i < n
  · simp [hi, Nat.not_le.mpr hi]
  · have h1 : a.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hi, h1, Nat.le_of_not_lt hi]

theorem add_xor' (a x m n : Nat) (hm : m = 2 ^ n) (ha : a < m) : a + x * m = a ^^^ x * m := by
  subst hm; exact add_xor a x n ha

theorem leU64_xor (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    Keccak256.leU64 b0 b1 b2 b3 b4 b5 b6 b7 =
      b0.toNat ^^^ b1.toNat * 256 ^^^ b2.toNat * 65536 ^^^ b3.toNat * 16777216 ^^^
        b4.toNat * 4294967296 ^^^ b5.toNat * 1099511627776 ^^^ b6.toNat * 281474976710656 ^^^
        b7.toNat * 72057594037927936 := by
  have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have h2 := b2.toNat_lt; have h3 := b3.toNat_lt
  have h4 := b4.toNat_lt; have h5 := b5.toNat_lt; have h6 := b6.toNat_lt
  unfold Keccak256.leU64
  rw [add_xor' _ _ 72057594037927936 56 rfl (by omega), add_xor' _ _ 281474976710656 48 rfl (by omega),
    add_xor' _ _ 1099511627776 40 rfl (by omega), add_xor' _ _ 4294967296 32 rfl (by omega),
    add_xor' _ _ 16777216 24 rfl (by omega), add_xor' _ _ 65536 16 rfl (by omega),
    add_xor' _ _ 256 8 rfl (by omega)]

theorem byteXor_lane (st : KS) (pos L k b : Nat) (hp : pos = 8 * L + k) (hk : k < 8) :
    byteXor st pos b = Keccak256.xorRateLane st L (b * 256 ^ k) := by
  unfold byteXor; rw [show pos / 8 = L by omega, show pos % 8 = k by omega]

theorem absorbFold_ne (b : UInt8) (rest : List UInt8) (pos : Nat) (st : KS) (h : pos ≠ 135) :
    absorbFold (b :: rest) pos st = absorbFold rest (pos + 1) (byteXor st pos b.toNat) := by
  simp [absorbFold, h]

theorem absorbFold_eq (b : UInt8) (rest : List UInt8) (st : KS) :
    absorbFold (b :: rest) 135 st = absorbFold rest 0 (Keccak256.permute (byteXor st 135 b.toNat)) := by
  simp [absorbFold]

/-- Eight byte-XORs into lane `L` are one lane-XOR of the little-endian word. -/
theorem absorbFold_chunk (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) (rest : List UInt8) (L : Nat) (st : KS)
    (hL : L ≤ 16) :
    absorbFold (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) (8 * L) st =
      if L = 16 then
        absorbFold rest 0 (Keccak256.permute
          (Keccak256.xorRateLane st L (Keccak256.leU64 b0 b1 b2 b3 b4 b5 b6 b7)))
      else absorbFold rest (8 * L + 8)
          (Keccak256.xorRateLane st L (Keccak256.leU64 b0 b1 b2 b3 b4 b5 b6 b7)) := by
  rw [absorbFold_ne _ _ _ _ (by omega), absorbFold_ne _ _ _ _ (by omega),
    absorbFold_ne _ _ _ _ (by omega), absorbFold_ne _ _ _ _ (by omega),
    absorbFold_ne _ _ _ _ (by omega), absorbFold_ne _ _ _ _ (by omega),
    absorbFold_ne _ _ _ _ (by omega)]
  rw [byteXor_lane _ (8 * L) L 0 _ (by omega) (by omega),
    byteXor_lane _ (8 * L + 1) L 1 _ (by omega) (by omega),
    byteXor_lane _ (8 * L + 1 + 1) L 2 _ (by omega) (by omega),
    byteXor_lane _ (8 * L + 1 + 1 + 1) L 3 _ (by omega) (by omega),
    byteXor_lane _ (8 * L + 1 + 1 + 1 + 1) L 4 _ (by omega) (by omega),
    byteXor_lane _ (8 * L + 1 + 1 + 1 + 1 + 1) L 5 _ (by omega) (by omega),
    byteXor_lane _ (8 * L + 1 + 1 + 1 + 1 + 1 + 1) L 6 _ (by omega) (by omega)]
  by_cases h16 : L = 16
  · subst h16
    simp only [↓reduceIte]
    rw [show 8 * 16 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = 135 from rfl, absorbFold_eq,
      byteXor_lane _ 135 16 7 _ rfl (by omega)]
    simp only [xorRateLane_xor, leU64_xor, Nat.reducePow, Nat.pow_zero, Nat.mul_one]
  · simp only [h16, ↓reduceIte]
    rw [absorbFold_ne _ _ _ _ (by omega),
      byteXor_lane _ (8 * L + 1 + 1 + 1 + 1 + 1 + 1 + 1) L 7 _ (by omega) (by omega),
      show 8 * L + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = 8 * L + 8 by omega]
    simp only [xorRateLane_xor, leU64_xor, Nat.reducePow, Nat.pow_zero, Nat.mul_one]

/-- The short branch of `absorbStream`, in `xorRateLane` form. -/
theorem absorbStream_short_eq (msg : List UInt8) (L : Nat) (st : KS) (h8 : msg.length < 8) :
    Shake256.absorbStream msg L st =
      Keccak256.permute (Keccak256.xorRateLane
        (Keccak256.xorRateLane st L (Shake256.padPartialLane msg)) 16 Keccak256.finalPadBit) := by
  match msg, h8 with
  | [], _ => rfl
  | [b0], _ => rfl
  | [b0, b1], _ => rfl
  | [b0, b1, b2], _ => rfl
  | [b0, b1, b2, b3], _ => rfl
  | [b0, b1, b2, b3, b4], _ => rfl
  | [b0, b1, b2, b3, b4, b5], _ => rfl
  | [b0, b1, b2, b3, b4, b5, b6], _ => rfl

theorem absorbStream_short (msg : List UInt8) (L : Nat) (st : KS) (hL : L ≤ 16) (h8 : msg.length < 8) :
    Shake256.absorbStream msg L st =
      finishPad (absorbFold msg (8 * L) st) ((8 * L + msg.length) % 136) := by
  rw [absorbStream_short_eq _ _ _ h8]
  match msg, h8 with
  | [], _ =>
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd]
    rw [absorbFold.eq_1]; unfold finishPad
    rw [Nat.mod_eq_of_lt (show 8 * L + 0 < 136 by omega),
      byteXor_lane _ (8 * L + 0) L 0 _ rfl (by omega), byteXor_lane _ 135 16 7 _ rfl (by omega)]
    simp only [Shake256.padPartialLane]
    simp only [xorRateLane_xor, Keccak256.finalPadBit, Nat.reducePow, Nat.pow_zero, Nat.mul_one,
      Nat.reduceMul]
  | [b0], _ =>
    have h0 := b0.toNat_lt
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd]
    rw [absorbFold_ne _ _ _ _ (by omega)]
    rw [byteXor_lane _ (8 * L) L 0 _ (by omega) (by omega)]
    rw [absorbFold.eq_1]; unfold finishPad
    rw [Nat.mod_eq_of_lt (show 8 * L + 1 < 136 by omega),
      byteXor_lane _ (8 * L + 1) L 1 _ rfl (by omega), byteXor_lane _ 135 16 7 _ rfl (by omega)]
    simp only [Shake256.padPartialLane]
    rw [add_xor' _ _ 256 8 rfl (by omega)]
    simp only [xorRateLane_xor, Keccak256.finalPadBit, Nat.reducePow, Nat.pow_zero, Nat.mul_one,
      Nat.reduceMul]
  | [b0, b1], _ =>
    have h0 := b0.toNat_lt
    have h1 := b1.toNat_lt
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd]
    rw [absorbFold_ne _ _ _ _ (by omega)]
    rw [absorbFold_ne _ _ _ _ (by omega)]
    rw [byteXor_lane _ (8 * L) L 0 _ (by omega) (by omega)]
    rw [byteXor_lane _ (8 * L + 1) L 1 _ (by omega) (by omega)]
    rw [absorbFold.eq_1]; unfold finishPad
    rw [Nat.mod_eq_of_lt (show 8 * L + 2 < 136 by omega),
      byteXor_lane _ (8 * L + 2) L 2 _ rfl (by omega), byteXor_lane _ 135 16 7 _ rfl (by omega)]
    simp only [Shake256.padPartialLane]
    rw [add_xor' _ _ 65536 16 rfl (by omega), add_xor' _ _ 256 8 rfl (by omega)]
    simp only [xorRateLane_xor, Keccak256.finalPadBit, Nat.reducePow, Nat.pow_zero, Nat.mul_one,
      Nat.reduceMul]
  | [b0, b1, b2], _ =>
    have h0 := b0.toNat_lt
    have h1 := b1.toNat_lt
    have h2 := b2.toNat_lt
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd]
    rw [absorbFold_ne _ _ _ _ (by omega)]
    rw [absorbFold_ne _ _ _ _ (by omega)]
    rw [absorbFold_ne _ _ _ _ (by omega)]
    rw [byteXor_lane _ (8 * L) L 0 _ (by omega) (by omega)]
    rw [byteXor_lane _ (8 * L + 1) L 1 _ (by omega) (by omega)]
    rw [byteXor_lane _ (8 * L + 1 + 1) L 2 _ (by omega) (by omega)]
    rw [absorbFold.eq_1]; unfold finishPad
    rw [Nat.mod_eq_of_lt (show 8 * L + 3 < 136 by omega),
      byteXor_lane _ (8 * L + 3) L 3 _ rfl (by omega), byteXor_lane _ 135 16 7 _ rfl (by omega)]
    simp only [Shake256.padPartialLane]
    rw [add_xor' _ _ 16777216 24 rfl (by omega), add_xor' _ _ 65536 16 rfl (by omega), add_xor' _ _ 256 8 rfl (by omega)]
    simp only [xorRateLane_xor, Keccak256.finalPadBit, Nat.reducePow, Nat.pow_zero, Nat.mul_one,
      Nat.reduceMul]
  | [b0, b1, b2, b3], _ =>
    have h0 := b0.toNat_lt
    have h1 := b1.toNat_lt
    have h2 := b2.toNat_lt
    have h3 := b3.toNat_lt
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd]
    rw [absorbFold_ne _ _ _ _ (by omega)]
    rw [absorbFold_ne _ _ _ _ (by omega)]
    rw [absorbFold_ne _ _ _ _ (by omega)]
    rw [absorbFold_ne _ _ _ _ (by omega)]
    rw [byteXor_lane _ (8 * L) L 0 _ (by omega) (by omega)]
    rw [byteXor_lane _ (8 * L + 1) L 1 _ (by omega) (by omega)]
    rw [byteXor_lane _ (8 * L + 1 + 1) L 2 _ (by omega) (by omega)]
    rw [byteXor_lane _ (8 * L + 1 + 1 + 1) L 3 _ (by omega) (by omega)]
    rw [absorbFold.eq_1]; unfold finishPad
    rw [Nat.mod_eq_of_lt (show 8 * L + 4 < 136 by omega),
      byteXor_lane _ (8 * L + 4) L 4 _ rfl (by omega), byteXor_lane _ 135 16 7 _ rfl (by omega)]
    simp only [Shake256.padPartialLane]
    rw [add_xor' _ _ 4294967296 32 rfl (by omega), add_xor' _ _ 16777216 24 rfl (by omega), add_xor' _ _ 65536 16 rfl (by omega), add_xor' _ _ 256 8 rfl (by omega)]
    simp only [xorRateLane_xor, Keccak256.finalPadBit, Nat.reducePow, Nat.pow_zero, Nat.mul_one,
      Nat.reduceMul]
  | [b0, b1, b2, b3, b4], _ =>
    have h0 := b0.toNat_lt
    have h1 := b1.toNat_lt
    have h2 := b2.toNat_lt
    have h3 := b3.toNat_lt
    have h4 := b4.toNat_lt
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd]
    rw [absorbFold_ne _ _ _ _ (by omega)]
    rw [absorbFold_ne _ _ _ _ (by omega)]
    rw [absorbFold_ne _ _ _ _ (by omega)]
    rw [absorbFold_ne _ _ _ _ (by omega)]
    rw [absorbFold_ne _ _ _ _ (by omega)]
    rw [byteXor_lane _ (8 * L) L 0 _ (by omega) (by omega)]
    rw [byteXor_lane _ (8 * L + 1) L 1 _ (by omega) (by omega)]
    rw [byteXor_lane _ (8 * L + 1 + 1) L 2 _ (by omega) (by omega)]
    rw [byteXor_lane _ (8 * L + 1 + 1 + 1) L 3 _ (by omega) (by omega)]
    rw [byteXor_lane _ (8 * L + 1 + 1 + 1 + 1) L 4 _ (by omega) (by omega)]
    rw [absorbFold.eq_1]; unfold finishPad
    rw [Nat.mod_eq_of_lt (show 8 * L + 5 < 136 by omega),
      byteXor_lane _ (8 * L + 5) L 5 _ rfl (by omega), byteXor_lane _ 135 16 7 _ rfl (by omega)]
    simp only [Shake256.padPartialLane]
    rw [add_xor' _ _ 1099511627776 40 rfl (by omega), add_xor' _ _ 4294967296 32 rfl (by omega), add_xor' _ _ 16777216 24 rfl (by omega), add_xor' _ _ 65536 16 rfl (by omega), add_xor' _ _ 256 8 rfl (by omega)]
    simp only [xorRateLane_xor, Keccak256.finalPadBit, Nat.reducePow, Nat.pow_zero, Nat.mul_one,
      Nat.reduceMul]
  | [b0, b1, b2, b3, b4, b5], _ =>
    have h0 := b0.toNat_lt
    have h1 := b1.toNat_lt
    have h2 := b2.toNat_lt
    have h3 := b3.toNat_lt
    have h4 := b4.toNat_lt
    have h5 := b5.toNat_lt
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd]
    rw [absorbFold_ne _ _ _ _ (by omega)]
    rw [absorbFold_ne _ _ _ _ (by omega)]
    rw [absorbFold_ne _ _ _ _ (by omega)]
    rw [absorbFold_ne _ _ _ _ (by omega)]
    rw [absorbFold_ne _ _ _ _ (by omega)]
    rw [absorbFold_ne _ _ _ _ (by omega)]
    rw [byteXor_lane _ (8 * L) L 0 _ (by omega) (by omega)]
    rw [byteXor_lane _ (8 * L + 1) L 1 _ (by omega) (by omega)]
    rw [byteXor_lane _ (8 * L + 1 + 1) L 2 _ (by omega) (by omega)]
    rw [byteXor_lane _ (8 * L + 1 + 1 + 1) L 3 _ (by omega) (by omega)]
    rw [byteXor_lane _ (8 * L + 1 + 1 + 1 + 1) L 4 _ (by omega) (by omega)]
    rw [byteXor_lane _ (8 * L + 1 + 1 + 1 + 1 + 1) L 5 _ (by omega) (by omega)]
    rw [absorbFold.eq_1]; unfold finishPad
    rw [Nat.mod_eq_of_lt (show 8 * L + 6 < 136 by omega),
      byteXor_lane _ (8 * L + 6) L 6 _ rfl (by omega), byteXor_lane _ 135 16 7 _ rfl (by omega)]
    simp only [Shake256.padPartialLane]
    rw [add_xor' _ _ 281474976710656 48 rfl (by omega), add_xor' _ _ 1099511627776 40 rfl (by omega), add_xor' _ _ 4294967296 32 rfl (by omega), add_xor' _ _ 16777216 24 rfl (by omega), add_xor' _ _ 65536 16 rfl (by omega), add_xor' _ _ 256 8 rfl (by omega)]
    simp only [xorRateLane_xor, Keccak256.finalPadBit, Nat.reducePow, Nat.pow_zero, Nat.mul_one,
      Nat.reduceMul]
  | [b0, b1, b2, b3, b4, b5, b6], _ =>
    have h0 := b0.toNat_lt
    have h1 := b1.toNat_lt
    have h2 := b2.toNat_lt
    have h3 := b3.toNat_lt
    have h4 := b4.toNat_lt
    have h5 := b5.toNat_lt
    have h6 := b6.toNat_lt
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd]
    rw [absorbFold_ne _ _ _ _ (by omega)]
    rw [absorbFold_ne _ _ _ _ (by omega)]
    rw [absorbFold_ne _ _ _ _ (by omega)]
    rw [absorbFold_ne _ _ _ _ (by omega)]
    rw [absorbFold_ne _ _ _ _ (by omega)]
    rw [absorbFold_ne _ _ _ _ (by omega)]
    rw [absorbFold_ne _ _ _ _ (by omega)]
    rw [byteXor_lane _ (8 * L) L 0 _ (by omega) (by omega)]
    rw [byteXor_lane _ (8 * L + 1) L 1 _ (by omega) (by omega)]
    rw [byteXor_lane _ (8 * L + 1 + 1) L 2 _ (by omega) (by omega)]
    rw [byteXor_lane _ (8 * L + 1 + 1 + 1) L 3 _ (by omega) (by omega)]
    rw [byteXor_lane _ (8 * L + 1 + 1 + 1 + 1) L 4 _ (by omega) (by omega)]
    rw [byteXor_lane _ (8 * L + 1 + 1 + 1 + 1 + 1) L 5 _ (by omega) (by omega)]
    rw [byteXor_lane _ (8 * L + 1 + 1 + 1 + 1 + 1 + 1) L 6 _ (by omega) (by omega)]
    rw [absorbFold.eq_1]; unfold finishPad
    rw [Nat.mod_eq_of_lt (show 8 * L + 7 < 136 by omega),
      byteXor_lane _ (8 * L + 7) L 7 _ rfl (by omega), byteXor_lane _ 135 16 7 _ rfl (by omega)]
    simp only [Shake256.padPartialLane]
    rw [add_xor' _ _ 72057594037927936 56 rfl (by omega), add_xor' _ _ 281474976710656 48 rfl (by omega), add_xor' _ _ 1099511627776 40 rfl (by omega), add_xor' _ _ 4294967296 32 rfl (by omega), add_xor' _ _ 16777216 24 rfl (by omega), add_xor' _ _ 65536 16 rfl (by omega), add_xor' _ _ 256 8 rfl (by omega)]
    simp only [xorRateLane_xor, Keccak256.finalPadBit, Nat.reducePow, Nat.pow_zero, Nat.mul_one,
      Nat.reduceMul]


/-- **Byte-level absorb = lane-level absorb.** Streaming from lane `L`, the spec's
    `absorbStream` equals byte-at-a-time absorption followed by SHAKE padding. -/
theorem absorbStream_eq (n : Nat) : ∀ (msg : List UInt8) (L : Nat) (st : KS),
    msg.length ≤ n → L ≤ 16 →
    Shake256.absorbStream msg L st =
      finishPad (absorbFold msg (8 * L) st) ((8 * L + msg.length) % 136) := by
  induction n with
  | zero =>
    intro msg L st hn hL
    exact absorbStream_short msg L st hL (by omega)
  | succ n ih =>
    intro msg L st hn hL
    match msg with
    | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
      simp only [List.length_cons] at hn
      rw [absorbFold_chunk _ _ _ _ _ _ _ _ _ _ _ hL]
      simp only [Shake256.absorbStream, Shake256.keccakF1600, Keccak256.forceState_apply]
      by_cases h16 : L = 16
      · subst h16
        simp only [show ((16 : Nat) == 16) = true from rfl, ↓reduceIte]
        rw [ih rest 0 _ (by omega) (by omega)]
        simp only [List.length_cons]
        congr 1; omega
      · have hb : (L == 16) = false := by simp [h16]
        simp only [hb, h16, ↓reduceIte, Bool.false_eq_true]
        rw [ih rest (L + 1) _ (by omega) (by omega), show 8 * (L + 1) = 8 * L + 8 by omega]
        simp only [List.length_cons]
        congr 1; omega
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
    | [_, _, _, _, _, _, _] =>
      exact absorbStream_short _ L st hL (by simp)

/-- **The spec's SHAKE256 absorb, byte by byte.** -/
theorem absorb_eq (msg : List UInt8) :
    Shake256.absorb msg = finishPad (absorbFold msg 0 Keccak256.initState) (msg.length % 136) := by
  unfold Shake256.absorb
  rw [absorbStream_eq msg.length msg 0 _ (Nat.le_refl _) (by omega)]
  simp


/-! ### One byte XOR into the machine state -/

theorem xor_mul_pow (a b n : Nat) : (a ^^^ b) * 2 ^ n = a * 2 ^ n ^^^ b * 2 ^ n := by
  rw [← Nat.shiftLeft_eq, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_eq, Nat.shiftLeft_xor_distrib]

theorem nxor_left_comm (a b c : Nat) : a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := by
  rw [← Nat.xor_assoc, Nat.xor_comm a b, Nat.xor_assoc]

theorem leU64_xor_byte (c0 c1 c2 c3 c4 c5 c6 c7 v : UInt8) (k : Nat) (hk : k < 8) :
    Keccak256.leU64 (if 0 = k then c0 ^^^ v else c0) (if 1 = k then c1 ^^^ v else c1)
      (if 2 = k then c2 ^^^ v else c2) (if 3 = k then c3 ^^^ v else c3)
      (if 4 = k then c4 ^^^ v else c4) (if 5 = k then c5 ^^^ v else c5)
      (if 6 = k then c6 ^^^ v else c6) (if 7 = k then c7 ^^^ v else c7) =
    Keccak256.leU64 c0 c1 c2 c3 c4 c5 c6 c7 ^^^ v.toNat * 256 ^ k := by
  have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [leU64_xor, UInt8.toNat_xor, ↓reduceIte, Nat.reduceEqDiff]
    first
    | (rw [show (256 : Nat) = 2 ^ 8 from rfl, show (65536 : Nat) = 2 ^ 16 from rfl,
        show (16777216 : Nat) = 2 ^ 24 from rfl, show (4294967296 : Nat) = 2 ^ 32 from rfl,
        show (1099511627776 : Nat) = 2 ^ 40 from rfl, show (281474976710656 : Nat) = 2 ^ 48 from rfl,
        show (72057594037927936 : Nat) = 2 ^ 56 from rfl]
       simp only [xor_mul_pow, Nat.pow_zero, Nat.mul_one, ← Nat.pow_mul, Nat.xor_assoc, Nat.xor_comm, nxor_left_comm])

theorem nat_or_shift (x y k : Nat) (hx : x < 2 ^ k) : x ||| y * 2 ^ k = x + y * 2 ^ k := by
  rw [Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hx, Nat.shiftLeft_eq, Nat.add_comm]
theorem or32 (x y k : UInt32) (hk : k.toNat < 32) (hx : x.toNat < 2 ^ k.toNat)
    (hy : y.toNat * 2 ^ k.toNat < 2 ^ 32) :
    (x ||| y <<< k).toNat = x.toNat + y.toNat * 2 ^ k.toNat := by
  rw [UInt32.toNat_or, UInt32.toNat_shiftLeft, Nat.mod_eq_of_lt hk, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt hy, nat_or_shift _ _ _ hx]

theorem or64 (x y k : UInt64) (hk : k.toNat < 64) (hx : x.toNat < 2 ^ k.toNat)
    (hy : y.toNat * 2 ^ k.toNat < 2 ^ 64) :
    (x ||| y <<< k).toNat = x.toNat + y.toNat * 2 ^ k.toNat := by
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt hk, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt hy, nat_or_shift _ _ _ hx]

theorem readU32_toNat (s : SvmState) (a : UInt64) :
    (s.readU32 a).toNat = (s.mem a).toNat + (s.mem (a + 1)).toNat * 256 +
      (s.mem (a + 2)).toNat * 65536 + (s.mem (a + 3)).toNat * 16777216 := by
  unfold SvmState.readU32
  simp only
  have h0 := (s.mem a).toNat_lt; have h1 := (s.mem (a + 1)).toNat_lt
  have h2 := (s.mem (a + 2)).toNat_lt; have h3 := (s.mem (a + 3)).toNat_lt
  generalize s.mem a = c0 at *; generalize s.mem (a + 1) = c1 at *
  generalize s.mem (a + 2) = c2 at *; generalize s.mem (a + 3) = c3 at *
  have e8 : (8 : UInt32).toNat = 8 := rfl
  have e16 : (16 : UInt32).toNat = 16 := rfl
  have e24 : (24 : UInt32).toNat = 24 := rfl
  have t0 : c0.toUInt32.toNat = c0.toNat := UInt8.toNat_toUInt32 c0
  have t1 : c1.toUInt32.toNat = c1.toNat := UInt8.toNat_toUInt32 c1
  have t2 : c2.toUInt32.toNat = c2.toNat := UInt8.toNat_toUInt32 c2
  have t3 : c3.toUInt32.toNat = c3.toNat := UInt8.toNat_toUInt32 c3
  have q1 : (c0.toUInt32 ||| c1.toUInt32 <<< 8).toNat = c0.toNat + c1.toNat * 256 := by
    rw [or32 _ _ _ (by rw [e8]; omega) (by rw [e8, t0]; omega) (by rw [e8, t1]; omega), t0, t1, e8]
  have q2 : (c0.toUInt32 ||| c1.toUInt32 <<< 8 ||| c2.toUInt32 <<< 16).toNat =
      c0.toNat + c1.toNat * 256 + c2.toNat * 65536 := by
    rw [or32 _ _ _ (by rw [e16]; omega) (by rw [e16, q1]; omega) (by rw [e16, t2]; omega), q1, t2, e16]
  rw [or32 _ _ _ (by rw [e24]; omega) (by rw [e24, q2]; omega) (by rw [e24, t3]; omega), q2, t3, e24]

theorem readU64_leU64 (s : SvmState) (a : UInt64) :
    (s.readU64 a).toNat = Keccak256.leU64 (s.mem a) (s.mem (a + 1)) (s.mem (a + 2)) (s.mem (a + 3))
      (s.mem (a + 4)) (s.mem (a + 5)) (s.mem (a + 6)) (s.mem (a + 7)) := by
  unfold SvmState.readU64 Keccak256.leU64
  simp only
  have lo := readU32_toNat s a
  have hi := readU32_toNat s (a + 4)
  simp only [UInt64.add_assoc, UInt64.reduceAdd] at hi
  have hl : (s.readU32 a).toNat < 2 ^ 32 := (s.readU32 a).toNat_lt
  have hh : (s.readU32 (a + 4)).toNat < 2 ^ 32 := (s.readU32 (a + 4)).toNat_lt
  have e32 : (32 : UInt64).toNat = 32 := rfl
  rw [or64 _ _ _ (by rw [e32]; omega) (by rw [e32, UInt32.toNat_toUInt64]; omega)
    (by rw [e32, UInt32.toNat_toUInt64]; omega), UInt32.toNat_toUInt64, UInt32.toNat_toUInt64, e32, lo, hi]
  omega

/-- Lane `i` of the Keccak state in memory, as a `Nat`. -/
def lane (s : SvmState) (scr : UInt64) (i : Nat) : Nat :=
  (s.readU64 (scr + (ST_OFF + UInt64.ofNat i * 8))).toNat

theorem byte_upd (s : SvmState) (A x : UInt64) (v : UInt8) (P : Prop) [Decidable P]
    (hP : x = A ↔ P) :
    (s.writeU8 A (s.mem A ^^^ v)).mem x = if P then s.mem x ^^^ v else s.mem x := by
  unfold SvmState.writeU8
  by_cases h : x = A
  · subst h; simp [hP.mp rfl]
  · have : ¬ P := fun p => h (hP.mpr p)
    simp [h, this]

theorem lane_base (scr : UInt64) (i : Nat) (hm : scr.toNat + 27904 ≤ 2 ^ 64) (hi : i < 25) :
    (scr + (ST_OFF + UInt64.ofNat i * 8)).toNat = scr.toNat + 20480 + 8 * i := by
  have h0 : ST_OFF.toNat = 20480 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat', h0, h8]
  have : i % 2 ^ 64 = i := Nat.mod_eq_of_lt (by omega)
  rw [this]; omega

theorem pos_addr (scr pos : UInt64) (hm : scr.toNat + 27904 ≤ 2 ^ 64) (hp : pos.toNat < 200) :
    (scr + (ST_OFF + pos)).toNat = scr.toNat + 20480 + pos.toNat := by
  have h0 : ST_OFF.toNat = 20480 := rfl
  rw [UInt64.toNat_add, UInt64.toNat_add, h0]
  rw [Nat.mod_eq_of_lt (show 20480 + pos.toNat < 2 ^ 64 by omega)]; omega

theorem off_addr (b j : UInt64) (n : Nat) (hb : b.toNat = n) (hj : j.toNat < 8) (hn : n + 8 ≤ 2 ^ 64) :
    (b + j).toNat = n + j.toNat := by
  rw [UInt64.toNat_add, hb]; exact Nat.mod_eq_of_lt (by omega)

/-- XOR-ing a byte into the state at `pos` XORs `v · 256^(pos % 8)` into lane `pos / 8`. -/
theorem lane_upd_same (s : SvmState) (scr pos : UInt64) (v : UInt8) (i : Nat)
    (hm : scr.toNat + 27904 ≤ 2 ^ 64) (hp : pos.toNat < 200) (hi : pos.toNat / 8 = i) :
    lane (s.writeU8 (scr + (ST_OFF + pos)) (s.mem (scr + (ST_OFF + pos)) ^^^ v)) scr i =
      lane s scr i ^^^ v.toNat * 256 ^ (pos.toNat % 8) := by
  have hi25 : i < 25 := by omega
  have hb := lane_base scr i hm hi25
  have ha := pos_addr scr pos hm hp
  unfold lane
  generalize scr + (ST_OFF + UInt64.ofNat i * 8) = Lb at hb ⊢
  generalize scr + (ST_OFF + pos) = A at ha ⊢
  rw [readU64_leU64, readU64_leU64]
  have cond : ∀ j : UInt64, j.toNat < 8 → (Lb + j = A ↔ j.toNat = pos.toNat % 8) := by
    intro j hj
    rw [← UInt64.toNat_inj, off_addr Lb j _ hb hj (by omega), ha]
    constructor <;> intro h <;> omega
  have c0 : Lb = A ↔ 0 = pos.toNat % 8 := by
    rw [← UInt64.toNat_inj, hb, ha]; constructor <;> intro h <;> omega
  rw [byte_upd s A Lb v _ c0,
    byte_upd s A (Lb + 1) v _ (cond 1 (by decide)), byte_upd s A (Lb + 2) v _ (cond 2 (by decide)),
    byte_upd s A (Lb + 3) v _ (cond 3 (by decide)), byte_upd s A (Lb + 4) v _ (cond 4 (by decide)),
    byte_upd s A (Lb + 5) v _ (cond 5 (by decide)), byte_upd s A (Lb + 6) v _ (cond 6 (by decide)),
    byte_upd s A (Lb + 7) v _ (cond 7 (by decide))]
  exact leU64_xor_byte _ _ _ _ _ _ _ _ v _ (by omega)

theorem lane_upd_other (s : SvmState) (scr pos : UInt64) (v : UInt8) (i : Nat)
    (hm : scr.toNat + 27904 ≤ 2 ^ 64) (hp : pos.toNat < 200) (hi25 : i < 25) (hi : pos.toNat / 8 ≠ i) :
    lane (s.writeU8 (scr + (ST_OFF + pos)) (s.mem (scr + (ST_OFF + pos)) ^^^ v)) scr i = lane s scr i := by
  have hb := lane_base scr i hm hi25
  have ha := pos_addr scr pos hm hp
  unfold lane
  congr 1
  apply readU64_eq_of_memEqRange (by rw [hb]; omega)
  intro y hy
  unfold inSpan at hy
  have h8 : (8 : UInt64).toNat = 8 := rfl
  rw [hb, h8] at hy
  apply mem_writeU8_ne
  intro h; rw [h, ha] at hy; omega

theorem stOf_lanes (s : SvmState) (scr : UInt64) :
    stOf s scr = ⟨lane s scr 0,
    lane s scr 1,
    lane s scr 2,
    lane s scr 3,
    lane s scr 4,
    lane s scr 5,
    lane s scr 6,
    lane s scr 7,
    lane s scr 8,
    lane s scr 9,
    lane s scr 10,
    lane s scr 11,
    lane s scr 12,
    lane s scr 13,
    lane s scr 14,
    lane s scr 15,
    lane s scr 16,
    lane s scr 17,
    lane s scr 18,
    lane s scr 19,
    lane s scr 20,
    lane s scr 21,
    lane s scr 22,
    lane s scr 23,
    lane s scr 24⟩ := rfl

/-- `xorStateByte` at `pos < 136` is one `byteXor` on the lanes and touches only the state block. -/
theorem xorStateByte_spec (scr pos v : UInt64) (s : SvmState) (hm : scr.toNat + 27904 ≤ 2 ^ 64)
    (hp : pos.toNat < 136) :
    Post (fun s' => stOf s' scr = byteXor (stOf s scr) pos.toNat v.toUInt8.toNat ∧
        ∀ x, ¬ inSpanNat (scr + ST_OFF) 456 x → s'.mem x = s.mem x)
      (xorStateByte scr pos v s) := by
  refine ⟨s.writeU8 (scr + (ST_OFF + pos)) (s.mem (scr + (ST_OFF + pos)) ^^^ v.toUInt8), rfl, ?_, ?_⟩
  · rw [stOf_lanes, stOf_lanes]
    unfold byteXor
    generalize hq : pos.toNat / 8 = q
    have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 ∨ q = 9 ∨ q = 10 ∨ q = 11 ∨ q = 12 ∨ q = 13 ∨ q = 14 ∨ q = 15 ∨ q = 16 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp (disch := omega) only [Keccak256.xorRateLane, Keccak256.forceNat_apply, lane_upd_same,
        lane_upd_other, and_self]
    · simp (disch := omega) only [Keccak256.xorRateLane, Keccak256.forceNat_apply, lane_upd_same,
        lane_upd_other, and_self]
    · simp (disch := omega) only [Keccak256.xorRateLane, Keccak256.forceNat_apply, lane_upd_same,
        lane_upd_other, and_self]
    · simp (disch := omega) only [Keccak256.xorRateLane, Keccak256.forceNat_apply, lane_upd_same,
        lane_upd_other, and_self]
    · simp (disch := omega) only [Keccak256.xorRateLane, Keccak256.forceNat_apply, lane_upd_same,
        lane_upd_other, and_self]
    · simp (disch := omega) only [Keccak256.xorRateLane, Keccak256.forceNat_apply, lane_upd_same,
        lane_upd_other, and_self]
    · simp (disch := omega) only [Keccak256.xorRateLane, Keccak256.forceNat_apply, lane_upd_same,
        lane_upd_other, and_self]
    · simp (disch := omega) only [Keccak256.xorRateLane, Keccak256.forceNat_apply, lane_upd_same,
        lane_upd_other, and_self]
    · simp (disch := omega) only [Keccak256.xorRateLane, Keccak256.forceNat_apply, lane_upd_same,
        lane_upd_other, and_self]
    · simp (disch := omega) only [Keccak256.xorRateLane, Keccak256.forceNat_apply, lane_upd_same,
        lane_upd_other, and_self]
    · simp (disch := omega) only [Keccak256.xorRateLane, Keccak256.forceNat_apply, lane_upd_same,
        lane_upd_other, and_self]
    · simp (disch := omega) only [Keccak256.xorRateLane, Keccak256.forceNat_apply, lane_upd_same,
        lane_upd_other, and_self]
    · simp (disch := omega) only [Keccak256.xorRateLane, Keccak256.forceNat_apply, lane_upd_same,
        lane_upd_other, and_self]
    · simp (disch := omega) only [Keccak256.xorRateLane, Keccak256.forceNat_apply, lane_upd_same,
        lane_upd_other, and_self]
    · simp (disch := omega) only [Keccak256.xorRateLane, Keccak256.forceNat_apply, lane_upd_same,
        lane_upd_other, and_self]
    · simp (disch := omega) only [Keccak256.xorRateLane, Keccak256.forceNat_apply, lane_upd_same,
        lane_upd_other, and_self]
    · simp (disch := omega) only [Keccak256.xorRateLane, Keccak256.forceNat_apply, lane_upd_same,
        lane_upd_other, and_self]
  · intro x hx
    apply mem_writeU8_ne
    intro h; apply hx; rw [h]
    unfold inSpanNat
    have ha := pos_addr scr pos hm (by omega)
    have e2 : (scr + ST_OFF).toNat = scr.toNat + 20480 := by
      have h0 : ST_OFF.toNat = 20480 := rfl
      rw [UInt64.toNat_add, h0]; exact Nat.mod_eq_of_lt (by omega)
    rw [ha, e2]; omega


/-! ### The machine absorb loop -/

/-- The message bytes sit at `BUF_OFF`. -/
def BufHeld (s : SvmState) (scr : UInt64) (msg : List UInt8) : Prop :=
  ∀ t, t < msg.length → s.mem (scr + (BUF_OFF + UInt64.ofNat t)) = msg[t]!

theorem buf_addr (scr : UInt64) (t : Nat) (hm : scr.toNat + 27904 ≤ 2 ^ 64) (ht : t < 6144) :
    (scr + (BUF_OFF + UInt64.ofNat t)).toNat = scr.toNat + 21760 + t := by
  have h0 : BUF_OFF.toNat = 21760 := rfl
  rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_ofNat', h0]
  have : t % 2 ^ 64 = t := Nat.mod_eq_of_lt (by omega)
  rw [this]; omega

theorem BufHeld_frame (s s' : SvmState) (scr : UInt64) (msg : List UInt8)
    (hm : scr.toNat + 27904 ≤ 2 ^ 64) (hlen : msg.length ≤ 6144)
    (hf : ∀ x, ¬ inSpanNat (scr + ST_OFF) 456 x → s'.mem x = s.mem x) (h : BufHeld s scr msg) :
    BufHeld s' scr msg := by
  intro t ht
  rw [← h t ht]
  apply hf
  unfold inSpanNat
  have e2 : (scr + ST_OFF).toNat = scr.toNat + 20480 := by
    have h0 : ST_OFF.toNat = 20480 := rfl
    rw [UInt64.toNat_add, h0]; exact Nat.mod_eq_of_lt (by omega)
  rw [buf_addr scr t hm (by omega), e2]; omega

theorem ld8_intro (P : SvmState → Prop) (scr off : UInt64) (f : UInt8 → SolanaM Unit)
    (s : SvmState) (h : ∀ x, x = s.mem (scr + off) → Post P (f x s)) :
    Post P ((loadU8 scr off >>= f) s) := h _ rfl

theorem absorbLoop_spec (scr len : UInt64) (msg : List UInt8) (hm : scr.toNat + 27904 ≤ 2 ^ 64)
    (hlen : msg.length = len.toNat) (hbuf : len.toNat ≤ 6144) :
    ∀ (n : Nat) (j : UInt64) (s : SvmState), j.toNat + n = len.toNat → BufHeld s scr msg →
      RCHeld s scr →
      Post (fun s' => stOf s' scr = absorbFold (msg.drop j.toNat) (j.toNat % 136) (stOf s scr) ∧
          ∀ x, ¬ inSpanNat (scr + ST_OFF) 456 x → s'.mem x = s.mem x)
        (absorbLoop scr len j s) := by
  intro n
  induction n with
  | zero =>
    intro j s hj _ _
    rw [absorbLoop.eq_1]
    have : ¬ j < len := by rw [UInt64.lt_iff_toNat_lt]; omega
    simp only [this, ↓reduceIte]
    refine ⟨s, rfl, ?_, fun _ _ => rfl⟩
    rw [List.drop_eq_nil_of_le (by omega)]; rfl
  | succ n ih =>
    intro j s hj hB hRC
    rw [absorbLoop.eq_1]
    have hlt : j < len := by rw [UInt64.lt_iff_toNat_lt]; omega
    simp only [hlt, ↓reduceIte]
    refine ld8_intro _ _ _ _ _ ?_
    intro b hb
    have hbm : b = msg[j.toNat]! := by
      rw [hb, ← hB j.toNat (by omega), UInt64.ofNat_toNat]
    have hpos : (j % 136).toNat = j.toNat % 136 := by
      rw [UInt64.toNat_mod]; rfl
    have hj1 : (j + 1).toNat = j.toNat + 1 := by
      rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by show j.toNat + 1 < 2 ^ 64; omega)
    have hd : msg.drop j.toNat = msg[j.toNat]! :: msg.drop (j.toNat + 1) := by
      have hlt' : j.toNat < msg.length := by omega
      rw [List.drop_eq_getElem_cons hlt', getElem!_pos msg j.toNat hlt']
    have hbb : b.toUInt64.toUInt8 = b := by simp
    refine post_bind _ _ _ _ _ (xorStateByte_spec scr (j % 136) b.toUInt64 s hm (by omega)) ?_
    rintro s1 ⟨hl1, hf1⟩
    rw [hpos, hbb] at hl1
    have hB1 := BufHeld_frame s s1 scr msg hm (by omega) hf1 hB
    have hR1 := RCHeld_frame s s1 scr hm hf1 hRC
    by_cases h135 : j.toNat % 136 = 135
    · have hq : (j % 136 == 135) = true := by
        rw [beq_iff_eq, ← UInt64.toNat_inj, hpos]; exact h135
      simp only [hq, ↓reduceIte]
      refine post_bind _ _ _ _ _ (permute_spec scr s1 hm hR1) ?_
      rintro s2 ⟨hl2, hf2⟩
      obtain ⟨s3, e3, hl3, hf3⟩ := ih (j + 1) s2 (by omega)
        (BufHeld_frame s1 s2 scr msg hm (by omega) hf2 hB1) (RCHeld_frame s1 s2 scr hm hf2 hR1)
      refine ⟨s3, e3, ?_, fun x hx => ((hf3 x hx).trans (hf2 x hx)).trans (hf1 x hx)⟩
      rw [hl3, hl2, hl1, hj1, hd, h135, show (j.toNat + 1) % 136 = 0 by omega, absorbFold_eq, hbm]
    · have hq : (j % 136 == 135) = false := by
        rw [beq_eq_false_iff_ne, ne_eq, ← UInt64.toNat_inj, hpos]; exact h135
      simp only [hq, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨s3, e3, hl3, hf3⟩ := ih (j + 1) s1 (by omega) hB1 hR1
      refine ⟨s3, e3, ?_, fun x hx => (hf3 x hx).trans (hf1 x hx)⟩
      rw [hl3, hl1, hj1, hd, absorbFold_ne _ _ _ _ h135, hbm,
        show (j.toNat + 1) % 136 = j.toNat % 136 + 1 by omega]

/-- The absorb tail of the entrypoint: stream `buf[0..total)`, pad, permute. -/
def absorbPhase (scr total : UInt64) : SolanaM Unit := do
  absorbLoop scr total 0
  xorStateByte scr (total % 136) 0x1F
  xorStateByte scr 135 0x80
  permute scr

/-- **Refinement of the on-chain SHAKE256 absorb.** Starting from a zero state, with the
    round-constant table and the message in `BUF`, `absorbPhase` succeeds and leaves
    `stOf` equal to the spec's `Shake256.absorb msg`; it writes only the state block. -/
theorem absorbPhase_spec (scr total : UInt64) (msg : List UInt8) (s : SvmState)
    (hm : scr.toNat + 27904 ≤ 2 ^ 64) (hlen : msg.length = total.toNat) (hbuf : total.toNat ≤ 6144)
    (h0 : stOf s scr = Keccak256.initState) (hB : BufHeld s scr msg) (hRC : RCHeld s scr) :
    Post (fun s' => stOf s' scr = Shake256.absorb msg ∧
        ∀ x, ¬ inSpanNat (scr + ST_OFF) 456 x → s'.mem x = s.mem x)
      (absorbPhase scr total s) := by
  unfold absorbPhase
  refine post_bind _ _ _ _ _ (absorbLoop_spec scr total msg hm hlen hbuf total.toNat 0 s
    (by simp) hB hRC) ?_
  rintro s1 ⟨hl1, hf1⟩
  have hpos : (total % 136).toNat = total.toNat % 136 := by rw [UInt64.toNat_mod]; rfl
  refine post_bind _ _ _ _ _ (xorStateByte_spec scr (total % 136) 0x1F s1 hm (by omega)) ?_
  rintro s2 ⟨hl2, hf2⟩
  refine post_bind _ _ _ _ _ (xorStateByte_spec scr 135 0x80 s2 hm (by decide)) ?_
  rintro s3 ⟨hl3, hf3⟩
  have hR3 := RCHeld_frame s2 s3 scr hm hf3 (RCHeld_frame s1 s2 scr hm hf2
    (RCHeld_frame s s1 scr hm hf1 hRC))
  obtain ⟨s4, e4, hl4, hf4⟩ := permute_spec scr s3 hm hR3
  refine ⟨s4, e4, ?_, fun x hx => (((hf4 x hx).trans (hf3 x hx)).trans (hf2 x hx)).trans (hf1 x hx)⟩
  rw [hl4, hl3, hl2, hl1, hpos, h0, absorb_eq, hlen]
  simp only [UInt64.toNat_zero, List.drop_zero, Nat.zero_mod, finishPad]
  rfl

end Examples.Falcon512ShakeRefine

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "Examples.Falcon512ShakeRefine.")
