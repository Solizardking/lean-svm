/-
  LeanSVM.Shake256
  Pure, zero-dependency SHAKE256 (FIPS 202 XOF) built on the `Keccak-f[1600]`
  permutation of `LeanSVM.Keccak256`.

  Differences from `LeanSVM.Keccak256.hash` (Original Keccak-256):
  - capacity `c = 512` bits, rate `r = 1088` bits (`136` bytes, `17` lanes) — same rate;
  - FIPS 202 XOF domain separation: suffix byte `0x1F` (not `0x01`), final byte `|= 0x80`
    (collapsing to `0x9F` when `msg.length % 136 = 135`);
  - arbitrary-length output: the rate part (all 17 lanes) is squeezed, then the state is
    permuted again for every further block.

  Used by `LeanSVM.Falcon512` (Falcon `HashToPoint`).
-/
import LeanSVM.Keccak256

namespace LeanSVM.Shake256

open LeanSVM.Keccak256

/-- SHAKE256 rate in bytes (`1088` bits). Equal to `Keccak256.rate`. -/
def rate : Nat := 136

/-- Little-endian lane holding `0..7` trailing message bytes followed by the FIPS 202
    XOF suffix byte `0x1F`. -/
def padPartialLane (bs : List UInt8) : Nat :=
  bs.foldr (fun b acc => acc * 256 + b.toNat) 0 + 0x1F * 256 ^ bs.length

/-- Streaming SHAKE256 absorb: 8 bytes per rate lane, permute after lane 16; the final
    `< 8` bytes get the `0x1F` suffix and byte 135 gets the closing `0x80` bit. -/
def absorb : List UInt8 → Nat → State → State
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest, laneIdx, st =>
    let st1 := xorRateLane st laneIdx (leU64 b0 b1 b2 b3 b4 b5 b6 b7)
    if laneIdx == 16 then absorb rest 0 (permute st1) else absorb rest (laneIdx + 1) st1
  | remBytes, laneIdx, st =>
    let st1 := xorRateLane st laneIdx (padPartialLane remBytes)
    permute { st1 with a13 := st1.a13 ^^^ finalPadBit }

/-- The 17 rate lanes `A[0..16]` in absorption order. -/
def rateLanes (st : State) : List Nat :=
  [st.a00, st.a10, st.a20, st.a30, st.a40,
   st.a01, st.a11, st.a21, st.a31, st.a41,
   st.a02, st.a12, st.a22, st.a32, st.a42,
   st.a03, st.a13]

/-- The 136 output bytes of one squeeze block (little-endian lanes). -/
def rateBytes (st : State) : List UInt8 :=
  (rateLanes st).flatMap u64ToLeBytes

/-- Squeeze `blocks` full blocks, permuting between blocks. -/
def squeezeBlocks (st : State) : Nat → List UInt8
  | 0 => []
  | k + 1 => rateBytes st ++ squeezeBlocks (permute st) k

/-- State after absorbing `msg` (ready to squeeze the first block). -/
def absorbAll (msg : List UInt8) : State :=
  absorb msg 0 initState

/-- `SHAKE256(msg, outLen)`: the first `outLen` bytes of the XOF output. -/
def shake256 (msg : List UInt8) (outLen : Nat) : List UInt8 :=
  (squeezeBlocks (absorbAll msg) (outLen / rate + 1)).take outLen

theorem rateBytes_length (st : State) : (rateBytes st).length = 136 := by
  simp [rateBytes, rateLanes, u64ToLeBytes]

theorem squeezeBlocks_length (st : State) (k : Nat) :
    (squeezeBlocks st k).length = 136 * k := by
  induction k generalizing st with
  | zero => rfl
  | succ k ih => simp [squeezeBlocks, rateBytes_length, ih]; omega

theorem shake256_length (msg : List UInt8) (outLen : Nat) :
    (shake256 msg outLen).length = outLen := by
  simp only [shake256, List.length_take, squeezeBlocks_length, rate]
  omega

/-- **Kernel-checked FIPS 202 vector**: the first 32 bytes of `SHAKE256("")`. -/
theorem shake256_empty :
    shake256 [] 32 =
      [0x46, 0xb9, 0xdd, 0x2b, 0x0b, 0xa8, 0x8d, 0x13, 0x23, 0x3b, 0x3f, 0xeb, 0x74, 0x3e, 0xeb, 0x24,
       0x3f, 0xcd, 0x52, 0xea, 0x62, 0xb8, 0x1b, 0x82, 0xb5, 0x0c, 0x27, 0x64, 0x6e, 0xd5, 0x76, 0x2f] := by
  rfl

/-- **Kernel-checked FIPS 202 vector**: the first 32 bytes of `SHAKE256("abc")`. -/
theorem shake256_abc :
    shake256 [0x61, 0x62, 0x63] 32 =
      [0x48, 0x33, 0x66, 0x60, 0x13, 0x60, 0xa8, 0x77, 0x1c, 0x68, 0x63, 0x08, 0x0c, 0xc4, 0x11, 0x4d,
       0x8d, 0xb4, 0x45, 0x30, 0xf8, 0xf1, 0xe1, 0xee, 0x4f, 0x94, 0xea, 0x37, 0xe7, 0x8b, 0x57, 0x39] := by
  rfl

end LeanSVM.Shake256
