import LeanSVM.Compiler.CertificateSHA256Chunks

/-!
Balanced-tree replay helpers and concrete kernel-checked multi-chunk SHA-256 witness.

This module provides:
- `SHA256Tree`: an indexed balanced binary tree of verified `SHA256Chunk` transitions
  with `O(log N)` composition depth instead of `O(N)`.
- `SHA256Tree.toChunk`, `SHA256Tree.toTrace`, and `SHA256Tree.ofBodyAndTailTrace`:
  replay constructors turning balanced chunk trees into end-to-end `SHA256Trace`
  certificates without unfolding the full message in one kernel reduction.
- A concrete 2,065-byte (33-block) payload split into 8 balanced body chunks (depth 3)
  plus 1 padded tail chunk, certified against FIPS 180-4 strictly inside the Lean 4
  kernel with default heartbeat and recursion limits.
- Negative tests demonstrating that a corrupted intermediate state or a corrupted
  payload byte is rejected by the kernel.
-/

namespace LeanSVM.Compiler.CertificateSHA256Replay

open LeanSVM.Verify
open LeanSVM.Compiler.CertificateSHA256
open LeanSVM.Compiler.CertificateSHA256Chunks

/-! ### Balanced Binary Tree Replay Helpers (`SHA256Tree`) -/

/-- Balanced binary tree of verified SHA-256 chunk transitions indexed by input and
    output chaining state. Composing `N` chunks has recursion depth `O(log N)`. -/
inductive SHA256Tree : Sha256State → Sha256State → Type where
  | leaf (chunk : SHA256Chunk) : SHA256Tree chunk.initState chunk.finalState
  | node {s0 s1 s2 : Sha256State}
      (left : SHA256Tree s0 s1) (right : SHA256Tree s1 s2) : SHA256Tree s0 s2

/-- Tree height (depth of balanced composition). -/
def SHA256Tree.depth : {s0 s1 : Sha256State} → SHA256Tree s0 s1 → Nat
  | _, _, .leaf _ => 0
  | _, _, .node l r => Nat.max l.depth r.depth + 1

/-- Number of leaf chunks in the tree. -/
def SHA256Tree.leafCount : {s0 s1 : Sha256State} → SHA256Tree s0 s1 → Nat
  | _, _, .leaf _ => 1
  | _, _, .node l r => l.leafCount + r.leafCount

/-- Collapse a balanced `SHA256Tree` into a verified `SHA256Chunk` preserving its
    input and output chaining states. -/
def SHA256Tree.evalBundled :
    {s0 s1 : Sha256State} → SHA256Tree s0 s1 →
      { c : SHA256Chunk // c.initState = s0 ∧ c.finalState = s1 }
  | _, _, .leaf c => ⟨c, rfl, rfl⟩
  | _, _, .node l r =>
    let ⟨cl, hl0, hl1⟩ := l.evalBundled
    let ⟨cr, hr0, hr1⟩ := r.evalBundled
    ⟨cl.compose cr (hl1.trans hr0.symm), hl0, hr1⟩

/-- Extract the composed `SHA256Chunk` from a balanced `SHA256Tree`. -/
def SHA256Tree.toChunk {s0 s1 : Sha256State} (t : SHA256Tree s0 s1) : SHA256Chunk :=
  (t.evalBundled).val

/-- The composed chunk preserves the tree's initial chaining state. -/
theorem SHA256Tree.toChunk_initState {s0 s1 : Sha256State} (t : SHA256Tree s0 s1) :
    t.toChunk.initState = s0 :=
  (t.evalBundled).property.1

/-- The composed chunk preserves the tree's final chaining state. -/
theorem SHA256Tree.toChunk_finalState {s0 s1 : Sha256State} (t : SHA256Tree s0 s1) :
    t.toChunk.finalState = s1 :=
  (t.evalBundled).property.2

/-- Build a `SHA256Trace` directly from a balanced `SHA256Tree` starting at `H^(0)`. -/
def SHA256Tree.toTrace {sEnd : Sha256State} (t : SHA256Tree sha256InitState sEnd)
    (msg expectedDigest : ByteArray)
    (hPad : t.toChunk.bytes = sha256Pad msg.data.toList)
    (hDigest : ByteArray.mk (sha256StateToBytes sEnd).toArray = expectedDigest) :
    SHA256Trace msg expectedDigest where
  combined := t.toChunk
  hInit := t.toChunk_initState
  hPad := hPad
  hDigest := by
    rw [t.toChunk_finalState]
    exact hDigest

/-- Build a `SHA256Trace` from a balanced body tree and a padded tail chunk without
    unfolding the body bytes during padding verification. -/
def SHA256Tree.ofBodyAndTailTrace {sMid : Sha256State}
    (bodyTree : SHA256Tree sha256InitState sMid)
    (tailChunk : SHA256Chunk) (tailBytes : List UInt8)
    (expectedDigest : ByteArray)
    (hLink : sMid = tailChunk.initState)
    (hTailBytes : tailChunk.bytes =
      tailBytes ++ sha256PadSuffix (64 * bodyTree.toChunk.numBlocks + tailBytes.length))
    (hDigest : ByteArray.mk (sha256StateToBytes tailChunk.finalState).toArray = expectedDigest) :
    SHA256Trace (ByteArray.mk (bodyTree.toChunk.bytes ++ tailBytes).toArray) expectedDigest :=
  SHA256Trace.ofBodyAndTail bodyTree.toChunk tailChunk tailBytes expectedDigest
    bodyTree.toChunk_initState
    (bodyTree.toChunk_finalState.trans hLink)
    hTailBytes
    hDigest

/-! ### Concrete 2,065-Byte (33-Block) Multi-Chunk Kernel Witness -/

/-- Deterministic 64-byte block generator parameterized by block index `idx`. -/
def patternBlock (idx : Nat) : List UInt8 :=
  (List.range 64).map fun j => UInt8.ofNat ((idx * 37 + j * 13 + 7) % 256)

/-- Concatenate `count` consecutive deterministic 64-byte blocks starting at `startIdx`. -/
def patternChunk (startIdx : Nat) : Nat → List UInt8
  | 0 => []
  | n + 1 => patternBlock startIdx ++ patternChunk (startIdx + 1) n

/-- Every `patternBlock` has exact length 64 bytes. -/
theorem patternBlock_length (idx : Nat) : (patternBlock idx).length = 64 := by
  simp [patternBlock]

/-- Every `patternChunk startIdx count` has exact length `64 * count` bytes. -/
theorem patternChunk_length (startIdx count : Nat) :
    (patternChunk startIdx count).length = 64 * count := by
  induction count generalizing startIdx with
  | zero => rfl
  | succ n ih =>
    simp only [patternChunk, List.length_append, patternBlock_length, ih]
    omega

/-- Final 17-byte unpadded tail of the 2,065-byte witness payload. -/
def witnessTailBytes : List UInt8 :=
  [0xa0, 0xa1, 0xa2, 0xa3, 0xa4, 0xa5, 0xa6, 0xa7,
   0xa8, 0xa9, 0xaa, 0xab, 0xac, 0xad, 0xae, 0xaf, 0xb0]

/-- Intermediate chaining states across the 8 body chunks (4 blocks = 256 bytes each)
    and the 1 final padded tail block (total 33 blocks = 2,065 message bytes). -/
def st0 : Sha256State := sha256InitState

def st1 : Sha256State :=
  ⟨0x2b3c3c22, 0xb3c56766, 0x778d1ab5, 0xd55686e1, 0x13d0fd97, 0x3bcd8270, 0xa0e03445, 0x64b52e7a⟩

def st2 : Sha256State :=
  ⟨0x9a5fd82c, 0xf75b4d40, 0x42f4cdc8, 0x577932b4, 0xdb3a5a2f, 0xd3040b33, 0x358f9466, 0x1bf03c94⟩

def st3 : Sha256State :=
  ⟨0xa0e22287, 0x41bf3615, 0x21e00097, 0xed7ada1b, 0x73bdbdb3, 0x9c268c5d, 0x2d88cac5, 0x9c462cb5⟩

def st4 : Sha256State :=
  ⟨0x07cc70ca, 0x2b549d34, 0xe22a57bd, 0x145a16f2, 0x4cb55413, 0xe3d68f32, 0x0d5f1db5, 0xfa950bdb⟩

def st5 : Sha256State :=
  ⟨0x5b9b43f1, 0x4f47eadd, 0xff48b608, 0xdd551c93, 0xa035ea40, 0xb6473abb, 0x7a391200, 0xc7aefe1d⟩

def st6 : Sha256State :=
  ⟨0x4d34cd99, 0x8193a8f0, 0xe3076501, 0x5a2de58d, 0x263129a9, 0x76d72430, 0x2f82c90c, 0xeaae1c71⟩

def st7 : Sha256State :=
  ⟨0xa3737533, 0x28fc80b5, 0xda8cfdcb, 0xf685d242, 0xdd6b4db1, 0x70236535, 0xe46de531, 0x822e8c8d⟩

def st8 : Sha256State :=
  ⟨0x79bd7142, 0x3151af75, 0x4e11a251, 0x1c2ccb4e, 0x67cea100, 0x51d66a56, 0xb26df66b, 0xb46acc14⟩

def st9 : Sha256State :=
  ⟨0x94e663d2, 0x7a64df30, 0x6654f267, 0xe7dbd077, 0x2332ffa6, 0xec29baf8, 0x80a8d330, 0xed22f16d⟩

/-- Helper constructing a verified 4-block (256-byte) pattern body chunk. -/
def mkBodyChunk (startIdx : Nat) (sIn sOut : Sha256State)
    (hStep : sha256CompressBlocks 4 (patternChunk startIdx 4) sIn = sOut) : SHA256Chunk where
  bytes := patternChunk startIdx 4
  numBlocks := 4
  initState := sIn
  finalState := sOut
  hLen := patternChunk_length startIdx 4
  hStep := hStep

def chunk0 : SHA256Chunk := mkBodyChunk 0 st0 st1 (by decide)
def chunk1 : SHA256Chunk := mkBodyChunk 4 st1 st2 (by decide)
def chunk2 : SHA256Chunk := mkBodyChunk 8 st2 st3 (by decide)
def chunk3 : SHA256Chunk := mkBodyChunk 12 st3 st4 (by decide)
def chunk4 : SHA256Chunk := mkBodyChunk 16 st4 st5 (by decide)
def chunk5 : SHA256Chunk := mkBodyChunk 20 st5 st6 (by decide)
def chunk6 : SHA256Chunk := mkBodyChunk 24 st6 st7 (by decide)
def chunk7 : SHA256Chunk := mkBodyChunk 28 st7 st8 (by decide)

/-- Balanced binary tree of depth 3 composing all 8 body chunks (2,048 bytes = 32 blocks). -/
def witnessBodyTree : SHA256Tree st0 st8 :=
  .node
    (.node (.node (.leaf chunk0) (.leaf chunk1)) (.node (.leaf chunk2) (.leaf chunk3)))
    (.node (.node (.leaf chunk4) (.leaf chunk5)) (.node (.leaf chunk6) (.leaf chunk7)))

/-- The 8-chunk body tree has balanced depth 3 (`log2 8`). -/
theorem witnessBodyTree_depth : witnessBodyTree.depth = 3 := rfl

/-- The 8-chunk body tree contains 8 leaves. -/
theorem witnessBodyTree_leafCount : witnessBodyTree.leafCount = 8 := rfl

/-- Verified final padded tail chunk (17 message bytes + 47 padding bytes = 1 block). -/
def witnessTailChunk : SHA256Chunk where
  bytes := witnessTailBytes ++ sha256PadSuffix 2065
  numBlocks := 1
  initState := st8
  finalState := st9
  hLen := rfl
  hStep := by decide

/-- The full 2,065-byte witness payload assembled from the balanced body tree and tail. -/
def witnessMessage : ByteArray :=
  ByteArray.mk (witnessBodyTree.toChunk.bytes ++ witnessTailBytes).toArray

/-- The witness payload has exact size 2,065 bytes (> 2 KB). -/
theorem witnessMessage_size : witnessMessage.size = 2065 := by
  unfold witnessMessage
  change (witnessBodyTree.toChunk.bytes ++ witnessTailBytes).toArray.size = 2065
  rw [List.size_toArray, List.length_append, witnessBodyTree.toChunk.hLen]
  rfl

/-- Expected FIPS 180-4 SHA-256 digest of the 2,065-byte witness payload. -/
def witnessExpectedDigest : ByteArray :=
  ByteArray.mk
    #[0x94, 0xe6, 0x63, 0xd2, 0x7a, 0x64, 0xdf, 0x30,
      0x66, 0x54, 0xf2, 0x67, 0xe7, 0xdb, 0xd0, 0x77,
      0x23, 0x32, 0xff, 0xa6, 0xec, 0x29, 0xba, 0xf8,
      0x80, 0xa8, 0xd3, 0x30, 0xed, 0x22, 0xf1, 0x6d]

/-- Complete kernel-checked `SHA256Trace` for the 2,065-byte witness payload. -/
def witnessTrace : SHA256Trace witnessMessage witnessExpectedDigest :=
  SHA256Tree.ofBodyAndTailTrace witnessBodyTree witnessTailChunk witnessTailBytes
    witnessExpectedDigest rfl rfl rfl

/-- Kernel-checked multi-chunk SHA-256 certificate for the 2,065-byte payload. -/
theorem witness_sha256_certified :
    CertificateSHA256.sha256 witnessMessage = witnessExpectedDigest :=
  witnessTrace.sound

/-- Kernel-checked lowercase hexadecimal SHA-256 certificate for the 2,065-byte payload. -/
theorem witness_sha256_hex_certified :
    sha256Hex witnessMessage =
      "94e663d27a64df306654f267e7dbd0772332ffa6ec29baf880a8d330ed22f16d" :=
  sha256Hex_eq_of_trace witnessTrace rfl

/-! ### Negative Kernel Checks (Corrupted State and Corrupted Payload Byte) -/

/-- Corrupted intermediate state (1-bit flip in word `a` of `st3`). -/
def corruptedSt3 : Sha256State :=
  ⟨0xa0e22286, 0x41bf3615, 0x21e00097, 0xed7ada1b,
   0x73bdbdb3, 0x9c268c5d, 0x2d88cac5, 0x9c462cb5⟩

/-- Negative check: a corrupted intermediate state fails kernel verification. -/
theorem negative_corrupted_state_rejected :
    sha256CompressBlocks 4 (patternChunk 8 4) st2 ≠ corruptedSt3 := by
  decide

/-- Negative check: `decide` cannot certify a chunk with a corrupted intermediate state. -/
example : True := by
  fail_if_success
    (have _ : sha256CompressBlocks 4 (patternChunk 8 4) st2 = corruptedSt3 := by decide)
  trivial

/-- Corrupted chunk 0 with a 1-bit flip in byte 0 (`0x07` -> `0x06`). -/
def corruptedChunk0Bytes : List UInt8 :=
  match patternChunk 0 4 with
  | b :: rest => (b ^^^ 1) :: rest
  | [] => []

/-- Negative check: a single-bit corruption in payload byte 0 fails kernel verification. -/
theorem negative_corrupted_byte_rejected :
    sha256CompressBlocks 4 corruptedChunk0Bytes st0 ≠ st1 := by
  decide

/-- Negative check: `decide` cannot certify a chunk with a corrupted payload byte. -/
example : True := by
  fail_if_success
    (have _ : sha256CompressBlocks 4 corruptedChunk0Bytes st0 = st1 := by decide)
  trivial

end LeanSVM.Compiler.CertificateSHA256Replay

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.CertificateSHA256Replay.")
