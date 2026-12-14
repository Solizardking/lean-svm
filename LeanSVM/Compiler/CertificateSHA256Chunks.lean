import LeanSVM.Compiler.CertificateSHA256

/-!
Chunk-composition algebra for kernel-checked SHA-256 certificates.

This module proves algebraic composition theorems over the existing pure FIPS 180-4
SHA-256 implementation in `LeanSVM.Verify.CryptoPda` and its `ByteArray` wrapper in
`LeanSVM.Compiler.CertificateSHA256`:

- `sha256ParseWordsRev_append_block`: parsing 16 big-endian words from `block ++ rest`
  when `block.length = 64` depends only on `block` and returns `rest` untouched.
- `sha256CompressBlocks_append`: compressing `n1 + n2` blocks from `b1 ++ b2` when
  `b1.length = 64 * n1` equals compressing `n2` blocks from `b2` starting at
  `sha256CompressBlocks n1 b1 st`.
- `sha256Pad_decompose`: decomposing `sha256Pad (prefixBytes ++ tailBytes)` when
  `prefixBytes.length = 64 * k` into `prefixBytes` followed by the final padded tail
  blocks, without unfolding `prefixBytes` during kernel reduction.
- `SHA256Chunk`, `SHA256Trace`, `SHA256Trace.sound`, and `sha256Hex_of_trace`:
  composable chunk transitions and end-to-end soundness for `CertificateSHA256.sha256`
  and its lowercase hexadecimal rendering.
-/

namespace LeanSVM.Compiler.CertificateSHA256Chunks

open LeanSVM.Verify
open LeanSVM.Compiler.CertificateSHA256

/-! ### Block Parsing Append Lemmas -/

/-- One step of `sha256ParseWordsRev` on a list with at least four bytes. -/
theorem sha256ParseWordsRev_step (k : Nat) (b0 b1 b2 b3 : UInt8)
    (rest : List UInt8) (acc : List Nat) :
    sha256ParseWordsRev (k + 1) (b0 :: b1 :: b2 :: b3 :: rest) acc =
      sha256ParseWordsRev k rest
        ((b0.toNat * 16777216 + b1.toNat * 65536 + b2.toNat * 256 + b3.toNat) :: acc) := by
  dsimp [sha256ParseWordsRev]
  generalize b0.toNat * 16777216 + b1.toNat * 65536 + b2.toNat * 256 + b3.toNat = w
  cases w with
  | zero => rfl
  | succ n => rfl

/-- Parsing `k` 32-bit big-endian words from `b1 ++ b2` when `b1.length = 4 * k`
    consumes `b1` completely and leaves `b2` as the remainder. -/
theorem sha256ParseWordsRev_append :
    ∀ (k : Nat) (b1 b2 : List UInt8) (acc : List Nat),
      b1.length = 4 * k →
      sha256ParseWordsRev k (b1 ++ b2) acc =
        ((sha256ParseWordsRev k b1 acc).1, b2)
  | 0, b1, b2, acc, hLen => by
    cases b1 with
    | nil => rfl
    | cons _ _ => simp at hLen
  | k + 1, b1, b2, acc, hLen => by
    match b1 with
    | b0 :: b1' :: b2' :: b3 :: rest =>
      have hRest : rest.length = 4 * k := by
        simp only [List.length_cons] at hLen
        omega
      change sha256ParseWordsRev (k + 1) (b0 :: b1' :: b2' :: b3 :: (rest ++ b2)) acc =
        ((sha256ParseWordsRev (k + 1) (b0 :: b1' :: b2' :: b3 :: rest) acc).1, b2)
      rw [sha256ParseWordsRev_step, sha256ParseWordsRev_step]
      exact sha256ParseWordsRev_append k rest b2 _ hRest
    | [] =>
      simp at hLen
    | [_] =>
      simp at hLen
      omega
    | [_, _] =>
      simp at hLen
      omega
    | [_, _, _] =>
      simp at hLen
      omega

/-- Parsing one full 64-byte SHA-256 block from `block ++ rest` yields the parsed
    16-word reversed schedule of `block` and `rest` as the untouched remainder. -/
theorem sha256ParseWordsRev_append_block (block rest : List UInt8) (hLen : block.length = 64) :
    sha256ParseWordsRev 16 (block ++ rest) [] =
      ((sha256ParseWordsRev 16 block []).1, rest) :=
  sha256ParseWordsRev_append 16 block rest [] hLen

/-! ### Block Compression Append Lemma -/

/-- Unfolding one block step of `sha256CompressBlocks` without exposing `forceState`. -/
theorem sha256CompressBlocks_succ (k : Nat) (bytes : List UInt8) (st : Sha256State) :
    sha256CompressBlocks (k + 1) bytes st =
      let p := sha256ParseWordsRev 16 bytes []
      sha256CompressBlocks k p.2 (sha256CompressBlock st p.1) := by
  dsimp [sha256CompressBlocks]
  generalize sha256ParseWordsRev 16 bytes [] = p
  rcases p with ⟨rev16, rest⟩
  dsimp only
  generalize sha256CompressBlock st rev16 = st'
  cases st' with
  | mk a b c d e f g h => rfl

/-- Compressing `n1 + n2` blocks from `b1 ++ b2` (where `b1` is exactly `n1` 64-byte
    blocks) equals compressing `n2` blocks from `b2` starting from the intermediate
    state produced by compressing `n1` blocks from `b1`. -/
theorem sha256CompressBlocks_append (n1 n2 : Nat) (b1 b2 : List UInt8) (st : Sha256State)
    (hLen : b1.length = 64 * n1) :
    sha256CompressBlocks (n1 + n2) (b1 ++ b2) st =
      sha256CompressBlocks n2 b2 (sha256CompressBlocks n1 b1 st) := by
  induction n1 generalizing b1 st with
  | zero =>
    cases b1 with
    | nil =>
      rw [Nat.zero_add]
      rfl
    | cons _ _ =>
      simp at hLen
  | succ k ih =>
    have hGe : 64 ≤ b1.length := by omega
    have hTakeLen : (b1.take 64).length = 64 := by
      rw [List.length_take]
      omega
    have hDropLen : (b1.drop 64).length = 64 * k := by
      rw [List.length_drop]
      omega
    have hSplit : b1 = b1.take 64 ++ b1.drop 64 := (List.take_append_drop 64 b1).symm
    have hAdd : k + 1 + n2 = (k + n2) + 1 := by omega
    have hP1 : sha256ParseWordsRev 16 (b1 ++ b2) [] =
        ((sha256ParseWordsRev 16 (b1.take 64) []).1, b1.drop 64 ++ b2) := by
      have h := sha256ParseWordsRev_append_block (b1.take 64) (b1.drop 64 ++ b2) hTakeLen
      rw [← List.append_assoc, ← hSplit] at h
      exact h
    have hP2 : sha256ParseWordsRev 16 b1 [] =
        ((sha256ParseWordsRev 16 (b1.take 64) []).1, b1.drop 64) := by
      have h := sha256ParseWordsRev_append_block (b1.take 64) (b1.drop 64) hTakeLen
      rw [← hSplit] at h
      exact h
    rw [hAdd, sha256CompressBlocks_succ, sha256CompressBlocks_succ]
    dsimp only
    rw [hP1, hP2]
    exact ih (b1.drop 64) (sha256CompressBlock st (sha256ParseWordsRev 16 (b1.take 64) []).1)
      hDropLen

/-! ### Padding Decomposition -/

/-- FIPS 180-4 padding suffix (`0x80 || 0x00* || be64(bitLen)`) determined solely by
    the total message length `msgLen` in bytes. -/
def sha256PadSuffix (msgLen : Nat) : List UInt8 :=
  let bitLen := (msgLen * 8) % 18446744073709551616
  let rem := (msgLen + 1) % 64
  let zeroCount := if rem ≤ 56 then 56 - rem else 120 - rem
  [0x80] ++ (List.replicate zeroCount 0 ++ sha256U64ToBeBytes bitLen)

/-- `sha256Pad msg` is `msg` followed by `sha256PadSuffix msg.length`. -/
theorem sha256Pad_eq_append_suffix (msg : List UInt8) :
    sha256Pad msg = msg ++ sha256PadSuffix msg.length :=
  rfl

/-- Exact length of `sha256PadSuffix msgLen`. -/
theorem sha256PadSuffix_length (msgLen : Nat) :
    (sha256PadSuffix msgLen).length =
      1 + (if (msgLen + 1) % 64 ≤ 56 then 56 - (msgLen + 1) % 64 else 120 - (msgLen + 1) % 64) + 8 := by
  unfold sha256PadSuffix sha256U64ToBeBytes
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate]
  omega

/-- Every padded message has exact length `64 * ((msg.length + 72) / 64)`. -/
theorem sha256Pad_length (msg : List UInt8) :
    (sha256Pad msg).length = 64 * ((msg.length + 72) / 64) := by
  rw [sha256Pad_eq_append_suffix, List.length_append, sha256PadSuffix_length]
  split
  · omega
  · omega

/-- Splitting `sha256Pad (prefixBytes ++ tailBytes)` without unfolding `prefixBytes`. -/
theorem sha256Pad_append_tail (prefixBytes tailBytes : List UInt8) :
    sha256Pad (prefixBytes ++ tailBytes) =
      prefixBytes ++ (tailBytes ++ sha256PadSuffix (prefixBytes.length + tailBytes.length)) := by
  rw [sha256Pad_eq_append_suffix, List.length_append, List.append_assoc]

/-- Full padding decomposition theorem: when `prefixBytes` consists of `k` full 64-byte
    blocks, `sha256Pad (prefixBytes ++ tailBytes)` decomposes into `prefixBytes` followed
    by `tailBytes ++ sha256PadSuffix (64 * k + tailBytes.length)`, with exact block count
    `k + (tailBytes.length + 72) / 64` and exact 64-byte alignment on the padded tail. -/
theorem sha256Pad_decompose (prefixBytes tailBytes : List UInt8) (k : Nat)
    (hPrefix : prefixBytes.length = 64 * k) :
    sha256Pad (prefixBytes ++ tailBytes) =
      prefixBytes ++ (tailBytes ++ sha256PadSuffix (64 * k + tailBytes.length)) ∧
    ((prefixBytes ++ tailBytes).length + 72) / 64 = k + (tailBytes.length + 72) / 64 ∧
    (tailBytes ++ sha256PadSuffix (64 * k + tailBytes.length)).length =
      64 * ((tailBytes.length + 72) / 64) := by
  have hPad : sha256Pad (prefixBytes ++ tailBytes) =
      prefixBytes ++ (tailBytes ++ sha256PadSuffix (64 * k + tailBytes.length)) := by
    rw [sha256Pad_append_tail, hPrefix]
  have hBlocks : ((prefixBytes ++ tailBytes).length + 72) / 64 =
      k + (tailBytes.length + 72) / 64 := by
    rw [List.length_append, hPrefix]
    omega
  have hTailLen : (tailBytes ++ sha256PadSuffix (64 * k + tailBytes.length)).length =
      64 * ((tailBytes.length + 72) / 64) := by
    have hTot := sha256Pad_length (prefixBytes ++ tailBytes)
    rw [hPad, List.length_append, hPrefix, hBlocks] at hTot
    omega
  exact ⟨hPad, hBlocks, hTailLen⟩

/-- Direct two-stage `sha256` decomposition over a 64-byte-aligned prefix and tail. -/
theorem sha256_decompose (prefixBytes tailBytes : List UInt8) (k : Nat)
    (hPrefix : prefixBytes.length = 64 * k) :
    LeanSVM.Verify.sha256 (prefixBytes ++ tailBytes) =
      sha256StateToBytes
        (sha256CompressBlocks ((tailBytes.length + 72) / 64)
          (tailBytes ++ sha256PadSuffix (64 * k + tailBytes.length))
          (sha256CompressBlocks k prefixBytes sha256InitState)) := by
  rcases sha256Pad_decompose prefixBytes tailBytes k hPrefix with ⟨hPad, hBlocks, _⟩
  unfold LeanSVM.Verify.sha256
  dsimp only
  rw [hPad, hBlocks]
  rw [sha256CompressBlocks_append k ((tailBytes.length + 72) / 64)
    prefixBytes (tailBytes ++ sha256PadSuffix (64 * k + tailBytes.length)) sha256InitState hPrefix]

/-! ### Composable Chunk Transitions and Traces -/

/-- A single kernel-verified SHA-256 chunk transition compressing `numBlocks` 64-byte
    blocks from `initState` to `finalState`. -/
structure SHA256Chunk where
  /-- Raw 64-byte-aligned chunk bytes. -/
  bytes : List UInt8
  /-- Number of 64-byte SHA-256 blocks in this chunk. -/
  numBlocks : Nat
  /-- Input 8-word SHA-256 chaining state. -/
  initState : Sha256State
  /-- Output 8-word SHA-256 chaining state after compressing `bytes`. -/
  finalState : Sha256State
  /-- Proof that `bytes` contains exactly `numBlocks` 64-byte blocks. -/
  hLen : bytes.length = 64 * numBlocks
  /-- Proof that compressing `bytes` from `initState` yields `finalState`. -/
  hStep : sha256CompressBlocks numBlocks bytes initState = finalState

/-- Identity 0-block chunk transition at state `st`. -/
def SHA256Chunk.empty (st : Sha256State) : SHA256Chunk where
  bytes := []
  numBlocks := 0
  initState := st
  finalState := st
  hLen := rfl
  hStep := rfl

/-- Algebraically compose two adjacent verified chunks without unfolding their bytes. -/
def SHA256Chunk.compose (c1 c2 : SHA256Chunk) (hLink : c1.finalState = c2.initState) :
    SHA256Chunk where
  bytes := c1.bytes ++ c2.bytes
  numBlocks := c1.numBlocks + c2.numBlocks
  initState := c1.initState
  finalState := c2.finalState
  hLen := by
    rw [List.length_append, c1.hLen, c2.hLen, Nat.mul_add]
  hStep := by
    rw [sha256CompressBlocks_append c1.numBlocks c2.numBlocks c1.bytes c2.bytes c1.initState c1.hLen]
    rw [c1.hStep, hLink, c2.hStep]

/-- Recursive predicate witnessing that a list of chunks is state-chained from `s0` to `s1`. -/
def ChunkListChained : Sha256State → Sha256State → List SHA256Chunk → Prop
  | s0, s1, [] => s0 = s1
  | s0, s1, c :: cs => c.initState = s0 ∧ ChunkListChained c.finalState s1 cs

/-- Fold a state-chained list of chunks into a single verified `SHA256Chunk`. -/
def composeChunkList :
    {s0 s1 : Sha256State} → (cs : List SHA256Chunk) → ChunkListChained s0 s1 cs →
      { c : SHA256Chunk // c.initState = s0 ∧ c.finalState = s1 }
  | s0, _, [], hEq => ⟨SHA256Chunk.empty s0, rfl, hEq⟩
  | _, _, c :: cs, hChain =>
    let ⟨tail, ht0, ht1⟩ := composeChunkList cs hChain.2
    ⟨c.compose tail ht0.symm, hChain.1, ht1⟩

/-- A complete kernel-checkable chunked SHA-256 certificate for `msg` and `expectedDigest`. -/
structure SHA256Trace (msg expectedDigest : ByteArray) where
  /-- Verified combined chunk transition (produced via list or balanced tree composition). -/
  combined : SHA256Chunk
  /-- The combined chunk starts from the FIPS 180-4 initial hash value `H^(0)`. -/
  hInit : combined.initState = sha256InitState
  /-- The combined chunk bytes equal the FIPS 180-4 padded representation of `msg`. -/
  hPad : combined.bytes = sha256Pad msg.data.toList
  /-- Serializing the combined final state yields `expectedDigest`. -/
  hDigest : ByteArray.mk (sha256StateToBytes combined.finalState).toArray = expectedDigest

/-- Construct a `SHA256Trace` from a verified 64-byte-aligned body chunk and a verified
    padded tail chunk, without unfolding the body bytes during padding verification. -/
def SHA256Trace.ofBodyAndTail
    (bodyChunk tailChunk : SHA256Chunk) (tailBytes : List UInt8)
    (expectedDigest : ByteArray)
    (hBodyInit : bodyChunk.initState = sha256InitState)
    (hLink : bodyChunk.finalState = tailChunk.initState)
    (hTailBytes : tailChunk.bytes =
      tailBytes ++ sha256PadSuffix (64 * bodyChunk.numBlocks + tailBytes.length))
    (hDigest : ByteArray.mk (sha256StateToBytes tailChunk.finalState).toArray = expectedDigest) :
    SHA256Trace (ByteArray.mk (bodyChunk.bytes ++ tailBytes).toArray) expectedDigest where
  combined := bodyChunk.compose tailChunk hLink
  hInit := hBodyInit
  hPad := by
    change bodyChunk.bytes ++ tailChunk.bytes =
      sha256Pad (bodyChunk.bytes ++ tailBytes).toArray.toList
    rw [List.toList_toArray, sha256Pad_append_tail, bodyChunk.hLen, hTailBytes]
  hDigest := hDigest

/-- **Soundness of chunked SHA-256 traces**: any valid `SHA256Trace` proves
    `CertificateSHA256.sha256 msg = expectedDigest`. -/
theorem SHA256Trace.sound {msg expectedDigest : ByteArray}
    (tr : SHA256Trace msg expectedDigest) :
    CertificateSHA256.sha256 msg = expectedDigest := by
  have hNumBlocks : tr.combined.numBlocks = (msg.data.toList.length + 72) / 64 := by
    have h1 := tr.combined.hLen
    have h2 := sha256Pad_length msg.data.toList
    rw [tr.hPad] at h1
    omega
  unfold CertificateSHA256.sha256 LeanSVM.Verify.sha256
  dsimp only
  rw [← tr.hPad, ← hNumBlocks, ← tr.hInit, tr.combined.hStep]
  exact tr.hDigest

/-- Lowercase hexadecimal SHA-256 digest of a `ByteArray`. -/
def sha256Hex (b : ByteArray) : String :=
  CertificateSHA256.toHex (CertificateSHA256.sha256 b)

/-- Any valid `SHA256Trace` certifies `sha256Hex msg = toHex expectedDigest`. -/
theorem sha256Hex_of_trace {msg expectedDigest : ByteArray}
    (tr : SHA256Trace msg expectedDigest) :
    sha256Hex msg = CertificateSHA256.toHex expectedDigest := by
  unfold sha256Hex
  rw [tr.sound]

/-- Certify `sha256Hex msg = expectedHex` from a `SHA256Trace` and a 32-byte hex check. -/
theorem sha256Hex_eq_of_trace {msg expectedDigest : ByteArray} {expectedHex : String}
    (tr : SHA256Trace msg expectedDigest)
    (hHex : CertificateSHA256.toHex expectedDigest = expectedHex) :
    sha256Hex msg = expectedHex := by
  rw [sha256Hex_of_trace tr, hHex]

end LeanSVM.Compiler.CertificateSHA256Chunks

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.CertificateSHA256Chunks.")
