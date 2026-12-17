/-
  Examples.PohVerify
  On-chain Proof of History segment verifier, zero heap, hashing with `sol_sha256`.

  Accounts:
    0. `[writable]` Scratch account owned by this program, data length ≥ 64.
  Instruction data: `start[32] ‖ record*`, each record 80 bytes:
    `num_hashes : u64 LE ‖ kind : u64 LE ‖ mixin[32] ‖ hash[32]`,
  with `kind = 0` a tick (no transactions) and `kind ≠ 0` an entry whose transactions'
  signature Merkle root (Agave's `hash_signatures`) is `mixin`.

  Succeeds iff every record's hash is Agave's `next_hash` of the previous one
  (`entry/src/entry.rs`, `entry/src/poh.rs` at v4.4.2): `num_hashes` hashes for a tick
  (none for `num_hashes = 0`), and `num_hashes - 1` (saturating) hashes then
  `sha256(h ‖ mixin)` for an entry with transactions. The last hash is left in the scratch
  account at `[32, 64)`. Errors: 1 bad accounts, 2 bad instruction layout, 3 hash mismatch.

  `PohSpec` is the pure reference; `Examples.PohVerifyProof` proves the program decides exactly it.
-/
import LeanSVM

open LeanSVM

namespace Examples.PohSpec

/-- `n` successive SHA-256 hashes (`Poh::hash`). -/
def hashN : Nat → List UInt8 → List UInt8
  | 0, h => h
  | k + 1, h => hashN k (Sha256.hash h)

/-- One PoH entry: hash count, the transactions' mixin (none for a tick), and the claimed hash. -/
structure Entry where
  numHashes : Nat
  mixin : Option (List UInt8)
  hash : List UInt8

/-- Agave's `next_hash`: a tick hashes `num_hashes` times (`num_hashes - 1`, then `tick`);
    an entry with transactions hashes `num_hashes - 1` times (saturating), then `record(mixin)`. -/
def nextHash (h : List UInt8) (e : Entry) : List UInt8 :=
  match e.mixin with
  | none => hashN e.numHashes h
  | some m => Sha256.hash (hashN (e.numHashes - 1) h ++ m)

/-- `Entry::verify` over a segment, entry by entry from `start`. -/
def verify : List UInt8 → List Entry → Bool
  | _, [] => true
  | h, e :: es => (nextHash h e == e.hash) && verify (nextHash h e) es

/-- The hash after the segment. -/
def final : List UInt8 → List Entry → List UInt8
  | h, [] => h
  | h, e :: es => final (nextHash h e) es

end Examples.PohSpec

namespace Examples.PohVerify

abbrev E_ACCOUNTS : UInt64 := 1
abbrev E_IX : UInt64 := 2
abbrev E_HASH : UInt64 := 3
abbrev REC : UInt64 := 80
abbrev CUR : UInt64 := 32

/-- `k` hashes of the 32 bytes at `scr + 32`, in place (descriptor `(scr + 32, 32)` at `scr`). -/
def hashLoop (scr k : UInt64) : SolanaM Unit :=
  if h : k = 0 then pure ()
  else do
    let _ ← sha256 scr 1 (scr + CUR)
    hashLoop scr (k - 1)
termination_by k.toNat
decreasing_by
  have : k.toNat ≠ 0 := fun h0 => h (UInt64.toNat_inj.mp (by simpa using h0))
  rw [UInt64.toNat_sub_of_le _ _ (by
    rw [UInt64.le_iff_toNat_le]; show 1 ≤ k.toNat; omega)]
  show k.toNat - 1 < k.toNat; omega

/-- Byte equality of `[a, a+k)` and `[b, b+k)`. -/
def eqLoop (a b k : UInt64) : SolanaM Bool :=
  if h : k = 0 then pure true
  else do
    let x ← loadU8 a 0
    let y ← loadU8 b 0
    if x == y then eqLoop (a + 1) (b + 1) (k - 1) else pure false
termination_by k.toNat
decreasing_by
  have : k.toNat ≠ 0 := fun h0 => h (UInt64.toNat_inj.mp (by simpa using h0))
  rw [UInt64.toNat_sub_of_le _ _ (by
    rw [UInt64.le_iff_toNat_le]; show 1 ≤ k.toNat; omega)]
  show k.toNat - 1 < k.toNat; omega

/-- Copy `k` bytes from `src` to `dst`. -/
def copyLoop (dst src k : UInt64) : SolanaM Unit :=
  if h : k = 0 then pure ()
  else do
    let x ← loadU8 src 0
    storeU8 dst 0 x
    copyLoop (dst + 1) (src + 1) (k - 1)
termination_by k.toNat
decreasing_by
  have : k.toNat ≠ 0 := fun h0 => h (UInt64.toNat_inj.mp (by simpa using h0))
  rw [UInt64.toNat_sub_of_le _ _ (by
    rw [UInt64.le_iff_toNat_le]; show 1 ≤ k.toNat; omega)]
  show k.toNat - 1 < k.toNat; omega

/-- One record at `rec`: advance the hash at `scr + 32`, then compare with the record's hash. -/
def stepEntry (scr rec : UInt64) : SolanaM Bool := do
  let n ← loadU64 rec 0
  let kind ← loadU64 rec 8
  if kind == 0 then
    hashLoop scr n
  else do
    hashLoop scr (if n == 0 then 0 else n - 1)
    storeU64 scr 16 (rec + 16)
    let _ ← sha256 scr 2 (scr + CUR)
    pure ()
  eqLoop (scr + CUR) (rec + 48) 32

/-- All `k` records from `rec`. -/
def loop (scr rec k : UInt64) : SolanaM Unit :=
  if h : k = 0 then pure ()
  else do
    let ok ← stepEntry scr rec
    SolanaM.require ok E_HASH
    loop scr (rec + REC) (k - 1)
termination_by k.toNat
decreasing_by
  have : k.toNat ≠ 0 := fun h0 => h (UInt64.toNat_inj.mp (by simpa using h0))
  rw [UInt64.toNat_sub_of_le _ _ (by
    rw [UInt64.le_iff_toNat_le]; show 1 ≤ k.toNat; omega)]
  show k.toNat - 1 < k.toNat; omega

/-- Descriptors `(scr + 32, 32)` and `(·, 32)` at `scr`, the start hash at `scr + 32`, then the records. -/
def verifyCore (scr start rec k : UInt64) : SolanaM Unit := do
  storeU64 scr 0 (scr + CUR)
  storeU64 scr 8 32
  storeU64 scr 24 32
  copyLoop (scr + CUR) start 32
  loop scr rec k

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (scrAcc, ix, progId) ← Input.parse1 input
  let writable ← AccountView.isWritable scrAcc
  SolanaM.require writable E_ACCOUNTS
  let owned ← pubkeyEq (AccountView.ownerPtr scrAcc) progId
  SolanaM.require owned E_ACCOUNTS
  let scrLen ← AccountView.dataLen scrAcc
  SolanaM.require (scrLen ≥ 64) E_ACCOUNTS
  SolanaM.require (ix.len ≥ 32 && (ix.len - 32) % REC == 0) E_IX
  verifyCore (AccountView.dataPtr scrAcc) ix.ptr (ix.ptr + 32) ((ix.len - 32) / REC)

end Examples.PohVerify
