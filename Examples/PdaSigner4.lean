/-
  Examples.PdaSigner4
  Creates a program-owned PDA account whose address is derived from FOUR seeds
  `["bunker", payer, nonce, bump]`, exercising the N-seed signer helpers of `LeanSVM.CPI`
  (`writeSignerSeed`, `writeSignerSeeds`, `systemAllocateWithSigners`, `systemAssignWithSigners`).
  `systemAllocateSigned` / `systemAssignSigned` only cover the 3-seed layout `[tag, key, bump]`
  (lean-svm issue #30, gap 3).

  Accounts:
    0. `[signer, writable]` Payer (its key is the second seed)
    1. `[writable]`         PDA account to create (`system`-owned, empty, unfunded)
    2. `[]`                 System program

  Instruction data (16 bytes):
    `nonce : u64 LE` (third seed) ‖ `lamports : u64 LE` (rent funding for the 64-byte account)

  The program derives `(pda, bump) = find_program_address(["bunker", payer, nonce])`, requires the
  passed PDA account to be that address, funds it, then allocates 64 bytes and assigns it to this
  program, each signed with the four-seed signer `["bunker", payer, nonce, bump]`.
-/
import LeanSVM

open LeanSVM

namespace Examples.PdaSigner4

/-- ASCII `"bunker"` (6 bytes) zero-padded to a little-endian `u64`. -/
def bunkerTag : UInt64 := 0x0000_7265_6b6e_7562

/-- Size in bytes of the created PDA account. -/
def pdaSpace : UInt64 := 64

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (payer, pdaAcc, sysProg, ix, progId) ← Input.parse3 input
  SolanaM.require (ix.len == 16) Err.invalidInstructionData
  CPI.checkSystemProg sysProg
  let signed ← AccountView.isSigner payer
  SolanaM.require signed Err.missingRequiredSignature
  let nonce    ← loadU64 ix.ptr 0
  let lamports ← loadU64 ix.ptr 8
  -- Seed material: `mem[0..8)` = "bunker", `[8..16)` = nonce, `[16]` = bump, `[24..56)` = derived PDA.
  let mem ← stackAlloc 56
  storeU64 mem 0 bunkerTag
  storeU64 mem 8 nonce
  -- Derive the PDA from the three user seeds; the bump is the fourth seed of the signer.
  let seeds ← stackAlloc 48
  CPI.writeSignerSeed seeds 0  mem 6
  CPI.writeSignerSeed seeds 16 (AccountView.keyPtr payer) 32
  CPI.writeSignerSeed seeds 32 (mem + 8) 8
  let rc ← tryFindProgramAddress seeds 3 progId (mem + 24) (mem + 16)
  SolanaM.require (rc == 0) Err.invalidSeeds
  let isPda ← pubkeyEq (mem + 24) (AccountView.keyPtr pdaAcc)
  SolanaM.require isPda Err.invalidSeeds
  -- Fund the PDA, then allocate + assign it with the four-seed signer.
  CPI.systemTransfer sysProg payer pdaAcc lamports
  let sbuf ← stackAlloc 80
  CPI.writeSignerSeed sbuf 0  mem 6
  CPI.writeSignerSeed sbuf 16 (AccountView.keyPtr payer) 32
  CPI.writeSignerSeed sbuf 32 (mem + 8) 8
  CPI.writeSignerSeed sbuf 48 (mem + 16) 1
  CPI.writeSignerSeeds (sbuf + 64) sbuf 4
  CPI.systemAllocateWithSigners sysProg pdaAcc pdaSpace (sbuf + 64) 1
  CPI.systemAssignWithSigners sysProg pdaAcc progId (sbuf + 64) 1

end Examples.PdaSigner4
