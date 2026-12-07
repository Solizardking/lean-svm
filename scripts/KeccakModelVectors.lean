import LeanSVM.Keccak256

/-!
Emit differential test vectors from the Lean Keccak-256 model.

`LeanSVM.Keccak256.hash` is the function `LeanSVM.Runtime.sysKeccak256` uses to model the
`sol_keccak256` syscall, so every Verify SDK statement about Keccak is a statement about this
function. This script evaluates exactly that definition (it has no `implemented_by` or
`extern` override) and prints one line per input length `0..=maxLen`:

    <len>:<input hex>:<Keccak256.hash input hex>

The input bytes come from SplitMix64 seeded with the length, so they are deterministic,
non-constant, and different for every length. `svm-runner` replays each line through the
certified `keccak256Entry` program on LiteSVM, where Agave's native syscall computes the hash,
and requires byte equality.

The default `maxLen = 1029` is the largest instruction data a legacy transaction can carry to
that program (one signature; payer, output account and program id): 1232 - 203 bytes.
`svm-runner` checks both that bound and that `maxLen + 1` would not fit.

Usage: `lake env lean --run scripts/KeccakModelVectors.lean [maxLen]`
-/

open LeanSVM

/-- One SplitMix64 step (Steele, Lea & Flood 2014): `(next state, output)`. -/
def splitMix64 (s : UInt64) : UInt64 × UInt64 :=
  let s := s + 0x9e3779b97f4a7c15
  let z := (s ^^^ (s >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  (s, z ^^^ (z >>> 31))

/-- `len` pseudo-random bytes, seeded by `len` itself. -/
def inputOfLength (len : Nat) : List UInt8 := Id.run do
  let mut s : UInt64 := len.toUInt64
  let mut out : Array UInt8 := #[]
  for _ in [0:len] do
    let (s', z) := splitMix64 s
    s := s'
    out := out.push z.toUInt8
  return out.toList

def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

def toHex (bs : List UInt8) : String :=
  bs.foldl (fun acc b => (acc.push (hexDigit (b.toNat / 16))).push (hexDigit (b.toNat % 16))) ""

def main (args : List String) : IO Unit := do
  let maxLen := (args.head?.bind String.toNat?).getD 1029
  let out ← IO.getStdout
  for len in [0:maxLen + 1] do
    let msg := inputOfLength len
    out.putStrLn s!"{len}:{toHex msg}:{toHex (Keccak256.hash msg)}"
