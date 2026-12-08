import LeanSVM.Verify.CalleeLink

namespace LeanSVM.Verify.CpiResolutionRegression
open LeanSVM
open LeanSVM.Verify

/-!
Characterization of the existing positional check, and a candidate
first-key-match resolver. This is NOT a replacement CPI handler.
Duplicate slots, executable accounts, canonical privileges and writeback
must be modeled separately before integrating this resolver.
Run: lake env lean tests/cpi/CalleeResolution.lean
-/

def fixtureMem (p : UInt64) : UInt8 :=
  if p == 100 then 1 else if p == 200 then 2 else if p == 300 then 3 else 0

def mkMeta (key : UInt64) (writable signer : Bool) : CpiAccountMeta :=
  { pubkeyPtr := key, isWritable := writable, isSigner := signer }

def info (key : UInt64) (writable signer : Bool) : CpiAccountInfo :=
  { infoPtr := key + 1000, keyPtr := key, lamportsPtr := key + 2000,
    dataLen := 0, dataPtr := key + 3000, ownerPtr := 4000,
    isSigner := signer, isWritable := writable }

def fixtureInv (infos : List CpiAccountInfo) : CpiInvocation :=
  { progKeyPtr := 300, metasPtr := 0, metasLen := 0,
    dataPtr := 0, dataLen := 0, infos := infos, seedsPtr := 0, seedsLen := 0 }

/-- Resolve a meta to the first matching supplied info by key, then check
    privileges. Do not search for a later entry with stronger privileges. -/
def resolveOne (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (m : CpiAccountMeta) : Option CpiAccountInfo :=
  match inv.infos.find? (fun i => memEq32 mem i.keyPtr m.pubkeyPtr) with
  | none => none
  | some i => if cpiMetaMatchesInfo mem inv m i then some i else none

/-- Candidate ordered lookup only; repeated keys still require canonical
    duplicate-slot serialization and unique writeback. -/
def resolveInMetaOrder (mem : UInt64 → UInt8) (inv : CpiInvocation) :
    List CpiAccountMeta → Option (List CpiAccountInfo)
  | [] => some []
  | m :: ms => do
    let i ← resolveOne mem inv m
    let rest ← resolveInMetaOrder mem inv ms
    pure (i :: rest)

def accepted (ms : List CpiAccountMeta) (infos : List CpiAccountInfo) : Bool :=
  (resolveInMetaOrder fixtureMem (fixtureInv infos) ms).isSome

def positional (ms : List CpiAccountMeta) (infos : List CpiAccountInfo) : Bool :=
  cpiMetaListMatchesInfos fixtureMem (fixtureInv infos) ms infos

def a := mkMeta 100 false false
def b := mkMeta 200 false false
def ai := info 100 true true
def bi := info 200 true true
def extra := info 300 false false

-- Current behavior is deliberately characterized, not asserted to be correct.
#guard positional [a, b] [ai, bi] == true
#guard positional [a, b] [bi, ai] == false
#guard positional [a, b] [ai, bi, extra] == false
#guard positional [] [extra] == false

-- Candidate lookup: same order, permutations, unused info, and zero metas.
#guard accepted [a, b] [ai, bi] == true
#guard accepted [a, b] [bi, ai] == true
#guard accepted [a, b] [extra, bi, ai] == true
#guard accepted [] [extra] == true
#guard ((resolveInMetaOrder fixtureMem (fixtureInv [extra, bi, ai]) [a, b]).map
  (fun xs => xs.map (fun i => i.keyPtr))) == some [100, 200]

-- Missing key, writable escalation and signer escalation.
#guard accepted [a, b] [ai] == false
#guard accepted [mkMeta 100 true false] [info 100 false true] == false
#guard accepted [mkMeta 100 false true] [info 100 true false] == false
#guard accepted [mkMeta 100 true true] [ai] == true

-- First-key match is not a search for more permissive info.
#guard accepted [mkMeta 100 true false] [info 100 false false, ai] == false

-- Lookup multiplicity only; does NOT prove aliasing or duplicate ABI fidelity.
#guard ((resolveInMetaOrder fixtureMem (fixtureInv [ai]) [a, a]).map
  (fun xs => xs.map (fun i => i.keyPtr))) == some [100, 100]

-- Kernel proof of the current equal-length restriction without using native_decide.
theorem positional_requires_equal_length (mem : UInt64 → UInt8)
    (inv : CpiInvocation) (ms : List CpiAccountMeta) (infos : List CpiAccountInfo)
    (h : cpiMetaListMatchesInfos mem inv ms infos = true) :
    ms.length = infos.length :=
  ((cpiMetaListMatchesInfos_eq_true_iff mem inv ms infos).mp h).1

end LeanSVM.Verify.CpiResolutionRegression
