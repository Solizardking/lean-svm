/-
  The pure spec `Examples.PohSpec.verify` on segments of the Agave v4.4.2 slot in
  tests/poh/vectors.json (the same vectors the compiled program runs on LiteSVM in
  svm-runner): it must give the expected verdict, and `final` must be Agave's hash.
  Run: lake env lean --run tests/poh/SpecParity.lean [max-vectors]
-/
import Examples.PohVerify
import Lean.Data.Json
open Examples.PohSpec Lean

def hexBytes (s : String) : List UInt8 :=
  let cs := s.toList
  let v (c : Char) : Nat := if c.isDigit then c.toNat - 48 else c.toNat - 87
  let rec go : List Char → List UInt8
    | a :: b :: r => UInt8.ofNat (16 * v a + v b) :: go r
    | _ => []
  go cs

def le64 (l : List UInt8) : Nat := (l.take 8).foldr (fun b acc => acc * 256 + b.toNat) 0

partial def records : List UInt8 → List Entry
  | [] => []
  | l =>
    let r := l.take 80
    let kind := le64 (r.drop 8)
    { numHashes := le64 r, mixin := if kind == 0 then none else some ((r.drop 16).take 32),
      hash := (r.drop 48).take 32 } :: records (l.drop 80)

def main (args : List String) : IO UInt32 := do
  let max := (args.head? >>= String.toNat?).getD 6
  let txt ← IO.FS.readFile "tests/poh/vectors.json"
  let j ← IO.ofExcept (Json.parse txt)
  let vs ← IO.ofExcept (j.getObjValAs? (Array Json) "vectors")
  let mut bad := 0
  let mut n := 0
  for v in vs.toList.take max do
    let name ← IO.ofExcept (v.getObjValAs? String "name")
    let d := hexBytes (← IO.ofExcept (v.getObjValAs? String "data"))
    let expect ← IO.ofExcept (v.getObjValAs? Bool "expect")
    let start := d.take 32
    let es := records (d.drop 32)
    let ok := verify start es
    let finOk ← if expect then do
        let f := hexBytes (← IO.ofExcept (v.getObjValAs? String "final"))
        pure (final start es == f)
      else pure true
    n := n + 1
    if ok != expect || !finOk then
      bad := bad + 1
      IO.println s!"FAIL {name}: spec {ok}, expected {expect}, final ok {finOk}"
    else IO.println s!"ok   {name} ({es.length} entries, verdict {ok})"
  IO.println s!"PohSpec parity: {n - bad}/{n}"
  return (if bad == 0 then 0 else 1)
