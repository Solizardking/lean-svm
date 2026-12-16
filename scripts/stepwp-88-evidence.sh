#!/usr/bin/env bash
# PR #90 candidate reproduction + comparable heartbeat-budget sweep.
# Run in a lean-svm clone with the pinned Lean/Lake toolchain available.
# Does not change either input commit, push, or interpret a failure as proof of a bug.
set -euo pipefail

if [[ $# != 2 ]]; then
  echo "usage: bash $0 BASE_COMMIT PATCHED_COMMIT" >&2
  exit 2
fi
root=$(git rev-parse --show-toplevel)
base=$(git -C "$root" rev-parse --verify "$1^{commit}")
head=$(git -C "$root" rev-parse --verify "$2^{commit}")
command -v lake >/dev/null || { echo "lake is required" >&2; exit 2; }
out=$(mktemp -d "$PWD/stepwp-evidence.XXXXXX")
tmp=$(mktemp -d)
cleanup() {
  git -C "$root" worktree remove --force "$tmp/base" 2>/dev/null || true
  git -C "$root" worktree remove --force "$tmp/head" 2>/dev/null || true
  rm -rf "$tmp"
}
trap cleanup EXIT

cat > "$out/candidate.lean" <<'LEAN'
import LeanSVM.Verify.StepWp

-- Macro-generated binders carry syntax scopes; the expression is identical
-- across both commits. This is a candidate, not an established reproducer.
macro "scopedEquality" f:term : term =>
  `(∀ (n : Nat) (h : n = 7), $f n)

set_option linter.unusedVariables false in
theorem scopedEqualityCandidate (f : Nat → Prop) (hf : f 7) :
    scopedEquality f := by
  svm_waterfall

#print axioms scopedEqualityCandidate
LEAN

printf 'role\tcommit\tbuild\tcandidate\n' > "$out/results.tsv"
printf 'role\tcommit\tmaxHeartbeats\tstatus\n' > "$out/heartbeat.tsv"
for role in base head; do
  if [[ $role == base ]]; then sha=$base; else sha=$head; fi
  git -C "$root" worktree add --detach "$tmp/$role" "$sha"
  (
    cd "$tmp/$role"
    lake env lean --version > "$out/$role.version.log" 2>&1
    if ! lake build LeanSVM.Verify.StepWp > "$out/$role.build.log" 2>&1; then
      printf '%s\t%s\tFAIL\tNOT_RUN\n' "$role" "$sha" >> "$out/results.tsv"
      exit 0
    fi
    if lake env lean "$out/candidate.lean" > "$out/$role.candidate.log" 2>&1; then
      candidate=PASS
    else
      candidate=FAIL
    fi
    printf '%s\t%s\tPASS\t%s\n' "$role" "$sha" "$candidate" >> "$out/results.tsv"

    # Measure the smallest successful tested maxHeartbeats setting for the
    # same known proof; this is a budget bound, not an exact heartbeat count.
    for budget in 1000 2000 5000 10000 20000 50000 100000 200000 500000; do
      probe="$out/benchmark-$budget.lean"
      cat > "$probe" <<LEAN
import LeanSVM.Verify.StepWp
open LeanSVM LeanSVM.Verify Std.Do

set_option maxHeartbeats $budget in
theorem benchmarkTriple (ptr : UInt64) :
    ⦃fun s => ⌜ptr.toNat + 16 ≤ 2 ^ 64 ∧ (s.readU64 ptr).toNat + 5 < 2 ^ 64⌝⦄
      (do
        let a ← loadU64 ptr 0
        let b ← checkedAdd64 a 5
        storeU64 ptr 8 b
        loadU64 ptr 0)
    ⦃post⟨fun r s' => ⌜s'.readU64 (ptr + 8) = r + 5⌝, fun _ _ => ⌜False⌝⟩⦄ := by
  wp_run
LEAN
      if lake env lean "$probe" > "$out/$role.heartbeat-$budget.log" 2>&1; then
        status=PASS
      else
        status=FAIL
      fi
      printf '%s\t%s\t%s\t%s\n' "$role" "$sha" "$budget" "$status" >> "$out/heartbeat.tsv"
    done
  )
done
echo "Evidence: $out"
cat "$out/results.tsv"
cat "$out/heartbeat.tsv"
echo "Inspect failure logs: only a tactic-level baseline failure plus patched success counts as red-to-green."
echo "Only heartbeat-limit failures establish a lower budget bound; syntax/import failures do not."
