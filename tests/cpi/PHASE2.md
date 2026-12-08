# Phase 2: CPI verification and downstream scope

## Evidence as of 2026-12-07 (US Eastern)

- Investigation PR #4 merged into the dedicated review branch, not fork main.
  Merge: de8e3d7a85de63cc1115c84975ee608693acee3a.
- Upstream PQ PR #37 remains open, mergeable; Codex code review reported zero
  findings on 9fbb3962d791a9edfedc7861c4e2d07111b52bf6. This is not a security
  audit or independent proof rerun.
- No local Lean or Cargo executable; GitHub clone failed DNS resolution.
  The CI workflow is a fresh execution gate, not a passed result.

## Downstream dependency: Percolator Lean

Source snapshot: [08abab6](https://github.com/aeyakovenko/percolator-lean/tree/08abab6c2c06cc5646a2ca9d5747bb5da31343a8).
Its [lakefile](https://github.com/aeyakovenko/percolator-lean/blob/08abab6c2c06cc5646a2ca9d5747bb5da31343a8/lakefile.toml)
and manifest both pin Lean SVM to 0bf03527d7fb8c0872b9dfb488f173766e93a1d6,
not the investigation's d27a8bf baseline.
The pinned [CalleeLink source](https://github.com/aeyakovenko/lean-svm/blob/0bf03527d7fb8c0872b9dfb488f173766e93a1d6/LeanSVM/Verify/CalleeLink.lean#L1158-L1173)
retains the positional match restriction (blob a9e1ad094dd7e81363ec31fb68cbad61d9dc6f86).

[Proof D](https://github.com/aeyakovenko/percolator-lean/blob/08abab6c2c06cc5646a2ca9d5747bb5da31343a8/Percolator/Verify/ProofD_CalleeLinkedModules.lean#L15-L77)
imports CalleeLink and defines coreLinkedCpiHandler via
calleeLinkedProgramCpiHandler. It directly uses the matching, successful
execution, and policy lemmas. The successful-call lemmas remain statements
about that model; they are not by themselves proofs of completeness for
all valid runtime CPI layouts. No invalid Percolator theorem, unsafe deployed
contract, or on-chain loss is demonstrated by this dependency trace.

## Verification pipeline

1. CI: build LeanSVM.Verify.CalleeLink, compile the synthetic guards and
   theorem, then build the full Lean workspace. Record exact head, toolchain
   and each exit status. No success claim without logs.
2. On a Rust/Lean runner, run scripts/build-and-test.sh and inspect its
   conditional skips. Existing LiteSVM tests are baseline checks, not
   necessarily CPI resolution differential coverage.
3. Implement dedicated local-only LiteSVM CPI fixtures for ordinary account
   permutations, unused supplied infos, missing accounts, duplicates and
   privilege checks. Compare only against a pinned runtime/feature set.
4. Implement canonical resolution and correct alias-aware serialization and
   writeback together; update both execution and return-data handlers.
5. Kernel-check affected theorems and audit axioms. Re-run Percolator Proof D
   against the corrected dependency, review all changed assumptions, and
   do not change its production pin until the compatibility gates pass.
6. Open an independent upstream PR only after evidence is available.

## Son of Anton / Aristotle handoff

Use the exact revision of the phase-2 branch; retain all proof logs.
Prioritize correspondence of the canonical resolved-account relation to
the reference runtime, rather than proving additional claims over the
old positional model. Separate finite regression guards, general Lean
theorems and differential runtime evidence. Do not use sorry, custom
axioms or unchecked proof shortcuts. No live-chain tests or transactions.
A proof registry receipt may be issued only after real successful checks
and with the verified commit, toolchain, command and artifact hashes bound.
No receipt has been issued and no hosted prover job is claimed here.
