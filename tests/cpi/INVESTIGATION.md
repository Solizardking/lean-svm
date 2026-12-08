# CPI account-resolution investigation

Status: source-confirmed model discrepancy; regression fixture and candidate
lookup drafted; no Lean build or runtime differential test has been run yet.
This is not a production fix or a demonstrated on-chain vulnerability.

## Provenance

- Lean SVM baseline: [d27a8bf](https://github.com/aeyakovenko/lean-svm/commit/d27a8bfacfc44fbea9cdfab2d3d5dbf17523763a).
- Affected file: [CalleeLink.lean, lines 1158–1173](https://github.com/aeyakovenko/lean-svm/blob/d27a8bfacfc44fbea9cdfab2d3d5dbf17523763a/LeanSVM/Verify/CalleeLink.lean#L1158-L1173), blob 5e5f1b0b95cd7094a01102c88831609252f4a778 (identical on the PQ branch).
- [Original review finding](https://github.com/Solizardking/lean-svm/pull/3#issuecomment-7504083816).
- Reference: [Agave CPI translation](https://github.com/anza-xyz/agave/blob/b9b952e8cff664772328ca22ba00a6b5d4c71316/program-runtime/src/cpi.rs#L983-L1060), translate_accounts_common searches account_info_keys by key and skips repeated instruction-account indices when translating canonical accounts. Pin and confirm the exact Agave/LiteSVM version used by lean-svm before claiming runtime equivalence.

## Finding

The model zips metas with supplied infos and rejects unequal list lengths.
Agave locates required non-executable accounts by public key in the supplied
infos, subject to transaction-context and privilege validation. Thus a
permutation or an unused supplied account can lead to false rejection in the
model even when the runtime accepts. This is an under-approximation of the
possible successful executions, so rejection-based conclusions require
explicit scope. No validator vulnerability or proof-kernel flaw is established.

The fix is not merely weakening the Boolean check:
- cpiCalleeAccSpecs and marshalCpiCalleeMem currently iterate inv.infos, not
  instruction accounts. cpiCalleeAccSpec always uses isDup=false.
- commitCpiCalleeWritable uses the same positional slots.
- calleeLinkedCpiHandler and its return-data counterpart both gate on
  cpiMetasMatchInfos.
- Positional lemmas cpiMetaListMatchesInfos_eq_true_iff,
  cpiMetasMatchInfos_eq_true_iff, cpiMetasMatchInfos_keys_eq and
  calleeLinkedCpiHandler_rejects_of_length_ne / rejects_of_key_mismatch_at
  require revision or explicit restricted-domain names and hypotheses.

## Staged regression

tests/cpi/CalleeResolution.lean characterizes the current Boolean predicate
and prototypes first-match lookup, checking privileges after selection.
It supplies synthetic memory and decoded structs, not a complete CPI call.
It does not assert that Agave accepts those exact synthetic memory images.
The fixture does not model PDA authorization, transaction context, executable
accounts, aliasing, or return data. Its repeated-key case checks lookup
multiplicity only. Neither the fixture nor the candidate is connected to
the production handler.

Run at the pinned Lean toolchain:
    lake build
    lake env lean tests/cpi/CalleeResolution.lean
    ./scripts/build-and-test.sh

## Implementation gate

1. Pin the runtime version, feature set and ABI. Build LiteSVM differential
   fixtures for ordinary, reordered and extra infos, and missing accounts.
2. Resolve canonical transaction accounts by key; preserve instruction-meta
   ordering; validate caller privileges and PDA signer authorization against
   canonical caller state. Account for executable accounts that do not need
   normal data translation and validate supplied pointers against the runtime.
3. Represent duplicate instruction accounts as aliases to canonical slots,
   combine privileges as the reference runtime does, and serialize duplicate
   markers correctly. Never independently commit duplicate snapshots.
4. Use the same resolved mapping for marshaling, callee invocation, successful
   writeback and return data. Preserve failure/rollback semantics. Review
   data length, owner, lamport and executable metadata modeling separately.
5. Replace false general rejection claims with proofs of missing-key and
   unauthorized-privilege rejection, and prove invariance under permutations
   and irrelevant extra infos on a clearly defined valid unique-key domain.
   Extend to duplicate cases with explicit alias invariants.
6. Kernel-check all dependent modules, run proof hygiene audit and compare
   full handler behavior to LiteSVM including failure and writeback cases.

## Claim ceiling

The source comparison is confirmed. The new regression file and resolver
are uncompiled. No Agave-equivalence, runtime acceptance, full handler
correctness, or exploit claim is made. Keep this work separate from upstream
PQ PR #37. Do not merge the candidate until the gates above are satisfied.
