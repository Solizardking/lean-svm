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

## Resolution record (2026-12-07, branch fix/cpi-account-key-resolution)

The implementation gate above has been executed on the fork. Evidence is
split by kind; the claim ceiling at the end is updated accordingly.

### Pinned runtime (gate 1)

- Reference runtime: LiteSVM 0.18.2 / solana-program-runtime 4.3.2, the exact
  versions in this repo's Cargo.lock (svm-runner). Agave's
  `translate_accounts_common` (program-runtime 4.3.2, cpi.rs) was read from the
  published crate source: instruction accounts are processed in meta order;
  duplicate instruction accounts are translated once (canonical); executable
  accounts bypass info translation; non-executable accounts are located by
  FIRST key match in the supplied AccountInfo array; no match is
  `MissingAccount`. Privilege escalation against the caller's canonical
  account is `PrivilegeEscalation`; PDA seeds valid for the caller program
  grant signer status.

### TESTED — LiteSVM differential (gate 1/6)

A no_std sBPF caller program performing a System transfer CPI (1,000 lamports,
case selected by instruction byte) was executed on the pinned LiteSVM
(harness + program + verbatim output preserved with the mission record):

    payee_initial_balance=2000000
    CASE 0: OK payee_balance=2001000 (ordinary order)
    CASE 1: OK payee_balance=2001000 (reordered infos — OLD MODEL FALSELY REJECTS)
    CASE 2: OK payee_balance=2001000 (extra unused info — OLD MODEL FALSELY REJECTS)
    CASE 3: ERR InstructionError(0, MissingAccount) payee_balance=2000000 (missing payee)
    CASE 4: OK payee_balance=2001000 (duplicate payee meta + reordered infos; exactly +1000)

So the runtime accepts reordered and extra infos, rejects a missing key, and
a duplicate instruction account aliases the canonical account (single credit).

### PROVEN — kernel-checked (gates 2–5)

All in `LeanSVM/Verify/CalleeLink.lean`; full workspace `lake build` exit 0
(193/193 jobs); `#print axioms` on every theorem below shows exactly
{propext, Classical.choice, Quot.sound}; zero `sorry`/`native_decide`.

- Canonical resolution: `resolveCpiInfo` (first key match), `resolveCpiInfos`,
  `cpiResolvedInfos`; one resolved mapping drives marshaling
  (`cpiCalleeAccSpecs`/`marshalCpiCalleeMem`), invocation, writeback
  (`commitCpiCalleeWritable`) and the return-data handler.
- New gate `cpiMetasResolveOk` (+ `cpiMetasResolveOk_eq_true_iff`): same
  seed/meta bounds as before; every meta must resolve by key and must not
  escalate writable/signer privileges over the RESOLVED account (PDA seeds
  still authorize). Both handlers gate on it; failure still returns `(1, mem)`
  / `none` (rollback shape unchanged).
- Rejections (replacing the false positional claims, which are deleted):
  `calleeLinkedCpiHandler_rejects_of_missing_key`,
  `calleeLinkedCpiHandler_rejects_of_writable_escalation_at`,
  `calleeLinkedCpiHandler_rejects_of_signer_escalation_at` — all stated
  against the resolved account.
- Duplicates: first occurrence gets the canonical spec; later occurrences get
  `cpiDupAccSpec` (8-byte slot, byte 0 = first-occurrence index, dataLen 0) —
  `marshalCpiCalleeState_valid_input` proves `ValidSerializedInput` including
  dup slots; `commitCpiCalleeWritableGo` SKIPS dup specs, so a duplicate
  snapshot is never independently committed; writeback readback theorems
  (`commitCpiCalleeWritable_data_byte`, `_data_u64`, `_lamports_u64`) are
  stated for first-occurrence slots.
- Keys: `cpiMetasResolveOk_keys_eq` — marshaled spec keys equal the decoded
  meta keys in order and count, for canonical and dup slots alike.
- Invariance on the unique-key domain: `resolveCpiInfos_eq_of_infos_subset`
  (resolution is unchanged when the info set grows to a unique-key superset),
  with corollaries `cpiResolvedInfos_eq_of_perm`,
  `cpiResolvedInfos_eq_of_extra_infos`, `cpiMetasResolveOk_of_infos_subset`.
- Canonical bridge: `cpiMetasResolveOk_of_cpiMetasMatchInfos_of_nodup` — on
  the unique-key domain the old positional gate implies the new gate, so
  legacy positional consumers keep a discharge path. `cpiMetasMatchInfos` and
  its iff characterization are retained as true statements about the
  positional predicate (the fixture characterizes them).

### TESTED — regression suites

- `lake env lean tests/cpi/CalleeResolution.lean`: exit 0 (after repairing a
  parse error in the staged fixture: `meta` is a reserved token in Lean
  4.36.0; the binder was renamed `meta` → `mkMeta`, claims unchanged).
- `./scripts/build-and-test.sh`: exit 0 — all 8 formally verified programs +
  LiteSVM parity + Rust benchmarks PASS.

### UNVERIFIED / open

- Percolator Proof D re-verification against the corrected model is NOT
  complete. Proof D (`Percolator/Verify/ProofD_CalleeLinkedModules.lean`)
  imports this module and will need re-checking; a scratch build of the
  audit tree against the fixed lean-svm currently stops earlier, in
  `Percolator/Verify/T11InsuranceModule.lean` (a `sysGetClock` proof,
  unrelated to CPI), which also needs resolution before Proof D itself can
  be re-elaborated. No percolator files were modified.
- Executable-account bypass and supplied-pointer validation (gate 2's second
  half) are modeled only to the extent the pre-existing model did: resolved
  accounts are located among the supplied infos exactly as before for
  executables (they are part of `inv.infos` when supplied). No new claim.
- Handler behavior is compared to LiteSVM only for the five differential
  cases above (transfer CPI); a general handler-vs-runtime equivalence is
  not claimed.

### Updated claim ceiling

The discrepancy is confirmed by runtime execution (above), the corrected
model is implemented and kernel-checked as itemized under PROVEN, and the
suites under TESTED pass. Nothing here claims a validator vulnerability, a
proof-kernel flaw, or full Agave equivalence. Keep separate from upstream
PQ PR #37.
