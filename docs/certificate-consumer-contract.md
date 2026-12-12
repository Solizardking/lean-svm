# Certificate consumer contract (research draft)

Base: lean-svm `62a09df7121d72c3836d3553fc47a4124a79edb1`.
Downstream reference: percolator-lean `94ae35bf6a413c55262678b31c09b7a208037b09`.
The downstream Lake dependency remains pinned to `b8f100f8ae480a52987f51c9cdc3a2f1125e2276`; do not silently repin it.

## Existing upstream work

- `LowerSource.checkMonoProgram_sound`: source well-formedness, not semantic lowering correctness (#69).
- `LowerObservation.ObsEq`, `IRHalts_deterministic`: observation and halting relation.
- `CertifiedEmission.certified_emission_exact`: exact certified emission, not generic entrypoint semantics.
- `CertificateEncoding.decode_encode` and `encodeManifest_injective`: wire encoding results, not certificate validity.
- `CertificateSHA256.sha256_size`: digest length.

## Proposed incremental contribution

`CertificateConsumer.lean` separates decoding from caller-selected version, entrypoint identity, and exact digest matching. The checker does not interpret certificate versions, accept lower/optimization/allocation certificates, attest origin, or prove bytecode refinement. Empty opaque fields remain legal in the wire codec. A semantic certificate checker must separately validate every required field.

Validation command: `lake build LeanSVM.Compiler.CertificateConsumer`. The module is a standalone research draft; no successful kernel check is claimed until run.

## Remaining obligations

1. #69: establish source-to-IR semantic correspondence, with explicit observation boundary and termination/fault conditions. Source AST well-formedness alone is insufficient.
2. #70: connect source observation, optimized IR, machine execution and serialized ELF loading; validate actual certificate payloads, not merely their digests. Bind the exact entrypoint and byte array to the resulting theorem.
3. #105: for each downstream program establish dispatcher-level properties, compose via the checked execution relation, and record remaining runtime premises. Start with percolator, oracle_adapter, reward_module, insurance_module, oracle_amm_matcher and percolator_vault. Preserve the current downstream compiler pin until integration testing supports an upgrade.

No deployment, formal certificate, or production proof claim follows from the consumer check alone.
