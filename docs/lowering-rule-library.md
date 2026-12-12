# CLAWD lowering rule library — research draft

Based on upstream 056fce6b6c7dd7d995b5863076e895a6f9fea22e. Uses LowerCertificate.RuleSound and NodeSimulation.

The first checker recognizes a top-level scalar return with a singleton
source-to-register binding, matching IR terminator, exact end-of-block
position, return rule tag, and depth zero. Its theorem discharges
NodeSimulation for every accepted node, rather than taking NodeSimulation
as a hypothesis. The witness and three rejection tests are written, not
yet kernel-verified. It is not a complete certificate validator.

The earlier scalar reference checker remains on its own branch; no
unverified scalar proof is imported. This is not an integration into
--certify. The production driver and downstream pins are unchanged.
Remaining work includes literal binding, scalar operations, conversions,
branches, division/modulo, join points, helper calls, error propagation,
memory/stack semantics and a production certificate generator/checker.
