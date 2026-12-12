# Lowering composition bridge (research draft)

Upstream base: 3d8ad4132d4fac1831ab191079d8f209bf5a4d02. Previous independently checked consumer/composition revision: 26d1547e6bc4f7696d9b88d7639d8fac8bd3e7fb. This branch copies those modules and adds adapters to the concrete MonoHalts, IRHalts and IRRun relations now upstream. The new declarations require a fresh kernel check on this base.

LowerRefines provides source-to-IR halting correspondence only. It is a premise, not an established validator result. Reverse refinement, faults, resource bounds, source extraction correctness and real ELF execution semantics remain separate obligations. CertifiedElf establishes image correspondence, not loader acceptance or execution. No issue closure or deployed-program certification is claimed.
