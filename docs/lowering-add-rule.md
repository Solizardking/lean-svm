# UInt64 addition node rule (research draft)

The checker uses upstream's LowerCertificate.RuleSound and NodeSimulation.
It accepts a deliberately narrow tail addition with both operands mapped
to scalar registers and an immediately following scalar-return node.
The actual IR suffix must be one add64 instruction with matching operands
and destination; source primitive shadowing, wrong operands, wrong
opcodes and incompatible successors are rejected. The witness uses x+x,
so its operands are symbolic rather than folded constants.

The theorem is written, not yet kernel checked. This does not establish
EntryRel, whole-program certificate generation, production IR acceptance,
general arithmetic or error/fault correspondence. The default compiler
and --certify path are unchanged.
