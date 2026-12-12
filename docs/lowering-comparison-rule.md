# Comparison rules (research draft)

Three production primitive/opcode pairs are covered by a narrow tail-node
checker: UInt64.decEq/eq, UInt64.decLt/ult, UInt64.decLe/ule. It recognizes
mapped scalar operands and a scalar-return successor. A proof of RuleSound
is supplied for each kind via the parameterized theorem. The result is a
canonical scalar Boolean (0 or 1). The checker rejects the wrong
instruction shape and shadowed primitive declarations. It does not yet
validate conditional branches, general live variable maps, or production
certificate generation. Kernel and production status remain pending.
