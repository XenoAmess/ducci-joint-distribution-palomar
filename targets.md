# Theorem 3.2 on critical depth and the two examples

| Scope | Comparator target | Main proof dependencies |
| --- | --- | --- |
| Existence and uniqueness for all divisibility tests | DucciClaims.depthUnique | Ducci.CyclotomicDepth.valuation_test |
| A characteristic zero domain with a primitive root | DucciClaims.depthCyclotomic | Ducci.CyclotomicDepth.domain, Ducci.CyclotomicDepth.char_zero, Ducci.CyclotomicDepth.root_primitive |
| Power basis and p-adic completeness | DucciClaims.depthBasis | Ducci.CyclotomicDepth.power_basis, Ducci.CyclotomicDepth.complete_digits |
| Primitive evaluation by partial sums | DucciClaims.depthPrimitiveEvaluation | Ducci.CyclotomicDepth.primitive_evaluation |
| Independence of the chosen primitive root | DucciClaims.depthPrimitiveOrder | Ducci.CyclotomicDepth.primitive_order |
| Every maximizing twist in the normalized matrix theorem | DucciClaims.depthTangentMatrix | Ducci.CyclotomicDepth.tangent_matrix |
| Balanced critical list and the strict inequality case | DucciClaims.depthCriticalProfile | Ducci.CyclotomicDepth.critical_profile |
| All finite boundary depths and infinity | DucciClaims.depthBoundaryExample | Ducci.CyclotomicDepth.boundary_example |
| The order-seven contact at three | DucciClaims.depthTernaryExample | Ducci.CyclotomicDepth.ternary_example |
| Comparison with the ordinary recurrence | DucciClaims.depthTernaryOrdinary | Ducci.CyclotomicDepth.ternary_ordinary |
| Polynomial symbols for the boundary family | DucciClaims.depthBoundarySymbol | Ducci.CyclotomicDepth.boundary_symbol |
| Polynomial symbol for the ternary example | DucciClaims.depthTernarySymbol | Ducci.CyclotomicDepth.ternary_symbol |
| Normalization of the scalar return | DucciClaims.depthSymbolRoot | Ducci.CyclotomicDepth.symbol_root |
| Normalization and infinite order | DucciClaims.depthNormalization | Ducci.CyclotomicDepth.valuation_parameter, Ducci.CyclotomicDepth.valuation_prime, Ducci.CyclotomicDepth.valuation_infinite |
| Product and sum rules | DucciClaims.depthArithmetic | Ducci.CyclotomicDepth.valuation_mul, Ducci.CyclotomicDepth.valuation_add |
| Finite tests for the critical order | DucciClaims.depthFiniteTests | Ducci.CyclotomicDepth.depth_iff, Ducci.CyclotomicDepth.valuation_iff |
| Balanced exponents for a cyclotomic quotient | DucciClaims.depthBalanced | Ducci.CyclotomicDepth.balanced_from_evaluation |
| Twists at congruent indices | DucciClaims.depthTwistChoice | Ducci.CyclotomicDepth.twist_value, Ducci.CyclotomicDepth.twist_choice |
| Ordinary order at the origin | DucciClaims.depthOriginTest | Ducci.CyclotomicDepth.origin_test, Ducci.CyclotomicDepth.origin_one |
| Boundary profiles at every admissible order | DucciClaims.depthBoundaryProfile | depthBoundaryExample, depthCriticalProfile |
| Failure of the ordinary prediction at precision four | DucciClaims.depthTernaryDiscrepancy | depthTernaryExample, depthTernaryOrdinary |

## Scope

The coefficient ring is the inverse limit of a tower of finite free extensions with a field as residue ring. The cyclotomic ring is the quotient by the explicit shifted geometric sum. Its distinguished parameter is the class of X, so 1+X has exact order p^(s+1). The target `depthUnique` proves the existence and uniqueness of the order satisfying all divisibility tests. The targets `depthNormalization` and `depthArithmetic` identify the orders of X, p, products and zero, and give the lower bound for sums. The target `depthFiniteTests` identifies this order with the finite unit-times-power tests.

The target `depthPrimitiveEvaluation` constructs a series value by partial-sum congruences for every coefficient homomorphism into a domain containing a primitive root. The target `depthPrimitiveOrder` adds separation by powers of the root minus one and recovers all divisibility tests for any such value.

The input of `depthTangentMatrix` is a normalized matrix over the inverse limit. The hypotheses concern its reduced determinant, including the simple time derivative and rational tangent. The implicit branch is produced first. For each positive spatial exponent, the output describes all maximizing twists, their common seed lists, and the kernel profile for every temporal exponent at least as large. The target `depthCriticalProfile` starts from an individual maximizing twist when the order at the origin is one. It gives the balanced critical list and the forced depth above the boundary. The order in both targets is calculated by the same characteristic-zero divisibility tests.

The boundary family realizes every allowed finite depth, including the endpoint, as well as infinity. The target `depthBoundaryProfile` gives its profiles at all admissible orders. For p = 3 and the branch 4 + X^7, the actual list has two entries equal to four. The ordinary first step would give three. At precision four the true kernel size is 3^(27f), strictly below the predicted 3^(28f). The two symbol targets and `depthSymbolRoot` exhibit polynomial returns realizing the branches.

## Local verification

Challenge imports only Mathlib modules. Solution imports CyclotomicDepth. The solution identifies the geometric sum with the chosen cyclotomic factor and proves that the explicit divisibility tests agree with the internal valuation. Strict checks the exact declaration types. Raw also compares shared definitions in the claims namespace. Compare checks normalized types and definition bodies. Audit lists the axioms of each solution target. The receipt records the source and object hashes, direct imports, commands and log hashes. Official Palomar preflight is separate.
