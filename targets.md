# Comparison scope

| Paper | Comparator target | Main proof dependencies |
| --- | --- | --- |
| Table 1, symmetry of the positive orders | DucciClaims.cubeSymmetry | Ducci.cube_symmetry |
| Corollary 4.3, complete and truncated observations | DucciClaims.observedLists | List.map_map |
| Corollary 4.3, cancellation of common rows | DucciClaims.cancelRows | Ducci.Grid.agrees_iff |
| Corollary 4.3, four or one representative orders | DucciClaims.representative | Ducci.Grid.orderType_le, Ducci.Grid.odd_type |
| Corollary 4.3, invariance of signed tests | DucciClaims.signedType | Ducci.Grid.signed_type |
| Corollary 4.3, invariance of terminal depths | DucciClaims.depthType | Ducci.Grid.depth_type |
| Corollary 4.3, arbitrary common unit deletion | DucciClaims.fourOrders | Ducci.Grid.four_orders |
| Corollary 4.3, integral matrices and finite caps | DucciClaims.integralRecovery | Ducci.Grid.integral_recovery, Ducci.Grid.Tower.slope_iff, Ducci.Grid.orderType_le, Ducci.Grid.odd_type |
| Corollary 4.3, identification of return lists | DucciClaims.listingReturn | Ducci.Grid.isListing_return |
| Corollary 4.3, return matrices and finite caps | DucciClaims.returnRecovery | integralRecovery, Ducci.Grid.isListing_return |
| Theorem 3.1, lower bound and smoothness | DucciClaims.localLower | Ducci.SlopeTest.local_lower |
| Theorem 3.1, three local kernel counts | DucciClaims.matrixLayers | Ducci.SlopeTest.matrix_layers |
| Theorem 3.1, deficit at a smooth zero | DucciClaims.localDeficit | Ducci.SlopeTest.local_deficit |
| Theorem 3.1, exchange of the two directions | DucciClaims.exchangeCount | Ducci.SlopeTest.exchange_count |
| Theorem 3.1, symmetric slope criterion | DucciClaims.symmetricSlope | Ducci.SlopeTest.symmetric_test |
| Theorem 3.1, multiplicities in the signed table | DucciClaims.tableCounts | Ducci.SlopeTest.table_counts |
| Theorem 3.1, global lower bound, test and deficit | DucciClaims.gridDeficit | Ducci.SlopeTest.grid_test, Ducci.SlopeTest.Verdict |
| Theorem 3.1, three equivalent conditions | DucciClaims.gridEquivalence | Ducci.SlopeTest.grid_equivalence |
| Theorem 3.1, direct test using two kernel counts | DucciClaims.precisionTwo | Ducci.SlopeTest.precision_two |
| Theorem 3.1, integral input with linear Smith coordinates | DucciClaims.integralTest | Ducci.Grid.Tower.exists_grid, Ducci.Grid.Tower.complete, Ducci.Grid.levels_det, precisionTwo, Ducci.Grid.matrixAct_smith_tower, Ducci.Grid.levels_comp, Ducci.smith_kernel_card, Ducci.Grid.matrixAct_limit_smith, gridEquivalence, gridDeficit, Ducci.Grid.limitEntry |
| Theorem 3.2, existence of a maximizing twist | DucciClaims.maxTwist | Ducci.bestTwist_exists |
| Theorem 3.2, unique order interval | DucciClaims.twistIndex | Ducci.twist_index |
| Theorem 3.2, contact from the determinant | DucciClaims.testContact | Ducci.BestTwist.determinant_contact |
| Theorem 3.2, existence of a compatible starting list | DucciClaims.blockProfile | Ducci.block_profile_exists |
| Theorem 3.2, implicit series and every maximizing twist | DucciClaims.tangentProfile | Ducci.rational_tangent_profile, Ducci.twistSeries, Ducci.criticalFactor, Ducci.twist_spec, Ducci.criticalFactor_product, Ducci.BestTwist.high_order, Ducci.high_contact_bounds, Ducci.TwistSeed.reverse, Ducci.exchangeTail, Ducci.contactStep, Ducci.raiseEntries |
| Theorem 3.2, normalized matrix without a given branch | DucciClaims.tangentMatrix | Ducci.rational_tangent_matrix, Ducci.twistSeries, Ducci.criticalFactor, Ducci.twist_spec, Ducci.criticalFactor_product, Ducci.BestTwist.high_order, Ducci.high_contact_bounds, Ducci.TwistSeed.reverse, Ducci.exchangeTail, Ducci.contactStep, Ducci.raiseEntries |
| Odd Ducci contact, affine slope | DucciClaims.affineDigit | Ducci.Grid.Tower.affine_digit |
| Odd Ducci contact, quadratic coefficient | DucciClaims.quadraticContact | Ducci.Grid.OddContact.quadratic |
| Odd Ducci contact, ternary divisibility | DucciClaims.ternaryDivisor | Ducci.Grid.OddContact.ternary_divisor |
| Odd Ducci contact, ternary roots | DucciClaims.ternaryRoots | Ducci.Grid.Tower.ternary_roots |
| Odd Ducci contact, ternary critical list | DucciClaims.ternaryProfile | Ducci.Grid.OddContact.ternary_profile |
| Odd Ducci contact, affine profile | DucciClaims.affineProfile | Ducci.Grid.Tower.branch_profile |
| Odd Ducci contact, interchange of axes | DucciClaims.shiftSwap | Ducci.Grid.OddContact.shift_swap |
| Odd Ducci contact, both orders at all positive precisions | DucciClaims.oddContact | Ducci.Grid.Tower.odd_contact |

## Scope and hypotheses

The targets refer to *Local Smith forms for two cyclic shifts and modular Ducci systems*. The last column identifies the lemmas used in the wrapper proofs. The local helpers cap and agree specify the observation and compare multisets by list permutation. The determinant is extended to the residue field using gridDet.

- The Table 1 entry is the symmetry of the dyadic exponent at positive spatial and temporal orders. The boundary cases use a different formula.
- Corollary 4.3 is stated for the original integral grid and for return matrices. The prime and both prime-to-p factors are given. The coefficient tower is an output. Equality of the reduced determinants and the slope test on the common reduction suffice. The input lists are specified by rank and kernel counts at every precision. A common number of units may be removed at each order. The return result identifies that number from the dimensions. The equivalences cover both complete lists and lists capped at s+r+N. Four tests suffice, with just the zero-order pair needed for odd primes.
- Theorem 3.1 includes local lower bounds and the equality condition forcing a simple derivative, the three kernel layers at a smooth zero, coordinate exchange, and the global deficit formula. The gridDeficit target needs kernel counts only at precisions 1, h+1 and h+2, where h is the difference of the orders. The gridEquivalence target takes a kernel profile at all precisions and compares the slope, the signed table and the two multiplicities. The precisionTwo criterion uses only the first two kernel counts at spatial and temporal order one. The combined integralTest target takes an integral matrix with no supplied extension field, roots, profile or smoothness. It produces the tower, full residue root systems, the two-precision criterion, and for every positive pair of orders a list with linear diagonalizing maps, all three equivalent statements and the exact deficit.
- Theorem 3.2 takes a compatible determinant family on a tower of digit reductions. At the residue zero it assumes a simple time derivative and a rational tangent. The matrix target constructs a compatible implicit series and then treats every positive spatial order. The profile target starts from the implicit series. Both include every maximizing twist, the common starting list, the critical list in both quotient orders, its balanced form at depth one, the equal-threshold rule at greater depth, and the final recurrence for every temporal order at least the spatial order. Cyclotomic depth is expressed by divisibility up to a unit modulo the factor of the spatial relation. The matrix conclusion measures the list by the kernel sizes at every positive precision.
- The odd Ducci specialization includes the quadratic coefficient, the ternary branch and the exchange of directions. The local kernel formula applies to either ordering of the two shifts under the stated root and depth hypotheses. It treats a single chart.

## Verification

Challenge imports only Mathlib. Solution imports the first-party proof modules. The files in this directory are a local comparison candidate. Strict checks the exact declaration types, including universe parameter names. Raw compares shared definitions inside the wrapper namespace as well. Compare also checks definition bodies with normalized universe names. Audit prints the axiom dependencies of every theorem in the comparator file. The receipt records the source and object hashes and direct imports. Official preflight is separate.
