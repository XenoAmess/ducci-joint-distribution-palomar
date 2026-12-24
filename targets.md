# Proposition 4.5 on the independence of four observation types

| Scope | Comparator target | Main proof dependencies |
| --- | --- | --- |
| Factorization modulo eight | DucciClaims.fourCyclotomic | Ducci.seven_factorization |
| Integer coordinates for all signed evaluations | DucciClaims.fourSignedEvaluation | Ducci.FourExamples.signed_eval |
| Tests at precision two and three | DucciClaims.fourDivisibility | Ducci.FourExamples.test_depth |
| Six rows of signed depths | DucciClaims.fourSignedChecks | Ducci.FourExamples.checked |
| Frobenius on the six pairs | DucciClaims.fourOrbitCycles | Ducci.FourExamples.rotations |
| Common reduction of every row | DucciClaims.fourCommonReduction | Ducci.FourExamples.same_reduction |
| Threshold count at depth two | DucciClaims.fourThreshold | Ducci.FourExamples.threshold_two |
| Complete terminal lists | DucciClaims.fourTerminalComparison | Ducci.FourExamples.finite_comparison |
| Six complete profiles at all orders | DucciClaims.fourAllOrders | Ducci.FourExamples.all_orders |
| Scalar kernel counts at every precision | DucciClaims.fourScalarCounts | Ducci.FourExamples.scalar_count, Ducci.FourExamples.all_orders |
| Compatible linear changes at all finite precisions | DucciClaims.fourLinearSmith | Ducci.FourExamples.diagram.smith |
| Diagonalization at a given precision | DucciClaims.fourSmithAt | fourLinearSmith, Ducci.LinearSmithTower.level |
| Linear changes over the integral inverse limit | DucciClaims.fourIntegralSmith | Ducci.FourExamples.diagram.integral |
| Full and capped comparisons of any two rows | DucciClaims.fourCompareRows | Ducci.FourExamples.compare, Ducci.FourExamples.compare_truncated |
| Fixed pairs of rows from the proof | DucciClaims.fourExplicitWitnesses | fourCompareRows, Ducci.FourExamples.finite_comparison |
| Independence of all four observation types | DucciClaims.fourIndependentClasses | Ducci.FourExamples.integral_four_classes |

## Reading the targets

The six polynomials use integer coefficients in ascending degree order. Their common reduction is 1 + X. Each order pair has spatial length `7 * 2^s` and return time `7 * 2^r`. The indicators record whether s and r are positive, in that order.

The target `fourSignedChecks` verifies all 48 entries at the representatives (u, u³) and (u⁶, u²). The two triples in `pairs` are the Frobenius cycles. For every row and every order pair, `fourAllOrders` gives the kernel profile and identifies the six terminal entries with the signed data up to permutation. The target `fourScalarCounts` counts the kernel directly on scalar words at all precisions. The two Smith targets provide linear changes of coordinates over the compatible finite rings and over their inverse limit.

| Missing type | Rows that distinguish this type alone |
| --- | --- |
| 00 | 4 and 5 |
| 01 | 1 and 3 |
| 10 | 1 and 2 |
| 11 | 0 and 1 |

The explicit witnesses apply at every pair of orders in the selected class. The target `fourIndependentClasses` chooses both rows before quantifying over the orders. It includes the integral diagonalizations and the exact comparison both for complete lists and after capping at s+r+N for every N at least two.

## Verification

Challenge imports only Mathlib modules. Solution imports FourExamples. Strict and Raw compare declarations including their universe names. Raw checks shared definitions in the claims namespace. Compare normalizes universe names before testing types and definition bodies. Audit prints the axioms of each selected theorem. The local receipt records direct imports and hashes. Official Palomar preflight is separate.
