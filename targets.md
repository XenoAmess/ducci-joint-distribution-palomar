# Recovering Smith exponents, integral invariant factors and Wendt matrices

| Scope | Comparator target | Main proof dependencies |
| --- | --- | --- |
| The unique coefficient-fixing substitution | DucciClaims.baseFrobenius | Ducci.BaseRecovery.frob_coeff, Ducci.BaseRecovery.frob_X |
| Integral division and uniqueness | DucciClaims.baseDelta | Ducci.BaseRecovery.delta_eq, Ducci.BaseRecovery.delta_unique, Ducci.BaseRecovery.cancel_mul |
| Precision after any number of iterations | DucciClaims.basePrecision | Ducci.BaseRecovery.precision |
| All local tables exist with integral coordinates and all finite kernel sizes | DucciClaims.basePrimeProfile | Ducci.BaseRecovery.all_profiles |
| The positive base list exists and is unique up to permutation | DucciClaims.baseListExists | basePrimeProfile, Ducci.Grid.nonunit_mass, Ducci.OddReturn.IsBase.perm |
| Exact iteration supplies valid inputs at every precision | DucciClaims.baseInputExists | Ducci.BaseRecovery.digit_succ, Ducci.BaseRecovery.reduce_repr |
| Precision independence for arbitrary choices of representatives | DucciClaims.baseInputIndependence | Ducci.BaseRecovery.finite_precision |
| Every finite calculation counts the exponents above each threshold | DucciClaims.baseGcdDegrees | Ducci.BaseRecovery.finite_precision, Ducci.BaseRecovery.formula |
| Multiplicities, stopping test and eventual termination at every adequate precision | DucciClaims.baseTermination | Ducci.BaseRecovery.recover, Ducci.BaseRecovery.finite_precision |
| Sections exist and evaluation commutes with the unramified Frobenius | DucciClaims.baseEvaluation | Ducci.BaseRecovery.frob_eval, Ducci.BaseRecovery.loss_test, Ducci.BaseRecovery.sequence_test |
| Cancellation in a translated tame power | DucciClaims.baseTranslation | Ducci.BaseRecovery.translated_dvd |
| Successive gcds express the intersection of the residue zero sets | DucciClaims.baseRootTest | Ducci.BaseRecovery.chain_test, Ducci.BaseRecovery.chain_dvd |
| Common roots have orders three and six | DucciClaims.baseCommonRoots | Ducci.BaseRecovery.common_root, Ducci.BaseRecovery.cubic_orders |
| The monic gcd in characteristic zero | DucciClaims.baseFieldGcd | Ducci.BaseRecovery.common_monic, Ducci.BaseRecovery.common_degree, Ducci.BaseRecovery.field_gcd |
| The integral gcd and both reduced polynomials | DucciClaims.baseIntegralGcd | Ducci.BaseRecovery.integer_gcd, Ducci.BaseRecovery.spatial_eq, Ducci.BaseRecovery.temporal_eq |
| Exact sequence for cancelling a common monic factor | DucciClaims.baseExactSequence | Ducci.BaseRecovery.quotient_exact |
| Cyclic words give the monic multiplication problem | DucciClaims.baseCyclic | Ducci.BaseRecovery.cyclic, Ducci.BaseRecovery.cyclic_step |
| A unique power basis determines the reduced resultant | DucciClaims.basePowerCoordinates | Ducci.BaseRecovery.coordinates |
| Rank and number of zero invariant factors | DucciClaims.baseRank | Ducci.BaseRecovery.diagonal_rank |
| The absolute reduced resultant is the product of all nonzero entries | DucciClaims.baseResultantProduct | Ducci.BaseRecovery.resultant_product |
| Exponent profile induced by every integral diagonal | DucciClaims.baseDiagonalProfile | Ducci.BaseRecovery.diagonal_profile |
| Sorted finite exponents at each prime | DucciClaims.baseSorted | Ducci.BaseRecovery.sorted_exponents |
| Reconstruction from the primes of the reduced resultant alone | DucciClaims.baseCandidatePrimes | baseResultantProduct, Ducci.BaseRecovery.diagonal_rank, Ducci.BaseRecovery.sorted_exponents, Ducci.BaseRecovery.coordinate_product |
| Canonical integer reconstruction for all positive lengths and times | DucciClaims.baseIntegerRecovery | Ducci.BaseRecovery.integer_formula, basePowerCoordinates, basePrimeProfile |
| Binomial formula for arbitrary integral iterates | DucciClaims.baseBinomial | Ducci.BaseRecovery.binomial |
| All entries of the Wendt circulant | DucciClaims.baseWendt | Ducci.BaseRecovery.wendt_entry |
| Smith coordinates for every square integral additive map | DucciClaims.baseSmithExistence | Ducci.IntegerSmith.integer_coordinates |
| Existence of ordered integer coordinates for every return | DucciClaims.baseReturnSmith | Ducci.IntegerSmith.return_diagonal |
| Complete singularity criterion for the integral return | DucciClaims.baseSingularity | Ducci.IntegerSmith.return_injective |
| Unconditional integer Smith reconstruction and reduced resultant product | DucciClaims.baseReconstructed | Ducci.IntegerSmith.reconstructed |
| The full Wendt action and singular orders | DucciClaims.baseWendtAction | Ducci.WendtCases.wendt_action, Ducci.WendtCases.singular, baseSingularity |
| The correction polynomial has no exceptional rational points | DucciClaims.baseCorrectionEleven | Ducci.WendtCases.E_factor, Ducci.WendtCases.no_rational |
| Degree twenty-nine gcd and the monic sextic factor | DucciClaims.baseWendtFactors | Ducci.WendtCases.sixth_degree, Ducci.WendtCases.sixth_orders, Ducci.WendtCases.gcd_degree |
| Integral division by eleven and a coprime next digit | DucciClaims.baseWendtDigit | Ducci.WendtCases.numerator_eq, Ducci.WendtCases.quotient_mod, Ducci.WendtCases.digit_bezout |
| The sharp bound at eleven and the first two levels | DucciClaims.baseWendtSharp | Ducci.WendtCases.sharp |
| The singular Wendt matrix of order sixty with all multiplicities | DucciClaims.baseWendtSixty | Ducci.WendtCases.singular_sixty, Ducci.WendtCases.multiplicities |

## Scope

The targets cover the polynomial gcd algorithm, termination and integral reconstruction in lines 1366–1410 of the manuscript, and the Wendt formula and order-sixty calculation in lines 1500–1518. The independent order-six example following those paragraphs lies outside this group.

The p-adic coefficient ring is represented by compatible residues. The targets `baseFrobenius` and `baseDelta` specify unique operators by their equations. The valuation tests include cancellation, the action of Frobenius on a lifted root, the one-step loss and its iterates, and preservation of zero. In `baseGcdDegrees` and `baseTermination` the prime is odd and the two positive base lengths are prime to it. The polynomial input can be any set of representatives consistent at the indicated precisions. Index i of the run is level i+1. The terminal degree is two for a spatial length divisible by three and time divisible by six, and zero otherwise.

The target `basePrimeProfile` provides both integral coordinates and kernel counts at every precision for every prime. The target `baseSmithExistence` constructs integral Smith coordinates for every endomorphism of a finite-rank free abelian group in standard coordinates. The proof takes a smallest nonzero absolute entry among all changes of basis, establishes divisibility by Euclidean remainders, then eliminates and recurses on the remaining rank. The targets `baseReturnSmith` and `baseReconstructed` consequently require no supplied diagonal. The absolute resultant uses multiplication by the second reduced polynomial in the explicit power basis modulo the first. Given any Smith coordinates, `baseCandidatePrimes` needs profile information only at the prime divisors of that resultant. The zero count and injectivity test include every singular order.

The Wendt targets include the entry formula, action, singularity when six divides the order, the sextic at eleven, its correction quotient and coprime next digit, the degree of the spatial and temporal gcd, and the sharp uniform bound. The order-sixty table includes all four multiplicities and its integral changes of coordinates. The bound counts only finite entries.

## Local verification

Challenge imports only Mathlib modules. Solution imports IntegerSmith and WendtCases, each built on BaseRecovery. Strict checks exact declaration types. Raw also checks shared definition bodies in the claims namespace. Compare checks normalized types and definition bodies. Audit lists all solution target axioms. The receipt identifies the reused modules and records direct imports, hashes, commands and logs. Official Palomar preflight is separate.
