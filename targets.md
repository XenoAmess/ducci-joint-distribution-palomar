# Comparison scope

| Paper | Comparator target | Proof dependencies used by the wrapper |
| --- | --- | --- |
| Proposition 7.1 | DucciClaims.primeKernel | Ducci.kernel_prime_closed |
| Proposition 7.1 | DucciClaims.evenStabilization | Ducci.kernel_even_growth, Ducci.kernel_even_saturated |
| Proposition 7.1 | DucciClaims.oddStabilization | Ducci.kernel_odd_growth, Ducci.kernel_odd_saturated |
| Propositions 7.1 and 8.1 | DucciClaims.primeProducts | Ducci.kernel_full, Ducci.fixed_prime_factors |
| Proposition 8.1 | DucciClaims.jointProduct | Ducci.count_diff_all |
| Proposition 8.1 | DucciClaims.divisorRecursion | Ducci.fixed_divisor_sum, Ducci.exact_from_fixed |
| Proposition 8.1 | DucciClaims.cycleCount | Ducci.exact_cycle_count |
| Theorem 8.2 | DucciClaims.dyadicFactors | Ducci.tailCount_eq, Ducci.F_full, Ducci.columnCount_eq |
| Theorem 8.2 | DucciClaims.dyadicCell | Ducci.joint_closed |
| Theorem 8.2 | DucciClaims.dyadicSupport | Ducci.joint_support |
| Theorem 8.2 | DucciClaims.dyadicTotal | Ducci.joint_total |
| Proposition 8.1, inversion and totals | DucciClaims.moebiusInversion | Ducci.divisorMoebius, Ducci.divisorMoebius_zero, Ducci.divisorMoebius_sum, Ducci.exact_from_moebius, Ducci.divisorMoebius_unique |
| Proposition 8.1, inversion and totals | DucciClaims.factorTotals | Ducci.entry_total_all, Ducci.exact_total_all, Ducci.tailMass_mul_periodic |
| Proposition 8.1, inversion and totals | DucciClaims.jointTotal | Ducci.joint_total_all |
| Corollary 8.3, numerical criteria | DucciClaims.heightCriterion | Ducci.kernel_growth, Ducci.kernel_saturated_all, Ducci.height_support |
| Corollary 8.3, numerical criteria | DucciClaims.periodCriterion | Ducci.period_prime_test |
| Corollary 8.3, numerical criteria | DucciClaims.cellCriterion | Ducci.joint_prime_support |
| Proposition 8.1, starts and primes | DucciClaims.uniquePair | Ducci.hasPair_existsUnique, Ducci.hasPair_bounds |
| Proposition 8.1, starts and primes | DucciClaims.jointFromPrimeReturns | Ducci.divisorMoebius_unique, Ducci.joint_from_prime_power_returns |
| Proposition 8.1, independence and example | DucciClaims.uniformIndependence | Ducci.uniform_entry, Ducci.uniform_period, Ducci.uniform_independent |
| Proposition 8.1, independence and example | DucciClaims.coprimePeriods | Ducci.exactPeriod_crt |
| Proposition 8.1, independence and example | DucciClaims.mixedExample | Ducci.mod_twelve_exact_six, Ducci.mod_twelve_joint_six, Ducci.mod_twelve_mixed_pair |
| Corollary 8.3, from orbit factors to least common multiples | DucciClaims.orbitGrowth | Ducci.SupportOrbit.growth |
| Corollary 8.3, from orbit factors to least common multiples | DucciClaims.orbitCriterion | Ducci.joint_orbit_support |
| Theorem 1.1, local blocks | DucciClaims.unitBlock | Ducci.shift_block_unit |
| Theorem 1.1, local blocks | DucciClaims.signedLocalKernel | Ducci.signed_matrix_profile, Ducci.localEntries, Ducci.tower_mass_closed |
| Corollary 1.2, time coordinate and recovery | DucciClaims.timeBijection | Ducci.cyclicEquiv |
| Corollary 1.2, time coordinate and recovery | DucciClaims.recoverExponents | Ducci.truncMass_perm, Ducci.recover_with_rank |
| Theorem 1.1, the global two-shift action over a split residue grid | DucciClaims.gridProfile | Ducci.DigitCoordinates, Ducci.Grid.global_kernel_profile, Ducci.Grid.identifies_smith |
| Theorem 3.2, finite algorithm and list operations | DucciClaims.finiteAlgorithm | Ducci.DigitCoordinates, Ducci.kernel_algorithm, Ducci.KernelTrace.sound |
| Theorem 3.2, finite algorithm and list operations | DucciClaims.contactRecurrence | Ducci.KernelProfile.contact |
| Theorem 3.2, finite algorithm and list operations | DucciClaims.contactReverse | Ducci.contact_reverse |
| Theorem 5.3, divisibility tests for exceptional depths | DucciClaims.exceptionalDepth | Ducci.exceptional_depth |
| Theorem 5.3, divisibility tests for exceptional depths | DucciClaims.depthChain | Ducci.delta_chain |
| Theorem 4.4, observation of orbit records | DucciClaims.signedObservations | Ducci.signed_empty, Ducci.signed_minimum |
| Theorem 4.4, observation of orbit records | DucciClaims.signedRecovery | Ducci.signed_identifies |
| Theorem 4.4, observation of orbit records | DucciClaims.oddObservations | Ducci.odd_minimum |
| Theorem 4.4, observation of orbit records | DucciClaims.oddRecovery | Ducci.odd_identifies |
| Corollary 4.6, joint record frequencies given a digit map | DucciClaims.liftFrequencies | Ducci.lift_joint_card |
| Theorem 4.7, digit maps | DucciClaims.fullWeight | Ducci.full_weight_test |
| Theorem 4.7, digit maps | DucciClaims.digitBudget | Ducci.digit_budget |
| Theorem 4.7, digit maps | DucciClaims.digitIsometry | Ducci.translated_isometry |
| Theorem 5.3, finite rows of Theorem 5.2 | DucciClaims.uniformRows | Ducci.Uniform.uniform |
| Theorem 5.3, exceptional roots | DucciClaims.exceptionalRoots | Ducci.Uniform.Unramified.second, Ducci.Uniform.Unramified.cube_iff |
| Theorem 5.3, recurrence of the level polynomials | DucciClaims.nextPolynomial | Ducci.Uniform.Unramified.next_polynomial |
| Theorem 1.1, prime-field test | DucciClaims.primePair | Ducci.Grid.prime_pair |
| Theorem 1.1, logarithmic derivatives | DucciClaims.slopeCondition | Ducci.Grid.independentAt_iff |
| Corollary 1.2, scalar test | DucciClaims.scalarSlope | Ducci.Grid.scalar_slope |
| Theorem 3.2, critical contact at depth one | DucciClaims.criticalContact | Ducci.critical_endpoint, Ducci.criticalFactor, Ducci.criticalFactor_product |
| Theorem 3.2, ordinary contact given the initial list | DucciClaims.ordinaryContact | Ducci.ordinary_endpoint |
| Theorem 3.2, finite input lengths and step bound | DucciClaims.finitePrefixes | Ducci.kernel_algorithm_prefix |
| Table 1, exact cells, margins and support | DucciClaims.tableOne | Ducci.table_one, Ducci.table_one_support |
| Table 1, factors and adjacent examples | DucciClaims.tableFactors | Ducci.table_one_factors |
| Theorem 1.1, compatible matrices | DucciClaims.matrixSmith | Ducci.Grid.matrixAct_smith_profile |
| Theorem 1.1, integral input and all precisions | DucciClaims.integralSmith | Ducci.Grid.integral_grid, Ducci.Grid.Tower.slope_iff, Ducci.Grid.matrixAct_smith_profile, Ducci.Grid.levels_comp |
| Section 4, prescribed signed determinant records | DucciClaims.realizeRecords | Ducci.LiftRealization.Family.realize |
| Section 4, exact counts over all digit sections | DucciClaims.determinantLaw | Ducci.LiftRealization.Family.determinant_law |
| Section 4, converse from a divisibility event | DucciClaims.determinantTest | Ducci.LiftRealization.Family.determinant_test |
| Section 4, congruence-preserving determinant parametrization | DucciClaims.dividedBijection | Ducci.LiftRealization.Family.divided_bijection |
| Section 4, minimum coordinate selection | DucciClaims.minimumCoordinates | Ducci.LiftRealization.minimum_coordinates |

## Scope and assumptions

The entries above correspond to statements in *Local Smith forms for two cyclic shifts and modular Ducci systems*. Each target has its own proof in Solution.lean. The extra proof modules extend the preprint's description of the formal verification in Section 9.

- Proposition 7.1 includes all prime powers, the time-zero convention and both stabilization cases.
- Proposition 8.1 includes every positive modulus and length, first entry, least period, divisor inversion, both marginal totals, the full total, independence for a uniform start, and the mixed-modulus example. The all-modulus return factors are the fixed counts at the prime powers.
- Theorem 8.2 includes the closed formulas, support and total over the dyadic table. Corollary 8.3 has an unconditional numerical criterion. The separate least-common-multiple criterion assumes the stated product of orbit factors at divisors of the tested period. No assertion identifies these factors with all actual Ducci return systems.
- Theorem 1.1 has two versions. The first works over a given split tower. The integral version constructs a tower and all the required roots from the prime and the two prime-to-p factors. It takes a nonempty square matrix of bivariate polynomial symbols over the inverse limit of the prime-power residue rings, subject to the logarithmic derivative condition at residue zeros. The conclusions include a list, the signed depth test, kernel counts, and Smith coordinates at every finite precision. The coordinate maps in SmithCoordinates are bijections with a diagonal action. Their linearity and compatibility as maps between different precisions are outside that definition. The matrixSmith target also recovers such coordinates for arbitrary compatible matrices with a specified kernel profile.
- Corollary 1.2 includes the scalar slope criterion, time bijection and recovery from truncated sums. Theorem 3.2 covers the finite trace algorithm with prefix lengths, the list step and its reversal, ordinary contact given an initial kernel profile, and critical contact at depth one. The critical assertion assumes an odd prime, a nonzero constant term modulo the square and the stated order range.
- Section 4 includes the realization criterion, digit counts and a converse, a congruence-preserving parametrization and minimum coordinate selection. The determinant results take a family of signed matrices with a common residual differential as input. Constructing this family from polynomial coefficients and passing to unlabelled lists are separate questions.
- In Section 5 the two divisibility tests take the Frobenius divisibility relations as input. For primes at least five and the specified unramified data and splitting hypothesis, uniformRows gives the polynomial description, sharp bounds, equality tests and periods of the finite rows defined by the root counts. The connection to the general Ducci return system remains outside these targets.
- Table 1 includes exact cells, margins, support and factors.

## Local verification

The independent Challenge uses seven Mathlib imports and a placeholder for each target. Solution imports the proof modules. Strict.lean checks exact declaration types, including universe parameter names, and the reachable declarations outside the wrapper namespace. Compare.lean checks declaration types and definition bodies with universe parameters normalized, including shared wrapper definitions. Audit.lean reports the axioms of each theorem. The receipt records these local checks. Official Palomar preflight is separate.
