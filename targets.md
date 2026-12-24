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

## Scope and assumptions

The entries above correspond to statements in *Local Smith forms for two cyclic shifts and modular Ducci systems*. Each target has its own proof in Solution.lean. Totals, Support and Splitting extend the preprint's description of the formal verification in Section 9.

- Proposition 7.1 includes all prime powers, the time-zero convention and both stabilization cases.
- Proposition 8.1 includes every positive modulus and length, first entry, least period, divisor inversion, both marginal totals, the full total, independence for a uniform start, and the mixed-modulus example. The all-modulus return factors are the fixed counts at the prime powers.
- Theorem 8.2 includes the closed formulas, support and total over the dyadic table. Corollary 8.3 has an unconditional numerical criterion. The separate least-common-multiple criterion assumes the stated product of orbit factors at divisors of the tested period. No assertion identifies these factors with all actual Ducci return systems.
- For Theorem 1.1 the global input is a determinant-compatible family of matrices over the residue rings, with additive coefficient coordinates, reduction maps, a field at level one and separated root systems there. The conclusion constructs compatible lifts, tests signs at all positive precisions, counts kernels of the original two cyclic shifts, and identifies the list for any diagonal presentation at all positive precisions. Construction of the coefficient tower and of general Smith coordinates is outside this claim.
- Corollary 1.2 covers the time bijection and recovery from truncated sums. Theorem 3.2 covers the finite trace algorithm and the list step and its reversal given kernel recurrences. The critical initial values and the full tangent classification remain outside the selected statements.
- In Section 4 the input consists of records or digit maps. The construction from polynomial coefficients and passage to the unlabelled lists remain outside the selected statements.
- In Section 5 the two divisibility tests take the Frobenius divisibility relations as input. They do not establish the general return Smith forms, the sharp uniform bound, or its periods.

## Local verification

The independent Challenge uses seven Mathlib imports. Each declared theorem has a statement placeholder. The Solution imports the proof modules. A local Lean check compares the declaration types and reachable definition bodies, with universe parameters normalized, and a separate axiom check prints the dependencies of every selected theorem. These checks do not constitute an official Palomar preflight.
