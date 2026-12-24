# Comparison scope

| Paper | Comparator target | Proof dependencies used by the wrapper |
| --- | --- | --- |
| Proposition 8.1, joint counts from the two return lists | DucciClaims.jointFromSmithLists | Ducci.joint_from_smith_lists |
| Section 6, compatible diagonalization at the base orders | DucciClaims.factorsShortSmith | Ducci.JointFactors.short_spec |
| Section 6, positive part of the base Smith list | DucciClaims.factorsBase | Ducci.JointFactors.base_spec |
| Section 6, base after removing prime powers | DucciClaims.factorsShortBase | Ducci.JointFactors.short_base |
| Section 6, independence from the chosen base presentation | DucciClaims.factorsPermutation | Ducci.JointFactors.odd_rows_perm |
| Section 6, integral coordinates and the kernel profile | DucciClaims.integralRows | Ducci.JointFactors.integral_rows |
| Section 6, linear coordinates compatible with reduction | DucciClaims.compatibleRows | Ducci.JointFactors.compatible_rows |
| Section 6, product of truncated prime powers | DucciClaims.factorsMass | Ducci.JointFactors.product_mass |
| Section 6, fixed counts over a prime power | DucciClaims.factorsPrimeReturns | Ducci.JointFactors.prime_returns |
| Section 6, both products at an arbitrary modulus | DucciClaims.factorsGlobalCounts | Ducci.JointFactors.global_counts |
| Section 6, the initial pair of the zero word | DucciClaims.factorsOrigin | Ducci.JointFactors.origin |
| Section 6, existence of simultaneous splitting systems | DucciClaims.factorsSetup | Ducci.OrbitSupport.setup_exists |
| Section 6, coprimality of the translated order | DucciClaims.factorsCoprime | Ducci.OrbitSupport.Setup.base_coprime |
| Section 6, positivity of a finite depth | DucciClaims.factorsDepth | Ducci.OrbitSupport.Setup.depth_pos |
| Section 6, equality of the Smith and orbit products | DucciClaims.factorsOrbitProduct | Ducci.JointFactors.orbit_product |
| Section 6, the contribution of each binary root | DucciClaims.factorsBinaryMass | Ducci.JointFactors.binary_root_mass |
| Section 6, fixed counts over the binary field | DucciClaims.factorsBinaryField | Ducci.JointFactors.binary_field |
| Section 6, odd part and power of two | DucciClaims.factorsBinaryParts | Ducci.JointFactors.binary_parts |
| Section 6, doubling both length and time | DucciClaims.doubleBoth | Ducci.JointFactors.double_both |
| Section 6, doubling the length at odd time | DucciClaims.doubleOdd | Ducci.JointFactors.double_odd |
| Section 6, odd least periods after doubling | DucciClaims.doubleOddExact | Ducci.JointFactors.double_odd_exact |
| Section 6, least periods after doubling at every positive time | DucciClaims.doubleExact | Ducci.JointFactors.double_exact |
| Proposition 7.1, one-based indexing of the individual entries | DucciClaims.individualIndex | Ducci.JointFactors.individual_index |
| Proposition 7.1, partition into logarithmic intervals | DucciClaims.splitTailGroups | Ducci.JointFactors.split_groups |
| Proposition 7.1, residue representatives after truncation | DucciClaims.clippedResidue | Ducci.JointFactors.clipped_residue |
| Proposition 7.1, residue representatives in the interval | DucciClaims.tailResidueCount | Ducci.JointFactors.residue_count |
| Proposition 7.1, floor quotient interpreted as a residue count | DucciClaims.tailResidueTerm | Ducci.JointFactors.residue_term |
| Proposition 7.1, sum of all clipped residue counts | DucciClaims.tailResidueTotal | Ducci.JointFactors.residue_total |
| Proposition 7.1, grouped contribution at every precision | DucciClaims.groupedFloor | Ducci.JointFactors.grouped_floor |
| Proposition 7.1, width of all lower groups and the initial term | DucciClaims.lowerWidth | Ducci.JointFactors.lower_width |
| Proposition 7.1, increment of the grouped formula | DucciClaims.groupedIncrement | Ducci.JointFactors.grouped_increment |
| Proposition 7.1, individual entries give the tail exponent | DucciClaims.floorTail | Ducci.JointFactors.floor_tail |
| Proposition 7.1, kernel count for every even length | DucciClaims.floorKernel | Ducci.JointFactors.floor_kernel |
| Proposition 8.1, value at zero | DucciClaims.factorsMoebiusZero | Ducci.divisorMoebius_zero |
| Proposition 8.1, value at one | DucciClaims.factorsMoebiusOne | Ducci.divisorMoebius_one |
| Proposition 8.1, divisor sums | DucciClaims.factorsMoebiusSum | Ducci.divisorMoebius_sum |
| Proposition 8.1, uniqueness from divisor sums | DucciClaims.factorsMoebiusUnique | Ducci.divisorMoebius_unique |
| Proposition 8.1, integer inversion at positive periods | DucciClaims.factorsExact | Ducci.exact_from_moebius |
| Proposition 8.1, partial sums of the height contributions | DucciClaims.factorsPartial | Ducci.entry_partial_sum |
| Proposition 8.1, stationary kernel count at every modulus | DucciClaims.factorsSaturated | Ducci.kernel_saturated_all |
| Proposition 8.1, total of the height contributions | DucciClaims.factorsHeightTotal | Ducci.entry_total_all |
| Proposition 8.1, vanishing above the last height | DucciClaims.factorsPastHeight | Ducci.entry_above_saturation |
| Proposition 8.1, vanishing outside the period interval | DucciClaims.factorsPastPeriod | Ducci.exact_outside |
| Proposition 8.1, partition of periodic points | DucciClaims.factorsPeriodic | Ducci.periodic_card |
| Proposition 8.1, periodic points times the stationary kernel size | DucciClaims.factorsPeriodicMass | Ducci.tailMass_mul_periodic |
| Proposition 8.1, sum of the exact period counts | DucciClaims.factorsPeriodTotal | Ducci.exact_total_all |
| Proposition 8.1, total over all heights and periods | DucciClaims.factorsJointTotal | Ducci.joint_total_all |
| Proposition 8.1, unique pair for each labelled word | DucciClaims.factorsUniquePair | Ducci.hasPair_existsUnique |
| Proposition 8.1, the full range of possible pairs | DucciClaims.factorsPairBounds | Ducci.hasPair_bounds |
| Proposition 8.1, distribution of the preperiod | DucciClaims.factorsEntryProbability | Ducci.uniform_entry |
| Proposition 8.1, distribution of the period | DucciClaims.factorsPeriodProbability | Ducci.uniform_period |
| Proposition 8.1, independence for a uniform start | DucciClaims.factorsIndependence | Ducci.uniform_independent |
| Proposition 8.1, divisibility and number of cycles | DucciClaims.factorsCycles | Ducci.JointFactors.cycle_formula |
| Proposition 8.1, number of starts with prescribed component periods | DucciClaims.factorsMixedProduct | Ducci.JointFactors.mixed_product |
| Example after Proposition 8.1, fixed counts modulo three | DucciClaims.tripleModuloThree | Ducci.ternary_triple_returns |
| Example after Proposition 8.1, fixed counts modulo four | DucciClaims.tripleModuloFour | Ducci.mod_four_triple_returns |
| Example after Proposition 8.1, fixed counts modulo twelve | DucciClaims.tripleModuloTwelve | Ducci.mod_twelve_triple_returns |
| Example after Proposition 8.1, the exact count and the product of exact counts | DucciClaims.tripleExactSix | Ducci.mod_twelve_exact_six |
| Example after Proposition 8.1, height one and period six | DucciClaims.tripleJointSix | Ducci.mod_twelve_joint_six |
| Example after Proposition 8.1, least common multiple of the two component periods | DucciClaims.factorsCrtPeriod | Ducci.exactPeriod_crt |
| Example after Proposition 8.1, existence of a mixed pair of periods two and three | DucciClaims.tripleMixedPair | Ducci.mod_twelve_mixed_pair |
| Example after Proposition 8.1, six mixed starts and a deficit of 138 | DucciClaims.tripleMixedCounts | Ducci.JointFactors.mod_twelve_pairs |
| Theorem 8.2, evaluation of the two tail factors | DucciClaims.costTail | Ducci.CellCost.Expr.eval_tail |
| Theorem 8.2, evaluation of the two binary exponents | DucciClaims.costExponent | Ducci.CellCost.Expr.eval_exponent |
| Theorem 8.2, evaluation of the column factor | DucciClaims.costColumn | Ducci.CellCost.Expr.eval_column |
| Theorem 8.2, evaluation on labelled words | DucciClaims.costCell | Ducci.CellCost.Expr.eval_cell |
| Theorem 8.2, integer operation count for the expression | DucciClaims.costOperations | Ducci.CellCost.Expr.work_cell |
| Theorem 8.2, the stated work bound with the odd part and valuation supplied | DucciClaims.linearCell | Ducci.CellCost.linear_cell |

## Scope and assumptions

The targets cover every theorem in JointFactors.lean and supporting results from Totals.lean and OrbitSupport.lean in *Local Smith forms for two cyclic shifts and modular Ducci systems*. Each row identifies the original theorem used in Solution.lean. Some auxiliary results on normalization and orbit records also appeared in previous batches.

- **Proposition 8.1.** `jointFromSmithLists` gives the joint count for positive modulus and length, arbitrary nonnegative height and positive return time. It uses the difference of successive kernel sizes and divisor inversion of the return products. No Smith list, fixed count formula or splitting field is supplied as a hypothesis. The theorem includes the trivial modulus and the convention at height zero.
- **Return products.** `integralRows` supplies a diagonalization over the inverse limit and the profile of all kernel sizes. `compatibleRows` gives linear coordinates compatible with every reduction. The positive base list comes from a compatible diagonalization at the prime-free orders, chosen by classical choice. Its ordering does not affect the odd return multiset. An infinite exponent is encoded by `none`, a unit by `some 0`. `factorsGlobalCounts` gives both products over prime powers. `factorsOrbitProduct` identifies the return product with the product over the actual Frobenius orbits.
- **Doubling modulo two.** The two fixed-count identities cover doubling both arguments and doubling only the length at odd time. The exact-period targets give the odd-time equality and the divisor formula at every positive time.
- **Proposition 7.1.** The targets partition the individual exponents into logarithmic intervals and count clipped residue classes. The lower widths and the top group give the increment. For even length, `floorKernel` identifies the resulting formula with the kernel size at every positive height.
- **Totals and cycles.** The auxiliary claims establish normalization, uniqueness, the two marginals of a uniform start and their independence. The cycle count uses the range of the orbit map on points of least period. For length three modulo twelve, the exact count and the joint count at height one and period six are both 426. Multiplying the local exact counts gives 288. Six starts have component periods two and three.
- **Theorem 8.2.** `linearCell` proves correctness of a fixed expression and the bound of at most 100 times `s+1` integer operations, with the odd part and two-adic valuation of the return time already supplied. The work function charges a shift as one operation and charges both branches of a selection. The bound excludes bit complexity and the cost of decomposing the input.

## Local verification

Challenge.lean imports only Mathlib. Its placeholders occur exactly at the comparison targets. Solution.lean imports JointFactors. The independent recursion `factorMoebius` uses a proved decrease on proper divisors. Solution.lean proves `originalMoebius` by strong induction, identifying this function with `Ducci.divisorMoebius`. Every wrapper involving the recursion uses this equality before applying the named original theorem. The four constructions `factorTables`, `factorParam`, `factorData` and `factorRecord` use the proofs of existence, coprimality and positivity from this batch. Their equalities to the corresponding OrbitSupport constructions were checked by reflexivity.

The local checks compare the declaration types and reachable definitions and audit the axioms of every target. Official Palomar preflight and registration are separate steps.
