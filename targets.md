# Comparison scope

| Paper | Comparator target | Proof dependencies used by the wrapper |
| --- | --- | --- |
| Theorem 5.2, integral return at all positive lengths and times | DucciClaims.integralOddReturn | Ducci.OddReturn.integral_odd_return |
| Theorem 5.2, compatible linear coordinates at every precision | DucciClaims.oddSmith | Ducci.OddReturn.odd_smith |
| Theorem 5.2, positive Smith list at the base orders | DucciClaims.oddPositiveBase | Ducci.OddReturn.base_of_smith |
| Theorem 5.2, uniqueness of the positive multiset | DucciClaims.oddBaseUnique | Ducci.OddReturn.IsBase.perm |
| Theorem 5.2, independence of the ordering of the base list | DucciClaims.oddTablePermutation | Ducci.OddReturn.entries_perm |
| Theorem 5.2, base list from the lifted pairs | DucciClaims.oddBaseFromRoots | Ducci.OddReturn.base_isBase |
| Theorem 5.2, equation for a residue pair | DucciClaims.oddZeroPair | Ducci.OddReturn.pair_iff |
| Theorem 5.2, distinctness of the listed roots | DucciClaims.oddRootInjective | Ducci.OddReturn.inject |
| Theorem 5.2, uniqueness above a shared root | DucciClaims.oddPairProjection | Ducci.OddReturn.proj_inj |
| Theorem 5.2, bound on the number of shared roots | DucciClaims.oddZeroBound | Ducci.OddReturn.bounded |
| Theorem 5.2, degree of a selected divisor | DucciClaims.oddCountGcd | Ducci.OddReturn.count_gcd |
| Theorem 5.2, degree formula for all shared roots | DucciClaims.oddSharedRoots | Ducci.OddReturn.count_M |
| Theorem 5.2, degree formula for the rational roots | DucciClaims.oddRationalRoots | Ducci.OddReturn.count_R |
| Theorem 5.2, nonvanishing of the listed roots | DucciClaims.oddRootNonzero | Ducci.OddReturn.root_ne |
| Theorem 5.2, the only possible rational pair at three | DucciClaims.ternaryPair | Ducci.OddReturn.third_pair |
| Theorem 5.2, parity test at three | DucciClaims.ternaryPairCount | Ducci.OddReturn.third_count |
| Theorem 5.2, base depth one at the ternary pair | DucciClaims.ternaryBaseDepth | Ducci.OddReturn.third_depth |
| Theorem 5.2, change of coefficients for the time symbol | DucciClaims.oddMapSymbol | Ducci.OddReturn.map_A |
| Theorem 5.2, determinant of the return symbol | DucciClaims.oddSymbolDet | Ducci.OddReturn.det_A |
| Theorem 5.2, independence at nonrational zeros | DucciClaims.oddRegular | Ducci.OddReturn.regular |
| Theorem 5.2, zero test for the base depth | DucciClaims.oddDepthTest | Ducci.OddReturn.depth_spec |
| Theorem 5.2, determinant at a lifted pair | DucciClaims.oddChartDet | Ducci.OddReturn.chart_det |
| Theorem 5.2, reduction of the chart determinants | DucciClaims.oddChartCompatibility | Ducci.OddReturn.compat |
| Theorem 5.2, vanishing at the origin | DucciClaims.oddChartOrigin | Ducci.OddReturn.origin |
| Theorem 5.2, local count away from rational zeros | DucciClaims.oddNonrational | Ducci.OddReturn.nonrational |
| Theorem 5.2, all local counts | DucciClaims.oddChartMass | Ducci.OddReturn.local_mass |
| Theorem 5.2, fixed points from the sum over pairs | DucciClaims.oddFixedPerPair | Ducci.OddReturn.fixed_per_root |
| Theorem 5.2, complete list on a given splitting tower | DucciClaims.oddSplitProfile | Ducci.OddReturn.odd_profile |
| Theorem 5.2, constancy of the local contribution under Frobenius | DucciClaims.oddOrbitMassConstant | Ducci.OddReturn.adjacent_mass |
| Theorem 5.2, sum over Frobenius orbits with multiplicity | DucciClaims.oddFixedPerOrbit | Ducci.OddReturn.fixed_per_orbit |
| Theorem 5.2, one quadratic contact step | DucciClaims.oddStepMass | Ducci.OddReturn.step_mass |
| Theorem 5.2, ordinary contact layers | DucciClaims.oddContactMass | Ducci.OddReturn.contact_mass |
| Theorem 5.2, correction propagated through later layers | DucciClaims.ternaryMass | Ducci.OddReturn.exceptional_mass |
| Theorem 5.2, rational contribution outside the ternary case | DucciClaims.oddRationalMass | Ducci.OddReturn.ordinary_rat |
| Theorem 5.2, the two infinite entries at three | DucciClaims.ternaryReplacement | Ducci.OddReturn.extraordinary_rat |
| Theorem 5.2, nonrational contribution | DucciClaims.oddNonrationalMass | Ducci.OddReturn.nrat_mass |
| Theorem 5.2, truncated sum for a middle row | DucciClaims.oddRowMass | Ducci.OddReturn.row_mass |
| Theorem 5.2, sum for the four rows before correction | DucciClaims.oddOrdinaryMass | Ducci.OddReturn.ordinary_mass |
| Theorem 5.2, multiplicity in a middle row | DucciClaims.oddRowLength | Ducci.OddReturn.row_length |
| Theorem 5.2, geometric sum for the multiplicities | DucciClaims.oddRowsSum | Ducci.OddReturn.geometric |
| Theorem 5.2, return width before correction | DucciClaims.oddTableLength | Ducci.OddReturn.ordinary_length |
| Theorem 5.2, width and truncated sum after correction | DucciClaims.ternaryTable | Ducci.OddReturn.exceptional_entries |
| Theorem 5.2, one base exponent per root | DucciClaims.oddBaseCard | Ducci.OddReturn.base_length |
| Theorem 5.2, shifted sum over the base list | DucciClaims.oddBaseMass | Ducci.OddReturn.base_mass |
| Theorem 5.2, aggregation without labels | DucciClaims.oddGather | Ducci.OddReturn.gather |
| Theorem 5.2, affine equation in the normalized coordinates | DucciClaims.oddNormalize | Ducci.Grid.OddContact.normalized |
| Theorem 5.2, solution of the affine equation | DucciClaims.oddBranchRoot | Ducci.Grid.OddContact.branch_root |
| Theorem 5.2, unit derivative of the equation | DucciClaims.oddBranchSimple | Ducci.Grid.OddContact.branch_simple |
| Theorem 5.2, constant term of the branch | DucciClaims.oddBranchOrigin | Ducci.Grid.OddContact.branch_origin |
| Theorem 5.2, removal of the matching power | DucciClaims.oddContactFactor | Ducci.Grid.OddContact.contact_eq |
| Theorem 5.2, difference after clearing the unit | DucciClaims.oddContactDifference | Ducci.Grid.OddContact.contact_diff |
| Theorem 5.2, constant term after removing the power | DucciClaims.oddContactOrigin | Ducci.Grid.OddContact.contact_origin |
| Theorem 5.2, reduction of the contact series | DucciClaims.oddContactReduction | Ducci.Grid.OddContact.contact_map |
| Theorem 5.2, linear coefficient of the matching power | DucciClaims.oddLinearTerm | Ducci.Grid.OddContact.coefficient_one |
| Theorem 5.2, twice the quadratic coefficient of the matching power | DucciClaims.oddQuadraticTerm | Ducci.Grid.OddContact.coefficient_two |
| Theorem 5.2, exact order two at a rational tangent | DucciClaims.oddQuadraticContact | Ducci.Grid.OddContact.quadratic |
| Theorem 5.2, divisibility of the first cycle relation | DucciClaims.ternaryDivisor | Ducci.Grid.OddContact.ternary_divisor |
| Theorem 5.2, uniqueness from all precision tests | DucciClaims.oddDepthUnique | Ducci.Grid.OddContact.depth_eq |
| Theorem 5.2, exceptional first layer and subsequent layers | DucciClaims.ternaryLayers | Ducci.Grid.OddContact.ternary_profile |
| Theorem 5.2, one-root realization of the local symbol | DucciClaims.oddWeightedChart | Ducci.Grid.OddContact.weighted_normalized |
| Theorem 5.2, local count on the one-root grid | DucciClaims.oddWeightedCount | Ducci.Grid.OddContact.weighted_count |
| Theorem 5.2, weighted action on the labelled array | DucciClaims.oddWeightedAction | Ducci.Grid.OddContact.weighted_apply |
| Theorem 5.2, interchange of spatial and time coordinates | DucciClaims.oddWeightedSwap | Ducci.Grid.OddContact.weighted_swap |
| Theorem 5.2, interchange of local block counts | DucciClaims.oddShiftSwap | Ducci.Grid.OddContact.shift_swap |
| Theorem 5.2, unique compatible lifts of the ternary pair | DucciClaims.ternaryLifts | Ducci.Grid.Tower.ternary_roots |
| Theorem 5.2, nonzero matching slope different from one | DucciClaims.oddAffineDigit | Ducci.Grid.Tower.affine_digit |
| Theorem 5.2, initial layer at the base depth | DucciClaims.oddContactSeed | Ducci.Grid.Tower.contact_seed |
| Theorem 5.2, rational branch with ordered lengths | DucciClaims.oddBranchProfile | Ducci.Grid.Tower.branch_profile |
| Theorem 5.2, rational local count in one orientation | DucciClaims.oddOrderedContact | Ducci.Grid.Tower.odd_contact_le |
| Theorem 5.2, rational local count in either orientation | DucciClaims.oddLocalContact | Ducci.Grid.Tower.odd_contact |

## Scope and assumptions

This independent batch concerns Theorem 5.2 of *Local Smith forms for two cyclic shifts and modular Ducci systems*. The target names are distinct from those of the earlier batches. The table names the original theorem applied by each wrapper in Solution.lean.

- **Integral return.** `integralOddReturn` assumes an odd prime and arbitrary positive length and return time. It removes the prime powers, proves existence of a positive base list, and gives the same formula for every such list. It supplies the length of the base list, all kernel sizes, and two linear equivalences over the inverse limit of the residue rings. `oddSmith` gives compatible linear coordinates at every precision simultaneously. Neither target takes splitting data as a hypothesis.
- **Base orders.** `IsBase` excludes unit exponents and specifies every base kernel size. The symbol `none` represents an infinite exponent, and `some 0` a unit. `oddPositiveBase` obtains this list from any compatible Smith presentation at the base orders. `oddBaseUnique` proves uniqueness up to permutation, and `oddTablePermutation` proves that the construction respects permutations. `oddBaseFromRoots` identifies a base list on a given tower of lifted roots.
- **Two gcds.** `oddSharedRoots` and `oddRationalRoots` identify the two polynomial degrees with the number of shared residue roots and the number fixed by Frobenius. The fixed point counts are also expressed as sums of local contributions, first per pair and then per Frobenius orbit with its cardinality as weight.
- **Local calculation.** `oddLocalContact` covers both orientations and both boundary cases for a rational residue pair. Its assumptions include a tower with compatible root lifts and the depth given by the vanishing tests. The supporting claims establish the affine branch, the matching digit, exact quadratic order, and invariance of the count under interchange of the two coordinates. `oddNonrational` treats the complementary charts.
- **Correction at three.** `ternaryPairCount` detects the unique rational pair exactly for even prime-to-three return time. Its base depth is one. Divisibility in the first cycle relation gives the initial list with one exponent one and two infinite entries. When both prime powers have positive valuation, the correction replaces one copy each of the sum of the valuations and its successor by two infinite entries. `ternaryTable` verifies the width and the truncated sums after this replacement.

The scope ends at the odd return formula and its local and orbit calculations. It excludes the subsequent iteration of polynomial gcds with a Frobenius lift, the characteristic-zero resultant and the bounds on large finite exponents.

## Local verification

Challenge.lean imports only Mathlib. Its statement placeholders occur exactly at the targets listed above. The two auxiliary proofs supply the scalar field structure used to form polynomial gcds. Solution.lean imports OddReturn and proves each claim from the original theorem. Local comparisons check declaration types and reachable definitions, and a separate audit checks the axioms of every solution target. Official Palomar preflight and registration are separate steps.
