# Comparison scope

| Paper | Comparator target | Main proof dependency |
| --- | --- | --- |
| Section 3, lines 755–758, residue order criterion | DucciClaims.finiteStartWidthIff | Ducci.FiniteStart.width_iff |
| Section 3, lines 755–758, existence and uniqueness of the width | DucciClaims.finiteStartInitialWidth | Ducci.FiniteStart.initial_width |
| Section 3, lines 755–759, profiles at all precisions | DucciClaims.finiteStartProfileExists | Ducci.FiniteStart.profile_exists |
| Section 3, lines 755–759, normalized kernel logarithm | DucciClaims.finiteStartMassOfCount | Ducci.FiniteStart.mass_of_count |
| Section 3, lines 760–776, tests on a short remainder | DucciClaims.finiteStartRemainderTest | Ducci.FiniteStart.remainder_test |
| Section 3, lines 760–779, construction of exact integral runs | DucciClaims.finiteStartRunExists | Ducci.FiniteStart.run_exists |
| Section 3, lines 760–779, projection to the residue tower | DucciClaims.finiteStartRunProject | Ducci.FiniteStart.Run.project |
| Section 3, lines 760–779, correctness and bounds for all integral runs | DucciClaims.finiteStartRunSound | Ducci.FiniteStart.Run.sound |
| Section 3, lines 762–772, effect of multiplication by p | DucciClaims.finiteStartDropProfile | Ducci.FiniteStart.drop_profile |
| Section 3, lines 762–772, content recurrence | DucciClaims.finiteStartContentStep | Ducci.FiniteStart.content_step |
| Section 3, lines 762–774, exchange recurrence | DucciClaims.finiteStartExchangeStep | Ducci.FiniteStart.exchange_step |
| Section 3, lines 771–773, precision needed for the divided remainder | DucciClaims.finiteStartQuotientPrecision | Ducci.FiniteStart.quotient_precision |
| Section 3, lines 755–759, residue nullity | DucciClaims.finiteStartResidueMass | Ducci.FiniteStart.residue_mass |
| Section 3, lines 769–770, cardinal of a principal quotient | DucciClaims.finiteStartPrincipalQuotientCard | Ducci.FiniteStart.principal_quotient_card |
| Section 3, lines 769–770, coefficient reduction kernel | DucciClaims.finiteStartSeriesKernel | Ducci.FiniteStart.series_kernel |
| Section 3, lines 769–770, quotient by the three relations | DucciClaims.finiteStartCommonQuotientCard | Ducci.FiniteStart.common_quotient_card |
| Section 3, lines 779–784, series and coefficient truncations commute | DucciClaims.finiteStartProjectionPrefix | Ducci.FiniteStart.projection_prefix |
| Section 3, lines 779–784, preservation of the ideal and kernel size | DucciClaims.finiteStartTruncateRelations | Ducci.FiniteStart.truncate_relations |
| Section 3, lines 779–784, bounds for every finite trace | DucciClaims.finiteStartFiniteTraceSound | Ducci.FiniteStart.finite_trace_sound |
| Section 3, lines 779–784, existence of a trace on finite input | DucciClaims.finiteStartFiniteTrace | Ducci.FiniteStart.finite_trace |
| Section 3, lines 780–781, divisibility in the integral quotient | DucciClaims.finiteStartXInP | Ducci.FiniteStart.x_in_p |
| Section 3, lines 784–787, unit entries from the rank | DucciClaims.finiteStartRankSplit | Ducci.FiniteStart.rank_split |
| Section 3, lines 784–787, residue image cardinal and unit multiplicity | DucciClaims.finiteStartResidueRank | Ducci.FiniteStart.residue_rank |
| Section 3, lines 784–787, layer counts from first differences | DucciClaims.finiteStartFirstDifference | Ducci.FiniteStart.first_difference |
| Section 3, lines 784–787, uniqueness from layer counts and rank | DucciClaims.finiteStartRecoverDifferences | Ducci.FiniteStart.recover_differences |
| Section 3, lines 784–787, recovery from arbitrary traces | DucciClaims.finiteStartRecoverRuns | Ducci.FiniteStart.recover_runs |
| Section 3, lines 752–787, complete construction from the raw pair | DucciClaims.finiteStartFromSeries | Ducci.FiniteStart.from_series |
| Section 3, lines 779–787, passage to lower precision | DucciClaims.finiteStartPrefixMonotone | Ducci.FiniteStart.prefix_monotone |
| Section 3, lines 779–787, one finite input determines the capped list | DucciClaims.finiteStartFiniteInputDetermines | Ducci.FiniteStart.finite_input_determines |
| Section 3, lines 752–787, width zero and arbitrary precision | DucciClaims.finiteStartWidthZero | Ducci.FiniteStart.width_zero |

## Inputs and conclusions

These thirty targets cover the finite precision calculation of the initial list in *Local Smith forms for two cyclic shifts and modular Ducci systems*. The coefficient ring is the inverse limit of a compatible tower with a field at precision one. The rank is the order of the residue of the first series. The second series may vanish. The assertion for the raw pair assumes finite residue order. The conclusions allow zero order and precision zero.

An integral run records the exact division identity and a short remainder. A vanishing reduction leads to division by the prime and a drop in precision. A nonzero reduction gives an exchange with strictly smaller width. Projection gives a trace on the finite tower. At precision a the two finite inputs retain the first aw+1 and aw coefficients, respectively. Every trace has at most a+w recursive steps. The results give an upper bound without a claim of sharpness.

A profile fixes the rank and the kernel cardinalities over all residue rings. A finite list entry represents its valuation, and none represents infinity. The common quotient by the two series and the given power of p has cardinality p raised to the product of the residue degree and the truncated mass. This is the cardinal formulation of length. Residue rank is expressed through the size of the image. First differences and rank determine the capped entries up to permutation.

## Verification

Challenge imports only Mathlib and contains one placeholder per comparator target. Solution imports FiniteStart and applies each of its thirty theorems with the same binders, assumptions and conclusions. Strict, Raw and Compare use the local checks from ChallengeSampling. They traverse the reachable declarations, including the constructors of both recursive relations. Audit records the proof axioms. The receipt lists the compiled objects and their source digests. The checks are private and local. Official Palomar preflight and an independent kernel replay are outside this receipt.
