# Comparison scope

| Paper | Comparator target | Proof dependencies used by the wrapper |
| --- | --- | --- |
| Verification and scope, a return after the prescribed time | DucciClaims.traceCumulativeIff | Ducci.Trace.cumulative_iff |
| Verification and scope, sum over earlier heights and divisor periods | DucciClaims.traceCumulativeEq | Ducci.Trace.cumulative_eq |
| Verification and scope, separating a single height | DucciClaims.traceLayerEq | Ducci.Trace.layer_eq |
| Verification and scope, subtraction of proper divisor counts | DucciClaims.traceInversion | Ducci.Trace.inversion |
| Verification and scope, sizes of the general and dyadic test families | DucciClaims.traceSystemsTotal | Ducci.Trace.systems_total |
| Verification and scope, numbers of labelled starts from the word spaces | DucciClaims.traceStartsTotal | Ducci.Trace.starts_total |
| Verification and scope, number of power tests and precision pairs | DucciClaims.tracePowerTests | Ducci.Trace.power_tests |
| Verification and scope, divisor counts for coprime factors | DucciClaims.traceProductCount | Ducci.Trace.product_count |
| Verification and scope, divisor count of a prime power | DucciClaims.tracePowerCount | Ducci.Trace.power_count |
| Verification and scope, divisor counts for the six direct tables | DucciClaims.traceSixSizes | Ducci.Trace.six_sizes |
| Verification and scope, combined size of the direct tables | DucciClaims.traceDirectCells | Ducci.Trace.direct_cells |
| Verification and scope, finding a root outside two smaller root sets | DucciClaims.countLargeAway | Ducci.LargeExample.away |
| Verification and scope, a Frobenius identity for translated roots | DucciClaims.countLargeRelation | Ducci.LargeExample.relation |
| Verification and scope, relating orders before and after translation | DucciClaims.countLargePeriodLink | Ducci.LargeExample.period_link |
| Verification and scope, ruling out a square equal to one | DucciClaims.countLargeSquareNe | Ducci.LargeExample.square_ne |
| Verification and scope, order of two in characteristic three | DucciClaims.countLargeOrderTwo | Ducci.LargeExample.order_two |
| Verification and scope, possible orders from tenth roots | DucciClaims.countLargeThreeUpper | Ducci.LargeExample.three_upper |
| Verification and scope, an order of eighty in characteristic three | DucciClaims.countLargeThreeEighty | Ducci.LargeExample.three_eighty |
| Verification and scope, order of two in characteristic five | DucciClaims.countLargeOrderFour | Ducci.LargeExample.order_four |
| Verification and scope, possible orders from sixth roots | DucciClaims.countLargeFiveUpper | Ducci.LargeExample.five_upper |
| Verification and scope, an order of six in characteristic five | DucciClaims.countLargeFiveSix | Ducci.LargeExample.five_six |
| Verification and scope, prime factors of 5400 | DucciClaims.countLargePrimes | Ducci.LargeExample.primes |
| Verification and scope, exact valuation with a prime-free cofactor | DucciClaims.countLargeExponent | Ducci.LargeExample.exponent |
| Verification and scope, valuations of length thirty | DucciClaims.countLargeLength | Ducci.LargeExample.length |
| Verification and scope, precisions in modulus 5400 | DucciClaims.countLargePrecisions | Ducci.LargeExample.precisions |
| Verification and scope, maximum height bound at modulus 5400 | DucciClaims.countLargeHeight | Ducci.LargeExample.height |
| Verification and scope, coprimality of a translated order | DucciClaims.traceBaseCoprime | Ducci.OrbitSupport.Setup.base_coprime |
| Verification and scope, positive finite depths | DucciClaims.traceDepthPos | Ducci.OrbitSupport.Setup.depth_pos |
| Verification and scope, orbit cutoffs at spatial valuation one | DucciClaims.countLargeSizes | Ducci.LargeExample.sizes |
| Verification and scope, translated spatial roots and the orbit bases | DucciClaims.countLargeBases | Ducci.LargeExample.bases |
| Verification and scope, local periods obtained by multiplication by a prime power | DucciClaims.countLargeOfferMul | Ducci.LargeExample.offer_mul |
| Verification and scope, the three possible binary base orders | DucciClaims.countLargeBaseTwo | Ducci.LargeExample.base_two |
| Verification and scope, upper set for every orbit contribution | DucciClaims.countLargeAllowedUpper | Ducci.LargeExample.allowed_upper |
| Verification and scope, realization of the eleven generators | DucciClaims.countLargeRealizable | Ducci.LargeExample.realizable |
| Verification and scope, the displayed partition of the sixty divisor candidates | DucciClaims.countLargePartition | Ducci.LargeExample.partition |
| Verification and scope, generation of every period by least common multiples | DucciClaims.countLargeSeedTest | Ducci.LargeExample.seed_test |
| Verification and scope, exclusion of the fourteen missing divisors | DucciClaims.countLargeExcludeTest | Ducci.LargeExample.exclude_test |
| Verification and scope, divisibility of every local upper bound | DucciClaims.countLargeCommonBound | Ducci.LargeExample.common_bound |
| Verification and scope, exact list of periods of words modulo 5400 | DucciClaims.countLargePeriods | Ducci.LargeExample.periods |
| Verification and scope, all positive cells at length thirty | DucciClaims.countLargeSupport | Ducci.LargeExample.support |
| Verification and scope, the operator identity after nine steps | DucciClaims.countLargePower | Ducci.LargeExample.power |
| Verification and scope, exactly forty-six periods among sixty divisors | DucciClaims.countLargeCounts | Ducci.LargeExample.counts |
| Verification and scope, powers of the map from the orbit of one basis word | DucciClaims.tracePulseExpansion | Ducci.step, Function.iterate_succ_apply' |
| Verification and scope, exact extremal height and period in all 139 systems | DucciClaims.traceAllLimits | Ducci.Trace.cumulative_iff, Ducci.hasPair_existsUnique, DucciClaims.tracePulseExpansion |
| Verification and scope, the trial periods have no repetitions | DucciClaims.traceTrialPeriods | List.nodup_range, Nat.le_of_dvd |
| Verification and scope, the 139 system rows and their distinct period and cell counts | DucciClaims.traceCellSchedule | Ducci.Trace.systems, DucciClaims.trialPeriods |
| Verification and scope, the six parameter sets and the number of cells in each | DucciClaims.traceDirectSizes | Ducci.Trace.six_sizes, Ducci.Trace.direct_cells |
| Verification and scope, the exact common return law of every traced system | DucciClaims.traceReturnIff | Ducci.Trace.cumulative_iff, Ducci.hasPair_existsUnique, DucciClaims.traceAllLimits |
| Verification and scope, return counts for the dyadic cases and every odd multiplier | DucciClaims.traceDyadicReturns | Ducci.F_cube |
| Verification and scope, the nine input tables with twelve layers and six odd multipliers | DucciClaims.traceDyadicSize | Ducci.Trace.dyadic, Ducci.Trace.systems_total |
| Verification and scope, sharp height and period of the operator at modulus 5400 | DucciClaims.countLargeReturnIff | Ducci.LargeExample.support, Ducci.LargeExample.power, Ducci.Trace.cumulative_iff |
| Verification and scope, the exact number of positive cells among the 660 positions | DucciClaims.countLargeCellTotals | Ducci.LargeExample.support, Ducci.LargeExample.partition, Ducci.LargeExample.counts |

## What the targets establish

This batch concerns the numerical checks in *Local Smith forms for two cyclic shifts and modular Ducci systems*. The targets include every theorem of CountChecks.lean and LargeExample.lean. They establish the mathematical identities, the sizes of the test sets, the extremal time bounds for the 139 traced systems and the exact support at modulus 5400 and length 30. They do not compare the stored numerical answers with the predicted counts cell by cell.

- **Cumulative counts.** At a positive return time d, equality of the iterates at h and h+d means that the initial height is at most h and the least period divides d. The cumulative count is a double sum of the joint counts. Differencing by height, with the preceding term taken as zero at height zero, and removing the proper divisors recovers the joint count.
- **Tracing.** The list `systems` uses the moduli in the experiment, lengths from one through ten and the cutoff of 80,000 words. It contains 139 distinct systems with 949,307 starts. Each row of `tracedCases` gives the modulus, length, maximum height H and least common multiple L of the eventual periods. Its first two columns are checked against `systems`. The remaining columns were obtained from the tracing procedure and verified independently in Lean. The proof computes the orbit of the first basis word by modular addition on a cyclic list. It checks the return at H, rules out an earlier return and excludes each proper divisor of L. Expansion in translates of this word proves the bound for every start, while the basis word itself attains both bounds.
- **Trial positions.** For each system the period candidates are the positive divisors of L together with the integers from 1 through 32, without repetition. Heights from zero through H+1 include an extra row beyond the last positive one. This gives 4,477 system and period pairs and 15,589 cells. The count of 525 selected powers at six precisions describes 3,150 comparisons. The elimination outputs are outside these targets.
- **Dyadic cases.** Nine distinct pairs of exponents give 307,848 labelled starts. A general fixed-point formula covers the return times obtained using twelve layers and six odd multipliers, giving 648 test positions. The statements include the boundary at layer zero.
- **Direct tables.** The six tuples `(m,n,H,L)` are the bounds used by the separate direct computation after the search for smaller values. The table sizes are 16, 60, 640, 660, 348 and 288, totaling 2,012. The divisor counts are proved using the factorizations of L. The input bounds for the five systems other than modulus 5400 and length 30 are recorded as parameters for these size calculations.
- **The large system.** The local order arguments run over the residue fields in characteristics two, three and five. The eleven generators and the local upper set give matching inclusions for the set of attainable periods by least common multiples. Exactly 46 of the 60 positive divisors of 10,800 occur. The exact period set is `present`, and every height from zero to nine occurs with each of these periods. This accounts for 460 positive cells among the 660 positions. For every positive d the iterates at h+d and h agree as maps exactly when h is at least nine and d is a multiple of 10,800.

## Local checks

Challenge.lean imports Mathlib only. Solution.lean imports CountChecks and LargeExample. The orbit records in the comparison use the same coordinate formulas and proved coprimality and positivity as the original construction. The three local comparisons check target types and reachable declarations, and the axiom audit covers all solutions. The receipt distinguishes reused objects from local builds. Official Palomar preflight and registration are separate steps.
