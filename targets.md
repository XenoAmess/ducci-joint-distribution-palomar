# Comparison scope

| Paper | Comparator target | Proof dependencies used by the wrapper |
| --- | --- | --- |
| Corollary 8.3, divisibility after removing prime powers | DucciClaims.orbitFreePart | Ducci.OrbitSupport.free_part_dvd |
| Corollary 8.3, one splitting tower for a finite set of orders | DucciClaims.orbitSplitMany | Ducci.OrbitSupport.split_many |
| Corollary 8.3, bound on a Frobenius period | DucciClaims.orbitTamePower | Ducci.OrbitSupport.tame_power |
| Corollary 8.3, a simultaneous multiple of all translated orders | DucciClaims.orbitCoverage | Ducci.OrbitSupport.covers_all |
| Corollary 8.3, existence of a complete splitting system | DucciClaims.orbitSetupExists | Ducci.OrbitSupport.setup_exists |
| Corollary 8.3, binary count as a sum over residue pairs | DucciClaims.orbitBinaryPoints | Ducci.OrbitSupport.binary_per_root |
| Corollary 8.3, relation between spatial and time roots | DucciClaims.orbitPointRelation | Ducci.OrbitSupport.Setup.relation |
| Corollary 8.3, spatial valuation | DucciClaims.orbitSpatialValuation | Ducci.OrbitSupport.Setup.spatial_valuation |
| Corollary 8.3, prime-free spatial order | DucciClaims.orbitSpatialOrder | Ducci.OrbitSupport.Setup.spatial_order |
| Corollary 8.3, order greater than one | DucciClaims.orbitBaseNontrivial | Ducci.OrbitSupport.Setup.base_gt |
| Corollary 8.3, divisibility of the translated order | DucciClaims.orbitBaseDivides | Ducci.OrbitSupport.Setup.base_dvd |
| Corollary 8.3, coprimality of the translated order | DucciClaims.orbitBaseCoprime | Ducci.OrbitSupport.Setup.base_coprime |
| Corollary 8.3, positivity of finite depths | DucciClaims.orbitDepthPositive | Ducci.OrbitSupport.Setup.depth_pos |
| Corollary 8.3, one time coordinate per retained index | DucciClaims.orbitSpatialBijection | Ducci.OrbitSupport.Setup.spatial_bijection |
| Corollary 8.3, all spatial roots except minus one | DucciClaims.orbitSpatialRoots | Ducci.OrbitSupport.Setup.spatial_roots |
| Corollary 8.3, mass for an odd prime | DucciClaims.orbitOddPoint | Ducci.OrbitSupport.Setup.odd_param |
| Corollary 8.3, restriction to the return order | DucciClaims.orbitTestCount | Ducci.OrbitSupport.Setup.test_count |
| Corollary 8.3, preservation of local masses | DucciClaims.orbitTestMass | Ducci.OrbitSupport.Setup.restrict_mass |
| Corollary 8.3, product over the selected spatial roots | DucciClaims.orbitTestProduct | Ducci.OrbitSupport.Setup.restricted_product |
| Corollary 8.3, fixed counts from the common grid | DucciClaims.orbitPointProduct | Ducci.OrbitSupport.Setup.fixed_product |
| Corollary 8.3, Frobenius on the spatial coordinate | DucciClaims.orbitAdjacent | Ducci.OrbitSupport.Setup.adjacent_iff |
| Corollary 8.3, unique Frobenius successor | DucciClaims.orbitUniqueSuccessor | Ducci.OrbitSupport.Setup.exists_adjacent |
| Corollary 8.3, equality of support records | DucciClaims.orbitRecordExt | Ducci.OrbitSupport.Setup.parameters_ext |
| Corollary 8.3, invariance under Frobenius | DucciClaims.orbitConjugate | Ducci.OrbitSupport.Setup.conjugate_param |
| Corollary 8.3, invariance on each orbit | DucciClaims.orbitRecordConstant | Ducci.OrbitSupport.Setup.orbit_param |
| Corollary 8.3, orders, cubic flag and odd depth tests | DucciClaims.orbitData | Ducci.OrbitSupport.Setup.data_spec |
| Corollary 8.3, one factor per orbit weighted by cardinality | DucciClaims.orbitPrimeCount | Ducci.OrbitSupport.Setup.orbit_counts |
| Corollary 8.3, product on divisors of the common bound | DucciClaims.orbitBoundCounts | Ducci.OrbitSupport.Tables.counts_on_bound |
| Corollary 8.3, bound for each permitted value | DucciClaims.orbitAllowedDivides | Ducci.OrbitSupport.Tables.allowed_dvd |
| Corollary 8.3, bound for each least common multiple | DucciClaims.orbitLcmDivides | Ducci.OrbitSupport.Tables.occurs_dvd |
| Corollary 8.3, bound for every actual period | DucciClaims.orbitPeriodDivides | Ducci.OrbitSupport.Tables.period_dvd |
| Corollary 8.3, product at every positive time | DucciClaims.orbitAllCounts | Ducci.OrbitSupport.Tables.counts |
| Corollary 8.3, period criterion for every choice of towers | DucciClaims.orbitAnyPeriod | Ducci.OrbitSupport.Tables.period_iff |
| Corollary 8.3, joint criterion for every choice of towers | DucciClaims.orbitAnyJoint | Ducci.OrbitSupport.Tables.joint_iff |
| Corollary 8.3, exact period criterion without external data | DucciClaims.periodOrbitComplete | Ducci.period_orbit_complete |
| Corollary 8.3, joint support without external data | DucciClaims.jointOrbitComplete | Ducci.joint_orbit_complete |
| Corollary 8.3, shift of the terminal contribution | DucciClaims.orbitTerminal | Ducci.OrbitSupport.Rows.term_eq |
| Corollary 8.3, nonrational rows | DucciClaims.orbitSimpleRows | Ducci.OrbitSupport.Rows.rows_simple |
| Corollary 8.3, rational rows | DucciClaims.orbitRationalRows | Ducci.OrbitSupport.Rows.rows_rational |
| Corollary 8.3, odd contribution with the ternary exception | DucciClaims.orbitOddRows | Ducci.OrbitSupport.Rows.odd_mass |
| Corollary 8.3, binary contribution with the cubic exception | DucciClaims.orbitBinaryRows | Ducci.OrbitSupport.Rows.binary_mass |
| Example after Corollary 8.3, translation is an involution | DucciClaims.fifteenInvolution | Ducci.SupportCases.translate_twice |
| Example after Corollary 8.3, translation preserves the retained roots | DucciClaims.fifteenTranslate | Ducci.SupportCases.translate |
| Example after Corollary 8.3, translation preserves order three | DucciClaims.fifteenCubicTranslation | Ducci.SupportCases.cubic_translate |
| Example after Corollary 8.3, existence of an element of order fifteen | DucciClaims.fifteenGenerator | Ducci.SupportCases.primitive |
| Example after Corollary 8.3, the three nontrivial orders | DucciClaims.fifteenOrders | Ducci.SupportCases.root_orders |
| Example after Corollary 8.3, fourteen residue pairs | DucciClaims.fifteenFourteen | Ducci.SupportCases.fourteen |
| Example after Corollary 8.3, exactly two cubic pairs | DucciClaims.fifteenTwoCubic | Ducci.SupportCases.two_cubic |
| Example after Corollary 8.3, degree of the binary gcd | DucciClaims.fifteenShared | Ducci.SupportCases.shared |
| Example after Corollary 8.3, fixed counts at times fifteen and thirty | DucciClaims.fifteenCounts | Ducci.SupportCases.fixed |
| Example after Corollary 8.3, Smith list at time thirty | DucciClaims.fifteenSmith | Ducci.SupportCases.smith |
| Example after Corollary 8.3, odd spatial order | DucciClaims.fifteenOddLength | Ducci.SupportCases.odd_length |
| Example after Corollary 8.3, orders attained on the orbits | DucciClaims.fifteenBases | Ducci.SupportCases.base_orders |
| Example after Corollary 8.3, cutoff for each orbit | DucciClaims.fifteenCutoff | Ducci.SupportCases.cutoff |
| Example after Corollary 8.3, prime divisors of eight | DucciClaims.fifteenPrime | Ducci.SupportCases.factors |
| Example after Corollary 8.3, precision of the binary modulus | DucciClaims.fifteenPrecision | Ducci.SupportCases.precision |
| Example after Corollary 8.3, union of the allowed local sets | DucciClaims.fifteenChoices | Ducci.SupportCases.orbit_choices |
| Example after Corollary 8.3, complete list of nine periods | DucciClaims.fifteenPeriods | Ducci.SupportCases.periods |
| Example after Corollary 8.3, sixty occurs and twelve does not | DucciClaims.fifteenMissing | Ducci.SupportCases.missing |
| Corollary 8.3, the ternary pair has order two and depth one | DucciClaims.orbitTernary | Ducci.SupportCases.ternary |
| Example after Corollary 8.3, the cubic pair forms a single orbit | DucciClaims.fifteenCubicOrbit | Ducci.SupportCases.cubic_orbit |
| Corollary 8.3, positive depth after truncation | DucciClaims.supportDepth | Ducci.SupportOrbit.depth_pos |
| Corollary 8.3, positive coefficient in the lowest row | DucciClaims.supportLowerCoefficient | Ducci.SupportOrbit.coeff_pos |
| Corollary 8.3, positive initial contribution | DucciClaims.supportMassPositive | Ducci.SupportOrbit.mass_pos |
| Corollary 8.3, monotonicity of the contribution | DucciClaims.supportMassMonotone | Ducci.SupportOrbit.mass_mono |
| Corollary 8.3, growth up to the spatial valuation | DucciClaims.supportFirstGrowth | Ducci.SupportOrbit.first_growth |
| Corollary 8.3, growth up to the cutoff | DucciClaims.supportRegularGrowth | Ducci.SupportOrbit.regular_growth |
| Corollary 8.3, saturation at positive spatial valuation | DucciClaims.supportSaturated | Ducci.SupportOrbit.saturated |
| Corollary 8.3, cutoff at zero spatial valuation | DucciClaims.supportBoundary | Ducci.SupportOrbit.boundary_growth |
| Corollary 8.3, exact last index of growth | DucciClaims.supportGrowth | Ducci.SupportOrbit.growth |
| Corollary 8.3, truncation at the cutoff | DucciClaims.supportCapped | Ducci.SupportOrbit.mass_eq_cap |
| Corollary 8.3, comparison of local contributions | DucciClaims.supportCompare | Ducci.SupportOrbit.mass_le_iff |
| Corollary 8.3, the maximal permitted divisor is allowed | DucciClaims.supportLevel | Ducci.SupportOrbit.level_allowed |
| Corollary 8.3, the maximal permitted value divides the time | DucciClaims.supportLevelDivides | Ducci.SupportOrbit.level_dvd |
| Corollary 8.3, maximality of the permitted divisor | DucciClaims.supportGreatest | Ducci.SupportOrbit.greatest |
| Corollary 8.3, factor comparison by divisibility | DucciClaims.supportWeight | Ducci.SupportOrbit.weight_le_iff |
| Corollary 8.3, reduction to one prime divisor | DucciClaims.supportDivisor | Ducci.proper_divisor_test |
| Corollary 8.3, strict growth detected by a labelled word | DucciClaims.supportFixedGrowth | Ducci.fixed_growth_iff |
| Corollary 8.3, strict comparisons at the prime divisors | DucciClaims.supportPrimeTest | Ducci.period_prime_test |
| Corollary 8.3, positive exact-period count | DucciClaims.supportExact | Ducci.exact_support |
| Corollary 8.3, strict kernel growth at a prime power | DucciClaims.supportPrimeHeight | Ducci.kernel_prime_growth |
| Corollary 8.3, strict kernel growth at every modulus | DucciClaims.supportHeight | Ducci.kernel_growth |
| Corollary 8.3, full interval of heights | DucciClaims.supportAllHeights | Ducci.height_support |
| Corollary 8.3, joint support by prime comparisons | DucciClaims.supportJointPrimeTest | Ducci.joint_prime_support |
| Corollary 8.3, aggregate comparison by a least common multiple | DucciClaims.supportWeightLcm | Ducci.orbit_fixed_le |
| Corollary 8.3, period criterion given local counts | DucciClaims.supportPeriodFromCounts | Ducci.period_orbit_support |
| Corollary 8.3, joint support given local counts | DucciClaims.supportJointFromCounts | Ducci.joint_orbit_support |

## Scope and assumptions

This batch covers Corollary 8.3 and the length-fifteen example in *Local Smith forms for two cyclic shifts and modular Ducci systems*. The table identifies the original theorem used in each proof. Some intermediate numerical tests and growth statements were also verified in an earlier batch.

- **Unconditional criteria.** `periodOrbitComplete` and `jointOrbitComplete` quantify over every positive modulus and length, including modulus one, and every natural return time. The joint criterion also takes an arbitrary nonnegative height. Neither criterion assumes the existence of a splitting system, an orbit product formula or a prescribed period. An empty least common multiple equals one.
- **Construction.** `orbitSetupExists` constructs the necessary systems at each prime. The factorial bound puts all relevant orders in a common splitting system. `orbitSpatialRoots` identifies the points with precisely the spatial roots other than minus one. `orbitData` identifies the order, the binary cubic flag and the odd depth. `orbitTernary` proves order two and depth one for the rational ternary pair. The local products count individual roots, then weight Frobenius orbits by their sizes. `orbitAllCounts` extends the product to every positive time.
- **Growth and occurrence.** The claims about local masses include the initial growth, boundary cases, saturation and the largest allowed divisor. `supportPeriodFromCounts` and `supportJointFromCounts` explicitly take count formulas on divisors. The two complete criteria above instantiate those formulas using the actual labelled words.
- **Length fifteen modulo eight.** Translation preserves the fourteen retained roots and the two cubic roots. The attained orders are three, five and fifteen. The cubic roots form one orbit. `fifteenSmith` gives a compatible presentation for the return at time thirty with one unit, twelve exponents two and two infinite exponents. `fifteenCounts` gives the fixed counts at times fifteen and thirty. `fifteenPeriods` proves that the full set of periods is {1, 3, 5, 6, 10, 15, 20, 30, 60}. In particular, twelve divides a period and does not occur.

## Local verification

Challenge.lean imports only Mathlib. Its placeholders are confined to the comparison targets. Solution.lean imports SupportCases. The five definitions `supportTables`, `supportParam`, `supportData`, `supportRecord` and `supportOccurs` are written identically in both files. They refer to the comparison targets for existence and proofs of the record fields. In the solution each is definitionally equal to the corresponding original construction in OrbitSupport. All five equalities were checked by reflexivity. The original theorem applies directly in every wrapper.

A local comparison checks the declaration types and their reachable definitions. A separate audit checks the target axioms. Official Palomar preflight and registration are separate steps.
