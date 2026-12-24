# Concrete orbit parameters and observed record tables

| Paper | Comparator target | Main proof dependency |
| --- | --- | --- |
| Exhaustive lifts, Time symbol for a return | DucciClaims.lpTimeEq | Ducci.LiftParameters.time_eq |
| Exhaustive lifts, Realization of every seed by compatible integral lifts | DucciClaims.lpMaterialize | Ducci.LiftParameters.materialize |
| Exhaustive lifts, First variation and integral determinant law for every precision | DucciClaims.lpActualLaw | Ducci.LiftParameters.actual_law |
| Exhaustive lifts, Equality of powers for a fixed order | DucciClaims.lpPowerEq | Ducci.LiftParameters.power_eq |
| Exhaustive lifts, Powers exhaust the roots | DucciClaims.lpPowerCover | Ducci.LiftParameters.power_cover |
| Exhaustive lifts, Binary logarithmic test | DucciClaims.lpPlusRegular | Ducci.LiftParameters.plus_regular |
| Exhaustive lifts, Binary scalar orbit representatives | DucciClaims.lpPlusSeed | Ducci.LiftParameters.plus_seed |
| Exhaustive lifts, Exponent one for the first row | DucciClaims.lpExponents3 | Ducci.LiftParameters.exponents3 |
| Exhaustive lifts, Exponents one and three for the second row | DucciClaims.lpExponents7 | Ducci.LiftParameters.exponents7 |
| Exhaustive lifts, A square root of minus one | DucciClaims.lpPrimitive4 | Ducci.LiftParameters.primitive4 |
| Exhaustive lifts, Characteristic three | DucciClaims.lpThreeEq | Ducci.LiftParameters.three_eq |
| Exhaustive lifts, Orders of the third-row roots | DucciClaims.lpQuartic | Ducci.LiftParameters.quartic |
| Exhaustive lifts, Third-row scalar value and logarithmic slope | DucciClaims.lpThirdEval | Ducci.LiftParameters.third_eval |
| Exhaustive lifts, All third-row zero pairs | DucciClaims.lpThirdZero | Ducci.LiftParameters.third_zero |
| Exhaustive lifts, Single third-row orbit | DucciClaims.lpThirdSeed | Ducci.LiftParameters.third_seed |
| Exhaustive lifts, Determinant evaluation for the displayed matrix | DucciClaims.lpFourthValue | Ducci.LiftParameters.fourth_value |
| Exhaustive lifts, Logarithmic test for a product | DucciClaims.lpRegularProduct | Ducci.LiftParameters.regular_product |
| Exhaustive lifts, Logarithmic test for the matrix determinant | DucciClaims.lpFourthRegular | Ducci.LiftParameters.fourth_regular |
| Exhaustive lifts, Two orbits at the same spatial root | DucciClaims.lpFourthSeed | Ducci.LiftParameters.fourth_seed |
| Exhaustive lifts, Binary scalar reduction | DucciClaims.lpFirstReduction | Ducci.LiftParameters.first_reduction |
| Exhaustive lifts, Ternary scalar reduction | DucciClaims.lpThirdReduction | Ducci.LiftParameters.third_reduction |
| Exhaustive lifts, Binary matrix reduction | DucciClaims.lpFourthReduction | Ducci.LiftParameters.fourth_reduction |
| Exhaustive lifts, From seeds and cardinality to integral lifts | DucciClaims.lpRealize | Ducci.LiftParameters.realize |
| Exhaustive lifts, Binary scalar family with one or more orbits | DucciClaims.lpBinaryRow | Ducci.LiftParameters.binary_row |
| Exhaustive lifts, One binary orbit of size two with kernel size two | DucciClaims.lpRowOne | Ducci.LiftParameters.row_one |
| Exhaustive lifts, Two binary orbits of size three with kernel size two | DucciClaims.lpRowTwo | Ducci.LiftParameters.row_two |
| Exhaustive lifts, One ternary orbit of size two with kernel size nine | DucciClaims.lpRowThree | Ducci.LiftParameters.row_three |
| Exhaustive lifts, Two matrix orbits of size two with kernel size 256 | DucciClaims.lpRowFour | Ducci.LiftParameters.row_four |
| Exhaustive lifts, First variation at each of the two matrix roots | DucciClaims.lpFourthDigit | Ducci.LiftParameters.fourth_digit |
| Exhaustive lifts, Every choice of free columns and the binary test | DucciClaims.lpFourthColumns | Ducci.LiftParameters.fourth_columns |
| Exhaustive lifts, Sign frequencies and all free-position laws from regular representatives | DucciClaims.lpFourthResult | Ducci.LiftParameters.fourth_result |
| Exhaustive lifts, Unconditional realization of 16 equal fibres and 81 four-position sets | DucciClaims.lpFourthComplete | Ducci.LiftParameters.fourth_complete |
| Exhaustive lifts, Support of an individual signed record | DucciClaims.lpInChoices | Ducci.LiftParameters.in_choices |
| Exhaustive lifts, Encoding one orbit | DucciClaims.lpChartSingle | Ducci.LiftParameters.chart_single |
| Exhaustive lifts, Encoding ordered pairs of orbits | DucciClaims.lpChartPair | Ducci.LiftParameters.chart_pair |
| Exhaustive lifts, Encoding the ternary record | DucciClaims.lpChartPlain | Ducci.LiftParameters.chart_plain |
| Exhaustive lifts, Counting a support by removing repetitions | DucciClaims.lpCardList | Ducci.LiftParameters.card_list |
| Exhaustive lifts, From positive record weights to counts of observed lists | DucciClaims.lpCalculate | Ducci.LiftParameters.calculate |
| Exhaustive lifts, The four rows counted from signed determinants on actual lifts | DucciClaims.lpNumerical | Ducci.LiftParameters.numerical |

## Four integral families

The paper is *Local Smith forms for two cyclic shifts and modular Ducci systems*.
In each case the coefficients of the perturbation have spatial degree less
than b. The first two base polynomials are 1+X. The third is (X²−1)(1+X).
The final base matrix has rows (1+X,1) and (0,X+X²).

| Target | Prime | Tame orders | Orbit sizes | Kernel of first variation | Precision | Lifts | Records | Frames |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| lpRowOne | 2 | 3, 3 | 2 | 2 | 4 | 512 | 12 | 12 |
| lpRowTwo | 2 | 7, 7 | 3, 3 | 2 | 3 | 16384 | 81 | 45 |
| lpRowThree | 3 | 4, 8 | 2 | 9 | 3 | 6561 | 3 | 3 |
| lpRowFour | 2 | 3, 3 | 2, 2 | 256 | 2 | 4096 | 16 | 10 |

The row targets construct splitting towers and complete orbit systems, prove
the logarithmic test, identify the kernel of the first variation, and give
the signed determinant law at every precision. The section assigning
integral representatives to coefficient digits is included in each
existence statement. A record specifies a sign and a capped depth after
the first cancellation, or no cancellation. The signed roots are taken in
the completed ring generated by each pair of representatives.

DucciClaims.lpNumerical proves all four numerical rows together. The
support is defined by existence of an actual coefficient digit string
realizing each record. A frame collects the four lists of varying capped
depths, with orbit multiplicities. Within a two-orbit row the depths are
sorted separately at each observation. The common shifts and the fixed
entries of the Smith lists are suppressed.

DucciClaims.lpFourthComplete supplies the integral matrix family. Each
of the 16 ordered pairs of signs occurs 256 times. A single event tests
the full law for every fixed complement at every precision. Exactly 81
four-position sets preserve it. DucciClaims.lpFourthDigit and
DucciClaims.lpFourthColumns identify the first determinant variation
and the four-bit column test.

## Translation and checks

The comparison uses explicit integral determinants, digit sections, and
counts in place of implementation details of the sampling structures.
Solution proves the equality of each observation with the corresponding
family event, including the restricted coefficient draws. The inclusion
of integral scalars is recorded by its action at each precision.
The seed component of lpMaterialize already carries the coverage condition.
The concrete row statements retain coverage over the full residue grid.

The target table cites the source result behind each statement. The
exponent representatives for the two binary scalar rows are also checked.
lpCalculate derives the counting step from the positive weights in this
presentation. lpFourthResult obtains its law from the regularity hypotheses.
These targets do not replay the separate elimination computation on every
return matrix in the experiment.

Challenge imports only Mathlib. Solution imports the frozen LiftParameters
module. Aliases checks eight identities by reflexivity. Strict checks
declaration types, Raw also checks definitions, and Compare normalizes
universe names. Audit prints axiom dependencies. These checks are local
and do not include an official preflight.
