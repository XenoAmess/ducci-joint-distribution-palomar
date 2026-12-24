# Comparison scope

| Paper | Comparator target | Proof dependencies used by the wrapper |
| --- | --- | --- |
| Exhaustive lifts, positivity of a single depth | DucciClaims.listsLabelPos | Ducci.LiftLists.label_pos |
| Exhaustive lifts, the threshold at a signed record | DucciClaims.listsLabelGe | Ducci.LiftLists.label_ge |
| Exhaustive lifts, multiplicity above a threshold | DucciClaims.listsCopies | Ducci.LiftLists.copies |
| Exhaustive lifts, the one-orbit layout | DucciClaims.listsSolo | Ducci.LiftLists.solo |
| Exhaustive lifts, two groups in sorted order | DucciClaims.listsSortedTwo | Ducci.LiftLists.sorted_two |
| Exhaustive lifts, the two-orbit layout | DucciClaims.listsPairLayout | Ducci.LiftLists.pair_layout |
| Exhaustive lifts, the four-sign single-orbit layout | DucciClaims.listsSingleLayout | Ducci.LiftLists.single_layout |
| Exhaustive lifts, the odd-prime layout | DucciClaims.listsThirdLayout | Ducci.LiftLists.third_layout |
| Exhaustive lifts, no thresholds above the recorded range | DucciClaims.listsAboveZero | Ducci.LiftLists.above_zero |
| Exhaustive lifts, equivalence of one sorted tail and its visible thresholds | DucciClaims.listsTailsIff | Ducci.LiftLists.tails_iff |
| Exhaustive lifts, equivalence of an entire capped list and its tail | DucciClaims.listsReadoutIff | Ducci.LiftLists.readout_iff |
| Exhaustive lifts, equivalence for all four ordered observations | DucciClaims.listsTupleIff | Ducci.LiftLists.tuple_iff |
| Exhaustive lifts, additivity of the spatial action | DucciClaims.listsSpatialAdd | Ducci.LiftLists.spatial_add |
| Exhaustive lifts, coefficient reduction of the spatial action | DucciClaims.listsSpatialReduce | Ducci.LiftLists.spatial_reduce |
| Exhaustive lifts, coefficient reduction after flattening the return matrix | DucciClaims.listsFlatReduce | Ducci.LiftLists.flat_reduce |
| Exhaustive lifts, compatible linear Smith coordinates from all kernel sizes | DucciClaims.listsSmithIff | Ducci.LiftLists.smith_iff |
| Exhaustive lifts, invariance under changes above the last input digit | DucciClaims.listsObservedCongr | Ducci.LiftLists.observed_congr |
| Exhaustive lifts, unique representatives by digit sections | DucciClaims.listsSections | Ducci.LiftLists.sections |
| Exhaustive lifts, equivalence of integral and finite digit attainment | DucciClaims.listsAttainable | Ducci.LiftLists.attainable |
| Exhaustive lifts, uniqueness of the tuple, including units | DucciClaims.listsPresentsUnique | Ducci.LiftLists.presents_unique |
| Exhaustive lifts, counting by the equality relation on fibres | DucciClaims.listsSameCard | Ducci.LiftLists.same_card |
| Exhaustive lifts, number of integral tuples from the record chart and frequency law | DucciClaims.listsCountImage | Ducci.LiftLists.count_image |
| Exhaustive lifts, canonical coefficient representatives | DucciClaims.listsRepresentatives | Ducci.LiftLists.representatives |
| Exhaustive lifts, equality of finite and integral tuple images | DucciClaims.listsBounded | Ducci.LiftLists.bounded |
| Exhaustive lifts, exhaustive binary signs | DucciClaims.listsAllBinary | Ducci.LiftLists.all_binary |
| Exhaustive lifts, exhaustive odd signs at three | DucciClaims.listsAllPlain | Ducci.LiftLists.all_plain |
| Exhaustive lifts, all four cardinalities for actual return matrices | DucciClaims.listsFullLists | Ducci.LiftLists.full_lists |
| Exhaustive lifts, reduction of canonical representatives | DucciClaims.listsStandard | Ducci.LiftLists.standard, ZMod.natCast_zmod_val |
| Exhaustive lifts, input reduction discards higher digits | DucciClaims.listsTruncateAddition | Ducci.LiftLists.truncate, ZMod.natCast_self |
| Exhaustive lifts, bijective passage from any digit section to the residue arrays | DucciClaims.listsDigitBijection | DucciClaims.listsStandard, DucciClaims.listsTruncateAddition, DucciClaims.listsRepresentatives, DucciClaims.listsSections |
| Exhaustive lifts, actual record frequencies agree under every allowed digit section | DucciClaims.listsResidueFrequency | DucciClaims.listsDigitBijection, DucciClaims.listsRepresentatives, DucciClaims.listsObservedCongr |
| Exhaustive lifts, construction from residue data with all lifts and signed tests | DucciClaims.listsCertify | Ducci.LiftLists.certify, Ducci.LiftLists.read_exists, Ducci.LiftLists.match_of_grid, Ducci.LiftLists.smith_iff, DucciClaims.listsResidueFrequency, Ducci.LiftParameters.actual_law |
| Exhaustive lifts, the binary scalar case with tame orders 3 and 3 at precision four | DucciClaims.listsFirstLists | Ducci.LiftLists.first_lists, Ducci.LiftLists.read_exists, Ducci.LiftLists.match_of_grid, Ducci.LiftLists.smith_iff, DucciClaims.listsResidueFrequency, Ducci.LiftParameters.actual_law |
| Exhaustive lifts, the binary scalar case with tame orders 7 and 7 at precision three | DucciClaims.listsSecondLists | Ducci.LiftLists.second_lists, Ducci.LiftLists.read_exists, Ducci.LiftLists.match_of_grid, Ducci.LiftLists.smith_iff, DucciClaims.listsResidueFrequency, Ducci.LiftParameters.actual_law |
| Exhaustive lifts, the ternary scalar case with tame orders 4 and 8 at precision three | DucciClaims.listsThirdLists | Ducci.LiftLists.third_lists, Ducci.LiftLists.read_exists, Ducci.LiftLists.match_of_grid, Ducci.LiftLists.smith_iff, DucciClaims.listsResidueFrequency, Ducci.LiftParameters.actual_law |
| Exhaustive lifts, the binary two by two case with tame orders 3 and 3 at precision two | DucciClaims.listsFourthLists | Ducci.LiftLists.fourth_lists, Ducci.LiftLists.read_exists, Ducci.LiftLists.match_of_grid, Ducci.LiftLists.smith_iff, DucciClaims.listsResidueFrequency, Ducci.LiftParameters.actual_law |
| Exhaustive lifts, the residue determinant is unchanged by a coefficient lift | DucciClaims.listsUnchanged | Ducci.LiftLists.unchanged, Ducci.Grid.Orbit.det_levels |
| Exhaustive lifts, the number of coefficient arrays for every matrix dimension | DucciClaims.listsInputSize | Ducci.LiftLists.Residues, Nat.card_fun, Nat.card_zmod |
| Exhaustive lifts, entry count of a full list after truncation | DucciClaims.listsLength | Ducci.LiftLists.smith_iff |
| Exhaustive lifts, combined entry count of the four lists from one lift | DucciClaims.listsTupleSize | DucciClaims.listsLength |
| Exhaustive lifts, one unique complete tuple per residue input and the integral image count | DucciClaims.listsRunOfCertificate | DucciClaims.listsTupleSize, DucciClaims.listsInputSize, DucciClaims.ListCertificate |
| Exhaustive lifts, all four rows with the counts of lifts, outputs and entries per input | DucciClaims.listsTable | DucciClaims.listsRunOfCertificate, DucciClaims.listsFirstLists, DucciClaims.listsSecondLists, DucciClaims.listsThirdLists, DucciClaims.listsFourthLists |
| Exhaustive lifts, the numbers of comparisons and truncated entries over the four rows | DucciClaims.listsComparisonSizes | DucciClaims.listsTable |

## Complete lists for the four lift experiments

The targets refer to the table *Exhaustive lifts of return matrices* and the following paragraph. Write N for the precision in the paper, m for N−2 in Lean and u for the matrix size. At each row the polynomial is P₀+pB. Each of the u²b coefficients of B ranges over the residues modulo p^(N−1). In the first two rows P₀ is 1+X. In the third row it is (X²−1)(1+X). In the fourth row its two rows are (1+X,1) and (0,X+X²).

| Target | p | b,t | u | N | Lifts | Ordered records | Complete tuples | Entries per lift |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| listsFirstLists | 2 | 3,3 | 1 | 4 | 512 | 12 | 12 | 18 |
| listsSecondLists | 2 | 7,7 | 1 | 3 | 16384 | 81 | 45 | 42 |
| listsThirdLists | 3 | 4,8 | 1 | 3 | 6561 | 3 | 3 | 32 |
| listsFourthLists | 2 | 3,3 | 2 | 2 | 4096 | 16 | 10 | 36 |

For s,r in {0,1}, the spatial length is b p^s and the return time is t p^r. The operator acts as P(S) raised to that time minus the identity, with S the cyclic forward shift on labelled coordinates. A Smith list is witnessed by two compatible linear isomorphisms over the rings of residues modulo p^a at every precision a. The tuple contains four multisets. Each one retains units and multiplicities, truncating all exponents, including infinity, at s+r+N. Its cardinality is u b p^s.

**Counting and reconstruction.** The target `listsFullLists` gives all four cardinalities of the actual finite images. The generic certificate in `listsCertify` uses the residue field seed, the record chart, the layout and the numerical row identity of the source theorem. Its four specializations are unconditional. Each certificate constructs a splitting tower and a full set of orbit representatives. It proves the logarithmic test, recovers a unique signed record for every integral input, and produces compatible Smith coordinates with the correct threshold counts for all four observations. For any two inputs, their complete tuples agree exactly when the four sorted tails, including the orbit multiplicities, agree.

**Residue inputs.** The bijection in `listsDigitBijection` and the counting identity in `listsResidueFrequency` transfer the digit law to the canonical residue representatives. Each certificate counts the ordered records on this finite domain. For each specific ordered record r its frequency is free^(m+1) times `mass (p^w) r`, where w is the common orbit size and free is the size of the kernel of the first variation. The respective pairs (w,free) are (2,2), (3,2), (2,9) and (2,256). The finite and integral images coincide.

**Scope of the sizes.** The target `listsTable` proves the input counts and complete image counts and shows that every input gives a unique tuple of the displayed size. Summing across the four rows gives 110,212 observations and 1,054,752 truncated entries in `listsComparisonSizes`. These are proved sizes of the comparison domain. The targets do not replay the separate elimination runs or inspect stored answers entry by entry.

## Local checks

Challenge imports only Mathlib. Solution imports the frozen LiftLists module. The solution records how the signed determinant test agrees with the source observation, and identifies the scalar inclusion by its projections. The readout and matching lemmas are used in the certificate for the constructed grid. They are not separate targets over arbitrary grid data. Sixteen reflexive equalities in the alias log compare the shared definitions with the original ones. The strict, raw and normalized comparisons and the axiom checks are local. Official Palomar preflight is separate.
