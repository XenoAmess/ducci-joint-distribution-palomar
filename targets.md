# Comparison scope

| Paper | Comparator target | Proof dependencies used by the wrapper |
| --- | --- | --- |
| Theorem 4.4, validity of the depth two test configurations | DucciClaims.minimumAtTwoValid | Ducci.atTwo_valid |
| Theorem 4.4, counts distinguishing the depth two configurations | DucciClaims.minimumAtTwoRead | Ducci.atTwo_read |
| Theorem 4.4, the exceptional case for the total weight | DucciClaims.minimumTotalForced | Ducci.total_forced |
| Theorem 4.4, necessary and sufficient binary observation types | DucciClaims.minimumSignedMinimum | Ducci.signed_minimum |
| Theorem 4.4, recovery of individual binary orbit records | DucciClaims.minimumSignedIdentifies | Ducci.signed_identifies |
| Theorem 4.4, the empty zero set | DucciClaims.minimumSignedEmpty | Ducci.signed_empty |
| Theorem 4.4, a single observation at odd primes | DucciClaims.minimumOddMinimum | Ducci.odd_minimum |
| Theorem 4.4, recovery of individual positive records | DucciClaims.minimumOddIdentifies | Ducci.odd_identifies |
| Theorem 4.4, unique depths for nested live sets | DucciClaims.minimumLayersToDepths | Ducci.layers_to_depths |
| Theorem 4.4, retained thresholds and equality of capped depths | DucciClaims.minimumReachesTruncated | Ducci.reaches_truncated |
| Theorem 4.4, prescribed signs and exact depths at each threshold | DucciClaims.minimumPrescribedIff | Ducci.Grid.Orbit.prescribed_iff |
| Theorem 4.4, visibility of a sign at the given orders | DucciClaims.minimumSignVisible | Ducci.Grid.Orbit.sign_visible |
| Theorem 4.4, weighted counts for all four types | DucciClaims.minimumBinaryCount | Ducci.Grid.Orbit.binary_count |
| Theorem 4.4, realization of every valid signed record | DucciClaims.minimumBinaryLift | Ducci.Grid.Orbit.binary_lift |
| Theorem 4.4, extraction of valid signed records from a lift | DucciClaims.minimumBinaryLayers | Ducci.Grid.Orbit.binary_layers |
| Theorem 4.4, both directions for a signed family | DucciClaims.minimumBinaryCorrespondence | Ducci.Grid.Orbit.binary_correspondence |
| Theorem 4.4, transport to another equivalent list comparison | DucciClaims.minimumBinaryMinimal | Ducci.Grid.Orbit.binary_minimal |
| Theorem 4.4, both directions for a positive family | DucciClaims.minimumSingleCorrespondence | Ducci.Grid.Orbit.single_correspondence |
| Theorem 4.4, order independence for the positive sign | DucciClaims.minimumSingleCount | Ducci.Grid.Orbit.single_count |
| Theorem 4.4, full or capped grid lists from their heights | DucciClaims.minimumGridHeights | Ducci.Grid.Orbit.height_iff |
| Theorem 4.4, heights of the Smith lists from the actual determinants | DucciClaims.minimumOrbitHeights | Ducci.Grid.Orbit.observed_height |
| Theorem 4.4, binary record correspondence for the matrix rectangle | DucciClaims.minimumBinaryBox | Ducci.Grid.Orbit.Representatives.binary_box |
| Theorem 4.4, binary record correspondence for the return strip | DucciClaims.minimumBinaryStrip | Ducci.Grid.Orbit.Representatives.binary_strip |
| Theorem 4.4, positive record realization for the matrix rectangle | DucciClaims.minimumPositiveBox | Ducci.Grid.Orbit.Representatives.positive_box |
| Theorem 4.4, positive record realization for the return strip | DucciClaims.minimumPositiveStrip | Ducci.Grid.Orbit.Representatives.positive_strip |
| Theorem 4.4, classification and identification for every realized binary family | DucciClaims.minimumBinaryCriterion | Ducci.signed_minimum, Ducci.signed_empty, Ducci.signed_identifies, Ducci.Grid.Orbit.binary_count |
| Theorem 4.4, classification and identification for the positive sign | DucciClaims.minimumPositiveCriterion | Ducci.odd_minimum, Ducci.odd_identifies, Ducci.Grid.Orbit.single_count |
| Theorem 4.4, binary classification and identification for the matrix family | DucciClaims.minimumBinaryBoxTest | Ducci.Grid.Orbit.Representatives.binary_box, DucciClaims.minimumBinaryCriterion |
| Theorem 4.4, binary classification and identification for the return family | DucciClaims.minimumBinaryStripTest | Ducci.Grid.Orbit.Representatives.binary_strip, DucciClaims.minimumBinaryCriterion |
| Theorem 4.4, positive-sign classification and identification for the matrix family | DucciClaims.minimumPositiveBoxTest | Ducci.Grid.Orbit.Representatives.positive_box, DucciClaims.minimumPositiveCriterion |
| Theorem 4.4, positive-sign classification and identification for the return family | DucciClaims.minimumPositiveStripTest | Ducci.Grid.Orbit.Representatives.positive_strip, DucciClaims.minimumPositiveCriterion |
| Theorem 4.4, transfer of both criteria to Smith lists with common unit deletions | DucciClaims.minimumSmithLists | Ducci.Grid.global_kernel_profile, Ducci.KernelProfile.unique, Ducci.Grid.Orbit.height_iff, Ducci.Grid.Orbit.observed_height |

## Scope and hypotheses

Theorem 4.4 in *Local Smith forms for two cyclic shifts and modular Ducci systems* asks which collections of orders determine all the Smith lists, and when the lists identify individual orbit records. This batch combines the finite-set criteria in Ducci.lean with all thirteen theorems in MinimalLists.lean. Seven additional targets derive the criteria for determinant measurements and transfer them to Smith lists.

- **Observation model.** Order pairs are arbitrary nonnegative integers. Their types `common`, `first`, `second` and `total` stand for 00, 10, 01 and 11. A true bit of the sign pair means a minus sign. At index `j` the determinant must be divisible by the prime to the power `j+2`. The cap `none` retains all indices. With `some N`, the condition `retained C 0` means that N is at least two, and the retained indices satisfy `j+2 ≤ N`. A separate depth convention counts how many of these successive thresholds are reached, with zero for an empty record and infinity for a zero determinant.
- **Classifying the orders.** The orbit weight is its cardinality. If there are no orbits the empty collection determines the lists. For a nonempty set of orbits at an odd prime, any one observation suffices and at least one is required. At two both 10 and 01 are necessary. Type 11 is required unless the cap is two and every orbit has size two. Type 00 is required exactly when distinct subsets can have equal weight. The criteria prove necessity and sufficiency for an arbitrary collection, including repeated observation types.
- **Identifying the records.** The full family of heights recovers every orbit's sign and depth through the cap exactly when subset weights are injective. `identifying` compares divisibility separately for each orbit, sign and retained threshold. The nested live sets describe finite depths, infinite depths and the absence of a record. The targets on uniqueness and truncation justify the encoding.
- **Both lift families.** `LiftData` describes one representative per orbit, its positive period and its roots in a common integral ring. The four targets ending in `BoxTest` or `StripTest` apply the criteria directly to determinants of a matrix polynomial with rectangular coefficient increments, or to the return symbol after changing the spatial polynomial. They require the vanishing and slope conditions at the chosen representatives. The two binary correspondences prove both extraction and realization. For the positive sign the construction realizes every nested family, and extraction follows from divisibility. The positive-sign tests use only that sign and give the odd-prime conclusion when it exhausts the admissible signs.
- **Smith lists.** `minimumSmithLists` treats any family with fixed reduced determinant, complete sign coverage, the slope condition on the grid, and orbit representatives covering all residue zeros. Each supplied list is specified by its length and kernel counts at all precisions after restoring the common number of deleted units. These are the full lists for zero deletions, and allow the unit deletion of the return construction. The proof obtains the grid table and positivity of its depths from the grid theorem, uses uniqueness from the kernel counts and cancels the common units. It proves both directions between the list criteria and the determinant criteria used by the four family tests. The abstract transport lemma `minimumBinaryMinimal` states its comparison hypothesis explicitly. The concrete family tests and the Smith list transfer do not take that comparison as an assumption.

## Local verification

Challenge.lean imports Mathlib only. Solution.lean imports MinimalLists. The comparison checks all target types and reachable definitions. The audit checks the axioms used by every target proof. The local receipt distinguishes the compiled modules from reused dependencies. Official Palomar preflight and registration are separate steps.
