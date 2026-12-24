# Comparison scope

| Paper | Comparator target | Main proof dependencies |
| --- | --- | --- |
| Theorem 4.1, representative field size | DucciClaims.orbitalSize | Ducci.Grid.Orbit.small_size |
| Theorem 4.1, size at a representative | DucciClaims.representativeSize | Ducci.Grid.Orbit.Representatives.size |
| Theorem 4.1, construction over the original integral coefficients | DucciClaims.orbitSetup | Ducci.Grid.Orbit.lifting_setup, Ducci.Grid.Tower.slope_iff |
| Theorem 4.1, slopes in the ambient residue field | DucciClaims.distinctPartials | Ducci.Grid.Orbit.Representatives.distinct_partials |
| Theorem 4.1, distinct first digits at the signed roots | DucciClaims.firstDigits | Ducci.Grid.Orbit.Representatives.first |
| Theorem 4.1, box records for every injective sign choice | DucciClaims.boxRecords | Ducci.Grid.Orbit.Representatives.box_records |
| Theorem 4.1, return records for every injective sign choice | DucciClaims.stripRecords | Ducci.Grid.Orbit.Representatives.strip_records |
| Theorem 4.1, prescription in a fixed box congruence class | DucciClaims.prescribeBox | Ducci.Grid.Orbit.Representatives.prescribe_box |
| Theorem 4.1, prescription in a fixed return congruence class | DucciClaims.prescribeStrip | Ducci.Grid.Orbit.Representatives.prescribe_strip, Ducci.Grid.Orbit.Representatives.return_identity, Ducci.LiftRealization.Grid.returnAt, Ducci.Grid.Orbit.Representatives.zero_simple |
| Theorem 4.1, number of signed choices | DucciClaims.numberOfSigns | Fintype.card_eq_one_iff |
| Theorem 4.1, dyadic signature test | DucciClaims.binarySigns | firstDigits |
| Theorem 4.1, odd-prime signature test | DucciClaims.singleSign | firstDigits, numberOfSigns |
| Theorem 4.1, integral box and all signed choices | DucciClaims.boxLift | orbitSetup, Ducci.Grid.Tower.domain, boxRecords, numberOfSigns, prescribeBox |
| Theorem 4.1, integral return polynomial and all signed choices | DucciClaims.stripLift | orbitSetup, Ducci.Grid.Tower.domain, stripRecords, numberOfSigns, prescribeStrip |
| Corollary 4.6, exact box record frequencies | DucciClaims.boxLaw | Ducci.Grid.Orbit.Representatives.first, Ducci.LiftRealization.Family.determinant_law |
| Corollary 4.6, exact return record frequencies | DucciClaims.stripLaw | Ducci.Grid.Orbit.Representatives.first, Ducci.LiftRealization.Grid.returnAt, Ducci.LiftRealization.Family.determinant_law |
| Theorem 4.7, box rank test and optimal position count with congruence bijection | DucciClaims.boxCoordinates | Ducci.Grid.Orbit.Representatives.first, DucciClaims.coordinateProof, Ducci.LiftRealization.Family.coordinates, Ducci.LiftRealization.Family.divided_bijection, Ducci.LiftRealization.minimum_coordinates, Ducci.LiftRealization.coordinate_budget |
| Theorem 4.7, strip rank test and optimal position count with congruence bijection | DucciClaims.stripCoordinates | Ducci.Grid.Orbit.Representatives.first, Ducci.LiftRealization.Grid.returnAt, DucciClaims.coordinateProof, Ducci.LiftRealization.Family.coordinates, Ducci.LiftRealization.Family.divided_bijection, Ducci.LiftRealization.minimum_coordinates, Ducci.LiftRealization.coordinate_budget |

## Scope and hypotheses

The targets refer to *Local Smith forms for two cyclic shifts and modular Ducci systems*. Integral coefficients are compatible systems modulo all powers of p. The box uses all positions in the b by t rectangle in each matrix entry. The strip uses the first b spatial powers in each entry of the polynomial return matrix.

- Theorem 4.1 has two combined targets, boxLift and stripLift. For a prime p and positive b and t coprime to p, the proof constructs the tower and embeds the integral coefficient ring. Given the original matrix and the slope test on its reduction, the proof constructs one lifted pair per Frobenius orbit of zeros and computes the field size at each pair. The box and return conclusions both use the full set of signs. A true bit negates the corresponding lifted root. There are four pairs at p = 2 and one elsewhere.
- An empty record excludes divisibility by p² at every sign. A marked record requires exactly p^(2+n) at the selected sign for a finite additional depth n, or exactly zero for infinite depth. It excludes divisibility by p² at the other signs. All records can be realized together precisely when each requested empty record has fewer signs than elements in its residue field. For any positive h one can prescribe a compatible determinant at a chosen sign on each orbit and preserve the divisibility tests through h at every sign.
- The separate record, law and coordinate targets also allow a nonempty finite injective selection of admissible sign pairs. They take the representatives and the zero and slope hypotheses at those pairs as input. LiftData states the ring, reduction, approximation, completeness and root conditions. The combined targets supply these data.
- Corollary 4.6 gives exact counts for m+1 digits of the coefficient increment, measured at determinant precision m+2. The section lifting a coefficient array modulo p may be arbitrary. The two sides are cross-multiplied, with one factor per orbit. The local factor is (Q-e)Q^m for the empty record, 1 at the cap, and (Q-1)Q^(m-k-1) at a marked depth k below the cap, where Q is the residue field size and e the number of signs.
- Theorem 4.7 constructs the additive map of first digits from the variation of the signed determinants and proves its surjectivity. For any chosen positions and fixed background, surjectivity of the restricted map is equivalent both to equality of the laws of all weighted tail counts and to the stated single-sign probability. These tests use the canonical digit lifts. The order family must contain one order admitting just that sign. A basis of positions of cardinality equal to the sum of the orbit degrees exists, and fewer positions cannot suffice. Whenever the restricted map is bijective, the determinants divided by p give a bijection preserving and reflecting every p-power congruence for any choice of one sign per orbit.

The comparison for Corollary 4.6 stops at the finite record law. The comparison for Theorem 4.7 uses the weighted tail tables. Identifying these observables with the truncated Smith lists is a separate step using the grid and recovery results.

## Verification

Challenge imports Mathlib modules only. Solution imports the first-party proof modules through LiftConditions. Strict checks the exact declaration types, including universe parameter names. Raw also checks shared definitions in the wrapper namespace. Compare permits normalized universe parameter names. Audit prints the axiom dependencies of every configured theorem in Solution. The local receipt lists source and object hashes and direct imports. Official preflight is separate.
