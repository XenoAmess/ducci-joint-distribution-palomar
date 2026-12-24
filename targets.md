# Comparison scope

| Paper | Comparator target | Main proof dependencies |
| --- | --- | --- |
| Corollary 4.6 and Theorem 4.7, determinant samples | DucciClaims.sampleValueRecord | Ducci.LiftRealization.Family.value_record |
| Corollary 4.6 and Theorem 4.7, determinant samples | DucciClaims.sampleActualTable | Ducci.LiftRealization.Family.actual_table |
| Corollary 4.6 and Theorem 4.7, determinant samples | DucciClaims.sampleTableFrequency | Ducci.LiftRealization.Family.Sampling.table_frequency |
| Theorem 4.7, samples on free positions | DucciClaims.sampleRestrictedValue | Ducci.LiftRealization.Family.restricted_value |
| Theorem 4.7, samples on free positions | DucciClaims.sampleFreeRepresentatives | Ducci.LiftRealization.Family.free_representatives |
| Theorem 4.1 and Corollary 4.6, signed polynomial values | DucciClaims.sampleRectangleValue | Ducci.LiftRealization.Signed.rectangle_value |
| Theorem 4.1 and Corollary 4.6, signed polynomial values | DucciClaims.sampleStripValue | Ducci.LiftRealization.Signed.strip_value |
| Theorem 4.7, samples on free positions | DucciClaims.sampleReductionKernel | Ducci.LiftRealization.Family.reduction_kernel |
| Theorem 4.7, samples on free positions | DucciClaims.sampleFreeDigits | Ducci.LiftRealization.Family.Sampling.free_digits |
| Theorem 4.7, samples on free positions | DucciClaims.sampleSquare | Ducci.LiftRealization.Family.Sampling.square |

## Scope and hypotheses

These ten targets refer to the sampling argument in *Local Smith forms for two cyclic shifts and modular Ducci systems*. The cap is m+2 and an inner index k denotes depth k+2. A signed record is read from the divisibility of an evaluated determinant. The first digit map acts on matrix coefficients through the trace against the adjugate. The hypotheses specify the reduction and the distinct initial residues needed for the signed tests.

- The first two targets identify divisibility at every retained threshold with a recorded sign and index, then sum over the orbits allowed at the given order. The frequency target counts arbitrary events of these finite tables directly on coefficient digit vectors.
- The restriction identity expands the evaluated matrix on a fixed background with added coefficients supported on U. The two polynomial identities expand the increments using the box and line monomials. In the return family the increment has a minus sign because the matrix polynomial has the form YI minus P.
- The representative theorem uses an arbitrary section of reduction in an integral domain. The free digit target specializes to compatible residues and writes the canonical lift from the restricted sampling data as the natural representative of each residue. Both assert uniqueness of the digit vector modulo the given power of p.
- The square target assumes D free positions and surjectivity of the columns onto a product of residue fields of total cardinality p^D. Dividing the selected determinants by p gives a bijection of the integral coefficient space onto the product of local rings. It preserves and reflects congruence at every precision.

## Verification

Challenge imports only Mathlib modules. Solution imports SampledTables. The comparison is local. Strict checks the exact types of reachable declarations. Raw additionally checks common definitions in the wrapper namespace. Compare normalizes universe names. Audit records the axioms used by each proof. The receipt lists source and object digests and direct imports, separating reused dependencies from local compilation. Official preflight is separate.
