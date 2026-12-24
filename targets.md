# Comparison scope

| Paper | Comparator target | Main proof dependencies |
| --- | --- | --- |
| Corollaries 4.3 and 4.6, heights determine capped or complete entries | DucciClaims.heightRecovery | Ducci.Grid.Orbit.height_iff |
| Corollary 4.6, Smith height as an orbit sum | DucciClaims.orbitHeight | Ducci.Grid.Orbit.observed_height |
| Corollary 4.6, signed divisibility equals Family.table | DucciClaims.measuredTable | Ducci.LiftRealization.Family.table |
| Corollary 4.6, unique actual record tuple for all orders | DucciClaims.recordTable | Ducci.Grid.Orbit.Representatives.first, Ducci.LiftRealization.Family.value_zero, Ducci.LiftRealization.Family.orbit_tuple, measuredTable, Ducci.LiftRealization.Family.unique_sign |
| Corollary 4.6 and Theorem 4.7, integral input through all observed heights | DucciClaims.integralTable | Ducci.Grid.Tower.exists_grid, Ducci.Grid.Tower.domain, Ducci.Grid.Orbit.system, Ducci.Grid.Orbit.det_levels, recordTable, orbitHeight |
| Corollary 4.6, single-orbit probabilities | DucciClaims.emptyMass | Ducci.CoefficientLaw.mass_none |
| Corollary 4.6, single-orbit probabilities | DucciClaims.cappedMass | Ducci.CoefficientLaw.mass_capped |
| Corollary 4.6, single-orbit probabilities | DucciClaims.interiorMass | Ducci.CoefficientLaw.mass_interior |
| Corollary 4.6, single-orbit probabilities | DucciClaims.totalMass | Ducci.CoefficientLaw.mass_total |
| Corollary 4.6, single-orbit probabilities | DucciClaims.orbitFactor | Ducci.CoefficientLaw.factor |
| Section 4, recovery of signed counts | DucciClaims.readTail | Ducci.CoefficientLaw.read_table |
| Section 4, recovery of signed counts | DucciClaims.tailDifference | Ducci.CoefficientLaw.tail_step |
| Section 4, recovery of signed counts | DucciClaims.tableFit | Ducci.CoefficientLaw.tableEvent_iff |
| Section 4, recovery of signed counts | DucciClaims.oddInverse | Ducci.CoefficientLaw.odd_inverse |
| Section 4, recovery of signed counts | DucciClaims.binaryInverse | Ducci.CoefficientLaw.binary_inverse |
| Section 4, recovery of signed counts | DucciClaims.oddCheck | Ducci.CoefficientLaw.odd_check |
| Section 4, recovery of signed counts | DucciClaims.binaryCheck | Ducci.CoefficientLaw.binary_check |
| Section 4, recovery of signed counts | DucciClaims.fitWeights | Ducci.CoefficientLaw.weights_of_fit |
| Section 4, recovery of signed counts | DucciClaims.fitDifferences | Ducci.CoefficientLaw.differences_of_fit |
| Section 4, recovery of signed counts | DucciClaims.fitUnique | Ducci.CoefficientLaw.extract_of_fit |
| Section 4, sampling and coefficient extraction | DucciClaims.markedCoefficient | Ducci.CoefficientLaw.coefficient |
| Section 4, sampling and coefficient extraction | DucciClaims.tableCoefficient | Ducci.CoefficientLaw.unlabelled |
| Section 4, sampling and coefficient extraction | DucciClaims.expandedCoefficient | Ducci.CoefficientLaw.unlabelled_explicit |
| Section 4, sampling and coefficient extraction | DucciClaims.positiveCoefficient | Ducci.CoefficientLaw.attainable |
| Section 4, sampling and coefficient extraction | DucciClaims.rejectMismatch | Ducci.CoefficientLaw.rejected |
| Section 4, sampling and coefficient extraction | DucciClaims.rejectNegative | Ducci.CoefficientLaw.negative_rejected |
| Section 4, sampling and coefficient extraction | DucciClaims.rejectOdd | Ducci.CoefficientLaw.odd_disagreement |
| Section 4, sampling and coefficient extraction | DucciClaims.binarySeven | Ducci.CoefficientLaw.binary_seven |
| Section 4, sampling and coefficient extraction | DucciClaims.binaryThree | Ducci.CoefficientLaw.binary_three |
| Section 4, three coefficients over the field of five elements | DucciClaims.cubeFormula | Ducci.CoefficientLaw.cube_identity |
| Section 4, three coefficients over the field of five elements | DucciClaims.fiveOrbit | Ducci.CoefficientLaw.five_frobenius |
| Section 4, three coefficients over the field of five elements | DucciClaims.fiveKernel | Ducci.CoefficientLaw.five_kernel |
| Section 4, three coefficients over the field of five elements | DucciClaims.fiveDepth | Ducci.CoefficientLaw.five_depth |
| Section 4, three coefficients over the field of five elements | DucciClaims.fiveCounts | Ducci.CoefficientLaw.five_counts |
| Section 4, three coefficients over the field of five elements | DucciClaims.fiveResidueGrid | Ducci.CoefficientLaw.five_residue_grid |
| Section 4, three coefficients over the field of five elements | DucciClaims.fiveSlope | Ducci.CoefficientLaw.five_slope |
| Section 4, three coefficients over the field of five elements | DucciClaims.fiveTableValues | Ducci.CoefficientLaw.five_table |
| Section 4, three coefficients over the field of five elements | DucciClaims.fiveHistogram | Ducci.CoefficientLaw.five_histogram |
| Section 4, probability of determinant heights including all rejection cases | DucciClaims.heightProbability | Ducci.LiftRealization.Family.Sampling.unique, measuredTable, Ducci.LiftRealization.Family.unique_sign, Ducci.CoefficientLaw.unlabelled, Ducci.CoefficientLaw.rejected |
| Section 4, exact coefficient formula on box perturbations | DucciClaims.boxHeightLaw | Ducci.Grid.Orbit.Representatives.first, heightProbability |
| Section 4, exact coefficient formula on return polynomial perturbations | DucciClaims.stripHeightLaw | Ducci.Grid.Orbit.Representatives.first, Ducci.LiftRealization.Grid.returnAt, heightProbability |

## Scope and hypotheses

The targets refer to *Local Smith forms for two cyclic shifts and modular Ducci systems*. At cap m+2, the recorded sign and index k specify additional depth k, with k = m including all larger depths. The value none means no allowed signed determinant vanishes modulo p². Infinite Smith exponents count above every finite threshold.

- The heightRecovery target compares two entry lists with the same grid of zeros, positive terminal depths, and the same order and matrix parameters. Its equivalence includes both complete and capped lists.
- The orbitHeight target starts with an integral matrix and its given list, specified by rank and kernel counts at every precision after restoring any deleted units. A complete set of orbit representatives, the reduced slope test and all admissible signs are required. The result counts entries strictly above s+r+1+n by the signed determinants divisible by p^(n+2), weighted by orbit degree.
- The measuredTable and recordTable proofs identify that divisibility sum with Family.table. The latter also proves uniqueness of the tuple from the initial signed digits. The integralTable target starts from a prime and the two coprime orders, constructs the tower, roots and representatives, and takes the slope test on the original matrix. One record tuple at each cap works for every pair of orders, every retained threshold, and every list satisfying the kernel counts.
- The probability targets use actual finite digit samples. The family assumption states the linear variation through the Jacobian and the initial distinct residues. The coefficient formula requires a surjective first digit map and an inverse for the sign admission sums. There are separate proofs of the odd and binary inverses, signed tail recovery, and the zero probabilities for mismatched or negative observations. The rejection implications also apply without a surjectivity assumption.
- The heightProbability, boxHeightLaw and stripHeightLaw targets count samples using divisibility of the resulting determinants directly. They give zero on an inconsistent input and the extracted coefficient on a consistent input. The two polynomial targets allow arbitrary sections lifting the coefficient digits. They take the given representatives and slope and zero hypotheses at those representatives. The height identification for a Smith list is in orbitHeight and integralTable.
- The dyadic numerical targets assume the stated field sizes and number of signs. For two degree-three orbits the possible full-order heights 0, 3 and 6 have probabilities 1/4, 1/2 and 1/4 under surjective sampling. With a single degree-two orbit every observed tuple has height 2. At five the three free coefficients have 125 assignments. The histogram gives five assignments with all four heights equal to two, 120 with all four zero, and no assignment producing the indicated inconsistent observation.

## Verification

Challenge imports Mathlib modules only. Solution imports Thresholds and CoefficientLaw. Local Strict, Raw and Compare check the types and reachable definitions in separate imported environments. Raw also checks the common declarations inside the wrapper namespace. Audit identifies the axiom dependencies of each configured proof. The receipt records digests and distinguishes reused objects from local compilations. Official preflight is separate.
