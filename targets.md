# Comparison scope

| Paper | Comparator target | Proof dependencies used by the wrapper |
| --- | --- | --- |
| Theorem 1.1, integral Smith form | DucciClaims.integralLinearSmith | Ducci.Grid.integral_smith |
| Theorem 1.1, compatible linear coordinates | DucciClaims.linearMatrixTower | Ducci.matrix_linear_smith_tower |
| Theorem 1.1, prescribed list | DucciClaims.linearGridProfile | Ducci.Grid.matrixAct_linear_smith_profile |
| Theorem 1.1, splitting extension | DucciClaims.splitRoots | Ducci.Grid.Tower.exists_grid |
| Theorem 1.1, exhaustion of residue roots | DucciClaims.fullRootList | Ducci.Grid.Tower.complete |
| Theorem 1.1, one-step lifting | DucciClaims.liftOneRoot | Ducci.Grid.lift_root |
| Theorem 1.1, root lifting | DucciClaims.liftRootSystems | Ducci.Grid.lift_roots |
| Theorem 1.1, one-step uniqueness | DucciClaims.uniqueRootStep | Ducci.Grid.Tower.root_unique_step |
| Theorem 1.1, uniqueness of compatible lifts | DucciClaims.uniqueRootLift | Ducci.Grid.Tower.root_unique |
| Theorem 1.1, lifted Frobenius action | DucciClaims.liftConjugate | Ducci.Grid.Tower.conjugate |
| Theorem 1.1, signed evaluations | DucciClaims.signedFrobenius | Ducci.Grid.Tower.signed_frobenius |
| Theorem 1.1, Frobenius orbits | DucciClaims.orbitDepth | Ducci.Grid.Tower.depth_conjugate |
| Theorem 1.1, prime-field fixed points | DucciClaims.residueFrobenius | Ducci.Grid.Tower.frobenius_fixed |
| Theorem 1.1, logarithmic derivatives | DucciClaims.towerSlope | Ducci.Grid.Tower.slope_iff |
| Corollary 1.2, integral return | DucciClaims.integralReturn | Ducci.Grid.integral_return |
| Corollary 1.2, kernel recurrence | DucciClaims.timeRecurrence | Ducci.Grid.timeSymbol_kernel |
| Corollary 1.2, elimination of time | DucciClaims.gridReturnCount | Ducci.Grid.return_count |
| Corollary 1.2, removal of units | DucciClaims.returnDeletesUnits | Ducci.Grid.return_deletes_units |
| Corollary 1.2, return profile | DucciClaims.returnProfile | Ducci.Grid.return_profile |
| Corollary 1.2, both diagonal models | DucciClaims.timeSymbolSmith | Ducci.Grid.timeSymbol_smith |
| Corollary 1.2, signed return list | DucciClaims.globalReturn | Ducci.Grid.global_return_profile |
| Corollary 1.2, scalar time symbol | DucciClaims.scalarValue | Ducci.Grid.scalarTime_zero |
| Corollary 1.2, logarithmic slope | DucciClaims.scalarTimeSlope | Ducci.Grid.scalarTime_slope |
| Corollary 1.2, exclusion of prime-field slopes | DucciClaims.scalarTimeTest | Ducci.Grid.scalarTime_test |
| Corollary 1.2, Ducci specialization | DucciClaims.ducciReturnCount | Ducci.Grid.ducci_fixed_count |
| Theorem 5.1, cubic exception | DucciClaims.binaryDepth | Ducci.BinaryReturn.depth_iff |
| Theorem 5.1, size of the zero grid | DucciClaims.binaryGridSize | Ducci.BinaryReturn.grid_card |
| Theorem 5.1, number of infinite entries | DucciClaims.binaryInfiniteCount | Ducci.BinaryReturn.exceptional_card |
| Theorem 5.1, all finite precisions | DucciClaims.binaryReturn | Ducci.BinaryReturn.binary_return |
| Theorem 5.1, integral return map | DucciClaims.integralBinaryReturn | Ducci.BinaryReturn.integral_binary_return |

## Scope and assumptions

This batch covers the integral grid and binary return results in *Local Smith forms for two cyclic shifts and modular Ducci systems*. Each row points to the theorem used in Solution.lean. The integral operator acts on labelled arrays. The exponent `some 0` denotes a unit and `none` denotes a zero diagonal entry.

- **Theorem 1.1.** `integralLinearSmith` starts from a prime and two positive orders coprime to it. It constructs the splitting tower and both complete root systems. For every nonempty finite square matrix with integral polynomial entries satisfying the residue logarithmic derivative condition, the conclusion includes compatible root lifts, the signed depth test, the complete list of kernel sizes and two linear equivalences over the inverse limit. Separate targets establish uniqueness of the root lifts, Frobenius invariance of the signed tests and constancy of depths on conjugate zeros. `linearGridProfile` takes a specified kernel profile and produces linear coordinate changes compatible with every reduction.
- **Corollary 1.2.** `integralReturn` starts with a grid profile for the symbol `YI-P(X)` of an integral matrix polynomial. It produces a return profile and the exact multiplicity of deleted units. `returnProfile` gives the actual list construction. `returnDeletesUnits` compares two given profiles, and `timeSymbolSmith` compares diagonal presentations at every positive precision. Neither comparison requires the slope condition. `globalReturn` derives the return profile on a given split coefficient tower under the determinant test for compatible spatial polynomials. The scalar criterion tests exclusion from the prime field at every relevant root.
- **Theorem 5.1.** Both `binaryReturn` and `integralBinaryReturn` take arbitrary positive length and return time. Their conclusions include the four-row list and all fixed counts. The first gives compatible linear coordinates at every finite precision. The second gives two linear equivalences over the inverse limit for the integral Ducci return map. The statement spells out the step as `x i + x (i+1)`. The supporting claims identify the cubic exception and the multiplicities of residue zeros and infinite entries.

## Local verification

Challenge.lean imports only Mathlib. Its statement placeholders are confined to the listed targets. The auxiliary proofs establish properties of the reduction maps used in the definitions. Solution.lean imports GridTheorem and BinaryReturn and supplies a proof of every target. The local checks compare the raw declaration types and reachable definitions and audit the target axioms. Official Palomar preflight and registration are separate steps.
