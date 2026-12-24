# Comparison scope

| Paper | Comparator target | Proof dependencies used by the wrapper |
| --- | --- | --- |
| Section 2.3, sum over the finite exponents | DucciClaims.torsionFiniteSum | Ducci.Grid.Torsion.finite_sum |
| Section 2.3, torsion length of a concatenation | DucciClaims.torsionLengthAppend | Ducci.Grid.Torsion.length_append |
| Section 2.3, free rank of a concatenation | DucciClaims.torsionRankAppend | Ducci.Grid.Torsion.rank_append |
| Section 2.3, torsion length of a repeated exponent | DucciClaims.torsionLengthReplicate | Ducci.Grid.Torsion.length_replicate |
| Section 2.3, free rank of a repeated finite exponent | DucciClaims.torsionRankReplicate | Ducci.Grid.Torsion.rank_replicate |
| Section 2.3, invariance of both quantities under permutation | DucciClaims.torsionPermInvariant | Ducci.Grid.Torsion.perm_invariant |
| Section 2.3, linear growth of the truncated sum at high precision | DucciClaims.torsionMassLinear | Ducci.Grid.Torsion.mass_linear |
| Section 2.3, recovery of both quantities from the truncated sums | DucciClaims.torsionMassInvariant | Ducci.Grid.Torsion.mass_invariant |
| Section 2.3, preservation of free rank under translation | DucciClaims.torsionRankShift | Ducci.Grid.Torsion.rank_shift |
| Section 2.3, correction for infinite exponents under translation | DucciClaims.torsionLengthShift | Ducci.Grid.Torsion.length_shift |
| Section 2.3, translation of the finite exponents alone | DucciClaims.torsionLengthShiftFinite | Ducci.Grid.Torsion.length_shift_finite |
| Section 2.3, exact division in the geometric term | DucciClaims.torsionGeometricExact | Ducci.Grid.Torsion.geometric_exact |
| Section 2.3, the geometric series identity | DucciClaims.torsionGeometricSum | Ducci.Grid.Torsion.geometric_sum |
| Section 2.3, successive differences of the geometric term | DucciClaims.torsionGeometricStep | Ducci.Grid.Torsion.geometric_step |
| Section 2.3, number of entries at equal levels | DucciClaims.torsionTowerWidth | Ducci.Grid.Torsion.tower_width |
| Section 2.3, free rank at equal levels | DucciClaims.torsionTowerRank | Ducci.Grid.Torsion.tower_rank |
| Section 2.3, equal levels with the terminal entry | DucciClaims.torsionTowerLength | Ducci.Grid.Torsion.tower_length |
| Section 2.3, level sum in terms of the minimum and the gap | DucciClaims.torsionGapBalance | Ducci.Grid.Torsion.gap_balance |
| Section 2.3, one free summand exactly at infinite depth | DucciClaims.torsionLocalRank | Ducci.Grid.Torsion.local_rank |
| Section 2.3, unsigned identity with free rank correction | DucciClaims.torsionLocalBalance | Ducci.Grid.Torsion.local_balance |
| Section 2.3, finite depth and zero free rank | DucciClaims.torsionLocalFinite | Ducci.Grid.Torsion.local_finite |
| Section 2.3, infinite depth and one free summand | DucciClaims.torsionLocalInfinite | Ducci.Grid.Torsion.local_infinite |
| Section 2.3, the signed length formula at a single residue zero | DucciClaims.torsionLocalFormula | Ducci.Grid.Torsion.local_formula |
| Section 2.3, either level zero including the origin | DucciClaims.torsionAxes | Ducci.Grid.Torsion.axes |
| Section 2.3, positivity and translation of each intermediate exponent | DucciClaims.torsionRowShift | Ducci.Grid.Torsion.row_shift |
| Section 2.3, absence of free summands among intermediate rows | DucciClaims.torsionMiddleRank | Ducci.Grid.Torsion.middle_rank |
| Section 2.3, weighted sum over intermediate rows | DucciClaims.torsionMiddleSum | Ducci.Grid.Torsion.middle_sum |
| Section 2.3, permutation into intermediate rows and a terminal entry | DucciClaims.torsionLocalRows | Ducci.Grid.Torsion.local_rows |
| Section 2.3, the exact contribution of the terminal depth | DucciClaims.torsionLocalDecomposition | Ducci.Grid.Torsion.local_decomposition |
| Section 2.3, equal levels before subtraction | DucciClaims.torsionMiddleEqual | Ducci.Grid.Torsion.middle_equal |
| Section 2.3, length of the intermediate rows at equal levels | DucciClaims.torsionMiddleEqualSub | Ducci.Grid.Torsion.middle_equal_sub |
| Section 2.3, correction at unequal levels | DucciClaims.torsionMiddleUnequal | Ducci.Grid.Torsion.middle_unequal |
| Section 2.3, both quantities summed over residue zeros | DucciClaims.torsionEntriesInvariants | Ducci.Grid.Torsion.entries_invariants |
| Section 2.3, cardinality of the subset of infinite depths | DucciClaims.torsionEntriesRank | Ducci.Grid.Torsion.entries_rank |
| Section 2.3, full table including units and free entries | DucciClaims.torsionEntriesBalance | Ducci.Grid.Torsion.entries_balance |
| Section 2.3, explicit length of the full table | DucciClaims.torsionEntriesLengthFormula | Ducci.Grid.Torsion.entries_length_formula |
| Section 2.3, number of coordinates contributing to the free part | DucciClaims.torsionZeroSlots | Ducci.Grid.Torsion.zero_slots |
| Section 2.3, sum indexed by the cyclic quotient factors | DucciClaims.torsionFiniteSlots | Ducci.Grid.Torsion.finite_slots |
| Section 2.3, annihilation of the finite part by the indicated power | DucciClaims.torsionFiniteAnnihilator | Ducci.Grid.Torsion.finite_annihilator |
| Section 2.3, cokernel splitting from linear Smith coordinates | DucciClaims.torsionDiagonalCokernel | Ducci.Grid.Torsion.diagonal_cokernel |
| Section 2.3, product of the Smith entries | DucciClaims.torsionDiagonalProduct | Ducci.Grid.Torsion.diagonal_product |
| Section 2.3, determinant in diagonal coordinates | DucciClaims.torsionDiagonalDet | Ducci.Grid.Torsion.diagonal_det |
| Section 2.3, nonvanishing of powers in the inverse limit | DucciClaims.torsionIntegralPowerNe | Ducci.Grid.Torsion.integral_power_ne |
| Section 2.3, vanishing of the Smith determinant and positive free rank | DucciClaims.torsionDiagonalDetZero | Ducci.Grid.Torsion.diagonal_det_zero |
| Section 2.3, integral grid theorem with both invariants and the cokernel | DucciClaims.integralGridTorsion | Ducci.Grid.Torsion.integral_torsion |

## Scope and assumptions

This batch covers the torsion length paragraph of Section 2.3 in *Local Smith forms for two cyclic shifts and modular Ducci systems*. Each target corresponds to a public theorem in Torsion.lean. The comparison includes the application of Theorem 1.1 to the actual integral matrix action.

- **The invariants.** An entry `some e` denotes the exponent of a power of the prime, with `some 0` denoting a unit. The entry `none` represents zero on the diagonal and hence one free coordinate of the cokernel. The torsion length sums all finite exponents. At precision at least this length, the truncated sum is the torsion length plus the precision times the free rank.
- **One residue zero.** For levels `s,r`, write `k = min s r`, `g = max s r - k` and `G = (p+1)(p^k-1)/(p-1)`. The arithmetic identities apply for every integer `p ≥ 2`. The equal-level intermediate rows contribute `G - 2k`. Moving to the two given levels adds `g` to each of their `p^k-1` positive exponents. At finite depth `c` the terminal exponent is `c+s+r`. The length is then `G + g p^k + c`, with free rank zero. At infinite depth the length is `G + g p^k - (s+r)`, with free rank one. `torsionLocalFormula` states both cases in the integers. The list permutation, the individual row shifts and the identities before subtraction cover either orientation, either zero level and the origin.
- **The full table.** The length sums over the residue zeros, and the free rank counts exactly the zeros of infinite depth. These identities work for an arbitrary finite zero set, including the empty set. The intermediate rows and terminal coordinates are computed from the actual table used in the integral theorem.
- **Cokernel and determinant.** `torsionDiagonalCokernel` splits the cokernel of a map in linear Smith coordinates over a commutative ring. Its factors are a free module and one cyclic quotient per finite exponent. The indicated power annihilates their finite-exponent part. Over the ring of compatible residues, the determinant of the diagonal matrix vanishes exactly when the free rank is positive.
- **Integral specialization.** `integralGridTorsion` starts with a prime, two positive orders coprime to it and an integral matrix polynomial of positive size satisfying the logarithmic derivative test. It supplies a common tower, the root systems and their lifts, the depths detected by signed evaluations, the kernel profile, the linear Smith coordinates and the cokernel decomposition. The same witnesses determine the length and rank at all nonnegative levels. Neither the Smith table nor its existence is assumed.

## Local verification

Challenge.lean imports Mathlib and contains one placeholder for each comparison target. Solution.lean imports Torsion and applies the original theorem named in the table for each target. The local checks compare declaration types and reachable definitions, verify wrapper names and audit the axioms of the solution targets. Official Palomar preflight and registration are separate steps.
