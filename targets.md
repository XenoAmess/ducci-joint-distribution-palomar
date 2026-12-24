# Sharp precision in the two lifting families

These targets cover Corollary 4.2 of *Local Smith forms for two cyclic shifts and modular Ducci systems*, excluding the separate scalar example at five.

| Statement | Comparator target | Main proof dependency |
| --- | --- | --- |
| Complete congruence classes for the two-variable matrix polynomial and for spatial return matrices | DucciClaims.sharpPrecision | Ducci.Grid.Orbit.Precision.sharp_precision |
| Every splitting grid, every matrix size, every intermediate family, and existence of the actual kernel profiles | DucciClaims.precisionAt | Ducci.Grid.Orbit.Precision.precision_at, profile_exists, return_remove_units |
| A single splitting tower with complete sets of both root systems for all matrix sizes and all these families | DucciClaims.precisionSplit | Ducci.Grid.Tower.exists_grid, DucciClaims.precisionAt |

## Mathematical scope

The prime p and positive integers b,t satisfy p ∤ bt. The two shift orders are b p^s and t p^r. At all residue zeros, the two logarithmic partial derivatives of the determinant are independent over the prime field. The coefficients are compatible residues of p-adic integers.

For the direct complete-class comparison, the statement returns a coefficient tower and representatives with exact Frobenius periods. The final two targets make the splitting requirement explicit. The last one constructs the root systems, certifies that they exhaust the two sets of roots, and gives a tower independent of the matrix size and symbol. Representatives cover precisely the reduced grid of zeros. Signed tests for the criterion use the determinant of the given symbol reduced at precision h.

The lists have the original rank and give the kernel size at every precision. The return family uses the spatial matrix P(S_n)^d − I. A finite bound N compares the lists after truncation at s+r+N. A missing bound compares the whole lists up to permutation, with infinite exponents retained. Both directions of the criterion hold for every h ≥ 1 and every pair s,r ≥ 0.

| Largest guaranteed truncation | Congruence class and observation |
| --- | --- |
| Full list | Empty grid of zeros |
| Full list | h ≥ 2 and no admitted signed determinant vanishes modulo p^h |
| s+r+2 | h = 1, p = 2, s,r > 0 and every orbit on a nonempty zero grid has size two |
| s+r+h | All remaining cases |

An intermediate family may contain any subset of the congruence class containing all bounded perturbations. These perturbations have degrees below b and t in the two variables, or degree below b in the spatial return family. Thus the same sharpness criterion applies even to these smaller coefficient families.

## Verification

Challenge imports only Mathlib modules and has one placeholder for each target. Solution imports SharpPrecision. The wrappers translate orbit-ring divisibility into vanishing in the finite tower by the kernel of projection. Strict compares declaration types, Raw checks common bodies as well, and Compare normalizes universe names. Audit reports the axioms of all three solution proofs. The draft receipt distinguishes reused objects from locally compiled files. This is a local candidate. Official Palomar preflight and independent kernel verification remain separate.
