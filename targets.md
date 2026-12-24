# Comparison scope

| Paper | Comparator target | Main proof dependencies |
| --- | --- | --- |
| Theorem 5.3, Prime-power annihilation in each tower ring | DucciClaims.urScalarNil | Ducci.DigitCoordinates.drop |
| Theorem 5.3, The prime vanishes in the residue field | DucciClaims.urResidueZero | Ducci.Grid.Tower.residue_p_zero |
| Theorem 5.3, Kernel of reduction | DucciClaims.urKernel | Ducci.Grid.Tower.red_kernel |
| Theorem 5.3, Separation of the inverse limit | DucciClaims.urSeparated | Ducci.Grid.Tower.separated |
| Theorem 5.3, Cardinality of the residue field | DucciClaims.urResidueSize | Ducci.UniformReturn.cardResidue |
| Theorem 5.3, Characteristic zero of the integral limit | DucciClaims.urLimitChar | Ducci.UniformReturn.limit_char |
| Theorem 5.3, Lifting roots of order prime to p | DucciClaims.urRootLift | Ducci.UniformReturn.root_lift |
| Theorem 5.3, Preservation of the zero residue under the shift | DucciClaims.urNextDigit | Ducci.UniformReturn.next_digit |
| Theorem 5.3, One further divisibility test | DucciClaims.urStepTest | Ducci.UniformReturn.step_test |
| Theorem 5.3, Agreement of every divisibility test across towers | DucciClaims.urCompare | Ducci.UniformReturn.compare |
| Theorem 5.3, Approximation by a subring surjective modulo p | DucciClaims.urApproximate | Ducci.UniformReturn.approximate |
| Theorem 5.3, Extension to compatible inverse limits | DucciClaims.urExtendMap | Ducci.UniformReturn.extend_map |
| Theorem 5.3, The residue multiplicative order is positive and prime to p | DucciClaims.urOrder | Ducci.UniformReturn.order_data |
| Theorem 5.3, Existence of a Teichmüller section | DucciClaims.urSection | Ducci.UniformReturn.section_exists |
| Theorem 5.3, Uniqueness of torsion lifts | DucciClaims.urUnique | Ducci.UniformReturn.SectionLift.unique |
| Theorem 5.3, Compatibility of the section with p-th powers | DucciClaims.urPower | Ducci.UniformReturn.SectionLift.power |
| Theorem 5.3, A homomorphism is determined by the section | DucciClaims.urDetermine | Ducci.UniformReturn.SectionLift.determine |
| Theorem 5.3, Lifting any residue embedding | DucciClaims.urMap | Ducci.UniformReturn.SectionLift.map |
| Theorem 5.3, Frobenius automorphism on the tower limit | DucciClaims.urFrobenius | Ducci.UniformReturn.SectionLift.frobenius |
| Theorem 5.3, Frobenius-compatible extension between towers | DucciClaims.urExtension | Ducci.UniformReturn.SectionLift.extension |
| Theorem 5.3, A tower splitting the correction polynomial | DucciClaims.urSplit | Ducci.UniformReturn.split_E |
| Theorem 5.3, Upper bound on the two middle rows | DucciClaims.urRowBound | Ducci.UniformReturn.row_small |
| Theorem 5.3, Only finite base entries can reach the threshold | DucciClaims.urFiniteEntries | Ducci.UniformReturn.finite_entries |
| Theorem 5.3, Reduction of a Teichmüller root at each precision | DucciClaims.urProject | Ducci.UniformReturn.project_val |
| Theorem 5.3, Contact depth agrees with divisibility of the lifted difference | DucciClaims.urDelta | Ducci.UniformReturn.depth_delta |
| Theorem 5.3, Large finite depth as membership in the level set | DucciClaims.urDepthLevel | Ducci.UniformReturn.depth_level |
| Theorem 5.3, Large entries equal the number of qualifying grid points | DucciClaims.urGridHits | Ducci.UniformReturn.grid_hits |
| Theorem 5.3, Counting from an arbitrary valid kernel profile | DucciClaims.urProfileCount | Ducci.UniformReturn.profile_count |
| Theorem 5.3, An actual Smith form for every positive length and time | DucciClaims.urTable | Ducci.UniformReturn.table_spec |
| Theorem 5.3, Independence of the large finite count from the chosen list | DucciClaims.urChoice | Ducci.UniformReturn.U_spec |
| Theorem 5.3, Reflection of coefficient divisibility | DucciClaims.urReflect | Ducci.UniformReturn.reflect_coefficients |
| Theorem 5.3, Compatibility of scalar maps and reduction | DucciClaims.urReduction | Ducci.UniformReturn.residue_comp |
| Theorem 5.3, Integral numerator and the next polynomial for every monic lift | DucciClaims.urNextIntegral | Ducci.UniformReturn.next_integral |
| Theorem 5.3, Existence of a monic lift of the same degree | DucciClaims.urMonicInput | Ducci.UniformReturn.monic_input |
| Theorem 5.3, Actual return table, recurrence, extrema and least coordinate periods | DucciClaims.urUniformReturn | Ducci.UniformReturn.uniform_return |

## Scope and hypotheses

The paper is *Local Smith forms for two cyclic shifts and modular Ducci systems*.
The main target DucciClaims.urUniformReturn applies at every prime p at least five.
It constructs one splitting tower, one torsion section and one polynomial sequence
before quantifying over the positive word lengths and return times.

- The chosen integral diagonal is for the d-th return minus the identity on words indexed by ZMod n. Its length and all prime-power kernel counts come with the diagonal. The statistic counts entries at least v_p(nd)+j for j at least two and excludes infinite entries. DucciClaims.urChoice permits any equivalent kernel profile.
- The polynomial at level two comes from the roots of the correction polynomial after removing zero, minus one and the two primitive cube roots of unity. Its degree is p minus five minus the number of admissible prime-field roots. The sequence consists of monic squarefree polynomials from level two on. Each divides its predecessor and the sequence eventually reaches one.
- DucciClaims.urNextIntegral proves divisibility of the remainder coefficients by the required power of p and the common-divisor characterization of the next polynomial over the prime field. It allows every monic lift of a nonconstant input, including the degree-preserving lifts supplied by DucciClaims.urMonicInput.
- For every level j at least two the joint gcd degree equals the finite Smith count. Simultaneous maxima, all maximizing length and time pairs, and the two least coordinate periods are expressed using orders on the level sets.

The wrapper definitions use the original word operator, scalar maps, unramified structure, Smith table, counting statistic and recurrence. Aliases.lean checks ten equalities with the original definitions by reflexivity. The two input files are independent. Challenge imports only Mathlib modules. Solution imports UniformReturn and never imports Challenge.

## Local checks

Strict compares declaration types with their universe parameters. Raw also compares shared definitions in the wrapper namespace. Compare permits normalized universe parameter names. Audit prints axiom dependencies for the solution targets. Local checks do not include an official preflight.
