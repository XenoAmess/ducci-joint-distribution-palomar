# Theorem 3.1 on integral matrices, the two-layer test and boundary orders

| Scope | Comparator target | Main proof dependencies |
| --- | --- | --- |
| The origin and both open axes for all integral matrices | DucciClaims.boundaryEdges | Ducci.Boundary.integral_boundary |
| The positive order test and exact contact deficit for all integral matrices | DucciClaims.boundaryInterior | Ducci.Grid.integral_test |
| Compatible linear Smith forms without determinant hypotheses | DucciClaims.boundaryDiagonal | Ducci.Grid.integral_diagonal |
| Edge equivalence for any splitting tower and kernel profile | DucciClaims.boundaryEquivalence | Ducci.Boundary.boundary_equivalence, Ducci.Boundary.criterion_iff |
| Positive orders for any splitting tower and kernel profile | DucciClaims.boundaryPositive | Ducci.Grid.integral_verdict |
| Logarithmic slopes from the first two kernel counts | DucciClaims.boundaryTwoCounts | Ducci.Grid.logarithmic_iff_two_counts |
| Global sum of local coranks and rigidity at equality | DucciClaims.boundaryCorank | Ducci.Grid.grid_corank |
| Corank one at the origin | DucciClaims.boundaryOrigin | boundaryEquivalence |
| Time derivative on the open time axis | DucciClaims.boundaryVertical | boundaryEquivalence |
| Spatial derivative on the open space axis | DucciClaims.boundaryHorizontal | boundaryEquivalence |
| Cardinality of a finite field kernel | DucciClaims.boundaryKernel | Ducci.Grid.corank_card |
| Vanishing determinant forces nonzero corank | DucciClaims.boundaryPositiveCorank | Ducci.Grid.positive_corank |
| Lower bound on every local shift block | DucciClaims.boundaryBlockCorank | Ducci.Grid.block_corank |
| Stronger lower bound when the required partials vanish | DucciClaims.boundarySingular | Ducci.Boundary.singular_bound |
| A block of orders one and one is the residual kernel | DucciClaims.boundaryAtOne | Ducci.Boundary.origin_count |
| A unit cofactor reduces the kernel count to the determinant | DucciClaims.boundaryPivot | Ducci.Boundary.pivot_count |
| Minimal local kernel forces a simple time derivative | DucciClaims.boundaryAxisNecessary | Ducci.Boundary.vertical_necessary |
| The signed depth and all counts for a normalized matrix on one axis | DucciClaims.boundaryAxisProfile | Ducci.Boundary.axis_matrix |
| Reading contact from the local kernel at precision two | DucciClaims.boundaryContactCount | Ducci.Boundary.contact_count |
| Independence of contact under exchange of simple directions | DucciClaims.boundaryExchange | Ducci.Boundary.contact_exchange |
| Boundary truncation mass as a sum of shifted depths | DucciClaims.boundaryMass | Ducci.Boundary.entries_boundary |
| Exact valuation in a prime power binomial row | DucciClaims.boundaryChoose | Ducci.Boundary.choose_valuation |
| Indices surviving modulo the square of the prime | DucciClaims.boundarySurvivors | Ducci.Boundary.surviving_indices |
| Binary first step for two factors separated by a unit | DucciClaims.boundaryBinary | Ducci.Boundary.binary_first |
| Growth of scalar kernel sizes past the first binary step | DucciClaims.boundaryStep | Ducci.Boundary.axis_step |
| Scalar profile with the binary sign correction | DucciClaims.boundaryScalar | Ducci.Boundary.axis_profile |
| Necessary and sufficient local tests for each compatible chart | DucciClaims.boundaryPoint | Ducci.Boundary.point_law |
| One splitting tower and a common diagonal for both tests at every order | DucciClaims.boundaryAllOrders | Ducci.Grid.Tower.exists_grid, boundaryDiagonal, boundaryCorank, boundaryTwoCounts, boundaryEquivalence, boundaryPositive |

## Scope

The input of `boundaryAllOrders` is a prime p and two positive integers b and t prime to p. One splitting tower with complete root grids works for every finite nonempty matrix index set, every matrix polynomial over the inverse limit of the prime power rings and every pair of exponents s and r. The operator acts on arrays of periods b p^s and t p^r by the two forward shifts. For each operator the conclusion supplies one list of exponents, linear Smith coordinates compatible under reduction, all finite kernel sizes, and a linear diagonalization over the inverse limit. It also gives the weighted corank bound and shows that equality in the coarser bound forces corank one at every residual zero.

For positive s and r, `boundaryInterior` identifies three equivalent conditions. The logarithmic partials are independent over the prime field at every residual zero. The full Smith list agrees up to permutation with the signed depth formula. The number of nonunits and the multiplicity of the first possible positive exponent take the predicted values. Under equality for the nonunit count, the conclusion gives the lower threshold on positive exponents and the exact deficit in terms of local contacts. The logarithmic test is also equivalent to two kernel counts at periods b p and t p.

The target `boundaryEdges` proves the equivalence on the boundary. The required condition at every residual zero is corank one when s = r = 0, a nonzero time derivative when s = 0 < r, and a nonzero spatial derivative when r = 0 < s. The full signed table is equivalent to this condition and also to having exactly one nonunit per residual zero. The targets `boundaryOrigin`, `boundaryVertical` and `boundaryHorizontal` give these tests separately. Only an axis with positive exponent admits a negative sign at p = 2.

The local targets include the singular lower bound with the sharper distinction between equal and unequal orders. They recover contact from a precision-two kernel and prove invariance when both orientations are simple. Other targets give scalar and matrix profiles on an axis, the exceptional first binary step, the valuation of binomial coefficients in a prime power row and the indices that survive modulo the square of the prime.

## Local verification

Challenge imports only Mathlib modules. Solution imports BoundaryTest, which imports IntegralTest. The two files use identical definitions of the scalar extension, logarithmic test, signed table, boundary criterion and linear form. Strict checks the exact declaration types. Raw also checks shared definitions in the claims namespace. Compare checks normalized types and definition bodies. Audit lists the axioms of each solution target. The receipt records the source and object hashes, direct imports, commands and log hashes. Official Palomar preflight is separate.
