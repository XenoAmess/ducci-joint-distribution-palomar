# Simultaneous splitting at a prescribed residue degree

| Scope | Comparator target | Main source theorem |
| --- | --- | --- |
| Every positive common multiple, and only these | DucciClaims.degreeSplitting | Ducci.Grid.Tower.splitting_degree |
| Realization of any prescribed positive degree | DucciClaims.degreePrescribed | Ducci.Grid.Tower.prescribed_degree |
| Cardinality of the residue field | DucciClaims.degreeResidueSize | Ducci.Grid.Tower.residue_size |
| One order and the divisibility test | DucciClaims.degreeRootsIff | Ducci.Grid.Tower.roots_iff_degree |
| Both orders and the divisibility test | DucciClaims.degreeTwoOrders | Ducci.Grid.Tower.two_orders |
| Order modulo each index | DucciClaims.degreeOrderCondition | Ducci.Grid.Tower.order_condition |
| Both orders and the common multiple criterion | DucciClaims.degreeCriterion | Ducci.Grid.Tower.degree_criterion |
| No restriction at modulus one | DucciClaims.degreeOne | Ducci.Grid.Tower.degree_one |
| Simultaneous realization of tame orders | DucciClaims.degreeCommon | Ducci.Grid.Tower.common_degree |
| Counting distinct roots | DucciClaims.degreeRootBound | Ducci.Grid.Tower.root_bound |
| Divisors inherit a full set of distinct roots | DucciClaims.degreeDivisorRoots | Ducci.Grid.Tower.divisor_roots |
| Splitting test for arbitrary finite fields | DucciClaims.degreeRootsInField | Ducci.Grid.Tower.roots_in_field |
| Excluding all shorter periods at once | DucciClaims.degreeAvoidingPolynomial | Ducci.Grid.Tower.avoiding_polynomial |
| A full Frobenius orbit | DucciClaims.degreeFullOrbit | Ducci.Grid.Tower.full_orbit |
| Frobenius invariant coefficients | DucciClaims.degreeOrbitPolynomial | Ducci.Grid.Tower.orbit_polynomial |
| Irreducibility by the orbit length | DucciClaims.degreeOrbitIrreducible | Ducci.Grid.Tower.orbit_irreducible |
| Descending the orbit polynomial to the prime field | DucciClaims.degreeIrreducible | Ducci.Grid.Tower.irreducible_degree |

The first target characterizes every admissible positive degree. The
criterion for a given tower is also included. Modulus one has order one.
The tower is constructed by lifting the coefficients of a degree d monic
irreducible polynomial. Its existence follows from a Frobenius orbit
of exact length d, obtained using only the available splitting towers.

The realization concerns compatible finite free coefficient rings including
every precision p^a. The targets do not require an identification with a
particular implementation of a p-adic field. The local verification compares
the independent Mathlib challenge with the proved solution and checks the
axioms of each target. Official Palomar preflight is separate.
