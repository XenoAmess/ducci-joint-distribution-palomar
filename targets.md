# Comparison scope

| Paper | Comparator target | Main proof dependencies |
| --- | --- | --- |
| Section 4, existence of a nonidentity root | DucciClaims.nontrivialRoot | Ducci.UnequalSizes.nonidentity |
| Section 4, choice of representatives | DucciClaims.choosePrimeOrbits | Ducci.UnequalSizes.choose |
| Section 4, minimal period of a representative | DucciClaims.primeOrbitPeriod | Ducci.UnequalSizes.Choice.period |
| Section 4, minimal period of each conjugate | DucciClaims.conjugatePeriod | Ducci.UnequalSizes.Choice.point_period |
| Section 4, distinct Frobenius translates | DucciClaims.conjugatesDistinct | Ducci.UnequalSizes.Choice.point_injective |
| Section 4, the matching temporal root | DucciClaims.translatedRoot | Ducci.UnequalSizes.Choice.plus_root |
| Section 4, Frobenius-fixed interpolation coefficients | DucciClaims.interpolationFixed | Ducci.UnequalSizes.Choice.fourier_fixed |
| Section 4, interpolation on precisely the chosen orbits | DucciClaims.orbitSelector | Ducci.UnequalSizes.Choice.crt |
| Section 4, derivative of the selected polynomial | DucciClaims.selectedDerivative | Ducci.UnequalSizes.derivative |
| Section 4, evaluation of the selected polynomial | DucciClaims.selectedValue | Ducci.UnequalSizes.evaluation |
| Section 4, nonfixed logarithmic ratio | DucciClaims.slopeNotFixed | Ducci.UnequalSizes.ratio |
| Section 4, values and derivatives at the chosen orbits | DucciClaims.selectorOnOrbit | Ducci.UnequalSizes.Choice.Selects.on_orbit |
| Section 4, complete zero set | DucciClaims.selectorZeros | Ducci.UnequalSizes.Choice.Selects.exact_zeros |
| Section 4, slope outside the prime field | DucciClaims.selectorSlope | Ducci.UnequalSizes.Choice.Selects.slope |
| Section 4, global slope test | DucciClaims.selectorRegular | Ducci.UnequalSizes.Choice.Selects.regular |
| Section 4, lifting the rule to integral coefficients | DucciClaims.liftSelector | Ducci.UnequalSizes.integral_rule |
| Section 4, products of the orders | DucciClaims.degreeProducts | Ducci.UnequalSizes.products |
| Section 4, distinct subset sums at 21 | DucciClaims.subsetSums21 | Ducci.UnequalSizes.separate |
| Section 4, coincident subset sums at 651 | DucciClaims.subsetSums651 | Ducci.UnequalSizes.collision |
| Theorem 4.4, integral realization for distinct prime degrees | DucciClaims.unequalConstruction | Ducci.UnequalSizes.construct |
| Theorem 4.4, order 21 and the minimum observations at every depth | DucciClaims.exampleTwentyOne | unequalConstruction, Ducci.UnequalSizes.orders21, Ducci.UnequalSizes.minimum21 |
| Theorem 4.4, order 651 and the minimum observations at every depth | DucciClaims.exampleSixFiftyOne | unequalConstruction, Ducci.UnequalSizes.orders651, Ducci.UnequalSizes.minimum651 |
| Introduction, labelled space-time arrays | DucciClaims.arrayKernel | Ducci.FourierSix.array_kernel |
| Introduction, time coordinates of the return-word bijection | DucciClaims.recordTime | Ducci.FourierSix.recordEquiv, Ducci.FourierSix.record_time |
| Introduction, root collisions under reduction | DucciClaims.wildCollision | Ducci.FourierSix.collide |
| Introduction, failure of surjectivity at wild orders | DucciClaims.wildFailure | Ducci.FourierSix.nonunimodular |
| Introduction, integral equivalence for two prime-to-p orders | DucciClaims.tameOrders | Ducci.FourierSix.tame_orders |
| Introduction, complex sixth roots | DucciClaims.sixVanishing | Ducci.FourierSix.vanishing_iff |
| Introduction, existence of a coherent lifted cube system | DucciClaims.sixSystemExists | Ducci.FourierSix.system_exists |
| Introduction, reductions of the six roots | DucciClaims.sixRootResidue | Ducci.FourierSix.System.root_res |
| Introduction, sixth-root equations | DucciClaims.sixRoots | Ducci.FourierSix.System.root_six |
| Introduction, distinctness of the six lifts | DucciClaims.sixDistinct | Ducci.FourierSix.System.root_inj |
| Introduction, two exceptional sites | DucciClaims.sixExceptions | Ducci.FourierSix.System.exceptions |
| Introduction, lifted relation at an exceptional site | DucciClaims.sixLiftPair | Ducci.FourierSix.System.lift_pair |
| Introduction, valuation of a unit | DucciClaims.sixUnitDepth | Ducci.FourierSix.System.depth_unit |
| Introduction, valuation of twice a unit | DucciClaims.sixTwiceDepth | Ducci.FourierSix.System.depth_twice |
| Introduction, valuation for each site and sign | DucciClaims.sixDepths | Ducci.FourierSix.System.depths |
| Introduction, complete distribution of the spectral valuations | DucciClaims.sixSpectrum | Ducci.FourierSix.System.multiplicities |
| Introduction, integral profile and spectral truncation at modulus four | DucciClaims.sixComparison | Ducci.FourierSix.table_comparison |
| Introduction, invertible field transform and the zero eigenvalues | DucciClaims.sixDiagonal | Ducci.FourierSix.System.labels, Ducci.FiveCases.Six.fourier, Ducci.FourierSix.System.zero_iff, Ducci.FourierSix.System.diagonal |
| Introduction and Table 1, common six-by-six witness | DucciClaims.sixWitness | sixSystemExists, sixDiagonal, sixSpectrum, Ducci.FiveCases.Six.six_profile, sixComparison, Ducci.FourierSix.nonunimodular |

## Scope and hypotheses

These targets refer to *Local Smith forms for two cyclic shifts and modular Ducci systems*.

### Unequal orbit sizes after Theorem 4.4

The order b is odd. The specified degrees are distinct primes d for which 2^d minus one divides b. The selector H takes the value one precisely on the chosen conjugates among the b-th roots. The reduction of the scalar return rule is (1+X)H². The construction checks the derivative, excludes slopes in the prime field, covers exactly the reduced zeros and gives their degrees. The integral ring is the inverse limit of the residue rings, and integral scalars in the lifted extension are specified at every precision.

- The unequalConstruction target constructs a splitting tower, the selected points and polynomial, an integral return matrix and the orbit representatives. It tests simultaneous signed assignments on perturbations supported in the first b spatial powers. An empty record excludes divisibility by four at every sign. A marked record requires exactly 2^(2+n) at the chosen sign or zero at infinite depth, with divisibility by four excluded at the other signs. An empty record is available exactly where the field size exceeds four.
- The two concrete targets combine this construction with the minimum observations on valid signed layers. The thresholds can be any set containing the first, including the full range. At order 21 the degrees are 2 and 3. The first, second and total views are necessary and sufficient. At order 651 the degrees are 2, 3 and 5. The equal subset sums 2+3 and 5 force the common view as well.

### Fourier calculations in the introduction and Table 1

The recordTime target constructs the equivalence between returning words and labelled arrays in the kernel, including the time coordinate of every state. The tameOrders target constructs the integral transform as a linear equivalence for arbitrary positive spatial and temporal orders prime to p. If either order is divisible by p, the wildFailure target proves that the displayed integral transform cannot be surjective under the given reduction to a field of characteristic p.

The sixDiagonal target constructs a field extension, an injective embedding, the six roots and an invertible transform given by the displayed sums. The proof takes the fraction field of the integral limit. The sixWitness target puts this diagonalization together with failure of integral surjectivity, the all-precision kernel profile and the counts at modulus four. There are 28 spectral valuations zero, six equal to one and two infinite. Truncating them gives 1024. The actual Smith list has 32 zeros, two ones and two infinite exponents, giving 64 fixed points. The joint count at preperiod two and period six is 192.

## Verification

Challenge imports only Mathlib modules. Solution imports UnequalSizes and FourierSix. The local checks compare exact declaration types and reachable definitions. Raw also checks common definitions in the wrapper namespace. Compare normalizes universe names. Audit reports axiom use for each proof. The receipt includes source and object hashes and direct dependencies, distinguishing local compilation and reuse of previously checked objects. Official preflight is separate.
