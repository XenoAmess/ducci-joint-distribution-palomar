# Exhaustive lifts and the binary matrix experiment

| Paper | Comparator target | Main proof dependency |
| --- | --- | --- |
| Table of exhaustive lifts, The twelve columns | DucciClaims.ltColumnsExact | Ducci.LiftTable.columns_exact |
| Table of exhaustive lifts, Enumeration of coefficient positions | DucciClaims.ltAllPositions | Ducci.LiftTable.all_positions |
| Table of exhaustive lifts, Count of admissible column lists | DucciClaims.ltChecksum | Ducci.LiftTable.checksum |
| Table of exhaustive lifts, Nonempty subset sums | DucciClaims.ltSumsIff | Ducci.LiftTable.sums_iff |
| Table of exhaustive lifts, Sum of basis vectors | DucciClaims.ltReadSum | Ducci.LiftTable.read_sum |
| Table of exhaustive lifts, Insertion of free coefficients | DucciClaims.ltPlaceAt | Ducci.LiftTable.place_at |
| Table of exhaustive lifts, Support reconstruction | DucciClaims.ltFromSupport | Ducci.LiftTable.from_support |
| Table of exhaustive lifts, Injectivity test | DucciClaims.ltGoodIff | Ducci.LiftTable.good_iff |
| Table of exhaustive lifts, Surjectivity test for four columns | DucciClaims.ltFullIff | Ducci.LiftTable.full_iff |
| Table of exhaustive lifts, Sublist enumeration | DucciClaims.ltMapFour | Ducci.LiftTable.map_four |
| Table of exhaustive lifts, Reconstruction from a subset | DucciClaims.ltRestore | Ducci.LiftTable.restore |
| Table of exhaustive lifts, Accepted lists | DucciClaims.ltAcceptedLength | Ducci.LiftTable.accepted_length |
| Table of exhaustive lifts, Exactly 81 surjective four-position sets | DucciClaims.ltSetsExact | Ducci.LiftTable.sets_exact |
| Table of exhaustive lifts, Characteristic two | DucciClaims.ltDoubleZero | Ducci.LiftTable.double_zero |
| Table of exhaustive lifts, Negation | DucciClaims.ltNegative | Ducci.LiftTable.negative |
| Table of exhaustive lifts, Primitive cube root identities | DucciClaims.ltCube | Ducci.LiftTable.cube |
| Table of exhaustive lifts, Characteristic polynomial | DucciClaims.ltDeterminant | Ducci.LiftTable.determinant |
| Table of exhaustive lifts, Both time roots over a primitive spatial root | DucciClaims.ltResidueGrid | Ducci.LiftTable.residue_grid |
| Table of exhaustive lifts, Distinct eigenvalues and logarithmic slopes | DucciClaims.ltSlopes | Ducci.LiftTable.slopes |
| Table of exhaustive lifts, Additivity of evaluation | DucciClaims.ltAtRootAdd | Ducci.LiftTable.atRoot_add |
| Table of exhaustive lifts, Evaluation in the two-element basis | DucciClaims.ltLineRaw | Ducci.LiftTable.line_raw |
| Table of exhaustive lifts, Multiplication by the spatial root | DucciClaims.ltLineRotated | Ducci.LiftTable.line_rotated |
| Table of exhaustive lifts, Both determinant variations in binary coordinates | DucciClaims.ltMatrixDigit | Ducci.LiftTable.matrix_digit |
| Table of exhaustive lifts, Coordinates over the four-element field | DucciClaims.ltRootBijective | Ducci.LiftTable.root_bijective |
| Table of exhaustive lifts, Exactly 81 four-position sets for the determinant variations | DucciClaims.ltMatrixSets | Ducci.LiftTable.matrix_sets |
| Table of exhaustive lifts, Surjectivity of the four-bit map | DucciClaims.ltDigitOnto | Ducci.LiftTable.digit_onto |
| Table of exhaustive lifts, All 4096 digit matrices | DucciClaims.ltInputSize | Ducci.LiftTable.input_size |
| Table of exhaustive lifts, Each binary output occurs 256 times | DucciClaims.ltDigitFibres | Ducci.LiftTable.digit_fibres |
| Table of exhaustive lifts, Each pair of determinant variations occurs 256 times | DucciClaims.ltEqualFibres | Ducci.LiftTable.equal_fibres |
| Table of exhaustive lifts, A single fibre tests surjectivity | DucciClaims.ltDigitEvent | Ducci.LiftTable.digit_event |
| Table of exhaustive lifts, Input spaces, coordinate restrictions and comparison totals | DucciClaims.ltSizes | Ducci.LiftTable.sizes |
| Table of exhaustive lifts, Possible signed records | DucciClaims.ltChoicesIff | Ducci.LiftTable.choices_iff |
| Table of exhaustive lifts, Distinct signed records | DucciClaims.ltDistinctChoices | Ducci.LiftTable.distinct_choices |
| Table of exhaustive lifts, Lift, record and list counts in all four rows | DucciClaims.ltLiftRows | Ducci.LiftTable.lift_rows |
| Table of exhaustive lifts, Sixteen equal weights and 45 unordered pairs | DucciClaims.ltEqualPairs | Ducci.LiftTable.equal_pairs |
| Table of exhaustive lifts, Full determinant map of a compatible family | DucciClaims.ltActualFull | Ducci.LiftTable.actual_full |
| Table of exhaustive lifts, Four-position sets in a compatible family | DucciClaims.ltActualSets | Ducci.LiftTable.actual_sets |
| Table of exhaustive lifts, Each ordered pair of signs occurs 256 times | DucciClaims.ltSignCount | Ducci.LiftTable.sign_count |
| Table of exhaustive lifts, The single-event test for every fixed complement | DucciClaims.ltTestLaw | Ducci.LiftTable.test_law |
| Table of exhaustive lifts, Exactly 81 restrictions preserve the law at each precision | DucciClaims.ltLawSets | Ducci.LiftTable.law_sets |
| Table of exhaustive lifts, Extract the digit equation from the two matrix reductions | DucciClaims.ltExtract | Ducci.LiftRealization.Family.linear |
| Table of exhaustive lifts, Joint matrix result from the two reduction identities | DucciClaims.ltMatrixLaw | Ducci.LiftTable.law_sets |

## Scope

The paper is *Local Smith forms for two cyclic shifts and modular Ducci systems*.
The targets follow the four rows of the exhaustive lift table and the
four-position experiment immediately after it.

| Prime | Tame orders | Size | Precision | Lifts | Records | List tuples |
| --- | --- | --- | --- | --- | --- | --- |
| 2 | 3, 3 | 1 | 4 | 512 | 12 | 12 |
| 2 | 7, 7 | 1 | 3 | 16384 | 81 | 45 |
| 3 | 4, 8 | 1 | 3 | 6561 | 3 | 3 |
| 2 | 3, 3 | 2 | 2 | 4096 | 16 | 10 |

- DucciClaims.ltSizes counts the four input spaces, 3^12 patterns of free or
  fixed positions, and 495 four-position subsets. It gives the totals of
  110212 comparisons and 1054752 entries.
- DucciClaims.ltLiftRows evaluates the four weighted record enumerations.
  The varying part of each list uses capped depths repeated by orbit size,
  sorted within each observation. The fixed rows and the common additive
  shift have no effect on how many distinct frames appear.
  DucciClaims.ltEqualPairs includes the 45 unordered pairs of the second
  experiment and 16 equal weights of 256 for the matrix experiment.
- The displayed matrix has rows (1+X,1) and (0,X+X²). Over the four-element
  field, the two time roots at a primitive cube root x are x² and 1. The
  first variations are evaluated with the adjugate of the actual matrix
  block and the negative of the coefficient increment. The digit formula,
  the 256-element fibres and the count of 81 four-position sets follow for
  these determinant variations.
- DucciClaims.ltExtract derives the digit equation from reductions of the
  matrix and coefficient increment at the two unsigned points. The linear
  variation in the family is independent of the signs.
  DucciClaims.ltMatrixLaw applies the resulting identity to any compatible
  family with the stated sampling data, coefficient reduction and field
  hypotheses. It gives the 256 samples for each ordered sign pair at
  precision two and tests equality of the full table law at each precision
  m+2 for every set of free positions and every fixed complement.

These targets cover all forty theorems of LiftTable and the two deductions
from matrix reductions. The row enumeration takes the local parameters in
the displayed formulas as inputs. The assumptions on compatible sampling
data remain explicit. Construction of all integral families, identification
of every row parameter with a particular spatial polynomial, and a replay
of the original elimination for each matrix are outside this candidate.

## Local verification

Challenge imports only Mathlib. Solution imports LiftTable. Strict compares
declaration types, Raw also checks shared definitions, and Compare normalizes
universe names. Audit prints each target's axiom dependencies. Aliases checks
the restricted frequency and law against the source by reflexivity.
The local checks do not include an official preflight.
