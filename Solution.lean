module

public import OddReturn

@[expose] public section

namespace DucciClaims
open Ducci Ducci.Grid

section Return
open OddReturn

/-- Theorem 5.2, integral return at all positive lengths and times. -/
theorem integralOddReturn {p n d : ℕ} (hp : p.Prime) (odd : p ≠ 2)
    (hn : 0 < n) (hd : 0 < d) :
    let s := n.factorization p
    let r := d.factorization p
    let b := n / p^s
    let t := d / p^r
    (∃ C, IsBase p b t C) ∧
    ∀ C, IsBase p b t C →
      let xs := OddReturn.entries p b t s r (M hp b t) (R hp b t) C
      C.length = M hp b t ∧
      KernelProfile p 1 n (fun a => fixedCount (p^a) n d) xs ∧
      ∃ u v : (ZMod n → Integral p) ≃ₗ[Integral p] (Fin xs.length → Integral p),
        ∀ x i, v (BinaryReturn.integralStep^[d] x - x) i =
          limitEntry (Integral p) p (xs.get i) * u x i :=
  Ducci.OddReturn.integral_odd_return hp odd hn hd

/-- Theorem 5.2, compatible linear coordinates at every precision. -/
theorem oddSmith {p b t : ℕ} [NeZero b] [NeZero t]
    (hp : p.Prime) (odd : p ≠ 2) (hb : Nat.Coprime b p) (ht : Nat.Coprime t p) :
    (∃ C, IsBase p b t C) ∧
    ∀ C, IsBase p b t C → C.length = M hp b t ∧
      ∀ s r,
        let xs := OddReturn.entries p b t s r (M hp b t) (R hp b t) C
        KernelProfile p 1 (b*p^s) (fun a => fixedCount (p^a) (b*p^s) (t*p^r)) xs ∧
        LinearDiagonal.Presentation p xs
          (fun a (x : Word (p^a) (b*p^s)) => step^[t*p^r] x - x) :=
  Ducci.OddReturn.odd_smith hp odd hb ht

/-- Theorem 5.2, positive Smith list at the base orders. -/
theorem oddPositiveBase {p b t : ℕ} (hp : p.Prime) {xs : Exponents}
    (h : LinearDiagonal.Presentation p xs (fun a (x : Word (p^a) b) => step^[t] x - x)) :
    IsBase p b t (xs.filter (· != some 0)) :=
  Ducci.OddReturn.base_of_smith hp h

/-- Theorem 5.2, uniqueness of the positive multiset. -/
theorem oddBaseUnique {p b t : ℕ} (hp : p.Prime) {C D : Exponents}
    (h : IsBase p b t C) (g : IsBase p b t D) : C.Perm D :=
  Ducci.OddReturn.IsBase.perm hp h g

/-- Theorem 5.2, independence of the ordering of the base list. -/
theorem oddTablePermutation {C D : Exponents} (h : C.Perm D) (p b t s r M R : ℕ) :
    (OddReturn.entries p b t s r M R C).Perm (OddReturn.entries p b t s r M R D) :=
  Ducci.OddReturn.entries_perm h p b t s r M R

/-- Theorem 5.2, base list from the lifted pairs. -/
theorem oddBaseFromRoots {p b t : ℕ} [NeZero b] [NeZero t] (S : Tower p)
    (hp : p.Prime) (odd : p ≠ 2) (hb : Nat.Coprime b p) (ht : Nat.Coprime t p)
    (Z : ∀ a, Roots (S.R a) b) (W : ∀ a, Roots (S.R a) t)
    (cz : ∀ a i, S.π a ((Z (a+1)).val i) = (Z a).val i)
    (cw : ∀ a j, S.π a ((W (a+1)).val j) = (W a).val j) :
    IsBase p b t (base S Z W) :=
  Ducci.OddReturn.base_isBase S hp odd hb ht Z W cz cw

section Counting
open Polynomial
variable {p b t : ℕ} {K : Type} [Field K] (z : Roots K b) (w : Roots K t)

/-- Theorem 5.2, equation for a residue pair. -/
theorem oddZeroPair (u : Charts b t) : u ∈ pairs z w ↔ w.val u.2 = 1+z.val u.1 :=
  Ducci.OddReturn.pair_iff z w u

/-- Theorem 5.2, distinctness of the listed roots. -/
theorem oddRootInjective (z : Roots K b) : Function.Injective z.val :=
  Ducci.OddReturn.inject z

/-- Theorem 5.2, uniqueness above a shared root. -/
theorem oddPairProjection {u v : Charts b t} (hu : u ∈ pairs z w) (hv : v ∈ pairs z w)
    (h : z.val u.1 = z.val v.1) : u = v :=
  Ducci.OddReturn.proj_inj z w hu hv h

/-- Theorem 5.2, bound on the number of shared roots. -/
theorem oddZeroBound : (pairs z w).card ≤ b :=
  Ducci.OddReturn.bounded z w

variable [NeZero b] [NeZero t]

/-- Theorem 5.2, degree of a selected divisor. -/
theorem oddCountGcd (hp : p.Prime) (φ : ZMod p →+* K)
    (P : Polynomial (ZMod p)) (dv : P ∣ X^b-1) (Q : K → Prop) [DecidablePred Q]
    (test : ∀ x, P.eval₂ φ x = 0 ↔ x^b = 1 ∧ (1+x)^t = 1 ∧ Q x) :
    ((pairs z w).filter fun u => Q (z.val u.1)).card = P.natDegree :=
  Ducci.OddReturn.count_gcd z w hp φ P dv Q test

/-- Theorem 5.2, degree formula for all shared roots. -/
theorem oddSharedRoots (hp : p.Prime) (φ : ZMod p →+* K) : (pairs z w).card = M hp b t :=
  Ducci.OddReturn.count_M z w hp φ

/-- Theorem 5.2, degree formula for the rational roots. -/
theorem oddRationalRoots (hp : p.Prime) (φ : ZMod p →+* K) [DecidableEq K] :
    ((pairs z w).filter fun u => z.val u.1 = z.val u.1 ^ p).card = R hp b t :=
  Ducci.OddReturn.count_R z w hp φ

end Counting

section Third
variable {b t : ℕ} [NeZero b] [NeZero t]

/-- Theorem 5.2, nonvanishing of the listed roots. -/
theorem oddRootNonzero {K : Type} [CommRing K] [Nontrivial K] (z : Roots K b) (i : Fin b) :
    z.val i ≠ 0 :=
  Ducci.OddReturn.root_ne z i

/-- Theorem 5.2, the only possible rational pair at three. -/
theorem ternaryPair {K : Type} [Field K] (three : (3:K) = 0)
    (z : Roots K b) (w : Roots K t) (u : Charts b t)
    (hu : u ∈ pairs z w) (fixed : z.val u.1 = z.val u.1 ^ 3) :
    z.val u.1 = 1 ∧ w.val u.2 = -1 ∧ Even t :=
  Ducci.OddReturn.third_pair three z w u hu fixed

/-- Theorem 5.2, parity test at three. -/
theorem ternaryPairCount {K : Type} [Field K] [DecidableEq K] (three : (3:K) = 0)
    (z : Roots K b) (w : Roots K t) :
    ((pairs z w).filter fun u => z.val u.1 = z.val u.1 ^ 3).card =
      if Even t then 1 else 0 :=
  Ducci.OddReturn.third_count three z w

/-- Theorem 5.2, base depth one at the ternary pair. -/
theorem ternaryBaseDepth (S : Tower 3) (Z : ∀ a, Roots (S.R a) b) (W : ∀ a, Roots (S.R a) t)
    (hb : Nat.Coprime b 3) (ht : Nat.Coprime t 3)
    (cz : ∀ a i, S.π a ((Z (a+1)).val i) = (Z a).val i)
    (cw : ∀ a j, S.π a ((W (a+1)).val j) = (W a).val j)
    (u : Charts b t) (hu : u ∈ pairs (Z 1) (W 1))
    (fixed : (Z 1).val u.1 = (Z 1).val u.1 ^ 3)
    (c : Option ℕ) (hd : ∀ a : ℕ, (W (a+1)).val u.2 = 1+(Z (a+1)).val u.1 ↔
      a+1 ≤ c.getD (a+1)) : c = some 1 :=
  Ducci.OddReturn.third_depth S Z W hb ht cz cw u hu fixed c hd

end Third

section Geometry
variable {p b t : ℕ}

/-- Theorem 5.2, change of coefficients for the time symbol. -/
theorem oddMapSymbol {K L : Type} [CommRing K] [CommRing L] (φ : K →+* L) :
    (mapSymbol φ).mapMatrix (A K) = A L :=
  Ducci.OddReturn.map_A φ

/-- Theorem 5.2, determinant of the return symbol. -/
theorem oddSymbolDet (K : Type) [CommRing K] : (A K).det = OddReturn.symbol K :=
  Ducci.OddReturn.det_A K

/-- Theorem 5.2, independence at nonrational zeros. -/
theorem oddRegular {K : Type} [Field K] (hp : p.Prime) (hzero : (p:K) = 0)
    {x y : K} (hy : y ≠ 0) (hx : y = 1+x → x ≠ x^p) :
    independentAt p (OddReturn.symbol K) x y :=
  Ducci.OddReturn.regular hp hzero hy hx

variable (S : Tower p)
  (Z : ∀ a, Roots (S.R a) b) (W : ∀ a, Roots (S.R a) t)
  (cz : ∀ a i, S.π a ((Z (a+1)).val i) = (Z a).val i)
  (cw : ∀ a j, S.π a ((W (a+1)).val j) = (W a).val j)

include cz cw in
/-- Theorem 5.2, zero test for the base depth. -/
theorem oddDepthTest (hp : p.Prime) (u : Charts b t) (a : ℕ) :
    (W a).val u.2 = 1 + (Z a).val u.1 ↔ a ≤ (depth S Z W u).getD a :=
  Ducci.OddReturn.depth_spec S Z W cz cw hp u a

/-- Theorem 5.2, determinant at a lifted pair. -/
theorem oddChartDet (u : Charts b t) (a : ℕ) :
    (atChart S Z W u a).det =
      Grid.normalize ((Z a).val u.1) ((W a).val u.2) (OddReturn.symbol (S.R a)) :=
  Ducci.OddReturn.chart_det S Z W u a

include cz cw in
/-- Theorem 5.2, reduction of the chart determinants. -/
theorem oddChartCompatibility (u : Charts b t) (a : ℕ) :
    (atChart S Z W u (a+1)).det.map (PowerSeries.map (S.π a)) =
      (atChart S Z W u a).det :=
  Ducci.OddReturn.compat S Z W cz cw u a

/-- Theorem 5.2, vanishing at the origin. -/
theorem oddChartOrigin (u : Charts b t) :
    PowerSeries.constantCoeff ((atChart S Z W u 1).det.eval 1) = 0 ↔
      u ∈ pairs (Z 1) (W 1) :=
  Ducci.OddReturn.origin S Z W u

variable [NeZero t]

include cz cw in
/-- Theorem 5.2, local count away from rational zeros. -/
theorem oddNonrational (hp : p.Prime) (odd : p ≠ 2) (s r a : ℕ) (u : Charts b t)
    (limit : u ∈ pairs (Z 1) (W 1) → (Z 1).val u.1 ≠ (Z 1).val u.1 ^ p) :
    shiftBlockCount (p^s) (p^r) (atChart S Z W u (a+1)) =
      p^(S.f * (if u ∈ pairs (Z 1) (W 1) then
        truncMass (a+1) (localEntries p s r (depth S Z W u)) else 0)) :=
  Ducci.OddReturn.nonrational S Z W cz cw hp odd s r a u limit

end Geometry

section Assembly
variable {p b t : ℕ} [NeZero b] [NeZero t] (S : Tower p)
  (hp : p.Prime) (odd : p ≠ 2) (hb : Nat.Coprime b p) (ht : Nat.Coprime t p)
  (Z : ∀ a, Roots (S.R a) b) (W : ∀ a, Roots (S.R a) t)
  (cz : ∀ a i, S.π a ((Z (a+1)).val i) = (Z a).val i)
  (cw : ∀ a j, S.π a ((W (a+1)).val j) = (W a).val j)
include hp odd hb ht cz cw

/-- Theorem 5.2, all local counts. -/
theorem oddChartMass (s r a : ℕ) (u : Charts b t) :
    shiftBlockCount (p^s) (p^r) (atChart S Z W u (a+1)) =
    p^(S.f * (if u ∈ pairs (Z 1) (W 1) then localMass S Z W s r (a+1) u else 0)) :=
  Ducci.OddReturn.local_mass S hp odd hb ht Z W cz cw s r a u

/-- Theorem 5.2, fixed points from the sum over pairs. -/
theorem oddFixedPerPair (s r a : ℕ) :
    fixedCount (p^(a+1)) (b*p^s) (t*p^r) =
      p^(∑ u ∈ pairs (Z 1) (W 1), localMass S Z W s r (a+1) u) :=
  Ducci.OddReturn.fixed_per_root S hp odd hb ht Z W cz cw s r a

/-- Theorem 5.2, complete list on a given splitting tower. -/
theorem oddSplitProfile (s r : ℕ) :
    KernelProfile p 1 (b*p^s)
      (fun a => fixedCount (p^a) (b*p^s) (t*p^r))
      (OddReturn.entries p b t s r (M hp b t) (R hp b t) (base S Z W)) :=
  Ducci.OddReturn.odd_profile S hp odd hb ht Z W cz cw s r

end Assembly

section Orbits
variable {p b t : ℕ} [NeZero b] [NeZero t] (S : Tower p)
  (hp : p.Prime) (odd : p ≠ 2) (hb : Nat.Coprime b p) (ht : Nat.Coprime t p)
  (Z : ∀ a, Roots (S.R a) b) (W : ∀ a, Roots (S.R a) t)
  (cz : ∀ a i, S.π a ((Z (a+1)).val i) = (Z a).val i)
  (cw : ∀ a j, S.π a ((W (a+1)).val j) = (W a).val j)
include hp hb ht cz cw

/-- Theorem 5.2, constancy of the local contribution under Frobenius. -/
theorem oddOrbitMassConstant (s r a : ℕ) {u v : ↥(pairs (Z 1) (W 1))}
    (h : adjacent S Z W u v) :
    localMass S Z W s r a u.val = localMass S Z W s r a v.val :=
  Ducci.OddReturn.adjacent_mass S hp hb ht Z W cz cw s r a h

include odd in
/-- Theorem 5.2, sum over Frobenius orbits with multiplicity. -/
theorem oddFixedPerOrbit (s r a : ℕ) :
    fixedCount (p^(a+1)) (b*p^s) (t*p^r) = p^(orbitMass S Z W s r (a+1)) :=
  Ducci.OddReturn.fixed_per_orbit S hp odd hb ht Z W cz cw s r a

end Orbits

/-- Theorem 5.2, one quadratic contact step. -/
theorem oddStepMass (a u i p : ℕ) (xs : Exponents) :
    truncMass a (shiftEntries u (contactStep (1*p^i) (2*p^i) (1*p^(i+1)) xs)) =
      ((p-2)*p^i)*min a (1+u) + p^i*min a (2+u) + truncMass a (shiftEntries (u+2) xs) :=
  Ducci.OddReturn.step_mass a u i p xs

/-- Theorem 5.2, ordinary contact layers. -/
theorem oddContactMass (a u p k : ℕ) (c : Option ℕ) :
    truncMass a (shiftEntries u (contactIterations p 1 2 0 [c] k)) =
      (p-2) * weight p (u+2*k) a 1 k + weight p (u+2*k) a 2 k + term (u+2*k) a c :=
  Ducci.OddReturn.contact_mass a u p k c

/-- Theorem 5.2, correction propagated through later layers. -/
theorem ternaryMass (a u k : ℕ) :
    truncMass a (shiftEntries u (contactIterations 3 1 2 1 [some 1,none,none] k)) +
      min a (u+2*(k+1)) + min a (u+2*(k+1)+1) =
    truncMass a (shiftEntries u (contactIterations 3 1 2 0 [some 1] (k+1))) + 2*a :=
  Ducci.OddReturn.exceptional_mass a u k

/-- Theorem 5.2, rational contribution outside the ternary case. -/
theorem oddRationalMass (p s r a : ℕ) (c : Option ℕ) (h : ¬(p=3 ∧ 0<min s r)) :
    truncMass a (localRat p s r c) =
      (p-2) * weight p (s+r) a 1 (min s r) + weight p (s+r) a 2 (min s r) +
      term (s+r) a c :=
  Ducci.OddReturn.ordinary_rat p s r a c h

/-- Theorem 5.2, the two infinite entries at three. -/
theorem ternaryReplacement (s r a : ℕ) (h : 0<min s r) :
    truncMass a (localRat 3 s r (some 1)) + min a (s+r) + min a (s+r+1) =
      (3-2) * weight 3 (s+r) a 1 (min s r) + weight 3 (s+r) a 2 (min s r) +
      term (s+r) a (some 1) + 2*a :=
  Ducci.OddReturn.extraordinary_rat s r a h

/-- Theorem 5.2, nonrational contribution. -/
theorem oddNonrationalMass (p s r a : ℕ) (c : Option ℕ) :
    truncMass a (localEntries p s r c) =
      (p-1) * weight p (s+r) a 1 (min s r) + term (s+r) a c :=
  Ducci.OddReturn.nrat_mass p s r a c

/-- Theorem 5.2, truncated sum for a middle row. -/
theorem oddRowMass (p s r a h count : ℕ) :
    truncMass a (row p s r h count) = count * weight p (s+r) a h (min s r) :=
  Ducci.OddReturn.row_mass p s r a h count

/-- Theorem 5.2, sum for the four rows before correction. -/
theorem oddOrdinaryMass (p b s r a M R : ℕ) (C : Exponents) :
    truncMass a (ordinary p b s r M R C) =
      ((p-1)*M-R)*weight p (s+r) a 1 (min s r) + R*weight p (s+r) a 2 (min s r) +
      truncMass a (shiftEntries (s+r) C) :=
  Ducci.OddReturn.ordinary_mass p b s r a M R C

/-- Theorem 5.2, multiplicity in a middle row. -/
theorem oddRowLength (p s r h count : ℕ) :
    (row p s r h count).length = count * ∑ i ∈ Finset.range (min s r), p^i :=
  Ducci.OddReturn.row_length p s r h count

/-- Theorem 5.2, geometric sum for the multiplicities. -/
theorem oddRowsSum {p : ℕ} (hp : 0 < p) (k : ℕ) :
    (p-1) * (∑ i ∈ Finset.range k, p^i) + 1 = p^k :=
  Ducci.OddReturn.geometric hp k

/-- Theorem 5.2, return width before correction. -/
theorem oddTableLength {p b s r M R : ℕ} {C : Exponents} (hp : 2 ≤ p)
    (low : R ≤ M) (high : M ≤ b) (len : C.length = M) :
    (ordinary p b s r M R C).length = b*p^s :=
  Ducci.OddReturn.ordinary_length hp low high len

/-- Theorem 5.2, width and truncated sum after correction. -/
theorem ternaryTable {p b t s r M R : ℕ} {C : Exponents}
    (has : p=3 → 0<min s r → Even t → 0<R ∧ some 1 ∈ C) :
    let xs := ordinary p b s r M R C
    let ys := OddReturn.entries p b t s r M R C
    ys.length = xs.length ∧ ∀ a, truncMass a ys +
      exceptionCount p t s r * (min a (s+r)+min a (s+r+1)) =
      truncMass a xs + exceptionCount p t s r * (2*a) :=
  Ducci.OddReturn.exceptional_entries has

section Gathering
variable {ι : Type*} (Z : Finset ι) (rat : ι → Prop) [DecidablePred rat] (c : ι → Option ℕ)

/-- Theorem 5.2, one base exponent per root. -/
theorem oddBaseCard : (baseList Z c).length = Z.card :=
  Ducci.OddReturn.base_length Z c

/-- Theorem 5.2, shifted sum over the base list. -/
theorem oddBaseMass (u a : ℕ) :
    truncMass a (shiftEntries u (baseList Z c)) = ∑ i ∈ Z, term u a (c i) :=
  Ducci.OddReturn.base_mass Z c u a

/-- Theorem 5.2, aggregation without labels. -/
theorem oddGather {p b t : ℕ} (hp : 2 ≤ p) (s r a : ℕ)
    (third : p=3 → (Z.filter rat).card = if Even t then 1 else 0)
    (one : p=3 → ∀ i ∈ Z, rat i → c i = some 1) :
    (∑ i ∈ Z, mass p s r a (c i) (rat i)) =
      truncMass a (OddReturn.entries p b t s r Z.card (Z.filter rat).card (baseList Z c)) :=
  Ducci.OddReturn.gather Z rat c hp s r a third one

end Gathering
end Return

section Contact
open PowerSeries OddContact
section Series
variable {R : Type*} [CommRing R] {p a : ℕ}

/-- Theorem 5.2, affine equation in the normalized coordinates. -/
theorem oddNormalize (x y : R) :
    ((normalize x y).mapMatrix (timeSymbol (ducciP R))).det =
      Polynomial.C (PowerSeries.C y) * Polynomial.X -
        Polynomial.C (1+PowerSeries.C x * (1+X)) :=
  Ducci.Grid.OddContact.normalized x y

/-- Theorem 5.2, solution of the affine equation. -/
theorem oddBranchRoot (x y v : R) (inv : y*v = 1) :
    ((normalize x y).mapMatrix (timeSymbol (ducciP R))).det.IsRoot (branch x v) :=
  Ducci.Grid.OddContact.branch_root x y v inv

/-- Theorem 5.2, unit derivative of the equation. -/
theorem oddBranchSimple (x y : R) (hy : IsUnit y) :
    IsUnit (constantCoeff
      (((normalize x y).mapMatrix (timeSymbol (ducciP R))).det.derivative.eval 1)) :=
  Ducci.Grid.OddContact.branch_simple x y hy

/-- Theorem 5.2, constant term of the branch. -/
theorem oddBranchOrigin (x v : R) : constantCoeff (branch x v) = (1+x)*v :=
  Ducci.Grid.OddContact.branch_origin x v

/-- Theorem 5.2, removal of the matching power. -/
theorem oddContactFactor (U : PowerSeries R) (k : ℕ) :
    (1+X)^k * (1 + contact U k) = U :=
  Ducci.Grid.OddContact.contact_eq U k

/-- Theorem 5.2, difference after clearing the unit. -/
theorem oddContactDifference (U : PowerSeries R) (k : ℕ) :
    (1+X)^k * contact U k = U - (1+X)^k :=
  Ducci.Grid.OddContact.contact_diff U k

/-- Theorem 5.2, constant term after removing the power. -/
theorem oddContactOrigin (U : PowerSeries R) (k : ℕ) :
    constantCoeff (contact U k) = constantCoeff U - 1 :=
  Ducci.Grid.OddContact.contact_origin U k

/-- Theorem 5.2, reduction of the contact series. -/
theorem oddContactReduction {T : Type*} [CommRing T] (π : R →+* T) (U : PowerSeries R) (k : ℕ) :
    PowerSeries.map π (contact U k) = contact (PowerSeries.map π U) k :=
  Ducci.Grid.OddContact.contact_map π U k

/-- Theorem 5.2, linear coefficient of the matching power. -/
theorem oddLinearTerm (k : ℕ) :
    coeff 1 ((1+X : PowerSeries R)^k) = (k : R) :=
  Ducci.Grid.OddContact.coefficient_one (R := R) k

/-- Theorem 5.2, twice the quadratic coefficient of the matching power. -/
theorem oddQuadraticTerm (k : ℕ) :
    2 * coeff 2 ((1+X : PowerSeries R)^k) = (k : R) * (k-1) :=
  Ducci.Grid.OddContact.coefficient_two (R := R) k

/-- Theorem 5.2, exact order two at a rational tangent. -/
theorem oddQuadraticContact [IsDomain R] (x v : R) (k : ℕ)
    (h0 : (1+x)*v = 1) (h1 : (k:R) = x*v) (nz : x*v ≠ 0) (ne : x*v ≠ 1) :
    coeff 2 (contact (branch x v) k) ≠ 0 ∧
    ∀ i < 2, coeff i (contact (branch x v) k) = 0 :=
  Ducci.Grid.OddContact.quadratic x v k h0 h1 nz ne

/-- Theorem 5.2, divisibility of the first cycle relation. -/
theorem ternaryDivisor :
    contact (branch (1 : R) (-1)) 2 ∣ iterLift 3 X 1 :=
  Ducci.Grid.OddContact.ternary_divisor (R := R)

/-- Theorem 5.2, uniqueness from all precision tests. -/
theorem oddDepthUnique {c d : Option ℕ} (h : ∀ a : ℕ, a+1 ≤ c.getD (a+1) ↔ a+1 ≤ d.getD (a+1)) :
    c = d :=
  Ducci.Grid.OddContact.depth_eq h

/-- Theorem 5.2, exceptional first layer and subsequent layers. -/
theorem ternaryLayers {S : Tower 3} (hp : Nat.Prime 3)
    (h : ∀ a, PowerSeries (S.R a))
    (coh : ∀ a, PowerSeries.map (S.π a) (h (a+1)) = h a)
    (top : coeff 2 (h 1) ≠ 0) (small : ∀ i < 2, coeff i (h 1) = 0)
    (div : ∀ a, h a ∣ iterLift 3 X 1)
    (s j : ℕ) (le : s+1 ≤ j) :
    KernelProfile 3 S.f (3^(s+1))
      (fun i => blockCount (iterLift 3 X (s+1)) (((1+X)^2*(1+h i))^(3^j)-1))
      (shiftEntries (j-(s+1)) (contactIterations 3 1 2 1 [some 1,none,none] s)) :=
  Ducci.Grid.OddContact.ternary_profile hp h coh top small div s j le

/-- Theorem 5.2, one-root realization of the local symbol. -/
theorem oddWeightedChart (x y : R) (u : Charts 1 1) :
    chartMatrix (oneRoot R) (oneRoot R) (weighted x y) u =
      (normalize x y).mapMatrix (timeSymbol (ducciP R)) :=
  Ducci.Grid.OddContact.weighted_normalized x y u

/-- Theorem 5.2, local count on the one-root grid. -/
theorem oddWeightedCount [Finite R] (hp : p.Prime) (nil : (p:R)^a = 0) (s r : ℕ) (x y : R) :
    globalCount (p^s) (p^r) (weighted x y) =
      shiftBlockCount (p^s) (p^r) ((normalize x y).mapMatrix (timeSymbol (ducciP R))) :=
  Ducci.Grid.OddContact.weighted_count hp nil s r x y

/-- Theorem 5.2, weighted action on the labelled array. -/
theorem oddWeightedAction {q l : ℕ} (x y : R) (u : Fin 1 → Array2 R q l)
    (i : Fin 1) (t : ZMod l) (j : ZMod q) :
    matrixAct (weighted x y) u i t j = y * u i (t+1) j - (u i t j + x * u i t (j+1)) :=
  Ducci.Grid.OddContact.weighted_apply x y u i t j

/-- Theorem 5.2, interchange of spatial and time coordinates. -/
theorem oddWeightedSwap (q l : ℕ) (x y : R) :
    globalCount q l (weighted x y) = globalCount l q (weighted (-y) (-x)) :=
  Ducci.Grid.OddContact.weighted_swap q l x y

/-- Theorem 5.2, interchange of local block counts. -/
theorem oddShiftSwap [Finite R] (hp : p.Prime) (nil : (p:R)^a = 0) (s r : ℕ) (x y : R) :
    shiftBlockCount (p^s) (p^r) ((normalize x y).mapMatrix (timeSymbol (ducciP R))) =
      shiftBlockCount (p^r) (p^s) ((normalize (-y) (-x)).mapMatrix (timeSymbol (ducciP R))) :=
  Ducci.Grid.OddContact.shift_swap hp nil s r x y

end Series

section Lifts
variable {p : ℕ} (S : Tower p) (hp : p.Prime)
include hp

/-- Theorem 5.2, unique compatible lifts of the ternary pair. -/
theorem ternaryLifts {b t : ℕ} [NeZero b] [NeZero t]
    (hb : Nat.Coprime b p) (ht : Nat.Coprime t p)
    (x y : ∀ a, S.R a)
    (cx : ∀ a, S.π a (x (a+1)) = x a) (cy : ∀ a, S.π a (y (a+1)) = y a)
    (hx : ∀ a, x a ^ b = 1) (hy : ∀ a, y a ^ t = 1)
    (fixed : x 1 = x 1 ^ p) (res : y 1 = 1+x 1) (three : p = 3) :
    ∀ a, x a = 1 ∧ y a = -1 :=
  Ducci.Grid.Tower.ternary_roots S hp hb ht x y cx cy hx hy fixed res three

/-- Theorem 5.2, nonzero matching slope different from one. -/
theorem oddAffineDigit
    (x y v : S.R 1) (nx : IsUnit x) (inv : y*v = 1)
    (fixed : x = x^p) (res : y = 1+x) :
    ∃ k : ℕ, (k:S.R 1) = x*v ∧ x*v ≠ 0 ∧ x*v ≠ 1 :=
  Ducci.Grid.Tower.affine_digit S hp x y v nx inv fixed res

/-- Theorem 5.2, initial layer at the base depth. -/
theorem oddContactSeed (h : ∀ a, PowerSeries (S.R a))
    (coh : ∀ i, PowerSeries.map (S.π i) (h (i+1)) = h i)
    (c : Option ℕ) (hd : ∀ a : ℕ, constantCoeff (h (a+1)) = 0 ↔ a+1 ≤ c.getD (a+1)) :
    KernelProfile p S.f (p^0) (fun i => blockCount (iterLift p X 0) (h i)) [c] :=
  Ducci.Grid.Tower.contact_seed S hp h coh c hd

/-- Theorem 5.2, rational branch with ordered lengths. -/
theorem oddBranchProfile (odd : p ≠ 2) (x y v : ∀ a, S.R a)
    (cx : ∀ a, S.π a (x (a+1)) = x a) (cv : ∀ a, S.π a (v (a+1)) = v a)
    (nx : IsUnit (x 1)) (inv : ∀ a, y a * v a = 1)
    (fixed : x 1 = x 1 ^ p) (res : y 1 = 1+x 1)
    (three : p = 3 → ∀ a, x a = 1 ∧ y a = -1)
    (c : Option ℕ) (hd : ∀ a : ℕ, y (a+1) = 1+x (a+1) ↔ a+1 ≤ c.getD (a+1))
    (s j : ℕ) (le : s ≤ j) :
    KernelProfile p S.f (p^s)
      (fun i => blockCount (iterLift p X s) ((branch (x i) (v i))^(p^j)-1))
      (shiftEntries (j-s) (if p = 3 ∧ 0 < s then
        contactIterations p 1 2 1 [some 1,none,none] (s-1)
        else contactIterations p 1 2 0 [c] s)) :=
  Ducci.Grid.Tower.branch_profile S hp odd x y v cx cv nx inv fixed res three c hd s j le

/-- Theorem 5.2, rational local count in one orientation. -/
theorem oddOrderedContact (odd : p ≠ 2)
    (x y : ∀ a, S.R a)
    (cx : ∀ a, S.π a (x (a+1)) = x a) (cy : ∀ a, S.π a (y (a+1)) = y a)
    (nx : IsUnit (x 1)) (ny : ∀ i, IsUnit (y i))
    (fixed : x 1 = x 1 ^ p) (res : y 1 = 1+x 1)
    (three : p = 3 → ∀ a, x a = 1 ∧ y a = -1)
    (c : Option ℕ) (hd : ∀ a : ℕ, y (a+1) = 1+x (a+1) ↔ a+1 ≤ c.getD (a+1))
    (s j a : ℕ) (le : s ≤ j) :
    shiftBlockCount (p^s) (p^j) ((normalize (x (a+1)) (y (a+1))).mapMatrix
      (timeSymbol (ducciP (S.R (a+1))))) =
    p^(S.f * truncMass (a+1)
      (shiftEntries (j-s) (if p = 3 ∧ 0 < s then
        contactIterations p 1 2 1 [some 1,none,none] (s-1)
        else contactIterations p 1 2 0 [c] s))) :=
  Ducci.Grid.Tower.odd_contact_le S hp odd x y cx cy nx ny fixed res three c hd s j a le

end Lifts

/-- Theorem 5.2, rational local count in either orientation. -/
theorem oddLocalContact {p : ℕ} (S : Tower p) (hp : p.Prime) (odd : p ≠ 2)
    {b t : ℕ} [NeZero b] [NeZero t] (hb : Nat.Coprime b p) (ht : Nat.Coprime t p)
    (x y : ∀ a, S.R a)
    (cx : ∀ a, S.π a (x (a+1)) = x a) (cy : ∀ a, S.π a (y (a+1)) = y a)
    (hx : ∀ a, x a ^ b = 1) (hy : ∀ a, y a ^ t = 1)
    (fixed : x 1 = x 1 ^ p) (res : y 1 = 1+x 1)
    (c : Option ℕ) (hd : ∀ a : ℕ, y (a+1) = 1+x (a+1) ↔ a+1 ≤ c.getD (a+1))
    (s r a : ℕ) :
    shiftBlockCount (p^s) (p^r) ((normalize (x (a+1)) (y (a+1))).mapMatrix
      (timeSymbol (ducciP (S.R (a+1))))) =
    p^(S.f * truncMass (a+1)
      (shiftEntries (max s r-min s r) (if p = 3 ∧ 0 < min s r then
        contactIterations p 1 2 1 [some 1,none,none] (min s r-1)
        else contactIterations p 1 2 0 [c] (min s r)))) :=
  Ducci.Grid.Tower.odd_contact S hp odd hb ht x y cx cy hx hy fixed res c hd s r a

end Contact

end DucciClaims
