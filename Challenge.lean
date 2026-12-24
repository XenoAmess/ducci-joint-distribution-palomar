module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Local Smith forms for two cyclic shifts and modular Ducci systems

This batch covers the sum of the finite exponents in the grid theorem,
the free summands and the cokernel of the integral matrix action.
The value `none` denotes infinity. The exponent `some 0` denotes a unit.
-/
@[expose] public section

namespace Ducci
open Function

/-- Sum of exponents cut off at a, with none representing infinity. -/
def truncMass (a : ℕ) (es : List (Option ℕ)) := (es.map fun e => min a (e.getD a)).sum
/-- Reduction by one digit in the scalar ring. -/
noncomputable def primeDrop (p a : ℕ) : ZMod (p^(a+1)) →+* ZMod (p^a) :=
  ZMod.castHom (show p^a ∣ p^(a+1) from pow_dvd_pow p (Nat.le_succ a)) _

/-- Equal-level rows followed by their terminal entry. -/
def towerList (p k : ℕ) (e : Option ℕ) : List (Option ℕ) :=
  (List.range k).flatMap (fun j =>
    List.replicate ((p-1)*p^(k-(j+1))) (some (2*j+1))) ++ [e.map (fun v => v+2*k)]

/-- Add to the finite exponents, preserving all infinite entries. -/
def shiftEntries (n : ℕ) (xs : List (Option ℕ)) := xs.map (Option.map fun v => v+n)

/-- One local table including the initial units. -/
def localEntries (p s r : ℕ) (z : Option ℕ) :=
  List.replicate (p^s - p^min s r) (some 0) ++
    shiftEntries (max s r-min s r) (towerList p (min s r) z)

namespace Grid
noncomputable section
/-- A complete set of b-th roots of unity separated by unit differences. -/
structure Roots (R : Type*) [CommRing R] (b : ℕ) where
  val : Fin b → R
  pow_eq_one : ∀ i, val i ^ b = 1
  separated : ∀ i j, i ≠ j → IsUnit (val i - val j)
/-- Two cyclic coordinates, time followed by space. -/
abbrev Array2.{u_2} (R : Type u_2) (n d : ℕ) := ZMod d → ZMod n → R
/-- Inner polynomial in space, outer polynomial in time. -/
abbrev Symbol2.{u_2} (R : Type u_2) [CommRing R] := Polynomial (Polynomial R)
/-- Pairs of indices of the two root systems. -/
abbrev Charts (b t : ℕ) := Fin b × Fin t
variable {R : Type*} [CommRing R] {b t : ℕ}
/-- Forward translation by the two exponents of each monomial. -/
def act {n d : ℕ} (P : Symbol2 R) (x : Array2 R n d) : Array2 R n d :=
  P.sum fun j f => f.sum fun i c => fun t a => c * x (t+j) (a+i)
/-- Apply a coefficient homomorphism in both polynomial variables. -/
def mapSymbol {S : Type*} [CommRing S] (φ : R →+* S) : Symbol2 R →+* Symbol2 S :=
  Polynomial.mapRingHom (Polynomial.mapRingHom φ)
variable {I : Type*} [Fintype I]
/-- Matrix polynomial acting on an array for each component. -/
def matrixAct {n d : ℕ} (A : Matrix I I (Symbol2 R)) (x : I → Array2 R n d) :
    I → Array2 R n d := fun i => ∑ j, act (A i j) (x j)
/-- Number of arrays killed by the original matrix action. -/
def globalCount (n d : ℕ) (A : Matrix I I (Symbol2 R)) :=
  Nat.card {x : I → Array2 R n d // matrixAct A x = 0}
/-- Evaluate at the spatial root ζ and time root η. -/
def value (P : Symbol2 R) (ζ η : R) := (P.eval (Polynomial.C η)).eval ζ
/-- Test the admissible sign pairs at precision a, allowing a minus sign
only at two and only along an axis with positive valuation. -/
def signedValueZero (p s r : ℕ) (P : Symbol2 R) (ζ η : R) : Prop :=
  (value P ζ η = 0) ∨ (p = 2 ∧ 0 < r ∧ value P ζ (-η) = 0) ∨
    (p = 2 ∧ 0 < s ∧ value P (-ζ) η = 0) ∨ (p = 2 ∧ 0 < s ∧ 0 < r ∧ value P (-ζ) (-η) = 0)
/-- Residue zeros on the rectangular root grid. -/
def zeroGrid.{u_4} {S : Type u_4} [CommRing S] (P : Symbol2 S) (z : Roots S b) (w : Roots S t) :
    Finset (Charts b t) := by
  classical
  exact Finset.univ.filter (fun u => value P (z.val u.1) (w.val u.2) = 0)
/-- The finite intermediate exponents with their multiplicities. -/
def middleRow (p s r count k : ℕ) :=
  (List.range k).flatMap (fun i =>
    List.replicate (count * ((p-1)*p^i)) (some (s+r+1-2*(i+1))))
/-- Full proposed list, with units, intermediate entries and one terminal entry per zero. -/
def entries (p s r m : ℕ) (Z : Finset (Charts b t)) (depth : Charts b t → Option ℕ) :=
  List.replicate (m*(b*p^s)*(t*p^r) - Z.card*p^min s r) (some 0) ++
  middleRow p s r Z.card (min s r) ++ Z.toList.map (fun u => (depth u).map (fun c => c+(s+r)))
end
end Grid

/-- Rank and kernel sizes prescribed by an exponent list at every precision. -/
def KernelProfile (p d w : ℕ) (N : ℕ → ℕ) (xs : List (Option ℕ)) : Prop :=
  xs.length = w ∧ ∀ a, N a = p^(d*truncMass a xs)

section
open PowerSeries
variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
variable {p a d q w : ℕ} {π : R →+* S} {σ : S →+* T}

/-- A surjection from precision a+1 to a. The target may be the zero ring. -/
def DigitDrop (p a d : ℕ) (π : R →+* S) : Prop :=
  Function.Surjective π ∧ (∀ z, (p:R)*z = 0 ↔ π z = 0) ∧
  (p:R)^(a+1) = 0 ∧ Nat.card R = (p^(a+1))^d ∧ Nat.card S = (p^a)^d

theorem DigitDrop.nil (r : DigitDrop p a d π) : (p:S)^a = 0 := by
  rw [← map_natCast π,← map_pow,← r.2.1,← pow_succ']
  exact r.2.2.1
end

theorem primeDrop_surj (p a : ℕ) : Function.Surjective (primeDrop p a) :=
  ZMod.castHom_surjective _

theorem primeDrop_ann {p : ℕ} (hp : 0 < p) (a : ℕ) (x : ZMod (p^(a+1))) :
    (p:ZMod (p^(a+1)))*x = 0 ↔ primeDrop p a x = 0 := by
  have : NeZero p := ⟨hp.ne'⟩
  have key (i : ℕ) : (p:ZMod (p^(a+1)))*i = 0 ↔
      primeDrop p a (i:ZMod (p^(a+1))) = 0 := by
    rw [map_natCast,← Nat.cast_mul,ZMod.natCast_eq_zero_iff,ZMod.natCast_eq_zero_iff]
    rw [pow_succ']
    exact ⟨Nat.dvd_of_mul_dvd_mul_left hp, Nat.mul_dvd_mul_left _⟩
  simpa only [ZMod.natCast_zmod_val] using key x.val
section
open PowerSeries
variable {R : ℕ → Type*} [∀ a, CommRing (R a)] {p d : ℕ}
variable {π : ∀ a, R (a+1) →+* R a}

def DigitCoordinates (p d : ℕ) (π : ∀ a, R (a+1) →+* R a)
    (e : ∀ a, R a ≃+ (Fin d → ZMod (p^a))) : Prop :=
  ∀ a x j, e a (π a x) j = primeDrop p a (e (a+1) x j)

theorem digit_card (hp : 0 < p) (e : ∀ a, R a ≃+ (Fin d → ZMod (p^a))) (a : ℕ) :
    Nat.card (R a) = (p^a)^d := by
  have : NeZero p := ⟨hp.ne'⟩
  rw [Nat.card_congr (e a).toEquiv,Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card,ZMod.card]

theorem DigitCoordinates.drop {e : ∀ a, R a ≃+ (Fin d → ZMod (p^a))}
    (co : DigitCoordinates p d π e) (hp : 0 < p) (a : ℕ) :
    DigitDrop p a d (π a) := by
  refine ⟨?_,?_,?_,digit_card hp e _,digit_card hp e _⟩
  · intro x
    choose y hy using fun j => primeDrop_surj p a (e a x j)
    refine ⟨(e (a+1)).symm y,?_⟩
    apply (e a).injective
    funext j
    rw [co a _ j,AddEquiv.apply_symm_apply,hy]
  · intro x
    rw [← (e (a+1)).injective.eq_iff (a := _*x),map_zero,
      ← (e a).injective.eq_iff (a := π a x),map_zero,funext_iff,funext_iff]
    apply forall_congr'
    intro j
    rw [← nsmul_eq_mul,map_nsmul,Pi.smul_apply,nsmul_eq_mul,co,Pi.zero_apply,Pi.zero_apply]
    exact primeDrop_ann hp _ _
  · have z : (↑(p^(a+1)) : ZMod (p^(a+1))) = 0 := ZMod.natCast_self _
    apply (e (a+1)).injective
    rw [← Nat.cast_pow,← mul_one (↑(p^(a+1)) : R (a+1)),← nsmul_eq_mul,map_nsmul,map_zero]
    funext j
    rw [Pi.smul_apply,nsmul_eq_mul,z,zero_mul]
    rfl
end

namespace Grid
noncomputable section
/-- Finite residue extension with compatible lifts at every precision. -/
structure Tower (p : ℕ) where
  f : ℕ
  hf : 0 < f
  R : ℕ → Type
  [ring : ∀ a, CommRing (R a)]
  π : ∀ a, R (a+1) →+* R a
  e : ∀ a, R a ≃+ (Fin f → ZMod (p^a))
  co : DigitCoordinates p f π e
  field : IsField (R 1)
attribute [instance] Tower.ring
/-- The inverse limit of the prime power residue rings. -/
def integralSubring (p : ℕ) : Subring (∀ a, ZMod (p^a)) where
  carrier := {x | ∀ a, primeDrop p a (x (a+1)) = x a}
  zero_mem' _ := map_zero _
  one_mem' _ := map_one _
  add_mem' {x y} hx hy a := by
    change primeDrop p a (x (a+1) + y (a+1)) = x a + y a
    rw [map_add,hx a,hy a]
  neg_mem' {x} hx a := by
    change primeDrop p a (-x (a+1)) = -x a
    rw [map_neg,hx a]
  mul_mem' {x y} hx hy a := by
    change primeDrop p a (x (a+1) * y (a+1)) = x a * y a
    rw [map_mul,hx a,hy a]
/-- Ring of p-adic integers represented by compatible residues. -/
abbrev Integral (p : ℕ) := ↥(integralSubring p)
/-- Projection to precision a. -/
def projection (p a : ℕ) : Integral p →+* ZMod (p^a) where
  toFun x := x.1 a
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_one' := rfl
/-- Reduce the entries of an integral matrix polynomial at each precision. -/
def levels {p : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I (Symbol2 (Integral p))) (a : ℕ) := (mapSymbol (projection p a)).mapMatrix A

namespace Tower
variable {p : ℕ} (T : Tower p)
theorem residue_p_zero (hp : p.Prime) : (p:T.R 1) = 0 := by
  simpa only [pow_one] using (T.co.drop hp.pos 1).nil

def residueScalar (hp : p.Prime) : ZMod p →+* T.R 1 :=
  ZMod.castHom (ringChar.dvd (T.residue_p_zero hp)) _

/-- Independence over the prime field stated directly with two scalar coefficients. -/
def independent (hp : p.Prime) (u v : T.R 1) : Prop :=
  ∀ a b : ZMod p,
    T.residueScalar hp a * u + T.residueScalar hp b * v = 0 → a = 0 ∧ b = 0

def logarithmicTest (hp : p.Prime) (b t : ℕ) (G : Symbol2 (T.R 1)) : Prop :=
  ∀ x y : T.R 1, x^b = 1 → y^t = 1 → value G x y = 0 →
    T.independent hp (x * (G.eval (Polynomial.C y)).derivative.eval x)
      (y * value G.derivative x y)
end Tower

section
variable {R : Type*} [CommRing R]
def scalarIn {p a : ℕ} (nil : (p:R)^a = 0) : ZMod (p^a) →+* R :=
  ZMod.castHom (ringChar.dvd (by rw [Nat.cast_pow,nil] : ((p^a:ℕ):R) = 0)) R
end

section
open PowerSeries
variable {R : Type*} [CommRing R] {b q : ℕ}

/-- Substitute X = ζ(1+x) and Y = ηT, keeping T as a polynomial variable. -/
def normalize (ζ η : R) : Symbol2 R →+* Polynomial (PowerSeries R) :=
  Polynomial.eval₂RingHom
    (Polynomial.C.comp (Polynomial.eval₂RingHom PowerSeries.C (PowerSeries.C ζ * (1+X))))
    (Polynomial.C (PowerSeries.C η) * Polynomial.X)
section
variable {t : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
def chartMatrix (z : Roots R b) (w : Roots R t) (A : Matrix I I (Symbol2 R)) (u : Charts b t) :=
  (normalize (z.val u.1) (w.val u.2)).mapMatrix A
end

section Profile
variable {R : ℕ → Type*} [∀ a, CommRing (R a)] {p f t : ℕ}
  {π : ∀ a, R (a+1) →+* R a} {e : ∀ a, R a ≃+ (Fin f → ZMod (p^a))}
  {I : Type*} [Fintype I] [DecidableEq I]

def baseChart {S : Type*} [CommRing S] {a : ℕ} (nil : (p:S)^a = 0)
    (z : Roots S b) (w : Roots S t) (A : Matrix I I (Symbol2 (ZMod (p^a))))
    (u : Charts b t) :=
  chartMatrix z w ((mapSymbol (scalarIn nil)).mapMatrix A) u
variable (co : DigitCoordinates p f π e) (hp : p.Prime)
  (z : ∀ a, Roots (R a) b) (w : ∀ a, Roots (R a) t)
  (A : ∀ a, Matrix I I (Symbol2 (ZMod (p^a))))

def charts (a : ℕ) (u : Charts b t) :=
  baseChart (co.drop hp.pos a).nil (z a) (w a) (A a) u
end Profile

section Theorem
variable {R : ℕ → Type*} [∀ a, CommRing (R a)] {p f t : ℕ}
  {π : ∀ a, R (a+1) →+* R a} {e : ∀ a, R a ≃+ (Fin f → ZMod (p^a))}
  {I : Type*} [Fintype I] [DecidableEq I]
  (co : DigitCoordinates p f π e) (hp : p.Prime)
  (A : ∀ a, Matrix I I (Symbol2 (ZMod (p^a))))

def detAt (a : ℕ) := mapSymbol (scalarIn (co.drop hp.pos a).nil) (A a).det
end Theorem
end

/-- A zero entry is encoded by `none`, including over the inverse limit. -/
def limitEntry.{u_3} (R : Type u_3) [CommRing R] (p : ℕ) (e : Option ℕ) : R :=
  match e with
  | none => 0
  | some k => p^k
end
end Grid
end Ducci

namespace Ducci.Grid.Torsion

open Finset

/-- The sum of the finite Smith exponents, with units contributing zero. -/
def torsionLength (xs : List (Option ℕ)) : ℕ := (xs.map (·.getD 0)).sum

/-- The number of zero diagonal entries. -/
def freeRank (xs : List (Option ℕ)) : ℕ := xs.count none

/-- The quotient in the torsion formula. -/
def geometric (p k : ℕ) : ℕ := (p+1)*(p^k-1)/(p-1)

/-- The absolute difference between the two levels. -/
def gap (s r : ℕ) := max s r - min s r

abbrev ZeroSlot (xs : List (Option ℕ)) := {i : Fin xs.length // xs.get i = none}
abbrev FiniteSlot (xs : List (Option ℕ)) := {i : Fin xs.length // xs.get i ≠ none}

variable (R : Type*) [CommRing R]

/-- The finite-exponent factors. A unit contributes the zero quotient. -/
abbrev FinitePart (p : ℕ) (xs : List (Option ℕ)) :=
  (i : FiniteSlot xs) → R ⧸ Ideal.span { (p:R) ^ (xs.get i.val).getD 0 }

end Ducci.Grid.Torsion

namespace DucciClaims
open Ducci Ducci.Grid Ducci.Grid.Torsion Finset

/-- Section 2.3, sum over the finite exponents. -/
theorem torsionFiniteSum (xs : List (Option ℕ)) :
    torsionLength xs = (xs.filterMap id).sum := by sorry

/-- Section 2.3, torsion length of a concatenation. -/
theorem torsionLengthAppend (xs ys : List (Option ℕ)) :
    torsionLength (xs ++ ys) = torsionLength xs + torsionLength ys := by sorry

/-- Section 2.3, free rank of a concatenation. -/
theorem torsionRankAppend (xs ys : List (Option ℕ)) :
    freeRank (xs ++ ys) = freeRank xs + freeRank ys := by sorry

/-- Section 2.3, torsion length of a repeated exponent. -/
theorem torsionLengthReplicate (n c : ℕ) :
    torsionLength (List.replicate n (some c)) = n*c := by sorry

/-- Section 2.3, free rank of a repeated finite exponent. -/
theorem torsionRankReplicate (n c : ℕ) :
    freeRank (List.replicate n (some c)) = 0 := by sorry

/-- Section 2.3, invariance of both quantities under permutation. -/
theorem torsionPermInvariant {xs ys : List (Option ℕ)} (e : xs.Perm ys) :
    torsionLength xs = torsionLength ys ∧ freeRank xs = freeRank ys := by sorry

/-- Section 2.3, linear growth of the truncated sum at high precision. -/
theorem torsionMassLinear (xs : List (Option ℕ)) {a : ℕ} (ha : torsionLength xs ≤ a) :
    truncMass a xs = torsionLength xs + a * freeRank xs := by sorry

/-- Section 2.3, recovery of both quantities from the truncated sums. -/
theorem torsionMassInvariant {xs ys : List (Option ℕ)}
    (eq : ∀ a, truncMass a xs = truncMass a ys) :
    torsionLength xs = torsionLength ys ∧ freeRank xs = freeRank ys := by sorry

/-- Section 2.3, preservation of free rank under translation. -/
theorem torsionRankShift (g : ℕ) (xs : List (Option ℕ)) :
    freeRank (shiftEntries g xs) = freeRank xs := by sorry

/-- Section 2.3, correction for infinite exponents under translation. -/
theorem torsionLengthShift (g : ℕ) (xs : List (Option ℕ)) :
    torsionLength (shiftEntries g xs) + g * freeRank xs =
      torsionLength xs + g * xs.length := by sorry

/-- Section 2.3, translation of the finite exponents alone. -/
theorem torsionLengthShiftFinite (g : ℕ) (xs : List (Option ℕ)) :
    torsionLength (shiftEntries g xs) =
      torsionLength xs + g * (xs.length - freeRank xs) := by sorry

variable {p : ℕ}

/-- Section 2.3, exact division in the geometric term. -/
theorem torsionGeometricExact (hp : 2 ≤ p) (k : ℕ) :
    (p-1) * ((p+1) * ∑ j ∈ range k, p^j) = (p+1)*(p^k-1) := by sorry

/-- Section 2.3, the geometric series identity. -/
theorem torsionGeometricSum (hp : 2 ≤ p) (k : ℕ) :
    geometric p k = (p+1) * ∑ j ∈ range k, p^j := by sorry

/-- Section 2.3, successive differences of the geometric term. -/
theorem torsionGeometricStep (hp : 2 ≤ p) (k : ℕ) :
    geometric p (k+1) = geometric p k + (p+1)*p^k := by sorry

/-- Section 2.3, number of entries at equal levels. -/
theorem torsionTowerWidth (hp : 2 ≤ p) (k : ℕ) (c : Option ℕ) :
    (towerList p k c).length = p^k := by sorry

/-- Section 2.3, free rank at equal levels. -/
theorem torsionTowerRank (p k : ℕ) (c : Option ℕ) :
    freeRank (towerList p k c) = if c = none then 1 else 0 := by sorry

/-- Section 2.3, equal levels with the terminal entry. -/
theorem torsionTowerLength (hp : 2 ≤ p) (k : ℕ) (c : Option ℕ) :
    torsionLength (towerList p k c) + 2*k * freeRank (towerList p k c) =
      geometric p k + c.getD 0 := by sorry

/-- Section 2.3, level sum in terms of the minimum and the gap. -/
theorem torsionGapBalance (s r : ℕ) : 2*min s r + gap s r = s+r := by sorry

/-- Section 2.3, one free summand exactly at infinite depth. -/
theorem torsionLocalRank (p s r : ℕ) (c : Option ℕ) :
    freeRank (localEntries p s r c) = if c = none then 1 else 0 := by sorry

/-- Section 2.3, unsigned identity with free rank correction. -/
theorem torsionLocalBalance (hp : 2 ≤ p) (s r : ℕ) (c : Option ℕ) :
    torsionLength (localEntries p s r c) + (s+r)*freeRank (localEntries p s r c) =
      geometric p (min s r) + gap s r * p^min s r + c.getD 0 := by sorry

/-- Section 2.3, finite depth and zero free rank. -/
theorem torsionLocalFinite (hp : 2 ≤ p) (s r c : ℕ) :
    torsionLength (localEntries p s r (some c)) =
      geometric p (min s r) + gap s r * p^min s r + c ∧
    freeRank (localEntries p s r (some c)) = 0 := by sorry

/-- Section 2.3, infinite depth and one free summand. -/
theorem torsionLocalInfinite (hp : 2 ≤ p) (s r : ℕ) :
    torsionLength (localEntries p s r none) + (s+r) =
      geometric p (min s r) + gap s r * p^min s r ∧
    freeRank (localEntries p s r none) = 1 := by sorry

/-- Section 2.3, the signed length formula at a single residue zero. -/
theorem torsionLocalFormula (hp : 2 ≤ p) (s r : ℕ) (c : Option ℕ) :
    (torsionLength (localEntries p s r c) : ℤ) =
      ↑((p+1)*(p^min s r-1)/(p-1)) + ↑((max s r - min s r) * p^min s r) +
      (match c with
       | some n => (n : ℤ)
       | none => -(↑(s+r) : ℤ)) := by sorry

/-- Section 2.3, either level zero including the origin. -/
theorem torsionAxes (hp : 2 ≤ p) {s r : ℕ} (h : s = 0 ∨ r = 0) (c : Option ℕ) :
    torsionLength (localEntries p s r c) = (c.map (· + (s+r))).getD 0 ∧
    freeRank (localEntries p s r c) = if c = none then 1 else 0 := by sorry

/-- Section 2.3, positivity and translation of each intermediate exponent. -/
theorem torsionRowShift {s r i : ℕ} (hi : i < min s r) :
    0 < min s r + min s r + 1 - 2*(i+1) ∧
    s+r+1-2*(i+1) = min s r + min s r + 1 - 2*(i+1) + gap s r := by sorry

/-- Section 2.3, absence of free summands among intermediate rows. -/
theorem torsionMiddleRank (p s r count k : ℕ) :
    freeRank (middleRow p s r count k) = 0 := by sorry

/-- Section 2.3, weighted sum over intermediate rows. -/
theorem torsionMiddleSum (p s r count k : ℕ) :
    torsionLength (middleRow p s r count k) =
      count * ∑ i ∈ range k, (p-1)*p^i*(s+r+1-2*(i+1)) := by sorry

/-- Section 2.3, permutation into intermediate rows and a terminal entry. -/
theorem torsionLocalRows (hp : 2 ≤ p) (s r : ℕ) (c : Option ℕ) :
    (shiftEntries (gap s r) (towerList p (min s r) c)).Perm
      (middleRow p s r 1 (min s r) ++ [c.map (· + (s+r))]) := by sorry

/-- Section 2.3, the exact contribution of the terminal depth. -/
theorem torsionLocalDecomposition (hp : 2 ≤ p) (s r : ℕ) (c : Option ℕ) :
    torsionLength (localEntries p s r c) =
      torsionLength (middleRow p s r 1 (min s r)) + (c.map (· + (s+r))).getD 0 := by sorry

/-- Section 2.3, equal levels before subtraction. -/
theorem torsionMiddleEqual (hp : 2 ≤ p) (k : ℕ) :
    torsionLength (middleRow p k k 1 k) + 2*k = geometric p k := by sorry

/-- Section 2.3, length of the intermediate rows at equal levels. -/
theorem torsionMiddleEqualSub (hp : 2 ≤ p) (k : ℕ) :
    torsionLength (middleRow p k k 1 k) = (p+1)*(p^k-1)/(p-1) - 2*k := by sorry

/-- Section 2.3, correction at unequal levels. -/
theorem torsionMiddleUnequal (hp : 2 ≤ p) (s r : ℕ) :
    torsionLength (middleRow p s r 1 (min s r)) =
      torsionLength (middleRow p (min s r) (min s r) 1 (min s r)) +
      gap s r * (p^min s r - 1) := by sorry

section Global

variable {b t : ℕ}

/-- Section 2.3, both quantities summed over residue zeros. -/
theorem torsionEntriesInvariants (p s r m : ℕ) (Z : Finset (Charts b t))
    (depth : Charts b t → Option ℕ) :
    torsionLength (entries p s r m Z depth) =
      ∑ u ∈ Z, torsionLength (localEntries p s r (depth u)) ∧
    freeRank (entries p s r m Z depth) =
      ∑ u ∈ Z, freeRank (localEntries p s r (depth u)) := by sorry

/-- Section 2.3, cardinality of the subset of infinite depths. -/
theorem torsionEntriesRank (p s r m : ℕ) (Z : Finset (Charts b t))
    (depth : Charts b t → Option ℕ) :
    freeRank (entries p s r m Z depth) = (Z.filter fun u => depth u = none).card := by sorry

/-- Section 2.3, full table including units and free entries. -/
theorem torsionEntriesBalance (hp : 2 ≤ p) (s r m : ℕ) (Z : Finset (Charts b t))
    (depth : Charts b t → Option ℕ) :
    torsionLength (entries p s r m Z depth) + (s+r)*freeRank (entries p s r m Z depth) =
      Z.card * (geometric p (min s r) + gap s r * p^min s r) +
      ∑ u ∈ Z, (depth u).getD 0 := by sorry

/-- Section 2.3, explicit length of the full table. -/
theorem torsionEntriesLengthFormula (hp : 2 ≤ p) (s r m : ℕ) (Z : Finset (Charts b t))
    (depth : Charts b t → Option ℕ) :
    torsionLength (entries p s r m Z depth) =
      Z.card * (geometric p (min s r) + gap s r * p^min s r) +
      (∑ u ∈ Z, (depth u).getD 0) - (s+r)*(Z.filter fun u => depth u = none).card := by sorry

end Global

section Cokernel

/-- Section 2.3, number of coordinates contributing to the free part. -/
theorem torsionZeroSlots (xs : List (Option ℕ)) :
    Fintype.card (ZeroSlot xs) = freeRank xs := by sorry

/-- Section 2.3, sum indexed by the cyclic quotient factors. -/
theorem torsionFiniteSlots (xs : List (Option ℕ)) :
    (∑ i : FiniteSlot xs, (xs.get i.val).getD 0) = torsionLength xs := by sorry

variable (R : Type*) [CommRing R]

/-- Section 2.3, annihilation of the finite part by the indicated power. -/
theorem torsionFiniteAnnihilator (p : ℕ) (xs : List (Option ℕ)) (z : FinitePart R p xs) :
    (p:R)^torsionLength xs • z = 0 := by sorry

variable {R} {V : Type*} [AddCommGroup V] [Module R V]

/-- Section 2.3, cokernel splitting from linear Smith coordinates. -/
theorem torsionDiagonalCokernel {xs : List (Option ℕ)} (p : ℕ) (T : V → V)
    (u v : V ≃ₗ[R] (Fin xs.length → R))
    (diag : ∀ x i, v (T x) i = limitEntry R p (xs.get i) * u x i) :
    ∃ f : V →ₗ[R] V, (∀ x, f x = T x) ∧
      Nonempty ((V ⧸ f.range) ≃ₗ[R] ((Fin (freeRank xs) → R) × FinitePart R p xs)) := by sorry

end Cokernel

section Determinant

/-- Section 2.3, product of the Smith entries. -/
theorem torsionDiagonalProduct (R : Type*) [CommRing R] (p : ℕ) (xs : List (Option ℕ)) :
    (xs.map (limitEntry R p)).prod =
      if freeRank xs = 0 then (p:R)^torsionLength xs else 0 := by sorry

/-- Section 2.3, determinant in diagonal coordinates. -/
theorem torsionDiagonalDet (R : Type*) [CommRing R] (p : ℕ) (xs : List (Option ℕ)) :
    (Matrix.diagonal (fun i => limitEntry R p (xs.get i))).det =
      if freeRank xs = 0 then (p:R)^torsionLength xs else 0 := by sorry

/-- Section 2.3, nonvanishing of powers in the inverse limit. -/
theorem torsionIntegralPowerNe (hp : 2 ≤ p) (n : ℕ) : (p : Integral p)^n ≠ 0 := by sorry

/-- Section 2.3, vanishing of the Smith determinant and positive free rank. -/
theorem torsionDiagonalDetZero (hp : 2 ≤ p) (xs : List (Option ℕ)) :
    (Matrix.diagonal (fun i => limitEntry (Integral p) p (xs.get i))).det = 0 ↔
      0 < freeRank xs := by sorry

end Determinant

/-- Section 2.3, integral grid theorem with both invariants and the cokernel. -/
theorem integralGridTorsion {p b t : ℕ} (hp : p.Prime) [NeZero b] [NeZero t]
    (hb : Nat.Coprime b p) (ht : Nat.Coprime t p) :
    ∃ (S : Tower p) (z : Roots (S.R 1) b) (w : Roots (S.R 1) t),
      (∀ x : S.R 1, x^b = 1 ↔ ∃ i, z.val i = x) ∧
      (∀ y : S.R 1, y^t = 1 ↔ ∃ j, w.val j = y) ∧
      ∀ {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
        (A : Matrix I I (Symbol2 (Integral p))),
        S.logarithmicTest hp b t (detAt S.co hp (levels A) 1) →
        ∃ (Z : ∀ a, Roots (S.R a) b) (W : ∀ a, Roots (S.R a) t),
          Z 1 = z ∧ W 1 = w ∧
          (∀ a i, S.π a ((Z (a+1)).val i) = (Z a).val i) ∧
          (∀ a i, S.π a ((W (a+1)).val i) = (W a).val i) ∧
          ∀ s r, ∃ depth : Charts b t → Option ℕ,
            let G := detAt S.co hp (levels A)
            let zeros := zeroGrid (G 1) z w
            let xs := entries p s r (Fintype.card I) zeros depth
            (∀ u ∈ zeros, ∀ a : ℕ,
              signedValueZero p s r (G (a+1)) ((Z (a+1)).val u.1) ((W (a+1)).val u.2)
                ↔ a+1 ≤ (depth u).getD (a+1)) ∧
            KernelProfile p 1 (Fintype.card I * (b*p^s) * (t*p^r))
              (fun a => globalCount (b*p^s) (t*p^r) (levels A a)) xs ∧
            (∀ u ∈ zeros, depth u = none ↔ ∀ a : ℕ,
              signedValueZero p s r (G (a+1)) ((Z (a+1)).val u.1) ((W (a+1)).val u.2)) ∧
            freeRank xs = (zeros.filter fun u => depth u = none).card ∧
            torsionLength xs = (∑ u ∈ zeros, torsionLength (localEntries p s r (depth u))) ∧
            torsionLength xs + (s+r)*freeRank xs =
              zeros.card * (geometric p (min s r) + gap s r * p^min s r) +
              (∑ u ∈ zeros, (depth u).getD 0) ∧
            (∀ a ≥ torsionLength xs, globalCount (b*p^s) (t*p^r) (levels A a) =
              p^(torsionLength xs + a*freeRank xs)) ∧
            let V := I → Array2 (Integral p) (b*p^s) (t*p^r)
            ((Matrix.diagonal (fun i => limitEntry (Integral p) p (xs.get i))).det = 0 ↔
              0 < freeRank xs) ∧
            (∃ u v : V ≃ₗ[Integral p] (Fin xs.length → Integral p),
              ∀ x i, v (matrixAct A x) i = limitEntry (Integral p) p (xs.get i) * u x i) ∧
            ∃ f : V →ₗ[Integral p] V, (∀ x, f x = matrixAct A x) ∧
              Nonempty ((V ⧸ f.range) ≃ₗ[Integral p]
                ((Fin (freeRank xs) → Integral p) × FinitePart (Integral p) p xs)) := by sorry

end DucciClaims
