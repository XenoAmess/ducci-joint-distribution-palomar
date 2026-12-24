module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
/-!
# Sharp precision of simultaneous lifts
The two lists compared here are defined by their rank and their kernel
counts on the original matrices over every prime power. The criterion
uses signed determinant tests only at the given input precision.
-/
@[expose] public section
namespace Ducci
open Function PowerSeries
/-- Sum of exponents cut off at a, with none representing infinity. -/
def truncMass (a : ℕ) (es : List (Option ℕ)) := (es.map fun e => min a (e.getD a)).sum
/-- Reduction by one digit in the scalar ring. -/
noncomputable def primeDrop (p a : ℕ) : ZMod (p^(a+1)) →+* ZMod (p^a) :=
  ZMod.castHom (show p^a ∣ p^(a+1) from pow_dvd_pow p (Nat.le_succ a)) _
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
/-- At each zero the logarithmic derivatives are independent over the prime field. -/
def independentAt (p : ℕ) (P : Symbol2 R) (ζ η : R) : Prop :=
  value P ζ η = 0 →
    η * value P.derivative ζ η ≠ 0 ∧ ∀ c : R, c = c^p →
      ζ * (P.eval (Polynomial.C η)).derivative.eval ζ + c * (η * value P.derivative ζ η) ≠ 0
end
end Grid

/-- Rank and kernel sizes prescribed by an exponent list at every precision. -/
def KernelProfile (p d w : ℕ) (N : ℕ → ℕ) (xs : List (Option ℕ)) : Prop :=
  xs.length = w ∧ ∀ a, N a = p^(d*truncMass a xs)
section
open PowerSeries
variable {R : ℕ → Type*} [∀ a, CommRing (R a)] {p d : ℕ}
variable {π : ∀ a, R (a+1) →+* R a}

def DigitCoordinates (p d : ℕ) (π : ∀ a, R (a+1) →+* R a)
    (e : ∀ a, R a ≃+ (Fin d → ZMod (p^a))) : Prop :=
  ∀ a x j, e a (π a x) j = primeDrop p a (e (a+1) x j)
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

namespace Tower
variable {p : ℕ} (T : Tower p)

/-- The ring of compatible elements of the finite free coefficient tower. -/
def limitSubring : Subring (∀ a, T.R a) where
  carrier := {x | ∀ a, T.π a (x (a+1)) = x a}
  zero_mem' _ := map_zero _
  one_mem' _ := map_one _
  add_mem' {x y} hx hy a := by
    change T.π a (x (a+1) + y (a+1)) = x a + y a
    rw [map_add,hx a,hy a]
  neg_mem' {x} hx a := by
    change T.π a (-x (a+1)) = -x a
    rw [map_neg,hx a]
  mul_mem' {x y} hx hy a := by
    change T.π a (x (a+1) * y (a+1)) = x a * y a
    rw [map_mul,hx a,hy a]

abbrev Limit := ↥T.limitSubring

end Tower
end
end Grid
namespace LiftRealization
open Polynomial
noncomputable section
/-- Coefficients with spatial degree below b and time degree below t. -/
abbrev Rectangle.{u_5,u_6} (b t : ℕ) (N : Type u_5) (R : Type u_6) := Matrix N N (Fin b × Fin t → R)
abbrev Strip.{u_5,u_6} (b : ℕ) (N : Type u_5) (R : Type u_6) := Matrix N N (Fin b → R)
namespace Signed
section
variable {b t : ℕ} {I L S N C : Type*} [CommRing C] [Fintype N] [DecidableEq N]
/-- Expand the bounded array using monomials X^i Y^j with i < b and j < t. -/
def expandBox (B : Rectangle b t N C) : Matrix N N (Polynomial (Polynomial C)) :=
  Matrix.of fun r u => ∑ e : Fin b × Fin t,
    monomial e.2.val (monomial e.1.val (B r u e))

def expandLine (B : Strip b N C) : Matrix N N (Polynomial C) :=
  Matrix.of fun r u => ∑ e : Fin b, monomial e.val (B r u e)
end
end Signed
end
end LiftRealization
end Ducci
namespace Ducci

noncomputable section

namespace Grid

open Function Finset

/-! Eliminate the time shift in the matrix YI-P(X). We first work
over an arbitrary commutative ring, without a slope hypothesis. -/

variable {R : Type*} [CommRing R] {n d : ℕ} {I : Type*} [Fintype I] [DecidableEq I]

def timeSymbol (P : Matrix I I (Polynomial R)) : Matrix I I (Symbol2 R) :=
  Matrix.diagonal (fun _ => Polynomial.X) - Polynomial.C.mapMatrix P

/-- P evaluated on the forward spatial shift. -/
def spatialAct (P : Matrix I I (Polynomial R)) (x : I → ZMod n → R) : I → ZMod n → R :=
  fun i => ∑ j, (P i j).sum fun k c => fun a => c * x j (a+k)

/-- P(S_n)^d - I on the original labelled states. -/
def returnAct (d : ℕ) (P : Matrix I I (Polynomial R)) (x : I → ZMod n → R) :
    I → ZMod n → R :=
  (spatialAct P)^[d] x - x

def returnCount (n d : ℕ) (P : Matrix I I (Polynomial R)) :=
  Nat.card {x : I → ZMod n → R // returnAct d P x = 0}
end Grid
end
end Ducci

namespace DucciClaims
open Ducci Ducci.Grid Ducci.LiftRealization Function
open scoped Classical
noncomputable section
/-- Projection to precision a. -/
def scalarProjection (p a : ℕ) : Integral p →+* ZMod (p^a) where
  toFun x := x.1 a
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_one' := rfl
/-- Reduce the entries of an integral matrix polynomial at each precision. -/
def coeffLevels {p : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I (Symbol2 (Integral p))) (a : ℕ) := (mapSymbol (scalarProjection p a)).mapMatrix A

/-- Coefficient reduction for the one-variable return family. -/
def lineLevels {p : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    (P : Matrix J J (Polynomial (Integral p))) (a : ℕ) :=
  (Polynomial.mapRingHom (scalarProjection p a)).mapMatrix P
end
/-- The determinant extended to the coefficient ring using its scalar map.
The additive coordinates imply that the scalar map factors through ZMod (p^a). -/
noncomputable def gridDet {R : Type*} [CommRing R] {p f a : ℕ} {I : Type*}
    [Fintype I] [DecidableEq I] (e : R ≃+ (Fin f → ZMod (p^a)))
    (A : Matrix I I (Symbol2 (ZMod (p^a)))) : Symbol2 R :=
  mapSymbol (ZMod.castHom (ringChar.dvd (show ((p^a : ℕ) : R) = 0 by
    have h : (p^a : ℕ) • (1:R) = 0 := by
      apply e.injective
      rw [map_nsmul,map_zero]
      funext i
      simp only [Pi.smul_apply,nsmul_eq_mul,ZMod.natCast_self,zero_mul,Pi.zero_apply]
    simpa [nsmul_eq_mul] using h)) R) A.det

/-- N is the cap on the terminal depth. None keeps the full list. -/
def cap (shift : ℕ) (N e : Option ℕ) : Option ℕ :=
  N.elim e (fun k => some (min (shift+k) (e.getD (shift+k))))
/-- Equality up to permutation after truncation at s+r+N. -/
def agree (s r : ℕ) (N : Option ℕ) (xs ys : List (Option ℕ)) : Prop :=
  (xs.map (cap (s+r) N)).Perm (ys.map (cap (s+r) N))


variable {p b t : ℕ} {J I : Type} [Fintype J] [DecidableEq J]

/-- Project a compatible tower element directly to its a-th component. -/
noncomputable def projectionAt (T : Tower p) (a : ℕ) : T.Limit →+* T.R a where
  toFun z := z.val a
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_one' := rfl

/-- The representative lifts must follow all Frobenius orbits, with exact
periods, and include only zeros on the specified residue grid. -/
def zeroOrbits (T : Tower p) (b t : ℕ) (G : Symbol2 (T.R 1))
    (x y : I → T.Limit) (d : I → ℕ) : Prop :=
  (∀ i, x i ^ b = 1 ∧ y i ^ t = 1 ∧ value G (projectionAt T 1 (x i)) (projectionAt T 1 (y i)) = 0) ∧
  (∀ i, 0 < d i ∧ projectionAt T 1 (x i) ^ (p^d i) = projectionAt T 1 (x i) ∧
      projectionAt T 1 (y i) ^ (p^d i) = projectionAt T 1 (y i)) ∧
  (∀ i j (k : Fin (d j)), projectionAt T 1 (x i) = projectionAt T 1 (x j) ^ (p^k.val) →
      projectionAt T 1 (y i) = projectionAt T 1 (y j) ^ (p^k.val) → i = j ∧ k.val = 0) ∧
  (∀ a c, a^b = 1 → c^t = 1 → value G a c = 0 →
      ∃ i, ∃ k : Fin (d i), projectionAt T 1 (x i)^(p^k.val) = a ∧ projectionAt T 1 (y i)^(p^k.val) = c)

/-- A missing cap exceeds every finite bound. -/
def within (N : Option ℕ) (k : ℕ) := N.getD (k+1) ≤ k

/-- At h=1 the nonempty all-size-two grid at positive dyadic orders
forces the second digit. At h≥2 a finite restriction is needed precisely
when an admitted determinant vanishes at precision h. -/
def sharpBound (T : Tower p) (A : Matrix J J (Symbol2 (Integral p)))
    (x y : I → T.Limit) (d : I → ℕ) (h s r : ℕ) (N : Option ℕ) : Prop :=
  (h = 1 → Nonempty I →
    within N (if p = 2 ∧ 0 < s ∧ 0 < r ∧ ∀ i, d i = 2 then 2 else 1)) ∧
  (2 ≤ h → (∃ i, signedValueZero p s r (gridDet (T.e h) (coeffLevels A h))
    (projectionAt T h (x i)) (projectionAt T h (y i))) → within N h)

/-- Compare the kernel profiles on all pairs of symbols in C. -/
def matrixAgreement (b t s r : ℕ) (C : Matrix J J (Symbol2 (Integral p)) → Prop)
    (N : Option ℕ) :=
  ∀ A, C A → ∀ B, C B → ∀ xs ys,
    KernelProfile p 1 (Fintype.card J * (b*p^s) * (t*p^r))
      (fun a => globalCount (b*p^s) (t*p^r) (coeffLevels A a)) xs →
    KernelProfile p 1 (Fintype.card J * (b*p^s) * (t*p^r))
      (fun a => globalCount (b*p^s) (t*p^r) (coeffLevels B a)) ys →
    agree s r N xs ys

/-- Compare the profiles on the actual spatial return matrices. -/
def lineAgreement (b t s r : ℕ) (C : Matrix J J (Polynomial (Integral p)) → Prop)
    (N : Option ℕ) :=
  ∀ P, C P → ∀ Q, C Q → ∀ xs ys,
    KernelProfile p 1 (Fintype.card J * (b*p^s))
      (fun a => returnCount (b*p^s) (t*p^r) (lineLevels P a)) xs →
    KernelProfile p 1 (Fintype.card J * (b*p^s))
      (fun a => returnCount (b*p^s) (t*p^r) (lineLevels Q a)) ys →
    agree s r N xs ys

/-- Intermediate families may contain any lifts within the class, provided
they contain all bounded perturbations of the base polynomial. -/
def allPrecisionFamilies (T : Tower p) (b t : ℕ) (A : Matrix J J (Symbol2 (Integral p)))
    (x y : I → T.Limit) (d : I → ℕ) :=
  ∀ h, 0 < h → ∀ s r N,
    let bound := sharpBound T A x y d h s r N
    (∀ C : Matrix J J (Symbol2 (Integral p)) → Prop,
      (∀ B, C B → coeffLevels B h = coeffLevels A h) →
      (∀ B : Rectangle b t J (Integral p), C (A + (p^h:ℕ) • Signed.expandBox B)) →
      (matrixAgreement b t s r C N ↔ bound)) ∧
    (∀ P : Matrix J J (Polynomial (Integral p)), A = timeSymbol P →
      ∀ C : Matrix J J (Polynomial (Integral p)) → Prop,
      (∀ Q, C Q → lineLevels Q h = lineLevels P h) →
      (∀ B : Strip b J (Integral p), C (P + (p^h:ℕ) • Signed.expandLine B)) →
      (lineAgreement b t s r C N ↔ bound))

/-- The splitting-grid statement includes existence of actual profiles,
so comparisons at suppressed and at unrestricted caps use the same lists. -/
def precisionOnGrid (T : Tower p) (b t : ℕ) :=
  ∀ {K : Type} [Fintype K] [DecidableEq K] [Nonempty K]
      (A : Matrix K K (Symbol2 (Integral p))),
    let G := gridDet (T.e 1) (coeffLevels A 1)
    (∀ a c : T.R 1, a^b = 1 → c^t = 1 → independentAt p G a c) →
    (∀ s r, ∃ xs, KernelProfile p 1 (Fintype.card K * (b*p^s) * (t*p^r))
      (fun j => globalCount (b*p^s) (t*p^r) (coeffLevels A j)) xs) ∧
    (∀ P : Matrix K K (Polynomial (Integral p)), A = timeSymbol P →
      ∀ s r, ∃ xs, KernelProfile p 1 (Fintype.card K * (b*p^s))
        (fun j => returnCount (b*p^s) (t*p^r) (lineLevels P j)) xs) ∧
    ∃ (I : Type) (_ : Fintype I) (x y : I → T.Limit) (d : I → ℕ),
      zeroOrbits T b t G x y d ∧ allPrecisionFamilies T b t A x y d

/-- Uniform criterion for both complete congruence classes. -/
theorem sharpPrecision [Nonempty J] (hp : p.Prime) [NeZero b] [NeZero t]
    (hb : b.Coprime p) (ht : t.Coprime p) :
    ∃ T : Tower p, ∀ A : Matrix J J (Symbol2 (Integral p)),
      let G := gridDet (T.e 1) (coeffLevels A 1)
      (∀ a c : T.R 1, a^b = 1 → c^t = 1 → independentAt p G a c) →
      ∃ (I : Type) (_ : Fintype I) (x y : I → T.Limit) (d : I → ℕ),
        zeroOrbits T b t G x y d ∧
        ∀ h, 0 < h → ∀ s r N,
          let bound := sharpBound T A x y d h s r N
          (matrixAgreement b t s r (fun B => coeffLevels B h = coeffLevels A h) N ↔ bound) ∧
          (∀ P : Matrix J J (Polynomial (Integral p)), A = timeSymbol P →
            (lineAgreement b t s r (fun Q => lineLevels Q h = lineLevels P h) N ↔ bound)) := by sorry

/-- At every splitting grid, all intermediate families have the sharp
criterion at every cap and the full profiles exist. -/
theorem precisionAt (hp : p.Prime) [NeZero b] [NeZero t]
    (hb : b.Coprime p) (ht : t.Coprime p) (T : Tower p)
    (Z : Roots (T.R 1) b) (W : Roots (T.R 1) t) :
    precisionOnGrid T b t := by sorry

/-- Supply a single splitting tower, independent of the matrix size and
of the polynomial, witnessing the full intermediate-family result. -/
theorem precisionSplit (hp : p.Prime) [NeZero b] [NeZero t]
    (hb : b.Coprime p) (ht : t.Coprime p) :
    ∃ (T : Tower p) (Z : Roots (T.R 1) b) (W : Roots (T.R 1) t),
      (∀ a, a^b = 1 ↔ ∃ i, Z.val i = a) ∧
      (∀ c, c^t = 1 ↔ ∃ j, W.val j = c) ∧ precisionOnGrid T b t := by sorry

end DucciClaims