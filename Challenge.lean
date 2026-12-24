module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Algebra.Field.IsField

/-!
# Residue degrees for simultaneous splitting

A tower consists of compatible coefficient rings with additive coordinates
over Z/p^a and a field of degree f at the first level. Roots records an
indexed family of b roots of unity with unit differences. Prove that
every prescribed positive residue degree d is realized by a tower and
identify exactly when both orders b and t split at this degree.

The order modulo one imposes no restriction. The construction goals
include a full Frobenius orbit and a monic irreducible polynomial of
the requested degree. No splitting field is supplied as an input.
-/
@[expose] public section
namespace Ducci

/-- Transition between consecutive scalar rings. -/
noncomputable def primeDrop (p a : ℕ) : ZMod (p^(a+1)) →+* ZMod (p^a) :=
  ZMod.castHom (show p^a ∣ p^(a+1) from pow_dvd_pow p (Nat.le_succ a)) _
section
variable {R : ℕ → Type*} [∀ a, CommRing (R a)]
def DigitCoordinates (p d : ℕ) (π : ∀ a, R (a+1) →+* R a)
    (e : ∀ a, R a ≃+ (Fin d → ZMod (p^a))) : Prop :=
  ∀ a x j, e a (π a x) j = primeDrop p a (e (a+1) x j)
end
namespace Grid
noncomputable section
open Polynomial
structure Roots (R : Type*) [CommRing R] (b : ℕ) where
  val : Fin b → R
  pow_eq_one : ∀ i, val i ^ b = 1
  separated : ∀ i j, i ≠ j → IsUnit (val i - val j)

/-- Compatible finite free algebras with residue field at precision one. -/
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

namespace MonicExtension
variable {R : Type} [CommRing R] {n : ℕ}
def low (x : Fin n → R) : R[X] := ∑ i, Polynomial.C (x i) * X ^ i.val
def relation (c : Fin n → R) := X^n + low c
end MonicExtension
end
end Grid
end Ducci

namespace DucciClaims
open Ducci Ducci.Grid Ducci.Grid.MonicExtension Polynomial Function
variable {p b t d : ℕ} (T : Tower p)

theorem degreeSplitting (hp : p.Prime) (hd : 0 < d) [NeZero b] [NeZero t] :
    (∃ S : Tower p, S.f = d ∧
      Nonempty (Roots (S.R 1) b) ∧ Nonempty (Roots (S.R 1) t)) ↔
      orderOf (p : ZMod b) ∣ d ∧ orderOf (p : ZMod t) ∣ d := by sorry

theorem degreePrescribed (hp : p.Prime) (hd : 0 < d) :
    ∃ S : Tower p, S.f = d := by sorry

theorem degreeResidueSize (hp : p.Prime) : Nat.card (T.R 1) = p^T.f := by sorry

theorem degreeRootsIff (hp : p.Prime) [NeZero b] :
    Nonempty (Roots (T.R 1) b) ↔ b ∣ p^T.f - 1 := by sorry

theorem degreeTwoOrders (hp : p.Prime) [NeZero b] [NeZero t] :
    (Nonempty (Roots (T.R 1) b) ∧ Nonempty (Roots (T.R 1) t)) ↔
      b ∣ p^T.f - 1 ∧ t ∣ p^T.f - 1 := by sorry

theorem degreeOrderCondition (hp : p.Prime) (d b : ℕ) :
    b ∣ p^d - 1 ↔ orderOf (p : ZMod b) ∣ d := by sorry

theorem degreeCriterion (hp : p.Prime) [NeZero b] [NeZero t] :
    (Nonempty (Roots (T.R 1) b) ∧ Nonempty (Roots (T.R 1) t)) ↔
      orderOf (p : ZMod b) ∣ T.f ∧ orderOf (p : ZMod t) ∣ T.f := by sorry

theorem degreeOne (hp : p.Prime) :
    Nonempty (Roots (T.R 1) 1) ∧ orderOf (p : ZMod 1) = 1 := by sorry

theorem degreeCommon (hp : p.Prime) [NeZero b] [NeZero t]
    (hb : Nat.Coprime b p) (ht : Nat.Coprime t p) :
    ∃ S : Tower p, orderOf (p : ZMod b) ∣ S.f ∧ orderOf (p : ZMod t) ∣ S.f ∧
      Nonempty (Roots (S.R 1) b) ∧ Nonempty (Roots (S.R 1) t) := by sorry

section
variable {K : Type} [Field K]

theorem degreeRootBound {P : K[X]} (nz : P ≠ 0) (v : Fin b → K)
    (inj : Injective v) (roots : ∀ i, P.eval (v i) = 0) : b ≤ P.natDegree := by sorry

theorem degreeDivisorRoots (F P : K[X]) (nz : F ≠ 0) (dvd : P ∣ F)
    (v : Fin F.natDegree → K) (inj : Injective v) (roots : ∀ i, F.eval (v i) = 0) :
    ∃ z : Fin P.natDegree → K, Injective z ∧ ∀ i, P.eval (z i) = 0 := by sorry

theorem degreeRootsInField [Finite K] [NeZero b] :
    Nonempty (Roots K b) ↔ b ∣ Nat.card K - 1 := by sorry

theorem degreeAvoidingPolynomial (hp : p.Prime) (n : ℕ) :
    ∃ P : K[X], P ≠ 0 ∧ P.natDegree < p^(n+1)-1 ∧
      ∀ i : ℕ, 0 < i → i ≤ n → ∀ x : K, x^(p^i-1) = 1 → P.eval x = 0 := by sorry

theorem degreeFullOrbit (hp : p.Prime) (hz : (p:K) = 0) (hd : 0 < d)
    (z : Roots K (p^d-1)) :
    ∃ x : K, x^(p^d) = x ∧ Injective (fun i : Fin d => x^(p^i.val)) := by sorry

theorem degreeOrbitPolynomial (hp : p.Prime) (hz : (p:K) = 0) (hd : 0 < d)
    (x : K) (close : x^(p^d) = x) :
    ∃ P : K[X], P.Monic ∧ P.natDegree = d ∧ P.IsRoot x ∧
      ∀ j, P.coeff j = P.coeff j ^ p := by sorry

variable {F : Type} [Field F]

theorem degreeOrbitIrreducible (hp : p.Prime) (hz : (p:K) = 0)
    (φ : F →+* K) (fixed : ∀ c, φ c = (φ c)^p)
    (hd : 0 < d) (x : K) (inj : Injective (fun i : Fin d => x^(p^i.val)))
    (P : F[X]) (deg : P.natDegree = d) (root : (P.map φ).IsRoot x) : Irreducible P := by sorry

end

theorem degreeIrreducible (hp : p.Prime) (hd : 0 < d) :
    ∃ c : Fin d → ZMod (p^1), Irreducible (relation c) := by sorry

end DucciClaims
