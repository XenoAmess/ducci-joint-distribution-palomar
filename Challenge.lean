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

This batch treats the integral operator, Frobenius orbits of the signed
depths, the return reduction and the binary formula. A zero diagonal entry
has exponent `none`. Exponent zero, written `some 0`, denotes a unit.
-/
@[expose] public section

namespace Ducci
open Function

/-- A word of length n modulo m, with sites labelled cyclically. -/
abbrev Word (m n : ℕ) := ZMod n → ZMod m
/-- Simultaneous addition of each letter and its right neighbour. -/
def step {m n : ℕ} (x : Word m n) : Word m n := fun j => x j + x (j+1)
/-- Number of fixed points of the d-th iterate. -/
noncomputable def fixedCount (m n d : ℕ) := Nat.card {x : Word m n // IsPeriodicPt step d x}
/-- Sum of exponents cut off at a, with none representing infinity. -/
def truncMass (a : ℕ) (es : List (Option ℕ)) := (es.map fun e => min a (e.getD a)).sum
/-- Reduction by one digit in the scalar ring. -/
noncomputable def primeDrop (p a : ℕ) : ZMod (p^(a+1)) →+* ZMod (p^a) :=
  ZMod.castHom (show p^a ∣ p^(a+1) from pow_dvd_pow p (Nat.le_succ a)) _
/-- Modular image of a diagonal entry of given exponent. Infinity evaluates to zero. -/
def diagEntry (p a : ℕ) (e : Option ℕ) : ZMod (p^a) := (p : ZMod (p^a))^(e.getD a)
/-- An explicit diagonal presentation by two bijections. Only the image of zero
and the coordinate formula are required. No existence of such coordinates is assumed. -/
def SmithCoordinates {V W : Type*} [Zero W] (p a : ℕ) (es : List (Option ℕ)) (T : V → W) :=
  ∃ (u : V ≃ (Fin es.length → ZMod (p^a))) (v : W ≃ (Fin es.length → ZMod (p^a))),
    v 0 = 0 ∧ ∀ x i, v (T x) i = diagEntry p a (es.get i) * (u x) i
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
/-- At each zero the logarithmic derivatives are independent over the prime field. -/
def independentAt (p : ℕ) (P : Symbol2 R) (ζ η : R) : Prop :=
  value P ζ η = 0 →
    η * value P.derivative ζ η ≠ 0 ∧ ∀ c : R, c = c^p →
      ζ * (P.eval (Polynomial.C η)).derivative.eval ζ + c * (η * value P.derivative ζ η) ≠ 0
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

section
variable {p : ℕ} {I : Type*} [Fintype I] [DecidableEq I]

/-- Projection of the spatial polynomial alone. -/
def spatialLevels (P : Matrix I I (Polynomial (Integral p))) (a : ℕ) :=
  (Polynomial.mapRingHom (projection p a)).mapMatrix P
end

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

section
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

def returnEntries (width : ℕ) (xs : List (Option ℕ)) : List (Option ℕ) :=
  let nonunits := xs.filter (· != some 0)
  List.replicate (width - nonunits.length) (some 0) ++ nonunits

/-- The one by one symbol Y-P(X). -/
def scalarTime (P : Polynomial R) : Symbol2 R := Polynomial.X - Polynomial.C P

def ducciP (R : Type*) [CommRing R] : Matrix (Fin 1) (Fin 1) (Polynomial R) :=
  Matrix.of fun _ _ => 1 + Polynomial.X
end

/-- A zero entry is encoded by `none`, including over the inverse limit. -/
def limitEntry.{u_3} (R : Type u_3) [CommRing R] (p : ℕ) (e : Option ℕ) : R :=
  match e with
  | none => 0
  | some k => p^k
end
end Grid

noncomputable section
def LinearSmithCoordinates {V : Type*} [AddCommGroup V] (p a : ℕ)
    [Module (ZMod (p^a)) V] (es : List (Option ℕ)) (T : V → V) : Prop :=
  ∃ u v : V ≃ₗ[ZMod (p^a)] (Fin es.length → ZMod (p^a)),
    ∀ x i, v (T x) i = diagEntry p a (es.get i) * (u x) i

section Towers

variable {V : ℕ → Type*} [∀ a, AddCommGroup (V a)]

def LinearSmithTower (p : ℕ) [∀ a, Module (ZMod (p^a)) (V a)]
    (drop : ∀ a, V (a+1) → V a) (es : List (Option ℕ)) (T : ∀ a, V a → V a) : Prop :=
  ∃ u v : ∀ a, V a ≃ₗ[ZMod (p^a)] (Fin es.length → ZMod (p^a)),
    (∀ a x i, primeDrop p a (u (a+1) x i) = u a (drop a x) i) ∧
    (∀ a x i, primeDrop p a (v (a+1) x i) = v a (drop a x) i) ∧
    ∀ a x i, v a (T a x) i = diagEntry p a (es.get i) * u a x i

end Towers

namespace Diagonal
abbrev Level (p a : ℕ) := ZMod (p^a)
end Diagonal

namespace LinearDiagonal
open Diagonal
variable {I : Type*}
def reduce (p : ℕ) (I : Type*) (a : ℕ) (x : I → Level p (a+1)) : I → Level p a :=
  fun i => primeDrop p a (x i)

abbrev Presentation (p : ℕ) (es : List (Option ℕ))
    (T : ∀ a, (I → Level p a) → I → Level p a) :=
  LinearSmithTower (V := fun a => I → Level p a) p (reduce p I) es T
end LinearDiagonal

namespace Grid
variable {I : Type*} [Fintype I]
def gridReduce (p : ℕ) (I : Type*) (n d a : ℕ)
    (x : I → Array2 (ZMod (p^(a+1))) n d) : I → Array2 (ZMod (p^a)) n d :=
  fun i t j => primeDrop p a (x i t j)

abbrev GridLinearSmith (p n d : ℕ) (A : ∀ a, Matrix I I (Symbol2 (ZMod (p^a))))
    (es : List (Option ℕ)) :=
  LinearSmithTower (V := fun a => I → Array2 (ZMod (p^a)) n d) p
    (gridReduce p I n d) es (fun a => matrixAct (A a))
end Grid

namespace BinaryReturn
open Grid Polynomial
def symbol (R : Type*) [CommRing R] : Symbol2 R :=
  Polynomial.X - Polynomial.C (1 + Polynomial.X)
/-! The number of residue zeros and the exceptional count. -/
@[instance_reducible]
def binaryField : Field (ZMod 2) :=
  Field.ofIsUnitOrEqZero (fun x => by
    rcases (show ∀ y : ZMod 2, y = 1 ∨ y = 0 by decide) x with h|h
    · exact Or.inl (h.symm ▸ isUnit_one)
    · exact Or.inr h)

attribute [local instance] binaryField

def M (b t : ℕ) : ℕ :=
  (EuclideanDomain.gcd ((X:Polynomial (ZMod 2))^b-1) ((1+X)^t-1)).natDegree

def E (b t r : ℕ) := if 0 < r ∧ 3 ∣ b ∧ 3 ∣ t then 2 else 0

/-! The four rows at the return width. -/
def entries (b t s r : ℕ) : List (Option ℕ) :=
  List.replicate (b*2^s - M b t * 2^min s r) (some 0) ++
  middleRow 2 s r (M b t) (min s r) ++
  List.replicate (M b t - E b t r) (some (s+r+1)) ++ List.replicate (E b t r) none

def exponent (a b t s r : ℕ) : ℕ :=
  E b t r * a + (M b t - E b t r) * min a (s+r+1) +
    M b t * ∑ i ∈ Finset.range (min s r), 2^i * min a (s+r+1-2*(i+1))

end BinaryReturn
end
end Ducci

namespace DucciClaims
open Ducci Ducci.Grid Function

/-- Theorem 1.1, integral Smith form. -/
theorem integralLinearSmith {p b t : ℕ} (hp : p.Prime) [NeZero b] [NeZero t]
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
            ∃ u v : (I → Array2 (Integral p) (b*p^s) (t*p^r)) ≃ₗ[Integral p]
                (Fin xs.length → Integral p),
              ∀ x i, v (matrixAct A x) i = limitEntry (Integral p) p (xs.get i) * u x i := by sorry

/-- Theorem 1.1, compatible linear coordinates. -/
theorem linearMatrixTower {I : Type*} [Fintype I] {p : ℕ} (hp : p.Prime)
    (A : ∀ a, Matrix I I (ZMod (p^a)))
    (comp : ∀ a i j, primeDrop p a (A (a+1) i j) = A a i j) :
    ∃ es : List (Option ℕ), es.length = Fintype.card I ∧
      LinearDiagonal.Presentation p es (fun a => (A a).mulVec) := by sorry

/-- Theorem 1.1, prescribed list. -/
theorem linearGridProfile {I : Type*} [Fintype I] {p : ℕ} (hp : p.Prime)
    (A : ∀ a, Matrix I I (Symbol2 (ZMod (p^a))))
    (compatible : ∀ a i j, mapSymbol (primeDrop p a) (A (a+1) i j) = A a i j)
    [DecidableEq I] {n d : ℕ} [NeZero n] [NeZero d]
    {xs : List (Option ℕ)}
    (profile : KernelProfile p 1 (Fintype.card I * n * d)
      (fun a => globalCount n d (A a)) xs) :
    GridLinearSmith p n d A xs := by sorry

/-- Theorem 1.1, splitting extension. -/
theorem splitRoots {p : ℕ} (hp : p.Prime) {b t : ℕ} [NeZero b] [NeZero t]
    (hb : Nat.Coprime b p) (ht : Nat.Coprime t p) :
    ∃ S : Tower p, Nonempty (Roots (S.R 1) b) ∧ Nonempty (Roots (S.R 1) t) := by sorry

/-- Theorem 1.1, exhaustion of residue roots. -/
theorem fullRootList {p : ℕ} (T : Tower p) {b : ℕ} [NeZero b] (z : Roots (T.R 1) b) (x : T.R 1) :
    x^b = 1 ↔ ∃ i, z.val i = x := by sorry

/-- Theorem 1.1, one-step lifting. -/
theorem liftOneRoot {b : ℕ} {R : ℕ → Type*} [∀ a, CommRing (R a)] {p f : ℕ}
    {π : ∀ a, R (a+1) →+* R a} (dr : ∀ a, DigitDrop p a f (π a)) (hp : p.Prime)
    (hf : 0 < f) (field : ∀ x : R 1, x ≠ 0 → IsUnit x)
    {a : ℕ} (hb : Nat.Coprime b p) (x : R (a+1)) (hx : x^b = 1) :
    ∃ y : R (a+2), π (a+1) y = x ∧ y^b = 1 := by sorry

/-- Theorem 1.1, root lifting. -/
theorem liftRootSystems {b : ℕ} {R : ℕ → Type*} [∀ a, CommRing (R a)] {p f : ℕ}
    {π : ∀ a, R (a+1) →+* R a} (dr : ∀ a, DigitDrop p a f (π a)) (hp : p.Prime)
    (hf : 0 < f) (field : ∀ x : R 1, x ≠ 0 → IsUnit x)
    (hb : Nat.Coprime b p) (z : Roots (R 1) b) :
    ∃ w : ∀ a, Roots (R a) b, w 1 = z ∧ ∀ a i, π a ((w (a+1)).val i) = (w a).val i := by sorry

/-- Theorem 1.1, one-step uniqueness. -/
theorem uniqueRootStep {p b : ℕ} (S : Tower p) (hp : p.Prime) {a : ℕ} [NeZero b] (hb : Nat.Coprime b p)
    {x y : S.R (a+2)} (hx : x^b = 1) (hy : y^b = 1)
    (e : S.π (a+1) x = S.π (a+1) y) : x = y := by sorry

/-- Theorem 1.1, uniqueness of compatible lifts. -/
theorem uniqueRootLift {p b : ℕ} (S : Tower p) (hp : p.Prime) [NeZero b] (hb : Nat.Coprime b p) (x y : ∀ a, S.R a)
    (cx : ∀ a, S.π a (x (a+1)) = x a) (cy : ∀ a, S.π a (y (a+1)) = y a)
    (hx : ∀ a, x a ^ b = 1) (hy : ∀ a, y a ^ b = 1)
    (e : x 1 = y 1) : x = y := by sorry

/-- Theorem 1.1, lifted Frobenius action. -/
theorem liftConjugate {p b : ℕ} (S : Tower p) (hp : p.Prime) [NeZero b] (hb : Nat.Coprime b p)
    (Z : ∀ a, Roots (S.R a) b)
    (cz : ∀ a i, S.π a ((Z (a+1)).val i) = (Z a).val i)
    {i j : Fin b} (e : (Z 1).val i ^ p = (Z 1).val j) (a : ℕ) :
    (Z a).val i ^ p = (Z a).val j := by sorry

/-- Theorem 1.1, signed evaluations. -/
theorem signedFrobenius {p b t : ℕ} (S : Tower p) (hp : p.Prime) [NeZero b] [NeZero t] (hb : Nat.Coprime b p) (ht : Nat.Coprime t p)
    {a : ℕ} (s r : ℕ) (P : Symbol2 (ZMod (p^(a+1)))) (x y : S.R (a+1))
    (hx : x^b = 1) (hy : y^t = 1) :
    let G := mapSymbol (scalarIn (S.co.drop hp.pos (a+1)).nil) P
    signedValueZero p s r G x y ↔ signedValueZero p s r G (x^p) (y^p) := by sorry

/-- Theorem 1.1, Frobenius orbits. -/
theorem orbitDepth {p b t : ℕ} (S : Tower p) (hp : p.Prime) [NeZero b] [NeZero t] (hb : Nat.Coprime b p)
    (ht : Nat.Coprime t p) (Z : ∀ a, Roots (S.R a) b) (W : ∀ a, Roots (S.R a) t)
    (cz : ∀ a i, S.π a ((Z (a+1)).val i) = (Z a).val i)
    (cw : ∀ a j, S.π a ((W (a+1)).val j) = (W a).val j)
    {I : Type*} [Fintype I] [DecidableEq I]
    (A : ∀ a, Matrix I I (Symbol2 (ZMod (p^a)))) (s r : ℕ)
    (depth : Charts b t → Option ℕ)
    (test : ∀ u ∈ zeroGrid (detAt S.co hp A 1) (Z 1) (W 1), ∀ a : ℕ,
      signedValueZero p s r (detAt S.co hp A (a+1))
        ((Z (a+1)).val u.1) ((W (a+1)).val u.2) ↔ a+1 ≤ (depth u).getD (a+1))
    {u v : Charts b t} (hu : u ∈ zeroGrid (detAt S.co hp A 1) (Z 1) (W 1))
    (x : (Z 1).val u.1 ^ p = (Z 1).val v.1)
    (y : (W 1).val u.2 ^ p = (W 1).val v.2) :
    v ∈ zeroGrid (detAt S.co hp A 1) (Z 1) (W 1) ∧ depth u = depth v := by sorry

/-- Theorem 1.1, prime-field fixed points. -/
theorem residueFrobenius {p : ℕ} (T : Tower p) (hp : p.Prime) (x : T.R 1) :
    x = x^p ↔ ∃ a : ZMod p, T.residueScalar hp a = x := by sorry

/-- Theorem 1.1, logarithmic derivatives. -/
theorem towerSlope {p : ℕ} (T : Tower p) (hp : p.Prime) (u v : T.R 1) :
    T.independent hp u v ↔ v ≠ 0 ∧ ∀ c : T.R 1, c = c^p → u + c*v ≠ 0 := by sorry

/-- Corollary 1.2, integral return. -/
theorem integralReturn {p n d : ℕ} (hp : p.Prime) [NeZero n] [NeZero d]
    {I : Type*} [Fintype I] [DecidableEq I] (P : Matrix I I (Polynomial (Integral p)))
    {xs : List (Option ℕ)}
    (grid : KernelProfile p 1 (Fintype.card I*n*d)
      (fun a => globalCount n d (levels (timeSymbol P) a)) xs) :
    ∃ ys, KernelProfile p 1 (Fintype.card I*n)
        (fun a => returnCount n d (spatialLevels P a)) ys ∧
      xs.Perm (List.replicate (Fintype.card I*n*(d-1)) (some 0) ++ ys) := by sorry

/-- Corollary 1.2, kernel recurrence. -/
theorem timeRecurrence {R : Type*} [CommRing R] {n d : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (P : Matrix I I (Polynomial R)) (x : I → Array2 R n d) :
    matrixAct (timeSymbol P) x = 0 ↔
      ∀ t, (fun j => x j (t+1)) = spatialAct P (fun j => x j t) := by sorry

/-- Corollary 1.2, elimination of time. -/
theorem gridReturnCount {R : Type*} [CommRing R] {I : Type*} [Fintype I] [DecidableEq I]
    (n d : ℕ) [NeZero d] (P : Matrix I I (Polynomial R)) :
    globalCount n d (timeSymbol P) = returnCount n d P := by sorry

/-- Corollary 1.2, removal of units. -/
theorem returnDeletesUnits {n d : ℕ} {I : Type*} [Fintype I] [DecidableEq I] {p : ℕ}
    [NeZero d] (hp : p.Prime)
    (P : ∀ a, Matrix I I (Polynomial (ZMod (p^a)))) {xs ys : List (Option ℕ)}
    (x : KernelProfile p 1 (Fintype.card I*n*d)
      (fun a => globalCount n d (timeSymbol (P a))) xs)
    (y : KernelProfile p 1 (Fintype.card I*n)
      (fun a => returnCount n d (P a)) ys) :
    xs.Perm (List.replicate (Fintype.card I*n*(d-1)) (some 0) ++ ys) := by sorry

/-- Corollary 1.2, return profile. -/
theorem returnProfile {n d : ℕ} {I : Type*} [Fintype I] [DecidableEq I] {p : ℕ}
    [NeZero n] [NeZero d] (hp : p.Prime)
    (P : ∀ a, Matrix I I (Polynomial (ZMod (p^a)))) {xs : List (Option ℕ)}
    (x : KernelProfile p 1 (Fintype.card I*n*d)
      (fun a => globalCount n d (timeSymbol (P a))) xs) :
    KernelProfile p 1 (Fintype.card I*n) (fun a => returnCount n d (P a))
      (returnEntries (Fintype.card I*n) xs) ∧
    xs.Perm (List.replicate (Fintype.card I*n*(d-1)) (some 0) ++
      returnEntries (Fintype.card I*n) xs) := by sorry

/-- Corollary 1.2, both diagonal models. -/
theorem timeSymbolSmith {n d : ℕ} {I : Type*} [Fintype I] [DecidableEq I] {p : ℕ}
    [NeZero n] [NeZero d] (hp : p.Prime)
    (P : ∀ a, Matrix I I (Polynomial (ZMod (p^a)))) {xs ys : List (Option ℕ)}
    (grid : ∀ a, SmithCoordinates p (a+1) xs
      (matrixAct (n := n) (d := d) (timeSymbol (P (a+1)))))
    (ret : ∀ a, SmithCoordinates p (a+1) ys (returnAct (n := n) d (P (a+1)))) :
    xs.Perm (List.replicate (Fintype.card I*n*(d-1)) (some 0) ++ ys) := by sorry

/-- Corollary 1.2, signed return list. -/
theorem globalReturn {I : Type*} [Fintype I] [DecidableEq I] {p b t f : ℕ}
    [NeZero b] [NeZero t] [Nonempty I] {A : ℕ → Type*} [∀ a, CommRing (A a)]
    {π : ∀ a, A (a+1) →+* A a} {e : ∀ a, A a ≃+ (Fin f → ZMod (p^a))}
    (co : DigitCoordinates p f π e) (hp : p.Prime)
    (P : ∀ a, Matrix I I (Polynomial (ZMod (p^a))))
    (hf : 0 < f) (field : ∀ x : A 1, x ≠ 0 → IsUnit x)
    (hb : Nat.Coprime b p) (ht : Nat.Coprime t p)
    (z : Roots (A 1) b) (w : Roots (A 1) t)
    (comp : ∀ a, (Polynomial.mapRingHom (primeDrop p a)).mapMatrix (P (a+1)) = P a)
    (reg : ∀ i j, independentAt p (detAt co hp (fun a => timeSymbol (P a)) 1)
      (z.val i) (w.val j)) :
    ∃ (Z : ∀ a, Roots (A a) b) (W : ∀ a, Roots (A a) t),
      Z 1 = z ∧ W 1 = w ∧
      (∀ a i, π a ((Z (a+1)).val i) = (Z a).val i) ∧
      (∀ a i, π a ((W (a+1)).val i) = (W a).val i) ∧
      ∀ s r, ∃ depth : Charts b t → Option ℕ,
        let G := detAt co hp (fun a => timeSymbol (P a))
        let zeros := zeroGrid (G 1) z w
        let xs := entries p s r (Fintype.card I) zeros depth
        let width := Fintype.card I * (b*p^s)
        (∀ u ∈ zeros, ∀ a : ℕ,
          signedValueZero p s r (G (a+1)) ((Z (a+1)).val u.1) ((W (a+1)).val u.2) ↔
            a+1 ≤ (depth u).getD (a+1)) ∧
        KernelProfile p 1 width (fun a => returnCount (b*p^s) (t*p^r) (P a))
          (returnEntries width xs) ∧
        xs.Perm (List.replicate (width*(t*p^r-1)) (some 0) ++ returnEntries width xs) := by sorry

/-- Corollary 1.2, scalar time symbol. -/
theorem scalarValue {R : Type*} [CommRing R] (P : Polynomial R) (ζ η : R) :
    value (scalarTime P) ζ η = 0 ↔ η = P.eval ζ := by sorry

/-- Corollary 1.2, logarithmic slope. -/
theorem scalarTimeSlope {K : Type*} [Field K] (P : Polynomial K) (p : ℕ)
    (ζ η : K) (hη : η ≠ 0) :
    independentAt p (scalarTime P) ζ η ↔
      (η = P.eval ζ →
        ζ * P.derivative.eval ζ / P.eval ζ ≠ (ζ * P.derivative.eval ζ / P.eval ζ)^p) := by sorry

/-- Corollary 1.2, exclusion of prime-field slopes. -/
theorem scalarTimeTest {p : ℕ} {K : Type*} [Field K] {b t : ℕ} [NeZero b] [NeZero t]
    (hp : p.Prime) (φ : ZMod p →+* K) (z : Roots K b) (w : Roots K t)
    (P : Polynomial K) :
    (∀ i j, independentAt p (scalarTime P) (z.val i) (w.val j)) ↔
      ∀ ζ : K, ζ^b = 1 → (P.eval ζ)^t = 1 →
        ζ * P.derivative.eval ζ / P.eval ζ ∉ Set.range φ := by sorry

/-- Corollary 1.2, Ducci specialization. -/
theorem ducciReturnCount (m n d : ℕ) [NeZero d] :
    globalCount n d (timeSymbol (ducciP (ZMod m))) = fixedCount m n d := by sorry

/-- Theorem 5.1, cubic exception. -/
theorem binaryDepth {R : ℕ → Type*} [∀ a, CommRing (R a)] {b t f : ℕ}
    {π : ∀ a, R (a+1) →+* R a} (dr : ∀ a, DigitDrop 2 a f (π a)) (hf : 0 < f)
    (field : ∀ x : R 1, x ≠ 0 → IsUnit x)
    (Z : ∀ a, Roots (R a) b) (W : ∀ a, Roots (R a) t)
    (cz : ∀ a i, π a ((Z (a+1)).val i) = (Z a).val i)
    (cw : ∀ a i, π a ((W (a+1)).val i) = (W a).val i)
    (hb : Odd b) (ht : Odd t) (u : Charts b t) [NeZero b] [NeZero t]
    (he : (W 1).val u.2 = 1 + (Z 1).val u.1)
    {s r : ℕ} {z : Option ℕ}
    (test : ∀ a : ℕ, signedValueZero 2 s r (BinaryReturn.symbol (R (a+1)))
      ((Z (a+1)).val u.1) ((W (a+1)).val u.2) ↔ a+1 ≤ z.getD (a+1)) :
    (z = none ↔ 0 < r ∧ (Z 1).val u.1 ^ 2 + (Z 1).val u.1 + 1 = 0) ∧
      (z = none ∨ z = some 1) := by sorry

/-- Theorem 5.1, size of the zero grid. -/
theorem binaryGridSize {K : Type*} [Field K] {b t : ℕ}
    (z : Roots K b) (w : Roots K t) [NeZero b] [NeZero t] (h2 : (2:K) = 0) : (zeroGrid (BinaryReturn.symbol K) z w).card = BinaryReturn.M b t := by sorry

/-- Theorem 5.1, number of infinite entries. -/
theorem binaryInfiniteCount {K : Type*} [Field K] {b t : ℕ}
    (z : Roots K b) (w : Roots K t) [NeZero b] [NeZero t] (h2 : (2:K) = 0) (r : ℕ) (depth : Charts b t → Option ℕ)
    (h : ∀ u ∈ zeroGrid (BinaryReturn.symbol K) z w,
      depth u = none ↔ 0 < r ∧ z.val u.1 ^ 2 + z.val u.1 + 1 = 0) :
    ((zeroGrid (BinaryReturn.symbol K) z w).filter fun u => depth u = none).card = BinaryReturn.E b t r := by sorry

/-- Theorem 5.1, all finite precisions. -/
theorem binaryReturn {n d : ℕ} (hn : 0 < n) (hd : 0 < d) :
    let s := n.factorization 2
    let r := d.factorization 2
    let b := n / 2^s
    let t := d / 2^r
    (BinaryReturn.entries b t s r).length = n ∧
    LinearDiagonal.Presentation 2 (BinaryReturn.entries b t s r)
      (fun a (x : Word (2^a) n) => step^[d] x - x) ∧
    ∀ a, fixedCount (2^a) n d = 2 ^ BinaryReturn.exponent a b t s r := by sorry

/-- Theorem 5.1, integral return map. -/
theorem integralBinaryReturn {n d : ℕ} (hn : 0 < n) (hd : 0 < d) :
    let s := n.factorization 2
    let r := d.factorization 2
    let b := n / 2^s
    let t := d / 2^r
    let xs := BinaryReturn.entries b t s r
    xs.length = n ∧
    (∃ u v : (ZMod n → Integral 2) ≃ₗ[Integral 2] (Fin xs.length → Integral 2),
      ∀ x i, v ((fun (x : ZMod n → Integral 2) i => x i + x (i+1))^[d] x - x) i = limitEntry (Integral 2) 2 (xs.get i) * u x i) ∧
    ∀ a, fixedCount (2^a) n d = 2 ^ BinaryReturn.exponent a b t s r := by sorry

end DucciClaims
