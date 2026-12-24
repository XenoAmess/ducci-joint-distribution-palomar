module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
/-!
# Recovery and tangencies for two cyclic shifts

The depth convention is none for infinity, some k for a finite exponent k.
An uncapped observation retains all exponents, including the zero diagonal.
The input to the matrix contact theorem is the determinant family. Its
implicit branch, maximizing twists and exponent lists are outputs.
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
/-- Reduction by one digit, including ring sizes and the p-annihilator. -/
def DigitDrop {R S : Type*} [CommRing R] [CommRing S] (p a d : ℕ) (π : R →+* S) : Prop :=
  Function.Surjective π ∧ (∀ z, (p:R)*z = 0 ↔ π z = 0) ∧
  (p:R)^(a+1) = 0 ∧ Nat.card R = (p^(a+1))^d ∧ Nat.card S = (p^a)^d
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
section
open PowerSeries
variable {R : Type*} [CommRing R] {b q : ℕ}

/-- Substitute X = ζ(1+x) and Y = ηT, keeping T as a polynomial variable. -/
def normalize (ζ η : R) : Symbol2 R →+* Polynomial (PowerSeries R) :=
  Polynomial.eval₂RingHom
    (Polynomial.C.comp (Polynomial.eval₂RingHom PowerSeries.C (PowerSeries.C ζ * (1+X))))
    (Polynomial.C (PowerSeries.C η) * Polynomial.X)
end
end
noncomputable section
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

def ducciP (R : Type*) [CommRing R] : Matrix (Fin 1) (Fin 1) (Polynomial R) :=
  Matrix.of fun _ _ => 1 + Polynomial.X
end
end
/-! Recovery of the signed data at a finite cap or at every depth. -/
variable {b t : ℕ}
/-- Only the first increase in either order affects the sign choices at two. -/
def orderType (p i : ℕ) := if p = 2 then min i 1 else 0
/-- The signed depth data used by the integral theorem on its zero grid.
The same roots are used for every pair of orders. -/
def signedData {R : ℕ → Type*} [∀ a, CommRing (R a)] (p : ℕ)
    (Z : Finset (Charts b t)) (G : ∀ a, Symbol2 (R a))
    (ζ : ∀ a, Fin b → R a) (η : ∀ a, Fin t → R a)
    (d : ℕ → ℕ → Charts b t → Option ℕ) : Prop :=
  ∀ s r, ∀ u ∈ Z, ∀ a : ℕ,
    signedValueZero p s r (G (a+1)) (ζ (a+1) u.1) (η (a+1) u.2) ↔
      a+1 ≤ (d s r u).getD (a+1)
/-- An observed list after a specified common number of units is removed. -/
def represents (p m : ℕ) (Z : Finset (Charts b t))
    (d : ℕ → ℕ → Charts b t → Option ℕ)
    (L : ℕ → ℕ → List (Option ℕ)) (removed : ℕ → ℕ → ℕ) : Prop :=
  ∀ s r, (entries p s r m Z (d s r)).Perm
    (List.replicate (removed s r) (some 0) ++ L s r)
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
/-- Agreement with the original kernel counts at all precisions. -/
def isListing {p : ℕ} (b t : ℕ) (A : Matrix I I (Symbol2 (Integral p)))
    (L : ℕ → ℕ → List (Option ℕ)) (removed : ℕ → ℕ → ℕ) : Prop :=
  ∀ s r, KernelProfile p 1 (Fintype.card I * (b*p^s) * (t*p^r))
    (fun a => globalCount (b*p^s) (t*p^r) (levels A a))
    (List.replicate (removed s r) (some 0) ++ L s r)
end Grid
/-- The exponent B at the 2-adic order r of a return time divisible by three. -/
def cubeExponent (a s r : ℕ) :=
  if r = 0 then 2*min a (s+1)
  else 2*a + ∑ j ∈ Finset.range (min s r), 2^(j+1)*min a (s+r+1-2*(j+1))
section
variable {R : Type*} [CommRing R]
/-- Quotient by the principal ideal generated by h. -/
abbrev SeriesBlock (h : PowerSeries R) := PowerSeries R ⧸ Ideal.span {h}
/-- Canonical projection to the power series quotient. -/
noncomputable def blockMap (h : PowerSeries R) : PowerSeries R →+* SeriesBlock h :=
  Ideal.Quotient.mk (Ideal.span {h})
/-- Image of coefficients as constant series modulo h. -/
noncomputable def constantIn (h : PowerSeries R) : R →+* SeriesBlock h :=
  (blockMap h).comp PowerSeries.C
end
/-- Order q relation in the local coordinate X. -/
noncomputable def cycleRel.{u_2} (R : Type u_2) [CommRing R] (q : ℕ) : PowerSeries R := (1+X)^q-1
/-- The cyclic shift represented by 1+X in the quotient. -/
noncomputable def cycleRoot.{u_2} (R : Type u_2) [CommRing R] (q : ℕ) :=
  blockMap (cycleRel R q) (1+X)
/-- The coefficient ring with one local shift adjoined. -/
abbrev CyclicBlock.{u_2} (R : Type u_2) [CommRing R] (q : ℕ) := SeriesBlock (cycleRel R q)
/-- First impose the spatial relation on coefficients of the time polynomial. -/
noncomputable def spatialEval.{u_2} (R : Type u_2) [CommRing R] (q : ℕ) :
    Polynomial (PowerSeries R) →+* Polynomial (CyclicBlock R q) :=
  Polynomial.mapRingHom (blockMap (cycleRel R q))
/-- Evaluate the time polynomial at the second shift. -/
noncomputable def timeEval.{u_2} (R : Type u_2) [CommRing R] (q : ℕ) :
    Polynomial R →+* SeriesBlock (cycleRel R q) :=
  Polynomial.eval₂RingHom (constantIn (cycleRel R q)) (cycleRoot R q)
/-- Kernel size for the two local shifts of orders n and d. -/
noncomputable def shiftBlockCount {R : Type*} [CommRing R] {I : Type*} [Fintype I] [DecidableEq I]
    (n d : ℕ) (A : Matrix I I (Polynomial (PowerSeries R))) :=
  Nat.card {x // ((timeEval (CyclicBlock R n) d).mapMatrix
    ((spatialEval R n).mapMatrix A)).mulVec x = 0}
/-- Initial order in the residue ring modulo c. -/
def InitialOrder {R : Type*} [CommRing R] (c : R) (w : ℕ) (h : PowerSeries R) : Prop :=
  IsUnit (coeff w h) ∧ ∀ j < w, c ∣ coeff j h
/-- Kernel size of multiplication by z modulo h. -/
noncomputable def blockCount {R : Type*} [CommRing R] (h z : PowerSeries R) :=
  Nat.card {x : SeriesBlock h // blockMap h z*x = 0}
/-- Add one to each finite exponent and retain infinite exponents. -/
def raiseEntries (xs : List (Option ℕ)) := xs.map (Option.map Nat.succ)
/-- Two successive list exchanges at a rational tangent. -/
def contactStep (a b q : ℕ) (xs : List (Option ℕ)) :=
  List.replicate (q-b) (some 1) ++ List.replicate (b-a) (some 2) ++ raiseEntries (raiseEntries xs)
/-- One list exchange from rank b to q. -/
def exchangeTail (q b : ℕ) (xs : List (Option ℕ)) :=
  List.replicate (q-b) (some 1) ++ raiseEntries xs
/-- Lift 1+z to its p^i power and subtract one. -/
noncomputable def iterLift {R : Type*} [CommRing R] (p : ℕ) (z : R) (i : ℕ) := (1+z)^(p^i)-1
/-- Add n to finite exponents and preserve infinity. -/
def shiftEntries (n : ℕ) (xs : List (Option ℕ)) := xs.map (Option.map fun v => v+n)
/-- e entries differing by at most one and summing to the given depth, or all infinite. -/
def balancedEntries (e : ℕ) : Option ℕ → List (Option ℕ)
  | none => List.replicate e none
  | some m => List.replicate (e-m%e) (some (m/e)) ++ List.replicate (m%e) (some (m/e+1))
/-- Iterate the ordinary contact rule starting at layer j. -/
def contactIterations (p A B j : ℕ) (xs : List (Option ℕ)) : ℕ → List (Option ℕ)
  | 0 => xs
  | n+1 => contactStep (A*p^(j+n)) (B*p^(j+n)) (A*p^(j+n+1))
      (contactIterations p A B j xs n)
/-- The first precision detecting a nonzero value, counted from zero. -/
noncomputable def scalarDepth {R : ℕ → Type*} [∀ i, CommRing (R i)] (x : ∀ a, R a) : Option ℕ := by
  classical
  exact if h : ∃ n, x (n+1) ≠ 0 then some (Nat.find h) else none
/-- A maximizing twist and its capped contact order. -/
def BestTwist {R : Type*} [CommRing R] (p s : ℕ) (U : PowerSeries R) (k e : ℕ) :=
  k < p^s ∧ e ≤ p^s ∧ X^e ∣ U-(1+X)^k ∧
    ∀ b < p^s, ∀ n ≤ p^s, X^n ∣ U-(1+X)^b → n ≤ e
/-- The iterated list with its final shift, including the critical first step. -/
def twistEntries (p s j e ρ : ℕ) (T S : List (Option ℕ)) :=
  shiftEntries (j-s+ρ) (if (p-1)*p^ρ ≤ e then
    contactIterations p (p^ρ) e 1 (exchangeTail (p*p^ρ) e S) (s-(ρ+1))
  else contactIterations p (p^ρ) e 0 T (s-ρ))
/-- Contact read directly from evaluations of the reduced determinant. -/
def DeterminantContact {R : Type*} [CommRing R] (p : ℕ)
    (G : Polynomial (PowerSeries R)) (e : ℕ) :=
  e ≤ p ∧ (∃ a < p, X^e ∣ G.eval ((1+X)^a)) ∧
    ∀ a < p, ∀ j ≤ p, X^j ∣ G.eval ((1+X)^a) → j ≤ e
end Ducci
namespace Ducci.Grid.OddContact
open PowerSeries
noncomputable section
variable {R : Type*} [CommRing R]
/-- Solve y T = 1 + x(1+X), with v the inverse of y. -/
def branch (x v : R) : PowerSeries R :=
  PowerSeries.C ((1+x)*v) + PowerSeries.C (x*v)*X

/-- Remove the chosen power of the spatial shift. -/
def contact (U : PowerSeries R) (k : ℕ) : PowerSeries R :=
  U * invOfUnit ((1+X)^k) 1 - 1
end
end Ducci.Grid.OddContact
namespace Ducci
/-- Count exponents strictly above a, with infinity counted at every level. -/
def aboveLevel (a : ℕ) (es : List (Option ℕ)) : ℕ :=
  (es.map fun e => if a < e.getD (a+1) then 1 else 0).sum
namespace SlopeTest
open PowerSeries Grid
noncomputable section
/-- The derivative ratio avoids the prime field. -/
def transverse.{u_3} (p : ℕ) {K : Type u_3} [CommRing K] (G : Polynomial (PowerSeries K)) :=
  ∀ z : K, z = z^p → coeff 1 (G.eval 1) + z*constantCoeff (G.derivative.eval 1) ≠ 0
/- Exchange the two indeterminates. -/
open Polynomial in
def exchange.{u_3} (K : Type u_3) [CommRing K] : Symbol2 K →+* Symbol2 K :=
  eval₂RingHom (eval₂RingHom (Polynomial.C.comp Polynomial.C) Polynomial.X)
    (Polynomial.C Polynomial.X)
variable {K : Type*} [CommRing K]
/-- Nonvanishing derivative in the second coordinate. -/
def simpleY (G : Polynomial (PowerSeries K)) := constantCoeff (G.derivative.eval 1) ≠ 0
/-- Choose a simple direction compatible with the order of the two cycles. -/
def oriented (p s r : ℕ) (G H : Polynomial (PowerSeries K)) (e : ℕ) :=
  (s ≤ r ∧ simpleY G ∧ DeterminantContact p G e) ∨
  (r ≤ s ∧ simpleY H ∧ DeterminantContact p H e)
/-- Contact on the normalized chart, allowing either direction at equal orders. -/
def pointContact.{u_3} {K : Type u_3} [CommRing K] (p s r : ℕ) (P : Symbol2 K) (z w : K) :=
  oriented p s r (normalize z w P) (normalize w z (exchange K P))
end
end SlopeTest
end Ducci

namespace DucciClaims
open Ducci Ducci.Grid Function PowerSeries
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
open Ducci.Grid.OddContact
open Ducci.SlopeTest

theorem cubeSymmetry (a s r : ℕ) (hs : 0 < s) (hr : 0 < r) :
    cubeExponent a s r = cubeExponent a r s := by sorry

theorem observedLists (s r n : ℕ) (xs ys : List (Option ℕ)) :
    (agree s r none xs ys ↔ xs.Perm ys) ∧
    (agree s r (some n) xs ys ↔
      (xs.map fun e => min (s+r+n) (e.getD (s+r+n))).Perm
        (ys.map fun e => min (s+r+n) (e.getD (s+r+n)))) := by sorry

theorem cancelRows {b t : ℕ} (p s r m : ℕ) (N : Option ℕ) (Z : Finset (Charts b t))
    (d e : Charts b t → Option ℕ) :
    agree s r N (entries p s r m Z d) (entries p s r m Z e) ↔
      (Z.toList.map (fun u => cap 0 N (d u))).Perm
        (Z.toList.map (fun u => cap 0 N (e u))) := by sorry

theorem representative (p s r : ℕ) :
    orderType p s ≤ 1 ∧ orderType p r ≤ 1 ∧
      (p ≠ 2 → orderType p s = 0 ∧ orderType p r = 0) := by sorry

theorem signedType {R : Type*} [CommRing R] (p s r : ℕ) (P : Symbol2 R) (ζ η : R) :
    signedValueZero p (orderType p s) (orderType p r) P ζ η ↔ signedValueZero p s r P ζ η := by sorry

theorem depthType {b t : ℕ} {R : ℕ → Type*} [∀ a, CommRing (R a)] {p : ℕ}
    {Z : Finset (Charts b t)} {G : ∀ a, Symbol2 (R a)}
    {ζ : ∀ a, Fin b → R a} {η : ∀ a, Fin t → R a}
    {d : ℕ → ℕ → Charts b t → Option ℕ} (data : signedData p Z G ζ η d)
    (s r : ℕ) {u : Charts b t} (hu : u ∈ Z) :
    d (orderType p s) (orderType p r) u = d s r u := by sorry

theorem fourOrders {b t : ℕ} {R : ℕ → Type*} [∀ a, CommRing (R a)] {p m : ℕ}
    {Z : Finset (Charts b t)} {G G' : ∀ a, Symbol2 (R a)}
    {ζ : ∀ a, Fin b → R a} {η : ∀ a, Fin t → R a}
    {ζ' : ∀ a, Fin b → R a} {η' : ∀ a, Fin t → R a}
    {d e : ℕ → ℕ → Charts b t → Option ℕ}
    {L M : ℕ → ℕ → List (Option ℕ)} {removed : ℕ → ℕ → ℕ}
    (x : signedData p Z G ζ η d) (y : signedData p Z G' ζ' η' e)
    (l : represents p m Z d L removed) (k : represents p m Z e M removed)
    (N : Option ℕ) (s r : ℕ) :
    agree s r N (L s r) (M s r) ↔
    agree (orderType p s) (orderType p r) N
      (L (orderType p s) (orderType p r)) (M (orderType p s) (orderType p r)) := by sorry

theorem integralRecovery {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {p b t : ℕ} (hp : p.Prime) [NeZero b] [NeZero t]
    (hb : Nat.Coprime b p) (ht : Nat.Coprime t p) :
    ∃ S : Tower p, ∀ (A B : Matrix I I (Symbol2 (Integral p))),
      let G := gridDet (S.e 1) (levels A 1)
      let G' := gridDet (S.e 1) (levels B 1)
      G = G' → (∀ x y : S.R 1, x^b = 1 → y^t = 1 → independentAt p G x y) →
      ∀ (L M : ℕ → ℕ → List (Option ℕ)) (removed : ℕ → ℕ → ℕ),
        isListing b t A L removed → isListing b t B M removed →
        ∀ N : Option ℕ,
          (∀ s r : ℕ,
            agree s r N (L s r) (M s r) ↔
            agree (orderType p s) (orderType p r) N
              (L (orderType p s) (orderType p r)) (M (orderType p s) (orderType p r))) ∧
          ((∀ s r, agree s r N (L s r) (M s r)) ↔
            ∀ s ≤ 1, ∀ r ≤ 1, agree s r N (L s r) (M s r)) ∧
          (p ≠ 2 → ((∀ s r, agree s r N (L s r) (M s r)) ↔ agree 0 0 N (L 0 0) (M 0 0))) := by sorry

theorem listingReturn {I : Type*} [Fintype I] [DecidableEq I] {b t : ℕ}
    {p : ℕ} (hp : p.Prime) [NeZero b] [NeZero t]
    (P : Matrix I I (Polynomial (Integral p)))
    (L : ℕ → ℕ → List (Option ℕ))
    (counts : ∀ s r, KernelProfile p 1 (Fintype.card I * (b*p^s))
      (fun a => returnCount (b*p^s) (t*p^r) (spatialLevels P a)) (L s r)) :
    isListing b t (timeSymbol P) L (fun s r => Fintype.card I*(b*p^s)*(t*p^r-1)) := by sorry

theorem returnRecovery {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {p b t : ℕ} (hp : p.Prime) [NeZero b] [NeZero t]
    (hb : Nat.Coprime b p) (ht : Nat.Coprime t p) :
    ∃ S : Tower p, ∀ (A B : Matrix I I (Polynomial (Integral p))),
      let G := gridDet (S.e 1) (levels (timeSymbol A) 1)
      let G' := gridDet (S.e 1) (levels (timeSymbol B) 1)
      G = G' → (∀ x y : S.R 1, x^b = 1 → y^t = 1 → independentAt p G x y) →
      ∀ (L M : ℕ → ℕ → List (Option ℕ)),
        (∀ s r, KernelProfile p 1 (Fintype.card I * (b*p^s))
          (fun a => returnCount (b*p^s) (t*p^r) (spatialLevels A a)) (L s r)) →
        (∀ s r, KernelProfile p 1 (Fintype.card I * (b*p^s))
          (fun a => returnCount (b*p^s) (t*p^r) (spatialLevels B a)) (M s r)) →
        ∀ N : Option ℕ,
          (∀ s r : ℕ,
            agree s r N (L s r) (M s r) ↔
            agree (orderType p s) (orderType p r) N
              (L (orderType p s) (orderType p r)) (M (orderType p s) (orderType p r))) ∧
          ((∀ s r, agree s r N (L s r) (M s r)) ↔
            ∀ s ≤ 1, ∀ r ≤ 1, agree s r N (L s r) (M s r)) ∧
          (p ≠ 2 → ((∀ s r, agree s r N (L s r) (M s r)) ↔ agree 0 0 N (L 0 0) (M 0 0))) := by sorry

theorem localLower {p s r : ℕ} (hp : p.Prime) (hs : 0 < s) (sr : s ≤ r)
    {K I : Type*} [CommRing K] [Finite K] [Nontrivial K] [Fintype I] [DecidableEq I]
    (hz : (p:K) = 0) (field : ∀ x : K, x ≠ 0 → IsUnit x)
    (A : Matrix I I (Polynomial (PowerSeries K)))
    (zero : constantCoeff (A.det.eval 1) = 0) :
    Nat.card K ^ (p^s) ≤ shiftBlockCount (p^s) (p^r) A ∧
    (shiftBlockCount (p^s) (p^r) A = Nat.card K ^ (p^s) →
      constantCoeff (A.det.derivative.eval 1) ≠ 0 ∨
      s = r ∧ coeff 1 (A.det.eval 1) ≠ 0) := by sorry

theorem matrixLayers {R : ℕ → Type*} [∀ i, CommRing (R i)]
    {π : ∀ i, R (i+1) →+* R i} {p d : ℕ}
    {I : Type*} [Fintype I] [DecidableEq I]
    (r : ∀ i, DigitDrop p i d (π i)) (hp : p.Prime)
    (hd : 0 < d) (field : ∀ x : R 1, x ≠ 0 → IsUnit x)
    (A : ∀ a, Matrix I I (Polynomial (PowerSeries (R a))))
    (comp : ∀ a, (A (a+1)).det.map (PowerSeries.map (π a)) = (A a).det)
    (zero : constantCoeff ((A 1).det.eval 1) = 0)
    (simple : constantCoeff ((A 1).det.derivative.eval 1) ≠ 0) :
    ∃ e, DeterminantContact p (A 1).det e ∧ 1 ≤ e ∧ e ≤ p ∧
      (e = 1 ↔ transverse p (A 1).det) ∧
      ∀ j h, let q := p^(j+1)
             let count := fun a => shiftBlockCount q (p^(j+1+h)) (A a)
             count 1 = p^(d*q) ∧ count (h+1) = p^(d*((h+1)*q)) ∧
             count (h+2) = p^(d*((h+1)*q+e*p^j)) := by sorry

theorem localDeficit {R : ℕ → Type*} [∀ i, CommRing (R i)]
    {π : ∀ i, R (i+1) →+* R i} {p d : ℕ}
    {I : Type*} [Fintype I] [DecidableEq I]
    (r : ∀ i, DigitDrop p i d (π i)) (hp : p.Prime)
    (hd : 0 < d) (field : ∀ x : R 1, x ≠ 0 → IsUnit x)
    (A : ∀ a, Matrix I I (Polynomial (PowerSeries (R a))))
    (comp : ∀ a, (A (a+1)).det.map (PowerSeries.map (π a)) = (A a).det)
    (zero : constantCoeff ((A 1).det.eval 1) = 0)
    (simple : constantCoeff ((A 1).det.derivative.eval 1) ≠ 0)
    (j h : ℕ) (xs : List (Option ℕ))
    (profile : ∀ a, 0 < a → shiftBlockCount (p^(j+1)) (p^(j+1+h)) (A a) =
      p^(d*truncMass a xs)) :
    ∃ e, DeterminantContact p (A 1).det e ∧ 1 ≤ e ∧ e ≤ p ∧
      (∀ a ≤ h, aboveLevel a xs = p^(j+1)) ∧
      xs.count (some (h+1)) + (e-1)*p^j = p^(j+1)-p^j ∧
      (xs.count (some (h+1)) = p^(j+1)-p^j ↔ transverse p (A 1).det) := by sorry

theorem exchangeCount {K : Type*} [CommRing K] [Finite K] {p a : ℕ} (hp : p.Prime) (nil : (p:K)^a = 0)
    (s r : ℕ) (z w : K) {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I (Symbol2 K)) :
    shiftBlockCount (p^s) (p^r) ((normalize z w).mapMatrix A) =
      shiftBlockCount (p^r) (p^s) ((normalize w z).mapMatrix ((exchange K).mapMatrix A)) := by sorry

theorem symmetricSlope {K : Type*} [CommRing K] {p : ℕ} (field : ∀ x : K, x ≠ 0 → IsUnit x) (hp : p.Prime)
    {G H : Polynomial (PowerSeries K)}
    (dx : coeff 1 (G.eval 1) = constantCoeff (H.derivative.eval 1))
    (dy : coeff 1 (H.eval 1) = constantCoeff (G.derivative.eval 1)) :
    (simpleY G ∧ transverse p G) ↔ (simpleY H ∧ transverse p H) := by sorry

theorem tableCounts {p s r b t : ℕ} (hp : p.Prime) (hs : 0 < s) (hr : 0 < r) (m : ℕ)
    (Z : Finset (Charts b t)) (depth : Charts b t → Option ℕ) :
    aboveLevel 0 (entries p s r m Z depth) = Z.card*p^min s r ∧
    (entries p s r m Z depth).count (some (max s r-min s r+1)) =
      Z.card*(p^min s r - p^(min s r-1)) := by sorry

theorem gridDeficit {R : ℕ → Type*} [∀ i, CommRing (R i)]
    {π : ∀ i, R (i+1) →+* R i} {p f s r b t : ℕ}
    {I : Type*} [Fintype I] [DecidableEq I]
    {e : ∀ a, R a ≃+ (Fin f → ZMod (p^a))} [NeZero b] [NeZero t]
    (co : DigitCoordinates p f π e) (hp : p.Prime)
    (A : ∀ a, Matrix I I (Symbol2 (ZMod (p^a))))
    (hf : 0 < f) (field : ∀ x : R 1, x ≠ 0 → IsUnit x)
    (hb : Nat.Coprime b p) (ht : Nat.Coprime t p)
    (z : Roots (R 1) b) (w : Roots (R 1) t)
    (comp : ∀ a, mapSymbol (primeDrop p a) (A (a+1)).det = (A a).det)
    (hs : 0 < s) (hr : 0 < r)
    (xs : List (Option ℕ))
    (profile : ∀ a, a = 1 ∨ a = max s r-min s r+1 ∨ a = max s r-min s r+2 →
      globalCount (b*p^s) (t*p^r) (A a) = p^truncMass a xs) :
    let P := gridDet (e 1) (A 1)
    let Z := zeroGrid P z w
    let q := p^min s r
    let v := p^(min s r-1)
    let h := max s r-min s r
    let N := aboveLevel 0 xs
    let J := xs.count (some (h+1))
    Z.card*q ≤ N ∧
    ((∀ u ∈ Z, independentAt p P (z.val u.1) (w.val u.2)) ↔
      N = Z.card*q ∧ J = Z.card*(q-v)) ∧
    (N = Z.card*q →
      J ≤ Z.card*(q-v) ∧ (∀ i ≤ h, aboveLevel i xs = N) ∧
      ∃ c : Charts b t → ℕ, (∀ u ∈ Z,
        pointContact p s r P (z.val u.1) (w.val u.2) (c u) ∧ 1 ≤ c u ∧ c u ≤ p ∧
        (c u = 1 ↔ independentAt p P (z.val u.1) (w.val u.2))) ∧
        J + v * ∑ u ∈ Z, (c u-1) = Z.card*(q-v)) := by sorry

theorem gridEquivalence {R : ℕ → Type*} [∀ i, CommRing (R i)]
    {π : ∀ i, R (i+1) →+* R i} {p f s r b t : ℕ}
    {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {e : ∀ a, R a ≃+ (Fin f → ZMod (p^a))} [NeZero b] [NeZero t]
    (co : DigitCoordinates p f π e) (hp : p.Prime)
    (A : ∀ a, Matrix I I (Symbol2 (ZMod (p^a))))
    (hf : 0 < f) (field : ∀ x : R 1, x ≠ 0 → IsUnit x)
    (hb : Nat.Coprime b p) (ht : Nat.Coprime t p)
    (z : Roots (R 1) b) (w : Roots (R 1) t)
    (comp : ∀ a, mapSymbol (primeDrop p a) (A (a+1)).det = (A a).det)
    (hs : 0 < s) (hr : 0 < r) {xs : List (Option ℕ)}
    (profile : KernelProfile p 1 (Fintype.card I * (b*p^s) * (t*p^r))
      (fun a => globalCount (b*p^s) (t*p^r) (A a)) xs) :
    let P := gridDet (e 1) (A 1)
    let M := (zeroGrid P z w).card
    let k := min s r
    let h := max s r-k
    let reg := ∀ i j, independentAt p P (z.val i) (w.val j)
    let table :=
      ∃ (Z : ∀ a, Roots (R a) b) (W : ∀ a, Roots (R a) t) (depth : Charts b t → Option ℕ),
        Z 1 = z ∧ W 1 = w ∧
        (∀ a i, π a ((Z (a+1)).val i) = (Z a).val i) ∧
        (∀ a i, π a ((W (a+1)).val i) = (W a).val i) ∧
        (∀ u ∈ zeroGrid P z w, ∀ a : ℕ,
          signedValueZero p s r (gridDet (e (a+1)) (A (a+1))) ((Z (a+1)).val u.1) ((W (a+1)).val u.2)
            ↔ a+1 ≤ (depth u).getD (a+1)) ∧
        xs.Perm (entries p s r (Fintype.card I) (zeroGrid P z w) depth)
    let two := aboveLevel 0 xs = M*p^k ∧ xs.count (some (h+1)) = M*(p^k-p^(k-1))
    (reg ↔ table) ∧ (table ↔ two) := by sorry

theorem precisionTwo {R : ℕ → Type*} [∀ i, CommRing (R i)]
    {π : ∀ i, R (i+1) →+* R i} {p f b t : ℕ}
    {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {e : ∀ a, R a ≃+ (Fin f → ZMod (p^a))} [NeZero b] [NeZero t]
    (co : DigitCoordinates p f π e) (hp : p.Prime)
    (A : ∀ a, Matrix I I (Symbol2 (ZMod (p^a))))
    (hf : 0 < f) (field : ∀ x : R 1, x ≠ 0 → IsUnit x)
    (hb : Nat.Coprime b p) (ht : Nat.Coprime t p)
    (z : Roots (R 1) b) (w : Roots (R 1) t)
    (comp : ∀ a, mapSymbol (primeDrop p a) (A (a+1)).det = (A a).det) :
    let P := gridDet (e 1) (A 1)
    let M := (zeroGrid P z w).card
    (∀ i j, independentAt p P (z.val i) (w.val j)) ↔
    globalCount (b*p) (t*p) (A 1) = p^(M*p) ∧
    globalCount (b*p) (t*p) (A 2) = p^(M*(p+1)) := by sorry

theorem integralTest {p b t : ℕ} (hp : p.Prime) [NeZero b] [NeZero t]
    (hb : Nat.Coprime b p) (ht : Nat.Coprime t p) :
    ∃ (S : Tower p) (z : Roots (S.R 1) b) (w : Roots (S.R 1) t),
      (∀ x : S.R 1, x^b = 1 ↔ ∃ i, z.val i = x) ∧
      (∀ y : S.R 1, y^t = 1 ↔ ∃ j, w.val j = y) ∧
      ∀ {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
        (A : Matrix I I (Symbol2 (Integral p))),
        let P := gridDet (S.e 1) (levels A 1)
        let M := (zeroGrid P z w).card
        let reg := ∀ i j, independentAt p P (z.val i) (w.val j)
        (reg ↔ globalCount (b*p) (t*p) (levels A 1) = p^(M*p) ∧
          globalCount (b*p) (t*p) (levels A 2) = p^(M*(p+1))) ∧
        ∀ s r, 0 < s → 0 < r →
          ∃ xs : List (Option ℕ),
            KernelProfile p 1 (Fintype.card I * (b*p^s) * (t*p^r))
              (fun a => globalCount (b*p^s) (t*p^r) (levels A a)) xs ∧
            (∃ u v : (I → Array2 (Integral p) (b*p^s) (t*p^r)) ≃ₗ[Integral p]
                (Fin xs.length → Integral p), ∀ x i,
              v (matrixAct A x) i = ((xs.get i).elim 0 (fun k => (p : Integral p)^k)) * u x i) ∧
            let k := min s r
            let h := max s r-k
            let table :=
              ∃ (Z : ∀ a, Roots (S.R a) b) (W : ∀ a, Roots (S.R a) t) (depth : Charts b t → Option ℕ),
                Z 1 = z ∧ W 1 = w ∧
                (∀ a i, S.π a ((Z (a+1)).val i) = (Z a).val i) ∧
                (∀ a i, S.π a ((W (a+1)).val i) = (W a).val i) ∧
                (∀ u ∈ zeroGrid P z w, ∀ a : ℕ,
                  signedValueZero p s r (gridDet (S.e (a+1)) (levels A (a+1))) ((Z (a+1)).val u.1) ((W (a+1)).val u.2)
                    ↔ a+1 ≤ (depth u).getD (a+1)) ∧
                xs.Perm (entries p s r (Fintype.card I) (zeroGrid P z w) depth)
            let two := aboveLevel 0 xs = M*p^k ∧ xs.count (some (h+1)) = M*(p^k-p^(k-1))
            ((reg ↔ table) ∧ (table ↔ two)) ∧
            let Z := zeroGrid P z w
            let q := p^min s r
            let v := p^(min s r-1)
            let N := aboveLevel 0 xs
            let J := xs.count (some (h+1))
            Z.card*q ≤ N ∧
            ((∀ u ∈ Z, independentAt p P (z.val u.1) (w.val u.2)) ↔
              N = Z.card*q ∧ J = Z.card*(q-v)) ∧
            (N = Z.card*q →
              J ≤ Z.card*(q-v) ∧ (∀ i ≤ h, aboveLevel i xs = N) ∧
              ∃ c : Charts b t → ℕ, (∀ u ∈ Z,
                pointContact p s r P (z.val u.1) (w.val u.2) (c u) ∧ 1 ≤ c u ∧ c u ≤ p ∧
                (c u = 1 ↔ independentAt p P (z.val u.1) (w.val u.2))) ∧
                J + v * ∑ u ∈ Z, (c u-1) = Z.card*(q-v)) := by sorry

theorem maxTwist {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime) (s : ℕ) (U : PowerSeries R) :
    ∃ k e, BestTwist p s U k e := by sorry

theorem twistIndex {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    ∃! ρ : ℕ, p^ρ ≤ e ∧ e < p^(ρ+1) := by sorry

theorem testContact {R : Type*} [CommRing R] [IsLocalRing R]
    {p s e k : ℕ} {U : PowerSeries R} (a : BestTwist p s U k e)
    (hp : p.Prime) (hz : (p:R) = 0) (hs : 0 < s)
    (G : Polynomial (PowerSeries R)) (root : G.IsRoot U)
    (origin : constantCoeff U = 1) (simple : IsUnit (constantCoeff (G.derivative.eval 1))) :
    DeterminantContact p G (min p e) := by sorry

theorem blockProfile {R : ℕ → Type*} [∀ i, CommRing (R i)]
    {π : ∀ i, R (i+1) →+* R i} {p d w : ℕ} {h z : ∀ i, PowerSeries (R i)}
    (r : ∀ i, DigitDrop p i d (π i)) (hp : p.Prime)
    (hd : 0 < d) (field : ∀ x : R 1, x ≠ 0 → IsUnit x)
    (oh : ∀ a, InitialOrder (p:R a) w (h a))
    (coh : ∀ a, PowerSeries.map (π a) (h (a+1)) = h a)
    (coz : ∀ a, PowerSeries.map (π a) (z (a+1)) = z a) :
    ∃ xs, KernelProfile p d w (fun a => blockCount (h a) (z a)) xs := by sorry

theorem tangentProfile {R : ℕ → Type*} [∀ i, CommRing (R i)]
    {π : ∀ i, R (i+1) →+* R i} {p d s : ℕ} {U : ∀ i, PowerSeries (R i)}
    (r : ∀ i, DigitDrop p i d (π i)) (hp : p.Prime)
    (hd : 0 < d) (field : ∀ x : R 1, x ≠ 0 → IsUnit x) (odd : p ≠ 2)
    (co : ∀ a, PowerSeries.map (π a) (U (a+1)) = U a)
    (origin : constantCoeff (U 1) = 1) (rational : coeff 1 (U 1)^p = coeff 1 (U 1))
    (hs : 0 < s) :
    ∃ k e ρ T S, ∃ (M : Option ℕ)
        (V : ℕ → ∀ i, PowerSeries (R i)) (H : ∀ i, PowerSeries (R i)),
      BestTwist p s (U 1) k e ∧ 2 ≤ e ∧ p^ρ ≤ e ∧ e < p^(ρ+1) ∧
      (∀ l i, (1+X)^l * (1 + V l i) = U i) ∧
      (∀ i, iterLift p X (ρ+1) = H i * iterLift p X ρ) ∧
      (∀ l f, BestTwist p s (U 1) l f → f = e ∧ k ≡ l [MOD p^ρ] ∧
        (p^ρ < e → k ≡ l [MOD p^(ρ+1)]) ∧
        (p^ρ = e → e < p^s → coeff e (V l 1) ≠ coeff e (V l 1)^p) ∧
        KernelProfile p d (p^ρ) (fun i => blockCount (iterLift p X ρ) (V l i)) T ∧
        (ρ = 0 → T.Perm [scalarDepth (fun i => constantCoeff (U i)-1)]) ∧
        (constantCoeff (U 2) ≠ 1 → T.Perm (List.replicate (p^ρ) (some 1))) ∧
        ((p-1)*p^ρ ≤ e →
          KernelProfile p d e (fun i => blockCount (iterLift p X (ρ+1)) (V l i)) S ∧
          KernelProfile p d e (fun i => blockCount (V l i) (iterLift p X (ρ+1))) S ∧
          (∀ i, ∃ u : (PowerSeries (R i))ˣ,
            H i ∣ V l i - (u:PowerSeries (R i))*X^(M.getD (i*((p-1)*p^ρ)))) ∧
          (constantCoeff (U 2) ≠ 1 → S = balancedEntries e (M.map (·+p^ρ)) ∧
            ((p-1)*p^ρ < e → M = some ((p-1)*p^ρ))) ∧
          (constantCoeff (U 2) = 1 → e = (p-1)*p^ρ →
            S = exchangeTail e (p^ρ) T ∧
            exchangeTail (p*p^ρ) e S = contactStep (p^ρ) e (p*p^ρ) T))) ∧
      ∀ j ≥ s, KernelProfile p d (p^s)
        (fun i => blockCount (iterLift p X s) ((U i)^(p^j)-1))
        (twistEntries p s j e ρ T S) := by sorry

theorem tangentMatrix {R : ℕ → Type*} [∀ i, CommRing (R i)]
    {π : ∀ i, R (i+1) →+* R i} {p d : ℕ}
    {I : Type*} [Fintype I] [DecidableEq I]
    (r : ∀ i, DigitDrop p i d (π i)) (hp : p.Prime)
    (hd : 0 < d) (field : ∀ x : R 1, x ≠ 0 → IsUnit x) (odd : p ≠ 2)
    (A : ∀ a, Matrix I I (Polynomial (PowerSeries (R a))))
    (comp : ∀ a, (A (a+1)).det.map (PowerSeries.map (π a)) = (A a).det)
    (zero : constantCoeff ((A 1).det.eval 1) = 0)
    (simple : constantCoeff ((A 1).det.derivative.eval 1) ≠ 0)
    (rational : ∃ z : R 1, z = z^p ∧
      coeff 1 ((A 1).det.eval 1) + z*constantCoeff ((A 1).det.derivative.eval 1) = 0) :
    ∃ U : ∀ a, PowerSeries (R a),
      (∀ a, PowerSeries.map (π a) (U (a+1)) = U a) ∧
      (∀ a, (p:R a) ∣ constantCoeff (U a)-1) ∧ (∀ a, (A a).det.IsRoot (U a)) ∧
      ∀ s : ℕ, 0 < s → ∃ k e ρ T S, ∃ (M : Option ℕ)
        (V : ℕ → ∀ i, PowerSeries (R i)) (H : ∀ i, PowerSeries (R i)),
      BestTwist p s (U 1) k e ∧ 2 ≤ e ∧ p^ρ ≤ e ∧ e < p^(ρ+1) ∧
      DeterminantContact p (A 1).det (min p e) ∧
      (∀ l i, (1+X)^l * (1 + V l i) = U i) ∧
      (∀ i, iterLift p X (ρ+1) = H i * iterLift p X ρ) ∧
      (∀ l f, BestTwist p s (U 1) l f → f = e ∧ k ≡ l [MOD p^ρ] ∧
        (p^ρ < e → k ≡ l [MOD p^(ρ+1)]) ∧
        (p^ρ = e → e < p^s → coeff e (V l 1) ≠ coeff e (V l 1)^p) ∧
        KernelProfile p d (p^ρ) (fun i => blockCount (iterLift p X ρ) (V l i)) T ∧
        (ρ = 0 → T.Perm [scalarDepth (fun i => constantCoeff (U i)-1)]) ∧
        (constantCoeff (U 2) ≠ 1 → T.Perm (List.replicate (p^ρ) (some 1))) ∧
        ((p-1)*p^ρ ≤ e →
          KernelProfile p d e (fun i => blockCount (iterLift p X (ρ+1)) (V l i)) S ∧
          KernelProfile p d e (fun i => blockCount (V l i) (iterLift p X (ρ+1))) S ∧
          (∀ i, ∃ u : (PowerSeries (R i))ˣ,
            H i ∣ V l i - (u:PowerSeries (R i))*X^(M.getD (i*((p-1)*p^ρ)))) ∧
          (constantCoeff (U 2) ≠ 1 → S = balancedEntries e (M.map (·+p^ρ)) ∧
            ((p-1)*p^ρ < e → M = some ((p-1)*p^ρ))) ∧
          (constantCoeff (U 2) = 1 → e = (p-1)*p^ρ →
            S = exchangeTail e (p^ρ) T ∧
            exchangeTail (p*p^ρ) e S = contactStep (p^ρ) e (p*p^ρ) T))) ∧
        ∀ j ≥ s, ∀ a, shiftBlockCount (p^s) (p^j) (A (a+1)) =
          p^(d*truncMass (a+1) (twistEntries p s j e ρ T S)) := by sorry

theorem affineDigit {p : ℕ} (S : Tower p) (hp : p.Prime)
    (x y v : S.R 1) (nx : IsUnit x) (inv : y*v = 1)
    (fixed : x = x^p) (res : y = 1+x) :
    ∃ k : ℕ, (k:S.R 1) = x*v ∧ x*v ≠ 0 ∧ x*v ≠ 1 := by sorry

theorem quadraticContact {R : Type*} [CommRing R] [IsDomain R] (x v : R) (k : ℕ)
    (h0 : (1+x)*v = 1) (h1 : (k:R) = x*v) (nz : x*v ≠ 0) (ne : x*v ≠ 1) :
    coeff 2 (contact (branch x v) k) ≠ 0 ∧
    ∀ i < 2, coeff i (contact (branch x v) k) = 0 := by sorry

theorem ternaryDivisor (R : Type*) [CommRing R] :
    contact (branch (1 : R) (-1)) 2 ∣ iterLift 3 X 1 := by sorry

theorem ternaryRoots {p : ℕ} (S : Tower p) (hp : p.Prime)
    {b t : ℕ} [NeZero b] [NeZero t]
    (hb : Nat.Coprime b p) (ht : Nat.Coprime t p)
    (x y : ∀ a, S.R a)
    (cx : ∀ a, S.π a (x (a+1)) = x a) (cy : ∀ a, S.π a (y (a+1)) = y a)
    (hx : ∀ a, x a ^ b = 1) (hy : ∀ a, y a ^ t = 1)
    (fixed : x 1 = x 1 ^ p) (res : y 1 = 1+x 1) (three : p = 3) :
    ∀ a, x a = 1 ∧ y a = -1 := by sorry

theorem ternaryProfile {S : Tower 3} (hp : Nat.Prime 3)
    (h : ∀ a, PowerSeries (S.R a))
    (coh : ∀ a, PowerSeries.map (S.π a) (h (a+1)) = h a)
    (top : coeff 2 (h 1) ≠ 0) (small : ∀ i < 2, coeff i (h 1) = 0)
    (div : ∀ a, h a ∣ iterLift 3 X 1)
    (s j : ℕ) (le : s+1 ≤ j) :
    KernelProfile 3 S.f (3^(s+1))
      (fun i => blockCount (iterLift 3 X (s+1)) (((1+X)^2*(1+h i))^(3^j)-1))
      (shiftEntries (j-(s+1)) (contactIterations 3 1 2 1 [some 1,none,none] s)) := by sorry

theorem affineProfile {p : ℕ} (S : Tower p) (hp : p.Prime)
    (odd : p ≠ 2) (x y v : ∀ a, S.R a)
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
        else contactIterations p 1 2 0 [c] s)) := by sorry

theorem shiftSwap {R : Type*} [CommRing R] {p a : ℕ} [Finite R] (hp : p.Prime) (nil : (p:R)^a = 0) (s r : ℕ) (x y : R) :
    shiftBlockCount (p^s) (p^r) ((normalize x y).mapMatrix (timeSymbol (ducciP R))) =
      shiftBlockCount (p^r) (p^s) ((normalize (-y) (-x)).mapMatrix (timeSymbol (ducciP R))) := by sorry

theorem oddContact {p : ℕ} (S : Tower p) (hp : p.Prime) (odd : p ≠ 2)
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
        else contactIterations p 1 2 0 [c] (min s r)))) := by sorry
end DucciClaims
