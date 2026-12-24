module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Tests for the Smith table of a matrix acting by two cyclic shifts

The input is a polynomial matrix with coefficients in the inverse limit
of the prime power rings. Both shifts act on the original arrays. In
a Smith list, some 0 is a unit and none denotes a zero diagonal entry.

At positive orders the logarithmic derivatives control the full table.
At boundary orders the test uses only residual corank or one derivative.
The first three targets include linear coordinates over the inverse limit.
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
open PowerSeries
variable {R : Type*} [CommRing R] {b q : ℕ}

/-- Substitute X = ζ(1+x) and Y = ηT, keeping T as a polynomial variable. -/
def normalize (ζ η : R) : Symbol2 R →+* Polynomial (PowerSeries R) :=
  Polynomial.eval₂RingHom
    (Polynomial.C.comp (Polynomial.eval₂RingHom PowerSeries.C (PowerSeries.C ζ * (1+X))))
    (Polynomial.C (PowerSeries.C η) * Polynomial.X)
end
end
end Grid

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
/-- Add n to finite exponents and preserve infinity. -/
def shiftEntries (n : ℕ) (xs : List (Option ℕ)) := xs.map (Option.map fun v => v+n)
/-- Contact read directly from evaluations of the reduced determinant. -/
def DeterminantContact {R : Type*} [CommRing R] (p : ℕ)
    (G : Polynomial (PowerSeries R)) (e : ℕ) :=
  e ≤ p ∧ (∃ a < p, X^e ∣ G.eval ((1+X)^a)) ∧
    ∀ a < p, ∀ j ≤ p, X^j ∣ G.eval ((1+X)^a) → j ≤ e
end Ducci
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

namespace Ducci
noncomputable section

/-- A diagonal entry after reduction to precision a. -/
def diagEntry (p a : ℕ) (e : Option ℕ) : ZMod (p^a) := (p : ZMod (p^a))^(e.getD a)

def LinearSmithCoordinates {V : Type*} [AddCommGroup V] (p a : ℕ)
    [Module (ZMod (p^a)) V] (es : List (Option ℕ)) (T : V → V) : Prop :=
  ∃ u v : V ≃ₗ[ZMod (p^a)] (Fin es.length → ZMod (p^a)),
    ∀ x i, v (T x) i = diagEntry p a (es.get i) * (u x) i

section
variable {V : ℕ → Type*} [∀ a, AddCommGroup (V a)]

def LinearSmithTower (p : ℕ) [∀ a, Module (ZMod (p^a)) (V a)]
    (drop : ∀ a, V (a+1) → V a) (es : List (Option ℕ)) (T : ∀ a, V a → V a) : Prop :=
  ∃ u v : ∀ a, V a ≃ₗ[ZMod (p^a)] (Fin es.length → ZMod (p^a)),
    (∀ a x i, primeDrop p a (u (a+1) x i) = u a (drop a x) i) ∧
    (∀ a x i, primeDrop p a (v (a+1) x i) = v a (drop a x) i) ∧
    ∀ a x i, v a (T a x) i = diagEntry p a (es.get i) * u a x i
end

namespace Grid
section
variable {I : Type*} [Fintype I]

def gridReduce (p : ℕ) (I : Type*) (n d a : ℕ)
    (x : I → Array2 (ZMod (p^(a+1))) n d) : I → Array2 (ZMod (p^a)) n d :=
  fun i t j => primeDrop p a (x i t j)

abbrev GridLinearSmith (p n d : ℕ) (A : ∀ a, Matrix I I (Symbol2 (ZMod (p^a))))
    (es : List (Option ℕ)) :=
  LinearSmithTower (V := fun a => I → Array2 (ZMod (p^a)) n d) p
    (gridReduce p I n d) es (fun a => matrixAct (A a))
end

/-- A zero entry is encoded by `none`, including over the inverse limit. -/
def limitEntry.{u_3} (R : Type u_3) [CommRing R] (p : ℕ) (e : Option ℕ) : R :=
  match e with
  | none => 0
  | some k => p^k

section
variable {K L I : Type*} [CommRing K] [CommRing L] [Fintype I] {q : ℕ}

def residual (A : Matrix I I (Symbol2 K)) (z w : K) : Matrix I I K :=
  Matrix.of (fun i j => value (A i j) z w)

def corank (M : Matrix I I K) := Module.finrank K (LinearMap.ker M.mulVecLin)
end
end Grid
end
end Ducci

namespace DucciClaims
open Ducci Ducci.Grid Ducci.SlopeTest PowerSeries Matrix
noncomputable section

/-- A diagonal form with linear changes of coordinates over the coefficient ring. -/
def linearForm {R : Type*} [CommRing R] {I : Type*} [Fintype I]
    (p n d : ℕ) (A : Matrix I I (Symbol2 R)) (xs : List (Option ℕ)) :=
  ∃ u v : (I → Array2 R n d) ≃ₗ[R] (Fin xs.length → R),
    ∀ x i, v (matrixAct A x) i = limitEntry R p (xs.get i) * u x i

/-- The ring for the full diagonalization is the inverse limit of the scalar rings. -/
def integralForm {p : ℕ} {I : Type*} [Fintype I]
    (n d : ℕ) (A : Matrix I I (Symbol2 (Integral p))) (xs : List (Option ℕ)) :=
  linearForm p n d A xs

/-- The two possible signs of the time coordinate on the time axis. -/
def axisZero {K : Type*} [CommRing K] (p : ℕ) (G : Polynomial (PowerSeries K)) : Prop :=
  if p = 2 then X ∣ G.eval 1 ∨ X ∣ G.eval (-1) else X ∣ G.eval 1

section
variable {R : ℕ → Type*} [∀ a, CommRing (R a)]

/-- First nonzero digit of p times the prescribed family, with infinity allowed. -/
def startDepth (p : ℕ) (b : ∀ a, R a) : Option ℕ := by
  classical
  exact if h : ∃ n, (p:R (n+1))*b (n+1) ≠ 0 then some (Nat.find h) else none

def pairedDepth (b y : ∀ a, R a) : Option ℕ :=
  (startDepth 2 b).bind (fun i => (startDepth 2 y).map (max i))

def timeDepth (p : ℕ) (b : ∀ a, R a) :=
  if p = 2 then pairedDepth b (fun i => 1+b i) else startDepth p b

/-- The scalar kernel in the spatial cyclic quotient for a time branch. -/
def seedCount (p s r : ℕ) (c : ∀ a, PowerSeries (R a)) (b : ∀ a, R a) (a : ℕ) :=
  let u := c a * X + (p : PowerSeries (R a))*PowerSeries.C (b a)
  let h := cycleRel (R a) (p^s)
  Nat.card {x : SeriesBlock h // blockMap h ((1+u)^(p^r)-1)*x = 0}
end

section
variable {p b t : ℕ} {I : Type*} [Fintype I] [DecidableEq I] (S : Tower p)
    (z : Roots (S.R 1) b) (w : Roots (S.R 1) t)
    (A : Matrix I I (Symbol2 (Integral p)))

def scalar (a : ℕ) : ZMod (p^a) →+* S.R a :=
  ZMod.castHom (ringChar.dvd (show ((p^a : ℕ) : S.R a) = 0 by
    have h : (p^a : ℕ) • (1:S.R a) = 0 := by
      apply (S.e a).injective
      rw [map_nsmul,map_zero]
      funext i
      simp only [Pi.smul_apply,nsmul_eq_mul,ZMod.natCast_self,zero_mul,Pi.zero_apply]
    simpa [nsmul_eq_mul] using h)) _

def primeMap : ZMod p →+* S.R 1 :=
  ZMod.castHom (ringChar.dvd (show (p : S.R 1) = 0 by
    have h : ((p^1 : ℕ) : S.R 1) = 0 := by
      rw [← map_natCast (scalar S 1),ZMod.natCast_self,map_zero]
    simpa only [pow_one] using h)) _

def extension (a : ℕ) := (mapSymbol (scalar S a)).mapMatrix (levels A a)
def levelDet (a : ℕ) := mapSymbol (scalar S a) (levels A a).det

/-- Linear independence of the two logarithmic partials over the prime field. -/
def logTest (b t : ℕ) (G : Symbol2 (S.R 1)) :=
  ∀ x y : S.R 1, x^b = 1 → y^t = 1 → value G x y = 0 →
    ∀ u v : ZMod p,
      primeMap S u * (x * (G.eval (Polynomial.C y)).derivative.eval x) +
      primeMap S v * (y * value G.derivative x y) = 0 → u = 0 ∧ v = 0

/-- The table includes compatible lifts and all allowed sign pairs at two. -/
def signedTable (s r : ℕ) (xs : List (Option ℕ)) :=
  ∃ (Z : ∀ a, Roots (S.R a) b) (W : ∀ a, Roots (S.R a) t) (depth : Charts b t → Option ℕ),
    Z 1 = z ∧ W 1 = w ∧
    (∀ a i, S.π a ((Z (a+1)).val i) = (Z a).val i) ∧
    (∀ a i, S.π a ((W (a+1)).val i) = (W a).val i) ∧
    (∀ u ∈ zeroGrid (levelDet S A 1) z w, ∀ a : ℕ,
      signedValueZero p s r (levelDet S A (a+1)) ((Z (a+1)).val u.1) ((W (a+1)).val u.2)
        ↔ a+1 ≤ (depth u).getD (a+1)) ∧
    xs.Perm (entries p s r (Fintype.card I) (zeroGrid (levelDet S A 1) z w) depth)

/-- The three equivalent tests, the unconditional bound, the lower
threshold for positive exponents and the exact contact deficit. -/
def interior (s r : ℕ) (xs : List (Option ℕ)) :=
  let P := levelDet S A 1
  let Z := zeroGrid P z w
  let q := p^min s r
  let v := p^(min s r-1)
  let h := max s r-min s r
  let N := aboveLevel 0 xs
  let J := xs.count (some (h+1))
  let table := signedTable S z w A s r xs
  let test := N = Z.card*q ∧ J = Z.card*(q-v)
  Z.card*q ≤ N ∧
  (logTest S b t P ↔ table) ∧ (table ↔ test) ∧
  (N = Z.card*q →
    J ≤ Z.card*(q-v) ∧
    (∀ a, 0 < a → a ≤ h → some a ∉ xs) ∧
    ∃ e : Charts b t → ℕ, (∀ u ∈ Z,
      pointContact p s r P (z.val u.1) (w.val u.2) (e u) ∧ 1 ≤ e u ∧ e u ≤ p ∧
        (e u = 1 ↔ independentAt p P (z.val u.1) (w.val u.2))) ∧
      Z.card*(q-v)-J = v * ∑ u ∈ Z, (e u-1))

/-- At the origin use corank. On an open axis use its partial derivative. -/
def edgeTest (s r : ℕ) :=
  let P := levelDet S A 1
  ∀ u ∈ zeroGrid P z w,
    let x := z.val u.1
    let y := w.val u.2
    match s,r with
    | 0,0 => corank (residual (extension S A 1) x y) = 1
    | 0,_+1 => value P.derivative x y ≠ 0
    | _+1,_ => (P.eval (Polynomial.C y)).derivative.eval x ≠ 0

end

theorem boundaryEdges {p b t : ℕ} (hp : p.Prime) [NeZero b] [NeZero t]
    (hb : Nat.Coprime b p) (ht : Nat.Coprime t p) :
    ∃ (S : Tower p) (z : Roots (S.R 1) b) (w : Roots (S.R 1) t),
      (∀ x : S.R 1, x^b = 1 ↔ ∃ i, z.val i = x) ∧
      (∀ y : S.R 1, y^t = 1 ↔ ∃ j, w.val j = y) ∧
      ∀ {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
        (A : Matrix I I (Symbol2 (Integral p))) (s r : ℕ), s = 0 ∨ r = 0 →
        ∃ xs : List (Option ℕ),
          GridLinearSmith p (b*p^s) (t*p^r) (levels A) xs ∧
          KernelProfile p 1 (Fintype.card I*(b*p^s)*(t*p^r))
            (fun a => globalCount (b*p^s) (t*p^r) (levels A a)) xs ∧
          integralForm (b*p^s) (t*p^r) A xs ∧
          (edgeTest S z w A s r ↔ signedTable S z w A s r xs) ∧
          (signedTable S z w A s r xs ↔
            aboveLevel 0 xs = (zeroGrid (levelDet S A 1) z w).card) := by sorry

theorem boundaryInterior {p b t : ℕ} (hp : p.Prime) [NeZero b] [NeZero t]
    (hb : Nat.Coprime b p) (ht : Nat.Coprime t p) :
    ∃ (S : Tower p) (z : Roots (S.R 1) b) (w : Roots (S.R 1) t),
      (∀ x : S.R 1, x^b = 1 ↔ ∃ i, z.val i = x) ∧
      (∀ y : S.R 1, y^t = 1 ↔ ∃ j, w.val j = y) ∧
      ∀ {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
        (A : Matrix I I (Symbol2 (Integral p))),
        let P := levelDet S A 1
        let M := (zeroGrid P z w).card
        (logTest S b t P ↔
          globalCount (b*p) (t*p) (levels A 1) = p^(M*p) ∧
          globalCount (b*p) (t*p) (levels A 2) = p^(M*(p+1))) ∧
        ∀ s r, 0 < s → 0 < r → ∃ xs : List (Option ℕ),
          GridLinearSmith p (b*p^s) (t*p^r) (levels A) xs ∧
          KernelProfile p 1 (Fintype.card I*(b*p^s)*(t*p^r))
            (fun a => globalCount (b*p^s) (t*p^r) (levels A a)) xs ∧
          integralForm (b*p^s) (t*p^r) A xs ∧
          interior S z w A s r xs := by sorry

theorem boundaryDiagonal {p : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (hp : p.Prime) (A : Matrix I I (Symbol2 (Integral p))) (n d : ℕ) [NeZero n] [NeZero d] :
    ∃ xs : List (Option ℕ),
      GridLinearSmith p n d (levels A) xs ∧
      KernelProfile p 1 (Fintype.card I*n*d)
        (fun a => globalCount n d (levels A a)) xs ∧
      integralForm n d A xs := by sorry

theorem boundaryEquivalence {p b t : ℕ} [NeZero b] [NeZero t]
    {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (S : Tower p) (hp : p.Prime) (z : Roots (S.R 1) b) (w : Roots (S.R 1) t)
    (A : Matrix I I (Symbol2 (Integral p))) (hb : Nat.Coprime b p) (ht : Nat.Coprime t p)
    {s r : ℕ} {xs : List (Option ℕ)} (edge : s = 0 ∨ r = 0)
    (profile : KernelProfile p 1 (Fintype.card I*(b*p^s)*(t*p^r))
      (fun a => globalCount (b*p^s) (t*p^r) (levels A a)) xs) :
    let regular := edgeTest S z w A s r
    let table := signedTable S z w A s r xs
    let minimal := aboveLevel 0 xs = (zeroGrid (levelDet S A 1) z w).card
    (regular ↔ table) ∧ (table ↔ minimal) := by sorry

theorem boundaryPositive {p b t : ℕ} [NeZero b] [NeZero t]
    {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (S : Tower p) (hp : p.Prime) (z : Roots (S.R 1) b) (w : Roots (S.R 1) t)
    (A : Matrix I I (Symbol2 (Integral p))) (hb : Nat.Coprime b p) (ht : Nat.Coprime t p)
    {s r : ℕ} (hs : 0 < s) (hr : 0 < r) {xs : List (Option ℕ)}
    (prof : KernelProfile p 1 (Fintype.card I*(b*p^s)*(t*p^r))
      (fun a => globalCount (b*p^s) (t*p^r) (levels A a)) xs) :
    interior S z w A s r xs := by sorry

theorem boundaryTwoCounts {p b t : ℕ} [NeZero b] [NeZero t]
    {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (S : Tower p) (hp : p.Prime) (z : Roots (S.R 1) b) (w : Roots (S.R 1) t)
    (A : Matrix I I (Symbol2 (Integral p))) (hb : Nat.Coprime b p) (ht : Nat.Coprime t p) :
    let P := levelDet S A 1
    let M := (zeroGrid P z w).card
    logTest S b t P ↔
      globalCount (b*p) (t*p) (levels A 1) = p^(M*p) ∧
      globalCount (b*p) (t*p) (levels A 2) = p^(M*(p+1)) := by sorry

theorem boundaryCorank {p b t : ℕ} [NeZero b] [NeZero t]
    {I : Type*} [Fintype I] [DecidableEq I]
    (S : Tower p) (hp : p.Prime)
    (z : Roots (S.R 1) b) (w : Roots (S.R 1) t)
    (hb : Nat.Coprime b p) (ht : Nat.Coprime t p)
    (s r : ℕ) (A : Matrix I I (Symbol2 (Integral p))) {N : ℕ}
    (first : globalCount (b*p^s) (t*p^r) (levels A 1) = p^N) :
    let P := levelDet S A 1
    let Z := zeroGrid P z w
    let M := extension S A 1
    let c := fun u : Charts b t => corank (residual M (z.val u.1) (w.val u.2))
    (∑ u ∈ Z, c u) * p^min s r ≤ N ∧
    (N = Z.card*p^min s r → ∀ u ∈ Z, c u = 1) := by sorry

theorem boundaryOrigin {p b t : ℕ} [NeZero b] [NeZero t]
    {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (S : Tower p) (hp : p.Prime) (z : Roots (S.R 1) b) (w : Roots (S.R 1) t)
    (A : Matrix I I (Symbol2 (Integral p))) (hb : Nat.Coprime b p) (ht : Nat.Coprime t p)
    {xs : List (Option ℕ)}
    (profile : KernelProfile p 1 (Fintype.card I*(b*p^0)*(t*p^0))
      (fun a => globalCount (b*p^0) (t*p^0) (levels A a)) xs) :
    let P := levelDet S A 1
    (∀ u ∈ zeroGrid P z w,
      corank (residual (extension S A 1) (z.val u.1) (w.val u.2)) = 1) ↔
      signedTable S z w A 0 0 xs := by sorry

theorem boundaryVertical {p b t : ℕ} [NeZero b] [NeZero t]
    {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (S : Tower p) (hp : p.Prime) (z : Roots (S.R 1) b) (w : Roots (S.R 1) t)
    (A : Matrix I I (Symbol2 (Integral p))) (hb : Nat.Coprime b p) (ht : Nat.Coprime t p)
    (j : ℕ) {xs : List (Option ℕ)}
    (profile : KernelProfile p 1 (Fintype.card I*(b*p^0)*(t*p^(j+1)))
      (fun a => globalCount (b*p^0) (t*p^(j+1)) (levels A a)) xs) :
    let P := levelDet S A 1
    (∀ u ∈ zeroGrid P z w,
      value P.derivative (z.val u.1) (w.val u.2) ≠ 0) ↔
      signedTable S z w A 0 (j+1) xs := by sorry

theorem boundaryHorizontal {p b t : ℕ} [NeZero b] [NeZero t]
    {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (S : Tower p) (hp : p.Prime) (z : Roots (S.R 1) b) (w : Roots (S.R 1) t)
    (A : Matrix I I (Symbol2 (Integral p))) (hb : Nat.Coprime b p) (ht : Nat.Coprime t p)
    (j : ℕ) {xs : List (Option ℕ)}
    (profile : KernelProfile p 1 (Fintype.card I*(b*p^(j+1))*(t*p^0))
      (fun a => globalCount (b*p^(j+1)) (t*p^0) (levels A a)) xs) :
    let P := levelDet S A 1
    (∀ u ∈ zeroGrid P z w,
      (P.eval (Polynomial.C (w.val u.2))).derivative.eval (z.val u.1) ≠ 0) ↔
      signedTable S z w A (j+1) 0 xs := by sorry

theorem boundaryKernel {K I : Type*} [Field K] [Finite K] [Fintype I]
    (M : Matrix I I K) :
    Nat.card {x // M *ᵥ x = 0} = Nat.card K ^ corank M := by sorry

theorem boundaryPositiveCorank {K I : Type*} [Field K] [Finite K] [Fintype I]
    [DecidableEq I] (M : Matrix I I K) (zero : M.det = 0) :
    1 ≤ corank M := by sorry

theorem boundaryBlockCorank {K I : Type*} [Field K] [Finite K] [Fintype I]
    {p : ℕ} [DecidableEq I] (hp : p.Prime) (hz : (p:K) = 0)
    (s r : ℕ) (A : Matrix I I (Symbol2 K)) (z w : K) :
    Nat.card K ^ (corank (residual A z w)*p^min s r) ≤
      shiftBlockCount (p^s) (p^r) ((normalize z w).mapMatrix A) := by sorry

theorem boundarySingular {K I : Type*} [Field K] [Finite K] [Fintype I] [DecidableEq I]
    {p s r : ℕ} (hp : p.Prime) (hz : (p:K) = 0)
    (A : Matrix I I (Symbol2 K)) (z w : K)
    (zero : value A.det z w = 0) (dy : value A.det.derivative z w = 0)
    (sr : s ≤ r) (dx : s = r → (A.det.eval (Polynomial.C w)).derivative.eval z = 0) :
    Nat.card K ^ (if s = r then 2*p^s-1 else 2*p^s) ≤
      shiftBlockCount (p^s) (p^r) ((normalize z w).mapMatrix A) := by sorry

theorem boundaryAtOne {K I : Type*} [CommRing K] [Fintype I] [DecidableEq I]
    {p a : ℕ} (hp : p.Prime) (nil : (p:K)^a = 0)
    (A : Matrix I I (Symbol2 K)) (z w : K) :
    shiftBlockCount 1 1 ((normalize z w).mapMatrix A) =
      Nat.card {x // residual A z w *ᵥ x = 0} := by sorry

theorem boundaryPivot {K I : Type*} [CommRing K] [Fintype I] [DecidableEq I]
    (M : Matrix I I K) (unit : ∃ i j, IsUnit (M.adjugate i j)) :
    Nat.card {x // M *ᵥ x = 0} = Nat.card {x : K // M.det * x = 0} := by sorry

theorem boundaryAxisNecessary {K I : Type*} [CommRing K] [Fintype I] [DecidableEq I]
    [Finite K] [Nontrivial K] {p : ℕ} (hp : p.Prime) (hz : (p:K) = 0)
    (field : ∀ x : K, x ≠ 0 → IsUnit x)
    (A : Matrix I I (Polynomial (PowerSeries K))) (j : ℕ)
    (zero : constantCoeff (A.det.eval 1) = 0)
    (minimal : shiftBlockCount 1 (p^(j+1)) A = Nat.card K) :
    constantCoeff (A.det.derivative.eval 1) ≠ 0 := by sorry

theorem boundaryAxisProfile {R : ℕ → Type*} [∀ a, CommRing (R a)] {π : ∀ a, R (a+1) →+* R a}
    {p d : ℕ} {e : ∀ a, R a ≃+ (Fin d → ZMod (p^a))}
    {I : Type*} [Fintype I] [DecidableEq I]
    (co : DigitCoordinates p d π e) (hp : p.Prime)
    (hd : 0 < d) (field : ∀ x : R 1, x ≠ 0 → IsUnit x)
    (A : ∀ a, Matrix I I (Polynomial (PowerSeries (R a))))
    (comp : ∀ a, (A (a+1)).det.map (PowerSeries.map (π a)) = (A a).det)
    (zero : constantCoeff ((A 1).det.eval 1) = 0)
    (simple : constantCoeff ((A 1).det.derivative.eval 1) ≠ 0) (j : ℕ) :
    ∃ z, (∀ a, axisZero p (A (a+1)).det ↔ a+1 ≤ Option.getD z (a+1)) ∧
      ∀ a, shiftBlockCount 1 (p^(j+1)) (A (a+1)) =
        p^(d*truncMass (a+1) (shiftEntries (j+1) [z])) := by sorry

theorem boundaryContactCount {p : ℕ} {I : Type*} [Fintype I] [DecidableEq I] (S : Tower p) (hp : p.Prime)
    (M : ∀ a, Matrix I I (Symbol2 (S.R a))) (z w : ∀ a, S.R a)
    (cm : ∀ a, (mapSymbol (S.π a)).mapMatrix (M (a+1)) = M a)
    (hz : ∀ a, S.π a (z (a+1)) = z a) (hw : ∀ a, S.π a (w (a+1)) = w a)
    (zero : value (M 1).det (z 1) (w 1) = 0)
    {e : ℕ}
    (simple : simpleY (normalize (z 1) (w 1) (M 1).det))
    (cap : DeterminantContact p (normalize (z 1) (w 1) (M 1).det) e) :
    shiftBlockCount p p ((normalize (z 2) (w 2)).mapMatrix (M 2)) = p^(S.f*(p+e)) := by sorry

theorem boundaryExchange {p : ℕ} {I : Type*} [Fintype I] [DecidableEq I] (S : Tower p) (hp : p.Prime)
    (M : ∀ a, Matrix I I (Symbol2 (S.R a))) (z w : ∀ a, S.R a)
    (cm : ∀ a, (mapSymbol (S.π a)).mapMatrix (M (a+1)) = M a)
    (hz : ∀ a, S.π a (z (a+1)) = z a) (hw : ∀ a, S.π a (w (a+1)) = w a)
    (zero : value (M 1).det (z 1) (w 1) = 0)
    {e f : ℕ}
    (y : simpleY (normalize (z 1) (w 1) (M 1).det))
    (x : simpleY (normalize (w 1) (z 1) (exchange _ (M 1).det)))
    (e₁ : DeterminantContact p (normalize (z 1) (w 1) (M 1).det) e)
    (e₂ : DeterminantContact p (normalize (w 1) (z 1) (exchange _ (M 1).det)) f) : e = f := by sorry

theorem boundaryMass {b t s r : ℕ} (p a m : ℕ) (Z : Finset (Charts b t))
    (depth : Charts b t → Option ℕ) (edge : s = 0 ∨ r = 0) :
    truncMass a (entries p s r m Z depth) =
      ∑ u ∈ Z, truncMass a (shiftEntries (s+r) [depth u]) := by sorry

theorem boundaryChoose {p k : ℕ} (hp : p.Prime) (j : ℕ) (lt : j < p^k) :
    ¬p ∣ (p^k-1).choose j ∧
      (0 < j → ((p^k).choose j).factorization p = k - j.factorization p) := by sorry

theorem boundarySurvivors {p k j : ℕ} (hp : p.Prime) (pos : 0 < j) (lt : j < p^(k+1)) :
    p ∣ (p^(k+1)).choose j ∧
      (¬ p^2 ∣ (p^(k+1)).choose j ↔ p^k ∣ j) := by sorry

theorem boundaryBinary {R : ℕ → Type*} [∀ a, CommRing (R a)] {π : ∀ a, R (a+1) →+* R a}
    {d : ℕ} {b : ∀ a, R a} (drop : ∀ a, DigitDrop 2 a d (π a))
    (hb : ∀ a, π a (b (a+1)) = b a)
    (field : ∀ x : R 1, x ≠ 0 → IsUnit x) (y : ∀ a, R a)
    (hy : ∀ a, π a (y (a+1)) = y a)
    (hunit : ∀ a, IsUnit (b (a+1)-y (a+1))) :
    KernelProfile 2 d 1 (fun a => Nat.card {x : R a // (2*(2*(b a*y a)))*x = 0})
      (shiftEntries 1 [pairedDepth b y]) := by sorry

theorem boundaryStep {R : ℕ → Type*} [∀ a, CommRing (R a)] {π : ∀ a, R (a+1) →+* R a}
    {p d : ℕ} {c : ∀ a, PowerSeries (R a)} {b : ∀ a, R a}
    {i j : ℕ} (drop : ∀ a, DigitDrop p a d (π a))
    (hc : ∀ a, PowerSeries.map (π a) (c (a+1)) = c a)
    (hb : ∀ a, π a (b (a+1)) = b a) (hp : p.Prime)
    (le : i ≤ j) (hj : p = 2 → 0 < j) (a : ℕ) :
    seedCount p i (j+1) c b (a+1) = p^(d*p^i)*seedCount p i j c b a := by sorry

theorem boundaryScalar {R : ℕ → Type*} [∀ a, CommRing (R a)] {π : ∀ a, R (a+1) →+* R a}
    {p d : ℕ} {c : ∀ a, PowerSeries (R a)} {b : ∀ a, R a}
    (drop : ∀ a, DigitDrop p a d (π a)) (hp : p.Prime)
    (field : ∀ x : R 1, x ≠ 0 → IsUnit x)
    (hc : ∀ a, PowerSeries.map (π a) (c (a+1)) = c a)
    (hb : ∀ a, π a (b (a+1)) = b a) (j : ℕ) :
    KernelProfile p d 1 (seedCount p 0 (j+1) c b)
      (shiftEntries (j+1) [timeDepth p b]) := by sorry

theorem boundaryPoint {p s r : ℕ} {I : Type*} [Fintype I] [DecidableEq I] (S : Tower p) (hp : p.Prime)
    (M : ∀ a, Matrix I I (Symbol2 (S.R a))) (z w : ∀ a, S.R a)
    (cm : ∀ a, (mapSymbol (S.π a)).mapMatrix (M (a+1)) = M a)
    (hz : ∀ a, S.π a (z (a+1)) = z a) (hw : ∀ a, S.π a (w (a+1)) = w a)
    (zero : value (M 1).det (z 1) (w 1) = 0)
    (edge : s = 0 ∨ r = 0) :
    let count := fun a => shiftBlockCount (p^s) (p^r)
      ((normalize (z a) (w a)).mapMatrix (M a))
    let good := if s = 0 then
        if r = 0 then corank (residual (M 1) (z 1) (w 1)) = 1
        else w 1 * value (M 1).det.derivative (z 1) (w 1) ≠ 0
      else z 1 * ((M 1).det.eval (Polynomial.C (w 1))).derivative.eval (z 1) ≠ 0
    p^S.f ≤ count 1 ∧ (count 1 = p^S.f → good) ∧
    (good → ∃ d : Option ℕ,
      (∀ a, signedValueZero p s r (M (a+1)).det (z (a+1)) (w (a+1)) ↔
        a+1 ≤ d.getD (a+1)) ∧
      ∀ a, count (a+1) = p^(S.f*truncMass (a+1) (shiftEntries (s+r) [d]))) := by sorry

theorem boundaryAllOrders {p b t : ℕ} (hp : p.Prime) [NeZero b] [NeZero t]
    (hb : Nat.Coprime b p) (ht : Nat.Coprime t p) :
    ∃ (S : Tower p) (z : Roots (S.R 1) b) (w : Roots (S.R 1) t),
      (∀ x : S.R 1, x^b = 1 ↔ ∃ i, z.val i = x) ∧
      (∀ y : S.R 1, y^t = 1 ↔ ∃ j, w.val j = y) ∧
      ∀ {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
        (A : Matrix I I (Symbol2 (Integral p))),
        let P := levelDet S A 1
        let M := (zeroGrid P z w).card
        (logTest S b t P ↔
          globalCount (b*p) (t*p) (levels A 1) = p^(M*p) ∧
          globalCount (b*p) (t*p) (levels A 2) = p^(M*(p+1))) ∧
        ∀ s r, ∃ xs : List (Option ℕ),
          GridLinearSmith p (b*p^s) (t*p^r) (levels A) xs ∧
          KernelProfile p 1 (Fintype.card I*(b*p^s)*(t*p^r))
            (fun a => globalCount (b*p^s) (t*p^r) (levels A a)) xs ∧
          integralForm (b*p^s) (t*p^r) A xs ∧
          (let Z := zeroGrid P z w
           let c := fun u : Charts b t =>
             corank (residual (extension S A 1) (z.val u.1) (w.val u.2))
           (∑ u ∈ Z, c u) * p^min s r ≤ aboveLevel 0 xs ∧
             (aboveLevel 0 xs = M*p^min s r → ∀ u ∈ Z, c u = 1)) ∧
          (s = 0 ∨ r = 0 →
            (edgeTest S z w A s r ↔ signedTable S z w A s r xs) ∧
            (signedTable S z w A s r xs ↔ aboveLevel 0 xs = M)) ∧
          (0 < s → 0 < r → interior S z w A s r xs) := by sorry

end
end DucciClaims
