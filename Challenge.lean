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

The all-modulus totals and support criteria extend the results described in Section 9.
The numerical test is unconditional. The orbit test explicitly assumes fixed counts
from the local rows. For integral input the extension tower, roots and Smith coordinates
are outputs. The uniform period tests concern rows specified by the finite formula.
Identifying these rows with the general Ducci return system is outside this statement.
-/
@[expose] public section

namespace Ducci
open Function PowerSeries

/-- A word of length n modulo m, with sites labelled cyclically. -/
abbrev Word (m n : ℕ) := ZMod n → ZMod m
/-- Simultaneous addition of each letter and its right neighbour. -/
def step {m n : ℕ} (x : Word m n) : Word m n := fun j => x j + x (j+1)
/-- First periodic iterate h, with least positive return time d there. -/
def HasPair {m n : ℕ} (x : Word m n) (h d : ℕ) : Prop :=
  0 < d ∧ IsPeriodicPt step d (step^[h] x) ∧
  (∀ t < h, ∀ e : ℕ, 0 < e → ¬IsPeriodicPt step e (step^[t] x)) ∧
  (∀ e : ℕ, 0 < e → e < d → ¬IsPeriodicPt step e (step^[h] x))
/-- Number of labelled starts with the specified pair. -/
noncomputable def jointCount (m n h d : ℕ) := Nat.card {x : Word m n // HasPair x h d}
/-- Number of words killed by time h. -/
noncomputable def kernelCount (m n h : ℕ) := Nat.card {x : Word m n // step^[h] x = 0}
/-- Number of fixed points of the d-th iterate. -/
noncomputable def fixedCount (m n d : ℕ) := Nat.card {x : Word m n // IsPeriodicPt step d x}
/-- Least positive period d from time zero. -/
def ExactPeriod {m n : ℕ} (x : Word m n) (d : ℕ) := 0 < d ∧ minimalPeriod step x = d
/-- Number of points of least positive period d. -/
noncomputable def exactCount (m n d : ℕ) := Nat.card {x : Word m n // ExactPeriod x d}
/-- The exponent A in Proposition 7.1, with the h = 0 convention. -/
noncomputable def tailExponent (p a n h : ℕ) :=
  if h = 0 then 0 else if Even n then
    let s := n.factorization p
    a-s + ∑ i ∈ Finset.range (min a s), min h ((1+(a-i)*(p-1))*p^(s-1-i))
  else if p = 2 then min a h else 0
/-- The exponent B at the 2-adic order r of a return time divisible by three. -/
def cubeExponent (a s r : ℕ) :=
  if r = 0 then 2*min a (s+1)
  else 2*a + ∑ j ∈ Finset.range (min s r), 2^(j+1)*min a (s+r+1-2*(j+1))
/-- Power kernel formula for length 3 times a power of two. -/
def tailCount (a s h : ℕ) :=
  if h = 0 then 1 else if s = 0 then 2^min a h else
    2^(a-s + ∑ i ∈ Finset.range (min a s), min h ((1+(a-i))*2^(s-1-i)))
/-- Closed formula for the column of least period d in Theorem 8.2. -/
noncomputable def columnCount (a s d : ℕ) :=
  let r := d.factorization 2
  if d = 1 then 1 else if d = 3*2^r then
    2^cubeExponent a s r - (if r = 0 then 1 else 2^cubeExponent a s (r-1))
  else 0
/-- The height cutoff H in Theorem 8.2. -/
noncomputable def lastHeight (a s : ℕ) := if s = 0 then a else (a+1)*2^(s-1)
/-- The layer cutoff R for periods 3 times a power of two. -/
noncomputable def lastLayer (a s : ℕ) := if s = 0 then min 1 (a-1) else s+a-1

/-- The local stabilization time for modulus p^a. -/
noncomputable def primeHeight (p a n : ℕ) : ℕ :=
  if Even n then
    let s := n.factorization p
    if s = 0 then 1 else (1+a*(p-1))*p^(s-1)
  else if p = 2 then a else 0
/-- Maximum over prime powers, zero for the empty family. -/
noncomputable def fullHeight (m n : ℕ) : ℕ :=
  m.primeFactors.sup fun p => primeHeight p (m.factorization p) n
/-- Prime product B_* for the transient part of the state space. -/
noncomputable def tailMass (m n : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors with Even n ∨ p = 2, p ^ (m.factorization p * p ^ n.factorization p)

/-- Joint probability with the uniform distribution on labelled starts. -/
noncomputable def uniformJoint (m n h d : ℕ) : ℚ := (jointCount m n h d : ℚ) / ↑(m^n)
/-- Coordinatewise Chinese remainder decomposition into two coprime moduli. -/
noncomputable def wordCRT {m n : ℕ} (hc : Nat.Coprime m n) (l : ℕ) :
    Word (m*n) l ≃ Word m l × Word n l :=
  (Equiv.arrowCongr (Equiv.refl (ZMod l)) (ZMod.chineseRemainder hc).toEquiv).trans
    (Equiv.arrowProdEquivProdArrow _ _ _)

/-- Parameters of one orbit in the fixed count formula. The prime is p,
precision a, length valuation s, orbit size size and base order base.
Infinite depth is none. Cubic marks the dyadic exceptional case and
rational marks an odd-prime rational root. -/
structure SupportOrbit where
  p : ℕ
  prime : p.Prime
  a : ℕ
  precision : 0 < a
  s : ℕ
  size : ℕ
  nonempty : 0 < size
  base : ℕ
  primeTo : Nat.Coprime base p
  depth : Option ℕ
  positive : ∀ v, depth = some v → 0 < v
  binaryDepth : p = 2 → depth = some 1
  cubic : Bool
  cubicPrime : cubic = true → p = 2
  rational : Bool
  rationalOdd : rational = true → p ≠ 2
namespace SupportOrbit
variable (o : SupportOrbit)
/-- Maximal extra power of p in the orbit period. -/
def cutoff : ℕ :=
  if o.s = 0 then
    if o.p = 2 then if o.cubic then min 1 (o.a-1) else o.a-1
    else o.a - o.depth.getD o.a
  else o.s+o.a-1
/-- Indicator of the upper row. -/
def delta : ℕ := if o.rational then 1 else 0
/-- Final exponent cut off at a, including exceptional infinite entries at two and three. -/
def terminal (r : ℕ) : ℕ :=
  if (o.cubic = true ∧ 0 < r) ∨
      (o.p = 3 ∧ o.rational = true ∧ 0 < o.s ∧ 0 < r) then o.a
  else min o.a (o.s+r+o.depth.getD o.a)
/-- Lower exponent of row i+1 at time valuation r. -/
def lower (r i : ℕ) : ℕ := min o.a (o.s+r-(2*i+1))
/-- Upper exponent, with the correction at three. -/
def upper (r i : ℕ) : ℕ :=
  if o.p = 3 ∧ o.rational = true ∧ i = 0 then o.a else min o.a (o.s+r-2*i)
/-- Contribution of row i+1 with multiplicities. -/
def row (r i : ℕ) : ℕ := o.p^i * ((o.p-1-o.delta) * o.lower r i + o.delta * o.upper r i)
/-- Truncated sum for one residue root. -/
def mass (r : ℕ) : ℕ := o.terminal r + ∑ i ∈ Finset.range (min o.s r), o.row r i
/-- Fixed-count factor of an orbit at time t. -/
noncomputable def weight (t : ℕ) : ℕ :=
  if o.base ∣ t then o.p ^ (o.size * o.mass (t.factorization o.p)) else 1
end SupportOrbit

/-- Sum of exponents cut off at a, with none representing infinity. -/
def truncMass (a : ℕ) (es : List (Option ℕ)) := (es.map fun e => min a (e.getD a)).sum
/-- Reduction by one digit in the scalar ring. -/
noncomputable def primeDrop (p a : ℕ) : ZMod (p^(a+1)) →+* ZMod (p^a) :=
  ZMod.castHom (show p^a ∣ p^(a+1) from pow_dvd_pow p (Nat.le_succ a)) _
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

/-- Initial order in the residue ring modulo c. -/
def InitialOrder {R : Type*} [CommRing R] (c : R) (w : ℕ) (h : PowerSeries R) : Prop :=
  IsUnit (coeff w h) ∧ ∀ j < w, c ∣ coeff j h
/-- Kernel size of multiplication by z modulo h. -/
noncomputable def blockCount {R : Type*} [CommRing R] (h z : PowerSeries R) :=
  Nat.card {x : SeriesBlock h // blockMap h z*x = 0}
/-- Trace of precision drops and exchanges of smaller order.
The final two indices record the accumulated order and step count. -/
inductive KernelTrace {R : ℕ → Type*} [∀ a, CommRing (R a)]
    (p : ℕ) (π : ∀ a, R (a+1) →+* R a) :
    (a w : ℕ) → PowerSeries (R a) → PowerSeries (R a) → ℕ → ℕ → Prop
  | done {w} {h z : PowerSeries (R 0)} : KernelTrace p π 0 w h z 0 0
  | drop {a w m n} {h z D : PowerSeries (R (a+1))}
      (dvd : h ∣ z-(p:PowerSeries (R (a+1)))*D)
      (tail : KernelTrace p π a w (PowerSeries.map (π a) h) (PowerSeries.map (π a) D) m n) :
      KernelTrace p π (a+1) w h z (w+m) (n+1)
  | swap {a w v m n} {h z T : PowerSeries (R (a+1))}
      (lt : v < w) (dvd : h ∣ z-T) (ord : InitialOrder (p:R (a+1)) v T)
      (tail : KernelTrace p π (a+1) v T h m n) :
      KernelTrace p π (a+1) w h z m (n+1)
/-- Add one to each finite exponent and retain infinite exponents. -/
def raiseEntries (xs : List (Option ℕ)) := xs.map (Option.map Nat.succ)
/-- Two successive list exchanges at a rational tangent. -/
def contactStep (a b q : ℕ) (xs : List (Option ℕ)) :=
  List.replicate (q-b) (some 1) ++ List.replicate (b-a) (some 2) ++ raiseEntries (raiseEntries xs)
/-- One list exchange from rank b to q. -/
def exchangeTail (q b : ℕ) (xs : List (Option ℕ)) :=
  List.replicate (q-b) (some 1) ++ raiseEntries xs

/-- Observation types 00, 10, 01 and 11 in that order. -/
inductive ViewKind
  | common | first | second | total
/-- Orbit sign sets A and B, and orbits reaching depth j+2 at each level j. -/
structure SignedLayers (ι : Type*) where
  A : Finset ι
  B : Finset ι
  live : ℕ → Finset ι
section
variable {ι : Type*} [DecidableEq ι]
open ViewKind
/-- Total weight of a set of orbits. -/
def orbitMass (w : ι → ℕ) (S : Finset ι) := ∑ i ∈ S, w i
/-- The sign sets are live at depth two, all weight-two orbits reach it and the sets decrease. -/
def SignedLayers.valid (x : SignedLayers ι) (w : ι → ℕ) : Prop :=
  x.A ⊆ x.live 0 ∧ x.B ⊆ x.live 0 ∧
    (∀ i, w i = 2 → i ∈ x.live 0) ∧ ∀ j k, j ≤ k → x.live k ⊆ x.live j
/-- Orbits visible at the selected level and observation type. -/
def SignedLayers.visible (x : SignedLayers ι) (j : ℕ) : ViewKind → Finset ι
  | common => (x.A ∩ x.live j) ∩ (x.B ∩ x.live j)
  | first => x.A ∩ x.live j
  | second => x.B ∩ x.live j
  | total => x.live j
/-- Equality of observed weights at the indicated levels and types. -/
def readLayers (w : ι → ℕ) (J : ℕ → Prop) (M : ViewKind → Prop) (x y : SignedLayers ι) : Prop :=
  ∀ k, M k → ∀ j, J j → orbitMass w (x.visible j k) = orbitMass w (y.visible j k)
end
/-- Number of consecutive zero digits starting at the leading digit. -/
def zeroRun {K : Type*} [Field K] [DecidableEq K] : (n : ℕ) → (Fin n → K) → ℕ
  | 0, _ => 0
  | n+1, z => if z 0 = 0 then zeroRun n (Fin.tail z) + 1 else 0
/-- Empty record or a sign with additional zero count k, capped at m for precision m+2. -/
abbrev LiftChoice (S : Type*) (m : ℕ) := Option (S × Fin (m+1))
/-- A digit string realizes the chosen record. The first digit selects a sign by cancellation. -/
def liftEvent {K S : Type*} [Field K] [DecidableEq K] {m : ℕ}
    (f : S → K) (r : LiftChoice S m) (z : Fin (m+1) → K) : Prop :=
  match r with
  | none => ¬∃ s, f s + z 0 = 0
  | some (s,k) => f s + z 0 = 0 ∧ zeroRun m (Fin.tail z) = k.val
/-- Single-orbit factor for field size Q and e signs. -/
def liftMultiplicity.{u_2} {S : Type u_2} {m : ℕ} (Q e : ℕ) (r : LiftChoice S m) : ℕ :=
  match r with
  | none => (Q-e)*Q^m
  | some (_,k) => if k.val = m then 1 else (Q-1)*Q^(m-k.val-1)

end Ducci

namespace DucciClaims
open Ducci Function PowerSeries

/-- At least one signed determinant vanishes. Spatial signs use X = 0 and X = -2. -/
def signedTest {S : Type*} [CommRing S] (p s r : ℕ) (G : Polynomial (PowerSeries S)) : Prop :=
  if p = 2 then
    match s,r with
    | 0,0 => X ∣ G.eval 1
    | 0,_+1 => X ∣ G.eval 1 ∨ X ∣ G.eval (-1)
    | _+1,0 => X ∣ G.eval 1 ∨ X+2 ∣ G.eval 1
    | _+1,_+1 => (X ∣ G.eval 1 ∨ X ∣ G.eval (-1)) ∨
      (X+2 ∣ G.eval 1 ∨ X+2 ∣ G.eval (-1))
  else X ∣ G.eval 1

open Ducci.Grid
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


/-! Proposition 7.1 -/
theorem primeKernel (p a n h : ℕ) [NeZero n] (hp : p.Prime) :
    kernelCount (p^a) n h = p^tailExponent p a n h := by sorry
theorem evenStabilization {p a n b s : ℕ} [NeZero n] (hn : Even n)
    (hp : p.Prime) (len : n = b*p^s) (hb : ¬p ∣ b) (ha : 0 < a) (h : ℕ) :
    let H := if s = 0 then 1 else (1+a*(p-1))*p^(s-1)
    (kernelCount (p^a) n h < kernelCount (p^a) n (h+1) ↔ h < H) ∧
    (H ≤ h → kernelCount (p^a) n h = p^(a*p^s)) := by sorry
theorem oddStabilization {p n : ℕ} [NeZero n] (hn : Odd n) (hp : p.Prime) (a h : ℕ) :
    let H := if p = 2 then a else 0
    (kernelCount (p^a) n h < kernelCount (p^a) n (h+1) ↔ h < H) ∧
    (H ≤ h → kernelCount (p^a) n h = p^H) := by sorry

/-! Propositions 7.1 and 8.1 -/
theorem primeProducts (m n h d : ℕ) [NeZero m] [NeZero n] :
    kernelCount m n h = (∏ p ∈ m.primeFactors, p^tailExponent p (m.factorization p) n h) ∧
    fixedCount m n d = ∏ p ∈ m.primeFactors, fixedCount (p^m.factorization p) n d := by sorry

/-! Proposition 8.1 -/
theorem jointProduct (m n h d : ℕ) [NeZero m] [NeZero n] :
    jointCount m n h d =
      (kernelCount m n h - (if h = 0 then 0 else kernelCount m n (h-1))) * exactCount m n d := by sorry
theorem divisorRecursion (m n d : ℕ) [NeZero m] [NeZero n] (hd : 0 < d) :
    fixedCount m n d = (∑ i ∈ d.divisors, exactCount m n i) ∧
    exactCount m n d = fixedCount m n d - ∑ i ∈ d.divisors.erase d, exactCount m n i := by sorry
theorem cycleCount (m n d : ℕ) [NeZero m] [NeZero n] (_hd : 0 < d) :
    exactCount m n d = d * Nat.card (Set.range
      (fun x : {x : Word m n // ExactPeriod x d} => periodicOrbit step x.val)) := by sorry

/-! Theorem 8.2 -/
theorem dyadicFactors (a s h d : ℕ) (hd : 0 < d) :
    kernelCount (2^a) (3*2^s) h = tailCount a s h ∧
    fixedCount (2^a) (3*2^s) d = (if 3 ∣ d then 2^cubeExponent a s (d.factorization 2) else 1) ∧
    exactCount (2^a) (3*2^s) d = columnCount a s d := by sorry
theorem dyadicCell (a s h d : ℕ) :
    jointCount (2^a) (3*2^s) h d =
      (tailCount a s h - (if h = 0 then 0 else tailCount a s (h-1))) * columnCount a s d := by sorry
theorem dyadicSupport (a s h d : ℕ) (ha : 0 < a) :
    0 < jointCount (2^a) (3*2^s) h d ↔ h ≤ lastHeight a s ∧
      (d = 1 ∨ ∃ r ≤ lastLayer a s, d = 3*2^r) := by sorry
theorem dyadicTotal (a s : ℕ) (ha : 0 < a) :
    (∑ h ∈ Finset.range (lastHeight a s+1),
      (jointCount (2^a) (3*2^s) h 1 +
        ∑ r ∈ Finset.range (lastLayer a s+1), jointCount (2^a) (3*2^s) h (3*2^r))) =
      Nat.card (Word (2^a) (3*2^s)) := by sorry

/-! Proposition 8.1, inversion and totals -/
theorem moebiusInversion :
    ∃! μ : ℕ → ℤ, μ 0 = 0 ∧
      (∀ d : ℕ, 0 < d → ∑ e ∈ d.divisors, μ e = if d = 1 then 1 else 0) ∧
      (∀ (m n d : ℕ) [NeZero m] [NeZero n], 0 < d →
        (exactCount m n d : ℤ) = ∑ e ∈ d.divisors, μ (d/e) * (fixedCount m n e : ℤ)) := by sorry
theorem factorTotals (m n : ℕ) [NeZero m] [NeZero n] :
    (∑ h ∈ Finset.range (fullHeight m n + 1),
      (kernelCount m n h - (if h = 0 then 0 else kernelCount m n (h-1)))) = tailMass m n ∧
    (∑ d ∈ Finset.Icc 1 (m^n), exactCount m n d) = m^n / tailMass m n ∧
    tailMass m n * Nat.card (periodicPts (@step m n)) = m^n := by sorry
theorem jointTotal (m n : ℕ) [NeZero m] [NeZero n] :
    (∑ h ∈ Finset.range (fullHeight m n + 1), ∑ d ∈ Finset.Icc 1 (m^n),
      jointCount m n h d) = m^n := by sorry

/-! Corollary 8.3, numerical criteria -/
theorem heightCriterion (m n h : ℕ) [NeZero m] [NeZero n] :
    (kernelCount m n h < kernelCount m n (h+1) ↔ h < fullHeight m n) ∧
    (fullHeight m n ≤ h → kernelCount m n h = tailMass m n) ∧
    (0 < kernelCount m n h - (if h = 0 then 0 else kernelCount m n (h-1)) ↔ h ≤ fullHeight m n) := by sorry
theorem periodCriterion (m n d : ℕ) [NeZero m] [NeZero n] (hd : 0 < d) :
    (∃ x : Word m n, ExactPeriod x d) ↔
      ∀ q : ℕ, q.Prime → q ∣ d → fixedCount m n (d/q) < fixedCount m n d := by sorry
theorem cellCriterion (m n h d : ℕ) [NeZero m] [NeZero n] :
    0 < jointCount m n h d ↔ h ≤ fullHeight m n ∧ 0 < d ∧
      ∀ q : ℕ, q.Prime → q ∣ d → fixedCount m n (d/q) < fixedCount m n d := by sorry

/-! Proposition 8.1, starts and primes -/
theorem uniquePair (m n : ℕ) [NeZero m] [NeZero n] (x : Word m n) :
    (∃! pair : ℕ × ℕ, HasPair x pair.1 pair.2) ∧
    (∀ h d, HasPair x h d → h ≤ fullHeight m n ∧ d ∈ Finset.Icc 1 (m^n)) := by sorry
theorem jointFromPrimeReturns (μ : ℕ → ℤ) (hz : μ 0 = 0)
    (hs : ∀ d : ℕ, 0 < d → ∑ e ∈ d.divisors, μ e = if d = 1 then 1 else 0)
    (m n h d : ℕ) [NeZero m] [NeZero n] (hd : 0 < d) :
    (jointCount m n h d : ℤ) =
      (↑((∏ p ∈ m.primeFactors, p ^ tailExponent p (m.factorization p) n h) -
        (if h = 0 then 0 else
          ∏ p ∈ m.primeFactors, p ^ tailExponent p (m.factorization p) n (h-1))) : ℤ) *
      ∑ e ∈ d.divisors, μ (d/e) *
        (↑(∏ p ∈ m.primeFactors, fixedCount (p ^ m.factorization p) n e) : ℤ) := by sorry

/-! Proposition 8.1, independence and example -/
theorem uniformIndependence (m n h d : ℕ) [NeZero m] [NeZero n] :
    (∑ e ∈ Finset.Icc 1 (m^n), uniformJoint m n h e) =
      (↑(kernelCount m n h - (if h = 0 then 0 else kernelCount m n (h-1))) : ℚ) / ↑(tailMass m n) ∧
    (∑ i ∈ Finset.range (fullHeight m n + 1), uniformJoint m n i d) =
      (exactCount m n d : ℚ) * ↑(tailMass m n) / ↑(m^n) ∧
    uniformJoint m n h d = (∑ e ∈ Finset.Icc 1 (m^n), uniformJoint m n h e) *
      (∑ i ∈ Finset.range (fullHeight m n + 1), uniformJoint m n i d) := by sorry
theorem coprimePeriods {u v n d e : ℕ} (hc : Nat.Coprime u v) {x : Word (u*v) n}
    (hd : ExactPeriod (wordCRT hc n x).1 d) (he : ExactPeriod (wordCRT hc n x).2 e) :
    ExactPeriod x (Nat.lcm d e) := by sorry
theorem mixedExample :
    exactCount 12 3 6 = 426 ∧ exactCount 3 3 6 = 24 ∧ exactCount 4 3 6 = 12 ∧
    exactCount 3 3 6 * exactCount 4 3 6 = 288 ∧ jointCount 12 3 1 6 = 426 ∧
    ∃ x : Word 12 3, ExactPeriod x 6 ∧
      ExactPeriod (wordCRT (by decide : Nat.Coprime 3 4) 3 x).1 2 ∧
      ExactPeriod (wordCRT (by decide : Nat.Coprime 3 4) 3 x).2 3 := by sorry

/-! Corollary 8.3, from orbit factors to least common multiples -/
theorem orbitGrowth (o : SupportOrbit) (r : ℕ) :
    o.mass r < o.mass (r+1) ↔ r < o.cutoff := by sorry
theorem orbitCriterion {ι : Type*} (s : Finset ι) (O : ι → SupportOrbit)
    (m n h d : ℕ) [NeZero m] [NeZero n] (hd : 0 < d)
    (counts : ∀ t : ℕ, t ∣ d → fixedCount m n t = ∏ i ∈ s, (O i).weight t) :
    0 < jointCount m n h d ↔ h ≤ fullHeight m n ∧
      ∃ f : ι → ℕ, (∀ i ∈ s, f i = 1 ∨ ∃ j ≤ (O i).cutoff, f i = (O i).base * (O i).p^j) ∧
        s.lcm f = d := by sorry

/-! Theorem 1.1, local blocks -/
theorem unitBlock {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]
    (n d : ℕ) (A : Matrix I I (Polynomial (PowerSeries R)))
    (unit : IsUnit (constantCoeff (A.det.eval 1))) : shiftBlockCount n d A = 1 := by sorry
theorem signedLocalKernel {R : ℕ → Type*} [∀ a, CommRing (R a)] {p d : ℕ}
    (hp : p.Prime) (hd : 0 < d) (π : ∀ a, R (a+1) →+* R a)
    (e : ∀ a, R a ≃+ (Fin d → ZMod (p^a)))
    (co : ∀ a x j, e a (π a x) j = primeDrop p a (e (a+1) x j))
    (field : ∀ x : R 1, x ≠ 0 → IsUnit x) {I : Type*} [Fintype I] [DecidableEq I]
    (A : ∀ a, Matrix I I (Polynomial (PowerSeries (R a))))
    (comp : ∀ a, (A (a+1)).det.map (PowerSeries.map (π a)) = (A a).det)
    (zero : constantCoeff ((A 1).det.eval 1) = 0)
    (simple : constantCoeff ((A 1).det.derivative.eval 1) ≠ 0)
    (outside : ∀ z : R 1, z = z^p →
      coeff 1 ((A 1).det.eval 1) + z * constantCoeff ((A 1).det.derivative.eval 1) ≠ 0) :
    ∀ s r, ∃ z : Option ℕ,
      (∀ a : ℕ, signedTest p s r (A (a+1)).det ↔ a+1 ≤ z.getD (a+1)) ∧
      (∀ a, shiftBlockCount (p^s) (p^r) (A (a+1)) =
        p^(d*((∑ i ∈ Finset.range (min s r), (p-1)*p^i*min (a+1) (s+r+1-2*(i+1))) +
          min (a+1) ((z.map fun n => n+(s+r)).getD (a+1))))) := by sorry

/-! Corollary 1.2, time coordinate and recovery -/
theorem timeBijection {V : Type*} (d : ℕ) [NeZero d] (P : V → V) :
    ∃ e : {u : ZMod d → V // ∀ i, u (i+1) = P (u i)} ≃ {v : V // IsPeriodicPt P d v},
      ∀ u, (e u).val = u.val 0 := by sorry
theorem recoverExponents (xs ys : List (Option ℕ))
    (h : ∀ a, truncMass a xs = truncMass a ys) :
    (xs.filter (· != some 0)).Perm (ys.filter (· != some 0)) ∧
    (xs.length = ys.length → xs.Perm ys) := by sorry

/-! Theorem 1.1, the global two-shift action over a split residue grid -/
theorem gridProfile {R : ℕ → Type*} [∀ a, CommRing (R a)] {p f b t : ℕ}
    (hp : p.Prime) (hf : 0 < f) (π : ∀ a, R (a+1) →+* R a)
    (e : ∀ a, R a ≃+ (Fin f → ZMod (p^a)))
    (co : ∀ a x j, e a (π a x) j = primeDrop p a (e (a+1) x j))
    (field : ∀ x : R 1, x ≠ 0 → IsUnit x) [NeZero b] [NeZero t]
    (hb : Nat.Coprime b p) (ht : Nat.Coprime t p)
    (z : Roots (R 1) b) (w : Roots (R 1) t)
    {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (A : ∀ a, Matrix I I (Symbol2 (ZMod (p^a))))
    (comp : ∀ a, mapSymbol (primeDrop p a) (A (a+1)).det = (A a).det)
    (reg : ∀ i j, independentAt p (gridDet (e 1) (A 1)) (z.val i) (w.val j)) :
    ∃ (Z : ∀ a, Roots (R a) b) (W : ∀ a, Roots (R a) t),
      Z 1 = z ∧ W 1 = w ∧
      (∀ a i, π a ((Z (a+1)).val i) = (Z a).val i) ∧
      (∀ a i, π a ((W (a+1)).val i) = (W a).val i) ∧
      ∀ s r, ∃ depth : Charts b t → Option ℕ,
        (∀ u ∈ zeroGrid (gridDet (e 1) (A 1)) z w, ∀ a : ℕ,
          signedValueZero p s r (gridDet (e (a+1)) (A (a+1)))
            ((Z (a+1)).val u.1) ((W (a+1)).val u.2) ↔ a+1 ≤ (depth u).getD (a+1)) ∧
        let xs := entries p s r (Fintype.card I) (zeroGrid (gridDet (e 1) (A 1)) z w) depth
        xs.length = Fintype.card I * (b*p^s) * (t*p^r) ∧
        (∀ a, globalCount (b*p^s) (t*p^r) (A a) = p^truncMass a xs) ∧
        (∀ ys, (∀ a, SmithCoordinates p (a+1) ys
          (matrixAct (n := b*p^s) (d := t*p^r) (A (a+1)))) → xs.Perm ys) := by sorry

/-! Theorem 3.2, finite algorithm and list operations -/
theorem finiteAlgorithm {R : ℕ → Type*} [∀ a, CommRing (R a)] {p d : ℕ}
    (hp : p.Prime) (π : ∀ a, R (a+1) →+* R a) (e : ∀ a, R a ≃+ (Fin d → ZMod (p^a)))
    (co : ∀ a x j, e a (π a x) j = primeDrop p a (e (a+1) x j))
    (field : ∀ x : R 1, x ≠ 0 → IsUnit x) {a w : ℕ} (h z : PowerSeries (R a))
    (ord : InitialOrder (p:R a) w h) :
    (∃ m n, KernelTrace p π a w h z m n) ∧
    (∀ m n, KernelTrace p π a w h z m n →
      blockCount h z = p^(d*m) ∧ n ≤ a+w ∧ m ≤ a*w) := by sorry
theorem contactRecurrence {p d a b q : ℕ} (ab : a ≤ b) (bq : b ≤ q)
    (xs : List (Option ℕ)) (len : xs.length = a) (M N : ℕ → ℕ)
    (profile : ∀ i, N i = p^(d*truncMass i xs))
    (zero : M 0 = 1) (one : M 1 = p^(d*q))
    (recurrence : ∀ i, M (i+2) = p^(d*(q+b))*N i) :
    (contactStep a b q xs).length = q ∧ ∀ i, M i = p^(d*truncMass i (contactStep a b q xs)) := by sorry
theorem contactReverse (a b u v : ℕ) (xs : List (Option ℕ)) :
    exchangeTail v u (contactStep a b u xs) = contactStep b u v (exchangeTail b a xs) := by sorry

/-! Theorem 5.3, divisibility tests for exceptional depths -/
theorem exceptionalDepth {R : Type*} [CommRing R] [IsDomain R] {p : ℕ}
    (hp : 0 < p) (hn : (p:R) ≠ 0) {x y E : R} (hxy : (p:R) ∣ 1+x-y)
    (hf : ∀ j : ℕ, (p:R)^j ∣ 1+x^p-y^p ↔ (p:R)^j ∣ 1+x-y)
    (he : (1+x)^p = 1+x^p + (p:R)*E) (i : ℕ) :
    (p:R)^(i+1) ∣ 1+x-y ↔ (p:R)^i ∣ E := by sorry
theorem depthChain {R : Type*} [CommRing R] [IsDomain R] {p : ℕ}
    (hp : 2 ≤ p) (hn : (p:R) ≠ 0) (x y : ℕ → R)
    (hf : ∀ i j : ℕ, (p:R)^j ∣ y i ↔ (p:R)^j ∣ x i)
    (he : ∀ i : ℕ, y i = (x i)^p + (p:R)*x (i+1)) (i j : ℕ) :
    (p:R)^j ∣ x i ↔ ∀ k < j, (p:R) ∣ x (i+k) := by sorry

/-! Theorem 4.4, observation of orbit records -/
theorem signedObservations {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℕ) (hw : ∀ i, 0 < w i) {J : ℕ → Prop} (base : J 0) (M : ViewKind → Prop) :
    (∀ x y : SignedLayers ι, x.valid w → y.valid w →
      readLayers w J M x y → readLayers w J (fun _ => True) x y) ↔
    IsEmpty ι ∨ M .first ∧ M .second ∧
      (M .total ∨ ((∀ j, J j → j = 0) ∧ ∀ i, w i = 2)) ∧
      (M .common ∨ Function.Injective (orbitMass w)) := by sorry
theorem signedRecovery {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℕ)
    {J : ℕ → Prop} (base : J 0) :
    (∀ x y : SignedLayers ι, x.valid w → y.valid w → readLayers w J (fun _ => True) x y →
      x.A = y.A ∧ x.B = y.B ∧ ∀ j, J j → x.live j = y.live j) ↔ Function.Injective (orbitMass w) := by sorry
theorem oddObservations {ι : Type*} (w : ι → ℕ) (hw : ∀ i, 0 < w i)
    {J : ℕ → Prop} (base : J 0) (M : ViewKind → Prop) :
    (∀ x y : ℕ → Finset ι, (∀ j k, j ≤ k → x k ⊆ x j) → (∀ j k, j ≤ k → y k ⊆ y j) →
      (∀ k, M k → ∀ j, J j → orbitMass w (x j) = orbitMass w (y j)) →
      ∀ j, J j → orbitMass w (x j) = orbitMass w (y j)) ↔ IsEmpty ι ∨ ∃ k, M k := by sorry
theorem oddRecovery {ι : Type*} (w : ι → ℕ) {J : ℕ → Prop} (base : J 0) :
    (∀ x y : ℕ → Finset ι, (∀ j k, j ≤ k → x k ⊆ x j) → (∀ j k, j ≤ k → y k ⊆ y j) →
      (∀ j, J j → orbitMass w (x j) = orbitMass w (y j)) → ∀ j, J j → x j = y j) ↔
    Function.Injective (orbitMass w) := by sorry

/-! Corollary 4.6, joint record frequencies given a digit map -/
theorem liftFrequencies {ι V S : Type*} [Fintype ι] [Fintype S]
    [AddCommGroup V] [Finite V] {K : ι → Type*}
    [∀ i, Field (K i)] [∀ i, DecidableEq (K i)] [∀ i, Fintype (K i)] {m : ℕ}
    (F : V →+ ((i : ι) → K i)) (onto : Function.Surjective F)
    (a : (Fin (m+1) → V) → Fin (m+1) → ((i : ι) → K i))
    (past : ∀ x y j, (∀ k : Fin (m+1), k < j → x k = y k) → a x j = a y j)
    (f : ∀ i, S → K i) (inj : ∀ i, Function.Injective (f i)) (r : ι → LiftChoice S m) :
    Nat.card {x : Fin (m+1) → V //
      ∀ i, liftEvent (f i) (r i) (fun j => F (x j) i + a x j i)} =
      Nat.card F.ker ^ (m+1) * ∏ i, liftMultiplicity (Fintype.card (K i)) (Fintype.card S) (r i) ∧
    Nat.card (Fin (m+1) → V) = Nat.card F.ker ^ (m+1) * ∏ i, Fintype.card (K i) ^ (m+1) := by sorry

/-! Theorem 4.7, digit maps -/
theorem fullWeight {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Finite V]
    {K : ι → Type*} [∀ i, AddCommGroup (K i)] [∀ i, Finite (K i)]
    (p : ℕ) (w : ι → ℕ) (hw : ∀ i, 0 < w i) (size : ∀ i, Nat.card (K i) = p ^ w i)
    (F : V →+ ((i : ι) → K i)) (b : ∀ i, K i)
    (S : V → Finset ι) (hit : ∀ x i, i ∈ S x ↔ F x i = b i) :
    Nat.card {x // orbitMass w (S x) = orbitMass w Finset.univ} *
      p ^ orbitMass w Finset.univ = Nat.card V ↔ Function.Surjective F := by sorry
theorem digitBudget {V W : Type*} [Finite V] [AddCommGroup V] [AddCommGroup W]
    {p t d : ℕ} (hp : 1 < p) (source : Nat.card V = p^t) (target : Nat.card W = p^d)
    (F : V →+ W) (onto : Function.Surjective F) :
    d ≤ t ∧ (d = t → Function.Bijective F) := by sorry
theorem digitIsometry {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Finite V] [Finite W] {n : ℕ} (F : V →+ W) (bij : Function.Bijective F)
    (a : (Fin n → V) → Fin n → W)
    (past : ∀ x y j, (∀ i : Fin n, i < j → x i = y i) → a x j = a y j) :
    let T := fun (x : Fin n → V) j => F (x j) + a x j
    Function.Bijective T ∧ ∀ x y t, (∀ j : Fin n, j.val < t → T x j = T y j) ↔
      (∀ j : Fin n, j.val < t → x j = y j) := by sorry

end DucciClaims

namespace Ducci.Uniform
open Polynomial
noncomputable section
/-- Least common multiple of spatial orders. -/
def spaceOrder {K : Type*} [Field K] (S : Finset K) := S.lcm orderOf
/-- Least common multiple of time orders. -/
def timeOrder {K : Type*} [Field K] (S : Finset K) := S.lcm fun x => orderOf (1+x)
/-- Monic product of distinct linear factors. -/
def simplePoly {K : Type*} [Field K] (S : Finset K) := ∏ x ∈ S, (X - Polynomial.C x)
/-- Joint gcd of the level polynomial and the two order relations. -/
def jointGcd.{u_2} {F : Type u_2} [Field F] [DecidableEq F] (B : F[X]) (n d : ℕ) :=
  EuclideanDomain.gcd (EuclideanDomain.gcd B (X^n - 1)) ((1+X)^d - 1)
/-- Integral binomial correction ((1+X)^p-1-X^p)/p for prime p. -/
def correction (p : ℕ) : ℤ[X] :=
  ∑ i ∈ Finset.range p, Polynomial.C ((p.choose i / p : ℕ) : ℤ) * X ^ i
/-- Coefficient image of the integral correction. -/
def E (K : Type*) [CommRing K] (p : ℕ) : K[X] := (correction p).map (Int.castRingHom K)
/-- Points other than zero and minus one. -/
def validPoints.{u_3} (F : Type u_3) [Field F] [Fintype F] [DecidableEq F] :=
  ((Finset.univ : Finset F).erase 0).erase (-1)
/-- Admissible roots of the correction in the prime field. -/
def rho.{u_3} (F : Type u_3) [Field F] [Fintype F] [DecidableEq F] (p : ℕ) :=
  ((validPoints F).filter fun x => (E F p).eval x = 0).card
/-- Reduction with kernel (p), a separated coefficient ring, a section and its Frobenius lift. -/
structure Unramified (p : ℕ) (K O : Type*) [Field K] [CommRing O] where
  red : O →+* K
  lift : K → O
  section_eq : ∀ x, red (lift x) = x
  kernel : ∀ u, red u = 0 ↔ (p : O) ∣ u
  separated : ∀ u, (∀ j : ℕ, (p : O)^j ∣ u) → u = 0
  σ : O ≃+* O
  frob : ∀ x, σ (lift x) = (lift x)^p
/-- Units and lower rows of the odd-prime return table with M roots and R rational roots. -/
def lowerRows (p n s r M R : ℕ) : Multiset ℕ :=
  Multiset.replicate (n-M*p^(min s r)) 0 +
  (Finset.range (min s r)).val.bind fun i =>
    Multiset.replicate (((p-1)*M-R)*p^i) (s+r+1-2*(i+1)) +
    Multiset.replicate (R*p^i) (s+r+2-2*(i+1))
namespace Unramified
open scoped Classical
variable {K O : Type*} [Field K] [Fintype K] [DecidableEq K] [CommRing O]
  {p : ℕ} (A : Unramified p K O)
/-- Translation error at the section. -/
def delta (x : K) : O := 1 + A.lift x - A.lift (1+x)
/-- Admissible finite errors divisible by the j-th power of p. -/
def level (j : ℕ) : Finset K :=
  (validPoints K).filter fun x => A.delta x ≠ 0 ∧ (p:O)^j ∣ A.delta x
/-- Order of a nonzero error, with unused default zero at vanishing error. -/
def depth (x : K) : ℕ :=
  if h : ∃ i : ℕ, ¬ (p:O)^(i+1) ∣ A.delta x then Nat.find h else 0
/-- Residue points satisfying both prime-to-p order conditions. -/
def basePoints (K : Type*) [Field K] [Fintype K] [DecidableEq K] (p n d : ℕ) :=
  (validPoints K).filter fun x =>
    x^(n / p^(n.factorization p)) = 1 ∧ (1+x)^(d / p^(d.factorization p)) = 1
/-- Finite entries in the formula of Theorem 5.2 for p at least five. -/
def finiteTable (n d : ℕ) : Multiset ℕ :=
  let s := n.factorization p
  let r := d.factorization p
  let S := basePoints K p n d
  let R := (S.filter fun x => x^(p-1) = 1).card
  lowerRows p n s r S.card R +
    ((S.filter fun x => A.delta x ≠ 0).val.map fun x => s+r+A.depth x)
/-- Count of finite entries at least v_p(nd)+j. -/
def U (j n d : ℕ) :=
  ((A.finiteTable n d).filter (fun k => (n*d).factorization p + j ≤ k)).card
/-- Remainder of the correction after substitution of the p^i power. -/
def numerator (O : Type*) [CommRing O] (p i : ℕ) (H : O[X]) :=
  ((E O p).comp (X^(p^i))) %ₘ H
end Unramified
end
end Ducci.Uniform

namespace DucciClaims
open Ducci.Uniform Polynomial
/-! Theorem 5.3 on the explicitly specified finite rows of Theorem 5.2. -/
theorem uniformRows {F K O : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field K] [Fintype K] [DecidableEq K] [CommRing O] [IsDomain O] [CharZero O]
    {p : ℕ} [CharP K p] (hp : p.Prime) (large : 5 ≤ p)
    (ι : F →+* K) (size : Fintype.card F = p)
    (A : Unramified p K O) (splitE : (E K p).roots.card = (E K p).natDegree) :
    ∃ B : ℕ → F[X], (B 2).natDegree = p - 5 - rho F p ∧
      (∃ m, ∀ j ≥ m, B j = 1) ∧ ∀ j, 2 ≤ j →
        let S := A.level j
        let L := spaceOrder S
        let T := timeOrder S
        (B j).map ι = simplePoly S ∧
        (B j).Monic ∧ Squarefree (B j) ∧ B (j+1) ∣ B j ∧ 0 < L ∧ 0 < T ∧
        (∀ n d, 0 < n → 0 < d →
          A.U j n d = (jointGcd (B j) n d).natDegree ∧ A.U j n d ≤ (B j).natDegree ∧
          (A.U j n d = (B j).natDegree ↔ L ∣ n ∧ T ∣ d)) ∧
        A.U j (spaceOrder (A.level 2)) (timeOrder (A.level 2)) = (B j).natDegree ∧
        (∀ k, (∀ n d : ℕ, 0 < n → 0 < d → A.U j (n+k) d = A.U j n d) ↔ L ∣ k) ∧
        (∀ k, (∀ n d : ℕ, 0 < n → 0 < d → A.U j n (d+k) = A.U j n d) ↔ T ∣ k) := by sorry
theorem exceptionalRoots {K O : Type*} [Field K] [Fintype K] [CommRing O]
    [IsDomain O] [CharZero O] {p : ℕ} [CharP K p] (A : Unramified p K O)
    (hp : p.Prime) (large : 5 ≤ p) (x : K) (hx : x ≠ 0) (hy : 1+x ≠ 0) :
    ((p:O)^2 ∣ A.delta x ↔ (E K p).eval x = 0) ∧
    (A.delta x = 0 ↔ x^2+x+1 = 0) := by sorry
theorem nextPolynomial {K O : Type*} [Field K] [Fintype K] [DecidableEq K]
    [CommRing O] [IsDomain O] [CharZero O] {p : ℕ} [CharP K p]
    (A : Unramified p K O) (hp : p.Prime) (i : ℕ) (H : O[X]) (hm : H.Monic)
    (h1 : H ≠ 1) (lifted : H.map A.red = simplePoly (A.level (i+1))) :
    ∃ q : O[X], Unramified.numerator O p i H = Polynomial.C ((p:O)^i) * q ∧
      ∀ b : K[X], b ∣ simplePoly (A.level (i+2)) ↔
        b ∣ simplePoly (A.level (i+1)) ∧ b ∣ q.map A.red := by sorry
end DucciClaims

namespace DucciClaims
open Ducci.Grid
/-! The prime-field test in Theorem 1.1 and Corollary 1.2. -/
variable {p : ℕ} {K : Type*} [Field K] (F : Type*) [Field F] [Fintype F] [Algebra F K]
theorem primePair (hp : p.Prime) (card : Fintype.card F = p) (x y : K) :
    (y ≠ 0 ∧ ∀ c : K, c = c^p → x + c*y ≠ 0) ↔ LinearIndependent F ![x, y] := by sorry
theorem slopeCondition (hp : p.Prime) (card : Fintype.card F = p)
    (P : Symbol2 K) (ζ η : K) :
    independentAt p P ζ η ↔ (value P ζ η = 0 → LinearIndependent F
      ![ζ * (P.eval (Polynomial.C η)).derivative.eval ζ, η * value P.derivative ζ η]) := by sorry
theorem scalarSlope (hp : p.Prime) (card : Fintype.card F = p)
    (P : Polynomial K) (ζ : K) (unit : P.eval ζ ≠ 0) :
    independentAt p (Polynomial.X - Polynomial.C P) ζ (P.eval ζ) ↔
      ζ * P.derivative.eval ζ / P.eval ζ ∉ Set.range (algebraMap F K) := by sorry
end DucciClaims

namespace Ducci
open PowerSeries
/-- Reduction by one digit, including ring sizes and the p-annihilator. -/
def DigitDrop {R S : Type*} [CommRing R] [CommRing S] (p a d : ℕ) (π : R →+* S) : Prop :=
  Function.Surjective π ∧ (∀ z, (p:R)*z = 0 ↔ π z = 0) ∧
  (p:R)^(a+1) = 0 ∧ Nat.card R = (p^(a+1))^d ∧ Nat.card S = (p^a)^d
/-- Rank and kernel sizes prescribed by an exponent list at every precision. -/
def KernelProfile (p d w : ℕ) (N : ℕ → ℕ) (xs : List (Option ℕ)) : Prop :=
  xs.length = w ∧ ∀ a, N a = p^(d*truncMass a xs)
/-- Truncate a series before degree n. -/
noncomputable def seriesPrefix {R : Type*} [CommRing R] (n : ℕ) (z : PowerSeries R) :=
  PowerSeries.mk fun i => if i < n then coeff i z else 0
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
end Ducci

namespace DucciClaims
open PowerSeries Ducci
/-! Theorem 3.2 for compatible power series and the finite truncation algorithm. -/
variable {R : ℕ → Type*} [∀ i, CommRing (R i)] {π : ∀ i, R (i+1) →+* R i}
  {p d e ρ : ℕ} {h : ∀ i, PowerSeries (R i)}
theorem criticalContact (r : ∀ i, DigitDrop p i d (π i)) (hp : p.Prime)
    (hd : 0 < d) (field : ∀ x : R 1, x ≠ 0 → IsUnit x) (odd : p ≠ 2)
    (high : (p-1)*p^ρ ≤ e) (low : e < p^(ρ+1))
    (coh : ∀ a, PowerSeries.map (π a) (h (a+1)) = h a)
    (top : coeff e (h 1) ≠ 0) (small : ∀ i < e, coeff i (h 1) = 0)
    (first : constantCoeff (h 2) ≠ 0) :
    ∃ (M : Option ℕ) (G : ∀ a, PowerSeries (R a)),
      (∀ a, iterLift p X (ρ+1) = G a * iterLift p X ρ) ∧
      (∀ a, ∃ u : (PowerSeries (R a))ˣ,
        G a ∣ h a - (u:PowerSeries (R a))*X^(M.getD (a*((p-1)*p^ρ)))) ∧
      ((p-1)*p^ρ < e → M = some ((p-1)*p^ρ)) ∧
      ∀ n j k : ℕ, ρ+1+n ≤ j → KernelProfile p d (p^(ρ+1+n))
        (fun i => blockCount (iterLift p X (ρ+1+n)) (((1+X)^k*(1+h i))^(p^j)-1))
        (shiftEntries (j-(ρ+1+n)+ρ) (contactIterations p (p^ρ) e 1
          (exchangeTail (p*p^ρ) e (balancedEntries e (M.map (·+p^ρ)))) n)) := by sorry
theorem ordinaryContact (r : ∀ i, DigitDrop p i d (π i)) (hp : p.Prime)
    (hd : 0 < d) (field : ∀ x : R 1, x ≠ 0 → IsUnit x) (odd : p ≠ 2)
    (le : p^ρ ≤ e) (low : e < (p-1)*p^ρ)
    (coh : ∀ a, PowerSeries.map (π a) (h (a+1)) = h a)
    (top : coeff e (h 1) ≠ 0) (small : ∀ i < e, coeff i (h 1) = 0)
    (eq : p^ρ = e → coeff e (h 1) ≠ coeff e (h 1)^p) {xs : List (Option ℕ)}
    (x : KernelProfile p d (p^ρ) (fun i => blockCount (iterLift p X ρ) (h i)) xs)
    (n j k : ℕ) (bound : ρ+n ≤ j) :
    KernelProfile p d (p^(ρ+n))
      (fun i => blockCount (iterLift p X (ρ+n)) (((1+X)^k*(1+h i))^(p^j)-1))
      (shiftEntries (j-(ρ+n)+ρ) (contactIterations p (p^ρ) e 0 xs n)) := by sorry
theorem finitePrefixes {a w : ℕ} (r : ∀ i, DigitDrop p i d (π i)) (hp : p.Prime)
    (field : ∀ x : R 1, x ≠ 0 → IsUnit x) (ha : 0 < a)
    {g : PowerSeries (R a)} (oh : InitialOrder (p:R a) w g) (z : PowerSeries (R a)) :
    ∃ m n, KernelTrace p π a w (seriesPrefix (a*w+1) g) (seriesPrefix (a*w) z) m n ∧
      blockCount g z = p^(d*m) ∧ n ≤ a+w ∧ m ≤ a*w := by sorry
end DucciClaims

namespace Ducci
/-- Counts at periods 1, 3, 6 and 12, followed by their sum. -/
def tableRow (f : ℕ → ℕ) : List ℕ := [f 1, f 3, f 6, f 12, f 1 + f 3 + f 6 + f 12]
/-- Counts at heights zero through three and their marginal totals. -/
def smallTable (N : ℕ → ℕ → ℕ) : List (List ℕ) :=
  [tableRow (N 0), tableRow (N 1), tableRow (N 2), tableRow (N 3),
   tableRow (fun d => N 0 d + N 1 d + N 2 d + N 3 d)]
end Ducci

namespace DucciClaims
open Ducci
theorem tableOne :
    smallTable (jointCount 4 6) =
      [[1,15,48,192,256], [3,45,144,576,768], [4,60,192,768,1024],
       [8,120,384,1536,2048], [16,240,768,3072,4096]] ∧
    (∀ h d, 0 < jointCount 4 6 h d ↔ h ≤ 3 ∧ (d = 1 ∨ d = 3 ∨ d = 6 ∨ d = 12)) := by sorry
theorem tableFactors :
    [kernelCount 4 6 0, kernelCount 4 6 1, kernelCount 4 6 2, kernelCount 4 6 3] = [1,4,8,16] ∧
    [fixedCount 4 6 3, fixedCount 4 6 6, fixedCount 4 6 12] = [16,64,256] ∧
    fixedCount 8 3 6 = 64 ∧ fixedCount 8 6 3 = 16 := by sorry
end DucciClaims

namespace Ducci
/-- Compatible additive coordinates over the prime power residue rings. -/
def DigitCoordinates {R : ℕ → Type*} [∀ a, CommRing (R a)] (p f : ℕ)
    (π : ∀ a, R (a+1) →+* R a) (e : ∀ a, R a ≃+ (Fin f → ZMod (p^a))) : Prop :=
  ∀ a x j, e a (π a x) j = primeDrop p a (e (a+1) x j)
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
end
end Grid
end Ducci

namespace DucciClaims
open Ducci Ducci.Grid
/-! Theorem 1.1 with the extension, roots and diagonal presentations as outputs. -/
theorem matrixSmith {I : Type*} [Fintype I] [DecidableEq I] {p n d : ℕ}
    (hp : p.Prime) [NeZero n] [NeZero d] (A : ∀ a, Matrix I I (Symbol2 (ZMod (p^a))))
    (compatible : ∀ a i j, mapSymbol (primeDrop p a) (A (a+1) i j) = A a i j)
    {xs : List (Option ℕ)}
    (profile : KernelProfile p 1 (Fintype.card I * n * d) (fun a => globalCount n d (A a)) xs) :
    ∀ a, SmithCoordinates p a xs (matrixAct (n := n) (d := d) (A a)) := by sorry
theorem integralSmith {p b t : ℕ} (hp : p.Prime) [NeZero b] [NeZero t]
    (hb : Nat.Coprime b p) (ht : Nat.Coprime t p) :
    ∃ (S : Tower p) (z : Roots (S.R 1) b) (w : Roots (S.R 1) t),
      (∀ x : S.R 1, x^b = 1 ↔ ∃ i, z.val i = x) ∧
      (∀ y : S.R 1, y^t = 1 ↔ ∃ j, w.val j = y) ∧
      ∀ {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
        (A : Matrix I I (Symbol2 (Integral p))),
        let G := fun a => gridDet (S.e a) (levels A a)
        (∀ x y : S.R 1, x^b = 1 → y^t = 1 → independentAt p (G 1) x y) →
        ∃ (Z : ∀ a, Roots (S.R a) b) (W : ∀ a, Roots (S.R a) t),
          Z 1 = z ∧ W 1 = w ∧
          (∀ a i, S.π a ((Z (a+1)).val i) = (Z a).val i) ∧
          (∀ a i, S.π a ((W (a+1)).val i) = (W a).val i) ∧
          ∀ s r, ∃ depth : Charts b t → Option ℕ,
            let zeros := zeroGrid (G 1) z w
            let xs := entries p s r (Fintype.card I) zeros depth
            (∀ u ∈ zeros, ∀ a : ℕ,
              signedValueZero p s r (G (a+1)) ((Z (a+1)).val u.1) ((W (a+1)).val u.2)
                ↔ a+1 ≤ (depth u).getD (a+1)) ∧
            KernelProfile p 1 (Fintype.card I * (b*p^s) * (t*p^r))
              (fun a => globalCount (b*p^s) (t*p^r) (levels A a)) xs ∧
            ∀ a, SmithCoordinates p a xs (matrixAct (n := b*p^s) (d := t*p^r) (levels A a)) := by sorry
end DucciClaims

namespace Ducci.LiftRealization
open Matrix
noncomputable section
/-- Trace of the product with the adjugate, with the varied entry first. -/
def jac {N R : Type*} [Fintype N] [DecidableEq N] [CommRing R] (A : Matrix N N R) : Matrix N N R →+ R where
  toFun B := ∑ i, (B * A.adjugate) i i
  map_zero' := by simp
  map_add' B C := by simp [add_mul,Finset.sum_add_distrib]
/-- Algebraic form of completeness for p-adic coefficient modules. -/
def CompleteDigits (p : ℕ) (W : Type*) [AddCommGroup W] : Prop :=
  ∀ u : ℕ → W, (∀ n, ∃ v, u (n+1) = u n + p^n • v) →
    ∃ w, ∀ n, ∃ v, w = u n + p^n • v
/-- Signed matrices with a common residual differential in the coefficient variables. -/
structure Family (p : ℕ) (S N V W : Type*) {I : Type*} (K R : I → Type*)
    [Fintype N] [DecidableEq N] [AddCommGroup V] [AddCommGroup W]
    [∀ i, Field (K i)] [∀ i, CommRing (R i)] where
  red : ∀ i, R i →+* K i
  kernel : ∀ i z, red i z = 0 ↔ (p : R i) ∣ z
  reduce : W →+ V
  onto : Function.Surjective reduce
  A : ∀ i, S → Matrix N N (R i)
  B : ∀ i, S → W →+ Matrix N N (R i)
  F : V →+ (∀ i, K i)
  linear : ∀ i s w, jac ((red i).mapMatrix (A i s)) ((red i).mapMatrix (B i s w)) = F (reduce w) i
namespace Family
variable {p m : ℕ} {S N V W I : Type*} {K R : I → Type*}
    [Fintype N] [DecidableEq N] [AddCommGroup V] [AddCommGroup W]
    [∀ i, Field (K i)] [∀ i, CommRing (R i)] (f : Family p S N V W K R)
/-- The signed determinant at the chosen coefficient precision. -/
def value (h : ℕ) (w : W) (i : I) (s : S) :=
  (f.A i s + (p^h : ℕ) • f.B i s w).det
/-- The observed record at depth cap m+2. -/
def observed (w : W) (i : I) (r : LiftChoice S m) : Prop :=
  match r with
  | none => ¬∃ s, (p : R i)^2 ∣ f.value 1 w i s
  | some (a,k) =>
    (p : R i)^2 ∣ f.value 1 w i a ∧
    ∀ n ≤ m, (p : R i)^(2+n) ∣ f.value 1 w i a ↔ n ≤ k.val
end Family
/-- Assemble a coefficient from a list of digits. -/
def assemble {n : ℕ} {V W : Type*} [AddCommGroup W] (p : ℕ) (lift : V → W) (x : Fin n → V) : W :=
  ∑ k, p^k.val • lift (x k)
end
end Ducci.LiftRealization

namespace DucciClaims
open Ducci Ducci.LiftRealization
/-- A missing record excludes deep signs. A recorded sign specifies the exact value. -/
def recordSpec (p : ℕ) {S T : Type*} [CommRing T] (r : Option (S × Option ℕ)) (D : S → T) :=
  match r with
  | none => ∀ s, ¬ (p : T)^2 ∣ D s
  | some (a,d) => D a = d.elim 0 (fun n => (p : T)^(2+n)) ∧ ∀ s, s ≠ a → ¬ (p : T)^2 ∣ D s
variable {p m : ℕ} {S N V W I : Type*} {K R : I → Type*}
    [Fintype N] [DecidableEq N] [AddCommGroup V] [AddCommGroup W]
    [∀ i, Field (K i)] [∀ i, CommRing (R i)] (f : Family p S N V W K R) [∀ i, IsDomain (R i)]
theorem realizeRecords [Fintype S] [Nonempty S] [∀ i, Fintype (K i)]
    (nz : ∀ i, (p : R i) ≠ 0) (res : ∀ i, Function.Surjective (f.red i))
    (sur : Function.Surjective f.F) (complete : CompleteDigits p W)
    (sep : ∀ i (z : R i), (∀ n : ℕ, (p : R i)^n ∣ z) → z = 0)
    (d : ∀ i, S → R i) (start : ∀ i s, (f.A i s).det = p*d i s)
    (inj : ∀ i, Function.Injective (fun s => f.red i (d i s)))
    (r : I → Option (S × Option ℕ)) :
    (∃ w, ∀ i, recordSpec p (r i) (f.value 1 w i)) ↔
      ∀ i, r i = none → Fintype.card S < Fintype.card (K i) := by sorry
theorem determinantLaw (nz : ∀ i, (p : R i) ≠ 0) (hz : ∀ v : V, p • v = 0)
    (lift : V → W) (hl : ∀ v, f.reduce (lift v) = v)
    [Fintype I] [Fintype S] [Nonempty S] [Finite V]
    [∀ i, Fintype (K i)] (sur : Function.Surjective f.F)
    (d : ∀ i, S → R i) (start : ∀ i s, (f.A i s).det = p*d i s)
    (inj : ∀ i, Function.Injective (fun s => f.red i (d i s)))
    (r : I → LiftChoice S m) :
    Nat.card {x : Fin (m+1) → V // ∀ i, f.observed (assemble p lift x) i (r i)} =
      Nat.card f.F.ker ^ (m+1) *
        ∏ i, liftMultiplicity (Fintype.card (K i)) (Fintype.card S) (r i) ∧
    Nat.card (Fin (m+1) → V) =
      Nat.card f.F.ker ^ (m+1) * ∏ i, Fintype.card (K i) ^ (m+1) := by sorry
theorem determinantTest (nz : ∀ i, (p : R i) ≠ 0) (hz : ∀ v : V, p • v = 0)
    (lift : V → W) (hl : ∀ v, f.reduce (lift v) = v)
    [Fintype I] [Finite V] [∀ i, Finite (K i)]
    (m : ℕ) (a : I → S) (d : ∀ i, R i) (start : ∀ i, (f.A i (a i)).det = p*d i)
    (w : I → ℕ) (size : ∀ i, Nat.card (K i) = p ^ w i) :
    Nat.card {x : Fin (m+1) → V //
        ∀ i, (p : R i)^2 ∣ f.value 1 (assemble p lift x) i (a i)} *
      p ^ (∑ i, w i) = Nat.card (Fin (m+1) → V) ↔ Function.Surjective f.F := by sorry
theorem dividedBijection (nz : ∀ i, (p : R i) ≠ 0) (bij : Function.Bijective f.F)
    (ker : ∀ z, f.reduce z = 0 → ∃ c, z = p • c)
    (complete : CompleteDigits p W)
    (separated : ∀ z : W, (∀ n : ℕ, ∃ u, z = p^n • u) → z = 0)
    (sep : ∀ i (z : R i), (∀ n : ℕ, (p : R i)^n ∣ z) → z = 0)
    (a : I → S) (start : ∀ i, (p : R i) ∣ (f.A i (a i)).det) :
    ∃ D : W ≃ (∀ i, R i),
      (∀ w i, f.value 1 w i (a i) = p * D w i) ∧
      ∀ n : ℕ, ∀ w v, (∀ i, (p : R i)^n ∣ D w i - D v i) ↔
        ∃ u, w = v + p^n • u := by sorry
theorem minimumCoordinates {E T : Type*} [DecidableEq E] [AddCommGroup T]
    [Fact p.Prime] [Fintype E] [Finite T] {D : ℕ} (F : Matrix N N (E → ZMod p) →+ T)
    (sur : Function.Surjective F) (size : Nat.card T = p^D) :
    ∃ U : Finset (N × N × E), U.card = D ∧ Function.Bijective (fun x : U → ZMod p =>
      F (Matrix.of fun i j e => if h : (i,j,e) ∈ U then x ⟨(i,j,e),h⟩ else 0)) := by sorry
end DucciClaims
