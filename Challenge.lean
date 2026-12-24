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

This batch concerns the cumulative counts, the sizes of the test families
and the exact support at modulus 5400 and length 30. A count of test
positions does not certify the value stored at each position.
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
section
variable {m len : ℕ}
def ExactPeriod (x : Word m len) (d : ℕ) : Prop :=
  0 < d ∧ minimalPeriod step x = d
def HasPair (x : Word m len) (h d : ℕ) : Prop :=
  0 < d ∧ IsPeriodicPt step d (step^[h] x) ∧
  (∀ t < h, ∀ e : ℕ, 0 < e → ¬IsPeriodicPt step e (step^[t] x)) ∧
  (∀ e : ℕ, 0 < e → e < d → ¬IsPeriodicPt step e (step^[h] x))
noncomputable def jointCount (m len h d : ℕ) : ℕ := Nat.card {x : Word m len // HasPair x h d}
noncomputable def exactCount (m len d : ℕ) := Nat.card {x : Word m len // ExactPeriod x d}
noncomputable def kernelCount (m len h : ℕ) := Nat.card {x : Word m len // step^[h] x = 0}
end
namespace Grid
noncomputable section
/-- A complete set of b-th roots of unity separated by unit differences. -/
structure Roots (R : Type*) [CommRing R] (b : ℕ) where
  val : Fin b → R
  pow_eq_one : ∀ i, val i ^ b = 1
  separated : ∀ i j, i ≠ j → IsUnit (val i - val j)
/-- Inner polynomial in space, outer polynomial in time. -/
abbrev Symbol2.{u_2} (R : Type u_2) [CommRing R] := Polynomial (Polynomial R)
/-- Pairs of indices of the two root systems. -/
abbrev Charts (b t : ℕ) := Fin b × Fin t
variable {R : Type*} [CommRing R] {b t : ℕ}
/-- Evaluate at the spatial root ζ and time root η. -/
def value (P : Symbol2 R) (ζ η : R) := (P.eval (Polynomial.C η)).eval ζ
/-- Residue zeros on the rectangular root grid. -/
def zeroGrid.{u_4} {S : Type u_4} [CommRing S] (P : Symbol2 S) (z : Roots S b) (w : Roots S t) :
    Finset (Charts b t) := by
  classical
  exact Finset.univ.filter (fun u => value P (z.val u.1) (w.val u.2) = 0)
end
end Grid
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
variable {R : Type*} [CommRing R]
/-- The one by one symbol Y-P(X). -/
def scalarTime (P : Polynomial R) : Symbol2 R := Polynomial.X - Polynomial.C P
end
end Grid
noncomputable section
end
section
variable {R : ℕ → Type*} [∀ a, CommRing (R a)]
noncomputable def scalarDepth (x : ∀ a, R a) : Option ℕ := by
  classical
  exact if h : ∃ n, x (n+1) ≠ 0 then some (Nat.find h) else none
end
namespace OddReturn
noncomputable section
open Grid Polynomial

section Counting
variable {p b t : ℕ}
def symbol (K : Type) [CommRing K] : Symbol2 K := scalarTime (1+Polynomial.X)
def pairs {K : Type} [CommRing K] (z : Roots K b) (w : Roots K t) :=
  zeroGrid (symbol K) z w

end Counting
section Geometry
variable {p b t : ℕ}
variable (S : Tower p)
  (Z : ∀ a, Roots (S.R a) b) (W : ∀ a, Roots (S.R a) t)
  (cz : ∀ a i, S.π a ((Z (a+1)).val i) = (Z a).val i)
  (cw : ∀ a j, S.π a ((W (a+1)).val j) = (W a).val j)

def depth (u : Charts b t) :=
  scalarDepth (fun a => (W a).val u.2 - (1 + (Z a).val u.1))

end Geometry
section Orbits
variable {p b t : ℕ} [NeZero b] [NeZero t] (S : Tower p)
  (hp : p.Prime) (odd : p ≠ 2) (hb : Nat.Coprime b p) (ht : Nat.Coprime t p)
  (Z : ∀ a, Roots (S.R a) b) (W : ∀ a, Roots (S.R a) t)
  (cz : ∀ a i, S.π a ((Z (a+1)).val i) = (Z a).val i)
  (cw : ∀ a j, S.π a ((W (a+1)).val j) = (W a).val j)

def adjacent (u v : ↥(pairs (Z 1) (W 1))) : Prop :=
  (Z 1).val u.val.1 ^ p = (Z 1).val v.val.1 ∧
  (W 1).val u.val.2 ^ p = (W 1).val v.val.2

abbrev orbitRelation := Relation.EqvGen.setoid (adjacent S Z W)
end Orbits
end
end OddReturn
open Finset
/-- The first stationary index for a prime power in Proposition 7.1. -/
noncomputable def primeHeight (p a n : ℕ) : ℕ :=
  if Even n then
    let s := n.factorization p
    if s = 0 then 1 else (1+a*(p-1))*p^(s-1)
  else if p = 2 then a else 0

noncomputable def fullHeight (m n : ℕ) : ℕ :=
  m.primeFactors.sup fun p => primeHeight p (m.factorization p) n

/-- Parameters for one orbit of retained residue roots over one prime.
The base is the order of 1+λ. Infinite depth is encoded by none. -/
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

/-- Number of short layers beyond the prime-to-p period. -/
def cutoff : ℕ :=
  if o.s = 0 then
    if o.p = 2 then if o.cubic then min 1 (o.a-1) else o.a-1
    else o.a - o.depth.getD o.a
  else o.s+o.a-1

def allowed (k : ℕ) : Prop :=
  k = 1 ∨ ∃ j ≤ o.cutoff, k = o.base * o.p^j

end SupportOrbit
noncomputable section
open Grid
namespace OrbitSupport

variable {m n p b t a s r B d : ℕ}

def primePartFree (n p : ℕ) := n / p^n.factorization p

def bound (m n : ℕ) := Nat.factorial (m^n + n*m)

/-- A fixed finite splitting system for a prime. The time roots indexed
by t include the images 1+λ of every retained spatial root. -/
structure Setup (p a n B : ℕ) where
  hp : p.Prime
  ha : 0 < a
  b : ℕ
  s : ℕ
  t : ℕ
  bn : n = b*p^s
  tb : t = primePartFree B p
  [nb : NeZero b]
  [nt : NeZero t]
  hb : Nat.Coprime b p
  ht : Nat.Coprime t p
  S : Tower p
  Z : ∀ i, Roots (S.R i) b
  W : ∀ i, Roots (S.R i) t
  cz : ∀ i j, S.π i ((Z (i+1)).val j) = (Z i).val j
  cw : ∀ i j, S.π i ((W (i+1)).val j) = (W i).val j
  complete : ∀ i, 1 + (Z 1).val i ≠ 0 → (1+(Z 1).val i)^t = 1
  subroots : ∀ k, k ∣ t → Nonempty (Roots (S.R 1) k)

attribute [instance] Setup.nb Setup.nt

namespace Setup

open OddReturn

variable (F : Setup p a n B)

abbrev Pt := ↥(pairs (F.Z 1) (F.W 1))

def X (u : F.Pt) : F.S.R 1 := (F.Z 1).val u.val.1
def Y (u : F.Pt) : F.S.R 1 := (F.W 1).val u.val.2
/-- The equivalence relation generated by simultaneous p-th powers.
The second coordinate is determined by the first, as verified above. -/
abbrev Orbits := Quotient (orbitRelation F.S F.Z F.W)

instance orbitFintype : Fintype F.Orbits := Fintype.ofFinite _

def orbit (u : F.Pt) : F.Orbits := Quotient.mk _ u

end Setup

/-- One splitting system per prime dividing m. -/
abbrev Tables (m n : ℕ) := ∀ q : ↥m.primeFactors,
  Setup q.val (m.factorization q.val) n (bound m n)

namespace Tables

variable (T : Tables m n)

/-- Disjoint union of the genuine Frobenius orbit sets at the different primes. -/
abbrev Index := Σ q : ↥m.primeFactors, (T q).Orbits

end Tables
end OrbitSupport
end
end Ducci

namespace Ducci.Trace
open Function Finset
noncomputable section
def cumulative (m n h d : ℕ) : ℕ :=
  Nat.card {x : Word m n // step^[h+d] x = step^[h] x}

def difference (m n h d : ℕ) :=
  cumulative m n h d - if h = 0 then 0 else cumulative m n (h-1) d

def systems : List (ℕ × ℕ) :=
  (((List.range 21).map (·+1) ++ [25,27,28,30,35,36,45,49,63,72,81,105]).flatMap
    (fun m => (List.range 10).map fun k => (m,k+1))).filter fun u => u.1^u.2 ≤ 80000

def dyadic : List (ℕ × ℕ) :=
  [(1,0),(2,0),(3,0),(4,0),(5,0),(1,1),(2,1),(3,1),(1,2)]

def powers (p : ℕ) :=
  ((List.range 4).flatMap fun s =>
    ([1,2,3,4,6,8].filter (fun b => b*p^s ≤ 54 ∧ b%p ≠ 0)).map fun b =>
      let n := b*p^s
      let H := fun a => if n%2 ≠ 0 then (if p = 2 then a else 0)
        else if s = 0 then 1 else (1+a*(p-1))*p^(s-1)
      (n,([0,1,2] ++ ([1,2,3,4,5,6].flatMap fun a =>
        [H a-1,H a,H a+1])).eraseDups.length))

end
end Ducci.Trace

namespace Ducci.LargeExample
noncomputable section
open Grid OrbitSupport Finset Function
def upper : Finset ℕ := {1,2,3,4,5,6,10,12,15,18,20,24,30,40,54,60,80,90,100,120,150,180,240,270,360,540,600,720,1080,2160,300}
def generators : Finset ℕ := {2,3,4,5,18,24,40,54,80,100,150}
def present : Finset ℕ := {1,2,3,4,5,6,10,12,15,18,20,24,30,36,40,54,60,72,80,90,100,108,120,150,180,200,216,240,270,300,360,400,450,540,600,720,900,1080,1200,1350,1800,2160,2700,3600,5400,10800}
def missing : Finset ℕ := {8,9,16,25,27,45,48,50,75,135,144,225,432,675}

def joinBelow (s : Finset ℕ) (d : ℕ) := (s.filter (· ∣ d)).lcm id
end
end Ducci.LargeExample

namespace DucciClaims
noncomputable section
open Ducci Ducci.Grid Ducci.OrbitSupport Ducci.Trace Ducci.LargeExample Function Finset

section Tracing
variable {m n i h e d : ℕ} [NeZero m] [NeZero n] {x : Word m n}

omit [NeZero m] [NeZero n] in
/-- Verification and scope, a return after the prescribed time. -/
theorem traceCumulativeIff (pair : HasPair x i e) (pos : 0 < d) :
    step^[h+d] x = step^[h] x ↔ i ≤ h ∧ e ∣ d := by sorry

/-- Verification and scope, sum over earlier heights and divisor periods. -/
theorem traceCumulativeEq (m n h d : ℕ) [NeZero m] [NeZero n] (hd : 0 < d) :
    cumulative m n h d = ∑ i ∈ range (h+1), ∑ e ∈ d.divisors, jointCount m n i e := by sorry

/-- Verification and scope, separating a single height. -/
theorem traceLayerEq (m n h d : ℕ) [NeZero m] [NeZero n] (hd : 0 < d) :
    difference m n h d = ∑ e ∈ d.divisors, jointCount m n h e := by sorry

/-- Verification and scope, subtraction of proper divisor counts. -/
theorem traceInversion (m n h d : ℕ) [NeZero m] [NeZero n] (hd : 0 < d) :
    jointCount m n h d = difference m n h d -
      ∑ e ∈ d.divisors.erase d, jointCount m n h e := by sorry

/-- Verification and scope, sizes of the general and dyadic test families. -/
theorem traceSystemsTotal :
    systems.length = 139 ∧ (systems.map (fun u => u.1^u.2)).sum = 949307 ∧
    dyadic.length = 9 ∧ (dyadic.map (fun u => (2^u.1)^(3*2^u.2))).sum = 307848 := by sorry

/-- Verification and scope, numbers of labelled starts from the word spaces. -/
theorem traceStartsTotal :
    (systems.map (fun u => Nat.card (Word u.1 u.2))).sum = 949307 ∧
    (dyadic.map (fun u => Nat.card (Word (2^u.1) (3*2^u.2)))).sum = 307848 := by sorry

/-- Verification and scope, number of power tests and precision pairs. -/
theorem tracePowerTests :
    ((([2,3,5,7,11].flatMap powers).map Prod.snd).sum = 525) ∧ 525*6 = 3150 := by sorry

/-- Verification and scope, divisor counts for coprime factors. -/
theorem traceProductCount {a b : ℕ} (h : a.Coprime b) (ha : a ≠ 0) (hb : b ≠ 0) :
    (a*b).divisors.card = a.divisors.card * b.divisors.card := by sorry

/-- Verification and scope, divisor count of a prime power. -/
theorem tracePowerCount (p k : ℕ) (hp : p.Prime) : (p^k).divisors.card = k+1 := by sorry

/-- Verification and scope, divisor counts for the six direct tables. -/
theorem traceSixSizes :
    (6:ℕ).divisors.card = 4 ∧ (60:ℕ).divisors.card = 12 ∧
    (10368:ℕ).divisors.card = 40 ∧ (10800:ℕ).divisors.card = 60 ∧
    (486:ℕ).divisors.card = 12 ∧ (1193556:ℕ).divisors.card = 48 := by sorry

/-- Verification and scope, combined size of the direct tables. -/
theorem traceDirectCells :
    ((2+2)*(6:ℕ).divisors.card + (3+2)*(60:ℕ).divisors.card +
     (14+2)*(10368:ℕ).divisors.card + (9+2)*(10800:ℕ).divisors.card +
     (27+2)*(486:ℕ).divisors.card + (4+2)*(1193556:ℕ).divisors.card) = 2012 := by sorry

end Tracing

section Field
variable {K : Type} [Field K]

/-- Verification and scope, finding a root outside two smaller root sets. -/
theorem countLargeAway {n a b : ℕ} (z : Roots K n) (ha : 0 < a) (hb : 0 < b) (lt : a+b < n) :
    ∃ x : K, x^n = 1 ∧ x^a ≠ 1 ∧ x^b ≠ 1 := by sorry

/-- Verification and scope, a Frobenius identity for translated roots. -/
theorem countLargeRelation {x : K} {p r : ℕ} (hp : p.Prime) (hz : (p:K) = 0)
    (hx : x^(r+2) = 1) (ne : x ≠ -1) (i : ℕ) (hi : r+1 = p^i) :
    (1+x)^r * x = 1 := by sorry

/-- Verification and scope, relating orders before and after translation. -/
theorem countLargePeriodLink {x y : K} {r : ℕ} (eq : y^r*x = 1) (k : ℕ) :
    y^(r*k) = 1 ↔ x^k = 1 := by sorry

/-- Verification and scope, ruling out a square equal to one. -/
theorem countLargeSquareNe {x : K} (ne : x ≠ -1) (n : x ≠ 1) : x^2 ≠ 1 := by sorry

section Three
variable [CharP K 3]

/-- Verification and scope, order of two in characteristic three. -/
theorem countLargeOrderTwo : orderOf (1+(1:K)) = 2 := by sorry

/-- Verification and scope, possible orders from tenth roots. -/
theorem countLargeThreeUpper {x : K} (hx : x^10 = 1) (ne : x ≠ -1) :
    orderOf (1+x) ∈ ({2,10,20,40,80} : Finset ℕ) := by sorry

/-- Verification and scope, an order of eighty in characteristic three. -/
theorem countLargeThreeEighty (z : Roots K 10) :
    ∃ x : K, x^10 = 1 ∧ x ≠ -1 ∧ orderOf (1+x) = 80 := by sorry

end Three

section Five
variable [CharP K 5]

/-- Verification and scope, order of two in characteristic five. -/
theorem countLargeOrderFour : orderOf (1+(1:K)) = 4 := by sorry

/-- Verification and scope, possible orders from sixth roots. -/
theorem countLargeFiveUpper {x : K} (hx : x^6 = 1) (ne : x ≠ -1) :
    orderOf (1+x) ∈ ({4,6,12,24} : Finset ℕ) := by sorry

/-- Verification and scope, an order of six in characteristic five. -/
theorem countLargeFiveSix (z : Roots K 6) :
    ∃ x : K, x^6 = 1 ∧ x ≠ -1 ∧ orderOf (1+x) = 6 := by sorry

end Five
end Field

/-- Verification and scope, prime factors of 5400. -/
theorem countLargePrimes : (5400:ℕ).primeFactors = {2,3,5} := by sorry

/-- Verification and scope, exact valuation with a prime-free cofactor. -/
theorem countLargeExponent {p r a n : ℕ} (hp : p.Prime) (eq : n = p^a*r)
    (nr : ¬ p ∣ r) (pos : r ≠ 0) : n.factorization p = a := by sorry

/-- Verification and scope, valuations of length thirty. -/
theorem countLargeLength :
    (30:ℕ).factorization 2 = 1 ∧ (30:ℕ).factorization 3 = 1 ∧
      (30:ℕ).factorization 5 = 1 := by sorry

/-- Verification and scope, precisions in modulus 5400. -/
theorem countLargePrecisions :
    (5400:ℕ).factorization 2 = 3 ∧ (5400:ℕ).factorization 3 = 3 ∧
      (5400:ℕ).factorization 5 = 2 := by sorry

/-- Verification and scope, maximum height bound at modulus 5400. -/
theorem countLargeHeight : fullHeight 5400 30 = 9 := by sorry

section OrbitData
open OddReturn
variable {n p a B : ℕ} (F : Setup p a n B)

/-- Verification and scope, coprimality of a translated order. -/
theorem traceBaseCoprime (u : F.Pt) : Nat.Coprime (orderOf (F.Y u)) p := by sorry

/-- Verification and scope, positive finite depths. -/
theorem traceDepthPos (u : F.Pt) (k : ℕ) (eq : depth F.S F.Z F.W u.val = some k) : 0 < k := by sorry

def traceParam (u : F.Pt) : SupportOrbit := by
  classical
  exact {
    p := p
    prime := F.hp
    a := a
    precision := F.ha
    s := F.s
    size := 1
    nonempty := by decide
    base := orderOf (F.Y u)
    primeTo := traceBaseCoprime F u
    depth := if p = 2 then some 1 else depth F.S F.Z F.W u.val
    positive := by
      intro k hk
      split at hk
      · exact (Option.some.inj hk) ▸ Nat.one_pos
      · exact traceDepthPos F u k hk
    binaryDepth := fun e => ite_eq_left e
    cubic := decide (p = 2 ∧ F.X u ^ 2 + F.X u + 1 = 0)
    cubicPrime := fun h => (of_decide_eq_true h).1
    rational := decide (p ≠ 2 ∧ F.X u = F.X u ^ p)
    rationalOdd := fun h => (of_decide_eq_true h).1 }

def traceData (q : F.Orbits) : SupportOrbit :=
  { traceParam F q.out with
    size := Nat.card {u // F.orbit u = q}
    nonempty := Nat.card_pos_iff.mpr ⟨⟨⟨q.out, q.out_eq⟩⟩, inferInstance⟩ }

end OrbitData

def traceRecord {m n : ℕ} (T : Tables m n) (i : T.Index) : SupportOrbit := traceData (T i.1) i.2

def traceOffers {p a B : ℕ} (F : Setup p a 30 B) (d : ℕ) : Prop :=
  ∃ o : F.Orbits, (traceData F o).allowed d

section Orbit
variable {p a B : ℕ} (F : Setup p a 30 B)

/-- Verification and scope, orbit cutoffs at spatial valuation one. -/
theorem countLargeSizes (h : (30:ℕ).factorization p = 1) :
    F.b = 30/p ∧ ∀ o : F.Orbits, (traceData F o).cutoff = a := by sorry

/-- Verification and scope, translated spatial roots and the orbit bases. -/
theorem countLargeBases (k : ℕ) :
    (∃ o : F.Orbits, (traceData F o).base = k) ↔
      ∃ x : F.S.R 1, x^F.b = 1 ∧ x ≠ -1 ∧ orderOf (1+x) = k := by sorry

/-- Verification and scope, local periods obtained by multiplication by a prime power. -/
theorem countLargeOfferMul {k j : ℕ} (h : (30:ℕ).factorization p = 1)
    (base : ∃ x : F.S.R 1, x^F.b = 1 ∧ x ≠ -1 ∧ orderOf (1+x) = k)
    (le : j ≤ a) : traceOffers F (k*p^j) := by sorry

/-- Verification and scope, the three possible binary base orders. -/
theorem countLargeBaseTwo (F : Setup 2 a 30 B) (k : ℕ) :
    (∃ x : F.S.R 1, x^F.b = 1 ∧ x ≠ -1 ∧ orderOf (1+x) = k) ↔
      k ∈ ({3,5,15} : Finset ℕ) := by sorry

end Orbit

section Tables
variable (T : Tables 5400 30)

/-- Verification and scope, upper set for every orbit contribution. -/
theorem countLargeAllowedUpper (i : T.Index) (d : ℕ) (h : (traceRecord T i).allowed d) : d ∈ upper := by sorry

/-- Verification and scope, realization of the eleven generators. -/
theorem countLargeRealizable (k : ℕ) (h : k ∈ generators) :
    ∃ i : T.Index, (traceRecord T i).allowed k := by sorry

end Tables

/-- Verification and scope, the displayed partition of the sixty divisor candidates. -/
theorem countLargePartition : (10800:ℕ).divisors = present ∪ missing := by sorry

/-- Verification and scope, generation of every period by least common multiples. -/
theorem countLargeSeedTest : ∀ d ∈ present, 0 < d ∧ joinBelow generators d = d := by sorry

/-- Verification and scope, exclusion of the fourteen missing divisors. -/
theorem countLargeExcludeTest : ∀ d ∈ missing, ¬ d ∣ joinBelow upper d := by sorry

/-- Verification and scope, divisibility of every local upper bound. -/
theorem countLargeCommonBound : ∀ k ∈ upper, k ∣ 10800 := by sorry

/-- Verification and scope, exact list of periods of words modulo 5400. -/
theorem countLargePeriods (d : ℕ) : (∃ x : Word 5400 30, ExactPeriod x d) ↔ d ∈ present := by sorry

/-- Verification and scope, all positive cells at length thirty. -/
theorem countLargeSupport (h d : ℕ) :
    0 < jointCount 5400 30 h d ↔ h ≤ 9 ∧ d ∈ present := by sorry

/-- Verification and scope, the operator identity after nine steps. -/
theorem countLargePower : (step : Word 5400 30 → Word 5400 30)^[9+10800] = step^[9] := by sorry

/-- Verification and scope, exactly forty-six periods among sixty divisors. -/
theorem countLargeCounts :
    (Nat.divisors 10800).card = 60 ∧
      Nat.card {d : ℕ // d ∣ 10800 ∧ ∃ x : Word 5400 30, ExactPeriod x d} = 46 ∧
      Nat.card {d : ℕ // ∃ x : Word 5400 30, ExactPeriod x d} = 46 := by sorry


/-- Each tuple gives modulus, length, maximum height and common period. -/
abbrev TestSize := ℕ × ℕ × ℕ × ℕ

def tracedCases : List TestSize :=
  [(1,1,0,1), (1,2,0,1), (1,3,0,1), (1,4,0,1), (1,5,0,1),
   (1,6,0,1), (1,7,0,1), (1,8,0,1), (1,9,0,1), (1,10,0,1),
   (2,1,1,1), (2,2,2,1), (2,3,1,3), (2,4,4,1), (2,5,1,15),
   (2,6,2,6), (2,7,1,7), (2,8,8,1), (2,9,1,63), (2,10,2,30),
   (3,1,0,2), (3,2,1,2), (3,3,0,6), (3,4,1,8), (3,5,0,40),
   (3,6,3,6), (3,7,0,182), (3,8,1,8), (3,9,0,18), (3,10,1,80),
   (4,1,2,1), (4,2,3,1), (4,3,2,6), (4,4,6,1), (4,5,2,30),
   (4,6,3,12), (4,7,2,14), (4,8,12,1), (5,1,0,4), (5,2,1,4),
   (5,3,0,12), (5,4,1,4), (5,5,0,20), (5,6,1,24), (5,7,0,868),
   (6,1,1,2), (6,2,2,2), (6,3,1,6), (6,4,4,8), (6,5,1,120),
   (6,6,3,6), (7,1,0,3), (7,2,1,3), (7,3,0,6), (7,4,1,24),
   (7,5,0,240), (8,1,3,1), (8,2,4,1), (8,3,3,6), (8,4,8,1),
   (8,5,3,60), (9,1,0,6), (9,2,1,6), (9,3,0,18), (9,4,1,24),
   (9,5,0,120), (10,1,1,4), (10,2,2,4), (10,3,1,12), (10,4,4,4),
   (11,1,0,10), (11,2,1,10), (11,3,0,30), (11,4,1,40), (12,1,2,2),
   (12,2,3,2), (12,3,2,6), (12,4,6,8), (13,1,0,12), (13,2,1,12),
   (13,3,0,12), (13,4,1,12), (14,1,1,3), (14,2,2,3), (14,3,1,6),
   (14,4,4,24), (15,1,0,4), (15,2,1,4), (15,3,0,12), (15,4,1,8),
   (16,1,4,1), (16,2,5,1), (16,3,4,6), (16,4,10,1), (17,1,0,8),
   (17,2,1,8), (17,3,0,24), (18,1,1,6), (18,2,2,6), (18,3,1,18),
   (19,1,0,18), (19,2,1,18), (19,3,0,18), (20,1,2,4), (20,2,3,4),
   (20,3,2,12), (21,1,0,6), (21,2,1,6), (21,3,0,6), (25,1,0,20),
   (25,2,1,20), (25,3,0,60), (27,1,0,18), (27,2,1,18), (27,3,0,54),
   (28,1,2,3), (28,2,3,3), (28,3,2,6), (30,1,1,4), (30,2,2,4),
   (30,3,1,12), (35,1,0,12), (35,2,1,12), (35,3,0,12), (36,1,2,6),
   (36,2,3,6), (36,3,2,18), (45,1,0,12), (45,2,1,12), (49,1,0,21),
   (49,2,1,21), (63,1,0,6), (63,2,1,6), (72,1,3,6), (72,2,4,6),
   (81,1,0,54), (81,2,1,54), (105,1,0,12), (105,2,1,12)]

/-- The six independent tables, with the bounds used to enumerate cells. -/
def directCases : List TestSize :=
  [(12,3,2,6),
   (8,15,3,60),
   (5184,12,14,10368),
   (5400,30,9,10800),
   (81,18,27,486),
   (20892021712,3,4,1193556)]

/-- The standard basis word at the origin. -/
def pulse (m n : ℕ) : Word m n := fun i => if i = 0 then 1 else 0

def exactLimits (r : TestSize) : Prop :=
  let (m,n,H,L) := r
  0 < m ∧ 0 < n ∧ HasPair (pulse m n) H L ∧
    ∀ x : Word m n, ∀ h d, HasPair x h d → h ≤ H ∧ d ∣ L

/-- The tracing experiment includes periods through 32 as well as divisors. -/
def trialPeriods (L : ℕ) : List ℕ :=
  ((List.range (max L 32)).map (· + 1)).filter (fun j => j ≤ 32 ∨ j ∣ L)

def directSize (r : TestSize) : ℕ := (r.2.2.1+2)*r.2.2.2.divisors.card

/-- Verification and scope, powers of the map from the orbit of one basis word. -/
theorem tracePulseExpansion {m n : ℕ} [NeZero n] (x : Word m n) (k : ℕ) (j : ZMod n) :
    step^[k] x j = ∑ i, x i * step^[k] (pulse m n) (j-i) := by sorry


/-- Verification and scope, exact extremal height and period in all 139 systems. -/
theorem traceAllLimits :
    ∀ r ∈ tracedCases, exactLimits r := by sorry

/-- Verification and scope, the trial periods have no repetitions. -/
theorem traceTrialPeriods {L : ℕ} (h : 0 < L) :
    (trialPeriods L).Nodup ∧
    ∀ d, d ∈ trialPeriods L ↔ 0 < d ∧ (d ≤ 32 ∨ d ∣ L) := by sorry

/-- Verification and scope, the 139 system rows and their distinct period and cell counts. -/
theorem traceCellSchedule :
    tracedCases.map (fun r => (r.1,r.2.1)) = systems ∧
    systems.Nodup ∧ dyadic.Nodup ∧
    (tracedCases.map (fun r => (trialPeriods r.2.2.2).length)).sum = 4477 ∧
    (tracedCases.map (fun r => (r.2.2.1+2) * (trialPeriods r.2.2.2).length)).sum = 15589 := by sorry

/-- Verification and scope, the six parameter sets and the number of cells in each. -/
theorem traceDirectSizes :
    directCases.length = 6 ∧
    directCases.map directSize = [16,60,640,660,348,288] ∧
    (directCases.map directSize).sum = 2012 := by sorry

/-- Verification and scope, the exact common return law of every traced system. -/
theorem traceReturnIff {m n H L : ℕ} (r : (m,n,H,L) ∈ tracedCases) (h d : ℕ) (hd : 0 < d) :
    (step : Word m n → Word m n)^[h+d] = step^[h] ↔ H ≤ h ∧ L ∣ d := by sorry

/-- Verification and scope, return counts for the dyadic cases and every odd multiplier. -/
theorem traceDyadicReturns (a s r u : ℕ) (hu : Odd u) :
    fixedCount (2^a) (3*2^s) (3*2^r*u) =
      2^(if r = 0 then 2*min a (s+1)
         else 2*a + ∑ j ∈ range (min s r), 2^(j+1) * min a (s+r+1-2*(j+1))) := by sorry

/-- Verification and scope, the nine input tables with twelve layers and six odd multipliers. -/
theorem traceDyadicSize :
    dyadic.length * (List.range 12).length * ([1,3,5,7,11,105] : List ℕ).length = 648 ∧
    ∀ u ∈ ([1,3,5,7,11,105] : List ℕ), Odd u := by sorry

/-- Verification and scope, sharp height and period of the operator at modulus 5400. -/
theorem countLargeReturnIff (h d : ℕ) (hd : 0 < d) :
    (step : Word 5400 30 → Word 5400 30)^[h+d] = step^[h] ↔ 9 ≤ h ∧ 10800 ∣ d := by sorry

/-- Verification and scope, the exact number of positive cells among the 660 positions. -/
theorem countLargeCellTotals :
    let cells := range 11 ×ˢ (10800:ℕ).divisors
    cells.card = 660 ∧
    ∃ active : Finset (ℕ × ℕ), active ⊆ cells ∧ active.card = 460 ∧
      ∀ h d, (h,d) ∈ active ↔ 0 < jointCount 5400 30 h d := by sorry

end
end DucciClaims
