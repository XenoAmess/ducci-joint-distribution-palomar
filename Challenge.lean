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

Corollary 8.3 describes the periods of labelled words by choosing one
value per Frobenius orbit. The example has length fifteen and modulus
eight. The exponent `none` records an infinite valuation.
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
end BinaryReturn
end
def raiseEntries (xs : List (Option ℕ)) := xs.map (Option.map Nat.succ)

def towerList (p k : ℕ) (e : Option ℕ) : List (Option ℕ) :=
  (List.range k).flatMap (fun j =>
    List.replicate ((p-1)*p^(k-(j+1))) (some (2*j+1))) ++ [e.map (fun v => v+2*k)]

def shiftEntries (n : ℕ) (xs : List (Option ℕ)) := xs.map (Option.map fun v => v+n)

def contactStep (a b q : ℕ) (xs : List (Option ℕ)) :=
  List.replicate (q-b) (some 1) ++ List.replicate (b-a) (some 2) ++
    raiseEntries (raiseEntries xs)
def contactIterations (p A B j : ℕ) (xs : List (Option ℕ)) : ℕ → List (Option ℕ)
  | 0 => xs
  | n+1 => contactStep (A*p^(j+n)) (B*p^(j+n)) (A*p^(j+n+1))
      (contactIterations p A B j xs n)

def localEntries (p s r : ℕ) (z : Option ℕ) :=
  List.replicate (p^s - p^min s r) (some 0) ++
    shiftEntries (max s r-min s r) (towerList p (min s r) z)
section
variable {R : ℕ → Type*} [∀ a, CommRing (R a)]
noncomputable def scalarDepth (x : ∀ a, R a) : Option ℕ := by
  classical
  exact if h : ∃ n, x (n+1) ≠ 0 then some (Nat.find h) else none
end
namespace OddReturn
noncomputable section
open Grid Polynomial

abbrev Exponents := List (Option ℕ)

def localRat (p s r : ℕ) (c : Option ℕ) : Exponents :=
  shiftEntries (max s r-min s r)
    (if p=3 ∧ 0<min s r then contactIterations p 1 2 1 [some 1,none,none] (min s r-1)
      else contactIterations p 1 2 0 [c] (min s r))

def mass (p s r a : ℕ) (c : Option ℕ) (rational : Prop) : ℕ := by
  classical
  exact if rational then truncMass a (localRat p s r c)
    else truncMass a (localEntries p s r c)

def weight (p total a h k : ℕ) :=
  ∑ i ∈ Finset.range k, p^i * min a (total+h-2*(i+1))

def term (total a : ℕ) (c : Option ℕ) := min a ((c.map fun v => v+total).getD a)

section Counting
variable {p b t : ℕ}
def symbol (K : Type) [CommRing K] : Symbol2 K := scalarTime (1+Polynomial.X)
def pairs {K : Type} [CommRing K] (z : Roots K b) (w : Roots K t) :=
  zeroGrid (symbol K) z w

end Counting
section Third
variable {b t : ℕ} [NeZero b] [NeZero t]

theorem root_ne {K : Type} [CommRing K] [Nontrivial K] (z : Roots K b) (i : Fin b) :
    z.val i ≠ 0 := by
  intro h
  have e := z.pow_eq_one i
  rw [h,zero_pow (NeZero.ne b)] at e
  exact zero_ne_one e
end Third
section Geometry
variable {p b t : ℕ}
variable (S : Tower p)
  (Z : ∀ a, Roots (S.R a) b) (W : ∀ a, Roots (S.R a) t)
  (cz : ∀ a i, S.π a ((Z (a+1)).val i) = (Z a).val i)
  (cw : ∀ a j, S.π a ((W (a+1)).val j) = (W a).val j)

def depth (u : Charts b t) :=
  scalarDepth (fun a => (W a).val u.2 - (1 + (Z a).val u.1))

end Geometry

section Assembly
variable {p b t : ℕ} [NeZero b] [NeZero t] (S : Tower p)
  (hp : p.Prime) (odd : p ≠ 2) (hb : Nat.Coprime b p) (ht : Nat.Coprime t p)
  (Z : ∀ a, Roots (S.R a) b) (W : ∀ a, Roots (S.R a) t)
  (cz : ∀ a i, S.π a ((Z (a+1)).val i) = (Z a).val i)
  (cw : ∀ a j, S.π a ((W (a+1)).val j) = (W a).val j)

def rational (u : Charts b t) := (Z 1).val u.1 = (Z 1).val u.1 ^ p

def localMass (s r a : ℕ) (u : Charts b t) :=
  mass p s r a (depth S Z W u) (rational S Z u)

end Assembly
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

def delta : ℕ := if o.rational then 1 else 0

/-- The terminal row. At two, cubic roots give infinity at positive r.
At three, the rational root replaces the terminal and the first upper
entry by two infinities whenever both indices are positive. -/
def terminal (r : ℕ) : ℕ :=
  if (o.cubic = true ∧ 0 < r) ∨
      (o.p = 3 ∧ o.rational = true ∧ 0 < o.s ∧ 0 < r) then o.a
  else min o.a (o.s + r + o.depth.getD o.a)

def lower (r i : ℕ) : ℕ := min o.a (o.s+r-(2*i+1))

def upper (r i : ℕ) : ℕ :=
  if o.p = 3 ∧ o.rational = true ∧ i = 0 then o.a
  else min o.a (o.s+r-2*i)

/-- Row with index j = i+1, truncated at precision a. -/
def row (r i : ℕ) : ℕ :=
  o.p^i * ((o.p-1-o.delta) * o.lower r i + o.delta * o.upper r i)

def mass (r : ℕ) : ℕ :=
  o.terminal r + ∑ i ∈ range (min o.s r), o.row r i

noncomputable def weight (t : ℕ) : ℕ :=
  if o.base ∣ t then o.p ^ (o.size * o.mass (t.factorization o.p)) else 1

/-- Greatest available period dividing d. -/
noncomputable def level (d : ℕ) : ℕ :=
  if o.base ∣ d then o.base * o.p ^ min o.cutoff (d.factorization o.p) else 1

end SupportOrbit

/-- A local formula on divisors of d suffices. This formulation accepts an
arbitrary finite enumeration of all retained orbits at all primes. -/
def OrbitCounts {ι : Type*} (s : Finset ι) (O : ι → SupportOrbit) (m n d : ℕ) : Prop :=
  ∀ t : ℕ, t ∣ d → fixedCount m n t = ∏ i ∈ s, (O i).weight t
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

section Restriction

variable {k : ℕ} [NeZero k] (V : ∀ i, Roots (F.S.R i) k)
  (cv : ∀ i j, F.S.π i ((V (i+1)).val j) = (V i).val j)

/-- The mass at the actual prime-free part k of a return test. -/
def testMass (r : ℕ) (v : Charts F.b k) : ℕ := by
  classical
  exact if p = 2 then truncMass a (localEntries 2 F.s r
    (if 0 < r ∧ (F.Z 1).val v.1 ^ 2 + (F.Z 1).val v.1 + 1 = 0 then none else some 1))
  else localMass F.S F.Z V F.s r a v

end Restriction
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
namespace SupportCases
def values : Finset ℕ := {1,3,5,6,10,15,20,30,60}
end SupportCases
end
end Ducci

namespace DucciClaims
noncomputable section
open Ducci Ducci.Grid Ducci.OrbitSupport Function Finset

section Roots
variable {m n p b t a B d : ℕ}

/-- Corollary 8.3, divisibility after removing prime powers. -/
theorem orbitFreePart (hp : p.Prime) (hd : 0 < d) (dv : d ∣ B) :
    primePartFree d p ∣ primePartFree B p := by sorry

/-- Corollary 8.3, one splitting tower for a finite set of orders. -/
theorem orbitSplitMany (hp : p.Prime) (l : Finset ℕ)
    (good : ∀ i ∈ l, 0 < i ∧ Nat.Coprime i p) :
    ∃ S : Tower p, ∀ i ∈ l, Nonempty (Roots (S.R 1) i) := by sorry

/-- Corollary 8.3, bound on a Frobenius period. -/
theorem orbitTamePower {K : Type} [Field K] (hp : p.Prime) (hz : (p:K) = 0)
    [NeZero b] (hb : Nat.Coprime b p) (x : K) (hx : x^b = 1) (hy : 1+x ≠ 0) :
    ∃ k, 0 < k ∧ k ≤ b ∧ (1+x)^(p^k-1) = 1 := by sorry

/-- Corollary 8.3, a simultaneous multiple of all translated orders. -/
theorem orbitCoverage {K : Type} [Field K] (hp : p.Prime) (hz : (p:K) = 0)
    [NeZero b] (hb : Nat.Coprime b p) (x : K) (hx : x^b = 1) (hy : 1+x ≠ 0)
    (bn : b ≤ n) (pm : p ≤ m) :
    (1+x)^(primePartFree (bound m n) p) = 1 := by sorry

/-- Corollary 8.3, existence of a complete splitting system. -/
theorem orbitSetupExists [NeZero m] [NeZero n] (h : p ∈ m.primeFactors) :
    Nonempty (Setup p (m.factorization p) n (bound m n)) := by sorry

def supportTables (m n : ℕ) [NeZero m] [NeZero n] : Tables m n :=
  fun q => Classical.choice (orbitSetupExists q.property)

/-- Corollary 8.3, binary count as a sum over residue pairs. -/
theorem orbitBinaryPoints {S : Tower 2} [NeZero b] [NeZero t]
    (hb : Nat.Coprime b 2) (ht : Nat.Coprime t 2) (z : Roots (S.R 1) b)
    (w : Roots (S.R 1) t) (s r a : ℕ) :
    fixedCount (2^a) (b*2^s) (t*2^r) =
      2^(∑ u ∈ OddReturn.pairs z w, truncMass a (localEntries 2 s r
        (by classical exact if 0 < r ∧ z.val u.1 ^ 2 + z.val u.1 + 1 = 0
          then none else some 1))) := by sorry

section Points
open OddReturn
variable (F : Setup p a n B)

/-- Corollary 8.3, relation between spatial and time roots. -/
theorem orbitPointRelation (u : F.Pt) : F.Y u = 1 + F.X u := by sorry

/-- Corollary 8.3, spatial valuation. -/
theorem orbitSpatialValuation : n.factorization p = F.s := by sorry

/-- Corollary 8.3, prime-free spatial order. -/
theorem orbitSpatialOrder : primePartFree n p = F.b := by sorry

/-- Corollary 8.3, order greater than one. -/
theorem orbitBaseNontrivial (u : F.Pt) : 1 < orderOf (F.Y u) := by sorry

/-- Corollary 8.3, divisibility of the translated order. -/
theorem orbitBaseDivides (u : F.Pt) : orderOf (F.Y u) ∣ F.t := by sorry

/-- Corollary 8.3, coprimality of the translated order. -/
theorem orbitBaseCoprime (u : F.Pt) : Nat.Coprime (orderOf (F.Y u)) p := by sorry

/-- Corollary 8.3, positivity of finite depths. -/
theorem orbitDepthPositive (u : F.Pt) (k : ℕ) (eq : depth F.S F.Z F.W u.val = some k) : 0 < k := by sorry

/-- Corollary 8.3, one time coordinate per retained index. -/
theorem orbitSpatialBijection :
    Bijective (fun u : F.Pt => (⟨u.val.1, show 1 + (F.Z 1).val u.val.1 ≠ 0 from by
      let _ := F.S.field.toField
      rw [← show F.Y u = 1 + (F.Z 1).val u.val.1 from orbitPointRelation F u]
      exact root_ne (F.W 1) _⟩ : {i // 1 + (F.Z 1).val i ≠ 0})) := by sorry

/-- Corollary 8.3, all spatial roots except minus one. -/
theorem orbitSpatialRoots :
    Bijective (fun u : F.Pt => (⟨F.X u, (F.Z 1).pow_eq_one u.val.1,
      show F.X u ≠ -1 from by
        let _ := F.S.field.toField
        intro h
        have e := orbitPointRelation F u
        rw [h, add_neg_cancel] at e
        exact root_ne (F.W 1) _ e⟩ : {x : F.S.R 1 // x ^ F.b = 1 ∧ x ≠ -1})) := by sorry

def supportParam (u : F.Pt) : SupportOrbit := by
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
    primeTo := orbitBaseCoprime F u
    depth := if p = 2 then some 1 else depth F.S F.Z F.W u.val
    positive := by
      intro k hk
      split at hk
      · exact (Option.some.inj hk) ▸ Nat.one_pos
      · exact orbitDepthPositive F u k hk
    binaryDepth := fun e => ite_eq_left e
    cubic := decide (p = 2 ∧ F.X u ^ 2 + F.X u + 1 = 0)
    cubicPrime := fun h => (of_decide_eq_true h).1
    rational := decide (p ≠ 2 ∧ F.X u = F.X u ^ p)
    rationalOdd := fun h => (of_decide_eq_true h).1 }

def supportData (q : F.Orbits) : SupportOrbit :=
  { supportParam F q.out with
    size := Nat.card {u // F.orbit u = q}
    nonempty := Nat.card_pos_iff.mpr ⟨⟨⟨q.out, q.out_eq⟩⟩, inferInstance⟩ }

/-- Corollary 8.3, mass for an odd prime. -/
theorem orbitOddPoint (u : F.Pt) (odd : p ≠ 2) (r : ℕ) :
    (supportParam F u).mass r = localMass F.S F.Z F.W F.s r a u.val := by sorry

section Restriction
variable {k : ℕ} [NeZero k] (V : ∀ i, Roots (F.S.R i) k)
  (cv : ∀ i j, F.S.π i ((V (i+1)).val j) = (V i).val j)

include cv in
/-- Corollary 8.3, restriction to the return order. -/
theorem orbitTestCount (dk : k ∣ F.t) (r : ℕ) :
    fixedCount (p^a) n (k*p^r) =
      ∏ v ∈ pairs (F.Z 1) (V 1), p^F.testMass V r v := by sorry

omit [NeZero k] in
include cv in
/-- Corollary 8.3, preservation of local masses. -/
theorem orbitTestMass (dk : k ∣ F.t) (r : ℕ) (u : F.Pt) (v : Charts F.b k)
    (hv : v ∈ pairs (F.Z 1) (V 1)) (eq : u.val.1 = v.1) :
    F.testMass V r v = (supportParam F u).mass r := by sorry

include cv in
/-- Corollary 8.3, product over the selected spatial roots. -/
theorem orbitTestProduct (dk : k ∣ F.t) (r : ℕ) :
    fixedCount (p^a) n (k*p^r) =
      ∏ u : F.Pt, if orderOf (F.Y u) ∣ k then p^(supportParam F u).mass r else 1 := by sorry

end Restriction

/-- Corollary 8.3, fixed counts from the common grid. -/
theorem orbitPointProduct (hd : 0 < d) (dv : d ∣ B) :
    fixedCount (p^a) n d = ∏ u : F.Pt, (supportParam F u).weight d := by sorry

/-- Corollary 8.3, Frobenius on the spatial coordinate. -/
theorem orbitAdjacent (u v : F.Pt) :
    adjacent F.S F.Z F.W u v ↔ F.X u ^ p = F.X v := by sorry

/-- Corollary 8.3, unique Frobenius successor. -/
theorem orbitUniqueSuccessor (u : F.Pt) : ∃! v, adjacent F.S F.Z F.W u v := by sorry

/-- Corollary 8.3, equality of support records. -/
theorem orbitRecordExt {x y : SupportOrbit} (hp : x.p = y.p) (ha : x.a = y.a)
    (hs : x.s = y.s) (hsz : x.size = y.size) (hb : x.base = y.base)
    (hd : x.depth = y.depth) (hc : x.cubic = y.cubic) (hr : x.rational = y.rational) :
    x = y := by sorry

/-- Corollary 8.3, invariance under Frobenius. -/
theorem orbitConjugate {u v : F.Pt} (h : adjacent F.S F.Z F.W u v) :
    supportParam F u = supportParam F v := by sorry

/-- Corollary 8.3, invariance on each orbit. -/
theorem orbitRecordConstant {u v : F.Pt} (h : F.orbit u = F.orbit v) :
    supportParam F u = supportParam F v := by sorry

/-- Corollary 8.3, orders, cubic flag and odd depth tests. -/
theorem orbitData (u : F.Pt) :
    let o := supportData F (F.orbit u)
    o.base = orderOf (1+F.X u) ∧ 1 < o.base ∧
    (o.cubic = true ↔ p = 2 ∧ orderOf (F.X u) = 3) ∧
    (p ≠ 2 → ∀ i, (F.W i).val u.val.2 = 1 + (F.Z i).val u.val.1 ↔
      i ≤ o.depth.getD i) := by sorry

/-- Corollary 8.3, one factor per orbit weighted by cardinality. -/
theorem orbitPrimeCount (hd : 0 < d) (dv : d ∣ B) :
    fixedCount (p^a) n d = ∏ q : F.Orbits, (supportData F q).weight d := by sorry

end Points

section Tables
variable (T : Tables m n)

def supportRecord (i : Tables.Index T) : SupportOrbit := supportData (T i.1) i.2

def supportOccurs (d : ℕ) : Prop :=
  ∃ f : Tables.Index T → ℕ, (∀ i, (supportRecord T i).allowed (f i)) ∧ univ.lcm f = d

/-- Corollary 8.3, product on divisors of the common bound. -/
theorem orbitBoundCounts [NeZero m] (dv : d ∣ bound m n) :
    OrbitCounts univ (supportRecord T) m n d := by sorry

/-- Corollary 8.3, bound for each permitted value. -/
theorem orbitAllowedDivides [NeZero m] (q : ↥m.primeFactors) (o : (T q).Orbits)
    (hd : (supportData (T q) o).allowed d) : d ∣ bound m n := by sorry

/-- Corollary 8.3, bound for each least common multiple. -/
theorem orbitLcmDivides [NeZero m] (h : supportOccurs T d) : d ∣ bound m n := by sorry

/-- Corollary 8.3, bound for every actual period. -/
theorem orbitPeriodDivides [NeZero m] [NeZero n] (h : ∃ x : Word m n, ExactPeriod x d) :
    d ∣ bound m n := by sorry

/-- Corollary 8.3, product at every positive time. -/
theorem orbitAllCounts [NeZero m] [NeZero n] (hd : 0 < d) :
    OrbitCounts univ (supportRecord T) m n d := by sorry

/-- Corollary 8.3, period criterion for every choice of towers. -/
theorem orbitAnyPeriod [NeZero m] [NeZero n] (d : ℕ) :
    (∃ x : Word m n, ExactPeriod x d) ↔ supportOccurs T d := by sorry

/-- Corollary 8.3, joint criterion for every choice of towers. -/
theorem orbitAnyJoint [NeZero m] [NeZero n] (h d : ℕ) :
    0 < jointCount m n h d ↔ h ≤ fullHeight m n ∧ supportOccurs T d := by sorry

end Tables
end Roots

/-- Corollary 8.3, exact period criterion without external data. -/
theorem periodOrbitComplete (m n d : ℕ) [NeZero m] [NeZero n] :
    (∃ x : Word m n, ExactPeriod x d) ↔
      ∃ f : Tables.Index (supportTables m n) → ℕ,
        (∀ i, let o := supportRecord (supportTables m n) i
              f i = 1 ∨ ∃ j ≤ o.cutoff, f i = o.base * o.p^j) ∧
        univ.lcm f = d := by sorry

/-- Corollary 8.3, joint support without external data. -/
theorem jointOrbitComplete (m n h d : ℕ) [NeZero m] [NeZero n] :
    0 < jointCount m n h d ↔ h ≤ fullHeight m n ∧
      ∃ f : Tables.Index (supportTables m n) → ℕ,
        (∀ i, let o := supportRecord (supportTables m n) i
              f i = 1 ∨ ∃ j ≤ o.cutoff, f i = o.base * o.p^j) ∧
        univ.lcm f = d := by sorry

section Rows
open OddReturn
variable (o : SupportOrbit)

/-- Corollary 8.3, shift of the terminal contribution. -/
theorem orbitTerminal (u a : ℕ) (c : Option ℕ) :
    term u a c = min a (u+c.getD a) := by sorry

/-- Corollary 8.3, nonrational rows. -/
theorem orbitSimpleRows (r : ℕ) (irr : o.rational = false) :
    o.mass r = (o.p-1) * weight o.p (o.s+r) o.a 1 (min o.s r) + o.terminal r := by sorry

/-- Corollary 8.3, rational rows. -/
theorem orbitRationalRows (r : ℕ) (rat : o.rational = true) :
    o.mass r = (o.p-2)*weight o.p (o.s+r) o.a 1 (min o.s r) +
      (∑ i ∈ range (min o.s r), o.p^i * o.upper r i) + o.terminal r := by sorry

/-- Corollary 8.3, odd contribution with the ternary exception. -/
theorem orbitOddRows (odd : o.p ≠ 2) (r : ℕ) (three : o.p = 3 → o.rational → o.depth = some 1) :
    o.mass r = mass o.p o.s r o.a o.depth (o.rational = true) := by sorry

/-- Corollary 8.3, binary contribution with the cubic exception. -/
theorem orbitBinaryRows (two : o.p = 2) (r : ℕ) :
    o.mass r = truncMass o.a (localEntries 2 o.s r
      (if 0 < r ∧ o.cubic = true then none else some 1)) := by sorry

end Rows

section Example
open SupportCases
section Field
variable {K : Type} [Field K]

/-- Example after Corollary 8.3, translation is an involution. -/
theorem fifteenInvolution (h2 : (2:K) = 0) (x : K) : 1 + (1 + x) = x := by sorry

/-- Example after Corollary 8.3, translation preserves the retained roots. -/
theorem fifteenTranslate (h2 : (2:K) = 0) {x : K} (hx : x^15 = 1) (hne : x ≠ 1) :
    (1+x)^15 = 1 ∧ 1+x ≠ 1 := by sorry

/-- Example after Corollary 8.3, translation preserves order three. -/
theorem fifteenCubicTranslation (h2 : (2:K) = 0) (x : K) :
    orderOf x = 3 ↔ orderOf (1+x) = 3 := by sorry

/-- Example after Corollary 8.3, existence of an element of order fifteen. -/
theorem fifteenGenerator (z : Roots K 15) : ∃ x : K, orderOf x = 15 := by sorry

/-- Example after Corollary 8.3, the three nontrivial orders. -/
theorem fifteenOrders (z : Roots K 15) (e : ℕ) :
    (∃ x : K, x^15 = 1 ∧ x ≠ 1 ∧ orderOf x = e) ↔ e ∈ ({3,5,15} : Finset ℕ) := by sorry

/-- Example after Corollary 8.3, fourteen residue pairs. -/
theorem fifteenFourteen (h2 : (2:K) = 0) (z w : Roots K 15) :
    (zeroGrid (BinaryReturn.symbol K) z w).card = 14 := by sorry

/-- Example after Corollary 8.3, exactly two cubic pairs. -/
theorem fifteenTwoCubic (h2 : (2:K) = 0) (z w : Roots K 15) :
    Nat.card {u : Charts 15 15 // u ∈ zeroGrid (BinaryReturn.symbol K) z w ∧
      (z.val u.1)^2 + z.val u.1 + 1 = 0} = 2 := by sorry

end Field

/-- Example after Corollary 8.3, degree of the binary gcd. -/
theorem fifteenShared : BinaryReturn.M 15 15 = 14 := by sorry

/-- Example after Corollary 8.3, fixed counts at times fifteen and thirty. -/
theorem fifteenCounts : fixedCount 8 15 15 = 2^14 ∧ fixedCount 8 15 30 = 2^30 := by sorry

/-- Example after Corollary 8.3, Smith list at time thirty. -/
theorem fifteenSmith :
    LinearDiagonal.Presentation 2
      ([some 0] ++ List.replicate 12 (some 2) ++ [none,none])
      (fun a (x : Word (2^a) 15) => step^[30] x - x) := by sorry

section Orbits
variable {a B : ℕ} (F : Setup 2 a 15 B)

/-- Example after Corollary 8.3, odd spatial order. -/
theorem fifteenOddLength : F.s = 0 ∧ F.b = 15 := by sorry

/-- Example after Corollary 8.3, orders attained on the orbits. -/
theorem fifteenBases (e : ℕ) :
    (∃ o : F.Orbits, (supportData F o).base = e) ↔ e ∈ ({3,5,15} : Finset ℕ) := by sorry

/-- Example after Corollary 8.3, cutoff for each orbit. -/
theorem fifteenCutoff (ha : a = 3) (o : F.Orbits) :
    (supportData F o).cutoff = if (supportData F o).base = 3 then 1 else 2 := by sorry

end Orbits

/-- Example after Corollary 8.3, prime divisors of eight. -/
theorem fifteenPrime : (8:ℕ).primeFactors = {2} := by sorry

/-- Example after Corollary 8.3, precision of the binary modulus. -/
theorem fifteenPrecision : (8:ℕ).factorization 2 = 3 := by sorry

/-- Example after Corollary 8.3, union of the allowed local sets. -/
theorem fifteenChoices (T : Tables 8 15) (d : ℕ) :
    (∃ i : T.Index, (supportRecord T i).allowed d) ↔ d ∈ SupportCases.values := by sorry

/-- Example after Corollary 8.3, complete list of nine periods. -/
theorem fifteenPeriods (d : ℕ) : (∃ x : Word 8 15, ExactPeriod x d) ↔
    d ∈ ({1,3,5,6,10,15,20,30,60} : Finset ℕ) := by sorry

/-- Example after Corollary 8.3, sixty occurs and twelve does not. -/
theorem fifteenMissing :
    (∃ x : Word 8 15, ExactPeriod x 60) ∧ 12 ∣ (60:ℕ) ∧
      ¬∃ x : Word 8 15, ExactPeriod x 12 := by sorry

/-- Corollary 8.3, the ternary pair has order two and depth one. -/
theorem orbitTernary {a n B : ℕ} (F : Setup 3 a n B) (o : F.Orbits)
    (rat : (supportData F o).rational = true) :
    F.X o.out = 1 ∧ F.Y o.out = -1 ∧ (supportData F o).base = 2 ∧
      (supportData F o).depth = some 1 := by sorry

/-- Example after Corollary 8.3, the cubic pair forms a single orbit. -/
theorem fifteenCubicOrbit {a B : ℕ} (F : Setup 2 a 15 B) (u v : F.Pt)
    (hx : orderOf (F.X u) = 3) (hy : orderOf (F.X v) = 3) :
    F.orbit u = F.orbit v := by sorry

end Example

section Growth
variable {d : ℕ} (o : SupportOrbit)

/-- Corollary 8.3, positive depth after truncation. -/
theorem supportDepth : 0 < o.depth.getD o.a := by sorry

/-- Corollary 8.3, positive coefficient in the lowest row. -/
theorem supportLowerCoefficient : 0 < o.p-1-o.delta := by sorry

/-- Corollary 8.3, positive initial contribution. -/
theorem supportMassPositive (r : ℕ) : 0 < o.mass r := by sorry

/-- Corollary 8.3, monotonicity of the contribution. -/
theorem supportMassMonotone : Monotone o.mass := by sorry

/-- Corollary 8.3, growth up to the spatial valuation. -/
theorem supportFirstGrowth {r : ℕ} (h : r < o.s) : o.mass r < o.mass (r+1) := by sorry

/-- Corollary 8.3, growth up to the cutoff. -/
theorem supportRegularGrowth {r : ℕ} (hs : 0 < o.s) (h : o.s ≤ r)
    (small : r < o.s+o.a-1) : o.mass r < o.mass (r+1) := by sorry

/-- Corollary 8.3, saturation at positive spatial valuation. -/
theorem supportSaturated {r : ℕ} (hs : 0 < o.s) (large : o.s+o.a-1 ≤ r) :
    o.mass r = o.mass (r+1) := by sorry

/-- Corollary 8.3, cutoff at zero spatial valuation. -/
theorem supportBoundary (hs : o.s = 0) (r : ℕ) :
    o.mass r < o.mass (r+1) ↔ r < o.cutoff := by sorry

/-- Corollary 8.3, exact last index of growth. -/
theorem supportGrowth (r : ℕ) : o.mass r < o.mass (r+1) ↔ r < o.cutoff := by sorry

/-- Corollary 8.3, truncation at the cutoff. -/
theorem supportCapped (r : ℕ) : o.mass r = o.mass (min o.cutoff r) := by sorry

/-- Corollary 8.3, comparison of local contributions. -/
theorem supportCompare (r t : ℕ) : o.mass r ≤ o.mass t ↔ min o.cutoff r ≤ t := by sorry

/-- Corollary 8.3, the maximal permitted divisor is allowed. -/
theorem supportLevel (d : ℕ) : o.allowed (o.level d) := by sorry

/-- Corollary 8.3, the maximal permitted value divides the time. -/
theorem supportLevelDivides (hd : 0 < d) : o.level d ∣ d := by sorry

/-- Corollary 8.3, maximality of the permitted divisor. -/
theorem supportGreatest (hd : 0 < d) {k : ℕ} (hk : o.allowed k) (dv : k ∣ d) : k ∣ o.level d := by sorry

/-- Corollary 8.3, factor comparison by divisibility. -/
theorem supportWeight {t : ℕ} (ht : 0 < t) : o.weight d ≤ o.weight t ↔ o.level d ∣ t := by sorry

end Growth

section Criteria
variable {m n p a d : ℕ}

/-- Corollary 8.3, reduction to one prime divisor. -/
theorem supportDivisor {k : ℕ} (hk : k ∣ d) (ne : k ≠ d) :
    ∃ q : ℕ, q.Prime ∧ q ∣ d ∧ k ∣ d/q := by sorry

/-- Corollary 8.3, strict growth detected by a labelled word. -/
theorem supportFixedGrowth [NeZero m] [NeZero n] {e : ℕ} (he : e ∣ d) :
    fixedCount m n e < fixedCount m n d ↔
      ∃ x : Word m n, IsPeriodicPt step d x ∧ ¬ IsPeriodicPt step e x := by sorry

/-- Corollary 8.3, strict comparisons at the prime divisors. -/
theorem supportPrimeTest [NeZero m] [NeZero n] (hd : 0 < d) :
    (∃ x : Word m n, ExactPeriod x d) ↔
      ∀ q : ℕ, q.Prime → q ∣ d → fixedCount m n (d/q) < fixedCount m n d := by sorry

/-- Corollary 8.3, positive exact-period count. -/
theorem supportExact [NeZero m] [NeZero n] (d : ℕ) :
    0 < exactCount m n d ↔ 0 < d ∧
      ∀ q : ℕ, q.Prime → q ∣ d → fixedCount m n (d/q) < fixedCount m n d := by sorry

/-- Corollary 8.3, strict kernel growth at a prime power. -/
theorem supportPrimeHeight [NeZero n] (hp : p.Prime) (ha : 0 < a) (h : ℕ) :
    kernelCount (p^a) n h < kernelCount (p^a) n (h+1) ↔ h < primeHeight p a n := by sorry

/-- Corollary 8.3, strict kernel growth at every modulus. -/
theorem supportHeight [NeZero m] [NeZero n] (h : ℕ) :
    kernelCount m n h < kernelCount m n (h+1) ↔ h < fullHeight m n := by sorry

/-- Corollary 8.3, full interval of heights. -/
theorem supportAllHeights [NeZero m] [NeZero n] (h : ℕ) :
    0 < kernelCount m n h - (if h = 0 then 0 else kernelCount m n (h-1)) ↔
      h ≤ fullHeight m n := by sorry

/-- Corollary 8.3, joint support by prime comparisons. -/
theorem supportJointPrimeTest (m n h d : ℕ) [NeZero m] [NeZero n] :
    0 < jointCount m n h d ↔ h ≤ fullHeight m n ∧ 0 < d ∧
      ∀ q : ℕ, q.Prime → q ∣ d → fixedCount m n (d/q) < fixedCount m n d := by sorry

/-- Corollary 8.3, aggregate comparison by a least common multiple. -/
theorem supportWeightLcm {ι : Type*} {s : Finset ι} {O : ι → SupportOrbit}
    (counts : OrbitCounts s O m n d) (hd : 0 < d) {t : ℕ} (dv : t ∣ d) :
    fixedCount m n d ≤ fixedCount m n t ↔ s.lcm (fun i => (O i).level d) ∣ t := by sorry

/-- Corollary 8.3, period criterion given local counts. -/
theorem supportPeriodFromCounts {ι : Type*} {s : Finset ι} {O : ι → SupportOrbit}
    [NeZero m] [NeZero n] (hd : 0 < d) (counts : OrbitCounts s O m n d) :
    (∃ x : Word m n, ExactPeriod x d) ↔
      ∃ f : ι → ℕ, (∀ i ∈ s, (O i).allowed (f i)) ∧ s.lcm f = d := by sorry

/-- Corollary 8.3, joint support given local counts. -/
theorem supportJointFromCounts {ι : Type*} {s : Finset ι} {O : ι → SupportOrbit}
    [NeZero m] [NeZero n] (h : ℕ) (hd : 0 < d) (counts : OrbitCounts s O m n d) :
    0 < jointCount m n h d ↔ h ≤ fullHeight m n ∧
      ∃ f : ι → ℕ, (∀ i ∈ s, (O i).allowed (f i)) ∧ s.lcm f = d := by sorry

end Criteria

end
end DucciClaims
