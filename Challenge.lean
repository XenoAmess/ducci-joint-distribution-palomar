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

This batch obtains labelled joint counts from the prime power Smith lists.
It includes the binary doubling laws, the individual and grouped tail
formulas, the example modulo twelve, and the arithmetic work per cell.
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
noncomputable def wordCRT {m n : ℕ} (hc : Nat.Coprime m n) (l : ℕ) :
    Word (m*n) l ≃ Word m l × Word n l :=
  (Equiv.arrowCongr (Equiv.refl (ZMod l)) (ZMod.chineseRemainder hc).toEquiv).trans
    (Equiv.arrowProdEquivProdArrow _ _ _)

def cubeExponent (a s r : ℕ) : ℕ :=
  if r = 0 then 2*min a (s+1)
  else 2*a + ∑ j ∈ Finset.range (min s r), 2^(j+1) * min a (s+r+1-2*(j+1))

noncomputable def tailExponent (p a n h : ℕ) :=
  if h = 0 then 0 else if Even n then
    let s := n.factorization p
    a-s + ∑ i ∈ Finset.range (min a s), min h ((1+(a-i)*(p-1))*p^(s-1-i))
  else if p = 2 then min a h else 0

noncomputable def tailTerm (p a s h i : ℕ) :=
  let l := Nat.log p (i+1)
  min a (s-l + (h-1-(i+1))/((p-1)*p^l))

noncomputable def individualLength (p a s h : ℕ) :=
  a + ∑ i ∈ Finset.range (min (h-1) (p^s-1)), tailTerm p a s h i

def tailCount (a s h : ℕ) :=
  if h = 0 then 1 else if s = 0 then 2^min a h else
    2^(a-s + ∑ i ∈ Finset.range (min a s), min h ((1+(a-i))*2^(s-1-i)))

noncomputable def columnCount (a s d : ℕ) :=
  let r := d.factorization 2
  if d = 1 then 1 else if d = 3*2^r then
    2^cubeExponent a s r - (if r = 0 then 1 else 2^cubeExponent a s (r-1))
  else 0

/-- Rank and kernel sizes prescribed by an exponent list at every precision. -/
def KernelProfile (p d w : ℕ) (N : ℕ → ℕ) (xs : List (Option ℕ)) : Prop :=
  xs.length = w ∧ ∀ a, N a = p^(d*truncMass a xs)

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
/-- The finite intermediate exponents with their multiplicities. -/
def middleRow (p s r count k : ℕ) :=
  (List.range k).flatMap (fun i =>
    List.replicate (count * ((p-1)*p^i)) (some (s+r+1-2*(i+1))))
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
variable {R : Type*} [CommRing R]
/-- The one by one symbol Y-P(X). -/
def scalarTime (P : Polynomial R) : Symbol2 R := Polynomial.X - Polynomial.C P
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
namespace BinaryReturn
open Grid Polynomial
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

def integralStep {p n : ℕ} (x : ZMod n → Integral p) : ZMod n → Integral p :=
  fun i => x i + x (i+1)
end BinaryReturn
end
def towerList (p k : ℕ) (e : Option ℕ) : List (Option ℕ) :=
  (List.range k).flatMap (fun j =>
    List.replicate ((p-1)*p^(k-(j+1))) (some (2*j+1))) ++ [e.map (fun v => v+2*k)]

def shiftEntries (n : ℕ) (xs : List (Option ℕ)) := xs.map (Option.map fun v => v+n)

def localEntries (p s r : ℕ) (z : Option ℕ) :=
  List.replicate (p^s - p^min s r) (some 0) ++
    shiftEntries (max s r-min s r) (towerList p (min s r) z)
section
variable {R : ℕ → Type*} [∀ a, CommRing (R a)]
noncomputable def scalarDepth (x : ∀ a, R a) : Option ℕ := by
  classical
  exact if h : ∃ n, x (n+1) ≠ 0 then some (Nat.find h) else none
end
theorem prime_one_field {p : ℕ} (hp : p.Prime) (x : ZMod (p^1)) (hx : x ≠ 0) :
    IsUnit x := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have unit (i : ℕ) (hi : (i : ZMod (p^1)) ≠ 0) : IsUnit (i : ZMod (p^1)) := by
    rw [ZMod.isUnit_iff_coprime,pow_one,Nat.coprime_comm,hp.coprime_iff_not_dvd]
    rw [Ne,ZMod.natCast_eq_zero_iff,pow_one] at hi
    exact hi
  simpa only [ZMod.natCast_zmod_val] using unit x.val (by rwa [ZMod.natCast_zmod_val])

namespace Grid.Tower
variable {p : ℕ}
theorem scalar_unit (hp : p.Prime) (x : ZMod p) (hx : x ≠ 0) : IsUnit x := by
  have h := prime_one_field hp
  rw [pow_one] at h
  exact h x hx

end Grid.Tower
namespace OddReturn
noncomputable section
open Grid Polynomial

abbrev Exponents := List (Option ℕ)

def row (p s r h count : ℕ) : Exponents :=
  (List.range (min s r)).flatMap (fun i =>
    List.replicate (count*p^i) (some (s+r+h-2*(i+1))))

def ordinary (p b s r M R : ℕ) (C : Exponents) : Exponents :=
  List.replicate (b*p^s-M*p^min s r) (some 0) ++
    row p s r 1 ((p-1)*M-R) ++ row p s r 2 R ++ shiftEntries (s+r) C

def entries (p b t s r M R : ℕ) (C : Exponents) : Exponents :=
  let l := ordinary p b s r M R C
  if p=3 ∧ 0<min s r ∧ Even t then
    none :: none :: ((l.erase (some (s+r))).erase (some (s+r+1)))
  else l

section Counting
variable {p b t : ℕ}
abbrev primeField (hp : p.Prime) : Field (ZMod p) :=
  let _ : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hp.ne_one
  Field.ofIsUnitOrEqZero (fun x => or_iff_not_imp_right.mpr (Tower.scalar_unit hp x))

def H (hp : p.Prime) (b t : ℕ) : Polynomial (ZMod p) :=
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ := primeField hp
  EuclideanDomain.gcd (X^b-1) ((1+X)^t-1)

def M (hp : p.Prime) (b t : ℕ) : ℕ := (H hp b t).natDegree

def R (hp : p.Prime) (b t : ℕ) : ℕ :=
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ := primeField hp
  (EuclideanDomain.gcd (H hp b t) (X^(p-1)-1)).natDegree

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
/-- The positive entries of a base Smith list, retaining infinities. -/
def IsBase (p b t : ℕ) (C : Exponents) : Prop :=
  some 0 ∉ C ∧ ∀ a, fixedCount (p^a) b t = p^truncMass a C
end
end OddReturn
open Finset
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
/-- The factor at time zero uses the convention `K(-1) = 0`. -/
noncomputable def entryCount (m n h : ℕ) : ℕ :=
  kernelCount m n h - (if h = 0 then 0 else kernelCount m n (h-1))

/-- Maximum of the local stabilization times, with empty maximum zero. -/
noncomputable def saturationTime (m n : ℕ) : ℕ :=
  m.primeFactors.sup fun p =>
    let a := m.factorization p
    let s := n.factorization p
    if Even n then (if s = 0 then 1 else (1+a*(p-1))*p^(s-1))
    else if p = 2 then a else 0

/-- The prime product `B_*` of Proposition 8.1. -/
noncomputable def tailMass (m n : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors with Even n ∨ p = 2, p ^ (m.factorization p * p ^ n.factorization p)

noncomputable def uniformJoint (m n h d : ℕ) : ℚ :=
  (jointCount m n h d : ℚ) / ↑(m^n)
noncomputable section
open Finset Function Grid
namespace JointFactors

variable {n p b d : ℕ}

/-- Choose a compatible Smith diagonal of the short return operator.
Its definition is independent of any fixed point counts. -/
def shortDiagonal (p b t : ℕ) : List (Option ℕ) :=
  Classical.epsilon (fun xs => LinearDiagonal.Presentation p xs
    (fun a (x : Word (p^a) b) => step^[t] x - x))

/-- Keep every positive entry, including infinity. -/
def base (p b t : ℕ) : List (Option ℕ) :=
  (shortDiagonal p b t).filter (· != some 0)

/-- The two explicit return lists of Section 5. A finite entry zero
is a unit and an infinite entry is represented by none. -/
def smithRows (p n d : ℕ) : List (Option ℕ) :=
  let s := n.factorization p
  let r := d.factorization p
  let b := n / p^s
  let t := d / p^r
  if p = 2 then BinaryReturn.entries b t s r
  else if hp : p.Prime then
    OddReturn.entries p b t s r (OddReturn.M hp b t) (OddReturn.R hp b t) (base p b t)
  else []

def factors (p a n d : ℕ) : ℕ :=
  ((smithRows p n d).map fun v => p ^ min a (v.getD a)).prod
/-- The formula indexed by ν in the paper. The quotient is floored
by natural-number division. -/
def individualEntries (p a s h : ℕ) : ℕ :=
  a + ∑ ν ∈ Icc 1 (min (h-1) (p^s-1)),
    let l := Nat.log p ν
    min a (s-l + (h-1-ν)/((p-1)*p^l))

def groupWidth (p j h : ℕ) := min ((p-1)*p^j) (h-p^j)

def groupValue (p a s h j : ℕ) :=
  min a (s-(j+1)) * groupWidth p j h +
    min (((p-1)*p^j)*(a-(s-(j+1)))) (h-p^j)

def mixedCount {b c : ℕ} (hc : Nat.Coprime b c) (n d e : ℕ) :=
  Nat.card {x : Word (b*c) n // ExactPeriod x (Nat.lcm d e) ∧
    ExactPeriod (wordCRT hc n x).1 d ∧ ExactPeriod (wordCRT hc n x).2 e}
end JointFactors

/-! Arithmetic complexity for one cell of the three-times-a-power-of-two
table. Inputs already include the odd part t and the valuation r.
We use natural numbers with truncated subtraction. The two sum loops
use a single index and need no table of input-dependent constants. -/

namespace CellCost

structure Inputs where
  a : ℕ
  s : ℕ
  h : ℕ
  t : ℕ
  r : ℕ

inductive Expr where
  | zero | one | two | three
  | a | s | h | t | r | index
  | add (x y : Expr)
  | sub (x y : Expr)
  | mul (x y : Expr)
  | cap (x y : Expr)
  | shift (x : Expr)
  | select (x y yes no : Expr)
  | loop (bound body : Expr)

namespace Expr

def eval (v : Inputs) (i : ℕ) : Expr → ℕ
  | zero => 0
  | one => 1
  | two => 2
  | three => 3
  | a => v.a
  | s => v.s
  | h => v.h
  | t => v.t
  | r => v.r
  | index => i
  | add x y => eval v i x + eval v i y
  | sub x y => eval v i x - eval v i y
  | mul x y => eval v i x * eval v i y
  | cap x y => min (eval v i x) (eval v i y)
  | shift x => 2 ^ eval v i x
  | select x y yes no => if eval v i x = eval v i y then eval v i yes else eval v i no
  | loop bound body => ∑ j ∈ range (eval v i bound), eval v j body

/-- Upper charge in integer operations. A minimum or selection uses
one comparison. Even both branches are charged. A loop pays for a
final test and three operations per pass for testing, incrementing
and accumulating, in addition to evaluating its body. -/
def work (v : Inputs) (i : ℕ) : Expr → ℕ
  | zero | one | two | three | a | s | h | t | r | index => 0
  | add x y | sub x y | mul x y | cap x y => work v i x + work v i y + 1
  | shift x => work v i x + 1
  | select x y yes no => work v i x + work v i y + work v i yes + work v i no + 1
  | loop bound body => work v i bound + 1 +
      ∑ j ∈ range (eval v i bound), (work v j body + 3)

def tail (x : Expr) : Expr :=
  select x zero one (select s zero (shift (cap a x))
    (shift (add (sub a s)
      (loop (cap a s) (cap x (mul (add one (sub a index)) (shift (sub (sub s one) index))))))))

def exponent (x : Expr) : Expr :=
  select x zero (mul two (cap a (add s one)))
    (add (mul two a)
      (loop (cap s x)
        (mul (shift (add index one))
          (cap a (sub (add (add s x) one) (mul two (add index one)))))))

def period : Expr := mul t (shift r)

def column : Expr :=
  select period one one
    (select period (mul three (shift r))
      (sub (shift (exponent r))
        (select r zero one (shift (exponent (sub r one))))) zero)

def cell : Expr :=
  mul (sub (tail h) (select h zero zero (tail (sub h one)))) column

end Expr
end CellCost

end
end Ducci

namespace DucciClaims
noncomputable section
open Ducci Ducci.Grid Ducci.OrbitSupport Function Finset

open JointFactors

/-! Divisor inversion in the integers. The divisor sums characterize the
arithmetic Möbius function uniquely when extended by zero at zero. -/

theorem indexDrops {d e : ℕ} (he : e ∈ d.divisors.erase d) : e < d := by
  obtain ⟨hne, h⟩ := mem_erase.mp he
  obtain ⟨hdiv, hd⟩ := Nat.mem_divisors.mp h
  exact lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hd) hdiv) hne

noncomputable def factorMoebius (d : ℕ) : ℤ :=
  if d = 0 then 0 else
    (if d = 1 then 1 else 0) - ∑ e : ↥(d.divisors.erase d), factorMoebius e.val
termination_by d
decreasing_by exact indexDrops e.property

/-- Proposition 8.1, joint counts from the two return lists. -/
theorem jointFromSmithLists (m n h d : ℕ) [NeZero m] [NeZero n] (hd : 0 < d) :
    (jointCount m n h d : ℤ) =
      (↑((∏ p ∈ m.primeFactors, p ^ tailExponent p (m.factorization p) n h) -
        (if h = 0 then 0 else
          ∏ p ∈ m.primeFactors, p ^ tailExponent p (m.factorization p) n (h-1))) : ℤ) *
      ∑ e ∈ d.divisors, factorMoebius (d/e) *
        (↑(∏ p ∈ m.primeFactors, factors p (m.factorization p) n e) : ℤ) := by sorry

section ReturnLists
variable {n p b d : ℕ}

/-- Section 6, compatible diagonalization at the base orders. -/
theorem factorsShortSmith [NeZero b] (hp : p.Prime) (t : ℕ) :
    LinearDiagonal.Presentation p (shortDiagonal p b t)
      (fun a (x : Word (p^a) b) => step^[t] x - x) := by sorry

/-- Section 6, positive part of the base Smith list. -/
theorem factorsBase [NeZero b] (hp : p.Prime) (t : ℕ) :
    OddReturn.IsBase p b t (base p b t) := by sorry

/-- Section 6, base after removing prime powers. -/
theorem factorsShortBase (hp : p.Prime) (hn : 0 < n) (d : ℕ) :
    let b := n / p^n.factorization p
    let t := d / p^d.factorization p
    OddReturn.IsBase p b t (base p b t) := by sorry

/-- Section 6, independence from the chosen base presentation. -/
theorem factorsPermutation (hp : p.Prime) (odd : p ≠ 2) (hn : 0 < n)
    {C : List (Option ℕ)}
    (hc : OddReturn.IsBase p (n / p^n.factorization p) (d / p^d.factorization p) C) :
    let s := n.factorization p
    let r := d.factorization p
    let b := n / p^s
    let t := d / p^r
    (smithRows p n d).Perm
      (OddReturn.entries p b t s r (OddReturn.M hp b t) (OddReturn.R hp b t) C) := by sorry

/-- Section 6, integral coordinates and the kernel profile. -/
theorem integralRows (hp : p.Prime) (hn : 0 < n) (hd : 0 < d) :
    let xs := smithRows p n d
    KernelProfile p 1 n (fun a => fixedCount (p^a) n d) xs ∧
    ∃ u v : (ZMod n → Integral p) ≃ₗ[Integral p] (Fin xs.length → Integral p),
      ∀ x i, v (BinaryReturn.integralStep^[d] x - x) i =
        limitEntry (Integral p) p (xs.get i) * u x i := by sorry

/-- Section 6, linear coordinates compatible with reduction. -/
theorem compatibleRows [NeZero n] (hp : p.Prime) (hd : 0 < d) :
    LinearDiagonal.Presentation p (smithRows p n d)
      (fun a (x : Word (p^a) n) => step^[d] x - x) := by sorry

/-- Section 6, product of truncated prime powers. -/
theorem factorsMass (p a : ℕ) (xs : List (Option ℕ)) :
    (xs.map fun v => p ^ min a (v.getD a)).prod = p ^ truncMass a xs := by sorry

/-- Section 6, fixed counts over a prime power. -/
theorem factorsPrimeReturns (hp : p.Prime) (hn : 0 < n) (hd : 0 < d) (a : ℕ) :
    fixedCount (p^a) n d = factors p a n d := by sorry

/-- Section 6, both products at an arbitrary modulus. -/
theorem factorsGlobalCounts (m n h d : ℕ) [NeZero m] [NeZero n] (hd : 0 < d) :
    fixedCount m n d = ∏ p ∈ m.primeFactors, factors p (m.factorization p) n d ∧
    kernelCount m n h = ∏ p ∈ m.primeFactors, p^tailExponent p (m.factorization p) n h := by sorry

/-- Section 6, the initial pair of the zero word. -/
theorem factorsOrigin (m n : ℕ) : HasPair (0 : Word m n) 0 1 := by sorry

end ReturnLists
section Orbits
variable {m n p a B : ℕ}

/-- Section 6, existence of simultaneous splitting systems. -/
theorem factorsSetup [NeZero m] [NeZero n] (h : p ∈ m.primeFactors) :
    Nonempty (Setup p (m.factorization p) n (bound m n)) := by sorry

def factorTables (m n : ℕ) [NeZero m] [NeZero n] : Tables m n :=
  fun q => Classical.choice (factorsSetup q.property)

section Parameters
open OddReturn
variable (F : Setup p a n B)

/-- Section 6, coprimality of the translated order. -/
theorem factorsCoprime (u : F.Pt) : Nat.Coprime (orderOf (F.Y u)) p := by sorry

/-- Section 6, positivity of a finite depth. -/
theorem factorsDepth (u : F.Pt) (k : ℕ) (eq : depth F.S F.Z F.W u.val = some k) : 0 < k := by sorry

def factorParam (u : F.Pt) : SupportOrbit := by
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
    primeTo := factorsCoprime F u
    depth := if p = 2 then some 1 else depth F.S F.Z F.W u.val
    positive := by
      intro k hk
      split at hk
      · exact (Option.some.inj hk) ▸ Nat.one_pos
      · exact factorsDepth F u k hk
    binaryDepth := fun e => ite_eq_left e
    cubic := decide (p = 2 ∧ F.X u ^ 2 + F.X u + 1 = 0)
    cubicPrime := fun h => (of_decide_eq_true h).1
    rational := decide (p ≠ 2 ∧ F.X u = F.X u ^ p)
    rationalOdd := fun h => (of_decide_eq_true h).1 }

def factorData (q : F.Orbits) : SupportOrbit :=
  { factorParam F q.out with
    size := Nat.card {u // F.orbit u = q}
    nonempty := Nat.card_pos_iff.mpr ⟨⟨⟨q.out, q.out_eq⟩⟩, inferInstance⟩ }

end Parameters

variable (T : Tables m n)

def factorRecord (i : Tables.Index T) : SupportOrbit := factorData (T i.1) i.2

end Orbits
/-- Section 6, equality of the Smith and orbit products. -/
theorem factorsOrbitProduct (m n d : ℕ) [NeZero m] [NeZero n] (hd : 0 < d) :
    (∏ p ∈ m.primeFactors, factors p (m.factorization p) n d) =
      ∏ i, (factorRecord (factorTables m n) i).weight d := by sorry

section Doubling
variable {b t : ℕ}

/-- Section 6, the contribution of each binary root. -/
theorem factorsBinaryMass (s r : ℕ) (c : Option ℕ) (hc : c = none ∨ c = some 1) :
    truncMass 1 (localEntries 2 s r c) = 2 ^ min s r := by sorry

/-- Section 6, fixed counts over the binary field. -/
theorem factorsBinaryField (hb : Odd b) (ht : Odd t) (s r : ℕ) :
    fixedCount 2 (b*2^s) (t*2^r) = 2 ^ (BinaryReturn.M b t * 2^min s r) := by sorry

/-- Section 6, odd part and power of two. -/
theorem factorsBinaryParts (n : ℕ) (hn : 0 < n) : ∃ b s, Odd b ∧ n = b * 2^s := by sorry

/-- Section 6, doubling both length and time. -/
theorem doubleBoth (n d : ℕ) (hn : 0 < n) (hd : 0 < d) :
    fixedCount 2 (2*n) (2*d) = fixedCount 2 n d ^ 2 := by sorry

/-- Section 6, doubling the length at odd time. -/
theorem doubleOdd (n d : ℕ) (hn : 0 < n) (hd : Odd d) :
    fixedCount 2 (2*n) d = fixedCount 2 n d := by sorry

/-- Section 6, odd least periods after doubling. -/
theorem doubleOddExact (n d : ℕ) (hn : 0 < n) (hd : Odd d) :
    exactCount 2 (2*n) d = exactCount 2 n d := by sorry

/-- Section 6, least periods after doubling at every positive time. -/
theorem doubleExact (n d : ℕ) (hn : 0 < n) (hd : 0 < d) :
    (exactCount 2 (2*n) d : ℤ) = ∑ e ∈ d.divisors, factorMoebius (d/e) *
      (↑(if Odd e then fixedCount 2 n e else fixedCount 2 n (e/2)^2) : ℤ) := by sorry

end Doubling
/-- Proposition 7.1, one-based indexing of the individual entries. -/
theorem individualIndex (p a s h : ℕ) :
    individualLength p a s h = individualEntries p a s h := by sorry

/-- Proposition 7.1, partition into logarithmic intervals. -/
theorem splitTailGroups {p : ℕ} (hp : p.Prime) (s h : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ range (min (h-1) (p^s-1)), f i) =
    ∑ j ∈ range s, ∑ i ∈ range (groupWidth p j h), f (p^j-1+i) := by sorry

/-- Proposition 7.1, residue representatives after truncation. -/
theorem clippedResidue {W u i : ℕ} (hW : i < W) (hu : i < u) (k : ℕ) :
    ((range (min (k*W) u)).filter fun j => j % W = i).card =
      min k (1+(u-1-i)/W) := by sorry

/-- Proposition 7.1, residue representatives in the interval. -/
theorem tailResidueCount {W u i : ℕ} (hW : i < W) (hu : i < u) :
    ((range u).filter fun j => j % W = i).card = 1+(u-1-i)/W := by sorry

/-- Proposition 7.1, floor quotient interpreted as a residue count. -/
theorem tailResidueTerm {p s j h i : ℕ} (hp : p.Prime) (hj : j+1 ≤ s)
    (hi : i < groupWidth p j h) :
    let w := p^j
    let W := (p-1)*w
    let ν := w+i
    let l := Nat.log p ν
    s-l + (h-1-ν)/((p-1)*p^l) = s-(j+1) +
      ((range (h-w)).filter fun k => k % W = i).card := by sorry

/-- Proposition 7.1, sum of all clipped residue counts. -/
theorem tailResidueTotal {W : ℕ} (hw : 0 < W) (u k : ℕ) :
    (∑ i ∈ range (min W u),
      ((range (min (k*W) u)).filter fun j => j % W = i).card) = min (k*W) u := by sorry

/-- Proposition 7.1, grouped contribution at every precision. -/
theorem groupedFloor {p : ℕ} (hp : p.Prime) (a s h : ℕ) :
    individualEntries p a s h = a + ∑ j ∈ range s, groupValue p a s h j := by sorry

/-- Proposition 7.1, width of all lower groups and the initial term. -/
theorem lowerWidth {p h : ℕ} (hp : p.Prime) (hh : 0 < h) (s : ℕ) :
    1 + ∑ j ∈ range s, groupWidth p j h = min h (p^s) := by sorry

/-- Proposition 7.1, increment of the grouped formula. -/
theorem groupedIncrement {p h : ℕ} (hp : p.Prime) (hh : 0 < h) (a s : ℕ) :
    individualEntries p (a+1) (s+1) h = individualEntries p a s h + min h (p^s) +
      min (((p-1)*p^s)*(a+1)) (h-p^s) := by sorry

/-- Proposition 7.1, individual entries give the tail exponent. -/
theorem floorTail {p n h : ℕ} (hp : p.Prime) (even : Even n) (hh : 0 < h) (a : ℕ) :
    tailExponent p a n h = individualEntries p a (n.factorization p) h := by sorry

/-- Proposition 7.1, kernel count for every even length. -/
theorem floorKernel {p n h : ℕ} [NeZero n] (hp : p.Prime) (even : Even n)
    (hh : 0 < h) (a : ℕ) :
    kernelCount (p^a) n h = p ^ individualEntries p a (n.factorization p) h := by sorry

/-- Proposition 8.1, value at zero. -/
theorem factorsMoebiusZero : factorMoebius 0 = 0 := by sorry

/-- Proposition 8.1, value at one. -/
theorem factorsMoebiusOne : factorMoebius 1 = 1 := by sorry

/-- Proposition 8.1, divisor sums. -/
theorem factorsMoebiusSum (d : ℕ) (hd : 0 < d) :
    ∑ e ∈ d.divisors, factorMoebius e = if d = 1 then 1 else 0 := by sorry

/-- Proposition 8.1, uniqueness from divisor sums. -/
theorem factorsMoebiusUnique (μ : ℕ → ℤ) (hz : μ 0 = 0)
    (hs : ∀ d : ℕ, 0 < d → ∑ e ∈ d.divisors, μ e = if d = 1 then 1 else 0) :
    μ = factorMoebius := by sorry

/-- Proposition 8.1, integer inversion at positive periods. -/
theorem factorsExact (m n d : ℕ) [NeZero m] [NeZero n] (hd : 0 < d) :
    (exactCount m n d : ℤ) =
      ∑ e ∈ d.divisors, factorMoebius (d/e) * (fixedCount m n e : ℤ) := by sorry

/-- Proposition 8.1, partial sums of the height contributions. -/
theorem factorsPartial (m n h : ℕ) [NeZero m] [NeZero n] :
    ∑ i ∈ range (h+1), entryCount m n i = kernelCount m n h := by sorry

/-- Proposition 8.1, stationary kernel count at every modulus. -/
theorem factorsSaturated (m n h : ℕ) [NeZero m] [NeZero n] (hh : saturationTime m n ≤ h) :
    kernelCount m n h = tailMass m n := by sorry

/-- Proposition 8.1, total of the height contributions. -/
theorem factorsHeightTotal (m n : ℕ) [NeZero m] [NeZero n] :
    ∑ h ∈ range (saturationTime m n + 1), entryCount m n h = tailMass m n := by sorry

/-- Proposition 8.1, vanishing above the last height. -/
theorem factorsPastHeight (m n h : ℕ) [NeZero m] [NeZero n]
    (hh : saturationTime m n < h) : entryCount m n h = 0 := by sorry

/-- Proposition 8.1, vanishing outside the period interval. -/
theorem factorsPastPeriod (m n d : ℕ) [NeZero m] [NeZero n] (hd : d ∉ Icc 1 (m^n)) :
    exactCount m n d = 0 := by sorry

/-- Proposition 8.1, partition of periodic points. -/
theorem factorsPeriodic (m n : ℕ) [NeZero m] [NeZero n] :
    Nat.card (periodicPts (@step m n)) = ∑ d ∈ Icc 1 (m^n), exactCount m n d := by sorry

/-- Proposition 8.1, periodic points times the stationary kernel size. -/
theorem factorsPeriodicMass (m n : ℕ) [NeZero m] [NeZero n] :
    tailMass m n * Nat.card (periodicPts (@step m n)) = m^n := by sorry

/-- Proposition 8.1, sum of the exact period counts. -/
theorem factorsPeriodTotal (m n : ℕ) [NeZero m] [NeZero n] :
    ∑ d ∈ Icc 1 (m^n), exactCount m n d = m^n / tailMass m n := by sorry

/-- Proposition 8.1, total over all heights and periods. -/
theorem factorsJointTotal (m n : ℕ) [NeZero m] [NeZero n] :
    (∑ h ∈ range (saturationTime m n + 1), ∑ d ∈ Icc 1 (m^n), jointCount m n h d) = m^n := by sorry

/-- Proposition 8.1, unique pair for each labelled word. -/
theorem factorsUniquePair (m n : ℕ) [NeZero m] [NeZero n] (x : Word m n) :
    ∃! pair : ℕ × ℕ, HasPair x pair.1 pair.2 := by sorry

/-- Proposition 8.1, the full range of possible pairs. -/
theorem factorsPairBounds {m n h d : ℕ} [NeZero m] [NeZero n] {x : Word m n}
    (hx : HasPair x h d) : h ≤ saturationTime m n ∧ d ∈ Icc 1 (m^n) := by sorry

/-- Proposition 8.1, distribution of the preperiod. -/
theorem factorsEntryProbability (m n h : ℕ) [NeZero m] [NeZero n] :
    ∑ d ∈ Icc 1 (m^n), uniformJoint m n h d = (entryCount m n h : ℚ) / ↑(tailMass m n) := by sorry

/-- Proposition 8.1, distribution of the period. -/
theorem factorsPeriodProbability (m n d : ℕ) [NeZero m] [NeZero n] :
    ∑ h ∈ range (saturationTime m n + 1), uniformJoint m n h d =
      (exactCount m n d : ℚ) * ↑(tailMass m n) / ↑(m^n) := by sorry

/-- Proposition 8.1, independence for a uniform start. -/
theorem factorsIndependence (m n h d : ℕ) [NeZero m] [NeZero n] :
    uniformJoint m n h d =
      (∑ e ∈ Icc 1 (m^n), uniformJoint m n h e) *
      (∑ i ∈ range (saturationTime m n + 1), uniformJoint m n i d) := by sorry

/-- Proposition 8.1, divisibility and number of cycles. -/
theorem factorsCycles (m n d : ℕ) (hd : 0 < d) :
    d ∣ exactCount m n d ∧
      Nat.card (Set.range (fun x : {x : Word m n // ExactPeriod x d} =>
        periodicOrbit step x.val)) = exactCount m n d / d := by sorry

/-- Proposition 8.1, number of starts with prescribed component periods. -/
theorem factorsMixedProduct {b c : ℕ} (hc : Nat.Coprime b c) (n d e : ℕ) :
    mixedCount hc n d e = exactCount b n d * exactCount c n e := by sorry

/-- Example after Proposition 8.1, fixed counts modulo three. -/
theorem tripleModuloThree :
    fixedCount 3 3 1 = 1 ∧ fixedCount 3 3 2 = 3 ∧ fixedCount 3 3 3 = 1 ∧
    fixedCount 3 3 6 = 27 := by sorry

/-- Example after Proposition 8.1, fixed counts modulo four. -/
theorem tripleModuloFour :
    fixedCount 4 3 1 = 1 ∧ fixedCount 4 3 2 = 1 ∧ fixedCount 4 3 3 = 4 ∧
    fixedCount 4 3 6 = 16 := by sorry

/-- Example after Proposition 8.1, fixed counts modulo twelve. -/
theorem tripleModuloTwelve :
    fixedCount 12 3 1 = 1 ∧ fixedCount 12 3 2 = 3 ∧ fixedCount 12 3 3 = 4 ∧
    fixedCount 12 3 6 = 432 := by sorry

/-- Example after Proposition 8.1, the exact count and the product of exact counts. -/
theorem tripleExactSix :
    exactCount 12 3 6 = 426 ∧ exactCount 3 3 6 = 24 ∧ exactCount 4 3 6 = 12 ∧
    exactCount 3 3 6 * exactCount 4 3 6 = 288 := by sorry

/-- Example after Proposition 8.1, height one and period six. -/
theorem tripleJointSix :
    kernelCount 12 3 1 = 2 ∧ jointCount 12 3 1 6 = 426 := by sorry

/-- Example after Proposition 8.1, least common multiple of the two component periods. -/
theorem factorsCrtPeriod {m₁ m₂ n d e : ℕ} (hc : Nat.Coprime m₁ m₂)
    {x : Word (m₁*m₂) n} (hd : ExactPeriod (wordCRT hc n x).1 d)
    (he : ExactPeriod (wordCRT hc n x).2 e) : ExactPeriod x (Nat.lcm d e) := by sorry

/-- Example after Proposition 8.1, existence of a mixed pair of periods two and three. -/
theorem tripleMixedPair :
    ∃ x : Word 12 3, ExactPeriod x 6 ∧
      ExactPeriod (wordCRT (by decide : Nat.Coprime 3 4) 3 x).1 2 ∧
      ExactPeriod (wordCRT (by decide : Nat.Coprime 3 4) 3 x).2 3 := by sorry

/-- Example after Proposition 8.1, six mixed starts and a deficit of 138. -/
theorem tripleMixedCounts :
    mixedCount (by decide : Nat.Coprime 3 4) 3 2 3 = 6 ∧
    exactCount 12 3 6 - mixedCount (by decide : Nat.Coprime 3 4) 3 6 6 = 138 := by sorry

section Cost
open CellCost CellCost.Expr

/-- Theorem 8.2, evaluation of the two tail factors. -/
theorem costTail (v : Inputs) (i : ℕ) :
    eval v i (tail h) = tailCount v.a v.s v.h ∧
    eval v i (tail (sub h one)) = tailCount v.a v.s (v.h-1) := by sorry

/-- Theorem 8.2, evaluation of the two binary exponents. -/
theorem costExponent (v : Inputs) (i : ℕ) :
    eval v i (exponent r) = cubeExponent v.a v.s v.r ∧
    eval v i (exponent (sub r one)) = cubeExponent v.a v.s (v.r-1) := by sorry

/-- Theorem 8.2, evaluation of the column factor. -/
theorem costColumn (v : Inputs) (i : ℕ) (odd : Odd v.t) :
    eval v i column = columnCount v.a v.s (v.t*2^v.r) := by sorry

/-- Theorem 8.2, evaluation on labelled words. -/
theorem costCell (v : Inputs) (odd : Odd v.t) :
    eval v 0 cell = jointCount (2^v.a) (3*2^v.s) v.h (v.t*2^v.r) := by sorry

/-- Theorem 8.2, integer operation count for the expression. -/
theorem costOperations (v : Inputs) :
    work v 0 cell ≤ 100 * (v.s + 1) := by sorry

/-- Theorem 8.2, the stated work bound with the odd part and valuation supplied. -/
theorem linearCell (a s h d : ℕ) (hd : 0 < d) :
    let r := d.factorization 2
    let v : Inputs := ⟨a,s,h,d/2^r,r⟩
    Expr.eval v 0 Expr.cell = jointCount (2^a) (3*2^s) h d ∧
    Expr.work v 0 Expr.cell ≤ 100 * (s+1) := by sorry

end Cost
end
end DucciClaims
