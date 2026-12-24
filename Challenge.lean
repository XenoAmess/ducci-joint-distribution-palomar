module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Unramified multiplier blocks and the order of the fixed subgroup action

For a length prime to p, evaluate a labelled word at the lifted spatial
roots. Each nonzero coordinate has a valuation i and returns exactly
when the multiplier raised to the elapsed time is one modulo p^(a-i).
The single-orbit ring is obtained by completing the subring generated
by the chosen root. The orbit targets concern the original labelled words.

At an arbitrary modulus and length, restrict the Ducci map to the
additive subgroup returning at time d. Its automorphism order is tested
by the prime divisors of d and is attained as a single point period.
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
/-- Reduction by one digit in the scalar ring. -/
noncomputable def primeDrop (p a : ℕ) : ZMod (p^(a+1)) →+* ZMod (p^a) :=
  ZMod.castHom (show p^a ∣ p^(a+1) from pow_dvd_pow p (Nat.le_succ a)) _
variable {m len : ℕ}
def ExactPeriod (x : Word m len) (d : ℕ) : Prop :=
  0 < d ∧ minimalPeriod step x = d
def HasPair (x : Word m len) (h d : ℕ) : Prop :=
  0 < d ∧ IsPeriodicPt step d (step^[h] x) ∧
  (∀ t < h, ∀ e : ℕ, 0 < e → ¬IsPeriodicPt step e (step^[t] x)) ∧
  (∀ e : ℕ, 0 < e → e < d → ¬IsPeriodicPt step e (step^[h] x))
noncomputable def jointCount (m len h d : ℕ) : ℕ := Nat.card {x : Word m len // HasPair x h d}
def weighted {R : Type*} [CommRing R] {q : ℕ} (z : R) (x : ZMod q → R) :=
  fun i => x i + z*x (i+1)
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

noncomputable instance orbitFintype : Fintype F.Orbits := Fintype.ofFinite _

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

namespace UnramifiedPeriod
def HasVal {R : Type*} [CommRing R] (p : ℕ) (x : R) (i : ℕ) : Prop :=
  (p:R)^i ∣ x ∧ ¬(p:R)^(i+1) ∣ x

end UnramifiedPeriod
end Ducci

namespace DucciClaims
open Ducci Ducci.Grid Ducci.OrbitSupport Ducci.UnramifiedPeriod Function

noncomputable section

variable {p a n i d m B : ℕ}

/-- A finite digit projection of the inverse limit. -/
def periodProj (T : Tower p) (k : ℕ) : T.Limit →+* T.R k where
  toFun x := x.1 k
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_one' := rfl

/-- Evaluation in a splitting ring at the j-th lifted root. -/
def periodCoordinate [NeZero n] (T : Tower p) (Z : ∀ a, Roots (T.R a) n)
    (x : Word (p^a) n) (j : Fin n) : T.R a :=
  ∑ k : ZMod n, (Z a).val j ^ k.val * ((x (-k)).val : T.R a)

/-- The period is zero for a nonperiodic starting point. -/
def periodTime [NeZero n] (T : Tower p) (Z : ∀ a, Roots (T.R a) n)
    (x : Word (p^a) n) (j : Fin n) :=
  minimalPeriod (fun y => (1+(Z a).val j)*y) (periodCoordinate T Z x j)

/-- Approximation at every p-adic precision. -/
def periodCompletion {R : Type} [CommRing R] (p : ℕ) (A : Subring R) : Subring R where
  carrier := {u | ∀ n : ℕ, ∃ v ∈ A, (p:R)^n ∣ u-v}
  one_mem' n := ⟨1,A.one_mem,by simp⟩
  zero_mem' n := ⟨0,A.zero_mem,by simp⟩
  add_mem' := by
    intro a b ha hb n
    obtain ⟨x,hx,u⟩ := ha n
    obtain ⟨y,hy,v⟩ := hb n
    refine ⟨x+y,A.add_mem hx hy,?_⟩
    rw [show a+b-(x+y) = a-x+(b-y) by ring]
    exact dvd_add u v
  neg_mem' := by
    intro a ha n
    obtain ⟨x,hx,u⟩ := ha n
    refine ⟨-x,A.neg_mem hx,?_⟩
    rwa [show -a- -x = -(a-x) by ring, dvd_neg]
  mul_mem' := by
    intro a b ha hb n
    obtain ⟨x,hx,u⟩ := ha n
    obtain ⟨y,hy,v⟩ := hb n
    refine ⟨x*y,A.mul_mem hx hy,?_⟩
    rw [show a*b-x*y = (a-x)*b+(b-y)*x by ring]
    exact dvd_add (dvd_mul_of_dvd_left u _) (dvd_mul_of_dvd_left v _)

section Orbit
variable (F : Setup p a n B) (u : F.Pt)

/-- A compatible lift of the spatial root. -/
def periodZeta : F.S.Limit :=
  ⟨fun k => (F.Z k).val u.val.1,fun k => F.cz k u.val.1⟩

/-- The completed coefficient ring generated by the one spatial root. -/
def periodRing : Subring F.S.Limit :=
  periodCompletion p (Subring.closure {periodZeta F u,periodZeta F u})

def periodBlock (k : ℕ) := (periodRing F u).map (periodProj F.S k)

def periodRoot (k : ℕ) : periodBlock F u k :=
  ⟨(F.Z k).val u.val.1,periodZeta F u,fun _ => ⟨_,Subring.subset_closure
    (show periodZeta F u ∈ ({periodZeta F u,periodZeta F u} : Set F.S.Limit) from Or.inl rfl),
    by simp⟩,rfl⟩

/-- Local choices for the Frobenius orbit of u. -/
def periodAllowed (k : ℕ) : Prop := by
  classical
  let c := if p = 2 then some 1 else OddReturn.depth F.S F.Z F.W u.val
  let cubic := decide (p = 2 ∧ F.X u ^ 2 + F.X u + 1 = 0)
  let cutoff := if F.s = 0 then
      if p = 2 then if cubic then min 1 (a-1) else a-1
      else a - c.getD a
    else F.s+a-1
  exact k = 1 ∨ ∃ j ≤ cutoff, k = orderOf (F.Y u) * p^j
end Orbit

/-- The least common multiple over the actual Frobenius orbits. -/
def periodChoices (T : Tables m n) (d : ℕ) : Prop :=
  ∃ f : T.Index → ℕ, (∀ i, periodAllowed (T i.1) i.2.out (f i)) ∧ Finset.univ.lcm f = d

/-- Additive form of the Ducci step. -/
def periodStep (m n : ℕ) : Word m n →+ Word m n where
  toFun := step
  map_zero' := by funext j; exact zero_add (0 : ZMod m)
  map_add' x y := by funext j; exact add_add_add_comm _ _ _ _

/-- Additive iterates. -/
def periodIter {G : Type*} [AddCommGroup G] (f : G →+ G) (k : ℕ) : G →+ G where
  toFun := f^[k]
  map_zero' := (show IsFixedPt f 0 from map_zero f).isPeriodicPt k
  map_add' x y := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [iterate_succ_apply', ih, map_add]

def periodFixed {G : Type*} [AddCommGroup G] (f : G →+ G) (d : ℕ) :=
  (periodIter f d - AddMonoidHom.id G).ker

abbrev periodFix (m n d : ℕ) := periodFixed (periodStep m n) d

/-- An additive automorphism whose underlying action is the Ducci step.
The operation in AddAut is composition, written additively. -/
def periodActs (τ : AddAut (periodFix m n d)) : Prop :=
  ∀ x, (τ x : Word m n) = step x


theorem periodValuation (T : Tower p) (hp : p.Prime) (x : T.R a) (hx : x ≠ 0) :
    ∃! i, HasVal p x i ∧ i < a ∧ ∃ u : T.R a, IsUnit u ∧ x = (p:T.R a)^i * u := by sorry

theorem periodCancel (T : Tower p) (hp : p.Prime) (hi : i ≤ a) (z : T.Limit) :
    (p:T.R a)^i * periodProj T a z = 0 ↔ periodProj T (a-i) z = 0 := by sorry

theorem periodMultiplier (T : Tower p) (hp : p.Prime) (w : T.Limit) (x : T.R a) (h : HasVal p x i) :
    (∀ k, IsPeriodicPt (fun z => periodProj T a w * z) k x ↔ periodProj T (a-i) w ^ k = 1) ∧
    minimalPeriod (fun z => periodProj T a w * z) x = orderOf (periodProj T (a-i) w) := by sorry

theorem periodWeighted (T : Tower p) (hp : p.Prime) (ζ : T.Limit)
    (x : ZMod 1 → T.R a) (hx : HasVal p (x 0) i) :
    minimalPeriod (weighted (periodProj T a ζ)) x = orderOf (1 + periodProj T (a-i) ζ) := by sorry

theorem periodTransform [NeZero n] (T : Tower p) (hp : p.Prime) (Z : ∀ k, Roots (T.R k) n) :
    Injective (periodCoordinate (a := a) T Z) ∧ ∀ (x : Word (p^a) n) j,
      periodCoordinate T Z (step x) j = (1+(Z a).val j)*periodCoordinate T Z x j := by sorry

theorem periodUnramifiedWords [NeZero n] (hp : p.Prime) (hn : Nat.Coprime n p) :
    ∃ (T : Tower p) (Z : ∀ a, Roots (T.R a) n),
      (∀ a j, T.π a ((Z (a+1)).val j) = (Z a).val j) ∧
      ∀ a (x : Word (p^a) n),
        minimalPeriod step x = Finset.univ.lcm (periodTime T Z x) ∧
        ∀ j, (periodCoordinate T Z x j = 0 ∧ periodTime T Z x j = 1) ∨
          ∃ i < a, HasVal p (periodCoordinate T Z x j) i ∧
            periodTime T Z x j = orderOf (1+(Z (a-i)).val j) := by sorry

section Orbital
variable (F : Setup p a n B) (u : F.Pt)

/-- The generator viewed inside its completed subring. -/
def periodGenerator : periodRing F u :=
  ⟨periodZeta F u,fun _ => ⟨_,Subring.subset_closure
    (show periodZeta F u ∈ ({periodZeta F u,periodZeta F u} : Set F.S.Limit) from Or.inl rfl),
    by simp⟩⟩


theorem periodQuotient (k : ℕ) :
    ∃ e : (periodRing F u ⧸ Ideal.span {(p:periodRing F u)^k}) ≃+* periodBlock F u k,
      e (Ideal.Quotient.mk (Ideal.span {(p:periodRing F u)^k}) (periodGenerator F u)) =
        periodRoot F u k := by sorry

theorem periodValuationDescent (x : periodBlock F u a) (hi : i < a) :
    HasVal p x i ↔ HasVal p x.val i := by sorry

theorem periodRetainedUnit : IsUnit (1 + periodRoot F u a) := by sorry

theorem periodAllValuations : ∃ π : Word (p^a) F.b →+ periodBlock F u a,
      Surjective π ∧ Semiconj π step (fun z => (1 + periodRoot F u a)*z) ∧
      (∀ x, (π x).val = periodCoordinate F.S F.Z x u.val.1) ∧
      ∀ i < a, ∃ x, HasVal p (π x) i ∧
        minimalPeriod (fun z => (1+periodRoot F u a)*z) (π x) =
          orderOf (1+periodRoot F u (a-i)) := by sorry

theorem periodAtValuation (x : periodBlock F u a) (h : HasVal p x i) :
    let y := 1 + periodRoot F u a
    let k := orderOf (1 + periodRoot F u (a-i))
    i < a ∧ 0 < k ∧ orderOf (F.Y u) ∣ k ∧ minimalPeriod (fun z => y*z) x = k ∧
      ∀ d, IsPeriodicPt (fun z => y*z) d x ↔ k ∣ d := by sorry

theorem periodUnramifiedOrbit (hs : F.s = 0) :
    (∃ π : Word (p^a) n →+ periodBlock F u a,
      Surjective π ∧ Semiconj π step (fun z => (1 + periodRoot F u a)*z)) ∧
    ∀ x : periodBlock F u a, x ≠ 0 →
      ∃! i, HasVal p x i ∧ i < a ∧
        (let y := 1 + periodRoot F u a
         let k := orderOf (1 + periodRoot F u (a-i))
         0 < k ∧ orderOf (F.Y u) ∣ k ∧ minimalPeriod (fun z => y*z) x = k ∧
           ∀ d, IsPeriodicPt (fun z => y*z) d x ↔ k ∣ d) := by sorry

end Orbital

theorem periodProperDivisor {k : ℕ} (hk : k ∣ d) (ne : k ≠ d) :
    ∃ q : ℕ, q.Prime ∧ q ∣ d ∧ k ∣ d/q := by sorry

theorem periodFixedAutomorphism {G : Type*} [AddCommGroup G] (f : G →+ G) (hd : 0 < d) :
    ∃ τ : AddAut (periodFixed f d),
      (∀ x, (τ x : G) = f x) ∧
      (∀ k, addOrderOf τ ∣ k ↔ ∀ x : G, IsPeriodicPt f d x → IsPeriodicPt f k x) ∧
      (addOrderOf τ = d ↔ ∀ q : ℕ, q.Prime → q ∣ d →
        ∃ x : G, IsPeriodicPt f d x ∧ ¬ IsPeriodicPt f (d/q) x) := by sorry

theorem periodFixedCard (m n d : ℕ) :
    (∀ x : Word m n, x ∈ periodFix m n d ↔ IsPeriodicPt step d x) ∧
      Nat.card (periodFix m n d) = fixedCount m n d := by sorry

theorem periodAutomorphism (m n : ℕ) (hd : 0 < d) : ∃! τ : AddAut (periodFix m n d), periodActs τ := by sorry

theorem periodRestriction (hd : 0 < d) (τ : AddAut (periodFix m n d)) (h : periodActs τ) (x : periodFix m n d) :
    minimalPeriod τ x = minimalPeriod step (x : Word m n) := by sorry

theorem periodOrderDivides (hd : 0 < d) (τ : AddAut (periodFix m n d)) (h : periodActs τ) :
    addOrderOf τ ∣ d ∧
    ∀ k, addOrderOf τ ∣ k ↔ ∀ x : Word m n, IsPeriodicPt step d x → IsPeriodicPt step k x := by sorry

theorem periodOrderPrime [NeZero m] [NeZero n] (hd : 0 < d)
    (τ : AddAut (periodFix m n d)) (h : periodActs τ) :
    addOrderOf τ = d ↔
      ∀ q : ℕ, q.Prime → q ∣ d → fixedCount m n (d/q) < fixedCount m n d := by sorry

theorem periodRegularCycle [NeZero m] [NeZero n] (hd : 0 < d)
    (τ : AddAut (periodFix m n d)) (h : periodActs τ) :
    ∃ x : periodFix m n d, minimalPeriod τ x = addOrderOf τ := by sorry

theorem periodExactOrder [NeZero m] [NeZero n] (hd : 0 < d)
    (τ : AddAut (periodFix m n d)) (h : periodActs τ) :
    addOrderOf τ = d ↔ ∃ x : Word m n, ExactPeriod x d := by sorry

theorem periodOrbitOrder [NeZero m] [NeZero n] (hd : 0 < d)
    (τ : AddAut (periodFix m n d)) (h : periodActs τ) :
    Nonempty (Tables m n) ∧ ∀ T : Tables m n, (addOrderOf τ = d ↔ periodChoices T d) := by sorry

theorem periodJointOrder [NeZero m] [NeZero n] (hd : 0 < d) (t : ℕ)
    (τ : AddAut (periodFix m n d)) (h : periodActs τ) :
    0 < jointCount m n t d ↔ t ≤ fullHeight m n ∧ addOrderOf τ = d := by sorry

theorem periodFullCriterion (m n : ℕ) [NeZero m] [NeZero n] (hd : 0 < d) :
    ∃ τ : AddAut (periodFix m n d), periodActs τ ∧
      (∃ x : periodFix m n d, minimalPeriod τ x = addOrderOf τ) ∧
      (addOrderOf τ = d ↔ ∃ x : Word m n, ExactPeriod x d) ∧
      (addOrderOf τ = d ↔
        ∀ q : ℕ, q.Prime → q ∣ d → fixedCount m n (d/q) < fixedCount m n d) ∧
      (∀ t, 0 < jointCount m n t d ↔ t ≤ fullHeight m n ∧ addOrderOf τ = d) ∧
      Nonempty (Tables m n) ∧ ∀ T : Tables m n, (addOrderOf τ = d ↔ periodChoices T d) := by sorry

end
end DucciClaims
